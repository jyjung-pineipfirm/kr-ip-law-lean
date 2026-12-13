"""Re-read form labels, clipping and certificate geometry. Units are 0.01 pt unless noted."""
import argparse
from collections import Counter
import csv
from pathlib import Path
import re

import pymupdf
import pypdfium2 as pdfium

from draft_read import (HERE, ROOT, LAWS, Sources, annexes, compact, hwp_text,
                        parse, query, require, sha, table)
from draft_sources import lit

WIPO = 'https://www.wipo.int/documents/d/pct-system/docs-en-forms-demand-ed-demand.pdf'
PATTERN = re.compile(r'별지제(\d+)호의(\d+)(호?)서식')
MARK = re.compile(r'\[(별지제(\d+)호의(\d+)서식)\]')
GROUPS = ('Pr','Ur','Tr','Dr')
LAW_NAMES = {compact(v['name']):k for k,v in LAWS.items()}
DEMAND = '164173957'
CLIP = pymupdf.TEXTFLAGS_TEXT & ~pymupdf.TEXT_MEDIABOX_CLIP


def coords(rect):
    return tuple(round(x*100) for x in rect)


def cross(v):
    left,top,right,bottom,x,y0,y1 = v
    return left < x < right and max(top,y0) < min(bottom,y1)


def source_law(k, prefix):
    # Include the immediately preceding alternative in e.g. Gr:13:1:1-2.
    m = re.search(r'「([^「」]+)」(?:별지제\d+호서식또는)?$',prefix)
    return LAW_NAMES[m[1]] if m else k


def markers(src, ann):
    index = {}
    for f,r in ann.items():
        m = MARK.match(compact(r['title']))
        if m:
            key = (r['id'],m[2],m[3])
            require(key not in index, key)
            index[key] = (f,m[1])
    refs,links = [],{}
    for k,b in LAWS.items():
        d = src.doc(k+'.htm', ROOT+'lsInfoR.do'+query(b), True)
        _,lines,checksum = parse(b,d)
        require(checksum==src.src[k]['sha256'], 'source '+k)
        for z,e in annexes(d):
            links[z] = e[-1]
        for row in lines:
            s = compact(row.text)
            for m in PATTERN.finditer(s):
                law = source_law(k,s[:m.start()])
                key = (law,m[1],m[2])
                require(key in index, (key,row.addr()))
                f,title = index[key]
                refs.append((row.addr(),row.row,m.start(),law,f,m[0],title,int(m[0]!=title),
                             src.src[k]['url'],ann[f]['url']+'#page=1'))
    return refs,links


def printed_heading(src, links, r, normal, mismatches):
    label = compact(r['title']).split(']')[0].removeprefix('[')
    if not re.fullmatch(r'별지제\d+호(?:의\d+)?서식',label):
        return
    fl = r['flSeq']
    actual = re.search(r'별지제\d+호(?:의\d+호?)?서식',normal[:132])
    require(actual is not None,fl+' first page title')
    printed = actual[0]
    hwp_url,h = '',''
    if fl in mismatches or label!=printed:
        hwp_url = links[fl]
        require(hwp_url,fl+' HWP missing')
        b = src.get('hwp/'+fl+'.hwp',hwp_url)
        require('['+printed+']' in compact(hwp_text(b))[:130],fl+' HWP title')
        h = sha(b)
    return (r['id'],fl,label,printed,int(label!=printed),h,hwp_url,r['url']+'#page=1')


def check_raster(blob, page, zone, is_red):
    """Verify at 3 pixels/pt in another renderer. Return presence of ink in a fixed strip."""
    doc = pdfium.PdfDocument(blob)
    p = doc[page-1]
    bm = p.render(scale=3)
    try:
        area = bm.to_pil().crop(tuple(round(3*x) for x in zone)).convert('RGB')
        if is_red:
            return any(r>=192 and max(g,b)<=120 for r,g,b in area.get_flattened_data())
        return any(max(c)<192 for c in area.get_flattened_data())
    finally:
        bm.close()
        p.close()
        doc.close()


def demand(src,pg,blob,ann,hwp_url,ordinary,expanded):
    right_edges = {coords(d['scissor']) for d in pg.get_drawings(extended=True)
                   if d['type']=='clip' and d['scissor'].y0<148<d['scissor'].y1
                   and 480<d['scissor'].x1<560}
    edge, = {r[2] for r in right_edges}
    left_edge = max(r[0] for r in right_edges)
    chars = [(chr(c[0]),round(100*c[2][0]),round(100*c[3][2]))
             for sp in pg.get_texttrace() for c in sp['chars']
             if 144<=c[2][1]<=153 and 475<=c[2][0] and not chr(c[0]).isspace()]
    visible = 'inadditiont/commonrepresentativeappointedearlier.'
    full = 'inadditiontotheagent(s)/commonrepresentativeappointedearlier.'
    hwp = src.get('hwp/'+DEMAND+'.hwp',hwp_url)
    wipo = src.get('pdf/wipo-401.pdf',WIPO)
    with pymupdf.open(stream=wipo,filetype='pdf') as w:
        ref = compact(w[2].get_text())
    require(visible in ordinary and full not in ordinary and full in expanded,'rendered text')
    require(full in compact(hwp_text(hwp)) and full in ref,'HWP and WIPO')
    require(''.join(c for c,_,_ in chars)=='additiontotheagent(s)','glyph trace')
    require(all(left_edge<=left<right for _,left,right in chars),'glyph bounds')
    require(check_raster(blob,3,(480,141,511,153),False),'missing adjacent ink')
    require(not check_raster(blob,3,(516,141,565,153),False),'ink beyond clip')
    anchors = [
        ('V01','PDF',DEMAND+' p.3',visible,sha(blob),ann['url']+'#page=3'),
        ('V01','PDF 문자층',DEMAND+' p.3',full,sha(blob),ann['url']+'#page=3'),
        ('V01','HWP','제51호서식',full,sha(hwp),hwp_url),
        ('V01','WIPO','IPEA/401 p.3',full,sha(wipo),WIPO+'#page=3')]
    bounds = [(i,c,left,right,edge,int(left>=edge),int(left<edge<right))
              for i,(c,left,right) in enumerate(chars,1)]
    return anchors,bounds


def certificate(pg,blob,fl,n,law,normal):
    words = [w for w in pg.get_text('words') if w[4]=='PROPERTY']
    if not words:
        return
    require('MINISTRYOFINTELLECTUALPROPERTY' in normal and '직인' in normal,fl+' context')
    word, = words
    lines = sorted({coords(d['rect'])+(round(100*d['width']),) for d in pg.get_drawings()
                    if d.get('color')==(1.,0.,0.) and d.get('type') in ('s','fs')
                    and d['rect'].height>5 and d['rect'].x0==d['rect'].x1})
    left,right = lines
    require(left[0]<right[0] and left[1]<left[3] and left[4]>0,fl+' seal')
    box = coords(word[:4])
    v = box+(left[0],left[1],left[3])
    ok = cross(v)
    y0,y1 = max(v[1],v[5]),min(v[3],v[6])
    if ok:
        require(check_raster(blob,n,((v[4]-90)/100,y0/100,(v[4]+90)/100,y1/100),True),
                'no red stroke at the crossing '+fl)
    return (law,fl,n,*v,left[4],int(ok))


def lean(refs,bounds,geometry,printed):
    pairs = [(r[0],r[5],r[6]) for r in refs]
    names = ['-- Generated by draft_layout.py. Coordinates in hundredths of a PDF point.',
             'namespace DraftLayoutFacts',
             'def markers : List (String × String × String) := [\n  '+
             ',\n  '.join(map(lit,pairs))+']',
             'def printedTitles : List (Nat × String × String) := [\n  '+
             ',\n  '.join(lit((int(r[1]),r[2],r[3])) for r in printed)+']',
             'def edge : Nat := '+str(bounds[0][4]),
             'def letters : String := '+lit(''.join(r[1] for r in bounds)),
             'def extents : List (Nat × Nat) := '+lit([(r[2],r[3]) for r in bounds]),
             'structure BoxLine where\n  file : Nat\n  x0 : Nat\n  y0 : Nat\n  x1 : Nat\n  y1 : Nat\n  x : Nat\n  top : Nat\n  bottom : Nat\n  width : Nat']
    grouped = []
    for k in GROUPS:
        group = ['⟨'+', '.join(map(str,[r[1],*r[3:11]]))+'⟩' for r in geometry if r[0]==k]
        grouped.append('[\n    '+',\n    '.join(group)+']')
    names.append('-- Patent, utility model, trademark and design, respectively.\n'+
                 'def certificates : List (List BoxLine) := [\n  '+',\n  '.join(grouped)+']')
    return '\n\n'.join(names+['end DraftLayoutFacts'])+'\n'


def rebuild(src):
    with (HERE/'draft_annex.tsv').open(encoding='utf8',newline='') as f:
        ann = {r['flSeq']:r for r in csv.DictReader(f,delimiter='\t') if r['edition']=='main'}
    refs,links = markers(src,ann)
    mismatches = {r[4] for r in refs if r[7]}
    geometry,clips,anchors,bounds,printed = [],[],[],[],[]
    pages = 0
    for fl,r in ann.items():
        blob = src.get('pdf/'+fl+'.pdf',r['url'])
        require(sha(blob)==r['sha256'],fl+' SHA256')
        with pymupdf.open(stream=blob,filetype='pdf') as d:
            for n,p in enumerate(d,1):
                pages += 1
                normal = compact(p.get_text())
                expanded = compact(p.get_text(flags=CLIP))
                if normal!=expanded:
                    clips.append((fl,n,len(normal),len(expanded),sha(normal.encode()),
                                  sha(expanded.encode()),r['url']+f'#page={n}'))
                if fl==DEMAND and n==3:
                    anchors,bounds = demand(src,p,blob,r,links[DEMAND],normal,expanded)
                if n==1:
                    head = printed_heading(src,links,r,normal,mismatches)
                    if head:
                        printed.append(head)
                if 'PROPERTY' in normal:
                    v = certificate(p,blob,fl,n,r['id'],normal)
                    if v:
                        geometry.append(v+(r['title'],r['url']+f'#page={n}'))
    require(len(ann)==598 and pages==1600 and bounds and anchors,'coverage')
    require(len({r[1] for r in geometry})==len(geometry),'duplicate file')
    require({r[0] for r in geometry}==set(GROUPS),'unclassified group')
    print('form markers',len(refs),'different',sum(r[7] for r in refs),'clip differences',len(clips))
    require(mismatches<={r[1] for r in printed if r[5]},'heading check')
    print('first page headings',len(printed),'different',sum(r[4] for r in printed))
    print('certificates',Counter(r[0] for r in geometry),'crossings',Counter(r[0] for r in geometry if r[11]))
    return {
        'draft_markers.tsv': table('locator row start targetLaw flSeq body label different lawUrl pdfUrl',refs),
        'draft_headings.tsv': table('id flSeq label printed different hwpSha256 hwpUrl pdfUrl',printed),
        'draft_clip.tsv': table('flSeq page clippedLen fullLen clippedSha256 fullSha256 url',clips),
        'draft_demand.tsv': table('case kind locator extract sha256 url',anchors),
        'draft_glyphs.tsv': table('number glyph x0 x1 edge past straddles',bounds),
        'draft_layout.tsv': table('id flSeq page x0 y0 x1 y1 x top bottom width crossing title url',geometry),
        'DraftLayoutFacts.lean': lean(refs,bounds,geometry,printed)}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--cache',type=Path,default=HERE/'.cache')
    ap.add_argument('--store',type=Path,default=HERE/'.cache'/'draft')
    ap.add_argument('--fetch',action='store_true',help='Fetch missing public sources only')
    ap.add_argument('--out',type=Path,help='Write to a separate empty directory')
    a = ap.parse_args()
    outputs = rebuild(Sources(a.cache,a.store,a.fetch,[]))
    if a.out:
        a.out.mkdir(parents=True,exist_ok=True)
        require(not any(a.out.iterdir()),'nonempty destination')
    for name,text in outputs.items():
        if a.out:
            with (a.out/name).open('x',encoding='utf8',newline='\n') as f:
                f.write(text)
        else:
            require((HERE/name).read_text('utf8')==text,'changed: '+name)
    print('OK',len(outputs),'outputs')


if __name__=='__main__':
    main()
