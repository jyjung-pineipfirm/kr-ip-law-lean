"""Historical page and amendment controls for S09 and V01. Compare with the Gazette separately."""
import argparse
from pathlib import Path
import re

import pymupdf

from draft_read import HERE, ROOT, LAWS, Sources, annexes, compact, query, require, sha, table
from draft_companion import board
from draft_sources import PREVIOUS


def box(blob,page):
    with pymupdf.open(stream=blob,filetype='pdf') as d:
        p = d[page-1]
        cut = compact(p.get_text())
        full = compact(p.get_text(flags=pymupdf.TEXTFLAGS_TEXT & ~pymupdf.TEXT_MEDIABOX_CLIP))
    pattern = r'ExaminingAuthority,([^/]{1,42})/commonrepresentativeappointedearlier\.'
    printed, = re.findall(pattern,cut)
    internal, = re.findall(pattern,full)
    require(internal=='inadditiontotheagent(s)' and printed!=internal,'Box III')
    require(cut.replace(printed+'/commonrepresentativeappointedearlier.',
                        internal+'/commonrepresentativeappointedearlier.')==full,
            'other differences on the page')
    return printed,internal


def rebuild(src):
    rows = []
    for k,n,phrase in [('Dr','102','제13호의5호서식'),('Wr','368','제54호의3호서식')]:
        b = LAWS[k]
        url = ROOT+'lsHstListR.do?lsId='+b['lsid']+'&chrClsCd=010202&lsiSeq='+b['seq']
        index = src.get('prev-'+k+'.html',url).decode('utf8')
        src.indices[k] = re.findall(r"lsViewLsHst2\('(\d+)', '(\d+)', '(\d+)', '(\d+)'",index)
        body = src.revision(k,n)
        require(body.count(phrase)==1,k+' old designator')
        title,url,h = src.pins[k+'#'+n]
        rows.append(('S09','개정문',title,phrase,'',h,url))
    for k,seq,day,no,_ in PREVIOUS:
        if k!='Pr' or seq not in {'186978','192177','243749','272799','279095'}:
            continue
        b = dict(LAWS[k],seq=seq,effective=day,number=no)
        doc = src.doc('Pr-'+seq+'.htm',ROOT+'lsInfoR.do'+query(b))
        (fl,e), = [(f,e) for f,e in annexes(doc) if '[별지 제51호서식]' in e[1]]
        blob = src.get('pdf/'+fl+'.pdf',e[2])
        a,c = box(blob,3)
        rows.append(('V01','시행본 PDF',day+' · 3쪽',a,c,sha(blob),e[2]+'#page=3'))
    url = board(16224,2)
    buf = src.get('pdf/moip245.pdf',url)
    a,c = box(buf,122)
    rows.append(('V01','기관 개정령 PDF','제245호 122쪽',a,c,sha(buf),url+'#page=122'))
    src.revision('Pr','474')
    head, = [h for h in src.hist['Pr'][1] if '제474호,' in h.text_content()]
    path = '/flDownload.do?flSeq=116604093'
    require(path in head.getnext().getnext().xpath('.//img/@src'),'Box III image')
    url = 'https://www.law.go.kr'+path
    b = src.get('amend/116604093.img',url)
    rows.append(('V01','개정문 그림','제474호 제51호서식 II·III란','육안 판독','',sha(b),url))
    require(len(rows)==9,'missing supplementary source')
    return table('case kind locator extract uncut sha256 url',rows)


if __name__=='__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--cache',type=Path,default=HERE/'.cache')
    ap.add_argument('--store',type=Path,default=HERE/'.cache'/'draft')
    ap.add_argument('--fetch',action='store_true')
    ap.add_argument('--out',type=Path,help='Create a new TSV file')
    a = ap.parse_args()
    result = rebuild(Sources(a.cache,a.store,a.fetch,[]))
    if a.out:
        with a.out.open('x',encoding='utf8',newline='\n') as f:
            f.write(result)
    else:
        require((HERE/'draft_page_history.tsv').read_text('utf8')==result,'page history drift')
    print('OK 9 supplementary observations')
