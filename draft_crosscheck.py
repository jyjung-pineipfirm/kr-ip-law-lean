"""Compare a second PDF reader to the saved findings. No calls to PyMuPDF or the network."""
import argparse
from collections import Counter, defaultdict
import csv
import hashlib
import io
from pathlib import Path
import re

import pypdfium2 as pdfium

ROOT = Path(__file__).resolve().parent


def check(ok, label):
    if not ok:
        raise ValueError(label)


def keep(text):
    return re.sub(r'\s+', '', text)


def hash_bytes(b):
    return hashlib.sha256(b).hexdigest()


def read_rows(name):
    with (ROOT/(name+'.tsv')).open(encoding='utf8',newline='') as f:
        return list(csv.DictReader(f,delimiter='\t'))


def pages(path, raw_hash):
    check(hash_bytes(path.read_bytes())==raw_hash, 'original bytes '+path.name)
    doc = pdfium.PdfDocument(path)
    result = []
    try:
        for i in range(len(doc)):
            pg = doc[i]
            text = pg.get_textpage()
            try:
                result.append(keep(text.get_text_bounded()))
            finally:
                text.close()
                pg.close()
    finally:
        doc.close()
    return result


def declarations(sheet_texts):
    # Read headings and section identifiers separately, preserving the printed Roman numerals.
    labels = []
    for page in sheet_texts[5:10]:
        section, = re.findall(r'(?:Section|시행세칙제|実施細則第)(2[0-9]{2})',page)
        roman, = re.findall(r'(?:No\.VIII|기재란|VIII欄)[（(](i{1,3}|iv|v)[）)]',page[:46])
        labels.append(f'({roman})/{section}')
    check(len(labels)==5,'declaration pages')
    return ' '.join(labels)


def replay(store):
    by_doc = defaultdict(list)
    for r in read_rows('draft_evidence'):
        if r['kind']=='PDF·HWP':
            by_doc[r['locator'].split()[0]].append(r)
    result = io.StringIO(newline='')
    out = csv.writer(result,delimiter='\t',lineterminator='\n')
    out.writerow('flSeq edition pages blank equalText anchors pdfiumTextSha256'.split())
    pairs, count = Counter(),Counter()
    for r in read_rows('draft_annex'):
        fl = r['flSeq']
        text = pages(store/'pdf'/(fl+'.pdf'),r['sha256'])
        blank = text.count('')
        check((len(text),blank)==(int(r['pages']),int(r['blank'])),fl+' page count')
        h = hash_bytes(''.join(text).encode('utf8'))
        same = h==r['textSha256']
        if r['edition']=='main':
            count['files'] += 1
            count['same'] += int(same)
            count['pages'] += len(text)
            count['blank'] += blank
            seen = defaultdict(list)
            for n,p in enumerate(text,1):
                if len(p)>=80:
                    seen[p].append(str(n))
            for p,ids in seen.items():
                if len(ids)>1:
                    pairs[(fl,' '.join(ids),str(len(p)),hash_bytes(p.encode('utf8')))] += 1
        refs = by_doc.pop(fl,[])
        for row in refs:
            loc = row['locator'].split()[1]
            if loc=='pp.6–10':
                check(declarations(text)==row['extract'],fl+' PCT')
                count['series'] += 1
            elif row['case']=='C02':
                check(same and len(text)==1,fl+' rate table')
                count['schedules'] += 1
            else:
                n = int(loc.removeprefix('p.'))
                check(1<=n<=len(text) and row['extract'] in text[n-1],fl+' '+loc+' '+row['case'])
                count['snippets'] += 1
        out.writerow((fl,r['edition'],len(text),blank,int(same),len(refs),h))
    check(not by_doc,'missing documents')
    expected = Counter((r['flSeq'],r['pages'],r['length'],r['sha256']) for r in read_rows('draft_duplicates'))
    check(pairs==expected and sum(pairs.values())==4,'duplicates')
    check((count['files'],count['pages'],count['blank'])==(598,1600,8),'coverage')
    check((count['snippets'],count['series'],count['schedules'])==(91,9,3),'anchor total')
    for key,file,raw_hash in [
        ('WIPO','pdf/wipo-ro101.pdf',next(x['sha256'] for x in read_rows('draft_pins') if x['id']=='RO101')),
        ('Example','amend/portal-sample.pdf',next(x['sampleSha256'] for x in read_rows('draft_portal') if x['cases']=='S08')),
    ]:
        values = declarations(pages(store/file,raw_hash))
        check(values=='(i)/211 (ii)/212 (iii)/213 (iv)/214 (v)/215',key)
    print('PDFium',dict(count),'duplicate pairs',sum(pairs.values()),'WIPO and public example OK')
    return result.getvalue()


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--store',type=Path,default=ROOT/'.cache'/'draft')
    ap.add_argument('--out',type=Path,help='Create a new TSV file instead of comparing')
    a = ap.parse_args()
    report = replay(a.store)
    if a.out:
        with a.out.open('x',encoding='utf8',newline='\n') as f:
            f.write(report)
    else:
        check(report==(ROOT/'draft_crosscheck.tsv').read_text('utf8'),'PDFium result drift')
    print('OK')


if __name__=='__main__':
    main()
