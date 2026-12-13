"""Render small unaltered excerpts for REVIEW.html. No network or external scripts."""
import argparse
from base64 import b64encode
import csv
from pathlib import Path

import pymupdf
from draft_read import HERE, require, sha, table

# PDF file number, physical page, clipping rectangle in points, rendering resolution, caption.
PARTS = [
    ('S08','164173749',7,(54,68,544,86),3,'제41호 7쪽 · 선언서 (ii)'),
    ('S08','164173749',8,(54,68,544,86),3,'제41호 8쪽 · 다시 선언서 (ii)'),
    ('S07','164173505',5,(56,389,542,446),2,'제29호의2 5쪽 · 방문 또는 우편'),
    ('S07','164173505',11,(56,389,542,489),2,'제29호의2 11쪽 · 대리인 송달함 포함'),
    ('S09','164173379',1,(55,55,366,76),3,'특허법 시행규칙 · 일본어 특허증의 표제'),
    ('S09','164984845',1,(55,56,367,76),3,'디자인보호법 시행규칙 · 제13호의5서식의 표제'),
    ('S09','166262351',1,(55,55,365,77),3,'농수산물 품질관리법 시행규칙 · 제54호의3서식의 표제'),
    ('V01','164173957',3,(36,142,534,173),3,'제51호 3쪽 · 추가 선임 문장의 오른쪽 끝'),
    ('V02','164173367',1,(185,627,499,686),3,'특허증 제26호 · 직인 칸 왼쪽 선이 단어 영역 안에 있다'),
    ('V02','164173379',1,(185,618,499,679),3,'대조용 특허증 제26호의3 · 단어와 선이 떨어져 있다'),
]


def render(store):
    with (HERE/'draft_annex.tsv').open(encoding='utf8',newline='') as f:
        ann = {r['flSeq']:r for r in csv.DictReader(f,delimiter='\t') if r['edition']=='main'}
    rows = []
    for case,fl,n,rect,zoom,caption in PARTS:
        raw = (store/'pdf'/(fl+'.pdf')).read_bytes()
        require(sha(raw)==ann[fl]['sha256'], fl+' source')
        with pymupdf.open(stream=raw,filetype='pdf') as d:
            pix = d[n-1].get_pixmap(matrix=pymupdf.Matrix(zoom,zoom),clip=pymupdf.Rect(rect))
            png = pix.tobytes('png')
        rows.append((case,fl,n,caption,pix.width,pix.height,sha(png),b64encode(png).decode('ascii')))
    return table('case flSeq page caption width height sha256 png',rows)


if __name__=='__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--store',type=Path,default=HERE/'.cache'/'draft')
    ap.add_argument('--out',type=Path,help='New TSV path to compare with the pinned images')
    a = ap.parse_args()
    report = render(a.store)
    if a.out:
        with a.out.open('x',encoding='utf8',newline='\n') as f:
            f.write(report)
    else:
        require((HERE/'draft_previews.tsv').read_text('utf8')==report,'different renderer or inputs')
    print('OK',len(PARTS),'preview panels')
