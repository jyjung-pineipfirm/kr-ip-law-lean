"""Public download links on the Korean forms index. No filing or login."""
import re
from urllib.parse import parse_qs, urlencode, urlsplit

import pymupdf

from draft_read import compact, require, sha, table, tidy

INDEX = 'https://www.moip.go.kr/ko/cvcmpFrmList.do?'
DOWNLOAD = 'https://www.law.go.kr/LSW/flDownload.do?flSeq='
# Multiple issue IDs may refer to the same file. These are not additional cases.
SAMPLES = [
    ('S08', '164173749','PCT'),
    ('S07', '164173505','외국어특허'),
    ('S01 S06','164172963','보정서'),
    ('S01 S06','164173305','심사유예'),
    ('S02 S04 S06','164173535','허가등'),
    ('S03','164984687','디자인등록출원서'),
    ('S05','164173875','발명의 설명'),
    ('S05','164173895','요약서'),
    ('S06','164172891','특허고객번호 정보'),
    ('S06','164173191','국어번역문'),
    ('S06','164174091','조사ㆍ분류'),
    ('S06','164992971','국제상표의 분할'),
    ('S06','158604891','공유지분'),
    ('S06','158604907','신탁등록'),
    ('W01','158604961','납부서'),
]


def portal(s):
    items = {r[3]:r[2] for r in s.index}
    rows, example = [], []
    for cases,pdf,term in SAMPLES:
        url = INDEX+urlencode(dict(menuCd='SCD0201172',parntMenuCd2='SCD0200389',
                                   pageIndex=1,num='',cType='law',sno1=0,
                                   searchNum1='',searchNum2='',searchWord=term))
        doc = s.doc('amend/pf-0-'+term+'.htm',url)
        hwp = s.links[pdf][3]
        no, = parse_qs(urlsplit(hwp).query)['flSeq']
        file_url = DOWNLOAD+no
        targets = [row for row in doc.xpath('//table//tbody/tr') if file_url in row.xpath('.//a/@href')]
        require(len(targets)==1, 'portal row for '+pdf)
        row = targets[0]
        title = tidy(row.text_content())
        links = row.xpath('.//a/@href')
        ids = [parse_qs(urlsplit(u).query).get('ID') for u in links if 'lawService.do?' in u]
        require(ids==[[items[pdf]]], 'portal annex id '+pdf)
        original = s.get('hwp/'+pdf+'.hwp',hwp)
        buf = s.get('amend/direct-'+no+'.hwp',file_url)
        require(original==buf, 'portal HWP content differs '+pdf)
        sample = checksum = ''
        if pdf in ('164173749','164173535'):
            # Exclude transient session parameters and allow only the observed public sample.
            path, = [re.sub(r';jsessionid=[^?]+','',u) for u in links
                     if u.startswith('/ko/cvcmpFrmdownload.do')]
            fp = '/upload/kipo/new/form/file/'
            pct = pdf == '164173749'
            expected = 'request_sample.pdf' if pct else 'p-30_s.jpg'
            require(parse_qs(urlsplit(path).query).get('f') == [fp+expected], 'sample path')
            sample = 'https://www.moip.go.kr'+path
            b = s.get('amend/portal-'+('sample.pdf' if pct else 'p30.jpg'),sample)
            checksum = sha(b)
            if pct:
                with pymupdf.open(stream=b,filetype='pdf') as doc:
                    example = [compact(doc[i].get_text('text')) for i in range(5,10)]
                require(all('(July2012)' in t for t in example), 'sample edition changed')
                require('ENTITLEMENTTOCLAIMPRIORITY' in example[2], 'sample sheet iii title')
            else:
                require(b[:3]==b'\xff\xd8\xff','JPEG sample')
        rows.append((cases,pdf,items[pdf],no,title,url,file_url,sample,checksum,sha(buf)))
    require(len(example)==5,'missing PCT example')
    return example, table('cases pdfFile bylSeq flSeq title searchUrl fileUrl sampleUrl sampleSha256 hwpSha256',rows)
