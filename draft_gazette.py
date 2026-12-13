"""Check selected promulgation pages against the source files. Page readings are human annotations."""
import argparse
from base64 import b64encode
from pathlib import Path

import pymupdf

from draft_read import HERE, Sources, compact, require, sha, table

BASE = 'https://www.gwanbo.go.kr/user/common/ofcttDownload.do?downType=1&ofctt_seq_no='
OCT = '20251001-GZT00A001'
ISSUES = {
    '20110225': (17454, '00000000000000001319088622964000', 346),
    '20130531': (18028, '00000000000000001369894070596000', 371),
    '20140128': (18192, '00000000000000001390784055462000', 480),
    '20140221': (18208, '00000000000000001392856979714000', 280),
    '20141231': (18420, '00000000000000001420017674932000', 929),
    '20170228': (18958, '00000000000000001487928582314000', 629),
    '20170922': (19100, '00000000000000001505893822568000', 510),
    '20190619': (19526, '00000000000000001560757669699000', 149),
    '20211019': (20106, 'I0000000000000001634275593747000', 375),
    '20220701': (20282, 'I0000000000000001656486285382000', 384),
    OCT:        (21090, 'I0000000000000001761552495102000', 533),
    '20251128': (21127, 'I0000000000000001764142332798000', 637),
    '20260514': (21238, 'I0000000000000001778633291887000', 243),
}
# case, page, annotation, optional text-layer check, optional excerpt rectangle (pt)
# Old Gazette scans contain no searchable strings beyond the page heading and number.
# More recent issues often have out-of-order digit and punctuation text runs.
PAGES = {
    '20110225': [
        ('S01',77,'특허 심사유예 기준월 변경','제40조의3제1항각호외의부분본문중“18개월”을“24개월”',None),
        ('S01',123,'신청서 예시의 24 + 6','심사청구일후24개월이지난때부터(6)개월',None),
        ('S01',167,'실용신안 심사유예 기준월 변경','제10조의3제1항각호외의부분본문중“18개월”을“24개월”',None)],
    '20130531': [
        ('R08',62,'제정 당시 62쪽의 마지막 조','제52조(고유식별정보의처리)',(39,731,190,751)),
        ('R08',63,'다음 쪽의 첫 조','제4장벌칙제54조(과태료의부과기준)',(39,71,179,93))],
    '20140128': [
        ('R01',238,'한 항의 본문과 단서에서 다른 표기','심의위원회의회의는공개한다.다만,심의의원회의의결로',
         (41,505,516,529))],
    '20140221': [
        ('R02',180,'당시 감면율 표기와 버림 방식','소숫점이하는버린다',(46,72,177,95))],
    '20141231': [
        ('S09',233,'디자인등록증 서식 표기','제13호의5호서식',None)],
    '20170228': [
        ('S08',278,'선언서 (ii) · 제212조','',(52,68,138,87)),
        ('S08',279,'다음 쪽도 (ii) · 제212조','',(52,68,138,87)),
        ('V01',326,'제51호 III란 오른쪽 끝','',(377,146,558,161))],
    '20170922': [
        ('S08',103,'재개정 뒤의 선언서 (ii)','',(42,68,130,89)),
        ('S08',104,'다음 쪽도 (ii)','',(42,68,130,89))],
    '20190619': [
        ('S09',20,'농산물 지정검사기관 지정서 표기','제54호의3호서식',None)],
    '20211019': [
        ('R01',161,'제7조의4를 제7조의5로 옮긴 개정','제조의부터제조의까지를각각제조의부터제조의까지로하고',None)],
    '20220701': [
        ('V01',45,'III란 재개정 뒤 줄 끝이 잘리는 위치 변경','ExaminingAuthority,itheagent(s)/commonrepresentative',
         (29,570,533,598))],
    OCT: [
        ('R06',222,'제35항의 개정 대상 법령','㉟산업기술의유출방지및보호에관한법률시행령',None),
        ('R06',223,'별표 1 비고 제3호와 별표 2의 두 목','별표비고제호별표제호라목및마목의위반행위란',
         (48,171,558,215)),
        ('S03',504,'디자인등록출원서의 기관명 변경 지시','장을각각지식재산처장으로한다',None),
        ('R03',505,'처리절차에서 과 이름만 바꾼 지시','특허청산업재산인력과를각각특허청지식재산인력과로한다',
         (48,590,560,635))],
    '20251128': [
        ('S03',21,'다시 등장한 옛 기관명','특허청장이고시한물품의명칭',
         (49,87,560,174))],
    '20260514': [
        ('S07',32,'수령방법을 바꾸고 다목을 삭제하는 지시','수령방법은방문수령정부대전청사방문수령서울사무소및우편수령',
         (39,576,561,662)),
        ('V02',33,'기관명 끝과 직인 칸이 만나는 곳','MINISTRYOFINTELLECTUALPROPERTY',
         (177,620,500,687)),
        ('S09',35,'일본어 특허증 표제','별지제호의호서식[263]',
         (48,49,235,75))],
}


def collect(src):
    rows,panels = [],[]
    for key,(no,seq,n) in ISSUES.items():
        url = BASE+seq
        blob = src.get('gazette/'+key+'.pdf',url)
        digest = sha(blob)
        day = key[:4]+'.'+key[4:6]+'.'+key[6:8]
        with pymupdf.open(stream=blob,filetype='pdf') as d:
            require(len(d)==n and str(no) in compact(d[0].get_text()),key+' issue')
            if key=='20130531':
                join = compact(d[61].get_text()+d[62].get_text())
                excerpt = join[join.index('제52조(고유식별정보'):join.index('제54조(과태료')]
                require('제53조' not in excerpt and '제4장벌칙' in excerpt,'2013 gap')
            for case,i,reading,match,region in PAGES[key]:
                pg = d[i-1]
                text = compact(pg.get_text())
                require(str(no) in text and str(i) in text,key+' header '+str(i))
                if match:
                    require(match in text,key+' text '+str(i))
                else:
                    require(pg.get_images() and len(text)<90,key+' expected scan')
                if key=='20220701':
                    full = compact(pg.get_text(flags=pymupdf.TEXTFLAGS_TEXT & ~pymupdf.TEXT_MEDIABOX_CLIP))
                    require('ExaminingAuthority,inadditiontotheagent(s)/commonrepresentative' in full,key)
                tag = f'제{no}호'+(' 별권 1권' if key==OCT else '')+f' {i}쪽'
                if region:
                    px = pg.get_pixmap(matrix=pymupdf.Matrix(2,2),clip=pymupdf.Rect(region))
                    png = px.tobytes('png')
                    panels.append((case,tag,px.width,px.height,sha(png),b64encode(png).decode('ascii')))
                rows.append((case,day,tag,i,reading,'판독·문자층' if match else '판독',n,len(blob),
                             digest,sha(text.encode()),url+'#page='+str(i)))
    return {
        'draft_gazette.tsv': table('case date locator page reading check pages bytes sha256 textSha256 url',rows),
        'draft_gazette_panels.tsv': table('case locator width height sha256 png',panels)}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--store',type=Path,default=HERE/'.cache'/'draft')
    ap.add_argument('--fetch',action='store_true',help='Fetch missing Gazette PDFs (263 MB for all 13)')
    ap.add_argument('--out',type=Path,help='Create new files under a separate empty directory')
    opt = ap.parse_args()
    if opt.out:
        opt.out.mkdir(parents=True,exist_ok=True)
        require(not any(opt.out.iterdir()),'nonempty destination')
    result = collect(Sources(HERE/'.cache',opt.store,opt.fetch,[]))
    for name,s in result.items():
        if opt.out:
            with (opt.out/name).open('x',encoding='utf8',newline='\n') as f:
                f.write(s)
        else:
            require((HERE/name).read_text('utf8')==s,'changed source or rendering '+name)
        print(name,len(s.splitlines())-1,'records')


if __name__=='__main__':
    main()
