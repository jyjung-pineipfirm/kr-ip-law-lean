"""Pin the predicates in Logic.lean to selected provisions, enactments and public examples.

Reuses extract.py's published law editions and parser. The supplemental online check
reads the exact FAQ row, not a search snippet or text of all answers on the page.
"""
import re
import time
from urllib.parse import parse_qs, urlsplit
from urllib.request import urlopen
from hashlib import sha256
from lxml import html
from extract import LAWS, ROOT, digest, fetch, query, require, tidy
from mirrors import arguments, corpus, deliver
from snapshot import table
from pct import wipo, BASE

# law:article:paragraph[:item]  (zero as in nodes.tsv)
MAIN = {
    'L01': 'D:82:3 D:83:2 D:84:1 D:84:2 D:84:3 D:84:4 D:84:5 P:81:3 P:81-2:2 P:81-3:1 P:81-3:2 P:81-3:3 P:81-3:4 P:81-3:5 U:20:0 F:8:9 F:8:10',
    'L02': 'P:55:1 P:55:1:1 P:55:1:2 P:55:1:3 P:55:1:4 P:55:2 P:55:7 P:55:8 P:56:1:2',
    'L03': 'P:55:7 P:56:1 P:56:1:1 P:56:1:2 P:56:1:3 P:56:2 P:56:3 P:202:1 P:202:3:3 P:202:4:3',
    'L04': 'P:52:4 P:52:5 P:52-2:2 P:55:7 P:56:2 U:11:0',
    'L05': 'P:90:4 P:90:7 P:90:8 P:90:8:1 P:90:8:2 P:91:0:6 P:93:0 P:134:1:6 P:134:5 P:36:2 P:36:4 U:7:4 D:46:3',
    'L06': 'P:89:1 P:89:2',
    'L07': 'P:92-2:1 P:92-2:2 P:92-2:3 P:92-2:4 Pd:7-2:1:1 Pd:7-2:2',
    'L08': 'F:8:1 F:8:2 F:8:15 P:14:0:4',
    'L09': 'F:10:2:1 F:10:7 F:8:15 Pr:104:2',
    'L10': 'P:14:0:1 P:14:0:2 P:14:0:3 P:14:0:4 P:201:1 P:203:1 P:203:2 U:35:1 U:41:0',
    'L11': 'P:201:3 P:201:4 P:210:0:1 P:210:0:2 U:35:3 U:38:0:1 U:38:0:2',
    'L12': 'T:119:1:3 T:119:2 T:119:3 T:119:4 T:148:2',
    'L13': 'D:68:1 D:68:3 D:69:0 D:73:1 T:60:1 T:61:0',
    'L14': 'D:35:1 D:35:2 D:35:3 D:35:4 D:91:1',
    'L15': 'C:3:1 C:3:4 C:39:1 C:39:2 C:44:0',
    'L16': 'F:10:2:1 Pr:104:1 Pr:104:2 Pr:106:1 P:196:1:2 P:196:3',
    'L17': 'P:59:2 P:59:3 U:12:2 U:12:3 Pr:40-3:1 Pr:40-3:3 Pr:40-3:3:1 Pr:40-3:3:2 Pr:40-3:3:3 Ur:10-3:1 Ur:10-3:3 Ur:10-3:3:1 Ur:10-3:3:2 Ur:10-3:3:3 P:199:1 U:34:1 U:35:1 U:38:0:1',
    'L18': 'P:128:1 P:128:5 D:115:4',
    'L19': 'P:100:4 P:101:1:2 P:119:1 P:119:2 D:97:4 D:106:2 T:95:6 T:102:2 G:22:1:2 G:22:1:2-2 G:48:0',
    'L20': 'D:96:1 D:96:5 D:96:6 D:97:1 D:97:6 D:98:1:1 D:98:1:2 G:16:0 G:16:0:1 G:16:0:3',
    'L21': 'P:231:1 P:231:2 U:51:1 U:51:2 D:228:1 D:228:2',
    'L22': ('P:5:1 T:6:1 D:6:1 S:4:1 S:4:3 P:99:2 T:93:2 P:100:4 D:97:4 V:61:4 '
            'P:99:4 D:96:4 P:118:3 D:104:3 V:74:3 P:119:2 V:75:2 D:106:2 P:37:3 D:54:3 '
            'P:217:1 D:207:1 P:217:1:4 D:83:2 P:81-2:2 T:76:2 V:48:2'),
}

HISTORY = (
    ('L01', 'P', '21955', ('제81조의3의 제목', '같은 조 제3항을 삭제', '보전기간이 만료된 건부터')),
    ('L01', 'D', '21951', ('제84조의 제목', '같은 조 제3항을 삭제', '보전기간이 만료된 건부터')),
    ('L05,L06', 'P', '20700', ('제90조제7항', '시행 이후 허가등을 받은', '14년')),
    ('L13', 'D', '20962', ('통지를 받은 날부터 3개월', '시행 이후 출원한 디자인등록출원부터')),
    ('L15', 'C', '10807', ('제39조부터 제42조까지', '후 2년이 되는 날', '소멸하였거나')),
    ('L21', 'P', '12753', ('제231조(몰수 등)', '그 물건을 피해자에게 교부할 것을 선고하여야 한다')),
    ('L21', 'U', '12752', ('제51조(몰수 등)', '그 물품을 피해자에게 교부할 것을 선고할 수 있다')),
    ('L21', 'D', '9764', ('제87조의2(몰수 등)', '피해자에게 교부할 것을 선고하여야 한다')),
)
FAQ = (
    (43925, 11, '', '조지오웰의 동물농장, 1984', '2016-09-13', 2034),
    (47596, 2, '04', '해외저작권 소멸기간', '2016-11-18', 2033),
)
MANUAL = 'https://www.moip.go.kr/ko/kpoContFileDown.do?seq=4&fileNum=1'
MANUAL_SHA = '95cadbbd55022b7245355b5400f20c012aaafefa9433bba39f2c03619a8d50f4'

def local_or_public(cache, name, url):
    path = cache / name
    if not path.is_file():
        cache.mkdir(parents=True, exist_ok=True)
        for attempt in range(3):
            try:
                time.sleep(0.6 * (attempt + 1))
                with urlopen(url, timeout=90) as resp:
                    data = resp.read()
                require(len(data) > 5000, name + ' short response')
                if name.endswith('.pdf'):
                    require(data.startswith(b'%PDF'), 'not a PDF')
                else:
                    require(b'event_faq' in data, 'not an FAQ page')
                path.write_bytes(data)
                break
            except (OSError, ValueError):
                if attempt == 2:
                    raise
    return path.read_bytes()


def faq_row(data, number, title, published, expected):
    doc = html.fromstring(data.decode('utf8'))
    rows = [a.xpath('ancestor::tr')[0] for a in doc.xpath('//a[@class="event_faq"]')
            if parse_qs(urlsplit(a.get('href', '')).query).get('counselfaqno') == [str(number)]]
    require(len(rows) == 1, f'FAQ {number}: check list pagination or page structure')
    heading = tidy(rows[0].text_content())
    require(title in heading and published in heading, f'FAQ {number}: title or date')
    answer = tidy(rows[0].getnext().text_content())
    hits = re.findall(r'1963년에 사망한[^.]{0,400}?1964년 1월 1일부터[^.]{0,400}?(20\d\d)년 12월 31일', answer)
    # The 47596 answer also discusses the prior 2013 expiration date.
    years = re.findall(r'(20\d\d)년 12월 31일', answer.partition('1963년에 사망한')[2])
    require(hits and years == (['2013', '2033'] if number == 47596 else ['2034'])
            and int(years[-1]) == expected, f'FAQ {number}: example has changed')
    return digest('|'.join([str(number), title, published, '1963', '1964-01-01', *years]))


def evidence(cache):
    addresses = {k: text for _, group in corpus(cache) for k, text in group.items()}
    rows = []
    for rule, targets in MAIN.items():
        for addr in targets.split():
            if addr.count(':') == 2:
                addr += ':0'
            book = LAWS[addr.split(':')[0]]
            rows.append((rule, 'article', addr, book['effective'], ROOT+'lsInfoP.do'+query(book),
                         digest(addresses[addr])))
    for rule, k, number, anchors in HISTORY:
        url = ROOT+'lsRvsDocListP.do?chrClsCd=010202&lsId='+LAWS[k]['lsid']+'&lsRvsGubun=all'
        doc = fetch(cache, 'hist-'+k+'.html', url)
        matched = []
        for h in doc.xpath('//div[@class="subtit1"]'):
            if '제'+number+'호,' in h.text_content():
                body = tidy(h.getnext().getnext().text_content())
                if all(a in body for a in anchors):
                    matched.append((rule, 'amendment', k+':'+number, tidy(h.text_content()), url, digest(body)))
        require(len(matched) == 1, 'check amendment ' + number)
        rows += matched
    for rule, code, need in [('L09,L16', 'r16bis', ('r16bis.1(d)', 'r16bis.1(e)')),
                             ('L10', 'r80', ('r80.2', 'r80.5')),
                             ('L16', 'a14', ('a14(3)',))]:
        url = BASE + ('articles/' if code.startswith('a') else 'rules/') + code
        doc = fetch(cache, 'wipo-'+code+'.htm', url)
        nodes, sha = wipo(doc, code)
        require(all(nodes.get(key) == 'live' for key in need), 'check PCT ' + code)
        rows.append((rule, 'PCT', code, ','.join(need), url, sha))
    pdf = local_or_public(cache, 'pat-manual-20260312.pdf', MANUAL)
    require(sha256(pdf).hexdigest() == MANUAL_SHA, 'examination manual changed, verify the March 2026 edition')
    rows.append(('L02,L03,L04,L05', 'manual', 'MOIP', '20260312 PDF 555,596-597,635', MANUAL, MANUAL_SHA))
    for number, page, portal, title, date, end in FAQ:
        url = ('https://www.copyright.or.kr/customer-center/faq/list.do?'
               f'pageIndex={page}&portalcode={portal}&searchkeyword=&categorycode1=&counselfaqno={number}')
        data = local_or_public(cache, 'faq-'+str(number)+'.html', url)
        sha = faq_row(data, number, title, date, end)
        rows.append(('L15', 'FAQ', str(number), f'{date} {title} 1963/1964/{end}', url, sha))
    print(len(rows), 'source links including', len(set(r[2] for r in rows if r[1]=='article')),
          'distinct provision addresses')
    return {'logic_evidence.tsv': table('topic kind key version url sha256', rows)}


if __name__ == '__main__':
    args = arguments()
    deliver(evidence(args.cache), args.out)
