"""국가법령정보센터의 지정 판본에서 본칙의 조·항·호와 명시 인용을 추출한다."""
from collections import Counter
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re
import time
import urllib.request

from lxml import html

HERE = Path(__file__).resolve().parent
ROOT = 'https://www.law.go.kr/LSW/'
BOOKS = json.loads((HERE / 'laws.json').read_text(encoding='utf-8'))
LAWS = {b['id']: b for b in BOOKS}
NAMES = {b['name'].replace(' ', ''): b['id'] for b in BOOKS}
CIRCLES = '①②③④⑤⑥⑦⑧⑨⑩⑪⑫⑬⑭⑮⑯⑰⑱⑲⑳㉑㉒㉓㉔㉕㉖㉗㉘㉙㉚'
ITEM = re.compile(r'^(\d+(?:의\d+)?)\.\s*(.*)')
ARTICLE = re.compile(r'제(\d+)조(?:의(\d+))?(?:\s*제(\d+)항)?(?:\s*제(\d+)호(?:의(\d+))?)?')
LINK = re.compile(r'(?:ㆍ|·|,|및|내지|에서|와|과|부터|또는|이나|까지|의[가-힣]목|[가-힣]목|제\d+(?:항|호)(?:의\d+)?|\s)+')
BOOK = re.compile(r'(「[^「」]+」|(?<![가-힣])(?:같은\s*(?:법 시행령|법 시행규칙|법|영|규칙)|동규칙|이 법|이 영|이 규칙|법|영|징수규칙|특허법|실용신안법|상표법|디자인보호법))'
                  r'(?:\s*\(이하\s*[“"][^()]{1,40}\))?\s*$')
FOREIGN = re.compile(r'(?:협약|조약|의정서|협정|의정서 규칙|조약규칙|조약 규칙|공통규칙|규칙|법률|규정|법령|헌법|고시|협정규칙|부칙)\s*$')


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def tidy(text):
    return ' '.join(text.split())


def digest(text):
    return hashlib.sha256(text.encode('utf-8')).hexdigest()


def query(b):
    return '?lsiSeq={seq}&efYd={effective}&chrClsCd=010202&ancYnChk=0'.format(**b)


def fetch(cache, filename, url):
    path = cache / filename
    if not path.is_file():
        cache.mkdir(parents=True, exist_ok=True)
        for attempt in range(3):
            time.sleep(0.6 * (attempt + 1))
            try:
                with urllib.request.urlopen(url, timeout=60) as request:
                    data = request.read()
                text = data.decode('utf8')
                require(len(data) > 5000 and ('lawcon' in text or 'subtit1' in text or '<h3' in text),
                        filename + ' unexpected response')
                path.write_bytes(data)
                break
            except (OSError, ValueError):
                if attempt == 2:
                    raise
    return html.fromstring(path.read_text(encoding='utf8'))


@dataclass(frozen=True)
class Line:
    law: str
    article: str
    para: int
    item: str
    row: int
    text: str

    def addr(self):
        return addr(self.law, self.article, self.para, self.item)


def addr(law, article, para=0, item='0'):
    return f'{law}:{article}:{para}:{item}'


def parse(book, doc):
    """출처 표제와 조문 번호를 대조한다. 삭제 행을 버리지 않는다."""
    k = book['id']
    head = tidy(doc.get_element_by_id('conTop').text_content())
    require(book['name'].replace(' ', '') in head.replace(' ', ''), head)
    day = book['effective']
    require(f"[시행 {day[:4]}. {int(day[4:6])}. {int(day[6:])}.]" in head, head)
    require(f"제{int(book['number'])}호" in head, head)
    nodes, lines, material = {}, [], [head]

    def insert(key, active):
        require(key not in nodes, 'duplicate ' + key)
        nodes[key] = 'live' if active else 'deleted'

    divs = doc.xpath('//div[@class="lawcon"]')
    require(len(divs) > 0 and len(divs) == len(doc.xpath('//input[@name="joNoList"]')), k)
    for div in divs:
        a, sub = map(int, div.xpath('./p/input[@name="joNoList"]')[0].get('value').split(':')[:2])
        j = f'{a}-{sub}' if sub else str(a)
        title = tidy(div.xpath('.//span[@class="bl"]')[0].text_content())
        require(title.replace(' ', '').startswith(f'제{a}조' + (f'의{sub}' if sub else '')), title)
        material.append([j, [tidy(p.text_content()) for p in div.xpath('./p')]])
        for x in div.xpath('.//span[@class="sfon"]|.//span[@class="bl"]'):
            x.drop_tree()
        h, item, count = 0, '0', 0
        for p in div.xpath('./p'):
            t = tidy(p.text_content())
            if not t:
                continue
            count += 1
            if count == 1:
                insert(addr(k, j), not t.startswith('삭제'))
            if t[0] in CIRCLES:
                h, item = CIRCLES.index(t[0]) + 1, '0'
                insert(addr(k, j, h), not t[1:].strip().startswith('삭제'))
            elif match := ITEM.match(t):
                item = match[1].replace('의', '-')
                insert(addr(k, j, h, item), not match[2].startswith('삭제'))
            lines.append(Line(k, j, h, item, count, t))
        if not count:
            require('로 이동' in str(material[-1]) or '으로 이동' in str(material[-1]), k + title)
            nodes[addr(k, j)] = 'moved'
    return nodes, lines, digest(json.dumps(material, ensure_ascii=False, separators=(',', ':')))


def resolve(line, prefix, prev, gap):
    k = line.law
    if prefix.rfind('“') > prefix.rfind('”') or prefix.count('"') % 2:
        return None, 'quote'
    if re.search(r'같은 조\s*$', prefix):
        return None, 'context'
    if prev and prev[0] != k and re.search(r'행위나\s*$', gap):
        return None, 'context'
    if m := BOOK.search(prefix):
        term = m[1]
        # 직전 인용의 법령명이 명시되고 같은 행의 접속어만 사이에 있을 때의 '동규칙'.
        if (term == '동규칙' and prev and prev[0] in LAWS and prev[1] == 'named'
                and LAWS[prev[0]]['name'].endswith('규칙')
                and re.fullmatch(r'\s*(?:또는|및|,|ㆍ|·)\s*동규칙\s*', gap)):
            return prev[0], 'same-rule'
        if term.startswith('같은') or term.startswith('동'):
            return None, 'context'
        if term in ('이 법', '이 영', '이 규칙'):
            return k, 'self'
        if term == '법':
            return (k[0] if len(k) == 2 and k[0] not in 'GJ' else None), 'act'
        if term == '영':
            return (k[0] if k in ('Gr', 'Jr') else k[0]+'d' if k.endswith('r') else None), 'decree'
        if term == '징수규칙':
            return ('F' if k in ('Pr', 'Ur') else None), 'fee'
        return NAMES.get(term.strip('「」').replace(' ', '')), 'named'
    if FOREIGN.search(prefix) or re.search(r'(?:법률 제\d+호|개정되기 전|종전의)[^)]{0,55}\)\s*$', prefix):
        return None, 'outside'
    if prev and gap and LINK.fullmatch(gap):
        return prev[0], 'list'
    if re.search(r'」\s*(?:\([^)]*\))?\s*$', prefix) or re.search(r'법\s*$', prefix):
        return None, 'context'
    if prev and prev[0] != k and re.search(r'(?:및|또는|ㆍ|,|부터)\s*$', gap):
        return None, 'context'
    return k, 'local'


def scan(lines):
    """단일 행에서 직접 명시한 조와 이에 붙은 항·호만 읽는다. 범위는 양 끝만 본다."""
    rows, skip = [], Counter()
    for line in lines:
        prev, end = None, 0
        for m in ARTICLE.finditer(line.text):
            prefix = line.text[:m.start()]
            key, mode = resolve(line, prefix, prev, prefix[end:])
            end, prev = m.end(), (key, mode)
            if key not in LAWS:
                skip[line.law, mode] += 1
                continue
            a, sub, h, b, f = m.groups()
            target = addr(key, a+'-'+sub if sub else a, int(h or 0),
                          b+'-'+f if f else b or '0')
            rows.append((line.addr(), line.row, m.start(), m[0], mode, target))
    return rows, skip


PARAGRAPH = re.compile(r'제(\d+)항(?:\s*제(\d+)호(?:의(\d+))?)?')
UNCLEAR = re.compile(r'제\d+조|「.*」|같은 조|종전의|적용되는|법 제|“|”|"|별표|별지|서식|조약|호를 |같은 항|호 중')


def internal(lines):
    """같은 조 안의 명시된 항 및 바로 이어지는 호. 다른 조나 문서가 선행하면 보류한다."""
    for line in lines:
        for m in PARAGRAPH.finditer(line.text):
            prefix = line.text[:m.start()]
            if (UNCLEAR.search(prefix) or re.search(r'조(?:의\d+)?\s*$', prefix)
                    or re.search(r'(?<!제)\d+[호항]의', prefix)):
                continue
            p, n, branch = m.groups()
            item = n+'-'+branch if branch else n or '0'
            yield (line.addr(), line.row, m.start(), m[0], 'internal',
                   addr(line.law, line.article, int(p), item))
