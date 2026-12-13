"""한국 본칙이 직접 번호를 붙여 인용한 PCT 영문 조·규칙의 구조 대조."""
import re
from unicodedata import normalize
from extract import digest, fetch, require, tidy

BASE = 'https://www.wipo.int/en/web/pct-system/texts/'
# 특허법 시행규칙 제1조의2가 '조약', 제76조제5항이 '조약규칙'을 정의한다.
SUFFIX = r'(?:\s*\([a-z\d-]+\)){0,2}'
ART_NO = r'제(\d+)조(' + SUFFIX + ')'
RULE_NO = r'제?(\d+(?:bis|ter|quater)?(?:\.\d+(?:bis|ter|quater)?)?)(?:조)?(' + SUFFIX + ')'
ART = re.compile(r'(?:「특허협력조약」(?:\(이하 “조약”이라 한다\))?|같은 조약|(?<![가-힣])조약)\s*' + ART_NO)
RULE = re.compile(r'(?:「특허협력조약\s*규칙」(?:\(이하 “조약규칙”이라 한다\))?|조약규칙)\s*' + RULE_NO)
# NFKC는 가운데점 ㆍ(U+318D)을 ᆞ(U+119E)로 변환하기도 한다.
SEP = re.compile(r'\s*(?:또는|및|내지|부터|,|ᆞ|ㆍ|·)\s*')
PART = re.compile(r'\([a-z\d-]+\)')
FOLLOW = {'a': re.compile(ART_NO), 'r': re.compile(RULE_NO)}
SECTION = re.compile(r'^(\d+(?:bis|ter|quater)?\.\d+(?:bis|ter|quater)?)\b')
LABEL = re.compile(r'^\(([a-z0-9-]+)\)')
EXTRA = ['a22', 'a39', 'a27', 'r49', 'r76', 'r80', 'r51bis']
# 하위 열거는 실제 대조할 인용의 부모로 한정한다. 예컨대 (i)가 항상 같은 깊이는 아니다.
A_LETTERS = {'a14(3)', 'a17(2)', 'a17(3)', 'a25(1)', 'a25(2)', 'a34(2)', 'a34(3)',
             'a36(3)', 'a39(1)', 'a2(xi)'}
R_ROMAN = {'r4.10(a)', 'r91.1(b)', 'r92.4(g)', 'r20.3(b)'}


def references(text, match, label):
    """열거와 범위의 명시된 양 끝을 잇는다. 쓰여 있지 않은 중간 번호는 만들지 않는다."""
    number, suffix = match[1], match[2].replace(' ', '')
    yield match.start(), match[0].strip(), label + number + suffix
    end = match.end()
    if label == 'r' and number == '96' and (m := re.match(r'\s*수수료표\s*(item\s*(\d+)(\([a-z]\)))',text[end:])):
        yield end+m.start(1), m[1], 'rtax.'+m[2]+m[3]
    while sep := SEP.match(text, end):
        if (m := PART.match(text, sep.end())) and suffix:
            suffix = suffix[:suffix.rindex('(')] + m[0]
        elif m := FOLLOW[label].match(text, sep.end()):
            if label == 'r' and '.' not in m[1]:
                return
            number, suffix = m[1], m[2].replace(' ', '')
        else:
            return
        yield m.start(), m[0].strip(), label + number + suffix
        end = m.end()


def matches(line):
    if line.law not in ('P', 'U', 'Pr', 'Ur', 'F'):
        return
    text = normalize('NFKC', line.text)
    for label, pattern in [('a', ART), ('r', RULE)]:
        for m in pattern.finditer(text):
            if line.law != 'Pr' and not m[0].startswith('「특허협력조약') and not (
                m[0].startswith('같은 조약') and (line.law == 'F'
                    or (line.law == 'P' and int(line.article.split('-')[0]) >= 192)
                    or (line.law == 'U' and int(line.article.split('-')[0]) >= 34))):
                continue
            for start, citation, target in references(text, m, label):
                yield (line.addr(), line.row, start, citation, 'pct', target)


def schedule(heading, title):
    require(title.startswith('SCHEDULE OF FEES'), title)
    rows = [tidy(e.text_content()) for e in heading.xpath('following-sibling::table[1]//tr')]
    start, = [i for i,t in enumerate(rows) if t.startswith('4. ')]
    nodes = {'rtax.4': 'live'}
    for t in rows[start+1:]:
        m = LABEL.match(t)
        require(m and t.endswith('Swiss francs'), t[:40])
        nodes['rtax.4'+m[0]] = 'live'
    require(rows[-1].startswith('(c)') and 'character coded' in rows[-1]
            and '300 Swiss francs' in rows[-1], 'schedule 4(c)')
    return nodes, digest('\n'.join([title] + rows[start:]))


def wipo(doc, code):
    heading, = doc.xpath('//h3')
    title = tidy(heading.text_content())
    if code == 'rtax':
        return schedule(heading, title)
    require(title.startswith(('Article ' if code[0] == 'a' else 'Rule ') + code[1:]), title)
    block = [tidy(x.text_content()) for x in heading.itersiblings() if x.tag == 'p'
             and 'Table of Contents' not in x.text_content()]
    require(block, code)
    parent = ''
    section = code
    nodes = {code: 'live'}
    for text in block:
        # WIPO sometimes combines several deleted sections in one heading.
        if re.fullmatch(r'[\d., and]+\[Deleted\]', text, re.I):
            for n in re.findall(r'\d+\.\d+', text):
                section = 'r'+n
                nodes[section] = 'deleted'
            continue
        state = 'deleted' if re.search(r'^\S+\s*\[Deleted\]', text, re.I) else 'live'
        if code.startswith('r') and (m := SECTION.match(text)):
            parent = ''
            section = 'r' + m[1]
            nodes[section] = state
        elif (m := LABEL.match(text)):
            tag = m[1]
            if code.startswith('a'):
                if tag.isdigit() or (code == 'a2' and re.fullmatch('[xiv]+', tag)):
                    parent = code + m[0]
                    nodes[parent] = state
                    other = LABEL.match(text[m.end():].lstrip())
                    if other and parent in A_LETTERS:
                        nodes[parent + other[0]] = state
                elif (parent in A_LETTERS and re.fullmatch('[a-z]', tag)) or (
                        parent == 'a4(1)' and re.fullmatch('[ivx]+', tag)):
                    nodes[parent + m[0]] = state
            elif re.fullmatch('[ivx]+', tag) and section != 'r20.4':
                if parent in R_ROMAN:
                    nodes[parent + m[0]] = state
            else:
                parent = section + m[0]
                nodes[parent] = state
    return nodes, digest('\n'.join([title] + block))


def collect(cache, lines):
    rows = [m for line in lines for m in matches(line)]
    codes = {re.split(r'[.(]', r[-1])[0] for r in rows} | set(EXTRA)
    nodes, manifest = {}, []
    for code in sorted(codes):
        url = BASE + ('articles/' if code[0] == 'a' else 'rules/') + code
        doc = fetch(cache, 'wipo-'+code+'.htm', url)
        found, sha = wipo(doc, code)
        nodes.update(found)
        manifest.append((code, url, sha))
    return nodes, rows, manifest
