"""Public sources for a drafting audit. No Word or HWP application is started."""
import csv
from collections import defaultdict
from datetime import date
import hashlib
import io
from pathlib import Path
import re
import struct
import time
from urllib.request import urlopen
import zlib

from lxml import html
import olefile
import pymupdf

from extract import BOOKS, LAWS, HERE, ROOT, CIRCLES, digest, parse, query, require, tidy

AS_OF = date(2026, 12, 13)
LETTERS = '가나다라마바사아자차카타파하'
UNTIL = re.compile(r'(?<!\d)(\d{4})년\s*(\d{1,2})월\s*(\d{1,2})일까지')
NUM = re.compile(r'^(\d+)(?:의(\d+))?\.')
SUB = re.compile(r'^(['+LETTERS+r'])(?:의(\d+))?\.')
LEGACY = re.compile(r'특허청(?!구)|기획재정부|미래창조과학부|산업통상자원부')
BODY_FLAGS = {
    'token': re.compile(r'(?<![가-힣])([가-힣]{2,}) \1(?=\W|$)'),
    'name': LEGACY,
    'spelling': re.compile(r'심의의원회|소숫점'),
}
GUIDES = {
    'trade': 'https://www.moip.go.kr/en/HtmlApp?c=30103&catmenu=ek04_02_01',
    'faq': 'https://www.moip.go.kr/en/HtmlApp?c=20305',
    'design': 'https://www.moip.go.kr/en/HtmlApp?c=93001&catmenu=ek04_01_02',
    'patfee': 'https://www.moip.go.kr/en/HtmlApp?c=92004&catmenu=ek03_04_01',
    'desfee': 'https://www.moip.go.kr/en/HtmlApp?c=93006&catmenu=ek04_04_01',
    'annual': 'https://www.moip.go.kr/ko/kpoContentView.do?menuCd=SCD0200208',
    'enfaq': 'https://www.moip.go.kr/en/HtmlApp?c=20301',
}


def compact(s):
    return ''.join(s.split())


def sha(b):
    return hashlib.sha256(b).hexdigest()


def table(header, rows):
    out = io.StringIO(newline='')
    w = csv.writer(out, delimiter='\t', lineterminator='\n')
    w.writerow(header.split())
    for row in rows:
        require(len(row) == len(header.split()), (header, row))
        w.writerow(row)
    return out.getvalue()


def hwp_text(blob):
    """Read HWP 5 paragraph records in BodyText. Ignore objects and layout."""
    pieces = []
    with olefile.OleFileIO(io.BytesIO(blob)) as ole:
        header = ole.openstream('FileHeader').read()
        require(header.startswith(b'HWP Document File'), 'HWP5 only')
        flags = int.from_bytes(header[36:40], 'little')
        require(flags & 6 == 0, 'encrypted or distribution HWP')
        sections = [p for p in ole.listdir() if p[0] == 'BodyText']
        require(sections, 'no BodyText')
        for name in sorted(sections, key=lambda p: int(p[1].removeprefix('Section'))):
            data = ole.openstream(name).read()
            if flags & 1:
                data = zlib.decompress(data, -15)
            offset = 0
            while offset < len(data):
                h = struct.unpack_from('<I', data, offset)[0]
                offset += 4
                n = h >> 20
                if n == 4095:
                    n = struct.unpack_from('<I', data, offset)[0]
                    offset += 4
                require(offset + n <= len(data), 'truncated HWP record')
                if (h & 1023) == 67:
                    require(n % 2 == 0, 'PARA_TEXT length')
                    block = data[offset:offset+n]
                    out = bytearray()
                    i = 0
                    while i < n:
                        u = int.from_bytes(block[i:i+2], 'little')
                        if u >= 32:
                            out.extend(block[i:i+2])
                        i += 16 if u in (*range(1, 10), 11, 12, *range(14, 24)) else 2
                    require(i == n, 'HWP control length')
                    pieces.append(out.decode('utf-16-le'))
                offset += n
    return '\n'.join(pieces)


def numbering(k, doc, lines):
    """Preserve parent and order. Deleted labels still consume a position."""
    groups = defaultdict(list)
    for node in doc.xpath('//div[@class="lawcon"]/p/input[@name="joNoList"]'):
        a, b = map(int, node.get('value').split(':')[:2])
        groups[k,].append((a, b))
    for line in lines:
        s = line.text
        j, h, it = line.article, line.para, line.item
        if s[0] in CIRCLES:
            groups[k, j].append((CIRCLES.index(s[0])+1, 0))
        elif m := NUM.match(s):
            groups[k, j, str(h)].append((int(m[1]), int(m[2] or 0)))
        elif m := SUB.match(s):
            groups[k, j, str(h), it].append((LETTERS.index(m[1])+1, int(m[2] or 0)))
    return groups


def visible_labels(k, doc):
    """Read full displayed article numbers before parse() removes the headings."""
    out = []
    for div in doc.xpath('//div[@class="lawcon"]'):
        content = compact(div.text_content())
        m = re.match(r'^제(\d+)조(?:의(\d+))?', content)
        require(m, f'{k} article heading {content[:25]}')
        a, b = int(m[1]), int(m[2] or 0)
        node, = div.xpath('./p/input[@name="joNoList"]')
        key = f'{a:04d}{b:02d}'
        require(node.get('id') == 'Y'+key and node.get('value').split(':')[2] == key,
                f'{k} displayed article differs from key {key}')
        out.append((a,b))
    return out


def follows(prev, nxt):
    a, b = prev
    return nxt == (a+1, 0) or (a > 0 and nxt == (a, b+1 if b else 2))


def gaps(values):
    prev = (0, 0)
    seen = set()
    for v in values:
        if not follows(prev, v):
            yield prev, v, 'duplicate' if v in seen else ('order' if v < prev else 'gap')
        seen.add(v)
        prev = v


def label(v):
    return str(v[0]) + (f'-{v[1]}' if v[1] else '')


def annexes(doc):
    for link in doc.xpath('//a[img[@alt="PDF파일 다운로드"]]'):
        parent = link.getparent()
        fl = re.search(r'flSeq=(\d+)', link.get('href'))[1]
        seq = re.search(r'bylSeq=(\d+)', html.tostring(parent, encoding='unicode'))[1]
        hwp = parent.xpath('.//a[img[@alt="HWP파일 다운로드"]]')
        url = ROOT + link.get('href')
        other = ROOT + hwp[0].get('href') if hwp else ''
        for u in (url, other):
            require(not u or u.startswith(ROOT+'flDownload.do?'), u)
        yield fl, (seq, tidy(parent.text_content()), url, other)


class Sources:
    def __init__(self, raw, store, online, select):
        self.raw, self.store, self.online = raw, store, online
        self.select = set(select)
        self.laws, self.rows, self.groups, self.ranges = {}, {}, {}, []
        self.pdf, self.hwp, self.links = {}, {}, {}
        self.hist, self.index, self.scan, self.dual, self.guides = {}, [], [], [], {}
        self.pins = {}
        self.indices = {}
        self.notes = {}
        self.page_pairs = []
        self.editions = []
        with (HERE/'sources.tsv').open(encoding='utf8', newline='') as f:
            self.src = {r['id']: r for r in csv.DictReader(f, delimiter='\t')}

    def get(self, name, url, raw=False):
        p = (self.raw if raw else self.store)/name
        if p.is_file():
            return p.read_bytes()
        require(self.online, f'Missing {p}. Use --fetch for public downloads.')
        p.parent.mkdir(parents=True, exist_ok=True)
        for attempt in range(3):
            time.sleep(.7 + 2*attempt)
            try:
                with urlopen(url, timeout=60) as r:
                    buf = r.read()
                magic = {'.pdf': b'%PDF-', '.hwp': b'\xd0\xcf\x11\xe0'}
                require(len(buf) > 512 and buf.startswith(magic.get(p.suffix, b'')),
                        'unexpected response '+url)
                if p.suffix in ('.html', '.htm'):
                    text = buf.decode('utf8')
                    valid = 'lsViewLsHst2(' in text if name.startswith('prev-') else len(buf) > 5000
                    require(valid and '<' in text, 'HTML '+url)
                p.write_bytes(buf)
                return buf
            except (OSError, ValueError):
                if attempt == 2:
                    raise

    def doc(self, name, url, raw=False):
        return html.fromstring(self.get(name, url, raw).decode('utf8'))

    def read_annex(self, k, fl, entry, edition):
        seq, title, url, other = entry
        require(fl not in self.links, 'duplicate PDF file ID '+fl)
        self.links[fl] = (k, title, url, other)
        blob = self.get('pdf/'+fl+'.pdf', url)
        with pymupdf.open(stream=blob, filetype='pdf') as d:
            pages = [compact(page.get_text('text')) for page in d]
        s = ''.join(pages)
        self.index.append((k, edition, seq, fl, title, len(pages), sum(not t for t in pages),
                           sha(blob), digest(s), url))
        if edition == 'main':
            by_content = defaultdict(list)
            for i, page in enumerate(pages,1):
                if len(page) >= 80:
                    by_content[page].append(i)
            for page, ids in by_content.items():
                if len(ids) > 1:
                    self.page_pairs.append((k, fl, ' '.join(map(str, ids)), len(page), digest(page)))
            self.scan.append((fl, s.count('【')-s.count('】'), s.count('「')-s.count('」'),
                              s.count('[예】'), s.count('있는있는'), len(LEGACY.findall(s))))
        if fl in self.select or edition != 'main':
            require(other, 'no HWP for '+fl)
            binary = self.get('hwp/'+fl+'.hwp', other)
            h = compact(hwp_text(binary))
            require(h and s, 'no decoded text '+fl)
            self.pdf[fl], self.hwp[fl] = pages, h
            self.dual.append((k, fl, edition, sha(binary), digest(h), other))

    def read_laws(self):
        for b in BOOKS:
            k = b['id']
            url = ROOT+'lsHstListR.do?lsId='+b['lsid']+'&chrClsCd=010202&lsiSeq='+b['seq']
            index = self.get('prev-'+k+'.html',url).decode('utf8')
            records = re.findall(r"lsViewLsHst2\('(\d+)', '(\d+)', '(\d+)', '(\d+)'", index)
            self.indices[k] = records
            eligible = [row for row in records if row[3] <= AS_OF.strftime('%Y%m%d')]
            require(bool(eligible), 'no effective edition '+k)
            seq, _, no, day = eligible[0]
            require((b['seq'],b['effective'],int(b['number'])) == (seq,day,int(no)),
                    f'{k} check current effective edition {eligible[0]}')
            self.editions.append((k,AS_OF.isoformat(),seq,day,no,url))
            doc = self.doc(k+'.htm', ROOT+'lsInfoR.do'+query(b), True)
            files = list(annexes(doc))
            for art in doc.xpath('//div[@class="lawcon"]'):
                s = compact(art.text_content())
                if re.search('헌법불합치|위헌결정|단순위헌|한정위헌|위헌으로', s):
                    key = art.xpath('.//input[@name="joNoList"]')[0].get('value').split(':')
                    self.notes[(k, label(tuple(map(int, key[:2]))))] = s
            displayed = visible_labels(k,doc)
            _, lines, checksum = parse(b, doc)
            require(self.src[k]['sha256'] == checksum, 'edition drift '+k)
            self.laws[k] = lines
            self.groups.update(numbering(k, doc, lines))
            require(self.groups[k,] == displayed, 'article label disagreement '+k)
            for x in lines:
                self.rows.setdefault(x.addr(), []).append(x.text)
                for m in UNTIL.finditer(x.text):
                    d = date(*map(int, m.groups()))
                    self.ranges.append((x.addr(), x.row, d.isoformat(), int(d < AS_OF)))
            for fl, entry in files:
                self.read_annex(k, fl, entry, 'main')
        require(self.select <= self.hwp.keys(), self.select - self.hwp.keys())

    def prior(self, k, seq, day, number, selected=()):
        b = dict(LAWS[k], seq=seq, effective=day, number=number)
        name = k+'-'+seq
        doc = self.doc(name+'.htm', ROOT+'lsInfoR.do'+query(b))
        links = dict(annexes(doc))
        _, lines, checksum = parse(b, doc)
        self.pins[name] = ('판본', ROOT+'lsInfoP.do'+query(b), checksum)
        for f in selected:
            self.read_annex(k, f, links[f], seq)
        return numbering(k, doc, lines)[k,]

    def revision(self, k, n):
        if k not in self.hist:
            url = ROOT+'lsRvsDocListP.do?chrClsCd=010202&lsId='+LAWS[k]['lsid']+'&lsRvsGubun=all'
            name = 'hist-'+k+'.html'
            doc = self.doc(name, url, (self.raw/name).is_file())
            self.hist[k] = (url, doc.xpath('//div[@class="subtit1"]'))
        url, heads = self.hist[k]
        hits = [h for h in heads if '제'+n+'호,' in tidy(h.text_content())]
        require(len(hits) == 1, (k, n, len(hits)))
        h = hits[0]
        title = tidy(h.text_content())
        s = tidy(h.getnext().getnext().text_content())
        if k in self.indices:
            dates = ['%04d%02d%02d' % tuple(map(int,dt))
                     for dt in re.findall(r'(\d{4})\.\s*(\d+)\.\s*(\d+)\.', title)]
            require(len(dates)==2, 'amendment dates '+title)
            matches = {seq for seq,pub,no,eff in self.indices[k]
                       if int(no)==int(n) and [eff,pub]==dates}
            require(len(matches)==1, f'{k} {title} {matches}')
            url = ROOT+'lsInfoP.do?lsiSeq='+matches.pop()+'&viewCls=lsRvsDocInfoR'
        self.pins[k+'#'+n] = (title, url, digest(s))
        return compact(s)

    def guide(self, k):
        if k not in self.guides:
            doc = self.doc(k+'.html', GUIDES[k])
            for tag in doc.xpath('//script|//style'):
                tag.drop_tree()
            txt = tidy(doc.text_content())
            m = re.search(r'Last updated \d{1,2} \w+ \d{4}|최종수정일\s*:\s*[\d-]+', txt)
            require(m, 'missing update '+k)
            self.guides[k] = (doc, txt, m[0])
        return self.guides[k]

    def outputs(self):
        signals = [(x.addr(), x.row, rule, m[0])
                   for lines in self.laws.values() for x in lines
                   for rule, pat in BODY_FLAGS.items() for m in pat.finditer(x.text)]
        return {
            'draft_body.tsv': table('address row check hit', signals),
            'draft_editions.tsv': table('id asOf seq effective number index',self.editions),
            'draft_duplicates.tsv': table('id flSeq pages length sha256',self.page_pairs),
            'draft_coverage.tsv': table('id lines articles paragraphs items subitems pdfs pages', (
                (k, len(v), *(sum(len(nums) for key, nums in self.groups.items()
                                  if key[0] == k and len(key) == n) for n in range(1, 5)),
                 sum(r[0] == k and r[1] == 'main' for r in self.index),
                 sum(r[5] for r in self.index if r[0] == k and r[1] == 'main'))
                for k, v in self.laws.items())),
            'draft_annex.tsv': table('id edition bylSeq flSeq title pages blank sha256 textSha256 url', self.index),
            'draft_scan.tsv': table('flSeq fieldDelta titleDelta mixedExample duplicateWord oldNameHits', self.scan),
            'draft_dual.tsv': table('id pdfFile edition hwpSha256 hwpTextSha256 hwpUrl', self.dual),
            'draft_dates.tsv': table('address row through elapsed', self.ranges),
            'draft_sequences.tsv': table('level parent labels', (
                ('조항호목'[len(key)-1], ':'.join(key), ' '.join(map(label, items)))
                for key, items in self.groups.items())),
            'draft_gaps.tsv': table('parent left right kind', (
                (':'.join(key), label(a), label(b), why)
                for key, items in self.groups.items() for a, b, why in gaps(items))),
            'draft_pins.tsv': table('id edition url sha256', ((k, *v) for k, v in self.pins.items()))
        }
