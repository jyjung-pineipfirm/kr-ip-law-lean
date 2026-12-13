"""Find similar operative provisions with different condition markers.

This is a reproducible shortlist for reading. A marker difference is not a defect.
No cloud services, embeddings or probabilistic similarity functions are used.
"""
import argparse
from collections import Counter, defaultdict
import csv
import re
from pathlib import Path
from extract import HERE, BOOKS, ROOT, fetch, parse, query, digest, require
from snapshot import table

MARKERS = (
    '보전기간', '추가납부기간', '다만', '제외', '확정', '국내', '정당한사유', '선의',
    '지체없이', '처음부터', '다음날', '늦은날', '포기', '취하', '부터', '이내', '갈음',
    '이전', '이후', '한정', '이상', '이하', '단서', '아니한다', '할수있다', '하여야한다',
    '통지', '동의', '일부', '전부', '고의', '과실', '소급', '상당한', '중대한', '에한하여',
    '할수없다', '까지', '중지', '국외', '유예', '경과', '지나면', '누구든지', '서면',
)
CITATION = re.compile(r'제\d+(?:의\d+)?(?:조|항|호)(?:의\d+)?')
TITLES = re.compile(r'특허발명|등록디자인|등록고안|등록상표|실용신안등록|상표등록|디자인등록|'
                    r'실용신안|디자인|특허|상표|발명|고안')
DURATION = re.compile(r'(?<![제\d])\d+(?:년|개월|월|일)(?!자|분|차)')
THRESHOLD = 70


def normal(text):
    # Retain condition signals separately. The similarity key is lossy by design.
    raw = re.sub(r'\s+', '', text)
    # "과 실용신안" becomes "과실용신안" when spaces disappear. It is not negligence.
    # Omit common definition/citation fragments before collecting condition hints.
    marker_text = raw.replace('실용신안', 'U').replace('일부심사', '부분심사')
    marker_text = re.sub(r'\(이하(?:이[가-힣]+에서)?[“"]', '(', marker_text)
    marker_text = re.sub(r'(조|항|호|목)(부터|까지)', r'\1', marker_text)
    labels = {m for m in MARKERS if m in marker_text}
    labels.update(DURATION.findall(raw))
    form = CITATION.sub('조문', raw)
    form = re.sub(r'상표등록료|실용신안등록료|디자인등록료|특허료|등록료', '납부액', form)
    form = TITLES.sub('대상', form)
    form = re.sub(r'[^가-힣0-9]', '', form)
    return form, labels


def corpus(cache):
    with (HERE / 'sources.tsv').open(encoding='utf8') as f:
        expected = {r['id']: r['sha256'] for r in csv.DictReader(f, delimiter='\t')}
    for b in BOOKS:
        code = b['id']
        doc = fetch(cache, code + '.htm', ROOT + 'lsInfoR.do' + query(b))
        nodes, lines, sha = parse(b, doc)
        require(sha == expected[code], code + ' differs from sources.tsv')
        bodies = defaultdict(list)
        for row in lines:
            if nodes.get(row.addr()) == 'live':
                bodies[row.addr()].append(row.text)
        yield code, {k: '\n'.join(v) for k, v in bodies.items()}


def shortlist(data):
    inverted = defaultdict(list)
    items, coverage, candidates = {}, [], []
    for code, group in data:
        long_enough, marked = 0, 0
        for addr, text in group.items():
            form, labels = normal(text)
            if len(form) < 40:
                continue
            long_enough += 1
            marked += bool(labels)
            grams = {form[i:i+3] for i in range(len(form)-2)}
            overlap = Counter(other for g in grams for other in inverted[g])
            for other, common in overlap.items():
                older, count, tags, sha = items[other]
                if older == code or tags == labels:
                    continue
                score = (200 * common) // (count + len(grams))
                if score >= THRESHOLD:
                    candidates.append((other, addr, score, ','.join(sorted(tags-labels)) or '없음',
                                       ','.join(sorted(labels-tags)) or '없음', sha, digest(text)))
            items[addr] = (code, len(grams), labels, digest(text))
            for g in grams:
                inverted[g].append(addr)
        coverage.append((code, len(group), long_enough, marked))
    candidates.sort(key=lambda row: (-row[2], row[0], row[1]))
    require(any(a == 'P:81-3:4:0' and b == 'D:84:4:0' for a, b, *_ in candidates),
            'recovery comparison missing')
    return coverage, candidates


def output(data):
    counts, pairs = shortlist(data)
    print('Comparison:', len(counts), 'laws,', sum(x[1] for x in counts), 'address groups,',
          sum(x[2] for x in counts), 'eligible,', len(pairs), 'pairs to read')
    return {
        'mirror_coverage.tsv': table('law groups eligible marked', counts),
        'mirror_pairs.tsv': table('a b dice_floor only_a only_b sha_a sha_b', pairs)
    }


def deliver(tables, out):
    if out is not None:
        require(not out.exists() or not any(out.iterdir()), 'choose an empty output directory')
        out.mkdir(exist_ok=True, parents=True)
    for name, body in tables.items():
        if out is None:
            require((HERE / name).read_text(encoding='utf8') == body, name + ' changed')
        else:
            (out / name).write_bytes(body.encode('utf8'))


def arguments():
    p = argparse.ArgumentParser()
    p.add_argument('--cache', type=Path, default=HERE / '.cache')
    p.add_argument('--out', type=Path)
    return p.parse_args()


if __name__ == '__main__':
    args = arguments()
    deliver(output(corpus(args.cache)), args.out)
