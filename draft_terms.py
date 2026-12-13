"""Generate review questions, never automatic corrections, from the full body text."""
from collections import defaultdict
import re

from draft_read import table


# One conservative pattern for abbreviations, not the full Korean grammar.
SHORT = re.compile(r'이하\s*[^“()]{0,15}“([가-힣]{4,})”(?:이)?라\s*한다')
END = re.compile(r'(에게서|에게|으로부터|로부터|으로|로|에서의|에서|와|과|는|을|를|은|이|가|의|에|에도|에만|도|만)$')
WORD = re.compile(r'[가-힣]{3,}')


def term_pairs(lines):
    defined = defaultdict(dict)
    words = defaultdict(list)
    for key, place, text in lines:
        for t in SHORT.findall(text):
            defined[key].setdefault(t,place)
        for token in WORD.findall(text):
            words[token].append((key,place))
    results = defaultdict(dict)
    for w, places in words.items():
        # Compare actual spellings both with and without ㅅ as final consonant,
        # keeping the first and last syllable and every other syllable unchanged.
        for i, c in enumerate(w[1:-1],1):
            if (ord(c)-0xac00)%28 == 19:
                short = w[:i]+chr(ord(c)-19)+w[i+1:]
                if short in words:
                    for key,at in places:
                        results['ㅅ',w,short,words[short][0][1]][at] = w
        if len(w) < 4:
            continue
        for stem in sorted({w, END.sub('',w)}):
            if len(stem) < 4:
                continue
            for key,at in places:
                if stem in defined[key]:
                    continue
                for sample,source in defined[key].items():
                    if (len(sample)==len(stem) and sample[0]==stem[0] and sample[-1]==stem[-1] and
                            sum(c!=d for c,d in zip(sample,stem))==1):
                        results['약칭',stem,sample,source][at] = w
    return [(kind,term,other,src,next(iter(v)),len(v))
            for (kind,term,other,src),v in sorted(results.items())]


def render(laws):
    lines = ((k,f'{x.addr()}.{x.row}',x.text) for k,body in laws.items() for x in body)
    return table('test observed comparison basis firstRow distinctRows',term_pairs(lines))
