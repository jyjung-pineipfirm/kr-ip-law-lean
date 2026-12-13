"""Create or compare the structural projection. Network is used only for uncached sources."""
import argparse
from collections import Counter
from pathlib import Path
from extract import BOOKS, LAWS, HERE, ROOT, digest, fetch, internal, parse, query, require, scan, tidy
import pct


def table(header, rows):
    body = ['\t'.join(map(str, row)) for row in rows]
    return '\n'.join([header.replace(' ', '\t'), *body])+'\n'


# Narrow evidence anchors. Re-check the provision and the operative phrase, not only its number.
ANCHORS = {
    'F:2:1:11': ['제203조제2항에 따른 보정명령', '100분의 50'],
    'F:3:1:9': ['제203조제2항에 따른 보정명령', '100분의 50'],
    'P:203:2:0': ['국어번역문을 함께 제출하지 아니할 수 있다'],
    'P:203:3:0': ['보정기간을 정하여 보정을 명하여야 한다'],
    'P:203:3:1': ['서면을 국내서면제출기간에 제출하지 아니한 경우'],
    'P:203:3:2': ['방식에 위반되는 경우'],
    'P:203:4:0': ['제3항에 따른 보정명령'],
    'U:41:0:0': ['제202조부터 제208조까지'],
    'Pr:114:3:0': ['제203조제3항제1호', '제2조제1항제11호'],
    'Ur:15:3:0': ['제203조제3항제1호', '제3조제1항제9호'],
    'Pr:114:1:0': ['별지 제57호서식'],
    'Pr:89:0:0': ['다른 규정이 있는 경우에는 그 규정에 따른다'],
    'F:8:1:1': ['제6조제2호 내지 제5호ㆍ제9호', '제10조제1항제10호'],
    'F:8:2:0': ['근로자의 날 제정에 관한 법률'],
    'F:8:15:0': ['다음 날이 경과하여 납부한'],
    'F:10:1:4': ['100분의 25', '송달료보다 적은', '취급료의 2배'],
    'F:10:3:1': ['item4(c)', '300 스위스프랑'],
    'F:10:1:6-2': ['제106조의14제5항', '45만원', '120만원'],
    'F:10:2:4': ['제106조의14제1항', '제106조의39제1항', '납부통지일부터 1월'],
    'Pr:106-14:5:0': ['작성이 시작된 이후에', '제출된 경우', '40bis.1'],
    'F:10:2:2': ['22월중 늦게 만료되는 날'],
    'Gr:68:0:0': ['영 제50조ㆍ제54조ㆍ제55조 또는 제60조제1항'],
    'Xr:10:0:0': ['영 제37조제4항'],
    'Wd:42:1:25-2': ['법 제114조제1호'],
    'Wr:56:5:0': ['제1항부터 제4항까지', '지리적표시의 등록 및 변경'],
    'W:114:1:8': ['지리적표시품'],
    'P:14:0:4': ['노동절 제정에 관한 법률'],
    'P:201:1:0': ['2년 7개월', '만료일 전 1개월', '만료일부터 1개월'],
    'U:35:1:0': ['2년 7개월', '만료일 전 1개월', '만료일부터 1개월'],
    'P:54:2:0': ['최초의 출원일부터 1년'],
    'T:46:2:0': ['최초의 출원일부터 6개월'],
    'D:51:2:0': ['최초의 출원일부터 6개월'],
    'T:60:1:0': ['출원공고일부터 30일'],
    'T:61:0:0': ['이의신청기간이 지난 후 30일'],
    'D:68:1:0': ['통지를 받은 날부터 3개월', '공고일부터 1년'],
    'Tr:91:1:0': ['14개월'],
    'Tr:91:2:0': ['18개월'],
    'D:199:2:0': ['5년마다'],
    'C:39:1:0': ['사망한 후 70년'],
    'C:44:0:0': ['다음 해부터'],
    'P:88:1:0': ['특허출원일 후 20년'],
    'T:83:1:0': ['10년'],
    'T:83:2:0': ['10년씩'],
}
# Historical controls for the four findings. For G:50, inspect the first paragraph
# of the article as the content witness. The reference itself is to the article.
FORMER = [
    ('A1','P','150428','20140121','12313','203:2:0','203:2:0','보정을 명하여야 한다'),
    ('A2','G','119117','20120101','23344','50:0:0','50:1:0','수탁자만으로 신청할 수 있다'),
    ('A3','F','95248','20090701','82','10:1:10','10:1:10','국제출원서류 또는 인용문헌의 사본교부신청료'),
    ('A4','Xd','85276','20080229','20678','37:4:0','37:4:0','과태료 징수절차는 지식경제부령으로 정한다'),
]


def former(cache, now, context):
    data = []
    for case, k, seq, day, number, target, witness, phrase in FORMER:
        book = dict(LAWS[k], seq=seq, effective=day, number=number)
        doc = fetch(cache, 'former-'+k+'.htm', ROOT+'lsInfoR.do'+query(book))
        old, lines, sha = parse(book, doc)
        dest, ref = k+':'+target, k+':'+witness
        content = '\n'.join(x.text for x in lines if x.addr() == ref)
        require(old[dest] == 'live' and phrase in content, case+' former role')
        if case == 'A1':
            require(any(x.addr() == 'P:203:2:1' and '국내서면제출기간내에 제출하지 아니한' in x.text
                        for x in lines), 'former non-filing condition')
        data.append((case, dest, day, number, old[dest], now.get(dest,'missing'),
                     int(phrase in content), int(phrase in '\n'.join(context.get(ref, []))),
                     ROOT+'lsInfoP.do'+query(book), sha))
    return data


# Only the named historical instruments are hashed. Later amendments to the list do not
# silently alter the page under investigation.
HISTORY = [
    ('G', '24044', ['제50조를 삭제한다', '일반적 경과조치']),
    ('F', '110', ['제6조 제목 외의 부분을 제1항으로', '같은 항 제10호를 삭제한다']),
    ('F', '410', ['제106조의14제5항에 따른 추가수수료', '제6호의3']),
    ('Pr', '379', ['40bis.1', '정정 부분이 제출된 경우']),
    ('P', '12753', ['제203조(서면의 제출)', '보정기간을 정하여 보정을 명하여야 한다']),
    ('Pr', '103', ['제114조제3항 중', '제203조제2항제1호', '제203조제3항제1호']),
    ('Ur', '104', ['제15조제3항 중', '제203조제2항제1호', '제203조제3항제1호']),
    ('Xd', '21440', ['제37조를 다음과 같이 한다', '과태료의 부과기준']),
    ('Wr', '234', ['제56조제1항 각 호 외의 부분', '같은 조 제4항을 삭제한다']),
    ('C', '21595', ['제105조의4(저작권신탁관리업자 회원의 권리)', '전자총회에 관한 사항']),
    ('L', '21134', ['노동절 제정에 관한 법률', '제14조제4호']),
    ('T', '20697', ['제60조제1항', '이미 출원공고된']),
    ('D', '20962', ['통지를 받은 날부터 3개월', '공고일부터 1년']),
]


def historical(cache):
    data = []
    for k, number, anchors in HISTORY:
        code = '000132' if k == 'L' else LAWS[k]['lsid']
        url = ROOT+'lsRvsDocListP.do?chrClsCd=010202&lsId='+code+'&lsRvsGubun=all'
        doc = fetch(cache, 'hist-'+k+'.html', url)
        heads = doc.xpath('//div[@class="subtit1"]')
        match = [h for h in heads if '제'+number+'호,' in h.text_content()]
        require(len(match) >= 1, k+' '+number)
        matches = []
        for h in match:
            body = tidy(h.getnext().getnext().text_content())
            if all(a in body for a in anchors):
                matches.append((k, tidy(h.text_content()), url, digest(body)))
        require(len(matches) == 1, k+' '+number+' historical anchors')
        data.extend(matches)
    return data


def assemble(cache):
    lines, nodes, lawdata = [], {}, []
    for b in BOOKS:
        k = b['id']
        doc = fetch(cache, k+'.htm', ROOT+'lsInfoR.do'+query(b))
        n, entries, sha = parse(b, doc)
        nodes.update(n)
        lines.extend(entries)
        count = Counter(v for key, v in n.items() if key.endswith(':0:0'))
        lawdata.append((k, b['name'], b['effective'], b['promulgated'], int(b['number']),
                        count['live'], count['deleted'], count['moved'], ROOT+'lsInfoP.do'+query(b), sha))
    context = {}
    for x in lines:
        context.setdefault(x.addr(), []).append(x.text)
    evidence = []
    for key, anchors in ANCHORS.items():
        content = '\n'.join(context[key])
        require(all(a in content for a in anchors), key + ' anchors changed')
        evidence.append((key, digest(content)))
    roles = []
    for key in ('P:203:2:0', 'P:203:3:0'):
        body = '\n'.join(context[key])
        roles.append((key, int('보정을 명하여야' in body), int('함께 제출하지 아니할 수 있다' in body)))
    refs, skips = scan(lines)
    pct_nodes, pct_refs, wipo = pct.collect(cache, lines)
    require(not set(nodes).intersection(pct_nodes), 'duplicate treaty key')
    nodes.update(pct_nodes)
    refs.extend(internal(lines))
    refs.extend(pct_refs)
    for src, row, offset, text, mode, target in refs:
        require(nodes.get(src) == 'live', f'bad source {src}')
        require('\t' not in text and '\n' not in text, target)
    print(len(lawdata), 'laws,', len(nodes), 'nodes,', len(refs)-len(pct_refs), 'domestic,',
          len(pct_refs), 'PCT,', len(wipo), 'WIPO pages,', sum(skips.values()), 'excluded')
    return {
        'sources.tsv': table('id name effective promulgated number live deleted moved url sha256', lawdata),
        'former.tsv': table('case target effective number old current phrase_then phrase_now url sha256',
                            former(cache, nodes, context)),
        'history.tsv': table('id instrument url sha256', historical(cache)),
        'wipo.tsv': table('id url sha256', wipo),
        'nodes.tsv': table('address status', sorted(nodes.items())),
        'references.tsv': table('source row offset citation rule target', refs),
        'anchors.tsv': table('address sha256', evidence),
        'roles.tsv': table('address order translation_exception', roles),
        'excluded.tsv': table('id reason count', [(k, r, n) for (k, r), n in sorted(skips.items())]),
    }


if __name__ == '__main__':
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument('--cache', default=HERE / '.cache', type=Path)
    args.add_argument('--out', type=Path, help='Write a new projection into a separate empty directory')
    opt = args.parse_args()
    outputs = assemble(opt.cache)
    if opt.out:
        opt.out.mkdir(parents=True, exist_ok=True)
        require(not any(opt.out.iterdir()), 'choose an empty output directory')
        for name, text in outputs.items():
            (opt.out/name).write_text(text, encoding='utf8', newline='\n')
    else:
        changed = [name for name, text in outputs.items() if text != (HERE/name).read_text('utf8')]
        require(not changed, 'sources/projection differ: '+', '.join(changed))
        print(f'All {len(outputs)} projection files match.')
