"""Render the local, self-contained review from the checked evidence and dispositions."""
from collections import defaultdict
from csv import DictReader
from html import escape as esc
from pathlib import Path
import argparse
import re

ROOT = Path(__file__).resolve().parent
CATEGORIES = ['서식','관련 규정','기관 안내','검토 유보','대조 사례','PDF 표시']
GUIDES = {'annual':'국문 연차등록', 'trade':'영문 상표', 'faq':'영문 상표 FAQ',
          'enfaq':'영문 수수료 FAQ','design':'영문 디자인','patfee':'영문 특허 요금표',
          'desfee':'영문 디자인·상표 요금표'}


def data(name):
    with (ROOT/(name+'.tsv')).open(encoding='utf8',newline='') as f:
        return list(DictReader(f,delimiter='\t'))


def link(url,label,cls=''):
    if not url.startswith('https://'):
        raise ValueError(url)
    return f'<a href="{esc(url)}" class="{cls}" target="_blank" rel="noreferrer noopener">{esc(label)}</a>'


def date_label(day):
    return '.'.join((day[:4],day[4:6],day[6:8]))


def proof_text():
    model = '\n\n'.join((ROOT/n).read_text(encoding='utf8') for n in ('Drafting.lean','DraftLayout.lean'))
    out = {}
    for m in re.finditer(r'^theorem (\w+)[\s\S]+?(?=\n\n(?:\S)|\Z)',model,re.M):
        out[m[1]] = m[0].rstrip()
    return out


def loc(s):
    if ':' not in s:
        return s
    _,*v = s.split(':')
    return ''.join('제'+a.split('-')[0]+u+('의'+a.split('-')[1] if '-' in a else '')
                   for a,u in zip(v,'조항호') if a != '0')


def render():
    items = data('draft_review')
    ann = {r['flSeq']:r for r in data('draft_annex')}
    hwp = {r['pdfFile']:r['hwpUrl'] for r in data('draft_dual')}
    laws = {r['id']:r for r in data('sources')}
    pins = {r['id']:r for r in data('draft_pins')}
    ev = defaultdict(list)
    other = defaultdict(list)
    for r in data('draft_evidence'):
        ev[r['case']].append(r)
    for r in data('draft_companion'):
        other[r['case']].append(r)
    portal = defaultdict(list)
    for r in data('draft_portal'):
        for key in r['cases'].split():
            portal[key].append(r)
    special = defaultdict(list)
    for r in data('draft_markers'):
        if r['different']=='1':
            short = laws[r['targetLaw']]['name']
            special['S09'].append((r['lawUrl'],short+' '+loc(r['locator'])))
            special['S09'].append((r['pdfUrl'],r['label'].replace('별지제','별지 제')))
    for r in data('draft_headings'):
        if not r['hwpUrl']:
            continue
        if r['different']=='1':
            special['S09'].extend([(laws[r['id']]['url'],'특허법 시행규칙 제50조제4항제2호'),
                                   (r['pdfUrl'],'일본어 특허증 PDF')])
        special['S09'].append((r['hwpUrl'],r['label'].replace('별지제','별지 제')+' HWP'))
    for r in data('draft_demand'):
        if r['kind']!='PDF 문자층':
            special['V01'].append((r['url'],r['kind']+' · '+r['locator'].replace('164173957 p.3','제51호 3쪽')))
    for r in data('draft_page_history'):
        label = r['locator']
        if r['kind']=='시행본 PDF':
            label = date_label(label[:8])+' 시행본 · 3쪽'
        special[r['case']].append((r['url'],label))
    gazette = defaultdict(list)
    for r in data('draft_gazette'):
        gazette[r['case']].append(r)
    historic = {r['locator']:r for r in data('draft_gazette_panels')}
    positions = data('draft_layout')
    for r in sorted(positions,key=lambda x:(x['flSeq'] not in {
            '164173367','164173379','164174663','164992671','164984857'},x['crossing']!='1')):
        short = laws[r['id']]['name'].removesuffix(' 시행규칙')
        number = r['title'].split(']')[0].replace('[별지 ','').replace('서식','')
        hit = '교차' if r['crossing']=='1' else '대조'
        special['V02'].append((r['url'],short+' '+number+' · '+hit))
    previews = defaultdict(list)
    for r in data('draft_previews'):
        previews[r['case']].append(r)
    proof = proof_text()
    counts = {k:sum(x['area']==k for x in items) for k in CATEGORIES}
    groups = {'전체': len(items), **counts}
    tabs = ''.join(f'<button data-cat="{k}" aria-pressed="{str(k=="전체").lower()}">{k} <b>{v}</b></button>'
                   for k,v in groups.items())

    def doc(fl, page):
        return ann[fl]['url']+f'#page={page}'

    def panels(key):
        parts = []
        for r in previews[key]:
            title = link(doc(r['flSeq'],r['page']),r['caption'])
            photo = (f'<img width="{r["width"]}" height="{r["height"]}" alt="{esc(r["caption"])}" '
                     f'src="data:image/png;base64,{r["png"]}">')
            parts.append('<div class="panel"><div>'+title+'</div>'+photo+'</div>')
        if not parts:
            return ''
        return ('<div class="panels"><h3>국가법령정보센터 공개 PDF 발췌</h3>'+
                ''.join(parts)+'</div>')

    def gazette_panels(key):
        if not gazette[key]:
            return ''
        parts = []
        for r in gazette[key]:
            tag = r['locator']
            size = int(r['bytes'])/1_000_000
            title = link(r['url'],r['date']+' · '+tag+f' ({size:.1f} MB)')
            pic = historic.get(tag)
            photo = ''
            if pic:
                photo = (f'<img width="{pic["width"]}" height="{pic["height"]}" alt="{esc(tag+" "+r["reading"])}" '
                         f'src="data:image/png;base64,{pic["png"]}">')
            parts.append('<div class="panel"><div>'+title+' · '+esc(r['reading'])+'</div>'+photo+'</div>')
        return ('<details class="gaz"><summary>공포 당시 관보 확인 · '+str(len(parts))+
                '쪽</summary><p>자료명 링크를 누르면 관보 전체 PDF를 내려받습니다. 쪽수는 원본에 표시된 번호입니다.</p>'+
                ''.join(parts)+'</details>')

    def references(key):
        records = ev[key]
        focus = special[key][:]
        if key == 'S08':
            focus.extend((doc(fl,p),label) for fl,p,label in [
                ('164173749',7,'영문 7쪽 (ii)'),('164173749',8,'영문 8쪽 (ii)'),
                ('164173799',8,'국문 8쪽 (iii)'),('164173845',8,'일문 8쪽 (iii)')])
            focus.append((next(r['url'] for r in records if r['locator']=='RO/101 p.8'),'WIPO 8쪽 (iii)'))
            focus.append((portal[key][0]['sampleUrl']+'#page=8','민원서식 작성예제 8쪽 (iii) · 2012년'))
        refs, matched = [], set()
        for url,label in focus:
            refs.append('<li>'+link(url,label,'mainref')+'</li>')
            matched.add(url)
        docs = set()
        for r in sorted(records,key=lambda x:('PDF' in x['kind'] and 'main' != ann[x['locator'].split()[0]]['edition'],)):
            url,k,a = (r[t] for t in ('url','kind','locator'))
            label = a
            tail = ''
            if k == 'PDF·HWP':
                fl,p = a.split(' ',1)
                entry = ann[fl]
                old = entry['edition'] != 'main'
                short = entry['title'].split(']')[0].lstrip('[').replace('서식','')
                date = (re.search(r'efYd=(\d+)', pins[entry['id']+'-'+entry['edition']]['url'])[1]
                        if old else laws[entry['id']]['effective'])
                label = f'{short} · {p.split(".")[-1]}쪽 · {date_label(date)}'
                if fl not in docs:
                    tail = link(hwp[fl],'HWP','hwp')
                    docs.add(fl)
            elif k in ('본칙','편집주'):
                label = laws[a.split(':')[0]]['name']+' '+loc(a)
            elif k == '개정문':
                label = laws[a.split('#')[0]]['name']+' 개정문 제'+a.split('#')[1]+'호'
            elif k == '안내':
                label = GUIDES[a.split()[0]]
            elif k == '번호':
                label = {'Vd 140766':'제정 시행본','Vd 177139':'2015년 시행본','Vd current':'현행 시행본',
                         'nowCopyright':'현행 시행본','nextCopyright':'2027.01.01 시행 예정본'}[a]
            elif k == 'WIPO':
                if url in matched:
                    continue
                label = 'WIPO · '+a
            if k == 'PDF·HWP' and url in matched:
                if tail:
                    refs.append('<li>'+link(hwp[fl],label+' HWP','hwp')+'</li>')
                continue
            if (label,url) in matched:
                continue
            matched.add((label,url))
            refs.append('<li>'+link(url,label)+tail+'</li>')
        extras = ''.join('<li>'+link(r['url'],r['kind']+' · '+r['locator'])+'</li>' for r in other[key])
        first = 6 if len(refs)>8 else len(refs)
        more = ('<details class="extra"><summary>다른 근거 '+str(len(refs)-first)+
                '개</summary><ul class="refs">'+''.join(refs[first:])+'</ul></details>') if len(refs)>first else ''
        downloads = []
        for row in portal[key]:
            fl = row['pdfFile']
            form = ann[fl]['title'].split(']')[0].lstrip('[')
            section = link(row['searchUrl'],laws[ann[fl]['id']]['name']+' '+form)+link(row['fileUrl'],'HWP','hwp')
            if row['sampleUrl'] and key in ('S02','S04','S08'):
                section += ' '+link(row['sampleUrl'],'작성예제 · '+('2012' if key=='S08' else '2016'))
            downloads.append('<li>'+section+'</li>')
        public = ('<details class="extra"><summary>지식재산처 민원서식에서 확인</summary><ul class="refs">'+
                  ''.join(downloads)+'</ul></details>') if downloads else ''
        return '<ul class="refs">'+''.join(refs[:first])+'</ul>'+public+more+(
            '<details class="extra"><summary>개정 당시 별도 게시 자료</summary><ul class="refs">'+extras+'</ul></details>'
            if extras else '')

    def entry(row):
        key = row['id']
        area = row['area']
        category = CATEGORIES.index(area)
        title,place,law,status,observation,action,limit = (esc(row[k]) for k in (
            'title','place','law','status','observation','action','limit'))
        names = row['proofs'].split()
        proof_blocks = ''.join(
            '<details class="th"><summary><code>'+p+'</code></summary><pre tabindex="0">'+esc(proof[p])+'</pre></details>'
            for p in names if p != '-')
        pk = ('<p class="muted">이 사례는 한국어 문맥을 읽고 판정했다.</p>' if not proof_blocks else
              f'<details class="proof"><summary>Lean 정리 {len(names)}개 보기</summary>{proof_blocks}</details>')
        label = ['정비안','정비안','안내 개선안','다음 검토','판정','표시 개선안'][category]
        return f'''<details class="case c{category}" id="{key}" data-area="{area}" data-priority="{row['priority']}">
<summary class="row">
<span class="id">{key}</span>
<span class="name"><span class="context">{area} <i>·</i> {law}</span><strong>{title}</strong></span>
<span class="stamp">{status}</span><span class="arrow" aria-hidden="true"></span>
</summary>
<div class="inside">
<div class="where">{place}</div>
<div class="detailgrid"><div><h3>확인한 차이</h3><p>{observation}</p><h3>{label}</h3><p>{action}</p>
<h3>해석 범위</h3><p>{limit}</p></div>
<div class="evidence"><h3>원문 대조</h3>{references(key)}</div></div>
{panels(key)}{gazette_panels(key)}{pk}<div class="bookmark"><a href="#{key}" aria-label="{key} 바로가기">#{key} 바로가기</a></div>
</div></details>'''
    body = '\n'.join(entry(x) for g in CATEGORIES for x in items if x['area']==g)
    count = counts['서식']+counts['관련 규정']
    page = TEMPLATE.replace('%%TABS%%',tabs).replace('%%BODY%%',body)
    page = page.replace('%%TOTAL%%',str(len(items))).replace('%%FINDINGS%%',str(count))
    page = page.replace('%%LEAN%%',str(len(proof))).replace('%%GUIDES%%',str(counts['기관 안내']))
    return page.replace('%%SHEET%%',esc(doc('164173749',8))).replace(
        '%%WIPO%%',esc(next(r['url'] for r in ev['S08'] if r['locator']=='RO/101 p.8')))


TEMPLATE = r"""<!doctype html>
<html lang="ko">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="color-scheme" content="light">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; img-src data:; style-src 'unsafe-inline'; script-src 'unsafe-inline'; base-uri 'none'; form-action 'none'">
<title>산업재산권 법령 정비 후보 | 서식과 개정 이력 대조</title>
<style>
:root{--ink:#132f35;--muted:#52666c;--line:#d7e0e0;--a:#04665b;--warn:#a54121;--white:#fff;--bg:#f5f7f5}
*{box-sizing:border-box}
[hidden]{display:none!important}
body{margin:0;color:var(--ink);background:var(--bg);font:16px/1.68 "Pretendard","Apple SD Gothic Neo","Malgun Gothic",sans-serif;letter-spacing:-.025em;word-break:keep-all;overflow-wrap:anywhere}
button,input{font:inherit;letter-spacing:inherit;color:inherit}
button,summary{cursor:pointer}
a{color:var(--a);text-underline-offset:3px;text-decoration-thickness:1px}
a:hover{color:#933a20}
:focus-visible{outline:3px solid #367cd0;outline-offset:3px}
h1,h2,h3,p,ul,figure{margin:0}
header,main,footer{width:min(1130px,92vw);margin:auto}
header,footer,.between{display:flex;align-items:center;justify-content:space-between;gap:14px}
header{padding:22px 0 18px;font-size:14px;font-weight:700;border-bottom:1px solid #cdd7d5}
header>div{display:flex;gap:12px;align-items:center}
.brand{display:inline-flex;align-items:center;gap:8px}
.mark{display:inline-block;width:12px;height:17px;border:2px solid var(--a);box-shadow:4px 4px 0 #abc9c0;transform:translateY(-2px);margin-right:4px}
.date,.muted{color:var(--muted);font-size:14px;font-weight:400}
.local{font-size:12px;padding:2px 8px;border:1px solid #b3c6c1;border-radius:6px;color:var(--a)}
.hero{padding:43px 0 34px;display:grid;grid-template-columns:1.07fr 1fr;align-items:center;gap:5%}
.eyebrow{font-weight:700;color:var(--a);font-size:13px;letter-spacing:.025em}
h1{margin:8px 0 15px;font-size:clamp(29px,3vw,42px);letter-spacing:-.055em;line-height:1.3}
.lede{max-width:505px;line-height:1.75;color:#415b5d}
.statline{display:flex;gap:24px;margin-top:19px}
.statline div{display:flex;gap:8px;align-items:baseline}
.statline b{font:700 27px/1.4 Arial,sans-serif;font-variant-numeric:tabular-nums}
.statline span{font-size:14px;color:var(--muted)}
figure{padding:22px 26px;background:#fff;border:1px solid #c6d4d1;border-radius:14px;box-shadow:0 5px 14px #123e3410;min-width:0}
figcaption{font-size:15px;font-weight:700}
figcaption a{font-size:13px}
.vs{display:grid;grid-template-columns:1.85fr repeat(5,1fr);gap:6px;margin:14px 0;align-items:center;text-align:center}
.vs>span{color:var(--muted);font-size:12px;letter-spacing:.01em}
.vs .rowlabel{text-align:left;font-weight:700;font-size:14px;color:var(--ink)}
.vs a small{display:block;font:11px/1.45 Arial,sans-serif;color:#4b6869}
.vs div{background:#f4f6f5;padding:7px 0 6px;font:18px/1.2 Georgia,serif;border-radius:6px;border:1px solid transparent}
.vs small{display:block;font:12px/1.5 Arial,sans-serif;color:#566b70}
.vs .bad{color:var(--warn);background:#fff0e8;border-color:#e8bb9e;font-weight:bold}
.vs .ok{color:#07584b;background:#e0f4ed;border-color:#a1d9c5;font-weight:bold}
.vs .bad small,.vs .ok small{color:inherit}
.note{font-size:13px;line-height:1.62;color:#53686a}
.note b{color:var(--warn)}
.scope{padding:13px 16px;background:#ebf0ed;border-radius:8px;color:#455c5d;font-size:14px;line-height:1.7}
.scope strong{color:var(--ink)}
.catalog{display:flex;align-items:center;justify-content:space-between;gap:14px;margin:33px 0 12px}
h2{font-size:23px;line-height:1.4}
#count{font-weight:400;color:var(--muted);font-variant-numeric:tabular-nums;font-size:15px;margin-left:6px}
.search{display:flex;gap:8px;align-items:center}
.search label{font-size:14px;font-weight:bold}
input[type=search]{appearance:none;border:1px solid #adbfbd;width:295px;max-width:100%;background:white;border-radius:8px;padding:9px 13px;font-size:15px;min-width:0}
input::placeholder{color:#657679}
button{border:1px solid var(--line);background:#fff;padding:7px 12px;border-radius:7px;font-size:14px;min-height:39px}
button:hover{border-color:var(--a)}
.tabs,.tools{display:flex;align-items:center;gap:6px;flex-wrap:wrap}
.tabs b{font:normal 13px Arial;color:#55696a}
.tabs [aria-pressed=true]{background:var(--ink);color:white;border-color:var(--ink)}
.tabs [aria-pressed=true] b{color:#dae6e4}
.controls{margin-bottom:15px;flex-wrap:wrap}
.tools{gap:12px;font-size:14px}
.tools label{display:flex;gap:6px;align-items:center;cursor:pointer}
input[type=checkbox]{width:16px;height:16px;margin:0;accent-color:var(--a)}
.tools button{background:transparent;color:var(--a);border-color:transparent;padding:3px;font-size:14px}
.tools button:hover{text-decoration:underline}
#results{border:1px solid #cdd9d7;border-radius:12px;background:#fff;overflow:hidden}
.case{border-top:1px solid var(--line);scroll-margin-top:20px;--color:#076559;--light:#e8f4ef}
.case:first-child{border-top:0}
.case.c1{--color:#44568e;--light:#eff1f9}
.case.c2{--color:#804012;--light:#f9efe2}
.case.c3,.case.c4{--color:#506367;--light:#eff2f3}
.case.c5{--color:#6c4474;--light:#f3edf6}
.panels{margin:18px 0 15px;padding:14px 17px;background:#f7f8f8;border:1px solid #dce6e4;border-radius:8px}
.panel{break-inside:avoid;margin-top:9px;font-size:14px}
.gaz{margin-top:15px;padding:11px 15px;border:1px solid #d7e1de;background:#fff;border-radius:8px;font-size:14px}
.gaz>summary{color:#2a5c56;font-weight:700}
.gaz>p{font-size:13px;color:var(--muted);margin-top:8px}
.gaz .panel{padding-top:7px;border-top:1px solid #e6eae9}
.gaz .panel img{margin-bottom:5px}
.panel img{display:block;max-width:100%;width:auto;height:auto;background:#fff;border:1px solid #d9e0de;margin:7px 0 12px}
#V02 .panel img{width:min(100%,555px)}
#S09 .panels .panel img{width:min(100%,625px)}
.row{display:grid;grid-template-columns:60px minmax(0,1fr) auto 17px;gap:20px;align-items:center;padding:17px 25px;list-style:none}
.row::-webkit-details-marker{display:none}
.row:hover{background:#f8faf9}
.id{display:inline-block;font:600 15px/1.2 ui-monospace,Consolas,monospace;letter-spacing:.035em;color:var(--color)}
.name{display:grid;gap:2px}
.context{font-size:13px;color:#556a6b}
i{font-style:normal;padding:0 2px}
.name strong{font-size:17px;line-height:1.52;letter-spacing:-.032em}
.stamp{color:var(--color);background:var(--light);border-radius:6px;font-size:13px;padding:3px 9px}
.arrow{display:block;width:9px;height:9px;border-right:1.7px solid #4d6565;border-bottom:1.7px solid #4d6565;transform:rotate(45deg);margin:0 0 5px 4px}
.case[open]{box-shadow:inset 4px 0 var(--color)}
.case[open] .arrow{transform:rotate(225deg);margin-top:9px}
.case[open] .name strong{color:var(--color)}
.inside{padding:0 32px 23px 105px}
.where{font-size:14px;color:#466163;padding-bottom:12px;border-bottom:1px solid var(--line)}
.detailgrid{display:grid;grid-template-columns:1.4fr 1fr;gap:35px;font-size:15px}
.detailgrid h3{font-weight:700;color:#526767;font-size:13px;margin:15px 0 3px}
.evidence{min-width:0}
.refs{list-style:none;padding:0;margin:4px 0 0;font-size:14px;line-height:1.5;display:grid;gap:7px}
.refs a{display:inline-block}
.hwp{margin-left:6px;font-size:12px}
.mainref{font-weight:700}
.proof,.extra{margin-top:15px;font-size:14px}
.proof{padding:11px 15px;border-radius:8px;background:#f2f6f5}
.proof>summary,.extra>summary{color:#2a5c56;font-weight:700}
.th{margin:8px 0 3px}
.th summary{color:#294c4b}
code,pre{font-family:"Cascadia Mono",Consolas,monospace;letter-spacing:0;overflow-wrap:anywhere;word-break:break-all}
pre{font-size:14px;white-space:pre-wrap;background:#183337;color:#ecf5f1;margin:8px 0;padding:14px 17px;line-height:1.65;border-radius:6px}
.bookmark{font-size:13px;text-align:right;margin-top:10px}
#empty{text-align:center;padding:40px 20px;color:var(--muted)}
#empty button{margin-top:16px}
footer{margin:24px auto 40px;font-size:13px;color:var(--muted);align-items:start}
footer p{max-width:880px}
footer a{white-space:nowrap}
@media(max-width:970px){
.hero{gap:3%;padding:30px 0}
.statline{gap:13px;flex-wrap:wrap}
.statline div{gap:5px}
.statline span{font-size:13px}
figure{padding:19px}
.detailgrid{grid-template-columns:1.25fr 1fr;gap:22px}
.inside{padding-left:72px}
.row{grid-template-columns:34px minmax(0,1fr) auto 15px;padding:17px 19px;gap:18px}
}
@media(max-width:780px){
.hero{grid-template-columns:100%;gap:22px}
.lede{max-width:none}
.statline{gap:19px}
.catalog{margin:25px 0 12px;display:grid;gap:10px}
.search input{width:100%;flex:1}
.search label{display:none}
.search{width:100%}
.catalog{grid-template-columns:minmax(0,1fr)}
.detailgrid{grid-template-columns:100%;gap:3px}
.inside{padding:0 20px 18px}
footer{flex-direction:column-reverse}
}
@media(max-width:535px){
header{font-size:13px;padding:14px 0}
header>div{gap:6px}
.date{font-size:12px}
.local{font-size:11px;padding:1px 5px}
.hero{padding:20px 0}
.eyebrow{font-size:12px}
h1{font-size:28px}
.lede,.detailgrid{font-size:15px}
.statline{gap:15px;margin-top:12px}
.statline b{font-size:22px}
.statline span{font-size:12px}
figure{padding:15px 12px}
figcaption{font-size:14px}
.vs{gap:4px;grid-template-columns:1.5fr repeat(5,1fr)}
.vs .rowlabel{font-size:12px}
.vs div{font-size:17px}
.scope{font-size:13px}
.tabs{gap:5px}
.tabs button{padding:6px 10px;min-height:35px;font-size:13px}
.controls{gap:3px;margin-bottom:8px}
.row{grid-template-columns:minmax(0,1fr) auto 11px;gap:4px 10px;padding:14px 15px 16px}
.name{grid-column:1/-1;grid-row:2}
.name strong{font-size:16px}
.stamp{font-size:12px}
.id{font-size:14px}
.context{font-size:12px}
.inside{padding:0 16px 17px}
.where{font-size:13px}
.proof{padding:9px 11px}
code,pre{font-size:12px}
}
@media print{
body{background:#fff;font-size:11pt}
header,main,footer{width:100%}
.tools,.tabs,.search,.arrow,.bookmark,.proof,.extra,footer>a,.hero figcaption a{display:none}
.case{break-inside:avoid}
.catalog{margin:6mm 0}
.row{display:flex;gap:5mm;padding:3mm 4mm}
.inside{padding:0 4mm 4mm}
.detailgrid{grid-template-columns:1.4fr 1fr;font-size:10pt}
.refs{font-size:9pt}
figure{box-shadow:none}
.hero{padding:5mm 0}
h1{font-size:19pt}
a{color:var(--ink)}
}
</style>

</head>
<body id="top">
<header><span class="brand"><span class="mark" aria-hidden="true"></span>산업재산권 법령 연구</span>
<div><span class="date">2026. 12. 13. 기준</span><span class="local">검토본</span></div></header>
<main>
<section class="hero" aria-labelledby="head">
<div>
<p class="eyebrow">제1.1판 후속 조사　/　서식과 개정 이력</p>
<h1 id="head">산업재산권 법령 정비 후보</h1>
<p class="lede">47개 법령과 별표·서식 598개를 살펴 누락된 용지, 서로 다른 기재 지시, 개정 뒤에 남은 문구를 찾았습니다. 기관 안내에서 발견한 차이는 따로 분류했습니다.</p>
<div class="statline">
<div><b>%%FINDINGS%%</b><span>정비 후보</span></div>
<div><b>%%GUIDES%%</b><span>기관 안내</span></div>
<div><b>%%LEAN%%</b><span>Lean 정리</span></div>
</div>
</div>
<figure>
<figcaption class="between">PCT 국제출원서 8쪽 대조<a href="#S08">S08 근거 보기 ↓</a></figcaption>
<div class="vs" role="group" aria-label="영문 8쪽은 7쪽과 같은 ii, WIPO 8쪽은 iii">
<span>서식</span><span>6쪽</span><span>7쪽</span><span>8쪽</span><span>9쪽</span><span>10쪽</span>
<a class="rowlabel" href="%%SHEET%%" target="_blank" rel="noopener noreferrer">국내 영문<small>제41호</small></a>
<div>i<small>211</small></div><div>ii<small>212</small></div><div class="bad">ii<small>212</small></div><div>iv<small>214</small></div><div>v<small>215</small></div>
<a class="rowlabel" href="%%WIPO%%" target="_blank" rel="noopener noreferrer">WIPO<small>RO/101</small></a>
<div>i<small>211</small></div><div>ii<small>212</small></div><div class="ok">iii<small>213</small></div><div>iv<small>214</small></div><div>v<small>215</small></div>
</div>
<p class="note">로마 숫자는 선언서 번호, 아래 숫자는 시행세칙 조 번호입니다. <b>우선권 주장 자격 선언서 (iii)</b> 자리에 (ii)가 한 번 더 실렸습니다.</p>
</figure>
</section>
<p class="scope"><strong>읽는 법</strong>　정비 후보는 서식 9개와 관련 규정 6개 유형입니다. PDF 표시 2개 유형, 기관 안내, 유보한 판단, 대조 사례는 따로 분류했습니다. Lean은 추출한 값과 정해 둔 조건의 관계를 검증합니다. 법적 효과나 개별 사건의 기한은 별도 검토가 필요합니다.</p>
<section aria-labelledby="cat">
<div class="catalog"><h2 id="cat">항목별 대조 <span id="count" aria-live="polite">%%TOTAL%% / %%TOTAL%%</span></h2>
<div class="search"><label for="q">찾기</label><input id="q" type="search" placeholder="법령명, 서식 번호, 키워드" aria-label="법령명, 서식 번호, 키워드로 찾기" autocomplete="off"><button id="clear">초기화</button></div></div>
<div class="between controls">
<div class="tabs" role="group" aria-label="유형별 필터">%%TABS%%</div>
<div class="tools"><label><input id="urgent" type="checkbox">우선 검토만</label><button type="button" id="toggle" aria-controls="results">모두 펼치기</button></div>
</div>
<noscript><p>검색과 필터는 자바스크립트가 필요합니다. 아래 각 항목은 직접 펼칠 수 있습니다.</p></noscript>
<div id="results">
%%BODY%%
<div id="empty" hidden><p>조건에 맞는 항목이 없습니다.</p><button id="reset">전체 항목 보기</button></div>
</div>
</section>
</main>
<footer>
<p>화면의 원문 발췌는 국가법령정보센터와 대한민국 전자관보에서 가져왔습니다. PDF와 HWP 원문 링크는 인터넷에 연결되며 파일을 내려받을 수 있습니다. 우선 검토 표시는 서식 사용과 권리행사에 혼선을 줄 가능성 등을 기준으로 붙인 편집상 판단입니다. 조사 및 인용 방법은 함께 제공한 TEXT-METHOD.md에 적었습니다.</p>
<a href="#top">맨 위로 ↑</a>
</footer>
<script>
'use strict';
const byId = id=>document.getElementById(id);
const entries = [...document.querySelectorAll('.case')];
const tabs = [...document.querySelectorAll('[data-cat]')];
const q = byId('q'), urgent = byId('urgent');
let active = '전체';
const clean = s=>s.normalize('NFKC').toLowerCase().replace(/[\s·()_\-]/g,'');
const indexed = entries.map(el=>clean(el.textContent));
const shown = ()=>entries.filter(x=>!x.hidden);
function toggleText(){
  const list=shown(), control=byId('toggle');
  control.disabled=!list.length;
  control.textContent=list.length && list.every(x=>x.open)?'모두 접기':'모두 펼치기';
}
function refresh(){
  const words=q.value.split(/\s+/).map(clean).filter(Boolean);
  tabs.forEach(b=>b.setAttribute('aria-pressed', b.dataset.cat===active?'true':'false'));
  entries.forEach((el,i)=>{
    el.hidden=!((active==='전체'||el.dataset.area===active)&&(!urgent.checked||el.dataset.priority==='1')&&words.every(w=>indexed[i].includes(w)));
  });
  const n=shown().length;
  byId('count').textContent=n+' / '+entries.length;
  byId('empty').hidden=n!==0;
  toggleText();
}
function reset(collapse){
  q.value='';urgent.checked=false;active='전체';
  if(collapse)entries.forEach(x=>x.open=false);
  refresh();
}
function jump(){
  const id=location.hash.slice(1);
  const el=entries.find(x=>x.id===id);
  if(!el)return;
  if(el.hidden)reset(false);
  el.open=true;
  requestAnimationFrame(()=>el.scrollIntoView({block:'start'}));
}
tabs.forEach(b=>b.addEventListener('click',()=>{active=b.dataset.cat;refresh()}));
entries.forEach(x=>x.addEventListener('toggle',toggleText));
q.addEventListener('input',refresh);
urgent.addEventListener('change',refresh);
for(const id of ['reset','clear'])byId(id).addEventListener('click',()=>{reset(true);q.focus()});
byId('toggle').addEventListener('click',()=>{
  const list=shown(), state=list.some(el=>!el.open);
  list.forEach(el=>el.open=state);toggleText()
});
document.querySelectorAll('a[href^="#"]').forEach(a=>a.addEventListener('click',()=>{
  if(a.getAttribute('href')===location.hash)jump()
}));
let saved=[];
window.addEventListener('beforeprint',()=>{saved=shown().filter(x=>!x.open);saved.forEach(x=>x.open=true)});
window.addEventListener('afterprint',()=>{saved.forEach(x=>x.open=false);saved=[]});
window.addEventListener('hashchange',jump);
refresh();jump();
</script>
</body>
</html>
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,help='Create a new file instead of verifying REVIEW.html')
    a = parser.parse_args()
    doc = render()
    if a.out:
        with a.out.open('x',encoding='utf8',newline='\n') as f:
            f.write(doc)
    elif (ROOT/'REVIEW.html').read_text(encoding='utf8') != doc:
        raise SystemExit('REVIEW.html differs')
    print('OK',doc.count('class="case '),'cases',len(proof_text()),'theorems')


if __name__ == '__main__':
    main()
