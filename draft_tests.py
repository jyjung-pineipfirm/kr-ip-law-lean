"""Local regression checks. No network, user files or provider credentials needed."""
from collections import Counter, defaultdict
from datetime import date, timedelta
from base64 import b64decode
from hashlib import sha256
import re
import unittest
from urllib.parse import urlsplit

from lxml import html

import draft_calendar as dc
from draft_read import gaps, label, visible_labels
from draft_layout import cross, source_law
from draft_sources import SELECT, PREVIOUS, capture, expand, won
from draft_terms import term_pairs
from draft_view import data, proof_text, render, ROOT


class Rules(unittest.TestCase):
    def test_heading_comparison(self):
        def page(displayed):
            return html.fromstring('<main><div class="lawcon"><p><input name="joNoList" '
                                   'id="Y000500" value="5:0:000500:45">'+displayed+'</p></div></main>')
        self.assertEqual(visible_labels('A',page('제5조(정의)')),[(5,0)])
        # A prefix-only check would accept the second of these.
        for wrong in ['제50조','제5조의2','제6조','정의']:
            with self.assertRaises(ValueError):
                visible_labels('A',page(wrong))

    def test_subnumber_rules(self):
        self.assertEqual(list(gaps([(1,0),(1,2),(1,3),(2,0),(3,0)])),[])
        for group,why in [([(1,0),(1,0)],'duplicate'), ([(1,0),(1,3)],'gap'),
                          ([(1,0),(2,0),(1,2)],'order'), ([(2,0)],'gap')]:
            self.assertEqual(list(gaps(group))[-1][2],why)

    def test_capture_rejects_ambiguity(self):
        self.assertEqual(capture('제([0-9]+)호', '별지 제12호서식')[1],'12')
        for v in ['제1호 및 제1호','제1조']:
            with self.assertRaises(ValueError):
                capture(r'제(\d+)호',v)

    def test_rate_grammar(self):
        self.assertEqual([won(x) for x in ['3만6천','2만','5천','13만']], [36000,20000,5000,130000])
        for x in ['3,600','3만원','5억','만','', '5만2천2백']:
            with self.assertRaises(ValueError):
                won(x)

    def test_band_continuity(self):
        self.assertEqual(expand([(1,2,5,4),(3,3,5,4)],3),[(5,4)]*3)
        for bad in [[(2,3,1,1)],[(1,2,1,1),(2,3,2,2)],[(1,2,9,9)],[(1,4,1,1)],[(1,0,1,1)]]:
            with self.assertRaises(ValueError):
                expand(bad,3)

    def test_typo_scan_has_no_term_dictionary(self):
        here = [('L','a','이하 “가나다라”라 한다'), ('L','b','가마 다라 가마라라의 가마라라'),
                ('L','c','가마다라의'),('M','d','가마다라의'),('N','e','다숫자 다수자')]
        result = term_pairs(here)
        self.assertEqual(result,[('ㅅ','다숫자','다수자','e','e',1),('약칭','가마다라','가나다라','a','c',1)])

    def test_calendar_guards(self):
        self.assertEqual(dc.months(date(2024,2,27),2),date(2024,4,27))
        self.assertEqual(dc.months(date(2025,11,20),3),date(2026,2,20))
        for t in [date(2024,2,28),date(2024,2,29),date(2025,1,31)]:
            with self.assertRaises(ValueError):
                dc.months(t,2)

    def test_transition_boundaries(self):
        by_day = {r[0]:r[1:] for r in dc.cases()}
        self.assertEqual(len(by_day),1944)
        self.assertEqual(by_day[date(2025,7,21)][0],date(2025,9,21))
        self.assertEqual(by_day[date(2025,7,22)][0],date(2025,8,21))
        self.assertEqual(by_day[date(2022,4,19)][2],date(2022,5,19))
        self.assertEqual(by_day[date(2022,4,20)][2],date(2022,7,20))
        t = date(2026,4,8)
        a,b,c,d = by_day[t]
        self.assertTrue(a<t+timedelta(days=40)<b<c and a==d)
        self.assertEqual((sum(a!=b for a,b,c,d in by_day.values()),
                          sum(c!=d for a,b,c,d in by_day.values())),(465,1520))
        self.assertEqual(dc.render(),(ROOT/'draft_calendar.tsv').read_text('utf8'))


class Records(unittest.TestCase):
    def test_sampling_frames(self):
        coverage = data('draft_coverage')
        expected = {row['id'] for row in data('sources')}
        self.assertEqual(len(expected),47)
        for table in [coverage,data('draft_editions')]:
            self.assertEqual(Counter(x['id'] for x in table),Counter(expected))
        self.assertEqual([sum(int(x[k]) for x in coverage) for k in
                          ['lines','articles','paragraphs','items','subitems','pdfs','pages']],
                         [16574,3485,6874,7138,962,598,1600])
        self.assertTrue(all(x['effective']<=x['asOf'].replace('-','')=='20261213'
                            for x in data('draft_editions')))

    def test_numbering_groups(self):
        sequences = data('draft_sequences')
        self.assertEqual(len({r['parent'] for r in sequences}),4083)
        self.assertEqual(len(sequences),4083)
        totals,findings = Counter(),[]
        for r in sequences:
            self.assertEqual('조항호목'[r['parent'].count(':')],r['level'])
            tokens = r['labels'].split(' ')
            totals[r['level']] += len(tokens)
            numbers = [tuple(map(int,(w if '-' in w else w+'-0').split('-'))) for w in tokens]
            self.assertEqual([label(n) for n in numbers],tokens)
            findings += [(r['parent'],label(a),label(b),reason) for a,b,reason in gaps(numbers)]
        self.assertEqual(totals,Counter(조=3485,항=6874,호=7138,목=962))
        self.assertEqual(findings,[tuple(r.values()) for r in data('draft_gaps')])
        self.assertEqual(findings,[('Cd','51-5','51-8','gap'),('Vd','52','54','gap')])

    def test_annexes(self):
        ann = data('draft_annex')
        self.assertEqual(len(ann),620)
        self.assertEqual(len({r['flSeq'] for r in ann}),len(ann))
        main = [r for r in ann if r['edition']=='main']
        self.assertEqual(sum(int(r['blank']) for r in main),8)
        self.assertEqual({r['flSeq'] for r in main},{r['flSeq'] for r in data('draft_scan')})
        self.assertEqual(len(data('draft_scan')),598)
        files = set(SELECT) | {fl for *_,ls in PREVIOUS for fl in ls}
        self.assertEqual(len(files),54)
        self.assertEqual(Counter(r['pdfFile'] for r in data('draft_dual')),Counter(files))
        self.assertEqual({r['flSeq'] for r in ann if r['edition']!='main'},files-set(SELECT))
        for r in ann:
            self.assertIn('flSeq='+r['flSeq']+'&',r['url'])
            self.assertRegex(r['sha256'],r'^[0-9a-f]{64}$')

    def test_discovery(self):
        dup = data('draft_duplicates')
        self.assertEqual([(x['flSeq'],x['pages']) for x in dup],
                         [('164173505','2 8'),('164173505','3 9'),
                          ('164173505','4 10'),('164173749','7 8')])
        terms = data('draft_terms')
        self.assertEqual(len(terms),18)
        pairs = {(r['observed'],r['comparison']) for r in terms}
        self.assertTrue({('심의의원회','심의위원회'),('소숫점','소수점'),
                         ('보정기간','보전기간'),('저작인접권','저작인격권')}<=pairs)
        dates = data('draft_dates')
        self.assertEqual([r['through'] for r in dates if r['elapsed']=='1'],['2015-12-31'])

    def test_all_rates(self):
        bands = defaultdict(list)
        for r in data('draft_rates'):
            bands[r['right']].append(int(r['year']))
            self.assertEqual((r['krBase'],r['krUnit']),(r['enBase'],r['enUnit']))
        self.assertEqual(bands,{k:list(range(1,n+1)) for k,n in [('P',25),('U',15),('D',20),('DP',20)]})
        p = data('draft_rates')[3]
        self.assertEqual(int(p['krBase'])+int(p['krUnit']),56000)

    def test_companion(self):
        rows = data('draft_companion')
        self.assertEqual(len(rows),11)
        self.assertNotEqual(rows[0]['file'],rows[1]['file'])
        self.assertEqual(rows[0]['sha256'],rows[1]['sha256'])
        self.assertNotEqual(rows[2]['contentSha256'],rows[3]['contentSha256'])
        self.assertEqual(rows[5]['contentSha256'],rows[6]['contentSha256'])
        self.assertTrue(all(re.fullmatch('[0-9a-f]{64}',r[k]) for r in rows
                            for k in ['sha256','contentSha256']))

    def test_independent_read(self):
        annex, second = data('draft_annex'),data('draft_crosscheck')
        self.assertEqual([r['flSeq'] for r in second],[r['flSeq'] for r in annex])
        self.assertEqual(sum(int(r['anchors']) for r in second),103)
        self.assertEqual(sum(int(r['equalText']) for r in second if r['edition']=='main'),540)
        for a,b in zip(annex,second,strict=True):
            self.assertEqual([a[k] for k in ('edition','pages','blank')],
                             [b[k] for k in ('edition','pages','blank')])
            self.assertEqual(int(b['equalText']),int(a['textSha256']==b['pdfiumTextSha256']))

    def test_case_keys_and_anchors(self):
        cases,ev = data('draft_review'),data('draft_evidence')
        self.assertEqual(len(cases),34)
        self.assertEqual(len(ev),238)
        self.assertEqual(Counter(r['area'] for r in cases),
                         {'서식':9,'관련 규정':6,'기관 안내':11,'검토 유보':3,'대조 사례':3,'PDF 표시':2})
        extra = {r['case'] for r in data('draft_demand')}
        if any(r['different']=='1' for r in data('draft_markers')):
            extra.add('S09')
        if any(r['crossing']=='1' for r in data('draft_layout')):
            extra.add('V02')
        self.assertEqual(Counter(r['id'] for r in cases),Counter({r['case'] for r in ev}|extra))
        self.assertFalse(any(None in row.values() for row in cases+ev))
        pins = {r['id']:r['url'] for r in data('draft_pins')}
        self.assertEqual(len(pins),56)
        for r in ev:
            self.assertEqual(urlsplit(r['url']).scheme,'https')
            if r['kind']=='개정문':
                self.assertEqual(pins[r['locator']],r['url'])
                self.assertIn('viewCls=lsRvsDocInfoR',r['url'])

    def test_proof_coverage(self):
        code = (ROOT/'Drafting.lean').read_text('utf8')
        names = re.findall(r'^theorem (\w+)',code,re.M)
        axioms = (ROOT/'DraftingProofs.lean').read_text('utf8')
        listed = re.findall(r'^#print axioms Pine\.Draft\.(\w+)$',axioms,re.M)
        self.assertEqual(len(set(names)),48)
        self.assertEqual(Counter(names),Counter(listed))
        layout = (ROOT/'DraftLayout.lean').read_text('utf8')
        added = re.findall(r'^theorem (\w+)',layout,re.M)
        extra = (ROOT/'DraftLayoutProofs.lean').read_text('utf8')
        self.assertEqual(len(added),7)
        self.assertEqual(Counter(added),Counter(re.findall(r'^#print axioms Pine\.Layout\.(\w+)$',extra,re.M)))
        self.assertNotRegex(layout+(ROOT/'DraftLayoutFacts.lean').read_text('utf8'),
                            r'\b(sorry|admit|native_decide|unsafe|axiom|implemented_by)\b')
        names += added
        self.assertEqual(len(set(names)),55)
        self.assertEqual(set(names),set(proof_text()))
        self.assertEqual(set(names),{p for row in data('draft_review') for p in row['proofs'].split() if p!='-'})
        facts = (ROOT/'DraftFacts.lean').read_text('utf8')
        self.assertEqual(len(set(re.findall(r'^def (\w+)',facts,re.M))),74)
        self.assertNotRegex(code+'\n'+facts,r'\b(sorry|admit|native_decide|unsafe|axiom|implemented_by)\b')

    def test_portal_files(self):
        rows = data('draft_portal')
        self.assertEqual(len(rows),15)
        self.assertEqual(len({r['pdfFile'] for r in rows}),15)
        sources = {r['pdfFile']:r for r in data('draft_dual') if r['edition']=='main'}
        ann = {r['flSeq']:r for r in data('draft_annex')}
        for row in rows:
            item = row['pdfFile']
            self.assertEqual(ann[item]['bylSeq'],row['bylSeq'])
            self.assertIn('flSeq='+row['flSeq']+'&',sources[item]['hwpUrl'])
            self.assertEqual(row['hwpSha256'],sources[item]['hwpSha256'])
            self.assertTrue(row['fileUrl'].endswith('flSeq='+row['flSeq']))
            self.assertNotIn('jsessionid',str(row).lower())
        self.assertEqual([r['pdfFile'] for r in rows if r['sampleSha256']],['164173749','164173535'])
        self.assertTrue(all(re.fullmatch('[0-9a-f]{64}',r['sampleSha256']) for r in rows if r['sampleUrl']))

    def test_crossing_boundaries(self):
        # Strict overlap excludes point contact and zero width/height.
        self.assertTrue(cross((10,20,30,40,23,35,55)))
        for x,t,b in [(10,0,99),(30,0,99),(20,13,20),(20,40,50),(20,26,26)]:
            self.assertFalse(cross((10,20,30,40,x,t,b)))

    def test_certificates(self):
        rows = data('draft_layout')
        self.assertEqual(len(rows),72)
        self.assertEqual(len({r['flSeq'] for r in rows}),72)
        self.assertEqual(Counter(r['id'] for r in rows),{'Pr':16,'Ur':16,'Tr':24,'Dr':16})
        self.assertEqual(Counter(r['id'] for r in rows if r['crossing']=='1'),{'Pr':7,'Ur':4,'Tr':24,'Dr':16})
        for r in rows:
            v = [int(r[c]) for c in 'x0 y0 x1 y1 x top bottom'.split()]
            self.assertEqual(cross(v),r['crossing']=='1')
            self.assertGreater(int(r['width']),0)
            self.assertEqual(r['page'],'1')

    def test_subnumber_labels(self):
        self.assertEqual(source_law('Tr','제출하는「특허료등의징수규칙」'),'F')
        self.assertEqual(source_law('Gr','「특허법시행규칙」별지제4호서식또는'),'Pr')
        self.assertEqual(source_law('Dr','비교대상'), 'Dr')
        rows = data('draft_markers')
        self.assertEqual(len(rows),136)
        self.assertEqual([r['locator'] for r in rows if r['body']!=r['label']],['Dr:66:2:1','Wr:98:5:0'])
        ann = {r['flSeq']:r for r in data('draft_annex') if r['edition']=='main'}
        for r in rows:
            self.assertEqual(r['body'].replace('호서식','서식'),r['label'])
            self.assertEqual(r['targetLaw'],ann[r['flSeq']]['id'])
            self.assertIn('['+r['label']+']',ann[r['flSeq']]['title'].replace(' ',''))
            self.assertEqual(r['different']=='1',r['body']!=r['label'])

    def test_heading_vs_catalogue(self):
        titles = data('draft_headings')
        self.assertEqual((len(titles),len({r['flSeq'] for r in titles})),(521,521))
        self.assertEqual([(r['flSeq'],r['label'],r['printed']) for r in titles if r['label']!=r['printed']],
                         [('164173379','별지제26호의3서식','별지제26호의3호서식')])
        self.assertEqual({r['flSeq'] for r in titles if r['hwpSha256']},
                         {'164173379','164984845','166262351'})
        self.assertTrue(all(r['different']==str(int(r['label']!=r['printed'])) for r in titles))
        self.assertEqual([r['body'] for r in data('draft_markers') if r['locator']=='Pr:50:4:2'],
                         ['별지제26호의3서식'])

    def test_clipped_text(self):
        self.assertEqual(len(data('draft_clip')),3)
        glyphs = data('draft_glyphs')
        self.assertEqual(''.join(r['glyph'] for r in glyphs if int(r['x0'])>=int(r['edge'])),'otheagent(s)')
        self.assertEqual(sum(int(r['straddles']) for r in glyphs),1)
        self.assertEqual(max(int(r['x1'])-int(r['edge']) for r in glyphs),4975)
        plain,expanded,source,wipo = data('draft_demand')
        self.assertEqual(plain['sha256'],expanded['sha256'])
        self.assertEqual(expanded['extract'],source['extract'])
        self.assertEqual(expanded['extract'],wipo['extract'])
        self.assertEqual(expanded['extract'].replace('otheagent(s)',''),plain['extract'])

    def test_gazette(self):
        rows = data('draft_gazette')
        self.assertEqual(len(rows),24)
        self.assertEqual(len(set(r['locator'] for r in rows)),24)
        self.assertEqual(len(set(r['case'] for r in rows)),12)
        pins = {r['sha256']:int(r['bytes']) for r in rows}
        self.assertEqual(len(pins),13)
        self.assertEqual(sum(pins.values()),262283566)
        self.assertEqual([r['page'] for r in rows if r['case']=='S08'],['278','279','103','104'])
        self.assertEqual([r['page'] for r in rows if r['case']=='R08'],['62','63'])
        for r in rows:
            self.assertEqual(urlsplit(r['url']).netloc,'www.gwanbo.go.kr')
            self.assertTrue(r['url'].endswith('#page='+r['page']))
            self.assertTrue(1<=int(r['page'])<=int(r['pages']))
        self.assertEqual(len(data('draft_gazette_panels')),16)
        photos = {(r['case'],r['locator']) for r in data('draft_gazette_panels')}
        self.assertLess(photos,{(r['case'],r['locator']) for r in rows})

    def test_page_history(self):
        rows = data('draft_page_history')
        self.assertEqual(Counter(r['case'] for r in rows),{'V01':7,'S09':2})
        vs = [r for r in rows if r['uncut']]
        self.assertEqual([len(r['uncut'])-len(r['extract']) for r in vs],[3,12,12,12,12,12])
        self.assertTrue(all(r['uncut']=='inadditiontotheagent(s)' for r in vs))

    def test_panels(self):
        rows = data('draft_previews')
        self.assertEqual(Counter(r['case'] for r in rows),{'S07':2,'S08':2,'S09':3,'V01':1,'V02':2})
        for r in rows+data('draft_gazette_panels'):
            b = b64decode(r['png'],validate=True)
            self.assertTrue(b.startswith(b'\x89PNG\r\n\x1a\n'))
            self.assertEqual(sha256(b).hexdigest(),r['sha256'])
            self.assertEqual([int.from_bytes(b[i:i+4],'big') for i in (16,20)],
                             [int(r['width']),int(r['height'])])
        self.assertEqual(rows[0]['sha256'],rows[1]['sha256'])
        self.assertNotEqual(rows[2]['sha256'],rows[3]['sha256'])

    def test_local_page(self):
        content = render()
        self.assertEqual(content,(ROOT/'REVIEW.html').read_text('utf8'))
        self.assertNotIn('%%',content)
        doc = html.fromstring(content)
        ids = doc.xpath('//@id')
        self.assertEqual(len(ids),len(set(ids)))
        self.assertEqual(len(doc.xpath('//details[@data-area]')),34)
        self.assertEqual({node.text_content() for node in doc.xpath('//pre')},set(proof_text().values()))
        self.assertFalse(doc.xpath('//script[@src]|//link|//iframe|//object'))
        self.assertEqual(Counter(doc.xpath('//img/@src')),
                         Counter('data:image/png;base64,'+r['png'] for r in data('draft_previews')+data('draft_gazette_panels')))
        links = set(doc.xpath('//a/@href'))
        for url in links:
            if url.startswith('#'):
                self.assertIn(url[1:],ids)
            else:
                self.assertEqual(urlsplit(url).scheme,'https')
        for r in data('draft_markers'):
            if r['different']=='1':
                self.assertTrue({r['lawUrl'],r['pdfUrl']}<=links)
        for r in data('draft_headings'):
            if r['hwpUrl']:
                self.assertTrue({r['hwpUrl'],r['pdfUrl']}<=links)
        for name in ['draft_evidence','draft_companion','draft_demand','draft_layout','draft_gazette','draft_page_history']:
            self.assertTrue({r['url'] for r in data(name)} <= links)
        self.assertTrue({r['hwpUrl'] for r in data('draft_dual')}<=links)
        for row in data('draft_portal'):
            self.assertTrue({row['searchUrl'],row['fileUrl']} <= links)
            if row['sampleUrl']:
                self.assertIn(row['sampleUrl'],links)


if __name__ == '__main__':
    unittest.main()
