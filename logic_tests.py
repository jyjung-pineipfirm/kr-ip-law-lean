"""Offline tests. Run after lake build. The online projections are separate commands."""
import csv
from collections import Counter
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

from extract import HERE
from logic_grid import projection, scenarios, calendar_signatures, delay_sets
from logic_sources import faq_row, MAIN
from mirrors import normal


def data(name):
    with (HERE/name).open(encoding='utf8') as f:
        return list(csv.DictReader(f, delimiter='\t'))


class CheckCorpus(unittest.TestCase):
    def test_all_rows_and_controls(self):
        for filename, rows in projection().items():
            self.assertEqual((HERE/filename).read_text('ascii'), '\n'.join(rows) + '\n')
        summary = data('logic_summary.tsv')
        self.assertEqual(sum(int(r['states']) for r in summary), 4188)
        self.assertEqual(sum(int(r['different']) for r in summary), 1040)
        self.assertEqual(len(summary), 34)
        self.assertEqual({r['rule'] for r in summary if r['different']=='0'}, {'L18a','L22a'})

    def test_all_topics_have_sources(self):
        groups = {f'L{i:02d}' for i in range(1,23)}
        self.assertEqual({r[:3] for r,*_ in scenarios()}, groups)
        self.assertEqual(set(MAIN), groups)
        links = data('logic_evidence.tsv')
        self.assertTrue(all(re.fullmatch('[0-9a-f]{64}', r['sha256']) for r in links))
        self.assertEqual(Counter(r['kind'] for r in links),
                         Counter(article=189, amendment=8, PCT=3, manual=1, FAQ=2))
        active = {r['address'] for r in data('nodes.tsv') if r['status'] == 'live'}
        found = {r['key'] for r in links if r['kind']=='article'}
        self.assertEqual(len(found), 173)
        self.assertFalse(found-active)
        self.assertEqual({r['topic'] for r in links if r['kind']=='article'}, groups)

    def test_inventory(self):
        raw = (HERE/'Logic.lean').read_text('utf8')
        results = re.findall(r'^theorem (\w+)', raw, re.M)
        listed = re.findall(r'^#print axioms Pine\.Logic\.(\w+)',
                            (HERE/'LogicProofs.lean').read_text('utf8'), re.M)
        self.assertEqual(listed, results)
        self.assertEqual(len(set(results)), 70)
        self.assertNotRegex(raw, r'(?m)^\s*(?:axiom|unsafe|opaque)\b')

    def test_markers(self):
        self.assertNotIn('과실', normal('특허와 관련한 발명과 실용신안')[1])
        self.assertIn('과실', normal('고의 또는 과실로')[1])
        self.assertIn('보전기간', normal('추가납부기간 또는 보전기간')[1])
        self.assertNotIn('보전기간', normal('등록료 추가납부기간이 지난 날')[1])

    def test_mirror_coverage(self):
        rows = data('mirror_coverage.tsv')
        self.assertEqual(len({r['law'] for r in rows}), 47)
        self.assertEqual(sum(int(r['groups']) for r in rows), 15055)
        self.assertEqual(sum(int(r['eligible']) for r in rows), 8141)
        self.assertEqual(len(data('mirror_pairs.tsv')), 377)

    def test_marker_review(self):
        signs = {'할수있다','할수없다','하여야한다'}
        selected = set()
        for r in data('mirror_pairs.tsv'):
            tags = set(r['only_a'].split(',') + r['only_b'].split(','))
            if (len(tags & signs)>=2 or '보전기간' in tags or '고의' in tags
                    or {'5년','3년'} <= tags):
                selected.add((r['a'], r['b']))
        notes = data('mirror_review.tsv')
        self.assertEqual(len(notes), 22)
        self.assertEqual({(r['a'],r['b']) for r in notes}, selected)
        self.assertTrue(all(r['topic'] in MAIN and r['note'] for r in notes))

    def test_faq_exact_row(self):
        def row(n, y):
            return (f'<tr><td><a class="event_faq" href="list.do?counselfaqno={n}">Q</a>'
                    f'2016-09-13</td></tr><tr><td>1963년에 사망한 예 1964년 1월 1일부터 '
                    f'{y}년 12월 31일</td></tr>')
        def inspect(body):
            return faq_row(('<table>'+body+'</table>').encode(), 43925, 'Q', '2016-09-13', 2034)
        self.assertEqual(inspect(row(1,2033)+row(43925,2034)), inspect(row(43925,2034)))
        with self.assertRaises(ValueError):
            inspect(row(1,2034)+row(43925,2033))
        with self.assertRaises(ValueError):
            inspect(row(1,2034))
        with self.assertRaises(ValueError):
            inspect(row(43925,2034)*2)

    def test_public_years(self):
        observations = {int(r['key']): int(r['version'].split('/')[-1])
                        for r in data('logic_evidence.tsv') if r['kind']=='FAQ'}
        self.assertEqual(observations, {43925:2034,47596:2033})
        source = {x[0]: x[2] for name,x,_,_ in scenarios() if name=='L15b'}
        self.assertEqual(observations, source)

    def test_same_dates(self):
        cal = dict(calendar_signatures())
        self.assertEqual(cal[31,28,31,30], [31,30,28,30])
        self.assertEqual(cal[31,28,31,15], [15]*4)
        self.assertEqual(cal[31,29,31,30], [31,30,29,30])

    def test_overlap_sets(self):
        cases = dict(delay_sets())
        self.assertEqual(cases[6,3,3,3,0], (3,0))
        self.assertEqual(cases[6,3,3,0,0], (0,0))

    def test_boundary_witnesses(self):
        rows = {(k,x):(int(a),int(b)) for k,x,a,b in scenarios()}
        self.assertEqual(rows['L01',(1,3,5,2)], (1,0))
        self.assertEqual(rows['L01',(1,3,5,4)], (1,1))
        self.assertEqual(rows['L13',(1,2,6,7)], (0,1))
        self.assertEqual(rows['L13',(0,2,6,7)], (0,0))
        self.assertEqual(rows['L16e',(1,20,23,22)], (1,0))
        self.assertEqual(rows['L16e',(1,20,23,23)], (0,0))
        self.assertEqual(rows['L17b',(12,)], (0,1))
        self.assertEqual(rows['L17a',(18,)], (1,0))
        self.assertEqual(rows['L19a',(1,1,1,0)], (0,1))
        self.assertEqual(rows['L21',(0,0)], (0,1))
        self.assertEqual(rows['L21',(0,2)], (0,0))


class LeanGrid(unittest.TestCase):
    def replay(self, change=None, reason=None):
        with tempfile.TemporaryDirectory() as tmp:
            for name in ('lean-toolchain','LogicAudit.lean','logic_cases.tsv','logic_summary.tsv'):
                shutil.copyfile(HERE/name, Path(tmp,name))
            if change:
                path = Path(tmp,'logic_cases.tsv')
                rows = path.read_text(encoding='ascii').splitlines()
                change(rows)
                path.write_bytes(('\n'.join(rows)+'\n').encode('ascii'))
            env = dict(os.environ, LEAN_PATH=str(HERE/'.lake/build/lib/lean'))
            p = subprocess.run(['lean','--run','LogicAudit.lean'], cwd=tmp, env=env,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding='utf8')
            if reason:
                self.assertNotEqual(p.returncode, 0, p.stdout)
                self.assertIn(reason, p.stdout)
            else:
                self.assertEqual(p.returncode, 0, p.stdout)
                self.assertIn('PASS 34 comparisons, 4188 rows, 1040 differing, 3148 equal',p.stdout)

    def test_valid(self):
        self.replay()

    def test_edited_observation(self):
        def change(rows):
            i = next(i for i,r in enumerate(rows) if r.startswith('L15b\t43925,'))
            rows[i] = rows[i].replace('2034','2033')
        self.replay(change,'unknown case')

    def test_reversed_result(self):
        def change(rows):
            i = next(i for i,r in enumerate(rows) if r=='L17a\t18\t1\t0')
            rows[i] = 'L17a\t18\t0\t1'
        self.replay(change,'result mismatch')

    def test_duplicate(self):
        self.replay(lambda rows: rows.insert(1,rows[1]), 'duplicate input')

    def test_absent(self):
        self.replay(lambda rows: rows.pop(), 'totals:')


if __name__ == '__main__':
    unittest.main(verbosity=2)
