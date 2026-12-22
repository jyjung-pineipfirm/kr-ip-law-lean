"""Offline tests. Run after lake build. compare_sources.py re-reads the public pages separately."""
import csv
from collections import Counter
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

from compare_grid import COLUMNS, FIVE, projection, scenarios
from compare_sources import BILLS, CASES, FILES, HISTORY, JAPAN, KEPT, MAIN, PASSAGES, PCT, cut, notifications, plain
from extract import HERE

TOPICS = [f'K{i:02d}' for i in range(1, 24)]
# Topics compared with the other four offices. The rest compare two routes inside Korea or one office.
ABROAD = {f'K{i:02d}' for i in range(1, 13)} - {'K11'} | {'K21', 'K22', 'K23'}
TOTALS = 41, 2332, 1013, 55


def data(name):
    with (HERE/name).open(encoding='utf8') as f:
        return list(csv.DictReader(f, delimiter='\t'))


class CheckCorpus(unittest.TestCase):
    def test_all_rows_and_controls(self):
        for filename, rows in projection().items():
            self.assertEqual((HERE/filename).read_text('ascii'), '\n'.join(rows) + '\n')
        summary = data('compare_summary.tsv')
        self.assertEqual([r['rule'] for r in summary], list(COLUMNS))
        self.assertEqual((len(summary), sum(int(r['states']) for r in summary), sum(int(r['split']) for r in summary),
                          sum(int(r['korea_alone']) for r in summary if r['korea_alone'] != '-')), TOTALS)
        self.assertTrue(all(0 < int(r['split']) < int(r['states']) for r in summary))
        # Only a table of the five offices can say that Korea stands alone.
        self.assertEqual({r['rule'] for r in summary if r['korea_alone'] != '-'},
                         {r['rule'] for r in summary if r['columns'] == ','.join(FIVE)})

    def test_topics(self):
        self.assertEqual(list(MAIN), TOPICS)
        self.assertEqual({r[:3] for r in COLUMNS}, set(TOPICS))
        text = (HERE/'COMPARE.md').read_text('utf8')
        self.assertEqual(re.findall(r'^<a id="(k\d\d)"></a>$', text, re.M), [t.lower() for t in TOPICS])
        names = set(re.findall(r'^theorem (\w+)', (HERE/'Compare.lean').read_text('utf8'), re.M))
        for section in re.split(r'^<a id="k\d\d"></a>$', text, flags=re.M)[1:]:
            line = re.search(r'^\[Lean 정리\]\(Compare\.lean\)(.*)$', section, re.M)[1]
            used = set(re.findall(r'`(\w+)`', line))
            self.assertTrue(used)
            self.assertFalse(used - names)
            names -= used
        self.assertEqual(names, {'lone_iff'})

    def test_evidence(self):
        links = data('compare_evidence.tsv')
        self.assertTrue(all(re.fullmatch('[0-9a-f]{64}', r['sha256']) for r in links))
        self.assertEqual(len({(r['topic'], r['kind'], r['key']) for r in links}), len(links))
        self.assertEqual(Counter(r['kind'] for r in links),
                         Counter(article=157, amendment=len(HISTORY), case=len(CASES), bill=len(BILLS), release=1,
                                 PCT=len(PCT)+1, passage=len(PASSAGES)+len(JAPAN), file=len(FILES)))
        active = {r['address'] for r in data('nodes.tsv') if r['status'] == 'live'}
        articles = [r for r in links if r['kind'] == 'article']
        self.assertFalse({r['key'] for r in articles} - active)
        self.assertEqual({r['topic'] for r in articles}, set(TOPICS))
        offices = {t: {r['office'] for r in links if t in r['topic'].split(',')} for t in TOPICS}
        for topic in ABROAD:
            self.assertGreaterEqual(offices[topic], set(FIVE), topic)

    def test_links_in_the_text_are_pinned(self):
        """Every foreign or non-statutory address in COMPARE.md is one of the pinned sources."""
        pinned = {r['url'] for r in data('compare_evidence.tsv')}
        text = (HERE/'COMPARE.md').read_text('utf8')
        for url in re.findall(r'\]\((https?://[^)\s]+(?:\([^)\s]*\)[^)\s]*)?)\)', text):
            if not url.startswith('https://www.law.go.kr/'):
                self.assertIn(url, pinned)

    def test_inventory(self):
        raw = (HERE/'Compare.lean').read_text('utf8')
        results = re.findall(r'^theorem (\w+)', raw, re.M)
        listed = re.findall(r'^#print axioms Pine\.Compare\.(\w+)',
                            (HERE/'CompareProofs.lean').read_text('utf8'), re.M)
        self.assertEqual(listed, results)
        self.assertEqual(len(set(results)), 85)
        self.assertNotRegex(raw, r'\b(?:axiom|unsafe|opaque|sorry|native_decide|admit)\b')

    def test_axioms(self):
        """Every theorem rests on Lean's three standard axioms at most."""
        p = lean('CompareProofs.lean', cwd=HERE)
        self.assertEqual(p.returncode, 0, p.stdout)
        used = re.findall(r"^'Pine\.Compare\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",
                          p.stdout, re.M)
        listed = re.findall(r'^#print axioms Pine\.Compare\.(\w+)',
                            (HERE/'CompareProofs.lean').read_text('utf8'), re.M)
        self.assertEqual([n for n, _ in used], listed)
        self.assertLessEqual({x for _, a in used for x in a.split(', ') if x},
                             {'propext', 'Classical.choice', 'Quot.sound'})

    def test_passage_reader(self):
        page = b'<html><script>(1) x</script><p>(1) One&nbsp;<b>two</b></p><p>(2) three</p></html>'
        self.assertEqual(plain(page), '(1)Onetwo(2)three')
        self.assertEqual(cut(plain(page), '(1) One', '(2)', 'two', ''), cut('(1)Onetwo(2)', '(1)', '(2)', 'One', ''))
        for start, stop, need in (('(1)', '(2)', 'three'), ('(3)', '(2)', 'two'), ('(1)', '(4)', 'two'), ('t', '(2)', 'wo')):
            with self.assertRaises(ValueError):
                cut(plain(page), start, stop, need, '')

    def test_notifications(self):
        def page(kept):
            rows = [f'<tr><td>{rule}7, 8</td><td>DE</td><td>x</td></tr>'
                    + ''.join(f'<tr><td></td><td>{o}</td><td>x</td></tr>' for o in offices.split())
                    for rule, offices in kept.items()]
            return ('<table></table><table>' + ''.join(rows) + '</table>').encode()
        self.assertRegex(notifications(page(KEPT)), '[0-9a-f]{64}')
        with self.assertRaises(ValueError):
            notifications(page({**KEPT, '49ter.2(h)': ''}))
        with self.assertRaises(ValueError):
            notifications(page({**KEPT, '20.8(a)': 'JP KR'}))

    def test_boundary_witnesses(self):
        rows = {(k, x): ''.join(map(str, v)) for k, x, v in scenarios()}
        for key, expected in {
            ('K01a', (1, 61, 0, 4)): '11111', ('K01a', (1, 61, 61, 1)): '01111', ('K01a', (1, 61, 62, 0)): '00000',
            ('K02', (11, 12, 2, 13, 1)): '01111', ('K02', (11, 12, 2, 13, 0)): '00000',
            ('K03a', (0, 1, 0, 1, 1)): '01111', ('K03a', (1, 1, 0, 0, 0)): '10110',
            ('K04a', (1, 0, 0)): '01111', ('K04a', (1, 1, 0)): '11111', ('K04b', (1, 0, 1)): '011', ('K04b', (1, 0, 0)): '010',
            ('K05a', (1, 1, 0)): '01111', ('K05a', (0, 1, 0)): '01110', ('K05b', (1, 0, 0)): '010', ('K05b', (1, 1, 0)): '000',
            ('K06a', (1, 240, 0, 6, 233)): '11111', ('K06a', (1, 240, 0, 6, 234)): '01111',
            ('K06a', (1, 240, 7, 6, 241)): '01011', ('K06b', (1, 240, 7, 6, 247)): '011',
            ('K07', (0, 1, 0)): '11111', ('K07', (0, 1, 1)): '01111', ('K07', (0, 0, 1)): '01001', ('K07', (0, 0, 4)): '00001',
            ('K08a', (12, 12, 24, 23)): '01111', ('K08a', (12, 12, 24, 24)): '11111',
            ('K09', (1, 0)): '01111', ('K09', (1, 3)): '01110', ('K10', (1, 0, 0)): '01110',
            ('K17', (1, 1, 1)): '01', ('K17', (4, 1, 1)): '10', ('K17', (5, 1, 1)): '00',
            ('K18', (0, 0, 0, 1)): '011', ('K18', (0, 0, 1, 1)): '001', ('K19', (1, 0, 0, 1)): '01',
            ('K20', (1, 0, 1, 0)): '0001', ('K20', (1, 0, 1, 1)): '0101', ('K20', (1, 1, 1, 0)): '0011',
            ('K21', (1, 0, 1, 0)): '100', ('K21', (1, 0, 1, 1)): '011', ('K21', (1, 1, 1, 1)): '010',
            ('K21', (1, 1, 1, 2)): '101', ('K21', (1, 1, 0, 2)): '111', ('K21', (0, 1, 1, 1)): '111',
            ('K22a', (1, 1)): '01000', ('K22a', (1, 2)): '11100', ('K22a', (0, 2)): '00000',
            ('K22b', (2, 0)): '00', ('K22b', (0, 2)): '10', ('K22b', (2, 2)): '10', ('K22b', (2, 3)): '00', ('K22b', (0, 3)): '10',
            ('K22c', (0, 17, 3, 20)): '11', ('K22c', (0, 18, 3, 20)): '10', ('K22c', (0, 21, 3, 20)): '10', ('K22c', (1, 21, 3, 20)): '00',
            ('K22d', (0, 1)): '000', ('K22d', (1, 0)): '011', ('K22d', (1, 1)): '101',
            ('K23a', (0, 1, 1)): '00111', ('K23a', (0, 1, 0)): '00101', ('K23a', (1, 0, 0)): '10010',
            ('K23b', (2, 1, 1, 0, 1, 1, 0)): '0010', ('K23b', (2, 1, 1, 1, 1, 1, 0)): '0110',
            ('K23b', (1, 0, 1, 1, 1, 1, 0)): '0100', ('K23b', (1, 1, 1, 1, 1, 0, 1)): '0101',
            ('K23b', (1, 1, 0, 0, 0, 0, 1)): '0001', ('K23b', (0, 1, 0, 0, 0, 0, 0)): '1111',
        }.items():
            self.assertEqual(rows[key], expected, key)


def lean(*args, cwd):
    env = dict(os.environ, LEAN_PATH=str(HERE/'.lake/build/lib/lean'))
    return subprocess.run(['lean', *args], cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          encoding='utf8')


class LeanGrid(unittest.TestCase):
    def replay(self, change=None, reason=None, table='compare_cases.tsv'):
        with tempfile.TemporaryDirectory() as tmp:
            for name in ('lean-toolchain', 'CompareAudit.lean', 'compare_cases.tsv', 'compare_summary.tsv'):
                shutil.copyfile(HERE/name, Path(tmp, name))
            if change:
                path = Path(tmp, table)
                rows = path.read_text(encoding='ascii').splitlines()
                change(rows)
                path.write_bytes(('\n'.join(rows)+'\n').encode('ascii'))
            p = lean('--run', 'CompareAudit.lean', cwd=tmp)
            if reason:
                self.assertNotEqual(p.returncode, 0, p.stdout)
                self.assertIn(reason, p.stdout)
            else:
                self.assertEqual(p.returncode, 0, p.stdout)
                self.assertIn('PASS {} comparisons, {} rows, {} split, {} where Korea alone refuses'.format(*TOTALS),
                              p.stdout)

    def test_valid(self):
        self.replay()

    def test_reversed_result(self):
        def change(rows):
            i = rows.index('K19\t1,0,0,1\t01')
            rows[i] = 'K19\t1,0,0,1\t00'
        self.replay(change, 'result mismatch')

    def test_unknown_input(self):
        def change(rows):
            i = rows.index('K19\t1,0,0,1\t01')
            rows[i] = 'K19\t1,0,0\t01'
        self.replay(change, 'unknown case')

    def test_duplicate(self):
        self.replay(lambda rows: rows.insert(1, rows[1]), 'duplicate input')

    def test_absent(self):
        self.replay(lambda rows: rows.pop(), 'totals:')

    def test_swapped_columns(self):
        def change(rows):
            i = next(i for i, r in enumerate(rows) if r.startswith('K19\t'))
            rows[i] = rows[i].replace('suit,trial', 'trial,suit')
        self.replay(change, 'column names: K19', 'compare_summary.tsv')


if __name__ == '__main__':
    unittest.main(verbosity=2)
