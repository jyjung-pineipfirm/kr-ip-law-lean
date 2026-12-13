"""Python 3.11+, lxml. Run after 'lake build'. Uses copies for negative tests."""
import csv
from pathlib import Path
import os
import re
import shutil
import subprocess
import tempfile
import unittest

from extract import HERE, Line, parse, scan, internal
from pct import matches, wipo
from lxml import html


def line(text, k='Pr'):
    return Line(k, '114', 1, '0', 1, text)


def targets(text, k='Pr'):
    return [r[-1] for r in scan([line(text, k)])[0]]


def records(filename):
    with (HERE/filename).open(encoding='utf8', newline='') as file:
        return list(csv.reader(file, delimiter='\t'))[1:]


class Extraction(unittest.TestCase):
    def test_law_and_rule(self):
        self.assertEqual(targets('법 제203조제3항제1호 및 징수규칙 제2조제1항제11호'),
                         ['P:203:3:1','F:2:1:11'])

    def test_internal(self):
        self.assertEqual([r[-1] for r in internal([line('제1항부터 제4항까지')])],
                         ['Pr:114:1:0', 'Pr:114:4:0'])
        self.assertEqual(list(internal([line('법 제203조제2항')])), [])
        self.assertEqual(list(internal([line('별지 제1호서식')])), [])

    def test_proof_inventory(self):
        claims = re.findall(r'^theorem (\w+)',(HERE/'Models.lean').read_text('utf8'),re.M)
        prints = re.findall(r'^#print axioms Pine\.(\w+)',(HERE/'Proofs.lean').read_text('utf8'),re.M)
        self.assertEqual(len(claims), 32)
        self.assertEqual(claims, prints)

    def test_same_rule(self):
        self.assertEqual(targets('「특허법 시행규칙」 제106조의14제1항 또는 동규칙 제106조의39제1항','F'),
                         ['Pr:106-14:1:0','Pr:106-39:1:0'])
        self.assertEqual(targets('동규칙 제106조의39제1항','F'), [])

    def test_decree_list(self):
        self.assertEqual(targets('영 제50조ㆍ제54조ㆍ제55조 또는 제60조제1항','Gr'),
                         ['G:50:0:0','G:54:0:0','G:55:0:0','G:60:1:0'])

    def test_civil_procedure_is_not_patent_law(self):
        self.assertEqual(targets('「민사소송법」 제111조, 제112조 및 제116조를 준용한다.', 'P'), [])

    def test_quoted_substitution(self):
        self.assertEqual(targets('“제133조제1항, 제134조제1항”으로 본다.', 'W'), [])

    def test_branch(self):
        self.assertEqual(targets('제42조의3제2항, 제9조제2항제1호의2'),
                         ['Pr:42-3:2:0','Pr:9:2:1-2'])

    def test_pct_scope(self):
        self.assertEqual([r[-1] for r in matches(line('조약규칙 16bis.1(a)'))],['r16bis.1(a)'])
        self.assertEqual(list(matches(line('파리조약 제4조D(1)'))),[])
        self.assertEqual(list(matches(line('「특허협력조약」 제2조(xi)','P')))[0][-1], 'a2(xi)')

    def test_pct_nested(self):
        for source, result in [
            ('조약규칙 20.3(b)(ⅱ), 20.5(d) 또는 20.5bis(d)',
             ['r20.3(b)(ii)', 'r20.5(d)', 'r20.5bis(d)']),
            ('조약규칙 17.1(a)ㆍ(b) 또는 (b-bis)', ['r17.1(a)','r17.1(b)','r17.1(b-bis)']),
            ('조약 제25조(1)(a) 또는 (b)', ['a25(1)(a)', 'a25(1)(b)']),
            ('조약 제23조(2) 또는 제40조(2)', ['a23(2)', 'a40(2)']),
            ('조약규칙 91.1(c)부터 (f)까지', ['r91.1(c)', 'r91.1(f)']),
            ('「특허협력조약 규칙」 제96조 수수료표 item4(c)', ['r96','rtax.4(c)']),
        ]:
            self.assertEqual([r[-1] for r in matches(line(source))], result)
        doc = html.fromstring('<div><h3>Rule 20</h3><p>20.3 Title</p><p>(a) Text</p>'
                              '<p>(i) A</p><p>(b) Text</p><p>(ii) B</p></div>')
        n, _ = wipo(doc, 'r20')
        self.assertIn('r20.3(b)(ii)', n)
        self.assertNotIn('r20.3(b)(i)', n)

    def test_joint_deletion(self):
        doc = html.fromstring('<div><h3>Rule 76</h3><p>76.1, 76.2 and 76.3 [Deleted]</p>'
                              '<p>76.4 Time Limit</p></div>')
        nodes, _ = wipo(doc, 'r76')
        self.assertTrue(all(nodes['r76.' + str(i)] == 'deleted' for i in (1,2,3)))
        self.assertEqual(nodes['r76.4'], 'live')

    def test_fixture(self):
        doc = html.fromstring('''<html><div id="conTop">예시법 [시행 2026. 1. 1.] 제1호</div>
         <div class="lawcon"><p><input name="joNoList" value="2:1:unused"/>
         <span class="bl">제2조의1</span>① 예시</p><p>1. 삭제 <span class="sfon">개정</span></p>
         <p>2. 등록</p><p>② 삭제</p></div></html>''')
        n, _, _ = parse(dict(id='K',name='예시법',number=1,effective='20260101'), doc)
        self.assertEqual(n['K:2-1:1:1'], 'deleted')
        self.assertEqual(n['K:2-1:1:2'], 'live')
        self.assertEqual(n['K:2-1:2:0'], 'deleted')

    def test_projection(self):
        src = records('sources.tsv')
        refs = records('references.tsv')
        self.assertEqual(len(src), 47)
        self.assertEqual(sum(int(r[5]) for r in src), 3288)
        self.assertEqual(len(records('history.tsv')), 13)
        self.assertEqual(len(records('wipo.tsv')), 57)
        self.assertEqual(len(records('former.tsv')), 4)
        self.assertEqual(sum(int(r[2]) for r in records('excluded.tsv')), 1224)
        self.assertEqual(len(set(r[-1] for r in refs if r[-2] == 'pct')), 93)
        self.assertEqual(sum(1 for r in refs if r[-2] == 'pct' and r[-1].startswith('a')), 81)
        self.assertTrue(all(r[2] <= '20261213' for r in src))
        self.assertEqual(len(refs), len({(r[0],r[1],r[2],r[-2]=='pct') for r in refs}))


class LeanReplay(unittest.TestCase):
    def replay(self, filename=None, old='', new='', reason=None):
        with tempfile.TemporaryDirectory() as tmp:
            for f in ('lean-toolchain','nodes.tsv','references.tsv','roles.tsv','review.tsv','former.tsv','Audit.lean'):
                shutil.copyfile(HERE/f, Path(tmp,f))
            if filename:
                path = Path(tmp,filename)
                text = path.read_text(encoding='utf8')
                self.assertIn(old,text)
                path.write_text(text.replace(old,new,1),encoding='utf8',newline='\n')
            env = dict(os.environ, LEAN_PATH=str(HERE/'.lake/build/lib/lean'))
            result = subprocess.run(['lean','--run','Audit.lean'],cwd=tmp,env=env,
                                    stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf8')
            if reason:
                self.assertNotEqual(result.returncode, 0, result.stdout)
                self.assertIn(reason, result.stdout)
            else:
                self.assertEqual(result.returncode, 0, result.stdout)
                self.assertIn('PASS: observations reproduced',result.stdout)

    def test_replay(self):
        self.replay()

    def test_reinstated_article(self):
        self.replay('nodes.tsv', '\nG:50:0:0\tdeleted\n','\nG:50:0:0\tlive\n','review set changed')

    def test_missing_treaty_target(self):
        self.replay('nodes.tsv', '\nr16bis.1(a)\tlive\n','\nr16bis.1(a)\tdeleted\n','review set changed')

    def test_old_text_changed(self):
        self.replay('former.tsv','live\tlive\t1\t0','live\tlive\t0\t0','historical witness')

    def test_wrong_pct_subparagraph(self):
        self.replay('nodes.tsv','\nr20.3(b)(ii)\tlive\n','\nr20.3(b)(ii)\tdeleted\n',
                    'review set changed')

    def test_range_endpoint(self):
        self.replay('nodes.tsv','\nWr:56:4:0\tdeleted\n', '\nWr:56:4:0\tlive\n','review set changed')

    def test_period_list(self):
        self.replay('references.tsv','제106조의39제1항\tsame-rule\tPr:106-39:1:0',
                    '제106조의14제5항\tsame-rule\tPr:106-14:5:0', 'additional fee comparison changed')

    def test_role_drift(self):
        self.replay('roles.tsv','P:203:2:0\t0\t1','P:203:2:0\t1\t0','role changed')

    def test_corrected_reference(self):
        self.replay('references.tsv','제203조제2항\tnamed\tP:203:2:0',
                    '제203조제3항\tnamed\tP:203:3:0','expected reference not present')


if __name__ == '__main__':
    unittest.main(verbosity=2)

