"""Replay the runtime audit in isolation and require specific failure witnesses."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parent
INPUTS = ('lean-toolchain','DraftingAudit.lean','draft_sequences.tsv','draft_gaps.tsv',
          'draft_rates.tsv','draft_calendar.tsv')


class LeanRuntime(unittest.TestCase):
    def replay(self, table='', before='', after='', reason=''):
        with tempfile.TemporaryDirectory(prefix='draft-replay-') as tmp:
            for name in INPUTS:
                shutil.copyfile(ROOT/name,Path(tmp)/name)
            if table:
                path = Path(tmp)/('draft_'+table+'.tsv')
                text = path.read_text(encoding='utf8')
                self.assertEqual(text.count(before),1)
                path.write_text(text.replace(before,after),encoding='utf8',newline='\n')
            env = dict(os.environ,LEAN_PATH=str(ROOT/'.lake/build/lib/lean'))
            p = subprocess.run(['lean','--run','DraftingAudit.lean'],cwd=tmp,env=env,
                               stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf8',
                               timeout=240)
            if reason:
                self.assertNotEqual(p.returncode,0,p.stdout)
                self.assertIn(reason,p.stdout)
            else:
                self.assertEqual(p.returncode,0,p.stdout)
                for line in ['4083 numbering groups, 18459 labels, 2 jumps','80 annual rate pairs',
                             '1944 calendar rows, differences in 465 opposition / 1520 appeal']:
                    self.assertIn('PASS '+line,p.stdout)

    def test_valid(self):
        self.replay()

    def test_wrong_label(self):
        self.replay('sequences','조\tP\t1 2 3 4 5 ','조\tP\t1 2 2 4 5 ','label anomalies')

    def test_erased_gap(self):
        self.replay('gaps','Vd\t52\t54\tgap','Vd\t52\t53\tgap','label anomalies')

    def test_edited_rate(self):
        old = 'P\t4\t36000\t20000\t36000\t20000'
        new = old[:-5]+'21000'
        self.replay('rates',old,new,new)

    def test_edited_date(self):
        old = '20260408\t20260508\t20260608\t20260708\t20260508'
        new = old.replace('20260508','20260608',1)
        self.replay('calendar',old,new,new)


if __name__ == '__main__':
    unittest.main(verbosity=2)
