"""Negative and neutral controls for the geometry and form-label theorems."""
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
TESTS = [
    ('baseline','','',None),
    ('small shift', '67181, 42913, 63459','67181, 42914, 63459',None),
    ('fix suffix','별지제13호의5호서식','별지제13호의5서식','extra_designators'),
    ('fix heading','별지제26호의3호서식','별지제26호의3서식','printed_designator'),
    ('move o inside','(51480, 51898)','(51380, 51420)','clipped_tail'),
    ('edge contact only','67181, 42913, 63459','67181, 44229, 63459','seal_counts'),
    ('miss in y','67181, 42913, 63459','67181, 42913, 67181','seal_counts')]


def run():
    facts = (HERE/'DraftLayoutFacts.lean').read_text('utf8')
    code = (HERE/'DraftLayout.lean').read_text('utf8').split('import DraftLayoutFacts',1)[1]
    with tempfile.TemporaryDirectory(prefix='pine-layout-') as tmp:
        for n,(name,before,after,expected) in enumerate(TESTS):
            if n and facts.count(before)!=1:
                raise ValueError(name)
            content = 'import Std\n'+(facts.replace(before,after) if n else facts)+code
            p = Path(tmp)/f'Sample{n}.lean'
            p.write_text(content,encoding='utf8')
            result = subprocess.run(['lean',str(p)],cwd=HERE,encoding='utf8',
                                    capture_output=True,timeout=300)
            text = result.stdout+result.stderr
            found = list(re.finditer(r':(\d+):\d+: error: ',text))
            if not expected:
                ok = result.returncode==0 and not found
            else:
                theorem = ''
                if len(found)==1:
                    line = int(found[0][1])
                    lines = content.splitlines()[:line]
                    theorem = re.findall(r'^theorem (\w+)', '\n'.join(lines), re.M)[-1]
                ok = (result.returncode==1 and theorem==expected and
                      'proved that the proposition' in text and 'is false' in text)
            if not ok:
                raise RuntimeError(f'{name} expected {expected}\n'+text[:1100])
            print(name,'rejected by '+expected if expected else 'passed',flush=True)
    print('PASS 1 baseline + 1 neutral, 5 changed inputs rejected')


if __name__=='__main__':
    run()
