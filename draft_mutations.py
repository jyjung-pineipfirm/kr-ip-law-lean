"""Change one input of a closed Lean proof. Never change proof bodies or repository data."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
# (declaration, old fragment, replacement, specific proof expected to reject, replace-all)
BREAKS = [
    ('corrections','(18, 15)','(24, 9)','form_lag',False),
    ('requests','(18, 12)','(18, 13)','form_lag',False),
    ('applicationBases','[24,','[18,','timing_change',False),
    ('examples','Irbesartan','한글','script_witness',False),
    ('instruction','국어로음역','영어로표기','script_witness',False),
    ('reinsertedByOrder','특허청장','지식재산처장','design_regression',False),
    ('productLabels','상표명','상품명','product_field',False),
    ('repetitions','있는','없는','adjacent_words',False),
    ('delimiters','[예】','[예]','bracket_witnesses',False),
    ('correctFields','전자우편주소】','전자우편주소','bracket_witnesses',False),
    ('committees','심의의원회','심의위원회','committee_witness',False),
    ('roundingWords','올림한다','버린다','spelling_and_operation',False),
    ('chartAfter','[5,','[4,','chart_edit_preserves_old_prefix',False),
    ('propertyOffices','기획재정부장관','재정경제부장관','government_property',False),
    ('examStop','20151231','20261231','old_fee_proviso',False),
    ('targetNote',':= 3',':= 2','literal_target_fails',False),
    ('tableOne','외국인에게대여','산업통상자원부장관외국인에게대여','literal_target_fails',True),
    ('tableOne','산업통상자원부장관','산업통상부장관','alternative_target_changes_text',True),
    ('tableTwo','산업통상부장관','산업통상자원부장관','adjacent_edits_match',False),
    ('contentOffices','미래창조과학부장관','과학기술정보통신부장관','former_ministry',False),
    ('varietyNumbers','(52, 0), (54, 0)','(52, 0), (53, 0), (54, 0)','gap_since_enactment',False),
    ('stagedStart','20270101','20260101','phased_numbers',False),
    ('lastDay','20271031','20261031','continued_scope',False),
    ('feeBoxes','설정등록료','연차등록료','wrong_box',False),
    ('opposition','[30,','[60,','publication_boundary',False),
    ('refusal','[3,','[1,','service_boundary',False),
    ('examYears','[3,','[5,','exam_transition',False),
    ('relatedYears','[3,','[1,','related_transition',False),
    ('annualStart','4, 2','4, 4','annual_start_year',False),
    ('designRevival','14, 6','15, 6','revival_dates',False),
    ('changeClasses','단체표장등록출원','서비스표등록출원','no_service_class',False),
    ('lateBands','(6, 18)','(6, 17)','late_table',False),
    ('trademarkPayment','[2,','[3,','decision_vs_receipt',False),
    ('formerProofDays',':= 30',':= 40','deleted_procedure',False),
    ('enP','324000','324001','annual_controls',False),
    ('enDP','(4, 20','(5, 20','annual_controls',False),
    ('deliveryModes','"청사", "송달함"','"청사", "청사"','delivery_history',False),
    ('international','(3, 213)','(2, 212)','pct_controls',False),
    ('portalExample','(3, 213)','(2, 212)','pct_controls',False),
    ('englishEditions','(2, 212), (2, 212)','(2, 212), (3, 213)','pct_history',False),
    ('sameSevenEight','[false, true','[false, false','pct_history',False),
]
# These perturbations preserve the actual predicates being tested. They do not
# claim that the resulting alternative texts are legally accurate.
NEUTRAL = [
    ('examples','Irbesartan','LATIN',None,False),
    ('languageFields','일반명','다른명칭',None,False),
    ('delimiters','법정대리인','대리인',None,False),
    ('chartEdit','산업재산인력과','이전부서',None,False),
    ('tableOne','외국인에게대여','다른문장',None,True),
    ('enP','(13, 15, 324000, 49000), (16, 25,','(13, 25,',None,False),
]


def run(jobs):
    frozen = (ROOT/'DraftFacts.lean').read_text('utf8')
    model = (ROOT/'Drafting.lean').read_text('utf8').split('import DraftFacts',1)[1]
    cases = [('baseline','','',None,False)] + NEUTRAL + BREAKS
    with tempfile.TemporaryDirectory(prefix='pine-draft-') as work:
        def test(pair):
            i, (name,x,y,want,all_matches) = pair
            data = frozen
            if i:
                line, = [s for s in data.splitlines() if s.startswith('def '+name+' : ')]
                if x not in line or x == y:
                    raise ValueError((name,x))
                data = data.replace(line,line.replace(x,y,-1 if all_matches else 1))
            content = 'import Std\n'+data+model
            path = Path(work)/f'Check{i:02d}.lean'
            path.write_text(content,encoding='utf8')
            res = subprocess.run(['lean',str(path)],cwd=ROOT,encoding='utf8',capture_output=True,timeout=180)
            log = res.stdout + res.stderr
            errors = list(re.finditer(r':(\d+):\d+: error: ',log))
            proved_false = set()
            for j,e in enumerate(errors):
                loc = int(e[1])
                chunk = log[e.start():errors[j+1].start() if j+1<len(errors) else len(log)]
                if 'proved that the proposition' in chunk and 'is false' in chunk:
                    preceding = '\n'.join(content.splitlines()[:loc])
                    names = re.findall(r'^theorem (\w+)',preceding,re.M)
                    if names:
                        proved_false.add(names[-1])
            ok = (res.returncode == 0 and not errors) if not want else (
                res.returncode == 1 and want in proved_false and
                all('proved that the proposition' in log[e.start():e.end()+90] for e in errors))
            if not ok:
                raise RuntimeError(f'{name} expected {want}, got {proved_false}\n'+log[:1200])
            return f'{i:02d} {name} '+('reject '+want if want else 'pass')
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            for msg in pool.map(test,enumerate(cases)):
                print(msg,flush=True)
    print(f'PASS 1 baseline + {len(NEUTRAL)} neutral, {len(BREAKS)} broken inputs rejected')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--jobs', type=int, choices=range(1,5), default=2)
    run(parser.parse_args().jobs)
