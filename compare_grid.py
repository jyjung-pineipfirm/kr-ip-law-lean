"""Independent finite oracle for CompareAudit.lean. No network or non-standard libraries.

Rules are written here as tables of sets, not as the Boolean formulas of Compare.lean.
Agreement between the two therefore catches slips in transcription. It cannot show that the
law was read correctly, because one reading stands behind both.
Dates are synthetic ranks. The enumerator tests single rules, not entire legal cases.
Calling without arguments verifies the frozen inputs and outputs without writing any file.
"""
from collections import Counter
from itertools import product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
BIT = (0, 1)
FIVE = ('kr', 'us', 'ep', 'jp', 'cn')

COLUMNS = {
    'K01a': FIVE,
    'K01b': ('patent', 'design', 'bill2222678'),
    'K01c': FIVE,
    'K02': FIVE,
    'K03a': FIVE,
    'K03b': ('now', 'repaired'),
    'K04a': FIVE,
    'K04b': ('kr', 'de', 'uk_es'),
    'K05a': FIVE,
    'K05b': ('now', 'bill2223731', 'abandon'),
    'K05c': ('all_waived', 'filer_waived'),
    'K06a': FIVE,
    'K06b': ('now', 'repaired', 'stranded'),
    'K07': FIVE,
    'K08a': ('kr_text', *FIVE[1:]),
    'K08b': ('treaty_text', 'domestic', 'treaty_priority'),
    'K09': FIVE,
    'K10': FIVE,
    'K11': ('kr_patent', 'jp_patent', 'kr_design', 'kr_trademark'),
    'K12a': FIVE,
    'K12b': ('treaty', 'domestic'),
    'K13a': ('kr', 'jp'),
    'K13b': ('appeal', 'reexamination'),
    'K13c': ('patent', 'design'),
    'K13d': ('now', 'from2027'),
    'K14': ('now', 'uniform'),
    'K15a': ('literal', 'purposive'),
    'K15b': ('reported', 'unreported'),
    'K15c': ('kr', 'jp'),
    'K16': ('patent_act', 'promotion_act'),
    'K17': ('kr', 'ep'),
    'K18': ('effective', 'printed', 'grant_stands'),
    'K19': ('suit', 'trial'),
    'K20': ('home_before', 'home_after', 'anywhere_before', 'anywhere_after'),
    'K21': ('patent', 'before_decision', 'on_appeal'),
    'K22a': FIVE,
    'K22b': ('kr', 'jp'),
    'K22c': ('open', 'reflected'),
    'K22d': ('now', 'jp', 'bill2223731'),
    'K23a': FIVE,
    'K23b': ('now', 'jp', 'bill2202604', 'bill2210297'),
}

# Causes of a missed deadline: 0 force majeure, 1 all due care taken, 2 arguable reason,
# 3 carelessness, 4 deliberate. The Korean phrase in the middle has two possible limits.
NOBODY, DISASTER, CARE, CARELESS, ANY = (), (0,), (0, 1), (0, 1, 2, 3), (0, 1, 2, 3, 4)


def reason(j):
    return tuple(c for c in range(5) if c <= j)


def row(table, *facts):
    return tuple(int(bool(table[o](*facts))) for o in FIVE)


def met(alternatives, facts):
    """At least one sufficient set of facts is present."""
    return any(set(a) <= facts for a in alternatives)


# Contributory supply as alternative sets of sufficient facts.
SUPPLY = {
    'kr': [{'only'}],
    'us': [{'urged', 'aware'}, {'only', 'core', 'aware'}],
    'ep': [{'core', k, w} for k in ('aware', 'only') for w in ('uncommon', 'urged')],
    'jp': [{'only'}, {'core', 'aware', 'uncommon'}],
    'cn': [{'only', 'aware'}, {'urged', 'aware'}],
}

# Who may attack a granted patent at the office: (interested person, anyone in the window).
GROUNDS = 'document', 'examined', 'use', 'enablement', 'matter'
ALL = set(GROUNDS)
ATTACK = {
    'kr': (ALL, {'document'}, set()),
    'us': (set(), ALL, {'document', 'examined'}),
    'ep': (set(), ALL, set()),
    'jp': (ALL, ALL, set()),
    'cn': (set(), set(), ALL),
}

# Stages of a proceeding against a granted patent, and those in which it is still pending.
STAGES = 'absent', 'board', 'suit', 'closed', 'final'
EVERY, LIVE = set(STAGES), {'board', 'suit', 'closed'}
# Stages in which a patent cannot be amended outside the invalidity proceedings.
SHUT = {'kr': {'board'}, 'us': set(), 'ep': {'board'}, 'jp': LIVE, 'cn': EVERY}
# Bars on a correction trial: stage of the cancellation request with stage of the invalidation trial.
BARS = {'kr': [(LIVE, EVERY - {'suit'}), (EVERY, {'board'})], 'jp': [(LIVE, EVERY), (EVERY, LIVE)]}
# Chances to amend once the reasons are known, during the trial or during the suit against its result.
CHANCES = {'now': {('cancellation', 'trial'), ('invalidation', 'suit')},
           'jp': {('cancellation', 'trial'), ('invalidation', 'trial')}}
CHANCES['bill2223731'] = CHANCES['now'] | CHANCES['jp']

# Sufficient facts for a patent attorney to act in court. The United States has none.
COURTS = {'kr': [{'validity'}], 'us': [], 'ep': [{'extra'}],
          'jp': [{'validity'}, {'extra', 'joint'}], 'cn': [{'extra'}]}
BEYOND = {'now': [], 'jp': [{'examined', 'joint', 'together'}, {'examined', 'joint', 'leave'}],
          'bill2202604': [{'four', 'trained', 'joint', 'together'}], 'bill2210297': [{'four', 'leave'}]}

# Fee rules before (0) and after (1) the Act in force from 16 March 2027.
FEE_LATE, FEE_SOON = {0: 'reason', 1: CARELESS}, {0: ANY, 1: CARELESS}

# Deadlines, in the order of Compare.allSteps. None: no corresponding Japanese rule was compared.
STEPS = [
    ('priority', NOBODY, CARELESS), ('priority_paper', NOBODY, CARE),
    ('examination', 'reason', CARELESS), ('claims', NOBODY, None),
    ('foreign_text', NOBODY, CARELESS), ('entry', NOBODY, CARELESS),
    ('agent', NOBODY, CARELESS), ('reexamination', 'reason', None),
    ('appeal', CARE, CARE), ('correction', 'reason', None),
    ('grant_fee', FEE_LATE, CARE), ('annuity_3_months', FEE_SOON, CARELESS),
    ('annuity_1_year', FEE_LATE, CARELESS),
]


def korean(rule, from2027, j):
    if isinstance(rule, dict):
        rule = rule[from2027]
    return reason(j) if rule == 'reason' else rule


def scenarios():
    for j, late, cause in product((1, 2), (0, 1, 30, 61, 62), range(5)):
        window, on_time = range(1, 62), late == 0
        accepted = {'kr': NOBODY, 'us': CARELESS, 'ep': CARE, 'jp': CARELESS, 'cn': reason(j)}
        keep = lambda causes: int(on_time or late in window and cause in causes)
        args = (j, 61, late, cause)
        yield 'K01a', args, tuple(keep(accepted[o]) for o in FIVE)
        yield 'K01b', args, (keep(NOBODY), keep(reason(j)), keep(CARELESS))
    for granted in BIT:
        yield 'K01c', (granted,), tuple(int(o != 'kr' and granted) for o in FIVE)

    # Months from the earlier application. The complete text is refiled or added in month t.
    for file, t, copied in product((8, 11, 12), range(8, 17), BIT):
        if file <= t:
            refile, added = set(range(file, 13)), set(range(file, file + 3)) if copied else set()
            yield ('K02', (file, 12, 2, t, copied),
                   tuple(int(t in (refile if o == 'kr' else refile | added)) for o in FIVE))

    names = ('only', 'core', 'common', 'aware', 'urged')
    for bits in product(BIT, repeat=5):
        facts = {n for n, b in zip(names, bits) if b}
        if 'common' not in facts:
            facts.add('uncommon')
        yield 'K03a', bits, tuple(int(met(SUPPLY[o], facts)) for o in FIVE)
        yield 'K03b', bits, (int(met(SUPPLY['kr'], facts)),
                             int(met(SUPPLY['kr'] + [{'core', 'aware', 'uncommon'}], facts)))

    for before, registered, exempt in product(BIT, repeat=3):
        binding = {'kr': before and {registered, exempt} != {0}}
        yield ('K04a', (before, registered, exempt),
               tuple(int(bool(binding.get(o, before))) for o in FIVE))
    for before, registered, known in product(BIT, repeat=3):
        shown = {'kr': {registered}, 'de': {1}, 'uk_es': {registered, known}}
        yield 'K04b', (before, registered, known), tuple(int(before and 1 in shown[o]) for o in shown)

    # First input: K05a invalidity proceedings pending, K05b patent licensed before the bill takes effect.
    for first, others, size in product(BIT, BIT, (0, 1, 2, 3)):
        for answers in product(BIT, repeat=size):
            everyone, holders = {others, *answers} == {1}, others == 1
            open_ = {'kr': everyone, 'jp': holders, 'cn': first}
            yield 'K05a', (first, others, *answers), tuple(int(open_.get(o, 1)) for o in FIVE)
            yield 'K05b', (others, first, *answers), (
                int(everyone), int(everyone if first else holders), int(everyone))
    for a, b, fa, fb in product(BIT, repeat=4):
        agreed = {n for n, v in (('A', a), ('B', b)) if v}
        filed = {n for n, v in (('A', fa), ('B', fb)) if v}
        yield 'K05c', (a, b, fa, fb), (int(bool(filed) or agreed == {'A', 'B'}),
                                       int(agreed | filed == {'A', 'B'}))

    # Months from filing. The nominal term ends in month 240.
    for notice, delay, approval in product(BIT, (0, 7, 24), range(230, 268)):
        early, nominal, real = range(234), range(241), range(241 + delay)
        days = {'kr': early, 'jp': real if notice else early, 'ep': nominal, 'us': real, 'cn': real}
        args = (notice, 240, delay, 6, approval)
        yield 'K06a', args, tuple(int(approval in days[o]) for o in FIVE)
        repaired = real if notice else range(234 + delay)
        yield 'K06b', args, (int(approval in early), int(approval in repaired),
                             int(approval in set(real) - set(early)))

    for interested, in_time, (code, ground) in product(
            BIT, BIT, enumerate(GROUNDS)):
        def open_to(o):
            standing, window, always = ATTACK[o]
            grounds = set(always)
            if interested:
                grounds |= standing
            if in_time:
                grounds |= window
            return int(ground in grounds)
        yield 'K07', (interested, in_time, code), tuple(map(open_to, FIVE))

    for p, gap in product((12, 20), (0, 6, 12)):
        f = p + gap
        for s in range(0, f + 3):
            users = {'kr': range(f), 'us': range(p - 12 + 1)}
            yield 'K08a', (12, p, f, s), tuple(int(s not in users.get(o, range(p))) for o in FIVE)
            yield 'K08b', (p, f, s), (int(s not in range(f)), int(s not in range(p)),
                                      int(s not in set(range(f)) - set(range(p, f))))

    for missed, cause in product(BIT, range(5)):
        accepted = {'kr': NOBODY, 'us': CARELESS, 'ep': ANY, 'jp': CARELESS, 'cn': DISASTER}
        yield ('K09', (missed, cause),
               tuple(int(not missed or cause in accepted[o]) for o in FIVE))

    for same, party, could in product(BIT, repeat=3):
        barred = {'kr': same, 'cn': same, 'jp': (same, party) == (1, 1),
                  'us': party and (same or could), 'ep': 0}
        yield 'K10', (same, party, could), tuple(int(not barred[o]) for o in FIVE)

    # A carrier is always assigned. A transmission counts where the statute lists it, and
    # otherwise only as an offer of the process made with knowledge.
    listed = {'kr_patent': set(), 'jp_patent': {'wire'}, 'kr_design': {'wire'}, 'kr_trademark': {'wire'}}
    for online, aware in product(BIT, repeat=2):
        route = 'wire' if online else 'carrier'
        yield 'K11', (online, aware), tuple(
            int(route in listed[c] | {'carrier'} | ({'wire'} if aware else set())) for c in COLUMNS['K11'])

    for p in range(15):
        for f in range(p, p + 13):
            counted = {'kr': (f, 12), 'us': (p, 12), 'ep': (f, 6), 'jp': (f, 12), 'cn': (p, 6)}
            yield ('K12a', (p, f),
                   tuple(int(counted[o][0] in range(counted[o][1] + 1)) for o in FIVE))
            yield 'K12b', (p, f), (int(f in range(13)), int(p in range(13)))

    for from2027, (code, (_, here, japan)), j, cause in product(
            BIT, enumerate(STEPS), (1, 2), range(5)):
        if japan is not None:
            yield 'K13a', (from2027, code, j, cause), (
                int(cause in korean(here, from2027, j)), int(cause in japan))
    for j, cause in product((1, 2), range(5)):
        yield 'K13b', (j, cause), (int(cause in CARE), int(cause in reason(j)))
        yield 'K13c', (j, cause), (int(cause in NOBODY), int(cause in reason(j)))
    for (code, (_, here, _)), j, cause in product(enumerate(STEPS), (1, 2), range(5)):
        yield 'K13d', (code, j, cause), tuple(int(cause in korean(here, k, j)) for k in BIT)

    for (code, shielded), s in product(enumerate((1, 1, 0, 0)), range(8, 23)):
        between = s in range(11, 20)
        yield 'K14', (code, 10, 20, s), (int(between and shielded), int(between))

    for agreed, reported, declined in product(BIT, repeat=3):
        args = (agreed, reported, declined)
        moved = int((agreed, declined) == (1, 0))
        yield 'K15a', args, (int(args == (1, 1, 0)), moved)
        for rival in BIT:
            yield 'K15c', (*args, rival), (0 if rival else moved, agreed)
    for now in range(8, 19):
        yield 'K15b', (10, 4, now), (int(now in range(15)), 1)

    # Registration day 0 means that the transfer has not been registered.
    for registered, now in product((0, 10, 14, 20), range(8, 23)):
        yield 'K16', (10, registered, now), (int(registered > 0 and now >= registered), int(now >= 10))

    ends = ('refused', 'title'), ('refused', 'other'), ('withdrawn',), ('pending',), ('void', 'title'), ('void', 'other')
    for (code, ending), judgment, in_time in product(enumerate(ends), BIT, BIT):
        yield 'K17', (code, judgment, in_time), (
            int('title' in ending and in_time), int('void' not in ending and judgment and in_time))

    for proper, objected, settled, asked in product(BIT, repeat=4):
        text = 'filed' if objected or (proper, settled, asked) == (0, 1, 1) else 'edited'
        yield 'K18', (proper, objected, settled, asked), (
            int((proper, objected) == (1, 0)), int(text == 'edited'), int(objected == 0))

    for literal, known, free, obvious in product(BIT, repeat=4):
        defences = {n for n, v in (('known', known), ('free', free), ('obvious', obvious)) if v}
        yield 'K19', (literal, known, free, obvious), (
            int(literal and not defences), int(literal and not defences - {'obvious'}))

    # Exporting joined the list of acts in 2025. "Production" is read as domestic or as anywhere.
    for only, made, exported, home in product(BIT, repeat=4):
        done = {n for n, v in (('make', made), ('export', exported)) if v}
        yield 'K20', (only, made, exported, home), tuple(
            int(bool(only and (home or anywhere) and done & listed))
            for anywhere, listed in product(BIT, ({'make'}, {'make', 'export'})))

    # Drafts in the order of filing. The last one that survives is examined. Where the refused
    # amendment is settled before the decision, winning it leaves nothing to file again.
    for retried, accepted, wrong, code in product(BIT, BIT, BIT, range(3)):
        new = retried and accepted
        survivors = {'patent': (1, wrong and not retried, new), 'before_decision': (1, wrong, new and not wrong),
                     'on_appeal': (1, wrong, new)}
        yield 'K21', (retried, accepted, wrong, code), tuple(
            int(max(n for n, kept in enumerate(survivors[c]) if kept) == code) for c in COLUMNS['K21'])

    for alive, (code, stage) in product(BIT, enumerate(STAGES)):
        yield 'K22a', (alive, code), tuple(int(alive and stage not in SHUT[o]) for o in FIVE)
    for (a, cancellation), (b, invalidation) in product(enumerate(STAGES), repeat=2):
        yield 'K22b', (a, b), tuple(
            int(not any(cancellation in x and invalidation in y for x, y in BARS[o])) for o in ('kr', 'jp'))
    for pending, asked, days in product(BIT, range(14, 26), (3, 6)):
        before_closing = range(21)
        opened = not pending or asked in before_closing
        yield 'K22c', (pending, asked, days, 20), (int(opened), int(opened and asked + days in before_closing))
    for (a, attack), (m, moment) in product(
            enumerate(('cancellation', 'invalidation')), enumerate(('trial', 'suit'))):
        yield 'K22d', (a, m), tuple(int((attack, moment) in CHANCES[k]) for k in COLUMNS['K22d'])

    for bits in product(BIT, repeat=3):
        facts = {n for n, b in zip(('validity', 'extra', 'joint'), bits) if b}
        yield 'K23a', bits, tuple(int(met(COURTS[o], facts)) for o in FIVE)
    # Suit 0 reviews a trial decision, so it always concerns one of the four rights. The examination
    # follows the training, and only an attorney who was retained can appear together.
    for (code, four), (trained, examined), (joint, together), leave in product(
            ((0, 1), (1, 0), (1, 1), (2, 0), (2, 1)), ((0, 0), (1, 0), (1, 1)), ((0, 0), (1, 0), (1, 1)), BIT):
        args = (code, four, trained, examined, joint, together, leave)
        facts = {n for n, b in zip(('four', 'trained', 'examined', 'joint', 'together', 'leave'), args[1:]) if b}
        yield 'K23b', args, tuple(int(code == 0 or met(BEYOND[k], facts)) for k in COLUMNS['K23b'])


def projection():
    lines, seen = [], set()
    states, split, korea = Counter(), Counter(), Counter()
    for rule, args, values in scenarios():
        if len(values) != len(COLUMNS[rule]) or not set(values) <= {0, 1}:
            raise ValueError(f'columns {rule} {values}')
        key = rule, args
        if key in seen:
            raise ValueError(f'duplicate {key}')
        seen.add(key)
        lines.append((rule, ','.join(map(str, args)), ''.join(map(str, values))))
        states[rule] += 1
        split[rule] += len(set(values)) > 1
        korea[rule] += COLUMNS[rule] == FIVE and values == (0, 1, 1, 1, 1)
    order = list(COLUMNS)
    if set(states) != set(order):
        raise ValueError('coverage')
    lines.sort(key=lambda r: order.index(r[0]))
    cases = ['rule\tinput\tresult'] + ['\t'.join(r) for r in lines]
    totals = ['rule\tcolumns\tstates\tsplit\tkorea_alone'] + [
        f'{r}\t{",".join(COLUMNS[r])}\t{states[r]}\t{split[r]}\t{korea[r] if COLUMNS[r] == FIVE else "-"}'
        for r in order]
    return {'compare_cases.tsv': cases, 'compare_summary.tsv': totals}


def main():
    if sys.argv[1:] not in ([], ['--emit']):
        sys.exit('usage: python compare_grid.py [--emit]')
    for name, rows in projection().items():
        data = ('\n'.join(rows) + '\n').encode('ascii')
        if sys.argv[1:]:
            (HERE / name).write_bytes(data)
        elif (HERE / name).read_bytes().replace(b'\r\n', b'\n') != data:
            sys.exit(name + ' differs from the independent enumeration')
        print(name, len(rows) - 1)


if __name__ == '__main__':
    main()
