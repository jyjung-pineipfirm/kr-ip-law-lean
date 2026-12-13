"""Independent finite oracle for LogicAudit.lean. No network or non-standard libraries.

Dates are synthetic. The enumerator tests individual predicates, not entire legal cases.
Calling without arguments verifies the frozen inputs and outputs without writing any file.
"""
from calendar import monthrange
from collections import Counter
from datetime import date, timedelta
from itertools import product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
BIT = (0, 1)


def calendar_signatures():
    """Collapse actual Gregorian triples (month 0, +31, +32) to distinct day signatures."""
    def shift(y, m, k):
        year, zero_month = divmod(12 * y + m - 1 + k, 12)
        return year, zero_month + 1

    def advance(dt, k, domestic):
        y, m = shift(dt.year, dt.month, k)
        if domestic:
            # Start on the next day. A missing corresponding start-day ends the month.
            start = dt + timedelta(days=1)
            target = shift(start.year, start.month, k)
            try:
                return date(*target, start.day) - timedelta(days=1)
            except ValueError:
                return date(*target, monthrange(*target)[1])
        try:
            return date(y, m, dt.day)
        except ValueError:
            return date(y, m, monthrange(y, m)[1])

    signatures = {}
    for y, m in product(range(1990, 2030), range(1, 13)):
        lengths = tuple(monthrange(*shift(y, m, k))[1] for k in (0, 31, 32))
        for day in (1, 15, *range(27, lengths[0] + 1)):
            dt = date(y, m, day)
            results = []
            for domestic in (True, False):
                step = advance(advance(dt, 31, domestic), 1, domestic)
                direct = advance(dt, 32, domestic)
                if (step.year, step.month) != (direct.year, direct.month):
                    raise ValueError('different final months')
                results.extend((step.day, direct.day))
            signature = lengths + (day,)
            if signatures.setdefault(signature, results) != results:
                raise ValueError('uncaptured date condition')
    return sorted(signatures.items())


def delay_sets():
    """Derive counts from actual sets of days. Keep one row per distinct input tuple."""
    days = set(range(1, 7))
    intervals = [set()] + [set(range(a, b + 1)) for a in days for b in days if a <= b]
    rows = {}
    for left, right, spare in product(intervals, intervals, (set(), {2}, {1, 2, 3}, days)):
        union = left | right
        qualified = union - spare
        key = (len(days), len(left), len(right), len(left & right), len(spare & union))
        rows[key] = (len(days - qualified), max(0, len(days) - len(left) - len(right)))
    return sorted(rows.items())


def scenarios():
    # L01. Design compared to a cure-based start. Keep equal cutoffs as a control.
    for g, s, paid, x in product(range(6), range(6), range(1, 8), range(9)):
        if g <= s < paid:
            yield 'L01', (g, s, paid, x), x in range(g + 1, paid + 1), x in range(s + 1, paid + 1)
    # L02. Inputs are event ranks. No reactivation is assumed.
    for ok, f, a, e in product(BIT, range(5), range(6), range(7)):
        if f <= a:
            yield 'L02', (ok, f, a, e), ok and e > f, ok and e > a
    # L03a. Dates on a common day-of-month. A filed at month 0, B at month k.
    for k, t in product(range(5), range(10, 20)):
        yield 'L03a', (10, 16, 15+k, t), t in range(10, 17), t <= 15+k
    # L03b. Compare two event processing policies after adding B.
    for t, now in product(range(13, 17), range(13, 19)):
        if t <= now:
            yield 'L03b', (15, t, now), t <= 15 < now, now > 15
    # L04. Origin is arbitrary. The ordinary end has already been calculated.
    for inherited, split, elapsed in product(BIT, (50, 70, 71, 99, 100, 101, 160), (0, 1, 29, 30, 31)):
        t = split + elapsed
        yield 'L04', (inherited, 100, split, t), t <= 100, (t <= 100 or inherited and elapsed <= 30)
    # L05. A rejection not yet final is the only disputed status in the second model.
    for a, b in product(range(6), repeat=2):
        yield 'L05', (a, b), len([x for x in (a, b) if x not in {2, 3, 4, 5}]) == 2, (a, b) == (0, 0)
    # L06. Measured from approval, integer anniversaries without day adjustments.
    for base, eligible in product(range(8, 19), range(10)):
        naive = min(14, base + min(5, eligible))
        yield 'L06', (base, eligible, 5, 14), max(base, naive), naive
    for args, values in delay_sets():
        yield 'L07a', args, *values
    for request, reg in product(range(3, 10), range(3, 12)):
        after_f, after_r = set(range(5, reg + 1)), set(range(request + 1, reg + 1))
        yield 'L07b', (4, request, reg), len(after_f & after_r), len(after_f | after_r)
    for work, paid in product(range(1, 7), range(8)):
        yield 'L08', (1, work, paid), paid in range(2, work + 1), 0
    for form, paid in product((0, 1, 2, 12, 28, 29, 30), range(33)):
        if form <= paid:
            yield 'L09', (0, form, 30, paid), paid-form in (0, 1) and paid < 31, paid in (0, 1)
    for sig, (kr, direct, pct, single) in calendar_signatures():
        yield 'L10a', sig, kr, direct
        yield 'L10b', sig, pct, single
        yield 'L10c', sig, kr, pct
    for foreign, trans, paid, end, now in product(BIT, BIT, BIT, (31, 32), (30, 31, 32, 33)):
        if not foreign and (trans or end == 32):
            continue
        # Exclude already expired unpaid/untranslated settings in this timing-only illustration.
        ready = (not foreign or trans) and paid
        if now <= end or ready:
            yield 'L11a', (foreign, trans, paid, end, now), ready, now > end
    for inside, submitted, requested in product(BIT, repeat=3):
        if not requested or submitted:
            yield 'L11b', (inside, submitted, requested), (inside, submitted, requested) == (1, 1, 0), inside and submitted
    for a, b, reason in product(BIT, repeat=3):
        proven = {x for x, flag in (('A', a), ('B', b)) if flag}
        yield 'L12', (a, b, reason), not (proven & {'A', 'B'} or reason), not (proven & {'B'} or reason)
    for new, first, second, now in product(BIT, range(14), range(14), range(15)):
        if first <= second <= now:
            def admitted(n):
                ordinary = set(range(4))
                extension = set(range(n, n + 4)) & set(range(13)) if new else set()
                return now in (ordinary | extension)
            yield 'L13', (new, first, second, now), admitted(first), admitted(second)
    for direct, sibling, live, month in product(BIT, BIT, BIT, (1, 35, 36, 37, 48)):
        active = live and month in range(37)
        yield 'L14', (direct, sibling, live, month), active and direct, active and (direct or sibling)
    for death in range(1960, 1971):
        old_end = date(death + 50, 12, 31)
        length = 50 if old_end < date(2013, 7, 1) else 70
        years = list(range(death + 1, death + 1 + length))
        yield 'L15a', (death,), years[-1], death + 70
    for faq, end in [(43925, 2034), (47596, 2033)]:
        yield 'L15b', (faq, 1963, end), len(range(1964, end + 1)), 70
    for name, due in [('L16d', 10), ('L16e', 20)]:
        for full, step, receipt in product(BIT, range(due+1, due+7), range(due-2, due+8)):
            credited = set(range(due+1)) | set(range(step))
            yield name, (full, due, step, receipt), full and receipt in credited, full and receipt <= due
    # L17. Enumerate possible target dates instead of subtracting the 24-month minimum.
    for r in range(37):
        permissible = set(range(r+25, 61))
        up_to_36 = set(range(37))
        yield 'L17a', (r,), bool(permissible), bool(permissible & up_to_36)
        yield 'L17b', (r,), bool(permissible & up_to_36), bool(set(range(r+24, 37)))
    for gap in range(13):
        for event in range(gap, 32):
            # Applicant already met the other conditions even when entering early.
            first = event - gap + 24
            yield 'L17c', (gap, event), bool(range(first+1, 61)), bool(range(first, 37))
    for h, intent, negligent, basis in product(BIT, repeat=4):
        via = all([h, any((intent, negligent)), basis])
        inline = (h and basis and intent) or (h and basis and negligent)
        yield 'L18a', (h, intent, negligent, basis), via, inline
        yield 'L18b', (h, intent, negligent, basis), via, bool(h and basis)
    for p, l in product(BIT, repeat=2):
        parties = {name for name, present in [('P', p), ('L', l)] if present}
        for pc, lc in product(range(p+1), range(l+1)):
            signers = {name for name, consent in [('P', pc), ('L', lc)] if consent}
            yield 'L19a', (p, l, pc, lc), parties <= signers, not parties or bool(parties & signers)
            for pd, ld in product(range(pc+1), range(lc+1)):
                exhibits = {name for name, proof in [('P', pd), ('L', ld)] if proof}
                yield 'L19b', (p, l, pc, lc, pd, ld), parties <= signers, parties <= exhibits
    for action, alive, same, together in product(BIT, repeat=4):
        # Transfer (0) and exclusive licensing (1) are separate tests of the same condition.
        ok = (same, together) == (1, 1)
        yield 'L20', (action, alive, same, together), ok, (not alive or ok)
    for claim, action in product(BIT, range(3)):
        available = {1, 2} if claim else {1}
        yield 'L21', (claim, action), action in available, action in (available | {0})
    for act, condition in product(BIT, repeat=2):
        allowed = (act, condition) != (1, 0)
        yield 'L22a', (act, condition), allowed, not act if not condition else True
        for extra in BIT:
            yield 'L22b', (act, condition, extra), allowed, (act, condition, extra) != (1, 0, 0)

def projection():
    rows = ['rule\tinput\ta\tb']
    counts, diffs, seen = Counter(), Counter(), set()
    for rule, args, a, b in scenarios():
        arg = ','.join(map(str, args))
        if (rule, arg) in seen or any(x < 0 for x in args):
            raise ValueError((rule, arg))
        seen.add((rule, arg))
        counts[rule] += 1
        diffs[rule] += int(a != b)
        rows.append(f'{rule}\t{arg}\t{int(a)}\t{int(b)}')
    summary = ['rule\tstates\tdifferent']
    for rule in sorted(counts):
        if (diffs[rule] != 0 if rule in ('L18a', 'L22a') else not 0 < diffs[rule] < counts[rule]):
            raise ValueError('need both a witness and a control: ' + rule)
        summary.append(f'{rule}\t{counts[rule]}\t{diffs[rule]}')
    return {'logic_cases.tsv': rows, 'logic_summary.tsv': summary}


def run():
    if sys.argv[1:] not in ([], ['--emit']):
        raise SystemExit('Usage: python logic_grid.py [--emit]')
    tables = projection()
    for name, lines in tables.items():
        path = HERE / name
        value = '\n'.join(lines) + '\n'
        if sys.argv[1:]:
            path.write_bytes(value.encode('ascii'))
        elif path.read_text(encoding='ascii') != value:
            raise SystemExit('Mismatch: ' + name)
    print(f"Oracle OK: {len(tables['logic_cases.tsv']) - 1} states, "
          f"{len(tables['logic_summary.tsv']) - 1} comparisons.")


if __name__ == '__main__':
    run()
