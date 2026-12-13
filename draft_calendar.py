"""Independent calendar samples for DraftingAudit. No holiday or extension adjustment."""
from datetime import date, timedelta
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent


def months(t, n):
    # All examples have a corresponding day, including the first day of counting.
    if not 1 <= t.day <= 27:
        raise ValueError(t)
    start = t + timedelta(days=1)
    years, zero = divmod(start.month - 1 + n, 12)
    next_start = start.replace(year=start.year+years, month=zero+1)
    return next_start - timedelta(days=1)


def cases():
    for year in range(2021, 2027):
        for month in range(1,13):
            for day in range(1,28):
                t = date(year, month, day)
                d30 = t + timedelta(days=30)
                m2 = months(t,2)
                m3 = months(t,3)
                opposition = d30 if t >= date(2025,7,22) else m2
                appeal = m3 if t >= date(2022,4,20) else d30
                yield t, opposition, m2, appeal, d30


def render():
    lines = ['event\topposition\tfirstSentence\tappeal\tguide']
    lines.extend('\t'.join(t.strftime('%Y%m%d') for t in row) for row in cases())
    return '\n'.join(lines)+'\n'


if __name__ == '__main__':
    if sys.argv[1:] == ['--stdout']:
        sys.stdout.write(render())
    elif len(sys.argv) != 1:
        sys.exit('Use --stdout to emit TSV')
    elif render() != (ROOT/'draft_calendar.tsv').read_text('utf8'):
        sys.exit('calendar drift')
    else:
        print('OK',sum(1 for _ in cases()),'calendar rows')
