"""Verify the publication manifest, using only Python's standard library."""
import hashlib
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parent
seen = set()
issues = []
for record in (root/'SHA256SUMS').read_text(encoding='ascii').splitlines():
    digest, name = record.split('  ', 1)
    if not re.fullmatch(r'[a-zA-Z0-9_.-]+', name) or name in seen or name in ('.', '..'):
        sys.exit('Invalid or duplicate filename: '+name)
    seen.add(name)
    path = root/name
    if not path.is_file() or hashlib.sha256(path.read_bytes().replace(b'\r\n',b'\n')).hexdigest() != digest:
        issues.append(name)
if issues or not seen:
    sys.exit('Checksum failure: '+', '.join(issues))
print(f'OK: {len(seen)} files verified (LF).')
