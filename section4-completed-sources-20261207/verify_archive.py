#!/usr/bin/env python3
"""Verify the archived bytes. This does NOT invoke Lean or validate theorem truth."""
import hashlib
import pathlib
import sys

root = pathlib.Path(__file__).resolve().parent
failures = []
count = 0
for line in (root / 'SHA256SUMS').read_text(encoding='utf-8').splitlines():
    expected, relative = line.split('  ', 1)
    member = pathlib.PurePosixPath(relative)
    if member.is_absolute() or '..' in member.parts:
        failures.append((relative, 'unsafe archive path'))
        continue
    path = root / relative
    try:
        actual = hashlib.sha256(path.read_bytes()).hexdigest()
    except OSError as exc:
        failures.append((relative, str(exc)))
        continue
    if actual != expected:
        failures.append((relative, 'SHA256 mismatch'))
    count += 1
if failures:
    for relative, problem in failures:
        print(f'FAIL: {relative}: {problem}', file=sys.stderr)
    raise SystemExit(1)
print(f'OK: {count} archived files match SHA256SUMS.')
print('Transport integrity only; no Lean build, axiom audit, or proof replay was run.')
