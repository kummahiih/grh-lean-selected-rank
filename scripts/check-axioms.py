#!/usr/bin/env python3
"""Check all requested Lean axiom reports, failing on missing or unexpected output."""
import re
import sys

allowed = {"propext", "Classical.choice", "Quot.sound"}
expected = set(sys.argv[1:])
if not expected:
    raise SystemExit("Supply the required theorem names.")
found = set()
for line in sys.stdin:
    print(line, end="", flush=True)
    match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", line.strip())
    if not match:
        continue
    name, items = match.groups()
    bad = set(filter(None, (items or "").split(", "))) - allowed
    if bad:
        raise SystemExit(f"Unexpected axioms for {name}: {sorted(bad)}")
    found.add(name)
missing = expected - found
if missing:
    raise SystemExit(f"Missing axiom reports: {sorted(missing)}")
print(f"Verified the axiom lists of {len(expected)} required declarations.")
