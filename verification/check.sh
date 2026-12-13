#!/usr/bin/env bash
# Run from a checkout of this repository. No third-party Python packages are needed.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_ABORT_ON_PANIC=1 PYTHONDONTWRITEBYTECODE=1
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
python3 -B verification/source_audit.py
lake build BDC
for gate in PaperGate Manuscript RevisionGate; do
  lake env lean "verification/$gate.lean"
done
lake env lean verification/Index.lean > "$tmp/roots.tsv"
python3 - "$tmp/roots.tsv" <<'PY'
from pathlib import Path
import sys
entries = [line.split('\t') for line in Path(sys.argv[1]).read_text().splitlines()]
got = sorted((name, kind) for kind, name, axioms in entries)
want = sorted((name, kind) for kind, name in
              (s.split('\t') for s in Path('verification/public-roots.tsv').read_text().splitlines()))
if not want or got != want:
    raise SystemExit('Unexpected declaration inventory')
required = set(Path('verification/required-roots.txt').read_text().splitlines())
missing = required - {name for name, kind in got}
if missing:
    raise SystemExit(f'Missing manuscript declarations: {sorted(missing)}')
print(f'Checked {len(got)} public declarations, including {len(required)} required entries.')
PY
lake env lean verification/Dependencies.lean > "$tmp/proof-edges.tsv"
python3 -B verification/proof_paths.py "$tmp/proof-edges.tsv"
