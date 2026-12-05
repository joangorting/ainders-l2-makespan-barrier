#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$HERE"

LEAN_BIN="${LEAN_BIN:-lean}"

export OMP_NUM_THREADS=1
tmpdir="$(mktemp -d)"
trap 'rm -rf "$tmpdir"' EXIT
echo "=== 1. Verifying SHA256SUMS.txt ==="
shasum -a 256 -c SHA256SUMS.txt >/dev/null
echo "SHA256SUMS.txt: ALL $(wc -l < SHA256SUMS.txt | tr -d ' ') FILES OK"

echo "=== 2. Running Lean 4.33.1 (-j 1 -DwarningAsError=true, Init-only) ==="
"$LEAN_BIN" --version | grep -E '^Lean \(version 4\.33\.1[,)]'
if grep -En '(^|[^[:alnum:]_])(sorry|admit)([^[:alnum:]_]|$)' Stable.lean; then exit 1; fi
"$LEAN_BIN" -j 1 -DwarningAsError=true Stable.lean > "$tmpdir/lean.txt"
diff -u lean-check.txt "$tmpdir/lean.txt"
echo "LEAN 4.33.1 KERNEL CHECK: PASS"

echo "=== 3. Running exact-integer subset DP replay (replay.py) ==="
python3 -I replay.py > "$tmpdir/replay.json"
diff -u replay.json "$tmpdir/replay.json"
echo "EXACT SUBSET DP REPLAY: PASS"
