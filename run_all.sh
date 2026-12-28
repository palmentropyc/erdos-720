#!/bin/sh
set -eu

SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$SCRIPT_DIR"
mkdir -p logs

echo "=== Running Independent Verification 1: verify_analytic.py ==="
python3 verify_analytic.py > logs/verify_analytic.log 2>&1 || {
  cat logs/verify_analytic.log
  echo "ERROR: verify_analytic.py failed"
  exit 1
}
cat logs/verify_analytic.log

echo ""
echo "=== Running Independent Verification 2: verify_combinatorial.py ==="
python3 verify_combinatorial.py > logs/verify_combinatorial.log 2>&1 || {
  cat logs/verify_combinatorial.log
  echo "ERROR: verify_combinatorial.py failed"
  exit 1
}
cat logs/verify_combinatorial.log

echo ""
echo "=== Checking submission formatting and hygiene ==="
BODY_CHARS=$(wc -m < body.md | tr -d ' ')
echo "body.md characters: $BODY_CHARS (limit: 6000)"
if [ "$BODY_CHARS" -ge 6000 ]; then
  echo "ERROR: body.md exceeds 6000 characters"
  exit 1
fi

if grep -En '/[U]sers/|/[t]mp/|/[h]ome/|@[a-zA-Z0-9.-]+\.[a-zA-Z]{2,}' PROOF.md body.md README.md verify_analytic.py verify_combinatorial.py; then
  echo "ERROR: Found forbidden local path or email pattern in deliverables"
  exit 1
fi

echo "ALL CHECKS PASSED."
