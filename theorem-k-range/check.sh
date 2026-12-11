#!/bin/sh
# Re-check the Theorem K range block s = 44 in Lean 4 v4.35.0 with Mathlib (tag v4.35.0,
# rev 56a005855ea17e0b0958f73ec801ae140b0a1679). Usage: ./check.sh /path/to/a/Mathlib-v4.35.0-project
# The main file must end with "depends on axioms: [propext, Classical.choice, Quot.sound]" and no error;
# the RED file must fail with errors only at lines 2486 and 2488 (the planted wrong Q2).
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$1" || exit 2
for f in CertB_s44.lean CertB_s44_RED.lean; do
  echo "== $f"
  lake env lean "$HERE/$f" 2>&1 | grep -E "error|depends on axioms" | head -20
done
# Regenerate both files from the certificate block (Python 3, standard library only) and compare:
# cd theorem-k-range && mkdir -p /tmp/tk && cp gen_certB_lean.py cert_B_s44.txt /tmp/tk && cd /tmp/tk &&
# python3 gen_certB_lean.py cert_B_s44.txt 44 && python3 gen_certB_lean.py cert_B_s44.txt 44 RED &&
# cmp CertB_s44.lean $OLDPWD/CertB_s44.lean && cmp CertB_s44_RED.lean $OLDPWD/CertB_s44_RED.lean
