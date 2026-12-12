#!/bin/sh
# Re-check the Theorem K range blocks s = 44 to 48 in Lean 4 v4.35.0 with Mathlib (tag v4.35.0,
# rev 56a005855ea17e0b0958f73ec801ae140b0a1679). Usage: ./check.sh /path/to/a/Mathlib-v4.35.0-project
# The main file must end with "depends on axioms: [propext, Classical.choice, Quot.sound]" and no error;
# each RED file must fail with errors only in its planted block: s44 lines 2486, 2488; s45 lines 2383, 2385; s46 lines 2778, 2780; s47 lines 2650, 2652; s48 lines 3061, 3063.
# s = 45 to 48 regenerate from cert_B_s48.txt (blocks S 3 to 48): python3 gen_certB_lean.py cert_B_s48.txt <s> [RED].
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$1" || exit 2
for s in 44 45 46 47 48; do for f in CertB_s$s.lean CertB_s${s}_RED.lean; do
  echo "== $f"
  lake env lean "$HERE/$f" 2>&1 | grep -E "error|depends on axioms" | head -20
done; done
# Regenerate both files from the certificate block (Python 3, standard library only) and compare:
# cd theorem-k-range && mkdir -p /tmp/tk && cp gen_certB_lean.py cert_B_s44.txt /tmp/tk && cd /tmp/tk &&
# python3 gen_certB_lean.py cert_B_s44.txt 44 && python3 gen_certB_lean.py cert_B_s44.txt 44 RED &&
# cmp CertB_s44.lean $OLDPWD/CertB_s44.lean && cmp CertB_s44_RED.lean $OLDPWD/CertB_s44_RED.lean
