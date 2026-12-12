#!/usr/bin/env python3
"""Independent check (plain Python, no Lean) of the binary covering codes in this folder. For each code: the word
file (one word per line, char j = coordinate j) has M distinct words of length n, equals the list in lean/<name>.lean
(bit j = coordinate j), and every one of the 2^n binary words is within Hamming distance R of a codeword.
Red controls (must be refused): one word deleted, and radius R - 1."""
import itertools, re, sys
CODES = [('K15_3', 15, 3, 104, 'codes/K2_15_3/K15_3_9414860_M104.txt'),
         ('K17_3', 17, 3, 316, 'codes/K2_17_3/K2_17_3_c1_M316.txt'),
         ('K17_4', 17, 4, 104, 'codes/K2_17_4/K17_4_ADS_K2_15_3_i0_M104.txt'),
         ('K18_4', 18, 4, 160, 'codes/K2_18_4/K2_18_4_772965322_M160.txt'),
         ('K20_6', 20, 6, 54, 'codes/K2_20_6/K2_20_6_811780754_M54.txt'),
         ('K21_4', 21, 4, 768, 'codes/K2_21_4/K21_4_2_M768.txt'),
         ('K22_7', 22, 7, 48, 'codes/K2_22_7/K2_22_7_507629125_M48.txt')]
def covered(code, n, rad):
    masks = [sum(1 << j for j in s) for r in range(rad + 1) for s in itertools.combinations(range(n), r)]
    seen = bytearray(1 << n)
    for c in code:
        for m in masks: seen[c ^ m] = 1
    return sum(seen)
allgood = True
for name, n, R, M, path in CODES:
    words = [l.strip() for l in open(path) if l.strip()]
    assert all(len(w) == n and set(w) <= {'0', '1'} for w in words)
    code = [sum(1 << j for j, ch in enumerate(w) if ch == '1') for w in words]
    lean = [int(x) for x in re.search(r':= \[(.*?)\]', open(f'lean/{name}.lean').read(), re.S).group(1).replace('\n', ' ').split(',')]
    full, red1, red2 = covered(code, n, R), covered(code[1:], n, R), covered(code, n, R - 1)
    good = (len(code) == M == len(set(code)) and sorted(code) == lean and full == 1 << n and red1 < 1 << n and red2 < 1 << n)
    print(f"{name}: n={n} R={R} words={len(code)} distinct={len(set(code))} equals_lean={sorted(code) == lean} "
          f"covered={full}/{1 << n} red_del={red1} red_r={red2} {'PASS' if good else 'FAIL'}")
    allgood &= good
print("ALL PASS" if allgood else "FAIL"); sys.exit(0 if allgood else 1)
