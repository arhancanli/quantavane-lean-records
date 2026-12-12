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
         ('K22_7', 22, 7, 48, 'codes/K2_22_7/K2_22_7_507629125_M48.txt'),
         ('K22_4S', 22, 4, 1408, 'codes/K2_22_4/K22_4_M1408.txt'),
         ('K26_5A', 26, 5, 4056, 'codes/K2_26_5/K26_5_ADS_K15_3x12_2_M4056.txt'),
         ('K28_6A', 28, 6, 3328, 'codes/K2_28_6/K28_6_ADS_K15_3x14_3_M3328.txt')]
def covered_np(code, n, rad):  # n > 22: numpy dilation over all 2^n words (about 1 GB of memory at n = 28)
    import numpy as np
    cur = np.zeros(1 << n, dtype=bool); cur[np.array(code, dtype=np.int64)] = True
    for _ in range(rad):
        new = cur.copy()
        for j in range(n):
            new.reshape(-1, 2, 1 << j)[...] |= cur.reshape(-1, 2, 1 << j)[:, ::-1, :]
        cur = new
    return int(cur.sum())
def lean_list(name, a):  # ADS files hold C1, C2; the code is ads a C1 C2 (CovADS.lean)
    t = open(f'lean/{name}.lean').read()
    get = lambda k: [int(x) for x in re.search(k + r' : List Nat := \[(.*?)\]', t, re.S).group(1).replace('\n', ' ').split(',')]
    C1, C2 = get(name + '_C1'), get(name + '_C2')
    return sorted(c1 % (1 << a) + (1 << a) * c2 for c1 in C1 for c2 in C2 if (c2 & 1) == ((c1 >> a) & 1))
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
    if name == 'K22_4S':  # K22_4S = 880 :: K22_4S_tl (lean/K22_4S_data.lean)
        t = open('lean/K22_4S_data.lean').read()
        lean = sorted([int(re.search(r'def K22_4S : List Nat := (\d+) ::', t).group(1))] + [int(x) for x in re.search(r'K22_4S_tl : List Nat := \[(.*?)\]', t, re.S).group(1).replace('\n', ' ').split(',')])
        cov = covered
    elif name.endswith('A'):
        lean = lean_list(name, 14); cov = covered_np
    else:
        lean = [int(x) for x in re.search(r':= \[(.*?)\]', open(f'lean/{name}.lean').read(), re.S).group(1).replace('\n', ' ').split(',')]
        cov = covered
    full, red1, red2 = cov(code, n, R), cov(code[1:], n, R), cov(code, n, R - 1)
    good = (len(code) == M == len(set(code)) and sorted(code) == lean and full == 1 << n and red1 < 1 << n and red2 < 1 << n)
    print(f"{name}: n={n} R={R} words={len(code)} distinct={len(set(code))} equals_lean={sorted(code) == lean} "
          f"covered={full}/{1 << n} red_del={red1} red_r={red2} {'PASS' if good else 'FAIL'}")
    allgood &= good
print("ALL PASS" if allgood else "FAIL"); sys.exit(0 if allgood else 1)
