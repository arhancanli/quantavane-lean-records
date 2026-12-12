#!/usr/bin/env python3
"""Independent check (plain Python, no Lean) of the binary covering codes in this folder. For each code: the word
file (one word per line, char j = coordinate j) has M distinct words of length n, equals the list in lean/<name>.lean
(bit j = coordinate j), and every one of the 2^n binary words is within Hamming distance R of a codeword.
Red controls (must be refused): one word deleted, and radius R - 1.
For the five long codes K27_8A ... K32_10A (ADS of a repetition code with our K(25,7) 192 or K(28,8) 256 code) the
check is structural: the word file equals the ADS list, the base code is normal (numpy distance transform over all
2^25 or 2^28 words), the repetition code is normal; red controls: base with one word deleted and base at radius
R2 - 1 are not normal. K27_8A (n = 27) is also checked directly over all 2^27 words."""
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
         ('K26_5B', 26, 5, 3948, 'codes/K2_26_5/K26_5_ads180x44_M3948L.txt'),
         ('K28_6A', 28, 6, 3328, 'codes/K2_28_6/K28_6_ADS_K15_3x14_3_M3328.txt'),
         ('K16_3', 16, 3, 190, 'codes/K2_16_3/K16_3L_230877172_M190.txt'),
         ('K16_3B', 16, 3, 187, 'codes/K2_16_3/K16_3N_352915320_M187.txt'),
         ('K16_3C', 16, 3, 184, 'codes/K2_16_3/K16_3T_554183612_M184.txt'),
         ('K16_3D', 16, 3, 183, 'codes/K2_16_3/K16_3V_929578921_M183.txt'),
         ('K16_3E', 16, 3, 180, 'codes/K2_16_3/K16_3X_1030084787_M180.txt'),
         ('K24_8A', 24, 8, 48, 'codes/K2_24_8/K24_8_ADS_K22_7xrep3_M48.txt'),
         ('K26_9A', 26, 9, 48, 'codes/K2_26_9/K26_9_ADS_K22_7xrep5_M48.txt'),
         ('K28_10A', 28, 10, 48, 'codes/K2_28_10/K28_10_ADS_K22_7xrep7_M48.txt'),
         ('K27_8A', 27, 8, 192, 'codes/K2_27_8/K27_8_ADS_rep3xK25_7_M192.txt'),
         ('K29_9A', 29, 9, 192, 'codes/K2_29_9/K29_9_ADS_rep5xK25_7_M192.txt'),
         ('K31_10A', 31, 10, 192, 'codes/K2_31_10/K31_10_ADS_rep7xK25_7_M192.txt'),
         ('K30_9A', 30, 9, 256, 'codes/K2_30_9/K30_9_ADS_rep3xK28_8_M256.txt'),
         ('K32_10A', 32, 10, 256, 'codes/K2_32_10/K32_10_ADS_rep5xK28_8_M256.txt')]
ADS_A = {'K26_5A': 14, 'K26_5B': 15, 'K28_6A': 14, 'K24_8A': 21, 'K26_9A': 21, 'K28_10A': 21}
LONG = {'K27_8A': ('K25_7NS', 25, 7, 1), 'K29_9A': ('K25_7NS', 25, 7, 2), 'K31_10A': ('K25_7NS', 25, 7, 3),
        'K30_9A': ('K28_8NS', 28, 8, 1), 'K32_10A': ('K28_8NS', 28, 8, 2)}
def normal_max(code, n, i):  # max over x < 2^n of d(x, C^0) + d(x, C^1), C^b = words with coordinate i = b
    import numpy as np
    def dist(cw):
        d = np.full(1 << n, 100, dtype=np.uint8); d[np.array(cw, dtype=np.int64)] = 0
        for j in range(n):
            v = d.reshape(-1, 2, 1 << j); a = np.minimum(v[:, 0, :], v[:, 1, :] + 1); v[:, 1, :] = np.minimum(v[:, 1, :], v[:, 0, :] + 1); v[:, 0, :] = a
        return d
    s = dist([c for c in code if not (c >> i) & 1]).astype(np.uint16); s += dist([c for c in code if (c >> i) & 1])
    return int(s.max())
def lean_nat_list(f, key):
    t = open(f).read()
    return [int(x) for x in re.search(key + r' : List Nat := \[(.*?)\]', t, re.S).group(1).replace('\n', ' ').split(',')]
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
    elif name in LONG:
        base, n2, R2, tt = LONG[name]; a = 2 * tt
        C1, C2 = lean_nat_list(f'lean/{name}.lean', name + '_C1'), lean_nat_list(f'lean/{base}_D.lean', base + '_C1')
        lean = sorted(c1 % (1 << a) + (1 << a) * c2 for c1 in C1 for c2 in C2 if (c2 & 1) == ((c1 >> a) & 1))
        nb, nr = normal_max(C2, n2, 0), normal_max(C1, a + 1, a)
        rd, rr = normal_max(sorted(C2)[1:], n2, 0), 2 * (R2 - 1) + 1
        direct = covered_np(code, n, R) == 1 << n if n <= 27 else 'not run'
        good = (len(code) == M == len(set(code)) and sorted(code) == lean and C1 == [0, (1 << (a + 1)) - 1] and
                nb <= 2 * R2 + 1 and nr <= 2 * tt + 1 and rd > 2 * R2 + 1 and nb > rr and direct is not False)
        print(f"{name}: n={n} R={R} words={len(code)} distinct={len(set(code))} equals_lean={sorted(code) == lean} "
              f"base {base[:-2]} normal: max d0+d1={nb} (<= {2 * R2 + 1}) rep{a + 1} normal: {nr} (<= {2 * tt + 1}) "
              f"red_del base max={rd} red_r base > {rr}: {nb > rr} direct={direct} {'PASS' if good else 'FAIL'}")
        allgood &= good
        continue
    elif name in ADS_A or name.endswith('A'):
        lean = lean_list(name, ADS_A[name]); cov = covered_np
    else:
        lean = [int(x) for x in re.search(r':= \[(.*?)\]', open(f'lean/{name}.lean').read(), re.S).group(1).replace('\n', ' ').split(',')]
        cov = covered
    full, red1, red2 = cov(code, n, R), cov(code[1:], n, R), cov(code, n, R - 1)
    good = (len(code) == M == len(set(code)) and sorted(code) == lean and full == 1 << n and red1 < 1 << n and red2 < 1 << n)
    print(f"{name}: n={n} R={R} words={len(code)} distinct={len(set(code))} equals_lean={sorted(code) == lean} "
          f"covered={full}/{1 << n} red_del={red1} red_r={red2} {'PASS' if good else 'FAIL'}")
    allgood &= good
print("ALL PASS" if allgood else "FAIL"); sys.exit(0 if allgood else 1)
