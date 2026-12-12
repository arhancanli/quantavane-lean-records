"""Independent check (exact rationals, no bitmasks) of erdos_542.variants.only_two for n <= 12:
every A subset of [1,n] with n < lcm(a,b) for all distinct a,b in A and sum 1/a > 1 is {2,3,5} or {3,4,5,7,11}."""
from fractions import Fraction
from itertools import combinations
from math import lcm
bad, hits = [], set()
for n in range(13):
    for r in range(n + 1):
        for A in combinations(range(1, n + 1), r):
            if all(n < lcm(a, b) for a, b in combinations(A, 2)) and sum(Fraction(1, a) for a in A) > 1:
                hits.add(A)
                if A not in ((2, 3, 5), (3, 4, 5, 7, 11)):
                    bad.append((n, A))
print("hits", sorted(hits), "bad", bad)
print("RESULT", "PASS" if not bad and hits == {(2, 3, 5), (3, 4, 5, 7, 11)} else "FAIL")
