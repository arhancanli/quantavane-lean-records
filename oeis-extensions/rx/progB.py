"""progB.py (D3 step 30, 12 Dec 2026): independent second program for family RX. Reads ONLY the OEIS expression string
(from progA's output: field 'expr') and the number M of coefficients; parses with sympy (input filtered to the
characters 0-9 x + - * / ^ ( ) and spaces first), sympy.fraction(together(.)) -> Poly num/den over ZZ, computes the
series by long division (Newton inversion was too slow at 1000 terms: measured, killed 11:11), and compares with
progA's coefficients. Prints AGREE/DISAGREE per entry and a summary. Run with the humavane venv (sympy 1.14).
usage: progB.py outA.jsonl outB.txt"""
import sys, json, re
import sympy as sp
from fractions import Fraction
src, out = sys.argv[1:3]
x = sp.Symbol('x')
def trunc_mul(a, b, M):
    r = [0] * min(M, len(a) + len(b) - 1)
    for i, u in enumerate(a[:M]):
        if u:
            for j in range(min(len(b), M - i)): r[i + j] += u * b[j]
    return r
def newton_inv(d, M):  # power-series inverse of d (d[0] != 0) mod x^M, exact rationals, g <- g(2 - d g)
    g = [Fraction(1, d[0])]; k = 1
    while k < M:
        k = min(2 * k, M)
        dg = trunc_mul(d[:k], g, k)
        t = [-v for v in dg]; t[0] += 2
        g = trunc_mul(g, t, k)
    return g[:M]
agree = dis = 0
with open(out, 'w') as fo:
    for line in open(src):
        j = json.loads(line)
        if not j.get('ok'): continue
        s = j['expr']
        assert re.fullmatch(r'[0-9x+\-*/^() ]+', s)
        e = sp.sympify(s.replace('^', '**'), locals={'x': x})
        n, d = sp.fraction(sp.together(e))
        pn = sp.Poly(sp.expand(n), x).all_coeffs()[::-1]; pd = sp.Poly(sp.expand(d), x).all_coeffs()[::-1]
        pn = [Fraction(int(sp.Rational(c).p), int(sp.Rational(c).q)) for c in pn]
        pd = [Fraction(int(sp.Rational(c).p), int(sp.Rational(c).q)) for c in pd]
        M = len(j['coeffs'])
        # series by long division written from the sympy polynomials (pd[0] != 0), exact rationals
        c = []
        for k in range(M):
            acc = (pn[k] if k < len(pn) else 0) - sum(pd[i] * c[k - i] for i in range(1, min(k, len(pd) - 1) + 1))
            c.append(acc / pd[0])
        ok = all(v.denominator == 1 for v in c) and [int(v) for v in c] == j['coeffs']
        agree += ok; dis += (not ok)
        fo.write(f"{j['A']} {'AGREE' if ok else 'DISAGREE'} M={M}\n")
print(f'progB AGREE {agree} DISAGREE {dis}')
