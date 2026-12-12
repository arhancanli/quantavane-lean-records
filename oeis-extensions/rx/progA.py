"""progA.py (D3 step 30, 12 Dec 2026): extension family RX = OEIS entries named 'Expansion of p(x)/q(x)' (rational g.f., the
name is the definition) with NO b-file. Program A: own recursive-descent parser -> rational function (num, den) over
Fraction polynomials -> coefficients by the term recurrence den*A = num. Writes per entry: terms (up to 1000 terms of
a(n), stopping before a term with more than 1000 digits), the shift s with DATA == coeffs[s:s+L], and the AST.
usage: progA.py family_cand.jsonl outA.jsonl [limit]"""
import sys, json, re
from fractions import Fraction
src, out = sys.argv[1:3]; LIM = int(sys.argv[3]) if len(sys.argv) > 3 else 10**9
TOK = re.compile(r'\s*(\d+|x|[-+*/^()])')
def tokens(s):
    s = s.strip(); i = 0; t = []
    while i < len(s):
        m = TOK.match(s, i)
        if not m: raise ValueError('tok')
        t.append(m.group(1)); i = m.end()
    return t
class P:
    def __init__(s, t): s.t = t; s.i = 0
    def pk(s): return s.t[s.i] if s.i < len(s.t) else None
    def nx(s): s.i += 1; return s.t[s.i - 1]
    def expr(s):
        e = s.term()
        while s.pk() in ('+', '-'):
            o = s.nx(); e = ('add' if o == '+' else 'sub', e, s.term())
        return e
    def term(s):
        e = s.unary()
        while s.pk() in ('*', '/'):
            o = s.nx(); e = ('mul' if o == '*' else 'div', e, s.unary())
        return e
    def unary(s):
        if s.pk() == '-': s.nx(); return ('neg', s.unary())
        if s.pk() == '+': s.nx(); return s.unary()
        return s.power()
    def power(s):
        b = s.atom()
        if s.pk() == '^':
            s.nx(); neg = False
            if s.pk() == '-': raise ValueError('negexp')
            if s.pk() == '(':  # ^(k)
                s.nx(); k = s.nx(); assert s.nx() == ')'
            else: k = s.nx()
            if not k.isdigit(): raise ValueError('exp')
            return ('pow', b, int(k))
        return b
    def atom(s):
        t = s.nx() if s.pk() is not None else None
        if t == '(':
            e = s.expr()
            if s.nx() != ')': raise ValueError('paren')
            return e
        if t == 'x': return ('x',)
        if t is not None and t.isdigit(): return ('c', int(t))
        raise ValueError('atom %r' % t)
def parse(s):
    p = P(tokens(s)); e = p.expr()
    if p.i != len(p.t): raise ValueError('trailing')
    return e
def padd(a, b): n = max(len(a), len(b)); return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]
def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        if u:
            for j, v in enumerate(b): r[i + j] += u * v
    return r
def rf(e):  # rational function as (num, den) integer polys
    k = e[0]
    if k == 'x': return [0, 1], [1]
    if k == 'c': return [e[1]], [1]
    if k == 'neg': n, d = rf(e[1]); return [-c for c in n], d
    if k in ('add', 'sub'):
        (a, b), (c, d) = rf(e[1]), rf(e[2])
        if k == 'sub': c = [-u for u in c]
        return padd(pmul(a, d), pmul(c, b)), pmul(b, d)
    if k == 'mul': (a, b), (c, d) = rf(e[1]), rf(e[2]); return pmul(a, c), pmul(b, d)
    if k == 'div': (a, b), (c, d) = rf(e[1]), rf(e[2]); return pmul(a, d), pmul(b, c)
    if k == 'pow':
        n, d = [1], [1]; a, b = rf(e[1])
        for _ in range(e[2]): n, d = pmul(n, a), pmul(d, b)
        return n, d
def strip(p):
    while len(p) > 1 and p[-1] == 0: p = p[:-1]
    return p
def toplevel(e):  # num AST, den AST when the name is one top-level quotient of polynomials (the Lean form)
    def poly_only(t): return t[0] != 'div' and all(poly_only(u) for u in t[1:] if isinstance(u, tuple))
    if e[0] == 'div' and poly_only(e[1]) and poly_only(e[2]): return e[1], e[2]
    if e[0] == 'neg' and e[1][0] == 'div' and poly_only(e[1][1]) and poly_only(e[1][2]): return ('neg', e[1][1]), e[1][2]
    return None
def series(n, d, maxterms, maxdig):
    n = strip(n); d = strip(d); d0 = d[0]
    if d0 == 0: raise ValueError('den0')
    a = []
    while True:
        k = len(a)
        s = (n[k] if k < len(n) else 0) - sum(d[j] * a[k - j] for j in range(1, min(k, len(d) - 1) + 1))
        v = Fraction(s, d0)
        if v.denominator != 1: raise ValueError('nonint')
        v = int(v)
        if len(str(abs(v))) > maxdig or len(a) >= maxterms: return a
        a.append(v)
res = {'ok': 0}
with open(out, 'w') as fo:
    for line in open(src):
        j = json.loads(line)
        if j['kind'] != 'RATGF' or j['st'] != 'NOB': continue
        if res['ok'] >= LIM: break
        r = {'A': j['A'], 'expr': j['expr'], 'off': int(j['off'].split(',')[0]), 'data': j['data']}
        try:
            e = parse(j['expr']); tl = toplevel(e)
            if tl is None: raise ValueError('not p/q')
            num, den = rf(tl[0]), rf(tl[1])
            assert num[1] == [1] and den[1] == [1]
            num, den = strip(num[0]), strip(den[0])
            L = len(r['data'])
            if L < 3: raise ValueError('data<3')
            c = series(num, den, 1000 + L + 2, 10**9 if False else 1000)
            shift = None
            for s in ([r['off'], 0] if r['off'] >= 0 else [0]):
                if c[s:s + L] == r['data']: shift = s; break
            if shift is None: raise ValueError('DATA MISMATCH')
            T = c[shift:shift + 1000]  # a(off) .. at most 1000 terms of a(n)
            if len(T) <= L: raise ValueError('no new terms')
            r.update(ok=True, shift=shift, num=num, den=den, ast=[tl[0], tl[1]], coeffs=c[:shift + len(T)], new=len(T) - L)
            res['ok'] += 1
        except (ValueError, AssertionError, ZeroDivisionError, IndexError) as ex:
            r.update(ok=False, why=str(ex)[:40]); res[str(ex)[:20]] = res.get(str(ex)[:20], 0) + 1
        fo.write(json.dumps(r) + '\n')
print('progA', res)
