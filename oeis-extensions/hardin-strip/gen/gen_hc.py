"""Row 42, D3 step 51 (12 Dec 2026): generator for the Hardin subblock strip family on top of the general Lean lemma
lean/QVStrip.lean (cnt_eq_cert / strip_sound).  Entry = OEIS "Number of (n+1) X k binary arrays with no 2 X 2 subblock
<determinant|trace> equal to any horizontal or vertical neighbor 2 X 2 subblock <...>".
Per entry it writes lean/inst/<A>.lean (statement a n := cnt f k n = the array count of the name; theorems: every listed
term, every Empirical line for all n in its range) and lean/inst/<A>_RED.lean (same check with data[0]+1: must FAIL).
Program A: the matrix of QVStrip.mkM rebuilt in Python (states a*N+b), Krylov minimal polynomial -> ann (e = 0), K.
Program B: brute force over all (n+1) X k arrays for (n+1)k <= 20, must equal program A.
usage: gen_hc.py [--maxk K] [A-numbers...]   (no A-numbers: every family entry with k <= maxk)"""
import json, re, sys, itertools, time
from fractions import Fraction
DUMP = '/Volumes/Extreme SSD/quantavane-archive/oeis-proofs/big/all_entries.jsonl'
OUT = __file__.rsplit('/', 1)[0] + '/lean/inst/'
PAT = re.compile(r'^Number of \(n\+1\) ?X ?(\d+) binary arrays with no 2 ?X ?2 subblock (determinant|trace) equal to any horizontal or vertical neighbou?r 2 ?X ?2 subblock (determinant|trace)\.?$')
F = {'determinant': (lambda a, b, c, d: a * d - b * c, 'detF'), 'trace': (lambda a, b, c, d: a + d, 'trF')}
def bit(k, x, j): return (x >> j) & 1 if j < k else 0
def cval(f, k, x, y, j): return f(bit(k, x, j), bit(k, x, j + 1), bit(k, y, j), bit(k, y, j + 1))
def Qc(f, k, x, y): return all(cval(f, k, x, y, j) != cval(f, k, x, y, j + 1) for j in range(k) if j + 2 < k)
def Pc(f, k, x, y, z): return all(cval(f, k, x, y, j) != cval(f, k, y, z, j) for j in range(k) if j + 1 < k)
def progA(f, k):
    N = 2 ** k; S = N * N
    q = [[Qc(f, k, a, b) for b in range(N)] for a in range(N)]
    rows = []
    for s in range(S):
        a, b = divmod(s, N)
        rows.append({b * N + c: 1 for c in range(N) if q[a][b] and Pc(f, k, a, b, c)})
    v = [1 if q[s // N][s % N] else 0 for s in range(S)]
    return rows, v
def mul(rows, x): return [sum(x[t] for t in r) for r in rows]
def minpoly(rows, v):
    basis, W = [], [list(v)]
    while True:
        D = len(W) - 1; x = [Fraction(t) for t in W[-1]]; comb = [Fraction(0)] * D + [Fraction(1)]
        for piv, bv, bc in basis:
            if x[piv]:
                g = x[piv] / bv[piv]; x = [p - g * r for p, r in zip(x, bv)]
                comb = [p - g * (bc[i] if i < len(bc) else 0) for i, p in enumerate(comb)]
        if not any(x):
            c = [-comb[i] for i in range(D)]; assert all(t.denominator == 1 for t in c); return [int(t) for t in c]
        basis.append((next(i for i, t in enumerate(x) if t), x, comb)); W.append(mul(rows, W[-1]))
def brute(f, k, R):
    def ok(A):
        sv = lambda i, j: f(A[i][j], A[i][j + 1], A[i + 1][j], A[i + 1][j + 1])
        for i in range(R - 1):
            for j in range(k - 1):
                if j + 2 < k and sv(i, j) == sv(i, j + 1): return False
                if i + 2 < R and sv(i, j) == sv(i + 1, j): return False
        return True
    rws = list(itertools.product((0, 1), repeat=k))
    return sum(1 for A in itertools.product(rws, repeat=R) if ok(A))
def recs(e):
    out = []
    for fl in e.get('F', []):
        if 'mpirical' not in fl or 'a(n)' not in fl: continue
        m = re.search(r'a\(n\)\s*=\s*([^.;]*?)(?:\s+for\s+n\s*(>=?)\s*(\d+))?\s*\.?\s*$', fl.strip())
        if not m: continue
        rhs = m.group(1).replace(' ', ''); C = {}
        for sg, c, lag in re.findall(r'([+-]?)(\d*)\*?a\(n-(\d+)\)', rhs): C[int(lag)] = (-1 if sg == '-' else 1) * int(c or 1)
        if re.sub(r'[+-]?\d*\*?a\(n-\d+\)', '', rhs): continue        # other terms (constants, n): not a plain recurrence
        start = (int(m.group(3)) + (0 if m.group(2) == '>=' else 1)) if m.group(3) else None
        out.append((fl.strip(), C, start))
    return out
def lean_list(xs): return '[' + ', '.join(str(x) for x in xs) + ']'
def gen(e, maxk):
    m = PAT.match(e['N'].strip())
    if not m or m.group(2) != m.group(3): return None, 'not family'
    k = int(m.group(1)); fname = m.group(2); f, fl = F[fname]
    if k > maxk: return None, 'k=%d > maxk' % k
    off = int(e['O'].split(',')[0]); data = list(map(int, e['S'].split(',')))
    if off != 1: return None, 'offset %d' % off
    t0 = time.time(); rows, v = progA(f, k); ann = minpoly(rows, v); D = len(ann)
    rs = recs(e); claims = []
    for txt, C, st in rs:
        o = max(C); rho = [1] + [-C.get(g, 0) for g in range(1, o + 1)]; st = max(st or 0, o + 1, len(rho))
        claims.append((txt, rho, st, C))
    mm = max([max(st, 1 + len(rho)) for _, rho, st, _ in claims] + [0])
    K = max(mm + D - 1, len(data), D + 1) + 1
    W = [v]
    for _ in range(K + 5): W.append(mul(rows, W[-1]))
    a = {n: sum(W[n - 1]) for n in range(1, K + 2)}; a[0] = 2 ** k
    okA = all(a[1 + i] == data[i] for i in range(len(data)))
    okB = all(brute(f, k, R) == a[R - 1] for R in range(2, max(2, 20 // k) + 1))
    okR = all(all(sum(r * a[n - i] for i, r in enumerate(rho)) == 0 for n in range(st, K + 1)) for _, rho, st, _ in claims)
    if not (okA and okB and okR): return None, 'python check failed A=%s B=%s rec=%s' % (okA, okB, okR)
    A = e['A']; N = 2 ** k
    head = ['import QVStrip', '', 'set_option autoImplicit false', 'set_option maxRecDepth 200000', 'set_option maxHeartbeats 0', '',
            'namespace QVStrip.%s' % A, 'open QVOEIS QVStrip', '',
            '/-! OEIS %s. Name: %s Offset %d. Data terms listed: %d.' % (A, e['N'].strip().replace('-/', '- /'), off, len(data)), '',
            '`a n` below is DEFINED as the number of (n+1) X %d binary arrays obeying the rule of the name (`QVStrip.cnt`, a' % k,
            'Fintype.card of a subtype of `Fin (n+1) → Fin %d → Fin 2`).  The general lemma `QVStrip.strip_sound` (proved once)' % k,
            'turns the kernel check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself. -/', '',
            '/-- the number of (n+1) X %d binary arrays with no 2 X 2 subblock %s equal to any horizontal or vertical neighbour 2 X 2 subblock %s -/' % (k, fname, fname),
            'noncomputable abbrev a (n : ℕ) : ℕ := cnt %s %d n' % (fl, k), '',
            'def C : Cert where', '  M := mkM (2 ^ %d) (Qc %s %d) (Pc %s %d)' % (k, fl, k, fl, k), '  v := v0 (2 ^ %d) (Qc %s %d)' % (k, fl, k),
            '  u := uL (2 ^ %d)' % k, '  n0 := 1', '  early := [%d]' % (2 ** k), '  e := 0', '  ann := %s' % lean_list(ann), '',
            'def claims : List Claim := [%s]' % ', '.join('⟨%s, %d⟩' % (lean_list(rho), st) for _, rho, st, _ in claims)]
    def body(dat, red):
        L = ['def data : List Int := %s' % lean_list(dat), '',
             '/-- the kernel check (%s) -/' % ('RED: data[0] + 1, this must FAIL' if red else 'certificate, every claim, every listed term'),
             'theorem chk : C.check %d claims 1 data = true := by decide +kernel' % K, '']
        if red: return L
        L += ['theorem sound : (∀ cl, cl ∈ claims → cl.ρ.length ≤ cl.start → ∀ n, cl.start ≤ n →',
              '      resid cl.ρ (fun n => (cnt %s %d n : ℤ)) n = 0) ∧' % (fl, k),
              '    (∀ i, i < data.length → (cnt %s %d (1 + i) : ℤ) = nth data i) :=' % (fl, k),
              '  strip_sound %s %d C %d claims 1 data rfl rfl rfl rfl (Nat.le_refl 1) chk' % (fl, k, K), '',
              '/-- every listed OEIS term: a(1), a(2), ... -/',
              'theorem data_match : ∀ i, i < data.length → (a (1 + i) : ℤ) = nth data i := sound.2', '']
        for j, (txt, rho, st, C) in enumerate(claims):
            rhs = ' + '.join('%d * (a (n - %d) : ℤ)' % (c, g) for g, c in sorted(C.items())).replace('+ -', '- ')
            L += ['/-- OEIS %s formula (verbatim): `%s` -- here proved for every n >= %d -/' % (A, txt.replace('`', "'"), st),
                  'theorem formula_%d : ∀ n : ℕ, %d ≤ n → (a n : ℤ) = %s := by' % (j + 1, st, rhs),
                  '  intro n hn',
                  '  have h := sound.1 ⟨%s, %d⟩ (by simp [claims]) (by decide) n hn' % (lean_list(rho), st),
                  '  simp only [resid, lsum_cons, lsum_nil, Nat.zero_add, Nat.reduceAdd, Nat.sub_zero, Int.one_mul, Int.add_zero] at h',
                  '  try simp only [a]', '  omega', '']
        L += ['#print axioms data_match'] + ['#print axioms formula_%d' % (j + 1) for j in range(len(claims))]
        return L
    tail = ['', 'end QVStrip.%s' % A, '']
    open(OUT + A + '.lean', 'w').write('\n'.join(head + body(data, False) + tail))
    red = [data[0] + 1] + data[1:]
    open(OUT + A + '_RED.lean', 'w').write('\n'.join(head + body(red, True) + tail).replace('namespace QVStrip.%s' % A, 'namespace QVStrip.%s_RED' % A).replace('end QVStrip.%s' % A, 'end QVStrip.%s_RED' % A))
    return dict(A=A, k=k, f=fname, D=D, K=K, claims=len(claims), data=len(data), secs=round(time.time() - t0, 2), kernel_units=K * N ** 4), 'ok'
if __name__ == '__main__':
    args = sys.argv[1:]; maxk = 4
    if args[:1] == ['--maxk']: maxk = int(args[1]); args = args[2:]
    want = set(args); fam = 0; out = []
    for l in open(DUMP):
        if 'subblock' not in l or 'neighbo' not in l: continue
        e = json.loads(l)
        if not PAT.match(e['N'].strip()): continue
        fam += 1
        if want and e['A'] not in want: continue
        r, why = gen(e, maxk); print('ENTRY', e['A'], why, json.dumps(r) if r else '')
        if r: out.append(r)
    print('RESULT gen_hc family=%d generated=%d (maxk %d)' % (fam, len(out), maxk))
