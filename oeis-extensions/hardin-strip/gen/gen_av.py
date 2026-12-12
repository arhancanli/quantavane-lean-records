"""gen_av.py (D3 s53, 12 Dec 2026): row-42 family "Number of n X k / k X n 0..1 arrays avoiding <H> horizontally and
<V> vertically" (3-letter patterns). Program A: transfer matrix on row codes (pairs of rows), Krylov minimal
polynomial, terms; program B: brute force over all arrays straight from the name (no transpose, no codes).
Writes lean/inst_av/<A>.lean and <A>_RED.lean (data[0]+1, must FAIL) on the general lemma lean/QVAvoid.lean.
usage: gen_av.py [--maxk K] [--list] [A...]   (no A: every family entry with width <= K)"""
import json, re, sys, itertools, time, subprocess
GIT = '/Volumes/Extreme SSD/quantavane-archive/oeis-proofs/oeisdata.git'   # read-only
BN = 20
def full_F(A):
    # the export cuts formula lines at 300 characters; read the full %F lines from the oeisdata git (read-only)
    t = subprocess.run(['git', '--git-dir=' + GIT, 'show', 'HEAD:seq/%s/%s.seq' % (A[:4], A)], capture_output=True, text=True, timeout=60).stdout
    return [l.split(' ', 2)[2] for l in t.splitlines() if l.startswith('%F ') and len(l.split(' ', 2)) == 3]
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from gen_hc import minpoly, mul, recs, lean_list, DUMP
OUT = __file__.rsplit('/', 1)[0] + '/lean/inst_av/'
PAT = re.compile(r'^Number of (n|\d+) ?X ?(n|\d+) 0\.\.1 arrays avoiding (.+?) horizontally and (.+?) vertically\.?$')
def pats(s):
    ps = [p.split() for p in re.split(r' and |, ', s)]
    if not ps or any(len(p) != 3 or any(c not in '01' for c in p) for p in ps): return None
    return [tuple(map(int, p)) for p in ps]
def bit(k, x, j): return (x >> j) & 1 if j < k else 2
def rowOK(H, k, x): return not any((bit(k, x, j), bit(k, x, j + 1), bit(k, x, j + 2)) == p for p in H for j in range(k) if j + 2 < k)
def Pa(V, k, x, y, z): return not any((bit(k, x, j), bit(k, y, j), bit(k, z, j)) == p for p in V for j in range(k))
def progA(H, V, k):
    N = 2 ** k; ok = [rowOK(H, k, x) for x in range(N)]
    rows = [{(s % N) * N + c: 1 for c in range(N) if ok[s // N] and ok[s % N] and Pa(V, k, s // N, s % N, c)} for s in range(N * N)]
    v = [1 if ok[s // N] and ok[s % N] else 0 for s in range(N * N)]
    return rows, v, sum(ok)
def brute(H, V, R, C):      # R rows, C columns, straight from the name
    def ok(A):
        for i in range(R):
            for j in range(C - 2):
                if (A[i][j], A[i][j + 1], A[i][j + 2]) in H: return False
        for i in range(R - 2):
            for j in range(C):
                if (A[i][j], A[i + 1][j], A[i + 2][j]) in V: return False
        return True
    rws = list(itertools.product((0, 1), repeat=C))
    return sum(1 for A in itertools.product(rws, repeat=R) if ok(A))
def gen(e, maxk):
    m = PAT.match(e['N'].strip())
    if not m: return None, 'not family'
    H, V = pats(m.group(3)), pats(m.group(4))
    if not H or not V: return None, 'pattern parse'
    if m.group(1) == 'n' and m.group(2).isdigit(): k, T = int(m.group(2)), False          # n rows, k columns
    elif m.group(2) == 'n' and m.group(1).isdigit(): k, T = int(m.group(1)), True         # k rows, n columns
    else: return None, 'shape'
    if k > maxk: return None, 'k=%d > maxk' % k
    off = int(e['O'].split(',')[0]); data0 = list(map(int, e['S'].split(',')))
    if off > 2: return None, 'offset %d' % off
    data = data0[2 - off:]                       # listed terms from n = 2 on (n = 1 is outside the 2-row lemma)
    Hs, Vs = (V, H) if T else (H, V)             # strip direction: transpose exchanges the roles
    if any(len(x) >= 299 for x in e.get('F', [])): e = dict(e, F=full_F(e['A']))
    t0 = time.time(); rows, v, nok = progA(Hs, Vs, k); ann = minpoly(rows, v); D = len(ann)
    claims = []
    for txt, Cf, st in recs(e):
        o = max(Cf); rho = [1] + [-Cf.get(g, 0) for g in range(1, o + 1)]; st0 = st
        st = max(st or 0, o + 2, len(rho) + 1); claims.append((txt, rho, st, Cf, st0))
    mm = max([st + 1 for _, _, st, _, _ in claims] + [0])
    K = max(mm + D, len(data) + 3, D + 3) + 1
    W = [v]
    for _ in range(K + 5): W.append(mul(rows, W[-1]))
    a = {n: sum(W[n - 2]) for n in range(2, K + 3)}; a[1] = nok; a[0] = 1
    okA = all(a[2 + i] == data[i] for i in range(len(data))) and (off > 1 or a[1] == data0[0])
    nb = [n for n in range(1, 8) if n * k <= BN]
    okB = all(brute(H, V, *((k, n) if T else (n, k))) == a[n] for n in nb)
    okR = all(all(sum(r * a[n - i] for i, r in enumerate(rho)) == 0 for n in range(st, K + 1)) for _, rho, st, _, _ in claims)
    if not (okA and okB and okR): return None, 'python check failed A=%s B=%s(n=%s) rec=%s' % (okA, okB, nb, okR)
    A = e['A']; HL = lean_list('(%d, %d, %d)' % p for p in H); VL = lean_list('(%d, %d, %d)' % p for p in V)
    cnt = 'Avoid3.%s %s %s %d' % ('cntT' if T else 'cntA', HL, VL, k)
    QH, PV = (VL, HL) if T else (HL, VL)
    shape = '%d X n (%d rows, n columns)' % (k, k) if T else 'n X %d (n rows, %d columns)' % (k, k)
    head = ['import QVAvoid', '', 'set_option autoImplicit false', 'set_option maxRecDepth 200000', 'set_option maxHeartbeats 0', '',
            'namespace QVStrip.AV.%s' % A, 'open QVOEIS QVStrip', '',
            '/-! OEIS %s. Name: %s Offset %d. Data terms listed: %d (the %d from n = 2 on are checked here).' % (A, e['N'].strip().replace('-/', '- /'), off, len(data0), len(data)), '',
            '`a n` below is DEFINED as the number of %s binary arrays obeying the rule of the name' % shape,
            '(`Avoid3.%s`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right' % ('cntT' if T else 'cntA'),
            'horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel',
            'check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/', '',
            '/-- the number of %s 0..1 arrays avoiding %s horizontally and %s vertically -/' % (shape, m.group(3), m.group(4)),
            'noncomputable abbrev a (n : ℕ) : ℕ := %s n' % cnt, '',
            'def C : Cert where', '  M := mkM (2 ^ %d) (Avoid3.Qa %s %d) (Avoid3.Pa %s %d)' % (k, QH, k, PV, k),
            '  v := v0 (2 ^ %d) (Avoid3.Qa %s %d)' % (k, QH, k), '  u := uL (2 ^ %d)' % k, '  n0 := 2', '  early := [1, %d]' % nok,
            '  e := 0', '  ann := %s' % lean_list(ann), '',
            'def claims : List Claim := [%s]' % ', '.join('⟨%s, %d⟩' % (lean_list(rho), st) for _, rho, st, _, _ in claims)]
    hc = ('fun n hn => by rw [Avoid3.cntT_eq]; exact Avoid3.cntA_eq_cert %s %s %d C rfl rfl rfl rfl n hn' % (QH, PV, k) if T else
          'fun n hn => Avoid3.cntA_eq_cert %s %s %d C rfl rfl rfl rfl n hn' % (QH, PV, k))
    def body(dat, red):
        L = ['def data : List Int := %s' % lean_list(dat), '',
             '/-- the kernel check (%s) -/' % ('RED: data[0] + 1, this must FAIL' if red else 'certificate, every claim, every listed term from n = 2'),
             'theorem chk : C.check %d claims 2 data = true := by decide +kernel' % K, '']
        if red: return L
        L += ['theorem sound : (∀ cl, cl ∈ claims → cl.ρ.length + 1 ≤ cl.start → ∀ n, cl.start ≤ n →',
              '      resid cl.ρ (fun n => (%s n : ℤ)) n = 0) ∧' % cnt,
              '    (∀ i, i < data.length → (%s (2 + i) : ℤ) = nth data i) :=' % cnt,
              '  Avoid3.avoid_sound (fun n => %s n) C %d claims 2 data (%s) (Nat.le_refl 2) chk' % (cnt, K, hc), '',
              '/-- every listed OEIS term from n = 2 on: a(2), a(3), ... -/',
              'theorem data_match : ∀ i, i < data.length → (a (2 + i) : ℤ) = nth data i := sound.2', '']
        for j, (txt, rho, st, Cf, st0) in enumerate(claims):
            rhs = ' + '.join('%d * (a (n - %d) : ℤ)' % (c, g) for g, c in sorted(Cf.items())).replace('+ -', '- ')
            L += ['/-- OEIS %s formula (verbatim): `%s` -- here proved for every n >= %d%s -/' % (A, txt.replace('`', "'"), st, '' if st0 is not None and st0 >= st else ' (OEIS range starts earlier; earlier n not claimed)'),
                  'theorem formula_%d : ∀ n : ℕ, %d ≤ n → (a n : ℤ) = %s := by' % (j + 1, st, rhs), '  intro n hn',
                  '  have h := sound.1 ⟨%s, %d⟩ (by simp [claims]) (by decide) n hn' % (lean_list(rho), st),
                  '  simp only [resid, lsum_cons, lsum_nil, Nat.zero_add, Nat.reduceAdd, Nat.sub_zero, Int.one_mul, Int.add_zero] at h',
                  '  try simp only [a]', '  omega', '']
        L += ['#print axioms data_match'] + ['#print axioms formula_%d' % (j + 1) for j in range(len(claims))]
        return L
    tail = ['', 'end QVStrip.AV.%s' % A, '']
    open(OUT + A + '.lean', 'w').write('\n'.join(head + body(data, False) + tail))
    red = [data[0] + 1] + data[1:]
    open(OUT + A + '_RED.lean', 'w').write('\n'.join(head + body(red, True) + tail).replace('QVStrip.AV.%s' % A, 'QVStrip.AV.%s_RED' % A))
    return dict(A=A, k=k, T=T, D=D, K=K, claims=len(claims), data=len(data), brute_n=nb, secs=round(time.time() - t0, 2), kernel_units=K * 16 ** k), 'ok'
if __name__ == '__main__':
    args = sys.argv[1:]; maxk = 4
    if args[:1] == ['--maxk']: maxk = int(args[1]); args = args[2:]
    if args[:1] == ['--bn']: BN = int(args[1]); args = args[2:]
    lim = 10 ** 9
    if args[:1] == ['--limit']: lim = int(args[1]); args = args[2:]
    want = set(args); fam = 0; out = []
    for l in open(DUMP):
        if 'avoiding' not in l or 'vertically' not in l: continue
        e = json.loads(l)
        if 'dead' in e.get('K', '') or not PAT.match(e['N'].strip()): continue
        fam += 1
        if want and e['A'] not in want: continue
        if len(out) >= lim: break
        if not want and not any('mpirical' in x or 'onjectur' in x for x in e.get('F', [])): continue
        r, why = gen(e, maxk); print('ENTRY', e['A'], why, json.dumps(r) if r else '')
        if r: out.append(r)
    print('RESULT gen_av family=%d generated=%d (maxk %d)' % (fam, len(out), maxk))
