"""gen_loc.py (D3 s55, 12 Dec 2026): instances of lean/QVLocal.lean (`LocRule t2 t3` over 0..q-1, boundary rows).
Three families, parsed from the OEIS name verbatim (s53/pool53.jsonl):
  NBR  'n X k ... with every element (un)equal to <set> <nbhd> adjacent elements, with upper left element zero'
  SUB2 '(n+1) X k ... with every 2X2 subblock having its diagonal sum differing from its antidiagonal sum by d' |
       '... every 2X2 subblock summing to s'
  SUB3 '(n+2) X k ... with each 3X3 subblock singular | nonsingular' |
       '... every 3X3 subblock row, column, diagonal and antidiagonal sum not equal to <set>'
Program A (brute): enumerates R X k arrays and applies the rule as read from the name (coordinates; no row codes,
no padding, no sentinel).  Program V (transfer): mirrors the Lean definitions (dg, w2, w3, Q2, P3, valid states,
vE, uS) and iterates the sparse valid-state matrix.  A must equal V for small R, V must equal every listed OEIS term,
and every parsed 'Empirical' recurrence must hold on V's terms up to K; only then are lean/instl/<A>.lean + _RED written.
usage: gen_loc.py scan MAXS MAXW            -> family table, one line per parseable entry (no files)
       gen_loc.py gen MAXS MAXW A1 A2 ...   -> write instances (+ RED) for the named entries
       gen_loc.py batch MAXS MAXW out.txt   -> write instances for every passing entry, names (+_RED) to out.txt"""
import sys, json, re, time, itertools
HERE = __file__.rsplit('/', 1)[0]
sys.path.insert(0, HERE)
import gen_hc
POOL = HERE + '/s53/pool53.jsonl'
OUT = HERE + '/lean/instl/'
import os
BRUTE = int(os.environ.get('QV_BRUTE', '70000'))   # s55: Program A array budget per R (R = 2 always if <= 70000)
HEAD = re.compile(r'^Number of (n|\(n\+([12])\)) ?X ?(\d+) (?:0\.\.(\d+)|binary) arrays? (.*)$')
NB = re.compile(r'^with every element (equal|unequal) to ((?:\d+, )*\d+(?:,? or \d+)?) (king-move|[a-z, ]+?) adjacent elements, with upper left element zero\.?$')
D2 = re.compile(r'^with every 2 ?X ?2 subblock having its diagonal sum differing from its antidiagonal sum by (\d+)\b')
S2 = re.compile(r'^with every 2 ?X ?2 subblock summing to (\d+)\.?$')
SG = re.compile(r'^with each 3 ?X ?3 subblock (singular|nonsingular)\.?$')
L3 = re.compile(r'^with every 3 ?X ?3 subblock row, column, diagonal and antidiagonal sum not equal to ((?:\d+,? )*\d+(?: or \d+)?)\.?$')
OFFS = {'horizontally': [(0, -1), (0, 1)], 'vertically': [(-1, 0), (1, 0)], 'diagonally': [(-1, -1), (1, 1)],
        'antidiagonally': [(-1, 1), (1, -1)]}
OFFS['king-move'] = sum(OFFS.values(), [])

def parse(e):
    m = HEAD.match(e['N'].strip())
    if not m: return None, 'head'
    s = int(m.group(2) or 0); k = int(m.group(3)); q = int(m.group(4)) + 1 if m.group(4) else 2; rest = m.group(5)
    sp = dict(A=e['A'], s=s, k=k, q=q)
    x = NB.match(rest)
    if x:
        words = re.split(r', | or ', x.group(3))
        if any(w not in OFFS for w in words): return None, 'nbhd ' + x.group(3)
        offs = sorted(set(sum((OFFS[w] for w in words), [])))
        sp.update(fam='NBR', rel=x.group(1), S=sorted(set(map(int, re.findall(r'\d+', x.group(2))))), offs=offs, nb=x.group(3))
        return sp, 'ok'
    x = D2.match(rest)
    if x: sp.update(fam='SUB2', kind='dstress', d=int(x.group(1))); return sp, 'ok'
    x = S2.match(rest)
    if x: sp.update(fam='SUB2', kind='sum', d=int(x.group(1))); return sp, 'ok'
    x = SG.match(rest)
    if x: sp.update(fam='SUB3', kind=x.group(1)); return sp, 'ok'
    x = L3.match(rest)
    if x: sp.update(fam='SUB3', kind='linesum', S=sorted(set(map(int, re.findall(r'\d+', x.group(1)))))); return sp, 'ok'
    return None, 'rest'

def det3(w): a, b, c, d, e, f, g, h, i = w; return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)
def lines3(w): return [w[0]+w[1]+w[2], w[3]+w[4]+w[5], w[6]+w[7]+w[8], w[0]+w[3]+w[6], w[1]+w[4]+w[7], w[2]+w[5]+w[8], w[0]+w[4]+w[8], w[2]+w[4]+w[6]]

def tests(sp):
    """Python mirrors of the Lean t2, t3 (window lists, q = outside) and their Lean text"""
    q = sp['q']; T = lambda w: True; LT = 'fun _ => true'
    if sp['fam'] == 'NBR':
        idx = [(di + 1) * 3 + (dj + 1) for di, dj in sp['offs']]; S = set(sp['S']); eq = sp['rel'] == 'equal'
        def t3(w):
            if w[1] == q and w[3] == q and w[4] != 0: return False
            n = sum(1 for i in idx if (w[i] == w[4] if eq else (w[i] != w[4] and w[i] != q)))
            return n in S
        pred = '(fun y => y == x4)' if eq else '(fun y => y != x4 && y != %d)' % q
        L3t = ('\n  | [x0, x1, x2, x3, x4, x5, x6, x7, x8] =>\n      (!(x1 == %d && x3 == %d) || x4 == 0) && %s.contains ([%s].countP %s)\n  | _ => false'
               % (q, q, gen_hc.lean_list(sorted(S)), ', '.join('x%d' % i for i in idx), pred))
        return T, t3, LT, L3t
    if sp['fam'] == 'SUB2':
        d = sp['d']
        if sp['kind'] == 'dstress':
            t2 = lambda w: abs(w[0] + w[3] - w[1] - w[2]) == d
            L2 = '\n  | [a, b, c, d] => a + d == b + c + %d || b + c == a + d + %d\n  | _ => false' % (d, d)
        else:
            t2 = lambda w: sum(w) == d
            L2 = '\n  | [a, b, c, d] => a + b + c + d == %d\n  | _ => false' % d
        return t2, T, L2, LT
    V = '[x0, x1, x2, x3, x4, x5, x6, x7, x8]'
    if sp['kind'] in ('singular', 'nonsingular'):
        z = sp['kind'] == 'singular'
        t3 = lambda w: q in w or ((det3(w) == 0) == z)
        dz = ('decide ((x0 : ℤ) * ((x4 : ℤ) * x8 - (x5 : ℤ) * x7) - (x1 : ℤ) * ((x3 : ℤ) * x8 - (x5 : ℤ) * x6)'
              ' + (x2 : ℤ) * ((x3 : ℤ) * x7 - (x4 : ℤ) * x6) = 0)')
        L3t = '\n  | %s => %s.contains %d || %s\n  | _ => false' % (V, V, q, dz if z else '!' + dz)
    else:
        S = set(sp['S'])
        t3 = lambda w: q in w or all(x not in S for x in lines3(w))
        L3t = ('\n  | %s => %s.contains %d ||\n      [x0 + x1 + x2, x3 + x4 + x5, x6 + x7 + x8, x0 + x3 + x6, x1 + x4 + x7, x2 + x5 + x8, x0 + x4 + x8, x2 + x4 + x6].all\n'
               '        (fun s => !(%s.contains s))\n  | _ => false' % (V, V, q, gen_hc.lean_list(sorted(S))))
    return T, t3, LT, L3t

def progA(sp, R):
    """brute force from the name: R X k arrays over 0..q-1"""
    q, k = sp['q'], sp['k']; n = 0
    for flat in itertools.product(range(q), repeat=R * k):
        A = [flat[i * k:(i + 1) * k] for i in range(R)]; ok = True
        if sp['fam'] == 'NBR':
            if A[0][0] != 0: continue
            for i in range(R):
                for j in range(k):
                    c = 0
                    for di, dj in sp['offs']:
                        a, b = i + di, j + dj
                        if 0 <= a < R and 0 <= b < k and ((A[a][b] == A[i][j]) == (sp['rel'] == 'equal')): c += 1
                    if c not in sp['S']: ok = False; break
                if not ok: break
        elif sp['fam'] == 'SUB2':
            for i in range(R - 1):
                for j in range(k - 1):
                    a, b, c, d = A[i][j], A[i][j + 1], A[i + 1][j], A[i + 1][j + 1]
                    if not (abs(a + d - b - c) == sp['d'] if sp['kind'] == 'dstress' else a + b + c + d == sp['d']): ok = False; break
                if not ok: break
        else:
            for i in range(R - 2):
                for j in range(k - 2):
                    w = [A[i + a][j + b] for a in range(3) for b in range(3)]
                    if sp['kind'] == 'linesum': good = all(x not in sp['S'] for x in lines3(w))
                    else: good = (det3(w) == 0) == (sp['kind'] == 'singular')
                    if not good: ok = False; break
                if not ok: break
        n += ok
    return n

def progV(sp, t2, t3, nterms, maxs):
    """mirror of QVLocal: dg / w2 / w3 / Q2 / P3 on row codes, valid states, sparse pairs, vE, uS"""
    q, k = sp['q'], sp['k']; N = q ** k
    def dg(x, c):
        if c == 0: return q
        c -= 1
        return x // q ** c % q if (x < N and c < k) else q
    D = [[dg(x, c) for c in range(k + 3)] for x in range(N + 1)]
    Q2 = [[all(t2([D[x][j + 1], D[x][j + 2], D[y][j + 1], D[y][j + 2]]) for j in range(k) if j + 1 < k) for y in range(N)] for x in range(N)]
    def P3(x, y, z): return all(t3(D[x][j:j + 3] + D[y][j:j + 3] + D[z][j:j + 3]) for j in range(k))
    S = [s for s in range(N * N) if Q2[s // N][s % N]]
    if len(S) > maxs: return None
    idx = {s: i for i, s in enumerate(S)}
    rows = [[idx[b * N + c] for c in range(N) if Q2[b][c] and P3(a, b, c)] for a, b in (divmod(s, N) for s in S)]
    vE = [1 if P3(s // N, s % N, N) else 0 for s in S]; uS = [1 if P3(N, s // N, s % N) else 0 for s in S]
    x = list(vE); terms = []
    for _ in range(nterms):
        terms.append(sum(u * t for u, t in zip(uS, x))); x = [sum(x[j] for j in r) for r in rows]
    return S, rows, vE, uS, terms

def gen(e, maxs, write=True):
    sp, why = parse(e)
    if not sp: return None, why
    if e['w'] != sp['k']: return None, 'width mismatch'
    t2, t3, L2, L3t = tests(sp); s, k, q = sp['s'], sp['k'], sp['q']; n0 = 2 - s
    O = int(e['O'].split(',')[0]); data = list(map(int, e['S'].split(',')))
    i0 = max(0, n0 - O); off = O + i0; dat = data[i0:]
    t0 = time.time()
    rs = gen_hc.recs(e); claims = []
    for txt, C, st in rs:
        o = max(C); rho = [1] + [-C.get(g, 0) for g in range(1, o + 1)]
        st = max(st or 0, o + 1, len(rho) + n0 - 1); claims.append((txt, rho, st, C))
    if not claims: return None, 'no recurrence parsed'
    r = progV(sp, t2, t3, 4, maxs)
    if r is None: return None, 'states > %d' % maxs
    S, rows, vE, uS, _ = r
    ann = gen_hc.minpoly([{j: 1 for j in row} for row in rows], vE); Dg = len(ann)
    mm = max(st + 1 for _, _, st, _ in claims)
    K = max(mm + Dg, off + len(dat) + 3, Dg + n0 + 3) + 1
    terms = progV(sp, t2, t3, K + 3, maxs)[4]
    a = {n0 + i: t for i, t in enumerate(terms)}           # a(n) = count of (n + s) X k arrays, n >= n0
    okD = all(a[off + i] == dat[i] for i in range(len(dat)))
    Rs = [R for R in range(2, 9) if q ** (R * k) <= BRUTE or (R == 2 and q ** (2 * k) <= 70000)]
    okA = all(progA(sp, R) == a[R - s] for R in Rs) and len(Rs) >= 1
    okR = all(all(sum(rr * a[n - i] for i, rr in enumerate(rho)) == 0 for n in range(st, K + 1)) for _, rho, st, _ in claims)
    info = dict(A=e['A'], fam=sp['fam'], q=q, k=k, s=s, states=len(S), pairs=sum(map(len, rows)), D=Dg, K=K, data=len(dat),
                claims=len(claims), progA_R=Rs, okA=okA, okD=okD, okR=okR, secs=round(time.time() - t0, 2))
    if not (okA and okD and okR): return None, 'python check failed %s' % info
    if not write: return info, 'ok'
    A = e['A']; N = q ** k; nS = len(S)
    head = ['import QVLocal', '', 'set_option autoImplicit false', 'set_option maxRecDepth 200000', 'set_option maxHeartbeats 0', '',
            'namespace QVLocal.L.%s' % A, 'open QVOEIS QVLocal', '',
            '/-! OEIS %s. Name: %s Offset %d. Data terms listed: %d (the %d from n = %d on are checked here).' % (
                A, e['N'].strip().replace('-/', '- /'), O, len(data), len(dat), off), '',
            '`a n` below is DEFINED as the number of %s X %d arrays over 0..%d obeying `QVLocal.LocRule t2 t3` (a Fintype.card' % (
                'n' if s == 0 else '(n+%d)' % s, k, q - 1),
            'of a subtype of `Fin R → Fin %d → Fin %d`): every 2 X 2 subblock (top-left, top-right, bottom-left, bottom-right)' % (k, q),
            'passes `t2`, every entry\'s 3 X 3 neighbourhood (row by row, value %d for cells outside the array) passes `t3`.' % q,
            'Family %s. The general lemma `QVLocal.loc_sound` (proved once) turns the kernel check `chk` of the' % sp['fam'],
            'valid-state certificate (%d states, %d pairs, boundary rows via `vE`/`uS`) into theorems about `a` itself. -/' % (nS, sum(map(len, rows))), '',
            '/-- the 2 X 2 subblock test -/', 'def t2 : List ℕ → Bool' + (' :=\n  ' + L2 if L2 == 'fun _ => true' else L2), '',
            '/-- the 3 X 3 neighbourhood test -/', 'def t3 : List ℕ → Bool' + (' :=\n  ' + L3t if L3t == 'fun _ => true' else L3t), '',
            '/-- %s -/' % e['N'].strip().replace('-/', '- /'),
            'noncomputable def a (n : ℕ) : ℕ := cntL %d t2 t3 %d %s' % (q, k, 'n' if s == 0 else '(n + %d)' % s), '',
            'def E : List (List ℕ) := [%s]' % ', '.join(gen_hc.lean_list(r) for r in rows), '',
            'theorem hM : QVValid.densify %d E = QVValid.mkMV (%d ^ %d) (Q2 %d %d t2) (P3 %d %d t3) := by decide +kernel' % (nS, q, k, q, k, q, k), '',
            'theorem hv : (%s : List ℤ) = vE (%d ^ %d) (Q2 %d %d t2) (fun x y => P3 %d %d t3 x y (%d ^ %d)) := by decide +kernel' % (
                gen_hc.lean_list(vE), q, k, q, k, q, k, q, k), '',
            'theorem hu : (%s : List ℤ) = uS (%d ^ %d) (Q2 %d %d t2) (P3 %d %d t3 (%d ^ %d)) := by decide +kernel' % (
                gen_hc.lean_list(uS), q, k, q, k, q, k, q, k), '',
            'def C : Cert where', '  M := QVValid.densify %d E' % nS, '  v := %s' % gen_hc.lean_list(vE), '  u := %s' % gen_hc.lean_list(uS),
            '  n0 := %d' % n0, '  early := %s' % gen_hc.lean_list([0] * n0), '  e := 0', '  ann := %s' % gen_hc.lean_list(ann), '',
            'def claims : List Claim := [%s]' % ', '.join('⟨%s, %d⟩' % (gen_hc.lean_list(rho), st) for _, rho, st, _ in claims), '']
    def body(d, red):
        L = ['def data : List Int := %s' % gen_hc.lean_list(d), '',
             '/-- the kernel check (%s) -/' % ('RED: data[0] + 1, this must FAIL' if red else 'certificate, every claim, every listed term'),
             'theorem chk : C.check %d claims %d data = true := by decide +kernel' % (K, off), '']
        if red: return L
        L += ['theorem sound : (∀ cl, cl ∈ claims → cl.ρ.length + %d ≤ cl.start + 1 → ∀ n, cl.start ≤ n →' % n0,
              '      resid cl.ρ (fun n => (a n : ℤ)) n = 0) ∧',
              '    (∀ i, i < data.length → (a (%d + i) : ℤ) = nth data i) :=' % off,
              '  loc_sound %d %d t2 t3 (fun n => a n) %d (fun _ => rfl) C %d claims %d data hM hv hu rfl (by decide) chk' % (q, k, n0, K, off), '',
              '/-- every listed OEIS term from n = %d on -/' % off,
              'theorem data_match : ∀ i, i < data.length → (a (%d + i) : ℤ) = nth data i := sound.2' % off, '']
        for j, (txt, rho, st, C) in enumerate(claims):
            rhs = ' + '.join('%d * (a (n - %d) : ℤ)' % (c, g) for g, c in sorted(C.items())).replace('+ -', '- ')
            L += ['/-- OEIS %s formula (verbatim): `%s` -- here proved for every n >= %d -/' % (A, txt.replace('`', "'"), st),
                  'theorem formula_%d : ∀ n : ℕ, %d ≤ n → (a n : ℤ) = %s := by' % (j + 1, st, rhs), '  intro n hn',
                  '  have h := sound.1 ⟨%s, %d⟩ (by simp [claims]) (by decide) n hn' % (gen_hc.lean_list(rho), st),
                  '  simp only [resid, lsum_cons, lsum_nil, Nat.zero_add, Nat.reduceAdd, Nat.sub_zero, Int.one_mul, Int.add_zero] at h',
                  '  omega', '']
        L += ['#print axioms data_match'] + ['#print axioms formula_%d' % (j + 1) for j in range(len(claims))]
        return L
    tail = ['', 'end QVLocal.L.%s' % A, '']
    open(OUT + A + '.lean', 'w').write('\n'.join(head + body(dat, False) + tail))
    open(OUT + A + '_RED.lean', 'w').write('\n'.join(head + body([dat[0] + 1] + dat[1:], True) + tail).replace('namespace QVLocal.L.%s' % A, 'namespace QVLocal.L.%s_RED' % A).replace('end QVLocal.L.%s' % A, 'end QVLocal.L.%s_RED' % A))
    return info, 'ok'

if __name__ == '__main__':
    mode, maxs, maxw = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); want = set(sys.argv[4:]) if mode == 'gen' else None
    import collections
    F = collections.Counter(); OK = collections.Counter(); WHY = collections.Counter(); names = []
    for l in open(POOL):
        e = json.loads(l)
        if e['kind'] != 'ARR_strip' or e['w'] > maxw: continue
        if want is not None and e['A'] not in want: continue
        sp, why = parse(e)
        if not sp: WHY[why] += 1; continue
        F[sp['fam']] += 1
        info, why = gen(e, maxs, write=(mode != 'scan'))
        if not info: WHY[sp['fam'] + ': ' + why[:40]] += 1; continue
        OK[sp['fam']] += 1; names += [e['A'], e['A'] + '_RED']
        print('ENTRY', ' '.join('%s=%s' % kv for kv in info.items()), flush=True)
    print('FAMILIES parsed', dict(F), 'passing', dict(OK))
    for w, v in WHY.most_common(12): print('  SKIP %5d %s' % (v, w))
    if mode == 'batch': open(sys.argv[4], 'w').write(' '.join(names) + '\n')
    print('RESULT gen_loc mode=%s passing=%d' % (mode, sum(OK.values())))
