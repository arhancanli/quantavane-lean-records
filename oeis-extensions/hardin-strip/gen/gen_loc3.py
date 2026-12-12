"""gen_loc3.py (D3 s56, 12 Dec 2026): two more QVLocal families on top of gen_loc2.
(1) ND (SUB2 kind 'nd'): "with nondecreasing F in the i direction and nondecreasing G in the j direction" where F is a
    function of x(i,j), x(i,j-1) and G of x(i,j), x(i-1,j) (Hardin A250xxx-A253xxx). Every consecutive pair of the
    rule lies in one 2 X 2 subblock [tl, tr, bl, br]: F(tr,tl) <= F(br,bl) and G(bl,tl) <= G(br,tr). Lean: QVLocal.
(2) T (transposed NBR): "Number of K X n ..." / "K X (n+s)" (K rows fixed). Parsed through the transposed name
    (horizontal <-> vertical); Lean: QVLocalT.cntT / locT_sound with t2/t3 written in the ORIGINAL orientation.
    Extra program A' brute-forces K X c arrays in the ORIGINAL orientation straight from the name and must match the
    OEIS terms (the transfer and the swapped brute force are checked inside gen_loc.gen as before).
usage: gen_loc3.py scan|gen <maxs> <maxw> [A...]"""
import sys, os, re, json, itertools, collections, signal
class Slow(Exception): pass
def _alarm(*a): raise Slow()
signal.signal(signal.SIGALRM, _alarm)
HT = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HT)
import gen_loc2, gen_loc
P2parse, P2tests, P2progA = gen_loc2.parse, gen_loc2.tests, gen_loc2.progA
ND = re.compile(r'^with nondecreasing (.+?) in the i direction and nondecreasing (.+?) in the j direction\.?$')
EX = {'A-B': (lambda a, b: a - b, '((X : ℤ) - Y)'), 'A+B': (lambda a, b: a + b, '((X : ℤ) + Y)'),
      'min(A,B)': (lambda a, b: min(a, b), '(min (X : ℤ) Y)'), 'max(A,B)': (lambda a, b: max(a, b), '(max (X : ℤ) Y)'),
      'absolute value of A-B': (lambda a, b: abs(a - b), '(((X : ℤ) - Y).natAbs : ℤ)'), 'A*B': (lambda a, b: a * b, '((X : ℤ) * Y)')}
def norm(p, other):
    return re.sub(r'\s+', '', p.replace(other, 'B').replace('x(i,j)', 'A')).replace('absolutevalueof', 'absolute value of ')
TH = re.compile(r'^Number of (?:(\d+)|\((\d+)\+(\d+)\)) ?X ?(n|\(n\+([12])\)) (.*)$')
SW = {'horizontally': 'vertically', 'vertically': 'horizontally', 'horizontal': 'vertical', 'vertical': 'horizontal',
      'rows': 'columns', 'columns': 'rows', 'row': 'column', 'column': 'row'}
def swapname(N):
    m = TH.match(N.strip())
    if not m: return None
    k = m.group(1) or '(%s+%s)' % (m.group(2), m.group(3))
    rest = re.sub(r'\b(' + '|'.join(SW) + r')\b', lambda x: SW[x.group(1)], m.group(6))
    return 'Number of %s X %s %s' % (m.group(4), k, rest)

def parse(e):
    sp, why = P2parse(e)
    if sp: return sp, why
    m = gen_loc2.HEAD.match(e['N'].strip())
    if m:
        x = ND.match(m.group(7))
        if x:
            F, G = norm(x.group(1), 'x(i,j-1)'), norm(x.group(2), 'x(i-1,j)')
            if F not in EX or G not in EX: return None, 'nd expr %s | %s' % (F, G)
            s = int(m.group(2) or 0); k = int(m.group(3)) if m.group(3) else int(m.group(4)) + int(m.group(5))
            q = int(m.group(6)) + 1 if m.group(6) else 2
            return dict(A=e['A'], s=s, k=k, q=q, fam='SUB2', kind='nd', F=F, G=G), 'ok'
        return None, why
    N2 = swapname(e['N'])
    if not N2: return None, why
    sp, why2 = P2parse(dict(e, N=N2))
    if not sp: return None, 'T ' + why2
    if sp['fam'] != 'NBR' or sp.get('kind') not in (None, 'nbr1', 'nbrx'): return None, 'T fam ' + sp['fam']
    sp['T'] = True
    if 'offs' in sp: sp['offs_o'] = sorted((dj, di) for di, dj in sp['offs'])
    return sp, 'ok'

def tests(sp):
    if sp.get('kind') != 'nd': return P2tests(sp)
    (f, Lf), (g, Lg) = EX[sp['F']], EX[sp['G']]
    t2 = lambda w: f(w[1], w[0]) <= f(w[3], w[2]) and g(w[2], w[0]) <= g(w[3], w[1])
    L2 = ('\n  | [a, b, c, d] => decide (%s ≤ %s) && decide (%s ≤ %s)\n  | _ => false' % (
        Lf.replace('X', 'b').replace('Y', 'a'), Lf.replace('X', 'd').replace('Y', 'c'),
        Lg.replace('X', 'c').replace('Y', 'a'), Lg.replace('X', 'd').replace('Y', 'b')))
    return t2, lambda w: True, L2, 'fun _ => true'

def progA(sp, R):
    """brute force from the name in coordinates x[i][j] (row i, column j); for ND no windows are used"""
    if sp.get('kind') != 'nd': return P2progA(sp, R)
    q, k = sp['q'], sp['k']; f, g = EX[sp['F']][0], EX[sp['G']][0]; n = 0
    for flat in itertools.product(range(q), repeat=R * k):
        x = [flat[i * k:(i + 1) * k] for i in range(R)]
        n += all(f(x[i][j], x[i][j - 1]) <= f(x[i + 1][j], x[i + 1][j - 1]) for i in range(R - 1) for j in range(1, k)) and \
             all(g(x[i][j], x[i - 1][j]) <= g(x[i][j + 1], x[i - 1][j + 1]) for i in range(1, R) for j in range(k - 1))
    return n

gen_loc.parse, gen_loc.tests, gen_loc.progA = parse, tests, progA
BR2 = int(os.environ.get('QV_BRUTE2', '70000'))

def progAo(sp, c):
    """program A': K X c arrays in the ORIGINAL orientation (rows = K), rule offsets as in the name"""
    return P2progA(dict(sp, k=c, offs=sp.get('offs_o', sp.get('offs'))), sp['k'])

def deftext(L, name, what):
    return '/-- the %s test -/\ndef %s : List ℕ → Bool' % (what, name) + (' :=\n  ' + L if L == 'fun _ => true' else L)

def gen3(e, maxs, write=True, out=None):
    sp, why = parse(e)
    if not sp: return None, why
    if not sp.get('T'):
        gen_loc.OUT = out or HT + '/lean/instl/'
        return gen_loc.gen(e, maxs, write)
    q, K, s = sp['q'], sp['k'], sp['s']; O = int(e['O'].split(',')[0]); data = list(map(int, e['S'].split(',')))
    cmp = 0
    for c in range(1, 12):
        if q ** (K * c) > BR2: break
        n = c - s
        if n < O or n - O >= len(data): continue
        if progAo(sp, c) != data[n - O]: return None, 'T progA-orig mismatch at n=%d' % n
        cmp += 1
    if cmp < 3: return None, 'T progA-orig only %d terms' % cmp
    gen_loc.OUT = out or HT + '/lean/inst56/'
    info, why = gen_loc.gen(e, maxs, write)
    if not info: return None, why
    info['progAo_terms'] = cmp
    if not write: return info, why
    _, _, L2s, L3s = tests(sp); _, _, L2o, L3o = tests(dict(sp, offs=sp.get('offs_o', sp.get('offs'))))
    for fn in (gen_loc.OUT + e['A'] + '.lean', gen_loc.OUT + e['A'] + '_RED.lean'):
        t = open(fn).read()
        t = t.replace('import QVLocal\n', 'import QVLocalT\n', 1)
        t = t.replace(deftext(L2s, 't2', '2 X 2 subblock'), deftext(L2o, 't2', '2 X 2 subblock'))
        t = t.replace(deftext(L3s, 't3', '3 X 3 neighbourhood'), deftext(L3o, 't3', '3 X 3 neighbourhood'))
        t = re.sub(r'Q2 (\d+) (\d+) t2\)', r'Q2 \1 \2 (fun w => t2 (tr2 w)))', t)
        t = re.sub(r'P3 (\d+) (\d+) t3\b', r'P3 \1 \2 (fun w => t3 (tr3 w))', t)
        t = t.replace(':= cntL %d t2 t3 %d' % (q, K), ':= cntT %d t2 t3 %d' % (q, K))
        t = t.replace('  loc_sound %d %d t2 t3' % (q, K), '  locT_sound %d %d t2 t3' % (q, K))
        t = re.sub(r'`a n` below is DEFINED as the number of (\S+) X (\d+) arrays',
                   r'`a n` below is DEFINED as the number of \2 X \1 arrays (\2 rows; TRANSPOSED form, `QVLocal.cntT`)', t)
        t = t.replace('`Fin R → Fin %d → Fin %d`' % (K, q), '`Fin %d → Fin C → Fin %d`' % (K, q))
        t = t.replace('`QVLocal.loc_sound`', '`QVLocal.locT_sound` (QVLocalT.lean, via the transpose `cntT_eq`)')
        if 'cntT' not in t and not fn.endswith('_RED.lean'): return None, 'T rewrite failed'
        open(fn, 'w').write(t)
    return info, 'ok'

if __name__ == '__main__':
    mode, maxs, maxw = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); want = set(sys.argv[4:])
    W = collections.Counter(); OK = collections.Counter()
    for l in open(gen_loc.POOL):
        e = json.loads(l)
        if e['kind'] != 'ARR_strip' or (want and e['A'] not in want): continue
        if P2parse(e)[0]: continue                      # old families: gen_loc2 / batch55
        sp, why = parse(e)
        if not sp: W[why[:40]] += 1; continue
        fam = 'T' if sp.get('T') else sp['kind']
        if sp['k'] > maxw or sp['q'] ** sp['k'] > 256: W[fam + ' wide'] += 1; continue
        e['w'] = sp['k']
        signal.alarm(int(os.environ.get('QV_ENTRY_SECS', '40')))
        try: info, why = gen3(e, maxs, write=(mode == 'gen'))
        except BaseException as ex: info, why = None, 'exception %r' % ex
        signal.alarm(0)
        if not info: W[fam + ': ' + why[:40]] += 1; continue
        OK[fam] += 1; print('ENTRY', e['A'], fam, info['states'], info.get('progAo_terms'), info['secs'], flush=True)
    for w, v in W.most_common(16): print('  SKIP %5d %s' % (v, w))
    print('RESULT gen_loc3 mode=%s passing=%s' % (mode, dict(OK)))
