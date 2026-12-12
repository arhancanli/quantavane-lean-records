"""gen_loc2.py (D3 s55, 12 Dec 2026): gen_loc.py with the width written '(a+b)' and five more name forms, same
Lean template (lean/QVLocal.lean), same Program A / Program V gates (see gen_loc.py).  New forms:
  SUB2 'every 2 X 2 subblock having the sum of the absolute values of the edge differences <rel> d'
       'every 2X2 subblock summing to a (nonzero) multiple of m'
       'each 2 X 2 subblock having the number of clockwise edge increases <rel> the number of counterclockwise edge increases'
       'no 2X2 subblock having a diagonal absolute difference <rel> its antidiagonal absolute difference'
  SUB3 'every 3X3 subblock row and column sum <set> and every diagonal and antidiagonal sum not <set>'
  NBR  'each element x equal to the number its horizontal and vertical neighbors equal to T0,..,T(q-1) for x=0,..,q-1'
       'each|every 1 <nbhd> adjacent to <set> (neighboring) 1s'
Clockwise perimeter of a 2 X 2 block (a b / c d) = a -> b -> d -> c -> a.
usage: as gen_loc.py (scan | gen | batch)."""
import sys, re, json, collections, itertools
HERE = __file__.rsplit('/', 1)[0]
sys.path.insert(0, HERE)
import gen_loc, gen_hc
from gen_loc import OFFS, lines3, det3
HEAD = re.compile(r'^Number of (n|\(n\+([12])\)) ?X ?(?:(\d+)|\((\d+)\+(\d+)\)) (?:0\.\.(\d+)|binary) arrays? (.*)$')
SET = r'((?:\d+, )*\d+(?:,? or \d+)?)'
REL = {'equal to': ('==', lambda x, y: x == y), 'less than or equal to': ('≤', lambda x, y: x <= y),
       'greater than or equal to': ('≥', lambda x, y: x >= y), 'less than': ('<', lambda x, y: x < y),
       'greater than': ('>', lambda x, y: x > y), 'not equal to': ('≠', lambda x, y: x != y)}
RELX = '(' + '|'.join(sorted(REL, key=len, reverse=True)) + ')'
ED = re.compile(r'^with (?:every|each) 2 ?X ?2 subblock having the sum of the absolute values of the edge differences ' + RELX + r' (\d+)\.?$')
MU = re.compile(r'^with (?:every|each) 2 ?X ?2 subblock summing to a (nonzero )?multiple of (\d+)\.?$')
CW = re.compile(r'^with (?:every|each) 2 ?X ?2 subblock having the number of clockwise edge increases ' + RELX + r' the number of counterclockwise edge increases\.?$')
DA = re.compile(r'^with no 2 ?X ?2 subblock having a diagonal absolute difference ' + RELX + r' its antidiagonal absolute difference\.?$')
RC3 = re.compile(r'^with every 3 ?X ?3 subblock row and column sum ' + SET + r' and every diagonal and antidiagonal sum not ' + SET + r'\.?$')
NX = re.compile(r'^with each element x equal to the number its horizontal and vertical neighbors equal to ([\d,]+) for x=([\d,]+)\.?$')
N1 = re.compile(r'^with (?:each|every) 1 (?:(king-move|[a-z, ]+?) )?adjacent to ' + SET + r' (?:(king-move) )?(?:neighboring )?1s\.?$')
old_parse, old_tests, old_progA = gen_loc.parse, gen_loc.tests, gen_loc.progA

def parse(e):
    m = HEAD.match(e['N'].strip())
    if not m: return None, 'head'
    s = int(m.group(2) or 0); k = int(m.group(3)) if m.group(3) else int(m.group(4)) + int(m.group(5))
    q = int(m.group(6)) + 1 if m.group(6) else 2; rest = m.group(7)
    e2 = dict(e); e2['N'] = 'Number of %s X %d %s arrays %s' % ('n' if s == 0 else '(n+%d)' % s, k, '0..%d' % (q - 1), rest)
    sp, why = old_parse(e2)
    if sp: return sp, why
    sp = dict(A=e['A'], s=s, k=k, q=q)
    x = ED.match(rest)
    if x: sp.update(fam='SUB2', kind='edgesum', rel=x.group(1), d=int(x.group(2))); return sp, 'ok'
    x = MU.match(rest)
    if x: sp.update(fam='SUB2', kind='mult', nz=bool(x.group(1)), d=int(x.group(2))); return sp, 'ok'
    x = CW.match(rest)
    if x: sp.update(fam='SUB2', kind='cw', rel=x.group(1)); return sp, 'ok'
    x = DA.match(rest)
    if x: sp.update(fam='SUB2', kind='dad', rel=x.group(1)); return sp, 'ok'
    x = RC3.match(rest)
    if x: sp.update(fam='SUB3', kind='rc3', S=sorted(set(map(int, re.findall(r'\d+', x.group(1))))),
                    S2=sorted(set(map(int, re.findall(r'\d+', x.group(2)))))); return sp, 'ok'
    x = NX.match(rest)
    if x:
        T = list(map(int, x.group(1).split(','))); X = list(map(int, x.group(2).split(',')))
        if X != list(range(q)) or len(T) != q: return None, 'nbrx x-list'
        sp.update(fam='NBR', kind='nbrx', T=T); return sp, 'ok'
    x = N1.match(rest)
    if x:
        nb = x.group(1) or x.group(3)
        if not nb: return None, 'nbr1 no nbhd'
        words = re.split(r', | or ', nb)
        if any(w not in OFFS for w in words): return None, 'nbhd ' + nb
        sp.update(fam='NBR', kind='nbr1', S=sorted(set(map(int, re.findall(r'\d+', x.group(2))))),
                  offs=sorted(set(sum((OFFS[w] for w in words), [])))); return sp, 'ok'
    return None, 'rest'

def ad(x, y): return abs(x - y)
def cwc(a, b, c, d):
    P = [(a, b), (b, d), (d, c), (c, a)]; return sum(y > x for x, y in P), sum(y < x for x, y in P)

def tests(sp):
    if 'kind' not in sp or sp['kind'] in ('dstress', 'sum', 'singular', 'nonsingular', 'linesum'): return old_tests(sp)
    q = sp['q']; T = lambda w: True; LT = 'fun _ => true'; kd = sp['kind']
    if kd == 'edgesum':
        sym, f = REL[sp['rel']]; d = sp['d']
        t2 = lambda w: f(ad(w[0], w[1]) + ad(w[1], w[3]) + ad(w[3], w[2]) + ad(w[2], w[0]), d)
        L2 = ('\n  | [a, b, c, d] => decide (((a : ℤ) - b).natAbs + ((b : ℤ) - d).natAbs + ((d : ℤ) - c).natAbs + ((c : ℤ) - a).natAbs %s %d)'
              '\n  | _ => false' % ('=' if sym == '==' else sym, d))
        return t2, T, L2, LT
    if kd == 'mult':
        d = sp['d']; nz = sp['nz']
        t2 = lambda w: sum(w) % d == 0 and (sum(w) != 0 or not nz)
        L2 = '\n  | [a, b, c, d] => (a + b + c + d) %% %d == 0%s\n  | _ => false' % (d, ' && a + b + c + d != 0' if nz else '')
        return t2, T, L2, LT
    if kd == 'cw':
        sym, f = REL[sp['rel']]
        t2 = lambda w: f(*cwc(w[0], w[1], w[2], w[3]))
        L2 = ('\n  | [a, b, c, d] => decide ([decide (a < b), decide (b < d), decide (d < c), decide (c < a)].count true %s'
              '\n      [decide (b < a), decide (d < b), decide (c < d), decide (a < c)].count true)\n  | _ => false' % ('=' if sym == '==' else sym))
        return t2, T, L2, LT
    if kd == 'dad':
        sym, f = REL[sp['rel']]
        t2 = lambda w: not f(ad(w[0], w[3]), ad(w[1], w[2]))
        L2 = ('\n  | [a, b, c, d] => !decide (((a : ℤ) - d).natAbs %s ((b : ℤ) - c).natAbs)\n  | _ => false' % ('=' if sym == '==' else sym))
        return t2, T, L2, LT
    V = '[x0, x1, x2, x3, x4, x5, x6, x7, x8]'
    if kd == 'rc3':
        S, S2 = set(sp['S']), set(sp['S2'])
        t3 = lambda w: q in w or (all(x in S for x in lines3(w)[:6]) and all(x not in S2 for x in lines3(w)[6:]))
        L3t = ('\n  | %s => %s.contains %d ||\n      ([x0 + x1 + x2, x3 + x4 + x5, x6 + x7 + x8, x0 + x3 + x6, x1 + x4 + x7, x2 + x5 + x8].all (fun s => %s.contains s) &&'
               '\n        [x0 + x4 + x8, x2 + x4 + x6].all (fun s => !(%s.contains s)))\n  | _ => false' % (V, V, q, gen_hc.lean_list(sorted(S)), gen_hc.lean_list(sorted(S2))))
        return T, t3, LT, L3t
    if kd == 'nbrx':
        Tg = sp['T']
        t3 = lambda w: sum(1 for i in (1, 3, 5, 7) if w[i] == Tg[w[4]]) == w[4]
        L3t = ('\n  | [_x0, x1, _x2, x3, x4, x5, _x6, x7, _x8] => [x1, x3, x5, x7].countP (fun y => y == %s.getD x4 0) == x4\n  | _ => false'
               % gen_hc.lean_list(Tg))
        return T, t3, LT, L3t
    idx = [(di + 1) * 3 + (dj + 1) for di, dj in sp['offs']]; S = set(sp['S'])
    t3 = lambda w: w[4] != 1 or sum(1 for i in idx if w[i] == 1) in S
    L3t = ('\n  | [x0, x1, x2, x3, x4, x5, x6, x7, x8] => x4 != 1 || %s.contains ([%s].countP (fun y => y == 1))\n  | _ => false'
           % (gen_hc.lean_list(sorted(S)), ', '.join('x%d' % i for i in idx)))
    return T, t3, LT, L3t

def progA(sp, R):
    if 'kind' not in sp or sp['kind'] in ('dstress', 'sum', 'singular', 'nonsingular', 'linesum'): return old_progA(sp, R)
    q, k, kd = sp['q'], sp['k'], sp['kind']; n = 0
    for flat in itertools.product(range(q), repeat=R * k):
        A = [flat[i * k:(i + 1) * k] for i in range(R)]; ok = True
        if sp['fam'] == 'SUB2':
            for i in range(R - 1):
                for j in range(k - 1):
                    tl, tr, bl, br = A[i][j], A[i][j + 1], A[i + 1][j], A[i + 1][j + 1]
                    if kd == 'edgesum':
                        good = REL[sp['rel']][1](abs(tl - tr) + abs(tr - br) + abs(br - bl) + abs(bl - tl), sp['d'])
                    elif kd == 'mult':
                        t = tl + tr + bl + br; good = t % sp['d'] == 0 and (t != 0 or not sp['nz'])
                    elif kd == 'cw':
                        cyc = [tl, tr, br, bl, tl]; inc = sum(cyc[t + 1] > cyc[t] for t in range(4)); rinc = sum(cyc[t] > cyc[t + 1] for t in range(4))
                        good = REL[sp['rel']][1](inc, rinc)
                    else:
                        good = not REL[sp['rel']][1](abs(tl - br), abs(tr - bl))
                    if not good: ok = False; break
                if not ok: break
        elif sp['fam'] == 'SUB3':
            for i in range(R - 2):
                for j in range(k - 2):
                    B = [[A[i + a][j + b] for b in range(3)] for a in range(3)]
                    rs = [sum(r) for r in B] + [sum(B[a][b] for a in range(3)) for b in range(3)]
                    ds = [B[0][0] + B[1][1] + B[2][2], B[0][2] + B[1][1] + B[2][0]]
                    if not (all(x in sp['S'] for x in rs) and all(x not in sp['S2'] for x in ds)): ok = False; break
                if not ok: break
        else:
            for i in range(R):
                for j in range(k):
                    if kd == 'nbrx':
                        nb = [(i + a, j + b) for a, b in ((-1, 0), (1, 0), (0, -1), (0, 1))]
                        c = sum(1 for a, b in nb if 0 <= a < R and 0 <= b < k and A[a][b] == sp['T'][A[i][j]])
                        good = c == A[i][j]
                    else:
                        good = A[i][j] != 1 or sum(1 for di, dj in sp['offs'] if 0 <= i + di < R and 0 <= j + dj < k and A[i + di][j + dj] == 1) in sp['S']
                    if not good: ok = False; break
                if not ok: break
        n += ok
    return n

gen_loc.parse, gen_loc.tests, gen_loc.progA = parse, tests, progA
if __name__ == '__main__':
    mode, maxs, maxw = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); want = set(sys.argv[4:]) if mode == 'gen' else None
    F = collections.Counter(); OK = collections.Counter(); WHY = collections.Counter(); names = []; ST = collections.Counter()
    for l in open(gen_loc.POOL):
        e = json.loads(l)
        if e['kind'] != 'ARR_strip': continue
        if want is not None and e['A'] not in want: continue
        sp, why = parse(e)
        if not sp: WHY[why] += 1; continue
        if sp['k'] > maxw: continue
        e['w'] = sp['k']; F[sp['fam']] += 1
        try: info, why = gen_loc.gen(e, maxs, write=(mode != 'scan'))
        except Exception as ex: info, why = None, 'exception %r' % ex
        if not info: WHY[sp['fam'] + ': ' + why[:40]] += 1; continue
        OK[sp['fam']] += 1; names += [e['A'], e['A'] + '_RED']; ST[(sp['fam'], min(info['states'] // 100 * 100, 300))] += 1
        print('ENTRY', ' '.join('%s=%s' % kv for kv in info.items()), 'kind=%s' % sp.get('kind', sp.get('rel')), flush=True)
    print('FAMILIES parsed', dict(F), 'passing', dict(OK))
    print('STATES (family, states bucket):', sorted(ST.items()))
    for w, v in WHY.most_common(14): print('  SKIP %5d %s' % (v, w))
    if mode == 'batch': open(sys.argv[4], 'w').write(' '.join(names) + '\n')
    print('RESULT gen_loc2 mode=%s passing=%d' % (mode, sum(OK.values())))
