"""batch56.py (D3 s56): write QVLocal (instl/) and QVLocalT/ND (inst56/) instances + RED for every pool entry that passes
gen_loc3 (brute force = transfer = OEIS terms; T entries also program A' in the original orientation), excluding A-numbers
already in our Lean records. Per-entry alarm QV_ENTRY_SECS (default 40 s); resumable (written files are reused).
Writes s56/batch_<grp>_<x>.txt chunks of <= 100 entries (200 names with REDs), grp = loc (instl) / new (inst56)."""
import sys, os, re, json, glob, signal, collections, time
T0 = time.time(); DL = float(os.environ.get('QV_DEADLINE', '160')); PART = False
FAILF = os.path.expanduser('~/quantavane-hq/research/oeis-proofs/hardin_tm/s56/fail56.txt')
FAIL = set(open(FAILF).read().split()) if os.path.exists(FAILF) else set()
HT = os.path.expanduser('~/quantavane-hq/research/oeis-proofs/hardin_tm'); sys.path.insert(0, HT)
import gen_loc3, gen_loc, gen_loc2
X = set()
for f in [os.path.expanduser('~/quantavane-hq/research/lean-oeis/runs/b1_files.txt'), os.path.expanduser('~/quantavane-hq/research/lean-oeis/runs/f1_rest_ids.txt'), HT + '/s55/published.txt']:
    X |= set(re.findall(r'A\d{6}', open(f).read()))
for f in glob.glob(os.path.expanduser('~/quantavane-public/quantavane-lean-records/**/*'), recursive=True):
    X |= set(re.findall(r'A\d{6}', os.path.basename(f)))
for f in glob.glob(HT + '/lean/inst*/*.olean'):          # built anywhere already (batches a, s55 instances)
    X.add(os.path.basename(f)[:7])
for f in glob.glob(HT + '/lean/inst*/*.lean'):
    if '/instl/' not in f and '/inst56/' not in f: X.add(os.path.basename(f)[:7])
rows = []; nx = 0; WHY = collections.Counter()
for l in open(gen_loc.POOL):
    e = json.loads(l)
    if e['kind'] != 'ARR_strip': continue
    sp, why = gen_loc3.parse(e)
    if not sp or sp['k'] > 4 or sp['q'] ** sp['k'] > 256: continue
    if e['A'] in X: nx += 1; continue
    if e['A'] in FAIL: WHY['cached fail'] += 1; continue
    e['w'] = sp['k']; new = bool(sp.get('T')) or sp.get('kind') == 'nd'
    d = HT + ('/lean/inst56/' if new else '/lean/instl/'); f0 = d + e['A']
    if os.path.exists(f0 + '.lean') and os.path.exists(f0 + '_RED.lean'):
        st = int(re.search(r'QVValid.densify (\d+) E', open(f0 + '.lean').read()).group(1))
    else:
        if time.time() - T0 > DL: PART = True; break
        signal.alarm(int(os.environ.get('QV_ENTRY_SECS', '40')))
        try: info, why = gen_loc3.gen3(e, 300, write=True, out=d)
        except BaseException as ex: info, why = None, 'exception %r' % ex
        signal.alarm(0)
        if not info: WHY[why[:30]] += 1; open(FAILF, 'a').write(e['A'] + '\n'); continue
        st = info['states']
    fam = 'T' if sp.get('T') else sp.get('kind') or sp['fam']
    rows.append((('new' if new else 'loc'), st, e['A'], fam, sp['q'], sp['k'])); print('W', e['A'], fam, st, flush=True)
if PART: print('PARTIAL deadline reached, rerun to continue; rows so far', len(rows)); sys.exit(3)
rows.sort(key=lambda r: (r[0], r[1]))
for grp in ('loc', 'new'):
    R = [r for r in rows if r[0] == grp]
    for c in range(0, len(R), 100):
        ch = R[c:c + 100]; x = chr(ord('a') + c // 100)
        open(HT + '/s56/batch_%s_%s.txt' % (grp, x), 'w').write(' '.join(n for r in ch for n in (r[2], r[2] + '_RED')) + '\n')
        print('CHUNK %s_%s entries=%d states %d..%d' % (grp, x, len(ch), ch[0][1], ch[-1][1]))
open(HT + '/s56/batch56.tsv', 'w').write('grp\tstates\tA\tfam\tq\tk\n' + '\n'.join('\t'.join(map(str, r)) for r in rows) + '\n')
print('SKIPS', dict(WHY.most_common(8)))
print('RESULT batch56 excluded=%d entries=%d %s' % (nx, len(rows), dict(collections.Counter((r[0], r[3]) for r in rows))))
