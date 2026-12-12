"""count_rx.py (D3 step 30): family RX count. An entry counts iff its main file built rc=0 with 0 errors and axioms a
subset of {propext, Classical.choice, Quot.sound}, and its red file (last term + 1) FAILED (rc != 0)."""
import json, sys, os
STD = {'propext', 'Classical.choice', 'Quot.sound'}
R = {}
for l in open(sys.argv[1]):
    j = json.loads(l); A = os.path.basename(j['f'])[3:-5]; R.setdefault(A, {})['red' if '/red/' in j['f'] else 'main'] = j
cnt = []; bad = []
for A, r in sorted(R.items()):
    m, d = r.get('main'), r.get('red')
    if not m or not d: continue
    ax = set(a.strip() for a in (m['axioms'] or 'X').split(',')) if m['axioms'] != 'none' else set()
    if m['rc'] == 0 and m['errors'] == 0 and ax <= STD and d['rc'] == 1: cnt.append(A)
    else: bad.append((A, m['rc'], m['axioms'], d['rc']))
pk = [r['main']['peakMB'] for r in R.values() if 'main' in r and r['main']['peakMB']]
sec = [r['main']['sec'] for r in R.values() if 'main' in r]
print(f'RX COUNTED {len(cnt)} entries (main BUILT_STANDARD + red FAILED); pairs done {sum(1 for r in R.values() if len(r)==2)}; not counted {len(bad)} {bad[:5]}; peakMB max {max(pk)}; main sec mean {sum(sec)/len(sec):.1f} max {max(sec)}')
open(sys.argv[2], 'w').write('\n'.join(cnt) + '\n')
