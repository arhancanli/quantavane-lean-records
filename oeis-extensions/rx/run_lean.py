"""run_lean.py (D3 step 30): build family RX files with core Lean 4.35.0, 2 workers, foreground, wall budget.
Pauses while load1 > 120. Resumable (skips files already in the log). One JSON line per file: rc, errors, axioms, peak MB.
usage: run_lean.py dir log.jsonl budget_seconds"""
import sys, os, json, subprocess, time, re, glob
from concurrent.futures import ThreadPoolExecutor
d, log, budget = sys.argv[1], sys.argv[2], float(sys.argv[3])
LEAN = os.path.expanduser('~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean')
done = set()
if os.path.exists(log): done = {json.loads(l)['f'] for l in open(log)}
files = sorted(glob.glob(os.path.join(d, 'main', '*.lean')) + glob.glob(os.path.join(d, 'red', '*.lean')),
               key=lambda f: (os.path.basename(f), 'red' in f))
todo = [f for f in files if f not in done]; t0 = time.time()
def one(f):
    while os.getloadavg()[0] > 120: time.sleep(20)
    if time.time() - t0 > budget: return None
    s = time.time()
    try:
        p = subprocess.run(['/usr/bin/time', '-l', LEAN, f], capture_output=True, text=True, timeout=300)
        rc, out, err = p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired: rc, out, err = 'TIMEOUT', '', ''
    m = re.search(r'(\d+)\s+maximum resident set size', err)
    ax = re.search(r"depends on axioms: \[([^\]]*)\]", out)
    return {'f': f, 'rc': rc, 'errors': out.count('error'), 'axioms': ax.group(1) if ax else ('none' if 'does not depend on any axioms' in out else None),
            'peakMB': int(m.group(1)) // 2**20 if m else None, 'sec': round(time.time() - s, 1)}
n = 0
with open(log, 'a') as fo, ThreadPoolExecutor(int(os.environ.get('QV_WORKERS', '2'))) as ex:
    for r in ex.map(one, todo):
        if r is None: continue
        fo.write(json.dumps(r) + '\n'); fo.flush(); n += 1
print(f'RESULT run_lean built {n} files this run, {len(todo) - n} left, {round(time.time() - t0)} s')
