"""D3 step 36: Lean files for the three Golay-code triangle-free srgs (Gewirtz, M22, Higman-Sims) + one red.
Edges come from ~/quantavane-benchmark-originals/collections/originals/tools/trianglefree_srg.py (run here);
this script re-checks the srg parameters in Python (independent count) before writing Lean."""
import subprocess, sys, os
TOOL = os.path.expanduser("~/quantavane-benchmark-originals/collections/originals/tools/trianglefree_srg.py")
G = [("gewirtz", "Gewirtz", 56, 10, 0, 2), ("m22", "M22", 77, 16, 0, 4), ("hs", "HS", 100, 22, 0, 6)]
def tree(rows, lo, hi):
    if hi - lo == 1: return str(rows[lo])
    mid = (lo + hi) // 2
    return f"(cond (Nat.blt u {mid}) {tree(rows, lo, mid)} {tree(rows, mid, hi)})"
def write(name, ns, n, k, l, m, E, red=""):
    rows = [0] * n
    for a, b in E: rows[a] |= 1 << b; rows[b] |= 1 << a
    # independent python check
    ok = all(not rows[u] >> u & 1 and bin(rows[u]).count("1") == k for u in range(n)) and all(
        bin(rows[u] & rows[v]).count("1") == (l if rows[u] >> v & 1 else m) for u in range(n) for v in range(u + 1, n))
    print("PYCHECK", ns, n, k, l, m, "edges", len(E), "PASS" if ok else "FAIL")
    body = f"""import SRG.Common
/-! {ns}: the graph built by trianglefree_srg.py {name} (Golay code / S(3,6,22)); {red or 'GREEN'}.
Vertex u has adjacency row `row u` (bit v set iff u ~ v). Theorems: srg({n},{k},{l},{m}) and triangle-free. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace SRG.{ns}
def row (u : Nat) : Nat := {tree(rows, 0, n)}
def adj (u v : Nat) : Bool := bit (row u) v
theorem chk_ok : chk {n} {k} {l} {m} adj = true := by decide +kernel
theorem srg : IsSRG {n} {k} {l} {m} adj := chk_sound _ _ _ _ _ chk_ok
theorem triangle_free : ∀ u v w, u < {n} → v < {n} → w < {n} →
    adj u v = true → adj u w = true → adj v w = true → False := trianglefree _ _ _ _ srg
end SRG.{ns}
#print axioms SRG.{ns}.srg
#print axioms SRG.{ns}.triangle_free
"""
    open(f"SRG/{ns}.lean", "w").write(body)
for name, ns, n, k, l, m in G:
    subprocess.run([sys.executable, "-I", TOOL, name, f"{name}.edges"], check=True, capture_output=True)
    L = open(f"{name}.edges").read().split("\n")
    E = [tuple(map(int, x.split())) for x in L[1:] if x.strip()]
    write(name, ns, n, k, l, m, E)
    if name == "hs":
        assert (0, 1) in E
        write(name, "RHS", n, k, l, m, [e for e in E if e != (0, 1)], red="RED: edge 0-1 removed, must FAIL")
