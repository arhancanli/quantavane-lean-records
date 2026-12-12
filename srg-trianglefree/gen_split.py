"""D3 step 36: split Lean route for Higman-Sims (green HS*) and its red (RHS*: edge 0-1 removed). Blocks of B vertices."""
import sys
sys.path.insert(0, '.')
B = 10
def tree(rows, lo, hi):
    if hi - lo == 1: return str(rows[lo])
    mid = (lo + hi) // 2
    return f"(cond (Nat.blt u {mid}) {tree(rows, lo, mid)} {tree(rows, mid, hi)})"
H = "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
def emit(ns, E, n=100, k=22, l=0, m=6, tag="GREEN"):
    rows = [0] * n
    for a, b in E: rows[a] |= 1 << b; rows[b] |= 1 << a
    open(f"SRG/{ns}D.lean", "w").write(f"import SRG.Split\n/-! {ns} data ({tag}): Higman-Sims graph from trianglefree_srg.py hs. -/\n{H}namespace SRG.{ns}\ndef row (u : Nat) : Nat := {tree(rows, 0, n)}\ndef adj (u v : Nat) : Bool := bit (row u) v\nend SRG.{ns}\n")
    stems = [f"{ns}D"]
    for b in range(n // B):
        open(f"SRG/{ns}B{b}.lean", "w").write(f"import SRG.{ns}D\n{H}namespace SRG.{ns}\ntheorem b{b} : allR (rowOK {n} {k} {l} {m} adj) {b*B} {B} = true := by decide +kernel\nend SRG.{ns}\n")
        stems.append(f"{ns}B{b}")
    cases = "\n".join(f"  by_cases h{b} : u < {(b+1)*B}\n  · exact allR_spec _ {b*B} {B} b{b} u (by omega) (by omega)" for b in range(n // B - 1))
    last = n // B - 1
    imports = "\n".join(f"import SRG.{ns}B{b}" for b in range(n // B))
    open(f"SRG/{ns}.lean", "w").write(f"""{imports}
/-! {ns} ({tag}): the Higman-Sims graph (trianglefree_srg.py hs) is srg({n},{k},{l},{m}) and triangle-free. -/
{H}namespace SRG.{ns}
theorem chk_ok : chk {n} {k} {l} {m} adj = true := by
  rw [chk_eq]; apply allB_of; intro u hu
{cases}
  exact allR_spec _ {last*B} {B} b{last} u (by omega) (by omega)
theorem srg : IsSRG {n} {k} {l} {m} adj := chk_sound _ _ _ _ _ chk_ok
theorem triangle_free : ∀ u v w, u < {n} → v < {n} → w < {n} →
    adj u v = true → adj u w = true → adj v w = true → False := trianglefree _ _ _ _ srg
end SRG.{ns}
#print axioms SRG.{ns}.srg
#print axioms SRG.{ns}.triangle_free
""")
    stems.append(ns)
    return stems
L = open("hs.edges").read().split("\n")
E = [tuple(map(int, x.split())) for x in L[1:] if x.strip()]
s1 = emit("HS", E)
s2 = emit("RHS", [e for e in E if e != (0, 1)], tag="RED: edge 0-1 removed, block 0 must FAIL")
open("stems_hs.txt", "w").write(" ".join(["Split"] + s1) + "\n")
open("stems_rhs.txt", "w").write(" ".join(s2) + "\n")
print(len(s1), len(s2))
