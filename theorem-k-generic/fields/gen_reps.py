"""Independent Python model of the Lean fields in TKGF.lean (D3 step 38, 12 Dec 2026).
G4 = GF(4): z=0,o=1,w=2,v=3 (v = w^2 = w+1). GF16 = G4[t]/(t^2+t+w). GF64 = G4[b]/(b^3+w) (TKG.K3 G4 w).
Checks: field sizes (every nonzero has inverse x^(q-2)), non-cubes, and emits PG(2,4) reps in GF64 with inverses
(pairwise F-independent), as Lean literals."""
import itertools, sys, os
N4 = 'zowv'
def m4(a, b):
    if a == 0 or b == 0: return 0
    lg = {1: 0, 2: 1, 3: 2}; return [1, 2, 3][(lg[a] + lg[b]) % 3]
W = 2
def m16(x, y):  # (a + b t)(a' + b' t), t^2 = t + w
    a, b = x; c, d = y
    return (m4(a, c) ^ m4(W, m4(b, d)), m4(a, d) ^ m4(b, c) ^ m4(b, d))
def m64(x, y, c=W, mul=m4):  # TKG.K3.mul
    a, b, d = x; a2, b2, d2 = y
    return (mul(a, a2) ^ mul(c, mul(b, d2) ^ mul(d, b2)), mul(a, b2) ^ mul(b, a2) ^ mul(c, mul(d, d2)),
            mul(a, d2) ^ mul(b, b2) ^ mul(d, a2))
def pw(m, one, x, n):
    r = one
    for _ in range(n): r = m(r, x)
    return r
E16 = list(itertools.product(range(4), repeat=2)); E64 = list(itertools.product(range(4), repeat=3))
ok16 = all(m16(x, pw(m16, (1, 0), x, 14)) == (1, 0) for x in E16 if x != (0, 0))
ok64 = all(m64(x, pw(m64, (1, 0, 0), x, 62)) == (1, 0, 0) for x in E64 if x != (0, 0, 0))
inv16 = all(pw(m16, (1, 0), pw(m16, (1, 0), x, 14), 14) == x for x in E16)
inv64 = all(pw(m64, (1, 0, 0), pw(m64, (1, 0, 0), x, 62), 62) == x for x in E64)
cubes16 = {m16(m16(t, t), t) for t in E16}; cubes64 = {m64(m64(t, t), t) for t in E64}
c16 = (W, 0); c64 = (0, 1, 0)
print("RESULT fields ok16=%s ok64=%s invinv16=%s invinv64=%s c16_noncube=%s c64_noncube=%s ncubes16=%d ncubes64=%d" % (
    ok16, ok64, inv16, inv64, c16 not in cubes16, c64 not in cubes64, len(cubes16), len(cubes64)))
# generator of GF64*
def order(x):
    r, k = x, 1
    while r != (1, 0, 0): r = m64(r, x); k += 1
    return k
g = next(x for x in E64 if x != (0, 0, 0) and order(x) == 63)
reps = [pw(m64, (1, 0, 0), g, k) for k in range(21)]; invs = [pw(m64, (1, 0, 0), g, (63 - k) % 63) for k in range(21)]
def det(u, v, w):
    def m(a, b): return m4(a, b)
    return (m(u[0], m(v[1], w[2]) ^ m(v[2], w[1])) ^ m(u[1], m(v[0], w[2]) ^ m(v[2], w[0])) ^ m(u[2], m(v[0], w[1]) ^ m(v[1], w[0])))
basis = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
indep = all(any(det(reps[i], reps[j], e) for e in basis) for i in range(21) for j in range(21) if i != j)
print("RESULT reps gen=%s n=%d inverses=%s pairwise_indep=%s" % (g, len(reps), all(m64(a, b) == (1, 0, 0) for a, b in zip(reps, invs)), indep))
lit = lambda x: "⟨G4.%s, G4.%s, G4.%s⟩" % tuple(N4[i] for i in x)
with open(sys.argv[1] if __name__ == "__main__" else os.devnull, "w") as f:
    f.write("def xsL : List GF64 := [%s]\n" % ", ".join(lit(x) for x in reps))
    f.write("def isL : List GF64 := [%s]\n" % ", ".join(lit(x) for x in invs))
    bad = reps[:]; bad[20] = m64(reps[3], (W, 0, 0)); badi = invs[:]; badi[20] = pw(m64, (1, 0, 0), bad[20], 62)
    f.write("def xsBad : List GF64 := [%s]\n" % ", ".join(lit(x) for x in bad))
    f.write("def isBad : List GF64 := [%s]\n" % ", ".join(lit(x) for x in badi))
