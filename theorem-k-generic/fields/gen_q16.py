"""D3 step 38: PG(2,16) points in GF(4096) = GF(16)[b]/(b^3 - c16), c16 = w, for the explicit CPHF(3; 546, 16, 3).
Independent Python model (GF16 = G4[t]/(t^2+t+w), K3.mul as in TKGen). Writes TKGF16C.lean (and the red with one
point repeated) and checks inverses + pairwise independence in Python first."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_reps import m4, m16, m64, W, N4
Z, O = (0, 0), (1, 0)
def add16(x, y): return (x[0] ^ y[0], x[1] ^ y[1])
c16 = (W, 0)
def mK(x, y):
    a, b, d = x; a2, b2, d2 = y
    return (add16(m16(a, a2), m16(c16, add16(m16(b, d2), m16(d, b2)))),
            add16(add16(m16(a, b2), m16(b, a2)), m16(c16, m16(d, d2))),
            add16(add16(m16(a, d2), m16(b, b2)), m16(d, a2)))
ONE = (O, Z, Z)
def det(u, v, w):
    t = lambda p, q, r, s: add16(m16(p, q), m16(r, s))
    return add16(add16(m16(u[0], t(v[1], w[2], v[2], w[1])), m16(u[1], t(v[0], w[2], v[2], w[0]))), m16(u[2], t(v[0], w[1], v[1], w[0])))
import itertools
E16 = list(itertools.product(range(4), repeat=2))
def order(x):
    r, k = x, 1
    while r != ONE: r = mK(r, x); k += 1
    return k
g = next(x for x in itertools.product(E16, repeat=3) if x != (Z, Z, Z) and order(x) == 4095)
pows = [ONE]
for _ in range(4095): pows.append(mK(pows[-1], g))
reps = pows[:273]; invs = [pows[(4095 - k) % 4095] for k in range(273)]
basis = [(O, Z, Z), (Z, O, Z), (Z, Z, O)]
indep = all(any(det(reps[i], reps[j], e) != Z for e in basis) for i in range(273) for j in range(i + 1, 273))
print("RESULT q16reps gen=%s n=%d inverses=%s pairwise_indep=%s" % (g, len(reps), all(mK(a, b) == ONE for a, b in zip(reps, invs)), indep))
lit = lambda x: "⟨%s⟩" % ", ".join("⟨G4.%s, G4.%s⟩" % (N4[p[0]], N4[p[1]]) for p in x)
def write(path, xs, iv, tag):
    with open(path, 'w') as f:
        f.write(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'q16_head.lean')).read().replace('TAG', tag))
        f.write("def xsL : List GF4096 := [%s]\n" % ", ".join(lit(x) for x in xs))
        f.write("def isL : List GF4096 := [%s]\n" % ", ".join(lit(x) for x in iv))
        f.write(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'q16_tail.lean')).read())
write(sys.argv[1], reps, invs, "")
bad = reps[:]; badi = invs[:]; s = ((0, 1), Z, Z)  # the GF16 scalar t
bad[272] = mK(reps[5], s); badi[272] = bad[272]
for _ in range(4093): badi[272] = mK(badi[272], bad[272])  # x^4094 = x^-1
print("RESULT q16red dup_inverse_ok=%s" % (mK(bad[272], badi[272]) == ONE))
write(sys.argv[2], bad, badi, " RED: point 272 is t * point 5 (same point of PG(2,16)); pairs16 must fail")
