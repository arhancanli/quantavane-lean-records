"""D3 step 39: explicit CPHF(3; 8322, 64, 3). Independent Python model of GF(2^18) = GF64[b]/(b^3 - b64), b64 = (0,1,0),
GF64 = G4[s]/(s^3 - w) (gen_reps.m64). Writes TKGF64C.lean + two reds: RedInv (one inverse entry wrong; hinvOK must fail),
RedDup (g4 sends digit 3 to w; e64 not injective, e64_inj must fail). Checks first: inverses, normal forms, 4161 distinct
projective points, random column triples have a row with det != 0."""
import sys, os, random
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from gen_reps import m4, m64, W
def a64(x, y): return tuple(p ^ q for p, q in zip(x, y))
Z, O = (0, 0, 0), (1, 0, 0); B64 = (0, 1, 0)
def mK(x, y):
    a, b, d = x; a2, b2, d2 = y
    return (a64(m64(a, a2), m64(B64, a64(m64(b, d2), m64(d, b2)))),
            a64(a64(m64(a, b2), m64(b, a2)), m64(B64, m64(d, d2))),
            a64(a64(m64(a, d2), m64(b, b2)), m64(d, a2)))
ONE = (O, Z, Z); BB = (Z, O, Z)
def powK(x, n):
    r = ONE
    while n:
        if n & 1: r = mK(r, x)
        x = mK(x, x); n >>= 1
    return r
e64 = lambda n: (n % 4, (n // 4) % 4, (n // 16) % 4)
def eK(n): return (e64(n), e64(n // 64), e64(n // 4096))
def enc(x): return sum(x[i][j] * 4 ** (3 * i + j) for i in range(3) for j in range(3))
def xsF(i):
    if i < 4096: return (O, e64(i // 64), e64(i % 64))
    if i < 4160: return (Z, O, e64(i - 4096))
    return (Z, Z, O)
pts = [xsF(i) for i in range(4161)]
invs = [powK(x, 2 ** 18 - 2) for x in pts]
ok_inv = all(mK(x, y) == ONE for x, y in zip(pts, invs)) and all(eK(enc(y)) == y for y in invs)
def normal(x):
    for co in x:
        if co != Z: return co == O
    return False
ok_norm = all(normal(x) for x in pts); ndist = len(set(pts))
def det(u, v, w):
    t = lambda p, q, r, s: a64(m64(p, q), m64(r, s))
    return a64(a64(m64(u[0], t(v[1], w[2], v[2], w[1])), m64(u[1], t(v[0], w[2], v[2], w[0]))), m64(u[2], t(v[0], w[1], v[1], w[0])))
def col(j):
    e, i = (j >= 4161), j % 4161
    x, y = pts[i], invs[i]
    return (x, mK(BB, y) if e else y, mK(BB, x) if e else x)
random.seed(39); bad = 0; T = int(os.environ.get("TRIPLES", "20000"))
for _ in range(T):
    j = random.sample(range(8322), 3); c = [col(k) for k in j]
    if all(det(c[0][r], c[1][r], c[2][r]) == Z for r in range(3)): bad += 1
print("RESULT q64model inverses=%s normal=%s distinct=%d/4161 random_triples=%d bad=%d" % (ok_inv, ok_norm, ndist, T, bad))
G4D = "def g4 (n : Nat) : G4 := match n %% 4 with | 0 => G4.z | 1 => G4.o | 2 => G4.w | _ => %s\n"
def write(path, iv, tag, g4last):
    with open(path, 'w') as f:
        f.write(open(os.path.join(HERE, 'q64_head.lean')).read().replace('TAG', tag))
        f.write(G4D % g4last)
        f.write("def isL : List Nat := [%s]\n" % ", ".join(str(n) for n in iv))
        f.write(open(os.path.join(HERE, 'q64_tail.lean')).read())
iv = [enc(y) for y in invs]
write(sys.argv[1], iv, "", "G4.v")
ivb = iv[:]; ivb[3000] ^= 1
print("RESULT q64red inv3000_wrong=%s" % (mK(pts[3000], eK(ivb[3000])) != ONE))
write(sys.argv[2], ivb, " RED: inverse entry 3000 altered (low digit); hinvOK must fail", "G4.v")
write(sys.argv[3], iv, " RED: g4 sends digit 3 to w (e64 not injective); e64_inj (and hinvOK) must fail", "G4.w")
