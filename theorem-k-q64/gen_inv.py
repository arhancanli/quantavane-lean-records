"""Theorem K, invariance route (desk D3 step 35, 12 Dec 2026). Core Lean 4, imports the existing <BASE>/Defs.lean.
usage: gen_inv.py <BASE e.g. TK16> <OUT e.g. TK16I> [LPF lines/mask-theorem] [CH pairs/theorem] [TPF theorems/file] [--red]
Writes split/<OUT>/{Alg,Tab,MI*,PI*,Main}.lean and split/<OUT>/stems.txt (build order).
Route: x -> g x (g a generator of GF(q^3)^*/GF(q)^*) maps column B_x -> B_gx, E_x -> E_gx; per row it is the GF(q)-linear map
u -> G_r u (G_0 = G_2 = g, G_1 = g^-1) up to a nonzero scalar per column (checked by decide), and
det3 (G u, G v, G w) = det3 (G e1, G e2, G e3) * det3 (u, v, w) holds in every commutative ring of characteristic 2 (grind,
over the field Fq built from the verified gmul table). So covering is invariant; the orbit of point 0 is all N points
(orbit table, checked), and the pair certificates are needed only for pairs (0, b) and (N, b): 2N-1 + N-1 pairs."""
import sys, re, os
sys.set_int_max_str_digits(0)
BASE, OUT = sys.argv[1], sys.argv[2]
LPF = int(sys.argv[3]) if len(sys.argv) > 3 else 33
CH = int(sys.argv[4]) if len(sys.argv) > 4 else 1000
TPF = int(sys.argv[5]) if len(sys.argv) > 5 else 1
RED = '--red' in sys.argv
HERE = os.path.dirname(os.path.abspath(__file__))
SPL = os.path.join(HERE, 'split')
D = open(os.path.join(SPL, BASE, 'Defs.lean')).read()
g_ = lambda k: int(re.search(r'^def %s : Nat := (\d+)' % k, D, re.M).group(1))
Q, Mb, POLY, N, C = g_('Q'), g_('M'), g_('POLY'), g_('N'), g_('C')
NS = re.search(r'^namespace (\w+)', D, re.M).group(1)

def gmul(a, b):
    r = 0
    while b:
        if b & 1: r ^= a
        b >>= 1; a <<= 1
        if a & Q: a ^= POLY
    return r
GINV = [0] + [next(b for b in range(1, Q) if gmul(a, b) == 1) for a in range(1, Q)]
def mul3(u, v):
    return (gmul(u[0], v[0]) ^ gmul(C, gmul(u[1], v[2]) ^ gmul(u[2], v[1])),
            (gmul(u[0], v[1]) ^ gmul(u[1], v[0])) ^ gmul(C, gmul(u[2], v[2])),
            (gmul(u[0], v[2]) ^ gmul(u[1], v[1])) ^ gmul(u[2], v[0]))
def dot(l, w): return gmul(l[0], w[0]) ^ gmul(l[1], w[1]) ^ gmul(l[2], w[2])
def pt(i):
    if i < Q * Q: return (1, i // Q, i % Q)
    if i < Q * Q + Q: return (0, 1, i - Q * Q)
    return (0, 0, 1)
def scale(s, l): return (gmul(s, l[0]), gmul(s, l[1]), gmul(s, l[2]))
def nrm(l):
    f = next(x for x in l if x)
    return scale(GINV[f], l)
def lid(m):
    if m[0] == 1: return Q * m[1] + m[2]
    if m[1] == 1: return Q * Q + m[2]
    return Q * Q + Q
def pw3(u, e):
    r, b = (1, 0, 0), u
    while e:
        if e & 1: r = mul3(r, b)
        b = mul3(b, b); e >>= 1
    return r
def inv3(u): return pw3(u, Q ** 3 - 2)
XINV = [inv3(pt(i)) for i in range(N)]
assert all(mul3(pt(i), XINV[i]) == (1, 0, 0) for i in range(N))
bV = (0, 1, 0)
def ent(r, c):
    if c < N: return XINV[c] if r == 1 else pt(c)
    x = c - N
    return pt(x) if r == 0 else (mul3(bV, XINV[x]) if r == 1 else mul3(bV, pt(x)))
# generator g: pi = point permutation of x -> g x must be one N-cycle
g = None
for cand in [(a, 1, 0) for a in range(Q)] + [(a, b, 1) for a in range(Q) for b in range(Q)]:
    PI = [lid(nrm(mul3(cand, pt(i)))) for i in range(N)]
    orb = [0]
    while len(orb) < N + 1:
        nx = PI[orb[-1]]
        if nx == 0: break
        orb.append(nx)
    if len(orb) == N: g = cand; break
assert g is not None
gi = inv3(g)
PINV = [0] * N
for i, j in enumerate(PI): PINV[j] = i
OPOS = [0] * N
for k, i in enumerate(orb): OPOS[i] = k
sig = lambda c: PI[c] if c < N else N + PI[c - N]
Gr = lambda r: gi if r == 1 else g
def prop(u, v):  # u = s v, s != 0
    k = next(i for i in range(3) if v[i])
    s = gmul(u[k], GINV[v[k]])
    return s != 0 and scale(s, v) == u
inv_ok = all(prop(ent(r, sig(c)), mul3(Gr(r), ent(r, c))) for r in range(3) for c in range(2 * N))
if not RED: assert inv_ok
B = N.bit_length()
pack = lambda t: sum(v << (B * i) for i, v in enumerate(t))
od = os.path.join(SPL, OUT); os.makedirs(od, exist_ok=True)
def W(name, body, imports):
    with open(os.path.join(od, name + '.lean'), 'w') as f:
        f.write(''.join('import %s\n' % m for m in imports))
        f.write('set_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace %s\nnoncomputable section\n' % NS)
        f.write(body)
        f.write('\nend\nend %s\n' % NS)

ALG = r'''
theorem two_le_Q : 2 ≤ Q := by decide
theorem mod2_lt (n : Nat) : n % 2 < Q := Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) two_le_Q
theorem gcomm {a b : Nat} (ha : a < Q) (hb : b < Q) : gmul a b = gmul b a :=
  ofB (allB_spec _ _ (allB_spec _ _ comm_b a ha) b hb)
theorem gone {a : Nat} (ha : a < Q) : gmul 1 a = a := ofB (allB_spec _ _ one_b a ha)
theorem nzd_b : allB Q (fun a => allB Q (fun b => a == 0 || b == 0 || gmul a b != 0)) = true := by decide +kernel
theorem gnz {a b : Nat} (ha : a < Q) (hb : b < Q) (h1 : a ≠ 0) (h2 : b ≠ 0) : gmul a b ≠ 0 := by
  have h := allB_spec _ _ (allB_spec _ _ nzd_b a ha) b hb
  simp_all

/-- GF(q) as a type: the verified table field -/
structure Fq where
  v : Nat
  h : v < Q
theorem Fq.ext' {a b : Fq} (e : a.v = b.v) : a = b := by
  cases a; cases b; cases e; rfl
def Fq.add (a b : Fq) : Fq := ⟨a.v ^^^ b.v, xorlt a.h b.h⟩
def Fq.mul (a b : Fq) : Fq := ⟨gmul a.v b.v, gmul_lt _ _⟩
def Fq.ofN (n : Nat) : Fq := ⟨n % 2, mod2_lt n⟩
def Fq.ofI (i : Int) : Fq := ⟨(i % 2).toNat, Nat.lt_of_lt_of_le (by omega) two_le_Q⟩
def Fq.pw (a : Fq) : Nat → Fq
  | 0 => Fq.ofN 1
  | n + 1 => Fq.mul (Fq.pw a n) a
theorem Fq.add_zero' (a : Fq) : Fq.add a (Fq.ofN 0) = a := Fq.ext' (Nat.xor_zero a.v)
theorem Fq.add_comm' (a b : Fq) : Fq.add a b = Fq.add b a := Fq.ext' (Nat.xor_comm a.v b.v)
theorem Fq.add_assoc' (a b c : Fq) : Fq.add (Fq.add a b) c = Fq.add a (Fq.add b c) := Fq.ext' (Nat.xor_assoc a.v b.v c.v)
theorem Fq.mul_assoc' (a b c : Fq) : Fq.mul (Fq.mul a b) c = Fq.mul a (Fq.mul b c) := Fq.ext' (assoc a.h b.h c.h)
theorem Fq.mul_comm' (a b : Fq) : Fq.mul a b = Fq.mul b a := Fq.ext' (gcomm a.h b.h)
theorem Fq.one_mul' (a : Fq) : Fq.mul (Fq.ofN 1) a = a := Fq.ext' (gone a.h)
theorem Fq.mul_one' (a : Fq) : Fq.mul a (Fq.ofN 1) = a := by rw [Fq.mul_comm']; exact Fq.one_mul' a
theorem Fq.left_distrib' (a b c : Fq) : Fq.mul a (Fq.add b c) = Fq.add (Fq.mul a b) (Fq.mul a c) :=
  Fq.ext' (distrib a.h b.h c.h)
theorem Fq.right_distrib' (a b c : Fq) : Fq.mul (Fq.add a b) c = Fq.add (Fq.mul a c) (Fq.mul b c) := by
  rw [Fq.mul_comm', Fq.left_distrib', Fq.mul_comm' c a, Fq.mul_comm' c b]
theorem Fq.mul_zero' (a : Fq) : Fq.mul a (Fq.ofN 0) = Fq.ofN 0 := Fq.ext' (gmul_zero a.h)
theorem Fq.zero_mul' (a : Fq) : Fq.mul (Fq.ofN 0) a = Fq.ofN 0 := by rw [Fq.mul_comm']; exact Fq.mul_zero' a
theorem Fq.neg_add' (a : Fq) : Fq.add a a = Fq.ofN 0 := Fq.ext' (Nat.xor_self a.v)
theorem Fq.ofN_succ (n : Nat) : Fq.ofN (n + 1) = Fq.add (Fq.ofN n) (Fq.ofN 1) := by
  apply Fq.ext'
  show (n + 1) % 2 = n % 2 ^^^ 1 % 2
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [Nat.add_mod, h] <;> rfl
theorem Fq.ofI_neg (i : Int) : Fq.ofI (-i) = Fq.ofI i := by
  apply Fq.ext'
  show ((-i) % 2).toNat = (i % 2).toNat
  omega
theorem Fq.ofI_nat (n : Nat) : Fq.ofI (n : Int) = Fq.ofN n := by
  apply Fq.ext'
  show ((n : Int) % 2).toNat = n % 2
  omega
theorem Fq.ofI_ofNat (n : Nat) : Fq.ofI (OfNat.ofNat (α := Int) n) = Fq.ofN n := by
  have e : (OfNat.ofNat (α := Int) n) = (n : Int) := rfl
  rw [e]; exact Fq.ofI_nat n

instance instCRq : Lean.Grind.CommRing Fq where
  add := Fq.add
  mul := Fq.mul
  neg := fun a => a
  sub := Fq.add
  natCast := ⟨Fq.ofN⟩
  ofNat := fun n => ⟨Fq.ofN n⟩
  nsmul := ⟨fun n a => Fq.mul (Fq.ofN n) a⟩
  npow := ⟨Fq.pw⟩
  intCast := ⟨Fq.ofI⟩
  zsmul := ⟨fun i a => Fq.mul (Fq.ofI i) a⟩
  add_zero := Fq.add_zero'
  add_comm := Fq.add_comm'
  add_assoc := Fq.add_assoc'
  mul_assoc := Fq.mul_assoc'
  mul_one := Fq.mul_one'
  one_mul := Fq.one_mul'
  left_distrib := Fq.left_distrib'
  right_distrib := Fq.right_distrib'
  zero_mul := Fq.zero_mul'
  mul_zero := Fq.mul_zero'
  pow_zero := fun _ => rfl
  pow_succ := fun _ _ => rfl
  ofNat_succ := Fq.ofN_succ
  ofNat_eq_natCast := fun _ => rfl
  nsmul_eq_natCast_mul := fun _ _ => rfl
  neg_add_cancel := Fq.neg_add'
  sub_eq_add_neg := fun _ _ => rfl
  neg_zsmul := fun i a => by
    show Fq.mul (Fq.ofI (-i)) a = Fq.mul (Fq.ofI i) a
    rw [Fq.ofI_neg]
  zsmul_natCast_eq_nsmul := fun n a => by
    show Fq.mul (Fq.ofI (n : Int)) a = Fq.mul (Fq.ofN n) a
    rw [Fq.ofI_nat]
  intCast_ofNat := Fq.ofI_ofNat
  intCast_neg := Fq.ofI_neg
  mul_comm := Fq.mul_comm'

instance instChar2 : Lean.Grind.IsCharP Fq 2 where
  ofNat_ext_iff := fun {_ _} => ⟨fun h => congrArg Fq.v h, fun h => Fq.ext' h⟩

abbrev Wq := Fq × Fq × Fq
def dotF (l w : Wq) : Fq := l.1 * w.1 + l.2.1 * w.2.1 + l.2.2 * w.2.2
def crossF (u v : Wq) : Wq :=
  (u.2.1 * v.2.2 + u.2.2 * v.2.1, u.2.2 * v.1 + u.1 * v.2.2, u.1 * v.2.1 + u.2.1 * v.1)
def detF (u v w : Wq) : Fq := dotF (crossF u v) w
def cF : Fq := ⟨C, by decide⟩
def mulF (u v : Wq) : Wq :=
  (u.1 * v.1 + cF * (u.2.1 * v.2.2 + u.2.2 * v.2.1),
   (u.1 * v.2.1 + u.2.1 * v.1) + cF * (u.2.2 * v.2.2),
   (u.1 * v.2.2 + u.2.1 * v.2.1) + u.2.2 * v.1)
def scaleF (s : Fq) (l : Wq) : Wq := (s * l.1, s * l.2.1, s * l.2.2)
def toV (u : Wq) : V := (u.1.v, u.2.1.v, u.2.2.v)
def eb1 : Wq := (1, 0, 0)
def eb2 : Wq := (0, 1, 0)
def eb3 : Wq := (0, 0, 1)

/-- the determinant of a multiplication map: a polynomial identity in characteristic 2 -/
theorem detF_mul (g u v w : Wq) : detF (mulF g u) (mulF g v) (mulF g w)
    = detF (mulF g eb1) (mulF g eb2) (mulF g eb3) * detF u v w := by
  obtain ⟨g0, g1, g2⟩ := g
  obtain ⟨u0, u1, u2⟩ := u
  obtain ⟨v0, v1, v2⟩ := v
  obtain ⟨w0, w1, w2⟩ := w
  simp only [detF, dotF, crossF, mulF, eb1, eb2, eb3]
  grind
theorem detF_scale (a b c : Fq) (u v w : Wq) : detF (scaleF a u) (scaleF b v) (scaleF c w) = a * b * c * detF u v w := by
  obtain ⟨u0, u1, u2⟩ := u
  obtain ⟨v0, v1, v2⟩ := v
  obtain ⟨w0, w1, w2⟩ := w
  simp only [detF, dotF, crossF, scaleF]
  grind
theorem detF_alt (u v : Wq) : dotF (crossF u v) u = 0 := by
  obtain ⟨u0, u1, u2⟩ := u
  obtain ⟨v0, v1, v2⟩ := v
  simp only [dotF, crossF]
  grind

theorem liftV (u : V) (h : u.1 < Q ∧ u.2.1 < Q ∧ u.2.2 < Q) : ∃ U : Wq, toV U = u :=
  ⟨(⟨u.1, h.1⟩, ⟨u.2.1, h.2.1⟩, ⟨u.2.2, h.2.2⟩), rfl⟩
theorem nzF {a b : Fq} (ha : a.v ≠ 0) (hb : b.v ≠ 0) : (a * b).v ≠ 0 := gnz a.h b.h ha hb

/-- a nonzero determinant survives u -> s (g u) in each argument (g with nonzero multiplication determinant) -/
theorem det3_lin (s1 s2 s3 : Nat) (g u v w : V) (h1 : s1 < Q) (h2 : s2 < Q) (h3 : s3 < Q)
    (n1 : s1 ≠ 0) (n2 : s2 ≠ 0) (n3 : s3 ≠ 0) (hg : g.1 < Q ∧ g.2.1 < Q ∧ g.2.2 < Q)
    (hu : u.1 < Q ∧ u.2.1 < Q ∧ u.2.2 < Q) (hv : v.1 < Q ∧ v.2.1 < Q ∧ v.2.2 < Q)
    (hw : w.1 < Q ∧ w.2.1 < Q ∧ w.2.2 < Q)
    (hD : det3 (mul3 g (1, 0, 0)) (mul3 g (0, 1, 0)) (mul3 g (0, 0, 1)) ≠ 0) (hd : det3 u v w ≠ 0) :
    det3 (scale s1 (mul3 g u)) (scale s2 (mul3 g v)) (scale s3 (mul3 g w)) ≠ 0 := by
  obtain ⟨G, rfl⟩ := liftV g hg
  obtain ⟨U, rfl⟩ := liftV u hu
  obtain ⟨X, rfl⟩ := liftV v hv
  obtain ⟨Y, rfl⟩ := liftV w hw
  have hD' : (detF (mulF G eb1) (mulF G eb2) (mulF G eb3)).v ≠ 0 := hD
  have hd' : (detF U X Y).v ≠ 0 := hd
  have e : det3 (scale s1 (mul3 (toV G) (toV U))) (scale s2 (mul3 (toV G) (toV X))) (scale s3 (mul3 (toV G) (toV Y)))
      = (detF (scaleF ⟨s1, h1⟩ (mulF G U)) (scaleF ⟨s2, h2⟩ (mulF G X)) (scaleF ⟨s3, h3⟩ (mulF G Y))).v := rfl
  rw [e, detF_scale, detF_mul]
  exact nzF (nzF (nzF (a := ⟨s1, h1⟩) (b := ⟨s2, h2⟩) n1 n2) (b := ⟨s3, h3⟩) n3) (nzF hD' hd')

theorem cross_dot_self (u v : V) (hu : u.1 < Q ∧ u.2.1 < Q ∧ u.2.2 < Q) (hv : v.1 < Q ∧ v.2.1 < Q ∧ v.2.2 < Q) :
    dot (cross u v) u = 0 := by
  obtain ⟨U, rfl⟩ := liftV u hu
  obtain ⟨X, rfl⟩ := liftV v hv
  have e : dot (cross (toV U) (toV X)) (toV U) = (dotF (crossF U X) U).v := rfl
  rw [e, detF_alt]; rfl

/-- zm_sound with the mask hypothesis only for the lines through the entry of column a -/
theorem zm_sound1 (r a b c : Nat) (hr : r < 3) (ha : a < 2 * N) (hb : b < 2 * N) (hc : c < 2 * N)
    (hm : ∀ l, l < N → dot (pt l) (ent r a) = 0 → maskLine r l = true)
    (h : det3 (ent r a) (ent r b) (ent r c) = 0) : (zm r a b).testBit c = true := by
  have hfull : FULL.testBit c = true := allB_spec _ _ full_b c hc
  unfold zm zmL
  split
  · exact hfull
  · unfold zmK
    split
    · rename_i hk
      obtain ⟨hkN, hpt⟩ := hk
      obtain ⟨s, hs, hsl⟩ := nrm_scale (cross (ent r a) (ent r b))
      have hml := hm _ hkN (by
        rw [hpt, hsl, dot_scale s _ _ hs (ent_lt r a hr ha) (cross_lt _ _),
          cross_dot_self _ _ (ent_lt r a hr ha) (ent_lt r b hr hb)]
        exact gmul_zero hs)
      have hm2 := ofBB (allB_spec _ _ hml c hc)
      rw [hm2, hpt, hsl, dot_scale s _ _ hs (ent_lt r c hr hc) (cross_lt _ _)]
      unfold det3 at h
      simp [h, gmul_zero hs]
    · exact hfull

def KEEP (a b : Nat) : Nat := FULL ^^^ (2 ^ a ||| 2 ^ b)
/-- pair certificate: no third column c (other than a, b) is dependent in all three rows -/
def pairX (a b : Nat) : Bool := (zm 0 a b &&& zm 1 a b &&& zm 2 a b &&& KEEP a b) == 0
theorem pairX_sound (a b c : Nat) (ha : a < 2 * N) (hb : b < 2 * N) (hc : c < 2 * N) (hca : c ≠ a) (hcb : c ≠ b)
    (hm : ∀ r, r < 3 → ∀ l, l < N → dot (pt l) (ent r a) = 0 → maskLine r l = true)
    (hp : pairX a b = true) : ∃ r, r < 3 ∧ det3 (ent r a) (ent r b) (ent r c) ≠ 0 := by
  apply Classical.byContradiction
  intro hno
  have hz : ∀ r, r < 3 → det3 (ent r a) (ent r b) (ent r c) = 0 := by
    intro r hr
    apply Classical.byContradiction
    intro hne
    exact hno ⟨r, hr, hne⟩
  have t0 := zm_sound1 0 a b c (by decide) ha hb hc (hm 0 (by decide)) (hz 0 (by decide))
  have t1 := zm_sound1 1 a b c (by decide) ha hb hc (hm 1 (by decide)) (hz 1 (by decide))
  have t2 := zm_sound1 2 a b c (by decide) ha hb hc (hm 2 (by decide)) (hz 2 (by decide))
  have tf : FULL.testBit c = true := allB_spec _ _ full_b c hc
  have tk : (KEEP a b).testBit c = true := by
    unfold KEEP
    simp [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow, tf, Ne.symm hca, Ne.symm hcb]
  have h0 : (zm 0 a b &&& zm 1 a b &&& zm 2 a b &&& KEEP a b) = 0 := by
    unfold pairX at hp; simpa using hp
  have := congrArg (fun x => x.testBit c) h0
  simp [Nat.testBit_and, t0, t1, t2, tk] at this

def allR (lo n : Nat) (f : Nat → Bool) : Bool := allB n (fun i => f (lo + i))
theorem allR_spec (lo n : Nat) (f : Nat → Bool) (h : allR lo n f = true) (l : Nat) (h1 : lo ≤ l) (h2 : l < lo + n) :
    f l = true := by
  have := allB_spec _ _ h (l - lo) (by omega)
  rwa [show lo + (l - lo) = l by omega] at this
theorem orm {x : Nat} {b : Bool} (h : (x != 0 || b) = true) (hx : x = 0) : b = true := by
  subst hx; simpa using h
'''
W('Alg', ALG, ['%s.Defs' % BASE])

V3 = lambda t: '(%d, %d, %d)' % t
TAB = '''
def g0V : V := %s
def g1V : V := %s
def Gr (r : Nat) : V := if r = 1 then g1V else g0V
def PB : Nat := %d
def PIT : Nat := %d
def PINV : Nat := %d
def ORBT : Nat := %d
def OPOST : Nat := %d
def piT (i : Nat) : Nat := (PIT >>> (PB * i)) %% 2 ^ PB
def piI (i : Nat) : Nat := (PINV >>> (PB * i)) %% 2 ^ PB
def orb (k : Nat) : Nat := (ORBT >>> (PB * k)) %% 2 ^ PB
def opos (i : Nat) : Nat := (OPOST >>> (PB * i)) %% 2 ^ PB
def sig (c : Nat) : Nat := if c < N then piT c else N + piT (c - N)
def sigI (c : Nat) : Nat := if c < N then piI c else N + piI (c - N)
def fnz (x : V) : Nat := if x.1 ≠ 0 then x.1 else if x.2.1 ≠ 0 then x.2.1 else x.2.2
def fnzY (x y : V) : Nat := if x.1 ≠ 0 then y.1 else if x.2.1 ≠ 0 then y.2.1 else y.2.2
def Sc (r c : Nat) : Nat := gmul (fnzY (mul3 (Gr r) (ent r c)) (ent r (sig c))) (ginv (fnz (mul3 (Gr r) (ent r c))))
theorem gD_b : allB 3 (fun r => det3 (mul3 (Gr r) (1, 0, 0)) (mul3 (Gr r) (0, 1, 0)) (mul3 (Gr r) (0, 0, 1)) != 0
    && decide ((Gr r).1 < Q) && decide ((Gr r).2.1 < Q) && decide ((Gr r).2.2 < Q)) = true := by decide +kernel
theorem pi_b : allB N (fun i => decide (piT i < N) && decide (piI i < N) && piT (piI i) == i) = true := by decide +kernel
theorem orb_b : allB N (fun k => decide (orb k < N) && decide (opos k < N) && orb (opos k) == k) = true := by decide +kernel
theorem orb_s : allB (N - 1) (fun k => piT (orb k) == orb (k + 1)) = true := by decide +kernel
theorem orb0 : orb 0 = 0 := by decide
/-- the column map x -> g x: row r of column sig c is a nonzero multiple of Gr r times row r of column c -/
theorem ent_sig_b : allB 3 (fun r => allB (2 * N) (fun c =>
    ent r (sig c) == scale (Sc r c) (mul3 (Gr r) (ent r c)) && Sc r c != 0)) = true := by decide +kernel
''' % (V3(g), V3(gi), B, pack(PI), pack(PINV), pack(orb), pack(OPOS))
W('Tab', TAB, ['%s.Alg' % OUT])

# mask chunks: lines through the entry of column A in row r, A in {0, N}
mk = []  # (name, r, Aexpr, lo, n)
for r in range(3):
    for Aname, A in (('0', 0), ('N', N)):
        inc = [l for l in range(N) if dot(pt(l), ent(r, A)) == 0]
        lo, j, cnt = 0, 0, 0
        for idx, l in enumerate(inc):
            cnt += 1
            if cnt == LPF and idx < len(inc) - 1:
                mk.append(('mk_%d_%s_%d' % (r, Aname, j), r, Aname, lo, l + 1 - lo)); lo = l + 1; j += 1; cnt = 0
        mk.append(('mk_%d_%s_%d' % (r, Aname, j), r, Aname, lo, N - lo))
pc = []  # (name, Aexpr, lo, n)
for Aname, lo0 in (('0', 1), ('N', N + 1)):
    j = 0
    for lo in range(lo0, 2 * N, CH):
        pc.append(('pc_%s_%d' % (Aname, j), Aname, lo, min(CH, 2 * N - lo))); j += 1
stems = ['Alg', 'Tab']
mfiles, pfiles = [], []
for k in range(0, len(mk), TPF):
    body = ''.join('theorem %s : allR %d %d (fun l => dot (pt l) (ent %d %s) != 0 || maskLine %d l) = true := by decide +kernel\n'
                   % (nm, lo, n, r, A, r, ) for (nm, r, A, lo, n) in mk[k:k + TPF])
    s = 'MI%d' % (k // TPF); W(s, body, ['%s.Alg' % OUT]); mfiles.append(s)
PTPF = int(os.environ.get('PTPF', TPF))  # pair theorems per file (q=64: 1; kernel cache ~0.7 MB per pair)
for k in range(0, len(pc), PTPF):
    body = ''.join('theorem %s : allR %d %d (fun b => pairX %s b) = true := by decide +kernel\n' % (nm, lo, n, A)
                   for (nm, A, lo, n) in pc[k:k + PTPF])
    s = 'PI%d' % (k // PTPF); W(s, body, ['%s.Alg' % OUT]); pfiles.append(s)

def chain(name, stmt_f, lo_all, hi_all, chunks):
    t = 'theorem %s : ∀ l, %d ≤ l → l < %d → %s = true := by\n  intro l h1 h2\n' % (name, lo_all, hi_all, stmt_f)
    for (nm, lo, n) in chunks[:-1]:
        t += '  by_cases c_%s : l < %d\n  · exact allR_spec %d %d _ %s l (by omega) (by omega)\n' % (nm, lo + n, lo, n, nm)
    nm, lo, n = chunks[-1]
    t += '  exact allR_spec %d %d _ %s l (by omega) (by omega)\n' % (lo, n, nm)
    return t
main = ''
for r in range(3):
    for A in ('0', 'N'):
        ch = [(nm, lo, n) for (nm, rr, AA, lo, n) in mk if rr == r and AA == A]
        main += chain('hm_%d_%s' % (r, A), '(dot (pt l) (ent %d %s) != 0 || maskLine %d l)' % (r, A, r), 0, N, ch)
for A, lo0 in (('0', 1), ('N', N + 1)):
    ch = [(nm, lo, n) for (nm, AA, lo, n) in pc if AA == A]
    main += chain('hp_%s' % A, 'pairX %s l' % A, lo0, 2 * N, ch)
MAIN = main + '''
theorem hmA0 : ∀ r, r < 3 → ∀ l, l < N → dot (pt l) (ent r 0) = 0 → maskLine r l = true := by
  intro r hr l hl hd
  have hl' : l < %d := hl
  have h3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases h3 with rfl | rfl | rfl
  · exact orm (hm_0_0 l (Nat.zero_le _) hl') hd
  · exact orm (hm_1_0 l (Nat.zero_le _) hl') hd
  · exact orm (hm_2_0 l (Nat.zero_le _) hl') hd
theorem hmAN : ∀ r, r < 3 → ∀ l, l < N → dot (pt l) (ent r N) = 0 → maskLine r l = true := by
  intro r hr l hl hd
  have hl' : l < %d := hl
  have h3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases h3 with rfl | rfl | rfl
  · exact orm (hm_0_N l (Nat.zero_le _) hl') hd
  · exact orm (hm_1_N l (Nat.zero_le _) hl') hd
  · exact orm (hm_2_N l (Nat.zero_le _) hl') hd

def PP (a b c : Nat) : Prop := ∃ r, r < 3 ∧ det3 (ent r a) (ent r b) (ent r c) ≠ 0
theorem T0 (b c : Nat) (hb : b < 2 * N) (hc : c < 2 * N) (h1 : b ≠ 0) (h2 : c ≠ 0) (h3 : c ≠ b) : PP 0 b c := by
  have hb' : b < %d := hb
  exact pairX_sound 0 b c (by decide) hb hc h2 h3 hmA0 (hp_0 b (by omega) hb')
theorem TN (b c : Nat) (hb0 : N ≤ b) (hb : b < 2 * N) (hc0 : N ≤ c) (hc : c < 2 * N) (h1 : b ≠ N) (h2 : c ≠ N) (h3 : c ≠ b) :
    PP N b c := by
  have hb' : b < %d := hb
  have hb0' : %d ≤ b := hb0
  have h1' : b ≠ %d := h1
  exact pairX_sound N b c (by decide) hb hc h2 h3 hmAN (hp_N b (by omega) hb')

theorem pi_facts (i : Nat) (hi : i < N) : piT i < N ∧ piI i < N ∧ piT (piI i) = i := by
  have h := allB_spec _ _ pi_b i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩
theorem orb_facts (k : Nat) (hk : k < N) : orb k < N ∧ opos k < N ∧ orb (opos k) = k := by
  have h := allB_spec _ _ orb_b k hk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩
theorem orb_step (k : Nat) (hk : k < N - 1) : piT (orb k) = orb (k + 1) := by
  have h := allB_spec _ _ orb_s k hk
  simpa using h
theorem sig_lt (c : Nat) (hc : c < 2 * N) : sig c < 2 * N := by
  by_cases h : c < N
  · have e : sig c = piT c := if_pos h
    have := (pi_facts c h).1
    omega
  · have e : sig c = N + piT (c - N) := if_neg h
    have := (pi_facts (c - N) (by omega)).1
    omega
theorem sigI_lt (c : Nat) (hc : c < 2 * N) : sigI c < 2 * N := by
  by_cases h : c < N
  · have e : sigI c = piI c := if_pos h
    have := (pi_facts c h).2.1
    omega
  · have e : sigI c = N + piI (c - N) := if_neg h
    have := (pi_facts (c - N) (by omega)).2.1
    omega
theorem sigI_ge (c : Nat) (hc : N ≤ c) : N ≤ sigI c := by
  have e : sigI c = N + piI (c - N) := if_neg (by omega)
  omega
theorem sig_sigI (c : Nat) (hc : c < 2 * N) : sig (sigI c) = c := by
  by_cases h : c < N
  · obtain ⟨_, h2, h3⟩ := pi_facts c h
    have e1 : sigI c = piI c := if_pos h
    have e2 : sig (piI c) = piT (piI c) := if_pos h2
    rw [e1, e2, h3]
  · have hc' : c - N < N := by omega
    obtain ⟨_, h2, h3⟩ := pi_facts (c - N) hc'
    have e1 : sigI c = N + piI (c - N) := if_neg h
    have e2 : sig (N + piI (c - N)) = N + piT (N + piI (c - N) - N) := if_neg (by omega)
    rw [e1, e2, show N + piI (c - N) - N = piI (c - N) by omega, h3]
    omega
theorem ent_sig (r c : Nat) (hr : r < 3) (hc : c < 2 * N) :
    ent r (sig c) = scale (Sc r c) (mul3 (Gr r) (ent r c)) ∧ Sc r c ≠ 0 := by
  have h := allB_spec _ _ (allB_spec _ _ ent_sig_b r hr) c hc
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  exact ⟨h.1, h.2⟩
theorem gD (r : Nat) (hr : r < 3) : det3 (mul3 (Gr r) (1, 0, 0)) (mul3 (Gr r) (0, 1, 0)) (mul3 (Gr r) (0, 0, 1)) ≠ 0
    ∧ (Gr r).1 < Q ∧ (Gr r).2.1 < Q ∧ (Gr r).2.2 < Q := by
  have h := allB_spec _ _ gD_b r hr
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
/-- invariance: covering of columns a, b, c passes to sig a, sig b, sig c -/
theorem inv_step (a b c : Nat) (ha : a < 2 * N) (hb : b < 2 * N) (hc : c < 2 * N) (h : PP a b c) :
    PP (sig a) (sig b) (sig c) := by
  obtain ⟨r, hr, hd⟩ := h
  refine ⟨r, hr, ?_⟩
  obtain ⟨ea, na⟩ := ent_sig r a hr ha
  obtain ⟨eb, nb⟩ := ent_sig r b hr hb
  obtain ⟨ec, nc⟩ := ent_sig r c hr hc
  obtain ⟨hD, g1, g2, g3⟩ := gD r hr
  rw [ea, eb, ec]
  exact det3_lin _ _ _ _ _ _ _ (gmul_lt _ _) (gmul_lt _ _) (gmul_lt _ _) na nb nc ⟨g1, g2, g3⟩
    (ent_lt r a hr ha) (ent_lt r b hr hb) (ent_lt r c hr hc) hD hd
theorem orbit_B (k : Nat) (hk : k < N) : ∀ b c, b < 2 * N → c < 2 * N → b ≠ orb k → c ≠ orb k → c ≠ b →
    PP (orb k) b c := by
  induction k with
  | zero =>
    intro b c hb hc h1 h2 h3
    rw [orb0] at h1 h2 ⊢
    exact T0 b c hb hc h1 h2 h3
  | succ k ih =>
    intro b c hb hc h1 h2 h3
    have hk' : k < N := by omega
    have hok := (orb_facts k hk').1
    have hs : sig (orb k) = orb (k + 1) := by
      have e : sig (orb k) = piT (orb k) := if_pos hok
      rw [e]; exact orb_step k (by omega)
    have hP := inv_step (orb k) (sigI b) (sigI c) (by omega) (sigI_lt b hb) (sigI_lt c hc)
      (ih hk' (sigI b) (sigI c) (sigI_lt b hb) (sigI_lt c hc)
        (fun e => h1 (by rw [← sig_sigI b hb, e, hs]))
        (fun e => h2 (by rw [← sig_sigI c hc, e, hs]))
        (fun e => h3 (by rw [← sig_sigI c hc, e, sig_sigI b hb])))
    rw [hs, sig_sigI b hb, sig_sigI c hc] at hP
    exact hP
theorem orbit_E (k : Nat) (hk : k < N) : ∀ b c, N ≤ b → b < 2 * N → N ≤ c → c < 2 * N → b ≠ N + orb k →
    c ≠ N + orb k → c ≠ b → PP (N + orb k) b c := by
  induction k with
  | zero =>
    intro b c hb0 hb hc0 hc h1 h2 h3
    simp only [orb0, Nat.add_zero] at h1 h2 ⊢
    exact TN b c hb0 hb hc0 hc h1 h2 h3
  | succ k ih =>
    intro b c hb0 hb hc0 hc h1 h2 h3
    have hk' : k < N := by omega
    have hok := (orb_facts k hk').1
    have hs : sig (N + orb k) = N + orb (k + 1) := by
      have e : sig (N + orb k) = N + piT (N + orb k - N) := if_neg (by omega)
      rw [e, show N + orb k - N = orb k by omega, orb_step k (by omega)]
    have hP := inv_step (N + orb k) (sigI b) (sigI c) (by omega) (sigI_lt b hb) (sigI_lt c hc)
      (ih hk' (sigI b) (sigI c) (sigI_ge b hb0) (sigI_lt b hb) (sigI_ge c hc0) (sigI_lt c hc)
        (fun e => h1 (by rw [← sig_sigI b hb, e, hs]))
        (fun e => h2 (by rw [← sig_sigI c hc, e, hs]))
        (fun e => h3 (by rw [← sig_sigI c hc, e, sig_sigI b hb])))
    rw [hs, sig_sigI b hb, sig_sigI c hc] at hP
    exact hP

/-- Theorem K at this q (same statement as the brute-force build), via invariance + 2 orbit representatives -/
theorem cphf_inv : ∀ c1 c2 c3, c1 < c2 → c2 < c3 → c3 < 2 * N → ∃ r, r < 3 ∧ det3 (ent r c1) (ent r c2) (ent r c3) ≠ 0 := by
  intro c1 c2 c3 h12 h23 h3
  by_cases h : c1 < N
  · obtain ⟨_, hp, ho⟩ := orb_facts c1 h
    have := orbit_B (opos c1) hp c2 c3 (by omega) h3 (by rw [ho]; omega) (by rw [ho]; omega) (by omega)
    rw [ho] at this
    exact this
  · have hi : c1 - N < N := by omega
    obtain ⟨_, hp, ho⟩ := orb_facts (c1 - N) hi
    have := orbit_E (opos (c1 - N)) hp c2 c3 (by omega) (by omega) (by omega) h3 (by rw [ho]; omega)
      (by rw [ho]; omega) (by omega)
    rw [ho, show N + (c1 - N) = c1 by omega] at this
    exact this
#print axioms cphf_inv
''' % (N, N, 2 * N, 2 * N, N, N)
W('Main', MAIN, ['%s.Tab' % OUT] + ['%s.%s' % (OUT, s) for s in mfiles + pfiles])
stems += mfiles + pfiles + ['Main']
open(os.path.join(od, 'stems.txt'), 'w').write(' '.join(stems) + '\n')
print('GEN %s->%s q=%d N=%d g=%s gi=%s inv_ok=%s masks=%d (%d files) pairs=%d (%d files) stems=%d' %
      (BASE, OUT, Q, N, g, gi, inv_ok, len(mk), len(mfiles), sum(p[3] for p in pc), len(pfiles), len(stems)))
