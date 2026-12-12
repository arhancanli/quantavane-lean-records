import TK64R.Defs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace TK64R
noncomputable section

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

end
end TK64R
