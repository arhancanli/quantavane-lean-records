/-
Theorem K, ONE proof for every field of characteristic 2 (Quantavane desk D3, 12 Dec 2026).
F: any field (Lean.Grind.Field) of characteristic 2; c in F with no cube root in F.
K = F[b]/(b^3 - c); an element ⟨a0, a1, a2⟩ means a0 + a1 b + a2 b^2.
Columns of the 3-row array: B_x = (x, x⁻¹, x) and E_x = (x, b x⁻¹, b x), x a nonzero element of K
(points of PG(2,F) = K*/F*). Two columns are distinct when their flags differ or their x are
F-linearly independent (indep2). Theorem K: any three distinct columns have a row whose three
entries are F-linearly independent (det ≠ 0). For F = GF(q), q = 4^s, this is the CPHF(3; 2(q^2+q+1), q, 3).
No per-q tables, no pair certificates: the proof is the paper proof (Lemma 1 inverse of a line,
Lemma 2 the nucleus, four cases) as polynomial identities in characteristic 2.
-/
set_option maxHeartbeats 4000000
namespace TKG
open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

section
variable {F : Type} [Field F] [IsCharP F 2]

theorem mul_ne {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  have h1 : a * a⁻¹ = 1 := Field.mul_inv_cancel ha
  have h2 : b * b⁻¹ = 1 := Field.mul_inv_cancel hb
  have h3 : (1 : F) = 0 := by
    have e : (1 : F) = (a * b) * (a⁻¹ * b⁻¹) := by grind
    rw [e, h]; grind
  exact Field.zero_ne_one h3.symm

structure K3 (F : Type) (c : F) where
  a : F
  b : F
  d : F

variable {c : F}

theorem K3.ext' {x y : K3 F c} (h0 : x.a = y.a) (h1 : x.b = y.b) (h2 : x.d = y.d) : x = y := by
  cases x; cases y; cases h0; cases h1; cases h2; rfl

def K3.add (x y : K3 F c) : K3 F c := ⟨x.a + y.a, x.b + y.b, x.d + y.d⟩
def K3.neg (x : K3 F c) : K3 F c := ⟨-x.a, -x.b, -x.d⟩
def K3.sub (x y : K3 F c) : K3 F c := ⟨x.a - y.a, x.b - y.b, x.d - y.d⟩
def K3.mul (x y : K3 F c) : K3 F c :=
  ⟨x.a * y.a + c * (x.b * y.d + x.d * y.b),
   x.a * y.b + x.b * y.a + c * (x.d * y.d),
   x.a * y.d + x.b * y.b + x.d * y.a⟩
def K3.nc (n : Nat) : K3 F c := ⟨NatCast.natCast n, 0, 0⟩
def K3.ic (i : Int) : K3 F c := ⟨IntCast.intCast i, 0, 0⟩
def K3.pw (x : K3 F c) : Nat → K3 F c
  | 0 => K3.nc 1
  | n + 1 => K3.mul (K3.pw x n) x

macro "kt" : tactic => `(tactic| (apply K3.ext' <;> (try simp only [K3.add, K3.neg, K3.sub, K3.mul, K3.nc, K3.ic]) <;> grind))

theorem K3.add_zero' (x : K3 F c) : K3.add x (K3.nc 0) = x := by kt
theorem K3.add_comm' (x y : K3 F c) : K3.add x y = K3.add y x := by kt
theorem K3.add_assoc' (x y z : K3 F c) : K3.add (K3.add x y) z = K3.add x (K3.add y z) := by kt
theorem K3.mul_assoc' (x y z : K3 F c) : K3.mul (K3.mul x y) z = K3.mul x (K3.mul y z) := by kt
theorem K3.mul_comm' (x y : K3 F c) : K3.mul x y = K3.mul y x := by kt
theorem K3.mul_one' (x : K3 F c) : K3.mul x (K3.nc 1) = x := by kt
theorem K3.one_mul' (x : K3 F c) : K3.mul (K3.nc 1) x = x := by kt
theorem K3.ldist' (x y z : K3 F c) : K3.mul x (K3.add y z) = K3.add (K3.mul x y) (K3.mul x z) := by kt
theorem K3.rdist' (x y z : K3 F c) : K3.mul (K3.add x y) z = K3.add (K3.mul x z) (K3.mul y z) := by kt
theorem K3.zero_mul' (x : K3 F c) : K3.mul (K3.nc 0) x = K3.nc 0 := by kt
theorem K3.mul_zero' (x : K3 F c) : K3.mul x (K3.nc 0) = K3.nc 0 := by kt
theorem K3.nc_succ (n : Nat) : (K3.nc (n + 1) : K3 F c) = K3.add (K3.nc n) (K3.nc 1) := by kt
theorem K3.neg_add' (x : K3 F c) : K3.add (K3.neg x) x = K3.nc 0 := by kt
theorem K3.sub_eq' (x y : K3 F c) : K3.sub x y = K3.add x (K3.neg y) := by kt
theorem K3.ic_neg (i : Int) : (K3.ic (-i) : K3 F c) = K3.neg (K3.ic i) := by
  have h := Ring.intCast_neg (α := F) i
  apply K3.ext' <;> simp only [K3.neg, K3.ic] <;> grind
theorem K3.neg_zsmul' (i : Int) (x : K3 F c) : K3.mul (K3.ic (-i)) x = K3.neg (K3.mul (K3.ic i) x) := by
  rw [K3.ic_neg]; kt
theorem K3.zsmul_nat' (n : Nat) (x : K3 F c) : K3.mul (K3.ic (n : Int)) x = K3.mul (K3.nc n) x := by
  have h := Ring.intCast_natCast (α := F) n
  kt
theorem K3.ic_ofNat (n : Nat) : (K3.ic (OfNat.ofNat (α := Int) n) : K3 F c) = K3.nc n := by
  have e : (OfNat.ofNat (α := Int) n) = (n : Int) := rfl
  have h := Ring.intCast_natCast (α := F) n
  rw [e]; kt

instance instK : CommRing (K3 F c) where
  add := K3.add
  mul := K3.mul
  neg := K3.neg
  sub := K3.sub
  natCast := ⟨K3.nc⟩
  ofNat := fun n => ⟨K3.nc n⟩
  nsmul := ⟨fun n x => K3.mul (K3.nc n) x⟩
  npow := ⟨K3.pw⟩
  intCast := ⟨K3.ic⟩
  zsmul := ⟨fun i x => K3.mul (K3.ic i) x⟩
  add_zero := K3.add_zero'
  add_comm := K3.add_comm'
  add_assoc := K3.add_assoc'
  mul_assoc := K3.mul_assoc'
  mul_one := K3.mul_one'
  one_mul := K3.one_mul'
  left_distrib := K3.ldist'
  right_distrib := K3.rdist'
  zero_mul := K3.zero_mul'
  mul_zero := K3.mul_zero'
  pow_zero := fun _ => rfl
  pow_succ := fun _ _ => rfl
  ofNat_succ := K3.nc_succ
  ofNat_eq_natCast := fun _ => rfl
  nsmul_eq_natCast_mul := fun _ _ => rfl
  neg_add_cancel := K3.neg_add'
  sub_eq_add_neg := K3.sub_eq'
  neg_zsmul := K3.neg_zsmul'
  zsmul_natCast_eq_nsmul := K3.zsmul_nat'
  intCast_ofNat := K3.ic_ofNat
  intCast_neg := K3.ic_neg
  mul_comm := K3.mul_comm'

theorem mul_def (x y : K3 F c) : x * y = K3.mul x y := rfl
theorem one_def : (1 : K3 F c) = ⟨1, 0, 0⟩ := by show K3.nc 1 = _; kt
theorem zero_def : (0 : K3 F c) = ⟨0, 0, 0⟩ := by show K3.nc 0 = _; kt

def bb : K3 F c := ⟨0, 1, 0⟩
def bsq : K3 F c := ⟨0, 0, 1⟩
def binv : K3 F c := ⟨0, 0, c⁻¹⟩

/-- the determinant of three elements of K as vectors of F^3 -/
def det (u v w : K3 F c) : F :=
  u.a * (v.b * w.d - v.d * w.b) - u.b * (v.a * w.d - v.d * w.a) + u.d * (v.a * w.b - v.b * w.a)
/-- the norm: determinant of multiplication by g -/
def Nm (g : K3 F c) : F := det (g * ⟨1, 0, 0⟩) (g * bb) (g * bsq)
/-- u, v are F-linearly independent (distinct points of PG(2,F)) -/
def indep2 (u v : K3 F c) : Prop := ∃ w : K3 F c, det u v w ≠ 0

theorem det_mul (g u v w : K3 F c) : det (g * u) (g * v) (g * w) = Nm g * det u v w := by
  simp only [Nm, det, mul_def, K3.mul, bb, bsq]
  grind
theorem Nm_mul (g h : K3 F c) : Nm (g * h) = Nm g * Nm h := by
  have f1 : (g * h) * (⟨1, 0, 0⟩ : K3 F c) = g * (h * ⟨1, 0, 0⟩) := by grind
  have f2 : (g * h) * bb = g * (h * (bb : K3 F c)) := by grind
  have f3 : (g * h) * bsq = g * (h * (bsq : K3 F c)) := by grind
  show det ((g * h) * ⟨1, 0, 0⟩) ((g * h) * bb) ((g * h) * bsq) = Nm g * Nm h
  rw [f1, f2, f3, det_mul]
  rfl
theorem Nm_one : Nm (1 : K3 F c) = 1 := by
  rw [one_def]; simp only [Nm, det, mul_def, K3.mul, bb, bsq]; grind
theorem Nm_ne {x x' : K3 F c} (h : x * x' = 1) : Nm x ≠ 0 := by
  intro h0
  have e := Nm_mul x x'
  rw [h, Nm_one, h0] at e
  exact Field.zero_ne_one (α := F) (by grind)
theorem det_of_mul {t u v w : K3 F c} (h : det (t * u) (t * v) (t * w) ≠ 0) : det u v w ≠ 0 := by
  intro h0; apply h; rw [det_mul, h0]; grind
theorem det_mul_ne {t t' u v w : K3 F c} (ht : t * t' = 1) (h : det u v w ≠ 0) :
    det (t * u) (t * v) (t * w) ≠ 0 := by
  rw [det_mul]; exact mul_ne (Nm_ne ht) h

theorem det_12 (u v w : K3 F c) : det v u w = det u v w := by simp only [det]; grind
theorem det_23 (u v w : K3 F c) : det u w v = det u v w := by simp only [det]; grind
theorem det_cyc (u v w : K3 F c) : det v w u = det u v w := by simp only [det]; grind
theorem det_cyc2 (u v w : K3 F c) : det w u v = det u v w := by simp only [det]; grind
theorem det_rep13 (u v : K3 F c) : det u v u = 0 := by simp only [det]; grind
theorem det_rep23 (u v : K3 F c) : det u v v = 0 := by simp only [det]; grind
theorem det_lin (u v w : K3 F c) :
    det u v w = det u v ⟨1, 0, 0⟩ * w.a + det u v bb * w.b + det u v bsq * w.d := by
  simp only [det, bb, bsq]; grind
theorem det_binv (u v : K3 F c) : det u v binv = c⁻¹ * det u v bsq := by
  simp only [det, binv, bsq]; grind
theorem det_binv2 (hci : c * c⁻¹ = 1) (u v : K3 F c) : det (binv * binv) u v = c⁻¹ * det bb u v := by
  simp only [det, mul_def, K3.mul, binv, bb]; grind
theorem bb_mul_d (q : K3 F c) : (bb * q).d = q.b := by simp only [mul_def, K3.mul, bb]; grind

theorem indep_mul {t t' u v : K3 F c} (ht : t * t' = 1) (h : indep2 u v) : indep2 (t * u) (t * v) := by
  obtain ⟨w, hw⟩ := h
  exact ⟨t * w, det_mul_ne ht hw⟩

/-- a plane through 1 and b lies in span(1, b) -/
theorem plane_d {p q : K3 F c} (hi : indep2 p q) (h0 : det p q ⟨1, 0, 0⟩ = 0) (h1 : det p q bb = 0) :
    p.d = 0 ∧ q.d = 0 := by
  obtain ⟨w, hw⟩ := hi
  have hn : det p q bsq ≠ 0 := by
    intro hz; apply hw; have := det_lin p q w; grind
  have l1 := det_lin p q p
  have l2 := det_lin p q q
  have z1 := det_rep13 p q
  have z2 := det_rep23 p q
  constructor
  · apply Classical.byContradiction; intro hp; exact mul_ne hn hp (by grind)
  · apply Classical.byContradiction; intro hp; exact mul_ne hn hp (by grind)
/-- a plane through 1 and b^2 lies in span(1, b^2) -/
theorem plane_b {p q : K3 F c} (hi : indep2 p q) (h0 : det p q ⟨1, 0, 0⟩ = 0) (h2 : det p q bsq = 0) :
    p.b = 0 ∧ q.b = 0 := by
  obtain ⟨w, hw⟩ := hi
  have hn : det p q bb ≠ 0 := by
    intro hz; apply hw; have := det_lin p q w; grind
  have l1 := det_lin p q p
  have l2 := det_lin p q q
  have z1 := det_rep13 p q
  have z2 := det_rep23 p q
  constructor
  · apply Classical.byContradiction; intro hp; exact mul_ne hn hp (by grind)
  · apply Classical.byContradiction; intro hp; exact mul_ne hn hp (by grind)

/-- the only place the non-cube hypothesis is used -/
theorem D_ne (hc : ∀ t : F, t * t * t ≠ c + 1) {g1 g2 : F} (hg : g1 ≠ 0 ∨ g2 ≠ 0) :
    g1 * g1 * g1 + c * (g2 * g2 * g2) ≠ 0 := by
  intro h
  by_cases h2 : g2 = 0
  · have h1 : g1 = 0 := by
      apply Classical.byContradiction; intro h1
      exact mul_ne (mul_ne h1 h1) h1 (by grind)
    rcases hg with hg | hg
    · exact hg h1
    · exact hg h2
  · have hi : g2 * g2⁻¹ = 1 := Field.mul_inv_cancel h2
    apply hc (g1 * g2⁻¹)
    grind

theorem det_gh (g : K3 F c) (α μ : F) :
    det (g * ⟨α + μ * g.a, μ * g.b, μ * g.d⟩) ⟨α + μ * g.a, μ * g.b, μ * g.d⟩ g
      = α * μ * (g.b * g.b * g.b + c * (g.d * g.d * g.d)) := by
  simp only [det, mul_def, K3.mul]; grind

/-- Lemma 1 at the identity: g, h on a line through 1 -/
theorem L1g (hc : ∀ t : F, t * t * t ≠ c) {g h : K3 F c} (i1 : indep2 1 g) (i2 : indep2 1 h)
    (i3 : indep2 g h) (d0 : det 1 g h = 0) : det (g * h) h g ≠ 0 := by
  rw [one_def] at i1 i2 d0
  have hg : g.b ≠ 0 ∨ g.d ≠ 0 := by
    apply Classical.byContradiction; intro hn
    have hb : g.b = 0 := by apply Classical.byContradiction; intro hb; exact hn (Or.inl hb)
    have hd : g.d = 0 := by apply Classical.byContradiction; intro hd; exact hn (Or.inr hd)
    obtain ⟨w, hw⟩ := i1; apply hw; simp only [det]; grind
  have d0' : g.b * h.d = g.d * h.b := by simp only [det] at d0; grind
  obtain ⟨μ, hμb, hμd⟩ : ∃ μ : F, h.b = μ * g.b ∧ h.d = μ * g.d := by
    rcases hg with hb | hd
    · have hi : g.b * g.b⁻¹ = 1 := Field.mul_inv_cancel hb
      exact ⟨h.b * g.b⁻¹, by grind, by grind⟩
    · have hi : g.d * g.d⁻¹ = 1 := Field.mul_inv_cancel hd
      exact ⟨h.d * g.d⁻¹, by grind, by grind⟩
  have hh : h = ⟨(h.a - μ * g.a) + μ * g.a, μ * g.b, μ * g.d⟩ := by
    apply K3.ext' <;> (try simp only) <;> grind
  have hμ : μ ≠ 0 := by
    intro hm; obtain ⟨w, hw⟩ := i2; apply hw; simp only [det]; grind
  have hα : h.a - μ * g.a ≠ 0 := by
    intro ha; obtain ⟨w, hw⟩ := i3; apply hw; rw [hh]; simp only [det]; grind
  rw [hh, det_gh]
  exact mul_ne (mul_ne hα hμ) (D_ne hc hg)

/-- Lemma 1 (inverse of a line): three distinct collinear points have independent inverses -/
theorem L1 (hc : ∀ t : F, t * t * t ≠ c) {x y z x' y' z' : K3 F c}
    (hx : x * x' = 1) (hy : y * y' = 1) (hz : z * z' = 1)
    (hxy : indep2 x y) (hxz : indep2 x z) (hyz : indep2 y z) (h0 : det x y z = 0) :
    det x' y' z' ≠ 0 := by
  have hx2 : x' * x = 1 := by grind
  have i1 := indep_mul hx2 hxy
  have i2 := indep_mul hx2 hxz
  have i3 := indep_mul hx2 hyz
  rw [hx2] at i1 i2
  have d0 : det 1 (x' * y) (x' * z) = 0 := by
    have m := det_mul x' x y z
    rw [hx2, h0] at m; rw [m]; grind
  have key := L1g hc i1 i2 i3 d0
  apply det_of_mul (t := x * y * z * x' * x')
  have e1 : x * y * z * x' * x' * x' = (x' * y) * (x' * z) := by grind
  have e2 : x * y * z * x' * x' * y' = x' * z := by grind
  have e3 : x * y * z * x' * x' * z' = x' * y := by grind
  rw [e1, e2, e3]; exact key

/-- Lemma 2 (the nucleus): for distinct points p, q of span(1, b), p⁻¹, q⁻¹, b are independent -/
theorem L2 {p q p' q' : K3 F c} (hp : p * p' = 1) (hq : q * q' = 1) (hpd : p.d = 0) (hqd : q.d = 0)
    (i : indep2 p q) : det p' q' bb ≠ 0 := by
  have hn : p.a * q.b + p.b * q.a ≠ 0 := by
    intro h0; obtain ⟨w, hw⟩ := i; apply hw; simp only [det]; grind
  apply det_of_mul (t := p * q)
  have e1 : p * q * p' = q := by grind
  have e2 : p * q * q' = p := by grind
  have e3 : det q p (p * q * bb) = (p.a * q.b + p.b * q.a) * (p.a * q.b + p.b * q.a) := by
    simp only [det, mul_def, K3.mul, bb]; grind
  rw [e1, e2, e3]; exact mul_ne hn hn

theorem c_facts (hc : ∀ t : F, t * t * t ≠ c) :
    c * c⁻¹ = 1 ∧ c⁻¹ ≠ 0 ∧ (bb : K3 F c) * binv = 1 := by
  have hc0 : c ≠ 0 := by intro h; exact hc 0 (by grind)
  have hci : c * c⁻¹ = 1 := Field.mul_inv_cancel hc0
  refine ⟨hci, ?_, ?_⟩
  · intro h; rw [h] at hci; exact Field.zero_ne_one (α := F) (by grind)
  · rw [one_def]; apply K3.ext' <;> simp only [mul_def, K3.mul, bb, binv] <;> grind

def r1 : Bool → K3 F c → K3 F c
  | false, xi => xi
  | true, xi => bb * xi
def r2 : Bool → K3 F c → K3 F c
  | false, x => x
  | true, x => bb * x

theorem caseBBB (hc : ∀ t : F, t * t * t ≠ c) {x1 x2 x3 i1 i2 i3 : K3 F c}
    (h1 : x1 * i1 = 1) (h2 : x2 * i2 = 1) (h3 : x3 * i3 = 1)
    (a : indep2 x1 x2) (b : indep2 x1 x3) (d : indep2 x2 x3) :
    det x1 x2 x3 ≠ 0 ∨ det i1 i2 i3 ≠ 0 ∨ det x1 x2 x3 ≠ 0 := by
  by_cases h0 : det x1 x2 x3 = 0
  · exact Or.inr (Or.inl (L1 hc h1 h2 h3 a b d h0))
  · exact Or.inl h0

theorem caseEEE (hc : ∀ t : F, t * t * t ≠ c) {x1 x2 x3 i1 i2 i3 : K3 F c}
    (h1 : x1 * i1 = 1) (h2 : x2 * i2 = 1) (h3 : x3 * i3 = 1)
    (a : indep2 x1 x2) (b : indep2 x1 x3) (d : indep2 x2 x3) :
    det x1 x2 x3 ≠ 0 ∨ det (bb * i1) (bb * i2) (bb * i3) ≠ 0 ∨ det (bb * x1) (bb * x2) (bb * x3) ≠ 0 := by
  obtain ⟨_, _, hb⟩ := c_facts hc
  by_cases h0 : det x1 x2 x3 = 0
  · exact Or.inr (Or.inl (det_mul_ne hb (L1 hc h1 h2 h3 a b d h0)))
  · exact Or.inl h0

/-- two B columns x1, x2 and one E column x3 -/
theorem caseBBE (hc : ∀ t : F, t * t * t ≠ c) {x1 x2 x3 i1 i2 i3 : K3 F c}
    (h1 : x1 * i1 = 1) (h2 : x2 * i2 = 1) (h3 : x3 * i3 = 1) (a : indep2 x1 x2) :
    det x1 x2 x3 ≠ 0 ∨ det i1 i2 (bb * i3) ≠ 0 ∨ det x1 x2 (bb * x3) ≠ 0 := by
  by_cases h0 : det x1 x2 x3 = 0
  · by_cases h2' : det x1 x2 (bb * x3) = 0
    · right; left
      have hi3 : i3 * x3 = 1 := by grind
      have ip : indep2 (i3 * x1) (i3 * x2) := indep_mul hi3 a
      have z0 : det (i3 * x1) (i3 * x2) ⟨1, 0, 0⟩ = 0 := by
        rw [← one_def, ← hi3, det_mul, h0]; grind
      have z1 : det (i3 * x1) (i3 * x2) bb = 0 := by
        have e : (bb : K3 F c) = i3 * (bb * x3) := by grind
        rw [e, det_mul, h2']; grind
      obtain ⟨pd1, pd2⟩ := plane_d ip z0 z1
      have hp1 : (i3 * x1) * (x3 * i1) = 1 := by grind
      have hp2 : (i3 * x2) * (x3 * i2) = 1 := by grind
      have k := L2 hp1 hp2 pd1 pd2 ip
      apply det_of_mul (t := x3)
      have e1 : x3 * (bb * i3) = bb := by grind
      rw [e1]; exact k
    · right; right; exact h2'
  · left; exact h0

/-- one B column x1 and two E columns x2, x3 -/
theorem caseBEE (hc : ∀ t : F, t * t * t ≠ c) {x1 x2 x3 i1 i2 i3 : K3 F c}
    (h1 : x1 * i1 = 1) (h2 : x2 * i2 = 1) (h3 : x3 * i3 = 1) (a : indep2 x2 x3) :
    det x1 x2 x3 ≠ 0 ∨ det i1 (bb * i2) (bb * i3) ≠ 0 ∨ det x1 (bb * x2) (bb * x3) ≠ 0 := by
  obtain ⟨hci, hcinv, hb⟩ := c_facts hc
  by_cases h0 : det x1 x2 x3 = 0
  · by_cases h2' : det x1 (bb * x2) (bb * x3) = 0
    · right; left
      have hi1 : i1 * x1 = 1 := by grind
      have iq : indep2 (i1 * x2) (i1 * x3) := indep_mul hi1 a
      have z0 : det (i1 * x2) (i1 * x3) ⟨1, 0, 0⟩ = 0 := by
        have h0' : det x2 x3 x1 = 0 := by rw [det_cyc]; exact h0
        rw [← one_def, ← hi1, det_mul, h0']; grind
      have z2 : det (i1 * x2) (i1 * x3) bsq = 0 := by
        have h2c : det (bb * x2) (bb * x3) x1 = 0 := by rw [det_cyc]; exact h2'
        have m := det_mul (binv * i1) (bb * x2) (bb * x3) x1
        rw [h2c] at m
        have f1 : binv * i1 * (bb * x2) = i1 * x2 := by grind
        have f2 : binv * i1 * (bb * x3) = i1 * x3 := by grind
        have f3 : binv * i1 * x1 = binv := by grind
        rw [f1, f2, f3, det_binv] at m
        grind
      have q2b := (plane_b iq z0 z2).1
      have q3b := (plane_b iq z0 z2).2
      have ir : indep2 (bb * (i1 * x2)) (bb * (i1 * x3)) := indep_mul hb iq
      have r2d : (bb * (i1 * x2)).d = 0 := by rw [bb_mul_d]; exact q2b
      have r3d : (bb * (i1 * x3)).d = 0 := by rw [bb_mul_d]; exact q3b
      have hr2 : (bb * (i1 * x2)) * (binv * x1 * i2) = 1 := by grind
      have hr3 : (bb * (i1 * x3)) * (binv * x1 * i3) = 1 := by grind
      have k := L2 hr2 hr3 r2d r3d ir
      apply det_of_mul (t := x1 * binv * binv)
      have f1 : x1 * binv * binv * i1 = binv * binv := by grind
      have f2 : x1 * binv * binv * (bb * i2) = binv * x1 * i2 := by grind
      have f3 : x1 * binv * binv * (bb * i3) = binv * x1 * i3 := by grind
      rw [f1, f2, f3, det_binv2 hci, ← det_cyc]
      exact mul_ne hcinv k
    · right; right; exact h2'
  · left; exact h0

/-- THEOREM K (every field of characteristic 2, every non-cube c): any three distinct columns
    (x_k, flag e_k; i_k the inverse of x_k) have a row whose entries are F-independent. -/
theorem theoremK (hc : ∀ t : F, t * t * t ≠ c) (x1 x2 x3 i1 i2 i3 : K3 F c) (e1 e2 e3 : Bool)
    (h1 : x1 * i1 = 1) (h2 : x2 * i2 = 1) (h3 : x3 * i3 = 1)
    (d12 : e1 ≠ e2 ∨ indep2 x1 x2) (d13 : e1 ≠ e3 ∨ indep2 x1 x3) (d23 : e2 ≠ e3 ∨ indep2 x2 x3) :
    det x1 x2 x3 ≠ 0 ∨ det (r1 e1 i1) (r1 e2 i2) (r1 e3 i3) ≠ 0 ∨
      det (r2 e1 x1) (r2 e2 x2) (r2 e3 x3) ≠ 0 := by
  have nn : ∀ b : Bool, ¬ (b ≠ b) := fun _ h => h rfl
  cases e1 <;> cases e2 <;> cases e3
  · exact caseBBB hc h1 h2 h3 (d12.resolve_left (nn _)) (d13.resolve_left (nn _)) (d23.resolve_left (nn _))
  · exact caseBBE hc h1 h2 h3 (d12.resolve_left (nn _))
  · have r := caseBBE hc h1 h3 h2 (d13.resolve_left (nn _))
    show det x1 x2 x3 ≠ 0 ∨ det i1 (bb * i2) i3 ≠ 0 ∨ det x1 (bb * x2) x3 ≠ 0
    rw [← det_23 x1 x2 x3, ← det_23 i1 (bb * i2) i3, ← det_23 x1 (bb * x2) x3]; exact r
  · exact caseBEE hc h1 h2 h3 (d23.resolve_left (nn _))
  · have r := caseBBE hc h2 h3 h1 (d23.resolve_left (nn _))
    show det x1 x2 x3 ≠ 0 ∨ det (bb * i1) i2 i3 ≠ 0 ∨ det (bb * x1) x2 x3 ≠ 0
    rw [← det_cyc x1 x2 x3, ← det_cyc (bb * i1) i2 i3, ← det_cyc (bb * x1) x2 x3]; exact r
  · have r := caseBEE hc h2 h1 h3 (d13.resolve_left (nn _))
    show det x1 x2 x3 ≠ 0 ∨ det (bb * i1) i2 (bb * i3) ≠ 0 ∨ det (bb * x1) x2 (bb * x3) ≠ 0
    rw [← det_12 x1 x2 x3, ← det_12 (bb * i1) i2 (bb * i3), ← det_12 (bb * x1) x2 (bb * x3)]; exact r
  · have r := caseBEE hc h3 h1 h2 (d12.resolve_left (nn _))
    show det x1 x2 x3 ≠ 0 ∨ det (bb * i1) (bb * i2) i3 ≠ 0 ∨ det (bb * x1) (bb * x2) x3 ≠ 0
    rw [← det_cyc2 x1 x2 x3, ← det_cyc2 (bb * i1) (bb * i2) i3, ← det_cyc2 (bb * x1) (bb * x2) x3]; exact r
  · exact caseEEE hc h1 h2 h3 (d12.resolve_left (nn _)) (d13.resolve_left (nn _)) (d23.resolve_left (nn _))

/-- if K = F[b]/(b^3 - c) is a field, c is not a cube (so Theorem K applies) -/
theorem noncube_of_inv (hK : ∀ x : K3 F c, x ≠ 0 → ∃ y, x * y = 1) : ∀ t : F, t * t * t ≠ c := by
  intro t ht
  have hne : (⟨-t, 1, 0⟩ : K3 F c) ≠ 0 := by
    intro h; rw [zero_def] at h
    have h1 : (1 : F) = 0 := congrArg K3.b h
    exact Field.zero_ne_one h1.symm
  obtain ⟨y, hy⟩ := hK _ hne
  have hz : (⟨-t, 1, 0⟩ : K3 F c) * ⟨t * t, t, 1⟩ = 0 := by
    rw [zero_def]; apply K3.ext' <;> simp only [mul_def, K3.mul] <;> grind
  have e : (⟨t * t, t, 1⟩ : K3 F c) = y * ((⟨-t, 1, 0⟩ : K3 F c) * ⟨t * t, t, 1⟩) := by grind
  rw [hz, show y * (0 : K3 F c) = 0 by grind, zero_def] at e
  have h1 : (1 : F) = 0 := congrArg K3.d e
  exact Field.zero_ne_one h1.symm

/-- Theorem K when K is a field (e.g. F = GF(4^s) with a non-cube c) -/
theorem theoremK_field (hK : ∀ x : K3 F c, x ≠ 0 → ∃ y, x * y = 1) (x1 x2 x3 i1 i2 i3 : K3 F c)
    (e1 e2 e3 : Bool) (h1 : x1 * i1 = 1) (h2 : x2 * i2 = 1) (h3 : x3 * i3 = 1)
    (d12 : e1 ≠ e2 ∨ indep2 x1 x2) (d13 : e1 ≠ e3 ∨ indep2 x1 x3) (d23 : e2 ≠ e3 ∨ indep2 x2 x3) :
    det x1 x2 x3 ≠ 0 ∨ det (r1 e1 i1) (r1 e2 i2) (r1 e3 i3) ≠ 0 ∨
      det (r2 e1 x1) (r2 e2 x2) (r2 e3 x3) ≠ 0 :=
  theoremK (noncube_of_inv hK) x1 x2 x3 i1 i2 i3 e1 e2 e3 h1 h2 h3 d12 d13 d23

/-! K is a field: every nonzero element has an inverse (c a non-cube, characteristic 2). -/
def sc (s : F) : K3 F c := ⟨s, 0, 0⟩
def adj (x : K3 F c) : K3 F c :=
  ⟨x.a * x.a + c * (x.b * x.d), c * (x.d * x.d) + x.a * x.b, x.b * x.b + x.a * x.d⟩
theorem add_def (x y : K3 F c) : x + y = K3.add x y := rfl
theorem sub_def (x y : K3 F c) : x - y = K3.sub x y := rfl
theorem mul_adj (x : K3 F c) : x * adj x = sc (Nm x) := by
  apply K3.ext' <;> simp only [Nm, det, adj, sc, mul_def, K3.mul, bb, bsq] <;> grind
theorem inv_of_Nm {x : K3 F c} (h : Nm x ≠ 0) : x * (adj x * sc (Nm x)⁻¹) = 1 := by
  have hi : Nm x * (Nm x)⁻¹ = 1 := Field.mul_inv_cancel h
  have e : x * (adj x * sc (Nm x)⁻¹) = sc (Nm x) * sc (Nm x)⁻¹ := by rw [← mul_adj]; grind
  rw [e, one_def]; apply K3.ext' <;> simp only [sc, mul_def, K3.mul] <;> grind
theorem Nm_ab (u v : F) : Nm (⟨u, v, 0⟩ : K3 F c) = u * u * u + c * (v * v * v) := by
  simp only [Nm, det, mul_def, K3.mul, bb, bsq]; grind
theorem det_one_sq (g : K3 F c) : det ⟨1, 0, 0⟩ g (g * g) = g.b * g.b * g.b + c * (g.d * g.d * g.d) := by
  simp only [det, mul_def, K3.mul]; grind
theorem cramer (v1 v2 v3 w : K3 F c) :
    sc (det v1 v2 v3) * w = sc (det w v2 v3) * v1 + sc (det v1 w v3) * v2 + sc (det v1 v2 w) * v3 := by
  apply K3.ext' <;> simp only [sc, det, mul_def, add_def, K3.mul, K3.add] <;> grind
theorem det_quad (x : K3 F c) (s t u : F) :
    det ⟨1, 0, 0⟩ x (sc s * (x * x) - sc t * x - sc u) = s * (x.b * x.b * x.b + c * (x.d * x.d * x.d)) := by
  simp only [det, sc, mul_def, sub_def, K3.mul, K3.sub]; grind

theorem Nm_ne_zero (hc : ∀ t : F, t * t * t ≠ c) {x : K3 F c} (hx : x ≠ 0) : Nm x ≠ 0 := by
  by_cases hF : x.b = 0 ∧ x.d = 0
  · have ha : x.a ≠ 0 := by
      intro ha; apply hx; rw [zero_def]; apply K3.ext' <;> (try simp only) <;> grind
    have e : x = ⟨x.a, 0, 0⟩ := by apply K3.ext' <;> (try simp only) <;> grind
    have h3 := mul_ne (mul_ne ha ha) ha
    rw [e, Nm_ab]; intro h; apply h3; grind
  · have hg : x.b ≠ 0 ∨ x.d ≠ 0 := by
      by_cases hb : x.b = 0
      · exact Or.inr (fun hd => hF ⟨hb, hd⟩)
      · exact Or.inl hb
    have hD := D_ne hc hg
    intro hN
    have a0 : det (x * x * x) x (x * x) = 0 := by
      have m := det_mul x ⟨1, 0, 0⟩ x (x * x)
      have f1 : x * (⟨1, 0, 0⟩ : K3 F c) = x := by rw [← one_def]; grind
      have f2 : x * (x * x) = x * x * x := by grind
      rw [f1, f2, hN] at m
      rw [det_cyc2, m]; grind
    have cr := cramer (⟨1, 0, 0⟩ : K3 F c) x (x * x) (x * x * x)
    rw [det_one_sq, a0] at cr
    have s0 : sc (0 : F) = (0 : K3 F c) := by rw [zero_def]; rfl
    rw [s0] at cr
    obtain ⟨y, hy⟩ : ∃ y : K3 F c, y = sc (x.b * x.b * x.b + c * (x.d * x.d * x.d)) * (x * x)
        - sc (det ⟨1, 0, 0⟩ x (x * x * x)) * x - sc (det ⟨1, 0, 0⟩ (x * x * x) (x * x)) := ⟨_, rfl⟩
    have hxy : x * y = 0 := by rw [hy]; grind
    have hgy : y.b ≠ 0 ∨ y.d ≠ 0 := by
      apply Classical.byContradiction; intro hn
      have hb : y.b = 0 := Classical.byContradiction (fun h => hn (Or.inl h))
      have hd : y.d = 0 := Classical.byContradiction (fun h => hn (Or.inr h))
      have e1 := det_quad x (x.b * x.b * x.b + c * (x.d * x.d * x.d)) (det ⟨1, 0, 0⟩ x (x * x * x))
        (det ⟨1, 0, 0⟩ (x * x * x) (x * x))
      rw [← hy] at e1
      have e2 : det ⟨1, 0, 0⟩ x y = 0 := by simp only [det]; grind
      exact mul_ne hD hD (by rw [← e1, e2])
    have hDy := D_ne hc hgy
    have cr2 := cramer (⟨1, 0, 0⟩ : K3 F c) y (y * y) bb
    rw [det_one_sq] at cr2
    obtain ⟨z, hz⟩ : ∃ z : K3 F c, z = sc (y.b * y.b * y.b + c * (y.d * y.d * y.d)) * bb
        - sc (det bb y (y * y)) * ⟨1, 0, 0⟩ := ⟨_, rfl⟩
    have hxz : x * z = 0 := by rw [hz, cr2]; grind
    have ez : z = ⟨-(det bb y (y * y)), y.b * y.b * y.b + c * (y.d * y.d * y.d), 0⟩ := by
      rw [hz]; apply K3.ext' <;> simp only [sc, bb, mul_def, sub_def, K3.mul, K3.sub] <;> grind
    have hNz : Nm z ≠ 0 := by rw [ez, Nm_ab]; exact D_ne hc (Or.inr hDy)
    have hzi := inv_of_Nm hNz
    apply hx
    grind

/-- K = F[b]/(b^3 - c) is a field when c is a non-cube (characteristic 2) -/
theorem field_of_noncube (hc : ∀ t : F, t * t * t ≠ c) (x : K3 F c) (hx : x ≠ 0) : ∃ y, x * y = 1 :=
  ⟨_, inv_of_Nm (Nm_ne_zero hc hx)⟩

end
end TKG

#print axioms TKG.theoremK
#print axioms TKG.theoremK_field
#print axioms TKG.field_of_noncube
