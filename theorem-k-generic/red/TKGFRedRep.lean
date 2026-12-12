/- Theorem K on concrete fields (Quantavane desk D3, 12 Dec 2026, step 38).
GF(16) = GF(4)[t]/(t^2 + t + w) and GF(64) = GF(4)[b]/(b^3 - w) (= TKG.K3 G4 w), both as Lean.Grind.Field
instances of characteristic 2 (polynomial basis over GF(4); inverse x^(q-2); field laws: ring laws by grind for
the generic tower, inverse laws by cases + decide). One decided non-cube each; theoremK_q16 / theoremK_q64 follow
from the generic TKG.theoremK. CPHF: IsCPHF3 (definition) and cphf_of_reps (any char-2 field, any non-cube, any
list of pairwise independent points with inverses gives a CPHF(3; 2N, q, 3)); cphf_q4: the explicit 3 x 42 array
over GF(4) built from the 21 points of PG(2,4) is a CPHF(3; 42, 4, 3). -/
import TKGen
import TKG4
set_option maxHeartbeats 4000000
namespace TKGF
open Lean.Grind TKG TKG4
attribute [local instance] Semiring.natCast Ring.intCast

instance decK3 {F : Type} {c : F} [DecidableEq F] : DecidableEq (K3 F c) := fun x y =>
  match x, y with
  | ⟨a, b, d⟩, ⟨a', b', d'⟩ =>
    if h : a = a' ∧ b = b' ∧ d = d' then isTrue (by obtain ⟨rfl, rfl, rfl⟩ := h; rfl)
    else isFalse (fun e => h (by cases e; exact ⟨rfl, rfl, rfl⟩))

/-! ## The quadratic extension F[t]/(t^2 - t - c) over any field (here only used for F = GF(4), c = w) -/
structure K2 (F : Type) (c : F) where
  a : F
  b : F

instance decK2 {F : Type} {c : F} [DecidableEq F] : DecidableEq (K2 F c) := fun x y =>
  match x, y with
  | ⟨a, b⟩, ⟨a', b'⟩ =>
    if h : a = a' ∧ b = b' then isTrue (by obtain ⟨rfl, rfl⟩ := h; rfl)
    else isFalse (fun e => h (by cases e; exact ⟨rfl, rfl⟩))

section
variable {F : Type} [Field F] {c : F}
theorem K2.ext' {x y : K2 F c} (h0 : x.a = y.a) (h1 : x.b = y.b) : x = y := by
  cases x; cases y; cases h0; cases h1; rfl
def K2.add (x y : K2 F c) : K2 F c := ⟨x.a + y.a, x.b + y.b⟩
def K2.neg (x : K2 F c) : K2 F c := ⟨-x.a, -x.b⟩
def K2.sub (x y : K2 F c) : K2 F c := ⟨x.a - y.a, x.b - y.b⟩
/-- (a + b t)(a' + b' t) with t^2 = t + c -/
def K2.mul (x y : K2 F c) : K2 F c := ⟨x.a * y.a + c * (x.b * y.b), x.a * y.b + x.b * y.a + x.b * y.b⟩
def K2.nc (n : Nat) : K2 F c := ⟨NatCast.natCast n, 0⟩
def K2.ic (i : Int) : K2 F c := ⟨IntCast.intCast i, 0⟩
def K2.pw (x : K2 F c) : Nat → K2 F c
  | 0 => K2.nc 1
  | n + 1 => K2.mul (K2.pw x n) x
macro "k2t" : tactic => `(tactic| (apply K2.ext' <;> (try simp only [K2.add, K2.neg, K2.sub, K2.mul, K2.nc, K2.ic]) <;> grind))
theorem K2.add_zero' (x : K2 F c) : K2.add x (K2.nc 0) = x := by k2t
theorem K2.add_comm' (x y : K2 F c) : K2.add x y = K2.add y x := by k2t
theorem K2.add_assoc' (x y z : K2 F c) : K2.add (K2.add x y) z = K2.add x (K2.add y z) := by k2t
theorem K2.mul_assoc' (x y z : K2 F c) : K2.mul (K2.mul x y) z = K2.mul x (K2.mul y z) := by k2t
theorem K2.mul_comm' (x y : K2 F c) : K2.mul x y = K2.mul y x := by k2t
theorem K2.mul_one' (x : K2 F c) : K2.mul x (K2.nc 1) = x := by k2t
theorem K2.one_mul' (x : K2 F c) : K2.mul (K2.nc 1) x = x := by k2t
theorem K2.ldist' (x y z : K2 F c) : K2.mul x (K2.add y z) = K2.add (K2.mul x y) (K2.mul x z) := by k2t
theorem K2.rdist' (x y z : K2 F c) : K2.mul (K2.add x y) z = K2.add (K2.mul x z) (K2.mul y z) := by k2t
theorem K2.zero_mul' (x : K2 F c) : K2.mul (K2.nc 0) x = K2.nc 0 := by k2t
theorem K2.mul_zero' (x : K2 F c) : K2.mul x (K2.nc 0) = K2.nc 0 := by k2t
theorem K2.nc_succ (n : Nat) : (K2.nc (n + 1) : K2 F c) = K2.add (K2.nc n) (K2.nc 1) := by k2t
theorem K2.neg_add' (x : K2 F c) : K2.add (K2.neg x) x = K2.nc 0 := by k2t
theorem K2.sub_eq' (x y : K2 F c) : K2.sub x y = K2.add x (K2.neg y) := by k2t
theorem K2.ic_neg (i : Int) : (K2.ic (-i) : K2 F c) = K2.neg (K2.ic i) := by
  have h := Ring.intCast_neg (α := F) i
  apply K2.ext' <;> simp only [K2.neg, K2.ic] <;> grind
theorem K2.neg_zsmul' (i : Int) (x : K2 F c) : K2.mul (K2.ic (-i)) x = K2.neg (K2.mul (K2.ic i) x) := by
  rw [K2.ic_neg]; k2t
theorem K2.zsmul_nat' (n : Nat) (x : K2 F c) : K2.mul (K2.ic (n : Int)) x = K2.mul (K2.nc n) x := by
  have h := Ring.intCast_natCast (α := F) n
  k2t
theorem K2.ic_ofNat (n : Nat) : (K2.ic (OfNat.ofNat (α := Int) n) : K2 F c) = K2.nc n := by
  have e : (OfNat.ofNat (α := Int) n) = (n : Int) := rfl
  have h := Ring.intCast_natCast (α := F) n
  rw [e]; k2t

instance instK2 : CommRing (K2 F c) where
  add := K2.add
  mul := K2.mul
  neg := K2.neg
  sub := K2.sub
  natCast := ⟨K2.nc⟩
  ofNat := fun n => ⟨K2.nc n⟩
  nsmul := ⟨fun n x => K2.mul (K2.nc n) x⟩
  npow := ⟨K2.pw⟩
  intCast := ⟨K2.ic⟩
  zsmul := ⟨fun i x => K2.mul (K2.ic i) x⟩
  add_zero := K2.add_zero'
  add_comm := K2.add_comm'
  add_assoc := K2.add_assoc'
  mul_assoc := K2.mul_assoc'
  mul_one := K2.mul_one'
  one_mul := K2.one_mul'
  left_distrib := K2.ldist'
  right_distrib := K2.rdist'
  zero_mul := K2.zero_mul'
  mul_zero := K2.mul_zero'
  pow_zero := fun _ => rfl
  pow_succ := fun _ _ => rfl
  ofNat_succ := K2.nc_succ
  ofNat_eq_natCast := fun _ => rfl
  nsmul_eq_natCast_mul := fun _ _ => rfl
  neg_add_cancel := K2.neg_add'
  sub_eq_add_neg := K2.sub_eq'
  neg_zsmul := K2.neg_zsmul'
  zsmul_natCast_eq_nsmul := K2.zsmul_nat'
  intCast_ofNat := K2.ic_ofNat
  intCast_neg := K2.ic_neg
  mul_comm := K2.mul_comm'
end

/-! ## GF(16) = GF(4)[t]/(t^2 + t + w) -/
abbrev GF16 := K2 G4 G4.w
def inv16 (x : GF16) : GF16 := K2.pw x 14
def zp16 (a : GF16) : Int → GF16
  | Int.ofNat n => K2.pw a n
  | Int.negSucc n => inv16 (K2.pw a (n + 1))
theorem inv16_inv16 (x : GF16) : inv16 (inv16 x) = x := by
  obtain ⟨a, b⟩ := x; cases a <;> cases b <;> decide
theorem inv16_one : (K2.nc 1 : GF16) = inv16 (K2.nc 1) := by decide

instance instF16 : Field GF16 where
  inv := inv16
  div := fun a b => K2.mul a (inv16 b)
  zpow := ⟨zp16⟩
  div_eq_mul_inv := fun _ _ => rfl
  zero_ne_one := by decide
  inv_zero := by decide
  mul_inv_cancel := fun {a} h => by
    obtain ⟨a0, a1⟩ := a
    cases a0 <;> cases a1 <;> first | exact absurd rfl h | exact absurd (by decide) h | decide
  zpow_zero := fun _ => rfl
  zpow_succ := fun _ _ => rfl
  zpow_neg := fun a i => by
    cases i with
    | ofNat n =>
      cases n with
      | zero => exact inv16_one
      | succ n => rfl
    | negSucc n => exact (inv16_inv16 _).symm

instance instC16 : IsCharP GF16 2 where
  ofNat_ext_iff := fun {x y} => by
    show (K2.nc x : GF16) = K2.nc y ↔ x % 2 = y % 2
    constructor
    · intro h
      have h0 : G4.natC x = G4.natC y := congrArg K2.a h
      unfold G4.natC at h0
      split at h0 <;> split at h0 <;> first | omega | cases h0
    · intro h
      have h0 : G4.natC x = G4.natC y := by unfold G4.natC; split <;> split <;> first | rfl | omega
      apply K2.ext' <;> first | exact h0 | rfl

/-- c16 = w (as an element of GF(16)) has no cube root in GF(16): 16 cases -/
def c16 : GF16 := ⟨G4.w, G4.z⟩
theorem c16_noncube : ∀ t : GF16, t * t * t ≠ c16 := by
  intro t; obtain ⟨a, b⟩ := t; cases a <;> cases b <;> decide

/-- Theorem K at q = 16 (CPHF(3; 546, 16, 3)) from the generic theorem -/
theorem theoremK_q16 (x1 x2 x3 i1 i2 i3 : K3 GF16 c16) (e1 e2 e3 : Bool)
    (h1 : x1 * i1 = 1) (h2 : x2 * i2 = 1) (h3 : x3 * i3 = 1)
    (d12 : e1 ≠ e2 ∨ indep2 x1 x2) (d13 : e1 ≠ e3 ∨ indep2 x1 x3) (d23 : e2 ≠ e3 ∨ indep2 x2 x3) :
    det x1 x2 x3 ≠ 0 ∨ det (r1 e1 i1) (r1 e2 i2) (r1 e3 i3) ≠ 0 ∨ det (r2 e1 x1) (r2 e2 x2) (r2 e3 x3) ≠ 0 :=
  theoremK c16_noncube x1 x2 x3 i1 i2 i3 e1 e2 e3 h1 h2 h3 d12 d13 d23
/-- GF(16)[b]/(b^3 - c16) = GF(4096) is a field -/
theorem field_q16 (x : K3 GF16 c16) (hx : x ≠ 0) : ∃ y, x * y = 1 := field_of_noncube c16_noncube x hx

/-! ## GF(64) = GF(4)[b]/(b^3 - w) = TKG.K3 G4 w -/
abbrev GF64 := K3 G4 G4.w
def inv64 (x : GF64) : GF64 := K3.pw x 62
def zp64 (a : GF64) : Int → GF64
  | Int.ofNat n => K3.pw a n
  | Int.negSucc n => inv64 (K3.pw a (n + 1))
theorem inv64_inv64 (x : GF64) : inv64 (inv64 x) = x := by
  obtain ⟨a, b, d⟩ := x; cases a <;> cases b <;> cases d <;> decide +kernel
theorem inv64_one : (K3.nc 1 : GF64) = inv64 (K3.nc 1) := by decide +kernel

instance instF64 : Field GF64 where
  inv := inv64
  div := fun a b => K3.mul a (inv64 b)
  zpow := ⟨zp64⟩
  div_eq_mul_inv := fun _ _ => rfl
  zero_ne_one := by decide
  inv_zero := by decide +kernel
  mul_inv_cancel := fun {a} h => by
    obtain ⟨a0, a1, a2⟩ := a
    cases a0 <;> cases a1 <;> cases a2 <;> first | exact absurd rfl h | exact absurd (by decide) h | decide +kernel
  zpow_zero := fun _ => rfl
  zpow_succ := fun _ _ => rfl
  zpow_neg := fun a i => by
    cases i with
    | ofNat n =>
      cases n with
      | zero => exact inv64_one
      | succ n => rfl
    | negSucc n => exact (inv64_inv64 _).symm

instance instC64 : IsCharP GF64 2 where
  ofNat_ext_iff := fun {x y} => by
    show (K3.nc x : GF64) = K3.nc y ↔ x % 2 = y % 2
    constructor
    · intro h
      have h0 : G4.natC x = G4.natC y := congrArg K3.a h
      unfold G4.natC at h0
      split at h0 <;> split at h0 <;> first | omega | cases h0
    · intro h
      have h0 : G4.natC x = G4.natC y := by unfold G4.natC; split <;> split <;> first | rfl | omega
      apply K3.ext' <;> first | exact h0 | rfl

/-- b64 = b has no cube root in GF(64): 64 cases -/
def b64 : GF64 := ⟨G4.z, G4.o, G4.z⟩
theorem b64_noncube : ∀ t : GF64, t * t * t ≠ b64 := by
  intro t; obtain ⟨a, b, d⟩ := t; cases a <;> cases b <;> cases d <;> decide

/-- Theorem K at q = 64 (CPHF(3; 8322, 64, 3)) from the generic theorem -/
theorem theoremK_q64 (x1 x2 x3 i1 i2 i3 : K3 GF64 b64) (e1 e2 e3 : Bool)
    (h1 : x1 * i1 = 1) (h2 : x2 * i2 = 1) (h3 : x3 * i3 = 1)
    (d12 : e1 ≠ e2 ∨ indep2 x1 x2) (d13 : e1 ≠ e3 ∨ indep2 x1 x3) (d23 : e2 ≠ e3 ∨ indep2 x2 x3) :
    det x1 x2 x3 ≠ 0 ∨ det (r1 e1 i1) (r1 e2 i2) (r1 e3 i3) ≠ 0 ∨ det (r2 e1 x1) (r2 e2 x2) (r2 e3 x3) ≠ 0 :=
  theoremK b64_noncube x1 x2 x3 i1 i2 i3 e1 e2 e3 h1 h2 h3 d12 d13 d23
/-- GF(64)[b]/(b^3 - b64) = GF(2^18) is a field -/
theorem field_q64 (x : K3 GF64 b64) (hx : x ≠ 0) : ∃ y, x * y = 1 := field_of_noncube b64_noncube x hx


/-! ## Bool pair checker over a list (kernel-cheap: no indexing), with soundness -/
def allB {α : Type} (p : α → α → Bool) (x : α) : List α → Bool
  | [] => true
  | y :: ys => p x y && allB p x ys
def pairsB {α : Type} (p : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => allB p x xs && pairsB p xs
theorem allB_sound {α : Type} (p : α → α → Bool) (d x : α) :
    ∀ (l : List α), allB p x l = true → ∀ j, j < l.length → p x (l.getD j d) = true
  | [], _, j, hj => by simp at hj
  | y :: ys, h, j, hj => by
    simp only [allB, Bool.and_eq_true] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have := allB_sound p d x ys h.2 j (by simp at hj; omega)
      simpa using this
theorem pairsB_sound {α : Type} (p : α → α → Bool) (d : α) :
    ∀ (l : List α), pairsB p l = true → ∀ i j, i < j → j < l.length → p (l.getD i d) (l.getD j d) = true
  | [], _, i, j, _, hj => by simp at hj
  | x :: xs, h, i, j, hij, hj => by
    simp only [pairsB, Bool.and_eq_true] at h
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        have := allB_sound p d x xs h.1 j (by simp at hj; omega)
        simpa using this
      | succ i =>
        have := pairsB_sound p d xs h.2 i j (by omega) (by simp at hj; omega)
        simpa using this

/-! ## The CPHF consequence -/
section
variable {F : Type} [Field F] [IsCharP F 2] {c : F}
/-- A CPHF(n; k, |F|, 3): an n x k array with entries in F^3 (an element ⟨a0,a1,a2⟩ of K3 F c read as a vector)
such that any three distinct columns have a row whose three entries are linearly independent (det ≠ 0). -/
def IsCPHF3 (n k : Nat) (A : Fin n → Fin k → K3 F c) : Prop :=
  ∀ j1 j2 j3 : Fin k, j1 ≠ j2 → j1 ≠ j3 → j2 ≠ j3 → ∃ r : Fin n, det (A r j1) (A r j2) (A r j3) ≠ 0

/-- column j < N is B_{x_j}, column N + j is E_{x_j} -/
def colE {N : Nat} (j : Fin (2 * N)) : Bool := if j.val < N then false else true
def colI {N : Nat} (j : Fin (2 * N)) : Fin N :=
  if h : j.val < N then ⟨j.val, h⟩ else ⟨j.val - N, by have := j.isLt; omega⟩
theorem col_inj {N : Nat} {j1 j2 : Fin (2 * N)} (he : colE j1 = colE j2) (hi : colI j1 = colI j2) : j1 = j2 := by
  apply Fin.ext
  have hv := congrArg Fin.val hi
  unfold colE at he; unfold colI at hv
  by_cases h1 : j1.val < N <;> by_cases h2 : j2.val < N <;> simp [h1, h2] at he hv <;>
    first | omega | simp_all | (simp_all; omega)

/-- the Theorem K array: rows x, (x⁻¹ | b x⁻¹), (x | b x) -/
def tkArray {N : Nat} (xs is : Fin N → K3 F c) : Fin 3 → Fin (2 * N) → K3 F c
  | ⟨0, _⟩, j => xs (colI j)
  | ⟨1, _⟩, j => r1 (colE j) (is (colI j))
  | _, j => r2 (colE j) (xs (colI j))

theorem indep_of {u v : K3 F c} (h : det u v ⟨1, 0, 0⟩ ≠ 0 ∨ det u v bb ≠ 0 ∨ det u v bsq ≠ 0) : indep2 u v := by
  rcases h with h | h | h
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩


theorem indep2_symm {u v : K3 F c} (h : indep2 u v) : indep2 v u := by
  obtain ⟨w, h⟩ := h
  exact ⟨w, by rw [det_12]; exact h⟩

/-- Bool independence test: one of det(u, v, 1), det(u, v, b), det(u, v, b^2) is nonzero -/
def indepB [DecidableEq F] (u v : K3 F c) : Bool :=
  decide (det u v ⟨1, 0, 0⟩ ≠ 0) || decide (det u v bb ≠ 0) || decide (det u v bsq ≠ 0)
theorem indep_of_B [DecidableEq F] {u v : K3 F c} (h : indepB u v = true) : indep2 u v := by
  unfold indepB at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  first
    | (rcases h with (h | h) | h <;> exact ⟨_, h⟩)
    | (rcases h with h | h | h <;> exact ⟨_, h⟩)

/-- pairwise independence of a whole list of points from one Bool check -/
theorem hd_of_pairsB [DecidableEq F] {N : Nat} (l : List (K3 F c)) (hl : l.length = N)
    (h : pairsB indepB l = true) : ∀ i i' : Fin N, i ≠ i' → indep2 (l.getD i.val 0) (l.getD i'.val 0) := by
  intro i i' hne
  rcases Nat.lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with lt | lt
  · exact indep_of_B (pairsB_sound indepB 0 l h _ _ lt (by have := i'.isLt; omega))
  · exact indep2_symm (indep_of_B (pairsB_sound indepB 0 l h _ _ lt (by have := i.isLt; omega)))

/-- From "some row has det ≠ 0" (TKG.theoremK) to the CPHF: for a non-cube c and N pairwise independent points
x_i with inverses, the 3 x 2N Theorem K array is a CPHF(3; 2N, |F|, 3). With N = q^2+q+1 (all of PG(2,q)) this is
the CPHF(3; 2(q^2+q+1), q, 3). -/
theorem cphf_of_reps (hc : ∀ t : F, t * t * t ≠ c) {N : Nat} (xs is : Fin N → K3 F c)
    (hinv : ∀ i, xs i * is i = 1) (hd : ∀ i i', i ≠ i' → indep2 (xs i) (xs i')) :
    IsCPHF3 3 (2 * N) (tkArray xs is) := by
  intro j1 j2 j3 h12 h13 h23
  have dd : ∀ {j j' : Fin (2 * N)}, j ≠ j' → colE j ≠ colE j' ∨ indep2 (xs (colI j)) (xs (colI j')) := by
    intro j j' h
    by_cases he : colE j = colE j'
    · right; apply hd; intro hi; exact h (col_inj he hi)
    · left; exact he
  rcases theoremK hc _ _ _ _ _ _ (colE j1) (colE j2) (colE j3) (hinv _) (hinv _) (hinv _)
      (dd h12) (dd h13) (dd h23) with h | h | h
  · exact ⟨⟨0, by omega⟩, h⟩
  · exact ⟨⟨1, by omega⟩, h⟩
  · exact ⟨⟨2, by omega⟩, h⟩
end

/-- q = 16 and q = 64: the CPHF follows from any listing of the points with inverses -/
theorem cphf_q16_of_reps {N : Nat} (xs is : Fin N → K3 GF16 c16) (hinv : ∀ i, xs i * is i = 1)
    (hd : ∀ i i', i ≠ i' → indep2 (xs i) (xs i')) : IsCPHF3 3 (2 * N) (tkArray xs is) :=
  cphf_of_reps c16_noncube xs is hinv hd
theorem cphf_q64_of_reps {N : Nat} (xs is : Fin N → K3 GF64 b64) (hinv : ∀ i, xs i * is i = 1)
    (hd : ∀ i i', i ≠ i' → indep2 (xs i) (xs i')) : IsCPHF3 3 (2 * N) (tkArray xs is) :=
  cphf_of_reps b64_noncube xs is hinv hd

/-! ## q = 4: the explicit CPHF(3; 42, 4, 3). Points of PG(2,4) = GF(64)*/GF(4)*: x_k = g^k, k < 21, g = 1 + b^2 -/
def xsL : List GF64 := [⟨G4.o, G4.z, G4.z⟩, ⟨G4.o, G4.z, G4.o⟩, ⟨G4.o, G4.w, G4.z⟩, ⟨G4.w, G4.w, G4.o⟩, ⟨G4.o, G4.z, G4.v⟩, ⟨G4.o, G4.o, G4.w⟩, ⟨G4.v, G4.w, G4.v⟩, ⟨G4.z, G4.v, G4.z⟩, ⟨G4.o, G4.v, G4.z⟩, ⟨G4.z, G4.v, G4.o⟩, ⟨G4.o, G4.o, G4.o⟩, ⟨G4.v, G4.v, G4.z⟩, ⟨G4.w, G4.v, G4.v⟩, ⟨G4.v, G4.w, G4.o⟩, ⟨G4.z, G4.z, G4.w⟩, ⟨G4.z, G4.v, G4.w⟩, ⟨G4.o, G4.z, G4.w⟩, ⟨G4.o, G4.v, G4.v⟩, ⟨G4.z, G4.w, G4.w⟩, ⟨G4.v, G4.o, G4.w⟩, ⟨G4.o, G4.w, G4.o⟩]
def isL : List GF64 := [⟨G4.o, G4.z, G4.z⟩, ⟨G4.v, G4.o, G4.v⟩, ⟨G4.w, G4.v, G4.o⟩, ⟨G4.z, G4.o, G4.o⟩, ⟨G4.v, G4.w, G4.w⟩, ⟨G4.v, G4.z, G4.o⟩, ⟨G4.z, G4.w, G4.o⟩, ⟨G4.z, G4.z, G4.o⟩, ⟨G4.w, G4.o, G4.v⟩, ⟨G4.o, G4.w, G4.w⟩, ⟨G4.w, G4.w, G4.z⟩, ⟨G4.v, G4.v, G4.v⟩, ⟨G4.z, G4.w, G4.v⟩, ⟨G4.v, G4.w, G4.z⟩, ⟨G4.z, G4.w, G4.z⟩, ⟨G4.w, G4.o, G4.w⟩, ⟨G4.v, G4.v, G4.o⟩, ⟨G4.v, G4.z, G4.w⟩, ⟨G4.o, G4.o, G4.v⟩, ⟨G4.v, G4.o, G4.z⟩, ⟨G4.v, G4.z, G4.v⟩]
def xsBad : List GF64 := [⟨G4.o, G4.z, G4.z⟩, ⟨G4.o, G4.z, G4.o⟩, ⟨G4.o, G4.w, G4.z⟩, ⟨G4.w, G4.w, G4.o⟩, ⟨G4.o, G4.z, G4.v⟩, ⟨G4.o, G4.o, G4.w⟩, ⟨G4.v, G4.w, G4.v⟩, ⟨G4.z, G4.v, G4.z⟩, ⟨G4.o, G4.v, G4.z⟩, ⟨G4.z, G4.v, G4.o⟩, ⟨G4.o, G4.o, G4.o⟩, ⟨G4.v, G4.v, G4.z⟩, ⟨G4.w, G4.v, G4.v⟩, ⟨G4.v, G4.w, G4.o⟩, ⟨G4.z, G4.z, G4.w⟩, ⟨G4.z, G4.v, G4.w⟩, ⟨G4.o, G4.z, G4.w⟩, ⟨G4.o, G4.v, G4.v⟩, ⟨G4.z, G4.w, G4.w⟩, ⟨G4.v, G4.o, G4.w⟩, ⟨G4.v, G4.v, G4.w⟩]
def isBad : List GF64 := [⟨G4.o, G4.z, G4.z⟩, ⟨G4.v, G4.o, G4.v⟩, ⟨G4.w, G4.v, G4.o⟩, ⟨G4.z, G4.o, G4.o⟩, ⟨G4.v, G4.w, G4.w⟩, ⟨G4.v, G4.z, G4.o⟩, ⟨G4.z, G4.w, G4.o⟩, ⟨G4.z, G4.z, G4.o⟩, ⟨G4.w, G4.o, G4.v⟩, ⟨G4.o, G4.w, G4.w⟩, ⟨G4.w, G4.w, G4.z⟩, ⟨G4.v, G4.v, G4.v⟩, ⟨G4.z, G4.w, G4.v⟩, ⟨G4.v, G4.w, G4.z⟩, ⟨G4.z, G4.w, G4.z⟩, ⟨G4.w, G4.o, G4.w⟩, ⟨G4.v, G4.v, G4.o⟩, ⟨G4.v, G4.z, G4.w⟩, ⟨G4.o, G4.o, G4.v⟩, ⟨G4.v, G4.o, G4.z⟩, ⟨G4.z, G4.v, G4.v⟩]
def xs4 (i : Fin 21) : GF64 := xsBad.getD i.val 0
def is4 (i : Fin 21) : GF64 := isBad.getD i.val 0
theorem hinv4 : ∀ i : Fin 21, xs4 i * is4 i = 1 := by decide +kernel
theorem hdec4 : ∀ i j : Fin 21, i ≠ j →
    det (xs4 i) (xs4 j) (⟨1, 0, 0⟩ : GF64) ≠ 0 ∨ det (xs4 i) (xs4 j) (bb : GF64) ≠ 0 ∨
      det (xs4 i) (xs4 j) (bsq : GF64) ≠ 0 := by decide +kernel
/-- the 3 x 42 array over GF(4) is a CPHF(3; 42, 4, 3) -/
theorem cphf_q4 : IsCPHF3 3 42 (tkArray xs4 is4) :=
  cphf_of_reps TKG4.w_noncube xs4 is4 hinv4 (fun i j h => indep_of (hdec4 i j h))
end TKGF
#print axioms TKGF.theoremK_q16
#print axioms TKGF.field_q16
#print axioms TKGF.theoremK_q64
#print axioms TKGF.field_q64
#print axioms TKGF.cphf_of_reps
#print axioms TKGF.cphf_q4
