/- Theorem K instantiated at q = 4 from the generic proof TKGen (no per-q pair checks):
   GF(4) as a Lean.Grind.Field of characteristic 2, c = w a non-cube. -/
import TKGen
namespace TKG4
open Lean.Grind

inductive G4 | z | o | w | v
  deriving DecidableEq

namespace G4
def add : G4 → G4 → G4
  | z, a => a
  | a, z => a
  | o, o => z | o, w => v | o, v => w
  | w, o => v | w, w => z | w, v => o
  | v, o => w | v, w => o | v, v => z
def mul : G4 → G4 → G4
  | z, _ => z
  | _, z => z
  | o, a => a
  | a, o => a
  | w, w => v | w, v => o | v, w => o | v, v => w
def inv : G4 → G4
  | z => z | o => o | w => v | v => w
def natC (n : Nat) : G4 := if n % 2 = 0 then z else o
def intC (i : Int) : G4 := if i % 2 = 0 then z else o
def pw (a : G4) : Nat → G4
  | 0 => o
  | n + 1 => mul (pw a n) a
def zp (a : G4) : Int → G4
  | Int.ofNat n => pw a n
  | Int.negSucc n => inv (pw a (n + 1))
theorem intC_neg (i : Int) : intC (-i) = intC i := by
  unfold intC; split <;> split <;> first | rfl | omega
theorem intC_nat (n : Nat) : intC (n : Int) = natC n := by
  unfold intC natC; split <;> split <;> first | rfl | omega
theorem natC_succ (n : Nat) : natC (n + 1) = add (natC n) o := by
  unfold natC; split <;> split <;> first | rfl | omega
theorem inv_inv (a : G4) : inv (inv a) = a := by cases a <;> rfl
end G4
open G4

instance instCR4 : CommRing G4 where
  add := G4.add
  mul := G4.mul
  neg := id
  sub := G4.add
  natCast := ⟨natC⟩
  ofNat := fun n => ⟨natC n⟩
  nsmul := ⟨fun n a => G4.mul (natC n) a⟩
  npow := ⟨pw⟩
  intCast := ⟨intC⟩
  zsmul := ⟨fun i a => G4.mul (intC i) a⟩
  add_zero := fun a => by cases a <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  mul_one := fun a => by cases a <;> rfl
  one_mul := fun a => by cases a <;> rfl
  left_distrib := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  right_distrib := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  zero_mul := fun a => by cases a <;> rfl
  mul_zero := fun a => by cases a <;> rfl
  pow_zero := fun _ => rfl
  pow_succ := fun _ _ => rfl
  ofNat_succ := natC_succ
  ofNat_eq_natCast := fun _ => rfl
  nsmul_eq_natCast_mul := fun _ _ => rfl
  neg_add_cancel := fun a => by cases a <;> rfl
  sub_eq_add_neg := fun _ _ => rfl
  neg_zsmul := fun i a => by
    show G4.mul (intC (-i)) a = G4.mul (intC i) a
    rw [intC_neg]
  zsmul_natCast_eq_nsmul := fun n a => by
    show G4.mul (intC (n : Int)) a = G4.mul (natC n) a
    rw [intC_nat]
  intCast_ofNat := fun n => intC_nat n
  intCast_neg := intC_neg
  mul_comm := fun a b => by cases a <;> cases b <;> rfl

instance instF4 : Field G4 where
  inv := G4.inv
  div := fun a b => G4.mul a (G4.inv b)
  zpow := ⟨zp⟩
  div_eq_mul_inv := fun _ _ => rfl
  zero_ne_one := by decide
  inv_zero := rfl
  mul_inv_cancel := fun {a} h => by cases a <;> first | rfl | exact absurd rfl h
  zpow_zero := fun _ => rfl
  zpow_succ := fun _ _ => rfl
  zpow_neg := fun a i => by
    cases i with
    | ofNat n =>
      cases n with
      | zero => show pw a 0 = G4.inv (pw a 0); rfl
      | succ n => rfl
    | negSucc n => exact (G4.inv_inv _).symm

instance instC4 : IsCharP G4 2 where
  ofNat_ext_iff := fun {x y} => by
    show natC x = natC y ↔ x % 2 = y % 2
    unfold natC
    constructor
    · intro h; split at h <;> split at h <;> first | omega | cases h
    · intro h; split <;> split <;> first | rfl | omega

theorem w_noncube : ∀ t : G4, t * t * t ≠ G4.w := by intro t; cases t <;> decide

/-- Theorem K at q = 4 (CPHF(3; 42, 4, 3)) as a corollary of the generic theorem -/
theorem theoremK_q4 (x1 x2 x3 i1 i2 i3 : TKG.K3 G4 G4.w) (e1 e2 e3 : Bool)
    (h1 : x1 * i1 = 1) (h2 : x2 * i2 = 1) (h3 : x3 * i3 = 1)
    (d12 : e1 ≠ e2 ∨ TKG.indep2 x1 x2) (d13 : e1 ≠ e3 ∨ TKG.indep2 x1 x3)
    (d23 : e2 ≠ e3 ∨ TKG.indep2 x2 x3) :
    TKG.det x1 x2 x3 ≠ 0 ∨ TKG.det (TKG.r1 e1 i1) (TKG.r1 e2 i2) (TKG.r1 e3 i3) ≠ 0 ∨
      TKG.det (TKG.r2 e1 x1) (TKG.r2 e2 x2) (TKG.r2 e3 x3) ≠ 0 :=
  TKG.theoremK w_noncube x1 x2 x3 i1 i2 i3 e1 e2 e3 h1 h2 h3 d12 d13 d23
/-- every nonzero element of GF(4)[b]/(b^3 - w) = GF(64) is invertible -/
theorem field_q4 (x : TKG.K3 G4 G4.w) (hx : x ≠ 0) : ∃ y, x * y = 1 := TKG.field_of_noncube w_noncube x hx
end TKG4
#print axioms TKG4.theoremK_q4
#print axioms TKG4.field_q4
