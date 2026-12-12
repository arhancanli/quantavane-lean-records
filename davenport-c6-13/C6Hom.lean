import Mathlib
import C6V
import C6T

/-! C6Hom (D2 step 41, 12 Dec 2026; hand-written): step 4 of PLAN.md. The two gluing maps of the D(C_6^13) >= 67
construction as explicit coordinate homomorphisms, and their kernels (coordinate algebra over F_3, no enumeration).
`phi a b t1 t2 u` : (C_2^a × C_3^(b+1)) × C_6^5 →+ C_2^(a+5) × C_3^(b+5):
  2-part = (x1, y mod 2); 3-part: c = u * x2_0, then (x2_i - c t1_i)_{i ≥ 1} followed by (y_i mod 3 + c t2_i)_i.
`phi_ker`: if u t1_0 = 1, h ∈ C_6^5 has zero 2-part and t2 = h mod 3, then phi x = 0 forces x = j • ((0, t1), -h), j < 3.
Instances: phi1 glues V (C6V, along ha = V 14) with T.h (C6T, along h = Th 0) into C_2^8 × C_3^9 (`ker1`);
phi2 glues that with a second T.h along phi1 (hb, 0) (hb = V 17) into C_2^13 × C_3^13 (`ker2`).
These are exactly the `hker` hypotheses of C6Glue.glue. -/

namespace C6Hom

def r2 : ZMod 6 →+ ZMod 2 := (ZMod.castHom (show 2 ∣ 6 by decide) (ZMod 2)).toAddMonoidHom
def r3 : ZMod 6 →+ ZMod 3 := (ZMod.castHom (show 3 ∣ 6 by decide) (ZMod 3)).toAddMonoidHom

/-- CRT on one coordinate: an element of C_6 is fixed by its residues mod 2 and mod 3. -/
theorem eq6 : ∀ z w : ZMod 6, r2 z = r2 w → r3 z = r3 w → z = w := by decide +kernel

def phi (a b : ℕ) (t1 : Fin (b + 1) → ZMod 3) (t2 : Fin 5 → ZMod 3) (u : ZMod 3) :
    ((Fin a → ZMod 2) × (Fin (b + 1) → ZMod 3)) × (Fin 5 → ZMod 6) →+
      (Fin (a + 5) → ZMod 2) × (Fin (b + 5) → ZMod 3) :=
  AddMonoidHom.mk' (fun p => (Fin.append p.1.1 (fun i => r2 (p.2 i)),
      Fin.append (fun i => p.1.2 i.succ - (u * p.1.2 0) * t1 i.succ) (fun i => r3 (p.2 i) + (u * p.1.2 0) * t2 i)))
    (fun x y => by
      refine Prod.ext ?_ ?_
      · funext i
        cases i using Fin.addCases <;> simp [Fin.append_left, Fin.append_right, map_add]
      · funext i
        cases i using Fin.addCases <;> simp [Fin.append_left, Fin.append_right, map_add] <;> ring)

theorem phi_ker (a b : ℕ) (t1 : Fin (b + 1) → ZMod 3) (h : Fin 5 → ZMod 6) (u : ZMod 3) (hu : u * t1 0 = 1)
    (hh2 : ∀ i, r2 (h i) = 0) (x : ((Fin a → ZMod 2) × (Fin (b + 1) → ZMod 3)) × (Fin 5 → ZMod 6))
    (hx : phi a b t1 (fun i => r3 (h i)) u x = 0) :
    ∃ j : ℕ, j < 3 ∧ x = j • (((0 : Fin a → ZMod 2), t1), -h) := by
  obtain ⟨⟨x1, x2⟩, y⟩ := x
  have hA : Fin.append x1 (fun i => r2 (y i)) = 0 := congrArg Prod.fst hx
  have hB : Fin.append (fun i => x2 i.succ - (u * x2 0) * t1 i.succ)
      (fun i => r3 (y i) + (u * x2 0) * r3 (h i)) = 0 := congrArg Prod.snd hx
  have hc : (((u * x2 0).val : ℕ) : ZMod 3) = u * x2 0 := ZMod.natCast_zmod_val _
  have e1 : x1 = 0 := by
    funext i; have := congrFun hA (Fin.castAdd 5 i); simpa using this
  have e2 : ∀ i, r2 (y i) = 0 := fun i => by
    have := congrFun hA (Fin.natAdd a i); simpa using this
  have e3 : ∀ i : Fin b, x2 i.succ - (u * x2 0) * t1 i.succ = 0 := fun i => by
    have := congrFun hB (Fin.castAdd 5 i); simpa using this
  have e4 : ∀ i, r3 (y i) + (u * x2 0) * r3 (h i) = 0 := fun i => by
    have := congrFun hB (Fin.natAdd b i); simpa using this
  have g1 : ∀ i, x2 i = (u * x2 0) * t1 i := fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · linear_combination (-(x2 0)) * hu
    · linear_combination e3 i
  have g2 : ∀ i, y i = -(((u * x2 0).val) • h i) := fun i => by
    apply eq6
    · rw [e2 i, map_neg, map_nsmul, hh2 i, smul_zero, neg_zero]
    · rw [map_neg, map_nsmul, nsmul_eq_mul, hc]
      linear_combination e4 i
  refine ⟨(u * x2 0).val, ZMod.val_lt _, ?_⟩
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · show x1 = (u * x2 0).val • (0 : Fin a → ZMod 2)
    rw [smul_zero, e1]
  · show x2 = (u * x2 0).val • t1
    funext i
    show x2 i = (u * x2 0).val • t1 i
    rw [nsmul_eq_mul, hc]; exact g1 i
  · show y = (u * x2 0).val • -h
    funext i
    show y i = (u * x2 0).val • -(h i)
    rw [smul_neg]; exact g2 i

def ta : Fin 5 → ZMod 3 := ![2, 0, 1, 0, 2]
def tb : Fin 9 → ZMod 3 := ![1, 2, 1, 1, 0, 0, 1, 0, 2]
def hT : Fin 5 → ZMod 6 := ![0, 0, 2, 0, 4]

/-- first gluing map: H_{3,5} × C_6^5 → H_{8,9}. -/
abbrev phi1 := phi 3 4 ta (fun i => r3 (hT i)) 2
/-- second gluing map: H_{8,9} × C_6^5 → H_{13,13}. -/
abbrev phi2 := phi 8 8 tb (fun i => r3 (hT i)) 1

theorem ha_eq : C6V.V 14 = ((0 : Fin 3 → ZMod 2), ta) := by decide +kernel
theorem h_eq : C6T.Th 0 = hT := by decide +kernel
theorem hb_img : phi1 (C6V.V 17, 0) = ((0 : Fin 8 → ZMod 2), tb) := by decide +kernel

theorem ker1 : ∀ x, phi1 x = 0 → ∃ j : ℕ, j < 3 ∧ x = j • (C6V.V 14, -C6T.Th 0) := by
  intro x hx
  rw [ha_eq, h_eq]
  exact phi_ker 3 4 ta hT 2 (by decide +kernel) (by decide +kernel) x hx

theorem ker2 : ∀ x, phi2 x = 0 → ∃ j : ℕ, j < 3 ∧ x = j • (phi1 (C6V.V 17, 0), -C6T.Th 0) := by
  intro x hx
  rw [hb_img, h_eq]
  exact phi_ker 8 8 tb hT 1 (by decide +kernel) (by decide +kernel) x hx

end C6Hom

#print axioms C6Hom.phi_ker
#print axioms C6Hom.ker1
#print axioms C6Hom.ker2
