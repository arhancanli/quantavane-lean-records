import Mathlib
import C6Hom

/-! C6Main (D2 step 42, 12 Dec 2026; hand-written): step 5 of PLAN.md. D(C_6^13) >= 67:
a 66-term sequence over C_6^13 with no nonempty zero-sum subsequence. Assembly: V (C6V, 20 terms over H_{3,5}) and
T.h (C6T, 25 terms over C_6^5) glued along V 14 / Th 0 by phi1 (C6Hom.ker1) into 19 + 24 = 43 terms over H_{8,9};
that family glued along phi1 (V 17, 0) / Th 0 by phi2 (C6Hom.ker2) into 42 + 24 = 66 terms over H_{13,13} =
C_2^13 x C_3^13; then the CRT map H_{13,13} -> C_6^13 (trivial kernel) and a reindexing to Fin 66. -/

open Finset

namespace C6Main
open C6Glue

theorem zsf_comp {ι ι' G : Type*} [AddCommGroup G] {s : ι → G} (hs : ZSF s) {e : ι' → ι}
    (he : Function.Injective e) : ZSF (s ∘ e) := by
  intro I hI hz
  refine hs (I.map ⟨e, he⟩) hI.map ?_
  rw [sum_map]
  simpa [Function.comp] using hz

theorem zsf_hom {ι G K : Type*} [AddCommGroup G] [AddCommGroup K] {s : ι → G} (hs : ZSF s) (φ : G →+ K)
    (hφ : ∀ x, φ x = 0 → x = 0) : ZSF (fun i => φ (s i)) := by
  intro I hI hz
  exact hs I hI (hφ _ (by rw [map_sum]; exact hz))

/-- Option of the complement of a point, sent back with none ↦ the point. -/
def eo {ι : Type*} (a : ι) : Option {i : ι // i ≠ a} → ι := fun o => o.elim a Subtype.val

theorem eo_inj {ι : Type*} (a : ι) : Function.Injective (eo a) := by
  intro x y h
  rcases x with _ | ⟨x, hx⟩ <;> rcases y with _ | ⟨y, hy⟩
  · rfl
  · exact absurd h.symm hy
  · exact absurd h hx
  · exact congrArg some (Subtype.ext h)

/-- first gluing: V along V 14, T.h along Th 0. -/
def s1 : Option {i : Fin 20 // i ≠ 14} → C6V.G := C6V.V ∘ eo 14
def s2 : Option {j : Fin 25 // j ≠ 0} → (Fin 5 → ZMod 6) := C6T.Th ∘ eo 0
theorem z1 : ZSF s1 := zsf_comp C6V.V_zsf (eo_inj 14)
theorem z2 : ZSF s2 := zsf_comp C6T.Th_zsf (eo_inj 0)

abbrev X1 := {i : Fin 20 // i ≠ 14} ⊕ {j : Fin 25 // j ≠ 0}
def F1 : X1 → (Fin 8 → ZMod 2) × (Fin 9 → ZMod 3) :=
  Sum.elim (fun i => C6Hom.phi1 (s1 (some i), 0)) (fun i => C6Hom.phi1 (0, s2 (some i)))
theorem F1_zsf : ZSF F1 :=
  glue s1 s2 z1 z2 C6V.ha_order3 C6T.h_ne C6Hom.phi1 C6Hom.ker1

/-- second gluing: the 43-term family along F1 b0 = phi1 (V 17, 0), T.h along Th 0. -/
def b0 : X1 := Sum.inl ⟨17, by decide⟩
def s1' : Option {x : X1 // x ≠ b0} → (Fin 8 → ZMod 2) × (Fin 9 → ZMod 3) := F1 ∘ eo b0
theorem z1' : ZSF s1' := zsf_comp F1_zsf (eo_inj b0)
theorem h3' : 3 • s1' none = 0 := by
  show 3 • C6Hom.phi1 (C6V.V 17, 0) = 0
  first
    | (rw [C6Hom.hb_img]; decide)
    | (rw [← map_nsmul, Prod.smul_mk, C6V.hb_order3, smul_zero]; exact map_zero _)

abbrev Idx := {x : X1 // x ≠ b0} ⊕ {j : Fin 25 // j ≠ 0}
def F2 : Idx → (Fin 13 → ZMod 2) × (Fin 13 → ZMod 3) :=
  Sum.elim (fun i => C6Hom.phi2 (s1' (some i), 0)) (fun i => C6Hom.phi2 (0, s2 (some i)))
theorem F2_zsf : ZSF F2 :=
  glue s1' s2 z1' z2 h3' C6T.h_ne C6Hom.phi2 C6Hom.ker2

/-- CRT on one coordinate: (b, t) ↦ 3 b + 4 t in ZMod 6. -/
def c1 (p : ZMod 2 × ZMod 3) : ZMod 6 := 3 * (p.1.val : ZMod 6) + 4 * (p.2.val : ZMod 6)
theorem c1_add : ∀ p q : ZMod 2 × ZMod 3, c1 (p + q) = c1 p + c1 q := by decide
theorem c1_ker : ∀ p : ZMod 2 × ZMod 3, c1 p = 0 → p = 0 := by decide

def crt : (Fin 13 → ZMod 2) × (Fin 13 → ZMod 3) →+ (Fin 13 → ZMod 6) :=
  AddMonoidHom.mk' (fun x i => c1 (x.1 i, x.2 i))
    (fun x y => by funext i; simpa using c1_add (x.1 i, x.2 i) (y.1 i, y.2 i))

theorem crt_ker : ∀ x, crt x = 0 → x = 0 := by
  intro x hx
  have h : ∀ i, (x.1 i, x.2 i) = 0 := fun i => c1_ker (x.1 i, x.2 i) (by simpa [crt] using congrFun hx i)
  ext i
  · simpa using congrArg Prod.fst (h i)
  · simpa using congrArg Prod.snd (h i)

theorem F3_zsf : ZSF (fun i => crt (F2 i)) := zsf_hom F2_zsf crt crt_ker

theorem card_idx : Fintype.card Idx = 66 := by first | decide | rfl | simp

/-- D(C_6^13) ≥ 67: 66 terms of C_6^13, no nonempty zero-sum subfamily. -/
theorem d_C6_13 : ∃ s : Fin 66 → (Fin 13 → ZMod 6), ZSF s :=
  ⟨(fun i => crt (F2 i)) ∘ (Fintype.equivFinOfCardEq card_idx).symm,
    zsf_comp F3_zsf (Fintype.equivFinOfCardEq card_idx).symm.injective⟩

end C6Main

#print axioms C6Main.d_C6_13
