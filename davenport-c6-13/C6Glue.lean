import Mathlib

/-! C6Glue (D2 step 33, 12 Dec 2026; hand-written): first piece of the Lean proof of D(C_6^13) >= 67.
`ZSF s`: the family s (indexed by a finite type) has no nonempty zero-sum subfamily.
GLUING LEMMA (davenport-c6 NOTES step 1; refereed 19 Nov): S1 over G1 and S2 over G2 zero-sumfree with distinguished terms
h1 = s1 none, h2 = s2 none, 3 h1 = 0, h2 ≠ 0, and phi : G1 × G2 →+ K whose kernel lies in {j (h1, -h2) : j < 3}. Then the
glued family (phi (s1 (some i), 0))_i ⊔ (phi (0, s2 (some i)))_i is zero-sumfree (`glue`).
(j = 2 is impossible: h1 + 2 h1 = 0 is a zero sum of S1; j = 1 needs R2 empty, then h2 = 0; j = 0 is a zero sum of S1 or S2.) -/

open Finset

namespace C6Glue

/-- no nonempty zero-sum subfamily. -/
def ZSF {ι G : Type*} [AddCommGroup G] (s : ι → G) : Prop :=
  ∀ I : Finset ι, I.Nonempty → ∑ i ∈ I, s i ≠ 0

variable {ι1 ι2 G1 G2 K : Type*} [DecidableEq ι1] [DecidableEq ι2] [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup K]

lemma sum_some (s : Option ι1 → G1) (I : Finset ι1) :
    ∑ i ∈ I.map Function.Embedding.some, s i = ∑ i ∈ I, s (some i) := by
  rw [sum_map]; rfl

lemma sum_ins (s : Option ι1 → G1) (I : Finset ι1) :
    ∑ i ∈ insert none (I.map Function.Embedding.some), s i = s none + ∑ i ∈ I, s (some i) := by
  rw [sum_insert (by simp), sum_some]

/-- the gluing lemma, in two-block form. -/
theorem glue_core (s1 : Option ι1 → G1) (s2 : Option ι2 → G2) (z1 : ZSF s1) (z2 : ZSF s2)
    (h3 : 3 • s1 none = 0) (hn2 : s2 none ≠ 0) (φ : G1 × G2 →+ K)
    (hker : ∀ x, φ x = 0 → ∃ j : ℕ, j < 3 ∧ x = j • (s1 none, -s2 none))
    (I1 : Finset ι1) (I2 : Finset ι2) (hne : I1.Nonempty ∨ I2.Nonempty) :
    φ (∑ i ∈ I1, s1 (some i), ∑ i ∈ I2, s2 (some i)) ≠ 0 := by
  intro h0
  obtain ⟨j, hj, hx⟩ := hker _ h0
  have e1 : ∑ i ∈ I1, s1 (some i) = j • s1 none := by
    have := congrArg Prod.fst hx; simpa using this
  have e2 : ∑ i ∈ I2, s2 (some i) = -(j • s2 none) := by
    have := congrArg Prod.snd hx; simpa using this
  interval_cases j
  · simp only [zero_nsmul, neg_zero] at e1 e2
    rcases hne with hne | hne
    · exact z1 (I1.map Function.Embedding.some) hne.map (by rw [sum_some, e1])
    · exact z2 (I2.map Function.Embedding.some) hne.map (by rw [sum_some, e2])
  · simp only [one_nsmul] at e2
    by_cases hI2 : I2.Nonempty
    · exact z2 _ (insert_nonempty _ _) (by rw [sum_ins, e2, add_neg_cancel])
    · rw [not_nonempty_iff_eq_empty] at hI2
      rw [hI2, sum_empty, eq_comm, neg_eq_zero] at e2
      exact hn2 e2
  · refine z1 _ (insert_nonempty none (I1.map Function.Embedding.some)) ?_
    rw [sum_ins, e1, ← h3]
    abel

/-- the gluing lemma for the glued family indexed by ι1 ⊕ ι2. -/
theorem glue (s1 : Option ι1 → G1) (s2 : Option ι2 → G2) (z1 : ZSF s1) (z2 : ZSF s2)
    (h3 : 3 • s1 none = 0) (hn2 : s2 none ≠ 0) (φ : G1 × G2 →+ K)
    (hker : ∀ x, φ x = 0 → ∃ j : ℕ, j < 3 ∧ x = j • (s1 none, -s2 none)) :
    ZSF (Sum.elim (fun i => φ (s1 (some i), 0)) (fun i => φ (0, s2 (some i)))) := by
  intro I hI
  have hsplit : ∑ i ∈ I, Sum.elim (fun i => φ (s1 (some i), 0)) (fun i => φ (0, s2 (some i))) i
      = φ (∑ i ∈ I.toLeft, s1 (some i), ∑ i ∈ I.toRight, s2 (some i)) := by
    conv_lhs => rw [← toLeft_disjSum_toRight (u := I)]
    rw [sum_disjSum]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← map_sum, ← map_sum, ← map_add]
    congr 1
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [hsplit]
  apply glue_core s1 s2 z1 z2 h3 hn2 φ hker
  by_contra hc
  simp only [not_or, not_nonempty_iff_eq_empty] at hc
  apply hI.ne_empty
  have hu := toLeft_disjSum_toRight (u := I)
  rw [hc.1, hc.2] at hu
  exact hu.symm.trans (by simp)

end C6Glue

#print axioms C6Glue.glue_core
#print axioms C6Glue.glue
