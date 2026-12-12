import C6Main

/-! C6Main_red2 (D2 step 44, 12 Dec 2026; hand-written): STRONG red for C6Main.
ONE term of the 66-term family is changed: the generator V 3 is replaced by -(V 0), i.e. V' = V except V' 3 = -V 0
(`same_off3`). The file then runs exactly the C6Main chain on V' (glue along V' 14 = V 14, then along
phi1 (V' 17, 0) = phi1 (V 17, 0), CRT, reindex to Fin 66) and claims that the resulting 66-term family over C_6^13 is
zero-sum free (`d_red`). That is false: `witness_V` (V' 0 + V' 3 = 0) and `witness_66` (the images of V' 0 and V' 3 in the
66-term family sum to 0 in C_6^13) are true and elaborate. The claim must fail at the one decision step that finds the
zero sum: the subset-sum DP check `V'_check` (at k = 3 the reachable code enc (V 0) plus enc (-V 0) gives 0, okStep = false).
Expected: rc = 1, exactly one error, at `V'_check`; `d_red` then depends on sorryAx. -/

open Finset C6Glue C6Main

namespace C6MainRed2

/-- V with ONE generator changed: V' 3 = -(V 0). -/
def V' : Fin 20 → C6V.G := fun i => if i = 3 then -C6V.V 0 else C6V.V i

theorem same_off3 (i : Fin 20) (h : i ≠ 3) : V' i = C6V.V i := by simp [V', h]

/-- the zero sum inside V' (true). -/
theorem witness_V : V' 0 + V' 3 = 0 := by decide

def sN' (j : ℕ) : C6V.G := if h : j < 20 then V' ⟨j, h⟩ else 0

/-- THE DECISION STEP: the kernel-checked subset-sum DP on V'. False, so this must fail. -/
theorem V'_check : C6V.go sN' 20 0 (C6V.Aseq sN' 0) = true := by decide +kernel

theorem V'_zsf : ZSF V' := by
  intro I hne hz
  refine C6V.zsf_of_check sN' 20 V'_check (I.map Fin.valEmbedding) ?_ (hne.map) ?_
  · intro x hx
    rw [mem_map] at hx
    obtain ⟨a, _, rfl⟩ := hx
    exact mem_range.2 a.2
  · rw [sum_map, ← hz]
    exact sum_congr rfl (fun a _ => by simp [sN', a.2])

theorem v14 : V' 14 = C6V.V 14 := same_off3 14 (by decide)
theorem v17 : V' 17 = C6V.V 17 := same_off3 17 (by decide)

/-- first gluing, on V'. -/
def u1 : Option {i : Fin 20 // i ≠ 14} → C6V.G := V' ∘ eo 14
theorem zu1 : ZSF u1 := zsf_comp V'_zsf (eo_inj 14)
theorem hu3 : 3 • u1 none = 0 := by
  show 3 • V' 14 = 0
  rw [v14]; exact C6V.ha_order3
theorem keru1 : ∀ x, C6Hom.phi1 x = 0 → ∃ j : ℕ, j < 3 ∧ x = j • (u1 none, -C6Main.s2 none) := by
  show ∀ x, C6Hom.phi1 x = 0 → ∃ j : ℕ, j < 3 ∧ x = j • (V' 14, -C6T.Th 0)
  rw [v14]; exact C6Hom.ker1

def G1 : X1 → (Fin 8 → ZMod 2) × (Fin 9 → ZMod 3) :=
  Sum.elim (fun i => C6Hom.phi1 (u1 (some i), 0)) (fun i => C6Hom.phi1 (0, C6Main.s2 (some i)))
theorem G1_zsf : ZSF G1 := glue u1 C6Main.s2 zu1 C6Main.z2 hu3 C6T.h_ne C6Hom.phi1 keru1

/-- second gluing, along G1 b0 = phi1 (V' 17, 0) = phi1 (V 17, 0). -/
def t1 : Option {x : X1 // x ≠ b0} → (Fin 8 → ZMod 2) × (Fin 9 → ZMod 3) := G1 ∘ eo b0
theorem zt1 : ZSF t1 := zsf_comp G1_zsf (eo_inj b0)
theorem t1_none : t1 none = C6Hom.phi1 (C6V.V 17, 0) := by
  show C6Hom.phi1 (V' 17, 0) = _
  rw [v17]
theorem ht3 : 3 • t1 none = 0 := by
  rw [t1_none]
  first
    | (rw [C6Hom.hb_img]; decide)
    | (rw [← map_nsmul, Prod.smul_mk, C6V.hb_order3, smul_zero]; exact map_zero _)
theorem kert1 : ∀ x, C6Hom.phi2 x = 0 → ∃ j : ℕ, j < 3 ∧ x = j • (t1 none, -C6Main.s2 none) := by
  rw [t1_none]; exact C6Hom.ker2

def H2 : Idx → (Fin 13 → ZMod 2) × (Fin 13 → ZMod 3) :=
  Sum.elim (fun i => C6Hom.phi2 (t1 (some i), 0)) (fun i => C6Hom.phi2 (0, C6Main.s2 (some i)))
theorem H2_zsf : ZSF H2 := glue t1 C6Main.s2 zt1 C6Main.z2 ht3 C6T.h_ne C6Hom.phi2 kert1

/-- the 66-term family over C_6^13 with ONE term changed (the image of V 3). -/
def fam' : Fin 66 → (Fin 13 → ZMod 6) := (fun i => crt (H2 i)) ∘ (Fintype.equivFinOfCardEq card_idx).symm

/-- the images of V' 0 and V' 3 in the 66-term family (true: they sum to 0 in C_6^13). -/
def i0 : Idx := Sum.inl ⟨Sum.inl ⟨0, by decide⟩, by decide⟩
def i3 : Idx := Sum.inl ⟨Sum.inl ⟨3, by decide⟩, by decide⟩
theorem witness_66 : crt (H2 i0) + crt (H2 i3) = 0 := by decide +kernel

/-- RED: the changed 66-term family claimed zero-sum free (false). -/
theorem d_red : ZSF fam' :=
  zsf_comp (zsf_hom H2_zsf crt crt_ker) (Fintype.equivFinOfCardEq card_idx).symm.injective

end C6MainRed2

#print axioms C6MainRed2.witness_V
#print axioms C6MainRed2.witness_66
#print axioms C6MainRed2.d_red
