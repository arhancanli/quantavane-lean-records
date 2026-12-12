/-! Strongly regular graphs: definitions, a Boolean checker and its soundness proof (core Lean only, no Mathlib).
Quantavane, D3 step 36, 12 Dec 2026. A graph on vertices 0..n-1 is given by `adj : Nat → Nat → Bool`. -/
namespace SRG

/-- bit i of the adjacency row r -/
def bit (r i : Nat) : Bool := (r >>> i) % 2 == 1

/-- number of i < n with f i -/
def cnt (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i + 1 => cnt f i + (if f i then 1 else 0)

def allB (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | i + 1 => allB f i && f i

theorem allB_spec (f : Nat → Bool) (n : Nat) (h : allB f n = true) : ∀ i, i < n → f i = true := by
  induction n with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    intro i hi
    simp only [allB, Bool.and_eq_true] at h
    by_cases h1 : i < n
    · exact ih h.1 i h1
    · have : i = n := by omega
      subst this; exact h.2

theorem cnt_zero (f : Nat → Bool) (n : Nat) (h : cnt f n = 0) : ∀ i, i < n → f i = false := by
  induction n with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    intro i hi
    simp only [cnt] at h
    have h0 : cnt f n = 0 := by
      cases hf : f n <;> simp [hf] at h <;> omega
    by_cases h1 : i < n
    · exact ih h0 i h1
    · have : i = n := by omega
      subst this
      cases hf : f i
      · rfl
      · simp [hf] at h

/-- srg(n,k,l,m): loopless, symmetric, every vertex has k neighbours, two distinct adjacent vertices have exactly
l common neighbours, two distinct non-adjacent vertices exactly m. -/
def IsSRG (n k l m : Nat) (adj : Nat → Nat → Bool) : Prop :=
  ∀ u, u < n → adj u u = false ∧ cnt (adj u) n = k ∧
    ∀ v, v < n → adj u v = adj v u ∧
      (u ≠ v → cnt (fun w => adj u w && adj v w) n = (if adj u v then l else m))

def pairOK (n l m : Nat) (adj : Nat → Nat → Bool) (u v : Nat) : Bool :=
  adj u v == adj v u && (u == v || cnt (fun w => adj u w && adj v w) n == (if adj u v then l else m))

def chk (n k l m : Nat) (adj : Nat → Nat → Bool) : Bool :=
  allB (fun u => !adj u u && cnt (adj u) n == k && allB (pairOK n l m adj u) n) n

theorem chk_sound (n k l m : Nat) (adj : Nat → Nat → Bool) (h : chk n k l m adj = true) :
    IsSRG n k l m adj := by
  intro u hu
  have hU := allB_spec _ n h u hu
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hU
  obtain ⟨⟨h1, h2⟩, h3⟩ := hU
  refine ⟨h1, h2, ?_⟩
  intro v hv
  have hP := allB_spec _ n h3 v hv
  simp only [pairOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hP
  obtain ⟨hs, hc⟩ := hP
  refine ⟨hs, ?_⟩
  intro hne
  rcases hc with hc | hc
  · exact absurd hc hne
  · exact hc

/-- An srg with l = 0 has no triangle. -/
theorem trianglefree (n k m : Nat) (adj : Nat → Nat → Bool) (h : IsSRG n k 0 m adj) :
    ∀ u v w, u < n → v < n → w < n → adj u v = true → adj u w = true → adj v w = true → False := by
  intro u v w hu hv hw huv huw hvw
  obtain ⟨hloop, -, hrest⟩ := h u hu
  obtain ⟨-, hc⟩ := hrest v hv
  have hne : u ≠ v := by
    intro e; subst e; rw [hloop] at huv; exact Bool.false_ne_true huv
  have h0 := hc hne
  rw [huv, if_pos rfl] at h0
  have := cnt_zero _ n h0 w hw
  simp [huw, hvw] at this

end SRG
