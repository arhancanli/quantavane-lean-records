import SRG.Common
/-! Split route for larger graphs (the single `decide` on Higman-Sims hit 6.9 GB): check vertex blocks in separate
declarations and files, then combine. -/
namespace SRG

def allR (f : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => true
  | len + 1 => allR f lo len && f (lo + len)

theorem allR_spec (f : Nat → Bool) (lo : Nat) :
    ∀ len, allR f lo len = true → ∀ i, lo ≤ i → i < lo + len → f i = true := by
  intro len
  induction len with
  | zero => intro _ i h1 h2; exact absurd h2 (by omega)
  | succ len ih =>
    intro h i h1 h2
    simp only [allR, Bool.and_eq_true] at h
    by_cases h3 : i < lo + len
    · exact ih h.1 i h1 h3
    · have : i = lo + len := by omega
      subst this; exact h.2

theorem allB_of (f : Nat → Bool) : ∀ n, (∀ i, i < n → f i = true) → allB f n = true := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    simp only [allB, Bool.and_eq_true]
    exact ⟨ih (fun i hi => h i (by omega)), h n (by omega)⟩

def rowOK (n k l m : Nat) (adj : Nat → Nat → Bool) (u : Nat) : Bool :=
  !adj u u && cnt (adj u) n == k && allB (pairOK n l m adj u) n

theorem chk_eq (n k l m : Nat) (adj : Nat → Nat → Bool) : chk n k l m adj = allB (rowOK n k l m adj) n := rfl

end SRG
