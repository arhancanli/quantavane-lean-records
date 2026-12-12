/- The explicit CPHF(3; 8322, 64, 3) from Theorem K (Quantavane D3, 12 Dec 2026, step 39).TAG
Points of PG(2,64) by FORMULA in normal form over GF64 (first nonzero coordinate 1) inside
GF(2^18) = GF64[b]/(b^3 - b64): index i < 4096 -> (1, e(i/64), e(i%64)); 4096 <= i < 4160 -> (0, 1, e(i-4096));
i = 4160 -> (0, 0, 1). Pairwise independence is PROVED (normal forms + injectivity of e, decided over 64 x 64),
not enumerated (8.7M pairs avoided). Inverses: an explicit list of 4161 naturals (base-4 digits), checked in
one linear kernel pass. Then TKGF.cphf_of_reps. -/
import TKGF
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
namespace TKGF64C
open Lean.Grind TKG TKG4 TKGF
attribute [local instance] Semiring.natCast Ring.intCast
abbrev GF262144 := K3 GF64 b64

/-! ## Generic: distinct normal-form vectors are independent (any field) -/
section
variable {F : Type} [Field F] {c : F}
theorem L11 (a b a' b' : F) (h : ¬ (a = a' ∧ b = b')) : indep2 (⟨1, a, b⟩ : K3 F c) ⟨1, a', b'⟩ := by
  by_cases ha : a = a'
  · have hb : b ≠ b' := fun e => h ⟨ha, e⟩
    refine ⟨bb, ?_⟩
    unfold det bb; dsimp only
    intro e; apply hb; grind
  · refine ⟨bsq, ?_⟩
    unfold det bsq; dsimp only
    intro e; apply ha; grind
theorem L12 (a b a' : F) : indep2 (⟨1, a, b⟩ : K3 F c) ⟨0, 1, a'⟩ := by
  refine ⟨bsq, ?_⟩
  unfold det bsq; dsimp only
  intro e; grind
theorem L13 (a b : F) : indep2 (⟨1, a, b⟩ : K3 F c) ⟨0, 0, 1⟩ := by
  refine ⟨bb, ?_⟩
  unfold det bb; dsimp only
  intro e; grind
theorem L22 (a a' : F) (h : a ≠ a') : indep2 (⟨0, 1, a⟩ : K3 F c) ⟨0, 1, a'⟩ := by
  refine ⟨⟨1, 0, 0⟩, ?_⟩
  unfold det; dsimp only
  intro e; apply h; grind
theorem L23 (a : F) : indep2 (⟨0, 1, a⟩ : K3 F c) ⟨0, 0, 1⟩ := by
  refine ⟨⟨1, 0, 0⟩, ?_⟩
  unfold det; dsimp only
  intro e; grind
end

/-! ## The encoding (base-4 digits z=0, o=1, w=2, v=3) -/
