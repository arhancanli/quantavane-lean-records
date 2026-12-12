import TK4R.Pts
import TK4R.M0
import TK4R.M1
import TK4R.M2
import TK4R.P0
namespace TK4R
theorem hmask : ∀ r, r < 3 → ∀ l, l < N → maskLine r l = true := by
  intro r hr l hl
  have hN : N = 21 := rfl
  have key : ∀ r0 lo len, allB len (fun d => maskLine r0 (lo + d)) = true → lo ≤ l → l < lo + len → maskLine r0 l = true := by
    intro r0 lo len h h1 h2
    have h3 := allB_spec _ _ h (l - lo) (by omega)
    have e : lo + (l - lo) = l := by omega
    simp only [e] at h3
    exact h3
  have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr3 with rfl | rfl | rfl
  · by_cases h0 : l < 4
    · exact key 0 0 4 mask_0_0 (by omega) h0
    by_cases h1 : l < 8
    · exact key 0 4 4 mask_0_1 (by omega) h1
    by_cases h2 : l < 12
    · exact key 0 8 4 mask_0_2 (by omega) h2
    by_cases h3 : l < 16
    · exact key 0 12 4 mask_0_3 (by omega) h3
    by_cases h4 : l < 20
    · exact key 0 16 4 mask_0_4 (by omega) h4
    exact key 0 20 1 mask_0_5 (by omega) (by omega)
  · by_cases h0 : l < 4
    · exact key 1 0 4 mask_1_0 (by omega) h0
    by_cases h1 : l < 8
    · exact key 1 4 4 mask_1_1 (by omega) h1
    by_cases h2 : l < 12
    · exact key 1 8 4 mask_1_2 (by omega) h2
    by_cases h3 : l < 16
    · exact key 1 12 4 mask_1_3 (by omega) h3
    by_cases h4 : l < 20
    · exact key 1 16 4 mask_1_4 (by omega) h4
    exact key 1 20 1 mask_1_5 (by omega) (by omega)
  · by_cases h0 : l < 4
    · exact key 2 0 4 mask_2_0 (by omega) h0
    by_cases h1 : l < 8
    · exact key 2 4 4 mask_2_1 (by omega) h1
    by_cases h2 : l < 12
    · exact key 2 8 4 mask_2_2 (by omega) h2
    by_cases h3 : l < 16
    · exact key 2 12 4 mask_2_3 (by omega) h3
    by_cases h4 : l < 20
    · exact key 2 16 4 mask_2_4 (by omega) h4
    exact key 2 20 1 mask_2_5 (by omega) (by omega)
theorem hrows : ∀ c1, c1 < 2 * N → rowOK c1 = true := by
  intro c1 hc
  have hN : N = 21 := rfl
  have key : ∀ lo len, allB len (fun d => rowOK (lo + d)) = true → lo ≤ c1 → c1 < lo + len → rowOK c1 = true := by
    intro lo len h h1 h2
    have h3 := allB_spec _ _ h (c1 - lo) (by omega)
    have e : lo + (c1 - lo) = c1 := by omega
    simp only [e] at h3
    exact h3
  exact key 0 42 rows_0 (by omega) (by omega)

/-- THEOREM K at q = 4: the 3 x 42 array is a CPHF(3; 42, 4, 3) -/
theorem cphf : ∀ c1 c2 c3, c1 < c2 → c2 < c3 → c3 < 2 * N → ∃ r, r < 3 ∧ det3 (ent r c1) (ent r c2) (ent r c3) ≠ 0 :=
  cphf_of_rows hmask hrows
#print axioms cphf
end TK4R
