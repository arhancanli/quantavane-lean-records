import BRIDGE4
import G
open SCPHF
instance qv_fact_prime_7_ca : Fact (Nat.Prime 7) := ⟨by norm_num⟩
/-- covering array CA(9583; 4, 62, 7): rows = SCPHF.rows4 7 4 (each a function of the certificate column),
columns = the 62 certificate columns ASCPHF_4_7_4_62.T_0 (kernel-checked SCPHF certificate ASCPHF_4_7_4_62.SCPHF_4_7_4_62). -/
theorem CA_SCPHF_4_7_4_62 : ASCPHF_4_7_4_62.T_0.length = 62 ∧ (rows4 7 4).length = 9583 ∧ (∀ row ∈ rows4 7 4, ∀ col, row col < 7) ∧
    ∀ a b c d, [a, b, c, d].Sublist ASCPHF_4_7_4_62.T_0 → ∀ va vb vc vd, va < 7 → vb < 7 → vc < 7 → vd < 7 →
      ∃ row ∈ rows4 7 4, row a = va ∧ row b = vb ∧ row c = vc ∧ row d = vd := by
  obtain ⟨h1, h2, h3, h4⟩ := bridge4 7 4 62 ASCPHF_4_7_4_62.T_0 ASCPHF_4_7_4_62.SCPHF_4_7_4_62
  exact ⟨h1, h2.trans (by norm_num), h3, h4⟩
#print axioms CA_SCPHF_4_7_4_62
