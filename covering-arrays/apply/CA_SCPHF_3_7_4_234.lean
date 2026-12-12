import BRIDGE
import G
open SCPHF
instance qv_fact_prime_7_ca : Fact (Nat.Prime 7) := ⟨by norm_num⟩
/-- covering array CA(1351; 3, 234, 7): rows = SCPHF.rows3 7 4 (each a function of the certificate column),
columns = the 234 certificate columns ASCPHF_3_7_4_234.T_0 (kernel-checked SCPHF certificate ASCPHF_3_7_4_234.SCPHF_3_7_4_234). -/
theorem CA_SCPHF_3_7_4_234 : ASCPHF_3_7_4_234.T_0.length = 234 ∧ (rows3 7 4).length = 1351 ∧ (∀ row ∈ rows3 7 4, ∀ col, row col < 7) ∧
    ∀ a b c, [a, b, c].Sublist ASCPHF_3_7_4_234.T_0 → ∀ va vb vc, va < 7 → vb < 7 → vc < 7 →
      ∃ row ∈ rows3 7 4, row a = va ∧ row b = vb ∧ row c = vc := by
  obtain ⟨h1, h2, h3, h4⟩ := bridge3 7 4 234 ASCPHF_3_7_4_234.T_0 ASCPHF_3_7_4_234.SCPHF_3_7_4_234
  exact ⟨h1, h2.trans (by norm_num), h3, h4⟩
#print axioms CA_SCPHF_3_7_4_234
