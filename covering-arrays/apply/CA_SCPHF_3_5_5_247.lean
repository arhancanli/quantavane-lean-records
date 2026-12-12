import BRIDGE
import G
open SCPHF
instance qv_fact_prime_5_ca : Fact (Nat.Prime 5) := ⟨by norm_num⟩
/-- covering array CA(605; 3, 247, 5): rows = SCPHF.rows3 5 5 (each a function of the certificate column),
columns = the 247 certificate columns ASCPHF_3_5_5_247.T_0 (kernel-checked SCPHF certificate ASCPHF_3_5_5_247.SCPHF_3_5_5_247). -/
theorem CA_SCPHF_3_5_5_247 : ASCPHF_3_5_5_247.T_0.length = 247 ∧ (rows3 5 5).length = 605 ∧ (∀ row ∈ rows3 5 5, ∀ col, row col < 5) ∧
    ∀ a b c, [a, b, c].Sublist ASCPHF_3_5_5_247.T_0 → ∀ va vb vc, va < 5 → vb < 5 → vc < 5 →
      ∃ row ∈ rows3 5 5, row a = va ∧ row b = vb ∧ row c = vc := by
  obtain ⟨h1, h2, h3, h4⟩ := bridge3 5 5 247 ASCPHF_3_5_5_247.T_0 ASCPHF_3_5_5_247.SCPHF_3_5_5_247
  exact ⟨h1, h2.trans (by norm_num), h3, h4⟩
#print axioms CA_SCPHF_3_5_5_247
