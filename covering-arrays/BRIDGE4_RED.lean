import BRIDGE4
-- RED (must FAIL): the certificate [[0],[1],[2],[4]] over q = 3 has the collinear points (0,0,0),(0,0,1),(0,0,2) of
-- AG(3,3), so it is not an SCPHF (SCPHF.s4_neg); its rows do not cover (0, 0, 1, 0) on the four columns, and the bridge
-- hypothesis cannot be discharged.
theorem SCPHF.red4 : ∃ row ∈ SCPHF.rows4 3 1, row [0] = 0 ∧ row [1] = 0 ∧ row [2] = 1 ∧ row [4] = 0 :=
  (SCPHF.bridge4 3 1 4 [[0], [1], [2], [4]] (by decide +kernel)).2.2.2 [0] [1] [2] [4] (List.Sublist.refl _) 0 0 1 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
