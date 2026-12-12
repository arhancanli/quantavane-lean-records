import BRIDGE
-- RED (must FAIL): the collinear certificate [[0],[1],[2]] (points (0,0),(0,1),(0,2) of AG(2,3)) is not an SCPHF, and
-- its rows do not cover (0, 0, 1) on the three columns; the bridge hypothesis cannot be discharged.
theorem SCPHF.red3 : ∃ row ∈ SCPHF.rows3 3 1, row [0] = 0 ∧ row [1] = 0 ∧ row [2] = 1 :=
  (SCPHF.bridge3 3 1 3 [[0], [1], [2]] (by decide +kernel)).2.2.2 [0] [1] [2] (List.Sublist.refl _) 0 0 1
    (by norm_num) (by norm_num) (by norm_num)
