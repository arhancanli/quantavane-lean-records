import C6Main
/-! RED for C6Main (D2 step 42): the glued index type has 66 elements, not 67; this must fail. -/
theorem red_card : Fintype.card C6Main.Idx = 67 := by first | decide | rfl | simp
