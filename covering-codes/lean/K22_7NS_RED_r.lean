import K22_7NS_D
open CovCode
-- RED: radius 6; chunk 0 must FAIL
theorem red_r : nck 17 5 6 21 0 K22_7NS_C1 = true := by decide +kernel
