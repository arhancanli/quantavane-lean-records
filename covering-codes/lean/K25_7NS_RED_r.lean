import K25_7NS_D
open CovCode
-- RED: radius 6; chunk 0 must FAIL
theorem red_r : nck 17 8 6 0 0 K25_7NS_C1 = true := by decide +kernel
