import K28_8NS_D
open CovCode
-- RED: radius 7; chunk 0 must FAIL
theorem red_r : nck 17 11 7 0 0 K28_8NS_C1 = true := by decide +kernel
