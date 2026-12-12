import K22_4S_data
open CovCode
-- RED: radius 3 claimed on chunk 0 (must FAIL)
theorem red_r : chk 17 5 3 0 K22_4S = true := by decide +kernel
