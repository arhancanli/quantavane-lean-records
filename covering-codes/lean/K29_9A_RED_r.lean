import CovADS
open CovCode
-- RED: repetition code of length 5 at radius 1, must FAIL
theorem red_r : nchk 5 1 4 [0, 31] = true := by decide +kernel
