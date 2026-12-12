import CovADS
open CovCode
-- RED: repetition code of length 7 at radius 2, must FAIL
theorem red_r : nchk 7 2 6 [0, 127] = true := by decide +kernel
