import CovADS
open CovCode
-- RED: repetition code of length 3 at radius 0, must FAIL
theorem red_r : nchk 3 0 2 [0, 7] = true := by decide +kernel
