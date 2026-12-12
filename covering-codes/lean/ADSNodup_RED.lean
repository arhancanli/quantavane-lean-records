import CovADSNodup
import K24_8A
open CovCode
-- RED: C2 listed twice, so the ADS list repeats words; must FAIL
theorem red_nodup : (ads 21 K24_8A_C1 (K24_8A_C2 ++ K24_8A_C2)).Nodup := by decide +kernel
