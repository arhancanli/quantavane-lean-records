import CovADSNodup
import K26_5B
open CovCode
-- RED (D3 step 29): same proof route as ADSNodup_K26_5B with C2 listed twice; the kernel check of the
-- input-list distinctness must evaluate to false, so this file must FAIL.
theorem red_nodup_K26_5B : (ads 15 K26_5B_C1 (K26_5B_C2 ++ K26_5B_C2)).Nodup :=
  ads_nodup_of_check 15 K26_5B_C1 (K26_5B_C2 ++ K26_5B_C2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
