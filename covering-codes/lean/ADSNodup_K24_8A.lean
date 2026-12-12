/-
ADSNodup_K24_8A.lean (D3 step 24, 12 Dec 2026): the ADS code K24_8A has no repeated word, so its size is its list length.
ads_nodup_of_check (CovADSNodup.lean, proved once) + kernel checks on the two small input lists.
-/
import CovADSNodup
import K24_8A
open CovCode
theorem K24_8A_size : K24_8A.length = 48 ∧ K24_8A.Nodup :=
  ⟨K24_8A_card.1, ads_nodup_of_check 21 K24_8A_C1 K24_8A_C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
#print axioms K24_8A_size
