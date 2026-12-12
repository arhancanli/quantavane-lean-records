/-
ADSNodup_K29_9A.lean (D3 step 24, 12 Dec 2026): the ADS code K29_9A has no repeated word, so its size is its list length.
ads_nodup_of_check (CovADSNodup.lean, proved once) + kernel checks on the two small input lists.
-/
import CovADSNodup
import K29_9A
open CovCode
theorem K29_9A_size : K29_9A.length = 192 ∧ K29_9A.Nodup :=
  ⟨K29_9A_card.1, ads_nodup_of_check 4 K29_9A_C1 K25_7NS_C1 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
#print axioms K29_9A_size
