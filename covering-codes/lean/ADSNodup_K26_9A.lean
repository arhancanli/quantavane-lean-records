/-
ADSNodup_K26_9A.lean (D3 step 24, 12 Dec 2026): the ADS code K26_9A has no repeated word, so its size is its list length.
ads_nodup_of_check (CovADSNodup.lean, proved once) + kernel checks on the two small input lists.
-/
import CovADSNodup
import K26_9A
open CovCode
theorem K26_9A_size : K26_9A.length = 48 ∧ K26_9A.Nodup :=
  ⟨K26_9A_card.1, ads_nodup_of_check 21 K26_9A_C1 K26_9A_C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
#print axioms K26_9A_size
