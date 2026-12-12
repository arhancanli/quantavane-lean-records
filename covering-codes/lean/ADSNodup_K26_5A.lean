/-
ADSNodup_K26_5A.lean (D3 step 24, 12 Dec 2026): the ADS code K26_5A has no repeated word, so its size is its list length.
ads_nodup_of_check (CovADSNodup.lean, proved once) + kernel checks on the two small input lists.
-/
import CovADSNodup
import K26_5A
open CovCode
theorem K26_5A_size : K26_5A.length = 4056 ∧ K26_5A.Nodup :=
  ⟨K26_5A_card.1, ads_nodup_of_check 14 K26_5A_C1 K26_5A_C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
#print axioms K26_5A_size
