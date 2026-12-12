/-
ADSNodup_K28_6A.lean (D3 step 24, 12 Dec 2026): the ADS code K28_6A has no repeated word, so its size is its list length.
ads_nodup_of_check (CovADSNodup.lean, proved once) + kernel checks on the two small input lists.
-/
import CovADSNodup
import K28_6A
open CovCode
theorem K28_6A_size : K28_6A.length = 3328 ∧ K28_6A.Nodup :=
  ⟨K28_6A_card.1, ads_nodup_of_check 14 K28_6A_C1 K28_6A_C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
#print axioms K28_6A_size
