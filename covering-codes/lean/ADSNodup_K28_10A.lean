/-
ADSNodup_K28_10A.lean (D3 step 24, 12 Dec 2026): the ADS code K28_10A has no repeated word, so its size is its list length.
ads_nodup_of_check (CovADSNodup.lean, proved once) + kernel checks on the two small input lists.
-/
import CovADSNodup
import K28_10A
open CovCode
theorem K28_10A_size : K28_10A.length = 48 ∧ K28_10A.Nodup :=
  ⟨K28_10A_card.1, ads_nodup_of_check 21 K28_10A_C1 K28_10A_C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
#print axioms K28_10A_size
