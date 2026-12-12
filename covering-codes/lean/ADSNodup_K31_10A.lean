/-
ADSNodup_K31_10A.lean (D3 step 24, 12 Dec 2026): the ADS code K31_10A has no repeated word, so its size is its list length.
ads_nodup_of_check (CovADSNodup.lean, proved once) + kernel checks on the two small input lists.
-/
import CovADSNodup
import K31_10A
open CovCode
theorem K31_10A_size : K31_10A.length = 192 ∧ K31_10A.Nodup :=
  ⟨K31_10A_card.1, ads_nodup_of_check 6 K31_10A_C1 K25_7NS_C1 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
#print axioms K31_10A_size
