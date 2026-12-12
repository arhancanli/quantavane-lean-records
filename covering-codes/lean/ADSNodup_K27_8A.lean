/-
ADSNodup_K27_8A.lean (D3 step 24, 12 Dec 2026): the ADS code K27_8A has no repeated word, so its size is its list length.
ads_nodup_of_check (CovADSNodup.lean, proved once) + kernel checks on the two small input lists.
-/
import CovADSNodup
import K27_8A
open CovCode
theorem K27_8A_size : K27_8A.length = 192 ∧ K27_8A.Nodup :=
  ⟨K27_8A_card.1, ads_nodup_of_check 2 K27_8A_C1 K25_7NS_C1 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
#print axioms K27_8A_size
