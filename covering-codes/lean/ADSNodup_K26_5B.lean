/-
ADSNodup_K26_5B.lean (D3 step 29, 12 Dec 2026): the ADS code K26_5B (K(26,5) <= 3948) has no repeated word, so its
size is its list length. ads_nodup_of_check (CovADSNodup.lean, proved once) + kernel checks on the two small input lists.
-/
import CovADSNodup
import K26_5B
open CovCode
theorem K26_5B_size : K26_5B.length = 3948 ∧ K26_5B.Nodup :=
  ⟨K26_5B_card.1, ads_nodup_of_check 15 K26_5B_C1 K26_5B_C2 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
#print axioms K26_5B_size
