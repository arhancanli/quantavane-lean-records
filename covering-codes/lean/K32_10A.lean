import K28_8NS
open CovCode
-- codes/K2_32_10/K32_10_ADS_rep5xK28_8_M256.txt sha256 2bd82a3869d83ea1e8373e38de9a9a177a9b550d008b78057baf41f2bb83d0c6; word string char j = bit j; 256 words.
-- C1 = repetition code of length 5 (radius 2, normal at its last coordinate 4); C2 = our K(28,8) 256 code
-- K28_8NS_C1 (normal at coordinate 0 with radius 8: K28_8NS_normal, split normality proof); K32_10A = ads 4 C1 C2.
def K32_10A_C1 : List Nat := [0, 31]
def K32_10A : List Nat := ads 4 K32_10A_C1 K28_8NS_C1
theorem K32_10A_C1_normal : nchk 5 2 4 K32_10A_C1 = true := by decide +kernel
theorem K32_10A_card : K32_10A.length = 256 ∧ K32_10A.all (· < 2 ^ 32) = true := by decide +kernel
/-- K_2(32,10) <= 256: a list of 256 words of length 32, every word within distance 10. -/
theorem K32_10A_covering : ∀ y, y < 2 ^ 32 → ∃ c, c ∈ K32_10A ∧ dst y c 32 ≤ 10 :=
  ads_cover 4 27 2 8 _ _ (normal_of_nchk 5 2 4 _ K32_10A_C1_normal) K28_8NS_normal
#print axioms K32_10A_covering
#print axioms K32_10A_card
