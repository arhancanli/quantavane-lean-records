import K28_8NS
open CovCode
-- codes/K2_30_9/K30_9_ADS_rep3xK28_8_M256.txt sha256 01c9873559a813896c2d23d231d84dffa0964c2cd7af5bb1b0ff9ff40c495feb; word string char j = bit j; 256 words.
-- C1 = repetition code of length 3 (radius 1, normal at its last coordinate 2); C2 = our K(28,8) 256 code
-- K28_8NS_C1 (normal at coordinate 0 with radius 8: K28_8NS_normal, split normality proof); K30_9A = ads 2 C1 C2.
def K30_9A_C1 : List Nat := [0, 7]
def K30_9A : List Nat := ads 2 K30_9A_C1 K28_8NS_C1
theorem K30_9A_C1_normal : nchk 3 1 2 K30_9A_C1 = true := by decide +kernel
theorem K30_9A_card : K30_9A.length = 256 ∧ K30_9A.all (· < 2 ^ 30) = true := by decide +kernel
/-- K_2(30,9) <= 256: a list of 256 words of length 30, every word within distance 9. -/
theorem K30_9A_covering : ∀ y, y < 2 ^ 30 → ∃ c, c ∈ K30_9A ∧ dst y c 30 ≤ 9 :=
  ads_cover 2 27 1 8 _ _ (normal_of_nchk 3 1 2 _ K30_9A_C1_normal) K28_8NS_normal
#print axioms K30_9A_covering
#print axioms K30_9A_card
