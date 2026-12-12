import K25_7NS
open CovCode
-- codes/K2_29_9/K29_9_ADS_rep5xK25_7_M192.txt sha256 45a5d1a03dd18e6bcbdd1532a8b2e17fb704d6c7588f1ef3b3c94ae99ad7dae4; word string char j = bit j; 192 words.
-- C1 = repetition code of length 5 (radius 2, normal at its last coordinate 4); C2 = our K(25,7) 192 code
-- K25_7NS_C1 (normal at coordinate 0 with radius 7: K25_7NS_normal, split normality proof); K29_9A = ads 4 C1 C2.
def K29_9A_C1 : List Nat := [0, 31]
def K29_9A : List Nat := ads 4 K29_9A_C1 K25_7NS_C1
theorem K29_9A_C1_normal : nchk 5 2 4 K29_9A_C1 = true := by decide +kernel
theorem K29_9A_card : K29_9A.length = 192 ∧ K29_9A.all (· < 2 ^ 29) = true := by decide +kernel
/-- K_2(29,9) <= 192: a list of 192 words of length 29, every word within distance 9. -/
theorem K29_9A_covering : ∀ y, y < 2 ^ 29 → ∃ c, c ∈ K29_9A ∧ dst y c 29 ≤ 9 :=
  ads_cover 4 24 2 7 _ _ (normal_of_nchk 5 2 4 _ K29_9A_C1_normal) K25_7NS_normal
#print axioms K29_9A_covering
#print axioms K29_9A_card
