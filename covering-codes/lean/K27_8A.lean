import K25_7NS
open CovCode
-- codes/K2_27_8/K27_8_ADS_rep3xK25_7_M192.txt sha256 16fa3cdab44f22dcb37fc66a55bc7f776a3e401c2da8e85ac827270962a0e55c; word string char j = bit j; 192 words.
-- C1 = repetition code of length 3 (radius 1, normal at its last coordinate 2); C2 = our K(25,7) 192 code
-- K25_7NS_C1 (normal at coordinate 0 with radius 7: K25_7NS_normal, split normality proof); K27_8A = ads 2 C1 C2.
def K27_8A_C1 : List Nat := [0, 7]
def K27_8A : List Nat := ads 2 K27_8A_C1 K25_7NS_C1
theorem K27_8A_C1_normal : nchk 3 1 2 K27_8A_C1 = true := by decide +kernel
theorem K27_8A_card : K27_8A.length = 192 ∧ K27_8A.all (· < 2 ^ 27) = true := by decide +kernel
/-- K_2(27,8) <= 192: a list of 192 words of length 27, every word within distance 8. -/
theorem K27_8A_covering : ∀ y, y < 2 ^ 27 → ∃ c, c ∈ K27_8A ∧ dst y c 27 ≤ 8 :=
  ads_cover 2 24 1 7 _ _ (normal_of_nchk 3 1 2 _ K27_8A_C1_normal) K25_7NS_normal
#print axioms K27_8A_covering
#print axioms K27_8A_card
