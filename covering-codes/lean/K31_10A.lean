import K25_7NS
open CovCode
-- codes/K2_31_10/K31_10_ADS_rep7xK25_7_M192.txt sha256 770d2557f5d66743cfd837b4766bde7d2a1c8fa825ea317302fab0c56af74534; word string char j = bit j; 192 words.
-- C1 = repetition code of length 7 (radius 3, normal at its last coordinate 6); C2 = our K(25,7) 192 code
-- K25_7NS_C1 (normal at coordinate 0 with radius 7: K25_7NS_normal, split normality proof); K31_10A = ads 6 C1 C2.
def K31_10A_C1 : List Nat := [0, 127]
def K31_10A : List Nat := ads 6 K31_10A_C1 K25_7NS_C1
theorem K31_10A_C1_normal : nchk 7 3 6 K31_10A_C1 = true := by decide +kernel
theorem K31_10A_card : K31_10A.length = 192 ∧ K31_10A.all (· < 2 ^ 31) = true := by decide +kernel
/-- K_2(31,10) <= 192: a list of 192 words of length 31, every word within distance 10. -/
theorem K31_10A_covering : ∀ y, y < 2 ^ 31 → ∃ c, c ∈ K31_10A ∧ dst y c 31 ≤ 10 :=
  ads_cover 6 24 3 7 _ _ (normal_of_nchk 7 3 6 _ K31_10A_C1_normal) K25_7NS_normal
#print axioms K31_10A_covering
#print axioms K31_10A_card
