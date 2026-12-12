import K22_7NS
open CovCode
-- codes/K2_24_8/K24_8_ADS_K22_7xrep3_M48.txt sha256 963def1aaaf62eff7fa4006787fd6d0e8dbfbe219d5ecf90a21cef090470aeb9; word string char j = bit j; 48 words.
-- C1 = chars 0..21 (= our K(22,7) 48, codes/K2_22_7/K2_22_7_507629125_M48.txt), C2 = chars 21..23 (repetition code of length 3, radius 1); K24_8A = ads 21 C1 C2.
def K24_8A_C1 : List Nat := [
  30892, 42303, 216466, 233473, 393169, 399228, 643938, 670671, 821943, 863332, 967881, 1008154, 1101386, 1255143, 1339475, 1393581,
  1485568, 1546494, 1646105, 1679836, 1722737, 1767092, 1840514, 2096431, 2097876, 2353785, 2427215, 2471562, 2514471, 2548194, 2647813, 2708731,
  2800726, 2854824, 2939164, 3092913, 3186145, 3226418, 3330975, 3372364, 3523636, 3550361, 3795079, 3801130, 3960826, 3977833, 4152004, 4163415]
def K24_8A_C2 : List Nat := [0, 7]
def K24_8A : List Nat := ads 21 K24_8A_C1 K24_8A_C2
theorem K24_8A_C1_eq : K24_8A_C1 = K22_7NS_C1 := by decide +kernel
theorem K24_8A_C1_normal : Normal 22 7 21 K24_8A_C1 := by rw [K24_8A_C1_eq]; exact K22_7NS_normal
theorem K24_8A_C2_normal : nchk 3 1 0 K24_8A_C2 = true := by decide +kernel
theorem K24_8A_card : K24_8A.length = 48 ∧ K24_8A.all (· < 2 ^ 24) = true := by decide +kernel
theorem K24_8A_covering : ∀ y, y < 2 ^ 24 → ∃ c, c ∈ K24_8A ∧ dst y c 24 ≤ 8 :=
  ads_cover 21 2 7 1 _ _ K24_8A_C1_normal
    (normal_of_nchk 3 1 0 _ K24_8A_C2_normal)
#print axioms K24_8A_covering
#print axioms K24_8A_card
