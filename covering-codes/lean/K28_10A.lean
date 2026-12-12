import K22_7NS
open CovCode
-- codes/K2_28_10/K28_10_ADS_K22_7xrep7_M48.txt sha256 eb5ee2c30a29ff4fe4fd6400d415d83f514c8e77eef70e24b86e5d40f8477341; word string char j = bit j; 48 words.
-- C1 = chars 0..21 (= our K(22,7) 48, codes/K2_22_7/K2_22_7_507629125_M48.txt), C2 = chars 21..27 (repetition code of length 7, radius 3); K28_10A = ads 21 C1 C2.
def K28_10A_C1 : List Nat := [
  30892, 42303, 216466, 233473, 393169, 399228, 643938, 670671, 821943, 863332, 967881, 1008154, 1101386, 1255143, 1339475, 1393581,
  1485568, 1546494, 1646105, 1679836, 1722737, 1767092, 1840514, 2096431, 2097876, 2353785, 2427215, 2471562, 2514471, 2548194, 2647813, 2708731,
  2800726, 2854824, 2939164, 3092913, 3186145, 3226418, 3330975, 3372364, 3523636, 3550361, 3795079, 3801130, 3960826, 3977833, 4152004, 4163415]
def K28_10A_C2 : List Nat := [0, 127]
def K28_10A : List Nat := ads 21 K28_10A_C1 K28_10A_C2
theorem K28_10A_C1_eq : K28_10A_C1 = K22_7NS_C1 := by decide +kernel
theorem K28_10A_C1_normal : Normal 22 7 21 K28_10A_C1 := by rw [K28_10A_C1_eq]; exact K22_7NS_normal
theorem K28_10A_C2_normal : nchk 7 3 0 K28_10A_C2 = true := by decide +kernel
theorem K28_10A_card : K28_10A.length = 48 ∧ K28_10A.all (· < 2 ^ 28) = true := by decide +kernel
theorem K28_10A_covering : ∀ y, y < 2 ^ 28 → ∃ c, c ∈ K28_10A ∧ dst y c 28 ≤ 10 :=
  ads_cover 21 6 7 3 _ _ K28_10A_C1_normal
    (normal_of_nchk 7 3 0 _ K28_10A_C2_normal)
#print axioms K28_10A_covering
#print axioms K28_10A_card
