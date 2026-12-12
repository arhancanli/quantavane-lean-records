import K22_7NS
open CovCode
-- codes/K2_26_9/K26_9_ADS_K22_7xrep5_M48.txt sha256 429faeaac8b75452ffa1ad9d586fdce98b551d99031d4862339ae8dc819ff768; word string char j = bit j; 48 words.
-- C1 = chars 0..21 (= our K(22,7) 48, codes/K2_22_7/K2_22_7_507629125_M48.txt), C2 = chars 21..25 (repetition code of length 5, radius 2); K26_9A = ads 21 C1 C2.
def K26_9A_C1 : List Nat := [
  30892, 42303, 216466, 233473, 393169, 399228, 643938, 670671, 821943, 863332, 967881, 1008154, 1101386, 1255143, 1339475, 1393581,
  1485568, 1546494, 1646105, 1679836, 1722737, 1767092, 1840514, 2096431, 2097876, 2353785, 2427215, 2471562, 2514471, 2548194, 2647813, 2708731,
  2800726, 2854824, 2939164, 3092913, 3186145, 3226418, 3330975, 3372364, 3523636, 3550361, 3795079, 3801130, 3960826, 3977833, 4152004, 4163415]
def K26_9A_C2 : List Nat := [0, 31]
def K26_9A : List Nat := ads 21 K26_9A_C1 K26_9A_C2
theorem K26_9A_C1_eq : K26_9A_C1 = K22_7NS_C1 := by decide +kernel
theorem K26_9A_C1_normal : Normal 22 7 21 K26_9A_C1 := by rw [K26_9A_C1_eq]; exact K22_7NS_normal
theorem K26_9A_C2_normal : nchk 5 2 0 K26_9A_C2 = true := by decide +kernel
theorem K26_9A_card : K26_9A.length = 48 ∧ K26_9A.all (· < 2 ^ 26) = true := by decide +kernel
theorem K26_9A_covering : ∀ y, y < 2 ^ 26 → ∃ c, c ∈ K26_9A ∧ dst y c 26 ≤ 9 :=
  ads_cover 21 4 7 2 _ _ K26_9A_C1_normal
    (normal_of_nchk 5 2 0 _ K26_9A_C2_normal)
#print axioms K26_9A_covering
#print axioms K26_9A_card
