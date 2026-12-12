import K22_7NS_c0
import K22_7NS_c1
import K22_7NS_c2
import K22_7NS_c3
open CovCode
-- codes/K2_22_7/K2_22_7_507629125_M48.txt sha256 c420a44b9234a41384b8a74522f8b98d1cf6d376ab6c1a52b1adb5b0c4051b76; word string char j = bit j; 48 words sorted; normality at coordinate 21, radius 7; split m = 17, k = 5
def K22_7NS_Q (v : Nat) : Prop := nck 17 5 7 21 v K22_7NS_C1 = true
theorem K22_7NS_le0 : ∀ v, v < 0 → K22_7NS_Q v := all_lt_zero
theorem K22_7NS_le1 : ∀ v, v < 0 + 1 → K22_7NS_Q v := all_lt_succ 0 K22_7NS_le0 K22_7NS_ch0
theorem K22_7NS_le2 : ∀ v, v < 1 + 1 → K22_7NS_Q v := all_lt_succ 1 K22_7NS_le1 K22_7NS_ch1
theorem K22_7NS_le3 : ∀ v, v < 2 + 1 → K22_7NS_Q v := all_lt_succ 2 K22_7NS_le2 K22_7NS_ch2
theorem K22_7NS_le4 : ∀ v, v < 3 + 1 → K22_7NS_Q v := all_lt_succ 3 K22_7NS_le3 K22_7NS_ch3
theorem K22_7NS_le5 : ∀ v, v < 4 + 1 → K22_7NS_Q v := all_lt_succ 4 K22_7NS_le4 K22_7NS_ch4
theorem K22_7NS_le6 : ∀ v, v < 5 + 1 → K22_7NS_Q v := all_lt_succ 5 K22_7NS_le5 K22_7NS_ch5
theorem K22_7NS_le7 : ∀ v, v < 6 + 1 → K22_7NS_Q v := all_lt_succ 6 K22_7NS_le6 K22_7NS_ch6
theorem K22_7NS_le8 : ∀ v, v < 7 + 1 → K22_7NS_Q v := all_lt_succ 7 K22_7NS_le7 K22_7NS_ch7
theorem K22_7NS_le9 : ∀ v, v < 8 + 1 → K22_7NS_Q v := all_lt_succ 8 K22_7NS_le8 K22_7NS_ch8
theorem K22_7NS_le10 : ∀ v, v < 9 + 1 → K22_7NS_Q v := all_lt_succ 9 K22_7NS_le9 K22_7NS_ch9
theorem K22_7NS_le11 : ∀ v, v < 10 + 1 → K22_7NS_Q v := all_lt_succ 10 K22_7NS_le10 K22_7NS_ch10
theorem K22_7NS_le12 : ∀ v, v < 11 + 1 → K22_7NS_Q v := all_lt_succ 11 K22_7NS_le11 K22_7NS_ch11
theorem K22_7NS_le13 : ∀ v, v < 12 + 1 → K22_7NS_Q v := all_lt_succ 12 K22_7NS_le12 K22_7NS_ch12
theorem K22_7NS_le14 : ∀ v, v < 13 + 1 → K22_7NS_Q v := all_lt_succ 13 K22_7NS_le13 K22_7NS_ch13
theorem K22_7NS_le15 : ∀ v, v < 14 + 1 → K22_7NS_Q v := all_lt_succ 14 K22_7NS_le14 K22_7NS_ch14
theorem K22_7NS_le16 : ∀ v, v < 15 + 1 → K22_7NS_Q v := all_lt_succ 15 K22_7NS_le15 K22_7NS_ch15
theorem K22_7NS_le17 : ∀ v, v < 16 + 1 → K22_7NS_Q v := all_lt_succ 16 K22_7NS_le16 K22_7NS_ch16
theorem K22_7NS_le18 : ∀ v, v < 17 + 1 → K22_7NS_Q v := all_lt_succ 17 K22_7NS_le17 K22_7NS_ch17
theorem K22_7NS_le19 : ∀ v, v < 18 + 1 → K22_7NS_Q v := all_lt_succ 18 K22_7NS_le18 K22_7NS_ch18
theorem K22_7NS_le20 : ∀ v, v < 19 + 1 → K22_7NS_Q v := all_lt_succ 19 K22_7NS_le19 K22_7NS_ch19
theorem K22_7NS_le21 : ∀ v, v < 20 + 1 → K22_7NS_Q v := all_lt_succ 20 K22_7NS_le20 K22_7NS_ch20
theorem K22_7NS_le22 : ∀ v, v < 21 + 1 → K22_7NS_Q v := all_lt_succ 21 K22_7NS_le21 K22_7NS_ch21
theorem K22_7NS_le23 : ∀ v, v < 22 + 1 → K22_7NS_Q v := all_lt_succ 22 K22_7NS_le22 K22_7NS_ch22
theorem K22_7NS_le24 : ∀ v, v < 23 + 1 → K22_7NS_Q v := all_lt_succ 23 K22_7NS_le23 K22_7NS_ch23
theorem K22_7NS_le25 : ∀ v, v < 24 + 1 → K22_7NS_Q v := all_lt_succ 24 K22_7NS_le24 K22_7NS_ch24
theorem K22_7NS_le26 : ∀ v, v < 25 + 1 → K22_7NS_Q v := all_lt_succ 25 K22_7NS_le25 K22_7NS_ch25
theorem K22_7NS_le27 : ∀ v, v < 26 + 1 → K22_7NS_Q v := all_lt_succ 26 K22_7NS_le26 K22_7NS_ch26
theorem K22_7NS_le28 : ∀ v, v < 27 + 1 → K22_7NS_Q v := all_lt_succ 27 K22_7NS_le27 K22_7NS_ch27
theorem K22_7NS_le29 : ∀ v, v < 28 + 1 → K22_7NS_Q v := all_lt_succ 28 K22_7NS_le28 K22_7NS_ch28
theorem K22_7NS_le30 : ∀ v, v < 29 + 1 → K22_7NS_Q v := all_lt_succ 29 K22_7NS_le29 K22_7NS_ch29
theorem K22_7NS_le31 : ∀ v, v < 30 + 1 → K22_7NS_Q v := all_lt_succ 30 K22_7NS_le30 K22_7NS_ch30
theorem K22_7NS_le32 : ∀ v, v < 31 + 1 → K22_7NS_Q v := all_lt_succ 31 K22_7NS_le31 K22_7NS_ch31
theorem K22_7NS_chunks : ∀ v, v < 2 ^ 5 → nck 17 5 7 21 v K22_7NS_C1 = true := K22_7NS_le32
/-- The code is normal at coordinate 21 with radius 7: d(x,C^0) + d(x,C^1) <= 15 for every x < 2^22. -/
theorem K22_7NS_normal : Normal 22 7 21 K22_7NS_C1 := normal_of_chunks 17 5 7 21 K22_7NS_C1 K22_7NS_chunks
#print axioms K22_7NS_normal
