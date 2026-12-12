import K22_4S_c0
import K22_4S_c1
import K22_4S_c2
import K22_4S_c3
import K22_4S_c4
import K22_4S_c5
import K22_4S_c6
import K22_4S_c7
open CovCode
-- ../codes/K2_22_4/K22_4_M1408.txt sha256 556ec3aa47178afaa597ef08dbbfdd3ce338aa8e45c127c6b354a1afa022caeb; word string char j = bit j; 1408 words sorted; split m = 17, k = 5
def K22_4S_Q (v : Nat) : Prop := chk 17 5 4 v K22_4S = true
theorem K22_4S_chunks : ∀ v, v < 2 ^ 5 → chk 17 5 4 v K22_4S = true :=
  (all_lt_succ (P := K22_4S_Q) 31 (all_lt_succ (P := K22_4S_Q) 30 (all_lt_succ (P := K22_4S_Q) 29 (all_lt_succ (P := K22_4S_Q) 28 (all_lt_succ (P := K22_4S_Q) 27 (all_lt_succ (P := K22_4S_Q) 26 (all_lt_succ (P := K22_4S_Q) 25 (all_lt_succ (P := K22_4S_Q) 24 (all_lt_succ (P := K22_4S_Q) 23 (all_lt_succ (P := K22_4S_Q) 22 (all_lt_succ (P := K22_4S_Q) 21 (all_lt_succ (P := K22_4S_Q) 20 (all_lt_succ (P := K22_4S_Q) 19 (all_lt_succ (P := K22_4S_Q) 18 (all_lt_succ (P := K22_4S_Q) 17 (all_lt_succ (P := K22_4S_Q) 16 (all_lt_succ (P := K22_4S_Q) 15 (all_lt_succ (P := K22_4S_Q) 14 (all_lt_succ (P := K22_4S_Q) 13 (all_lt_succ (P := K22_4S_Q) 12 (all_lt_succ (P := K22_4S_Q) 11 (all_lt_succ (P := K22_4S_Q) 10 (all_lt_succ (P := K22_4S_Q) 9 (all_lt_succ (P := K22_4S_Q) 8 (all_lt_succ (P := K22_4S_Q) 7 (all_lt_succ (P := K22_4S_Q) 6 (all_lt_succ (P := K22_4S_Q) 5 (all_lt_succ (P := K22_4S_Q) 4 (all_lt_succ (P := K22_4S_Q) 3 (all_lt_succ (P := K22_4S_Q) 2 (all_lt_succ (P := K22_4S_Q) 1 (all_lt_succ (P := K22_4S_Q) 0 (all_lt_zero (P := K22_4S_Q)) K22_4S_ch0) K22_4S_ch1) K22_4S_ch2) K22_4S_ch3) K22_4S_ch4) K22_4S_ch5) K22_4S_ch6) K22_4S_ch7) K22_4S_ch8) K22_4S_ch9) K22_4S_ch10) K22_4S_ch11) K22_4S_ch12) K22_4S_ch13) K22_4S_ch14) K22_4S_ch15) K22_4S_ch16) K22_4S_ch17) K22_4S_ch18) K22_4S_ch19) K22_4S_ch20) K22_4S_ch21) K22_4S_ch22) K22_4S_ch23) K22_4S_ch24) K22_4S_ch25) K22_4S_ch26) K22_4S_ch27) K22_4S_ch28) K22_4S_ch29) K22_4S_ch30) K22_4S_ch31)
/-- K_2(22,4) <= 1408: 1408 distinct words of length 22, every word within distance 4. -/
theorem K22_4S_covering : ∀ y, y < 2 ^ (17 + 5) → ∃ c, c ∈ K22_4S ∧ dst y c (17 + 5) ≤ 4 :=
  cover_of_chunks 17 5 4 K22_4S K22_4S_chunks
theorem K22_4S_card : K22_4S.length = 1408 ∧ K22_4S.Nodup ∧ K22_4S.all (· < 2 ^ 22) = true :=
  ⟨K22_4S_len, K22_4S_nodup, K22_4S_lt⟩
#print axioms K22_4S_covering
#print axioms K22_4S_card
