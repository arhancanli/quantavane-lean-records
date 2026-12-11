import CovSplit
open CovCheck
namespace XC_21_13_12_17_16
def BL : List (List Nat) :=
  [[1,2,3,5,6,10,12,13,14,16,19,20,21],
  [1,2,3,5,6,10,12,14,15,16,17,18,19],
  [1,2,3,7,9,10,11,12,13,15,17,18,20],
  [1,2,4,5,6,7,8,9,10,11,17,19,20],
  [1,2,4,5,8,10,11,14,15,16,18,20,21],
  [1,3,4,5,7,8,9,11,12,13,14,16,21],
  [1,3,4,5,8,11,12,13,15,17,18,20,21],
  [1,3,6,7,9,11,12,14,16,17,19,20,21],
  [1,4,6,7,8,9,11,13,14,15,16,18,19],
  [1,4,6,8,13,14,15,16,17,18,19,20,21],
  [2,3,4,6,7,8,9,10,12,15,18,19,21],
  [2,3,4,6,8,10,11,12,13,14,16,17,19],
  [2,4,5,7,8,9,10,13,14,16,17,20,21],
  [2,5,6,7,9,10,11,13,15,17,18,19,21],
  [3,4,5,6,7,8,9,12,13,15,18,19,20],
  [3,5,7,9,11,12,14,15,16,17,18,20,21]]
noncomputable def T : Nat → Bool := fun S => anyL (fun B => hit 21 12 17 S B) (BL.map mask)
theorem wfp : (lenL BL == 16 && allL (wf 21 13) BL) = true := by decide +kernel
theorem p2 : P T 19 17 0 = true := by decide +kernel
theorem p4 : P T 18 16 524288 = true := by decide +kernel
theorem p6 : P T 17 15 786432 = true := by decide +kernel
theorem p8 : P T 16 14 917504 = true := by decide +kernel
theorem p9 : P T 16 13 983040 = true := by decide +kernel
theorem p12 : P T 18 16 1048576 = true := by decide +kernel
theorem p14 : P T 17 15 1310720 = true := by decide +kernel
theorem p16 : P T 16 14 1441792 = true := by decide +kernel
theorem p17 : P T 16 13 1507328 = true := by decide +kernel
theorem p20 : P T 17 15 1572864 = true := by decide +kernel
theorem p22 : P T 16 14 1703936 = true := by decide +kernel
theorem p23 : P T 16 13 1769472 = true := by decide +kernel
theorem p26 : P T 16 14 1835008 = true := by decide +kernel
theorem p27 : P T 16 13 1900544 = true := by decide +kernel
theorem p29 : P T 16 13 1966080 = true := by decide +kernel
theorem p31 : P T 15 12 2031616 = true := by decide +kernel
theorem p33 : P T 14 11 2064384 = true := by decide +kernel
theorem p35 : P T 13 10 2080768 = true := by decide +kernel
theorem p37 : P T 12 9 2088960 = true := by decide +kernel
theorem p38 : P T 12 8 2093056 = true := by decide +kernel
theorem p7 : P T 17 14 917504 = true := P_succ_true T 16 13 917504 p8 p9
theorem p5 : P T 18 15 786432 = true := P_succ_true T 17 14 786432 p6 p7
theorem p3 : P T 19 16 524288 = true := P_succ_true T 18 15 524288 p4 p5
theorem p1 : P T 20 17 0 = true := P_succ_true T 19 16 0 p2 p3
theorem p15 : P T 17 14 1441792 = true := P_succ_true T 16 13 1441792 p16 p17
theorem p13 : P T 18 15 1310720 = true := P_succ_true T 17 14 1310720 p14 p15
theorem p11 : P T 19 16 1048576 = true := P_succ_true T 18 15 1048576 p12 p13
theorem p21 : P T 17 14 1703936 = true := P_succ_true T 16 13 1703936 p22 p23
theorem p19 : P T 18 15 1572864 = true := P_succ_true T 17 14 1572864 p20 p21
theorem p25 : P T 17 14 1835008 = true := P_succ_true T 16 13 1835008 p26 p27
theorem p36 : P T 13 9 2088960 = true := P_succ_true T 12 8 2088960 p37 p38
theorem p34 : P T 14 10 2080768 = true := P_succ_true T 13 9 2080768 p35 p36
theorem p32 : P T 15 11 2064384 = true := P_succ_true T 14 10 2064384 p33 p34
theorem p30 : P T 16 12 2031616 = true := P_succ_true T 15 11 2031616 p31 p32
theorem p28 : P T 17 13 1966080 = true := P_succ_true T 16 12 1966080 p29 p30
theorem p24 : P T 18 14 1835008 = true := P_succ_true T 17 13 1835008 p25 p28
theorem p18 : P T 19 15 1572864 = true := P_succ_true T 18 14 1572864 p19 p24
theorem p10 : P T 20 16 1048576 = true := P_succ_true T 19 15 1048576 p11 p18
theorem p0 : P T 21 17 0 = true := P_succ_true T 20 16 0 p1 p10
end XC_21_13_12_17_16
theorem C_21_13_12_17_16 : CovCheck.ok 21 13 12 17 16 XC_21_13_12_17_16.BL = true := ok_of 21 13 12 17 16 XC_21_13_12_17_16.BL XC_21_13_12_17_16.wfp XC_21_13_12_17_16.p0
#print axioms C_21_13_12_17_16
