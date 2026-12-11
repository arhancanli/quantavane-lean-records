import CovSplit
open CovCheck
namespace XC_21_8_3_4_16
def BL : List (List Nat) :=
  [[1,2,4,6,8,10,13,19],
  [1,2,10,11,14,16,17,21],
  [1,3,4,8,12,14,16,20],
  [1,3,6,11,12,15,18,19],
  [1,5,7,9,15,18,20,21],
  [1,5,11,13,14,16,17,20],
  [2,3,5,7,9,10,11,12],
  [2,3,5,10,12,17,20,21],
  [2,4,5,8,10,13,15,18],
  [2,6,7,9,10,14,16,19],
  [2,6,10,15,17,18,19,20],
  [3,6,7,9,12,13,17,19],
  [3,12,13,14,15,16,18,21],
  [4,5,6,8,14,16,19,21],
  [4,7,8,9,11,13,20,21],
  [4,7,8,9,11,15,17,18]]
noncomputable def T : Nat → Bool := fun S => anyL (fun B => hit 21 3 4 S B) (BL.map mask)
theorem wfp : (lenL BL == 16 && allL (wf 21 8) BL) = true := by decide +kernel
theorem p9 : P T 12 4 0 = true := by decide +kernel
theorem p10 : P T 12 3 4096 = true := by decide +kernel
theorem p11 : P T 13 3 8192 = true := by decide +kernel
theorem p12 : P T 14 3 16384 = true := by decide +kernel
theorem p13 : P T 15 3 32768 = true := by decide +kernel
theorem p14 : P T 16 3 65536 = true := by decide +kernel
theorem p16 : P T 16 3 131072 = true := by decide +kernel
theorem p17 : P T 16 2 196608 = true := by decide +kernel
theorem p20 : P T 16 3 262144 = true := by decide +kernel
theorem p21 : P T 16 2 327680 = true := by decide +kernel
theorem p22 : P T 17 2 393216 = true := by decide +kernel
theorem p26 : P T 16 3 524288 = true := by decide +kernel
theorem p27 : P T 16 2 589824 = true := by decide +kernel
theorem p28 : P T 17 2 655360 = true := by decide +kernel
theorem p29 : P T 18 2 786432 = true := by decide +kernel
theorem p34 : P T 16 3 1048576 = true := by decide +kernel
theorem p35 : P T 16 2 1114112 = true := by decide +kernel
theorem p36 : P T 17 2 1179648 = true := by decide +kernel
theorem p37 : P T 18 2 1310720 = true := by decide +kernel
theorem p38 : P T 19 2 1572864 = true := by decide +kernel
theorem p8 : P T 13 4 0 = true := P_succ_true T 12 3 0 p9 p10
theorem p7 : P T 14 4 0 = true := P_succ_true T 13 3 0 p8 p11
theorem p6 : P T 15 4 0 = true := P_succ_true T 14 3 0 p7 p12
theorem p5 : P T 16 4 0 = true := P_succ_true T 15 3 0 p6 p13
theorem p4 : P T 17 4 0 = true := P_succ_true T 16 3 0 p5 p14
theorem p15 : P T 17 3 131072 = true := P_succ_true T 16 2 131072 p16 p17
theorem p3 : P T 18 4 0 = true := P_succ_true T 17 3 0 p4 p15
theorem p19 : P T 17 3 262144 = true := P_succ_true T 16 2 262144 p20 p21
theorem p18 : P T 18 3 262144 = true := P_succ_true T 17 2 262144 p19 p22
theorem p2 : P T 19 4 0 = true := P_succ_true T 18 3 0 p3 p18
theorem p25 : P T 17 3 524288 = true := P_succ_true T 16 2 524288 p26 p27
theorem p24 : P T 18 3 524288 = true := P_succ_true T 17 2 524288 p25 p28
theorem p23 : P T 19 3 524288 = true := P_succ_true T 18 2 524288 p24 p29
theorem p1 : P T 20 4 0 = true := P_succ_true T 19 3 0 p2 p23
theorem p33 : P T 17 3 1048576 = true := P_succ_true T 16 2 1048576 p34 p35
theorem p32 : P T 18 3 1048576 = true := P_succ_true T 17 2 1048576 p33 p36
theorem p31 : P T 19 3 1048576 = true := P_succ_true T 18 2 1048576 p32 p37
theorem p30 : P T 20 3 1048576 = true := P_succ_true T 19 2 1048576 p31 p38
theorem p0 : P T 21 4 0 = true := P_succ_true T 20 3 0 p1 p30
end XC_21_8_3_4_16
theorem C_21_8_3_4_16 : CovCheck.ok 21 8 3 4 16 XC_21_8_3_4_16.BL = true := ok_of 21 8 3 4 16 XC_21_8_3_4_16.BL XC_21_8_3_4_16.wfp XC_21_8_3_4_16.p0
#print axioms C_21_8_3_4_16
