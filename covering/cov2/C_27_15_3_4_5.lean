import CovSplit
open CovCheck
namespace XC_27_15_3_4_5
def BL : List (List Nat) :=
  [[1,2,3,4,5,7,8,14,15,16,17,20,24,26,27],
  [1,6,9,10,11,12,13,18,19,21,22,23,24,25,27],
  [2,3,4,5,7,8,9,12,14,15,16,17,20,21,25],
  [2,6,7,9,10,11,13,15,17,18,19,20,22,23,26],
  [3,4,5,6,8,10,11,13,14,16,18,19,22,23,26]]
noncomputable def T : Nat → Bool := fun S => anyL (fun B => hit 27 3 4 S B) (BL.map mask)
theorem wfp : (lenL BL == 5 && allL (wf 27 15) BL) = true := by decide +kernel
theorem p12 : P T 15 4 0 = true := by decide +kernel
theorem p13 : P T 15 3 32768 = true := by decide +kernel
theorem p14 : P T 16 3 65536 = true := by decide +kernel
theorem p15 : P T 17 3 131072 = true := by decide +kernel
theorem p16 : P T 18 3 262144 = true := by decide +kernel
theorem p17 : P T 19 3 524288 = true := by decide +kernel
theorem p18 : P T 20 3 1048576 = true := by decide +kernel
theorem p19 : P T 21 3 2097152 = true := by decide +kernel
theorem p20 : P T 22 3 4194304 = true := by decide +kernel
theorem p22 : P T 22 3 8388608 = true := by decide +kernel
theorem p23 : P T 22 2 12582912 = true := by decide +kernel
theorem p26 : P T 22 3 16777216 = true := by decide +kernel
theorem p27 : P T 22 2 20971520 = true := by decide +kernel
theorem p28 : P T 23 2 25165824 = true := by decide +kernel
theorem p32 : P T 22 3 33554432 = true := by decide +kernel
theorem p33 : P T 22 2 37748736 = true := by decide +kernel
theorem p34 : P T 23 2 41943040 = true := by decide +kernel
theorem p35 : P T 24 2 50331648 = true := by decide +kernel
theorem p40 : P T 22 3 67108864 = true := by decide +kernel
theorem p41 : P T 22 2 71303168 = true := by decide +kernel
theorem p42 : P T 23 2 75497472 = true := by decide +kernel
theorem p43 : P T 24 2 83886080 = true := by decide +kernel
theorem p44 : P T 25 2 100663296 = true := by decide +kernel
theorem p11 : P T 16 4 0 = true := P_succ_true T 15 3 0 p12 p13
theorem p10 : P T 17 4 0 = true := P_succ_true T 16 3 0 p11 p14
theorem p9 : P T 18 4 0 = true := P_succ_true T 17 3 0 p10 p15
theorem p8 : P T 19 4 0 = true := P_succ_true T 18 3 0 p9 p16
theorem p7 : P T 20 4 0 = true := P_succ_true T 19 3 0 p8 p17
theorem p6 : P T 21 4 0 = true := P_succ_true T 20 3 0 p7 p18
theorem p5 : P T 22 4 0 = true := P_succ_true T 21 3 0 p6 p19
theorem p4 : P T 23 4 0 = true := P_succ_true T 22 3 0 p5 p20
theorem p21 : P T 23 3 8388608 = true := P_succ_true T 22 2 8388608 p22 p23
theorem p3 : P T 24 4 0 = true := P_succ_true T 23 3 0 p4 p21
theorem p25 : P T 23 3 16777216 = true := P_succ_true T 22 2 16777216 p26 p27
theorem p24 : P T 24 3 16777216 = true := P_succ_true T 23 2 16777216 p25 p28
theorem p2 : P T 25 4 0 = true := P_succ_true T 24 3 0 p3 p24
theorem p31 : P T 23 3 33554432 = true := P_succ_true T 22 2 33554432 p32 p33
theorem p30 : P T 24 3 33554432 = true := P_succ_true T 23 2 33554432 p31 p34
theorem p29 : P T 25 3 33554432 = true := P_succ_true T 24 2 33554432 p30 p35
theorem p1 : P T 26 4 0 = true := P_succ_true T 25 3 0 p2 p29
theorem p39 : P T 23 3 67108864 = true := P_succ_true T 22 2 67108864 p40 p41
theorem p38 : P T 24 3 67108864 = true := P_succ_true T 23 2 67108864 p39 p42
theorem p37 : P T 25 3 67108864 = true := P_succ_true T 24 2 67108864 p38 p43
theorem p36 : P T 26 3 67108864 = true := P_succ_true T 25 2 67108864 p37 p44
theorem p0 : P T 27 4 0 = true := P_succ_true T 26 3 0 p1 p36
end XC_27_15_3_4_5
theorem C_27_15_3_4_5 : CovCheck.ok 27 15 3 4 5 XC_27_15_3_4_5.BL = true := ok_of 27 15 3 4 5 XC_27_15_3_4_5.BL XC_27_15_3_4_5.wfp XC_27_15_3_4_5.p0
#print axioms C_27_15_3_4_5
