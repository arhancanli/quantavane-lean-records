import CovSplit
open CovCheck
namespace XC_17_7_4_6_17
def BL : List (List Nat) :=
  [[1,2,3,5,8,11,14],
  [1,2,3,6,12,13,15],
  [1,2,3,7,9,10,16],
  [1,4,5,6,9,10,11],
  [1,4,8,10,14,15,16],
  [1,5,7,11,12,15,17],
  [1,6,7,8,13,14,17],
  [2,4,5,12,13,16,17],
  [2,4,8,9,12,13,17],
  [2,5,6,7,8,10,15],
  [2,6,9,11,14,15,16],
  [2,7,10,11,12,13,14],
  [3,4,5,7,9,14,15],
  [3,4,6,7,8,11,16],
  [3,5,6,10,12,14,17],
  [3,8,10,11,13,15,17],
  [5,8,9,12,13,16,17]]
noncomputable def T : Nat → Bool := fun S => anyL (fun B => hit 17 4 6 S B) (BL.map mask)
theorem wfp : (lenL BL == 17 && allL (wf 17 7) BL) = true := by decide +kernel
theorem p6 : P T 11 6 0 = true := by decide +kernel
theorem p7 : P T 11 5 2048 = true := by decide +kernel
theorem p9 : P T 11 5 4096 = true := by decide +kernel
theorem p10 : P T 11 4 6144 = true := by decide +kernel
theorem p13 : P T 11 5 8192 = true := by decide +kernel
theorem p14 : P T 11 4 10240 = true := by decide +kernel
theorem p15 : P T 12 4 12288 = true := by decide +kernel
theorem p19 : P T 11 5 16384 = true := by decide +kernel
theorem p20 : P T 11 4 18432 = true := by decide +kernel
theorem p21 : P T 12 4 20480 = true := by decide +kernel
theorem p22 : P T 13 4 24576 = true := by decide +kernel
theorem p27 : P T 11 5 32768 = true := by decide +kernel
theorem p28 : P T 11 4 34816 = true := by decide +kernel
theorem p29 : P T 12 4 36864 = true := by decide +kernel
theorem p30 : P T 13 4 40960 = true := by decide +kernel
theorem p32 : P T 13 4 49152 = true := by decide +kernel
theorem p33 : P T 13 3 57344 = true := by decide +kernel
theorem p39 : P T 11 5 65536 = true := by decide +kernel
theorem p40 : P T 11 4 67584 = true := by decide +kernel
theorem p41 : P T 12 4 69632 = true := by decide +kernel
theorem p42 : P T 13 4 73728 = true := by decide +kernel
theorem p44 : P T 13 4 81920 = true := by decide +kernel
theorem p45 : P T 13 3 90112 = true := by decide +kernel
theorem p48 : P T 13 4 98304 = true := by decide +kernel
theorem p49 : P T 13 3 106496 = true := by decide +kernel
theorem p50 : P T 14 3 114688 = true := by decide +kernel
theorem p5 : P T 12 6 0 = true := P_succ_true T 11 5 0 p6 p7
theorem p8 : P T 12 5 4096 = true := P_succ_true T 11 4 4096 p9 p10
theorem p4 : P T 13 6 0 = true := P_succ_true T 12 5 0 p5 p8
theorem p12 : P T 12 5 8192 = true := P_succ_true T 11 4 8192 p13 p14
theorem p11 : P T 13 5 8192 = true := P_succ_true T 12 4 8192 p12 p15
theorem p3 : P T 14 6 0 = true := P_succ_true T 13 5 0 p4 p11
theorem p18 : P T 12 5 16384 = true := P_succ_true T 11 4 16384 p19 p20
theorem p17 : P T 13 5 16384 = true := P_succ_true T 12 4 16384 p18 p21
theorem p16 : P T 14 5 16384 = true := P_succ_true T 13 4 16384 p17 p22
theorem p2 : P T 15 6 0 = true := P_succ_true T 14 5 0 p3 p16
theorem p26 : P T 12 5 32768 = true := P_succ_true T 11 4 32768 p27 p28
theorem p25 : P T 13 5 32768 = true := P_succ_true T 12 4 32768 p26 p29
theorem p24 : P T 14 5 32768 = true := P_succ_true T 13 4 32768 p25 p30
theorem p31 : P T 14 4 49152 = true := P_succ_true T 13 3 49152 p32 p33
theorem p23 : P T 15 5 32768 = true := P_succ_true T 14 4 32768 p24 p31
theorem p1 : P T 16 6 0 = true := P_succ_true T 15 5 0 p2 p23
theorem p38 : P T 12 5 65536 = true := P_succ_true T 11 4 65536 p39 p40
theorem p37 : P T 13 5 65536 = true := P_succ_true T 12 4 65536 p38 p41
theorem p36 : P T 14 5 65536 = true := P_succ_true T 13 4 65536 p37 p42
theorem p43 : P T 14 4 81920 = true := P_succ_true T 13 3 81920 p44 p45
theorem p35 : P T 15 5 65536 = true := P_succ_true T 14 4 65536 p36 p43
theorem p47 : P T 14 4 98304 = true := P_succ_true T 13 3 98304 p48 p49
theorem p46 : P T 15 4 98304 = true := P_succ_true T 14 3 98304 p47 p50
theorem p34 : P T 16 5 65536 = true := P_succ_true T 15 4 65536 p35 p46
theorem p0 : P T 17 6 0 = true := P_succ_true T 16 5 0 p1 p34
end XC_17_7_4_6_17
theorem C_17_7_4_6_17 : CovCheck.ok 17 7 4 6 17 XC_17_7_4_6_17.BL = true := ok_of 17 7 4 6 17 XC_17_7_4_6_17.BL XC_17_7_4_6_17.wfp XC_17_7_4_6_17.p0
#print axioms C_17_7_4_6_17
