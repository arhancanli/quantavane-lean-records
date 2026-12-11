import CovSplit
open CovCheck
namespace XC_17_10_8_11_17
def BL : List (List Nat) :=
  [[1,2,3,4,6,7,10,11,14,15],
  [1,2,4,5,6,7,9,12,14,16],
  [1,2,4,7,8,9,11,13,15,16],
  [1,2,5,9,10,12,13,14,15,17],
  [1,2,6,8,10,11,12,13,16,17],
  [1,3,4,5,6,8,9,15,16,17],
  [1,3,4,5,7,8,10,12,13,17],
  [1,3,4,9,11,12,13,14,16,17],
  [1,3,5,6,7,10,11,14,15,16],
  [1,3,6,7,8,9,10,11,14,15],
  [2,3,4,5,9,10,11,12,15,16],
  [2,3,4,6,8,9,10,13,14,16],
  [2,3,5,6,7,9,11,12,13,17],
  [2,3,7,8,12,13,14,15,16,17],
  [4,5,6,8,11,12,13,14,15,17],
  [4,5,7,8,9,10,11,14,16,17],
  [4,6,7,9,10,12,13,15,16,17]]
noncomputable def T : Nat → Bool := fun S => anyL (fun B => hit 17 8 11 S B) (BL.map mask)
theorem wfp : (lenL BL == 17 && allL (wf 17 10) BL) = true := by decide +kernel
theorem p3 : P T 14 11 0 = true := by decide +kernel
theorem p5 : P T 13 10 16384 = true := by decide +kernel
theorem p6 : P T 13 9 24576 = true := by decide +kernel
theorem p9 : P T 13 10 32768 = true := by decide +kernel
theorem p10 : P T 13 9 40960 = true := by decide +kernel
theorem p12 : P T 13 9 49152 = true := by decide +kernel
theorem p14 : P T 12 8 57344 = true := by decide +kernel
theorem p16 : P T 11 7 61440 = true := by decide +kernel
theorem p17 : P T 11 6 63488 = true := by decide +kernel
theorem p21 : P T 13 10 65536 = true := by decide +kernel
theorem p22 : P T 13 9 73728 = true := by decide +kernel
theorem p24 : P T 13 9 81920 = true := by decide +kernel
theorem p26 : P T 12 8 90112 = true := by decide +kernel
theorem p28 : P T 11 7 94208 = true := by decide +kernel
theorem p29 : P T 11 6 96256 = true := by decide +kernel
theorem p32 : P T 13 9 98304 = true := by decide +kernel
theorem p34 : P T 12 8 106496 = true := by decide +kernel
theorem p36 : P T 11 7 110592 = true := by decide +kernel
theorem p37 : P T 11 6 112640 = true := by decide +kernel
theorem p40 : P T 12 8 114688 = true := by decide +kernel
theorem p42 : P T 11 7 118784 = true := by decide +kernel
theorem p43 : P T 11 6 120832 = true := by decide +kernel
theorem p46 : P T 11 7 122880 = true := by decide +kernel
theorem p47 : P T 11 6 124928 = true := by decide +kernel
theorem p49 : P T 11 6 126976 = true := by decide +kernel
theorem p50 : P T 11 5 129024 = true := by decide +kernel
theorem p4 : P T 14 10 16384 = true := P_succ_true T 13 9 16384 p5 p6
theorem p2 : P T 15 11 0 = true := P_succ_true T 14 10 0 p3 p4
theorem p8 : P T 14 10 32768 = true := P_succ_true T 13 9 32768 p9 p10
theorem p15 : P T 12 7 61440 = true := P_succ_true T 11 6 61440 p16 p17
theorem p13 : P T 13 8 57344 = true := P_succ_true T 12 7 57344 p14 p15
theorem p11 : P T 14 9 49152 = true := P_succ_true T 13 8 49152 p12 p13
theorem p7 : P T 15 10 32768 = true := P_succ_true T 14 9 32768 p8 p11
theorem p1 : P T 16 11 0 = true := P_succ_true T 15 10 0 p2 p7
theorem p20 : P T 14 10 65536 = true := P_succ_true T 13 9 65536 p21 p22
theorem p27 : P T 12 7 94208 = true := P_succ_true T 11 6 94208 p28 p29
theorem p25 : P T 13 8 90112 = true := P_succ_true T 12 7 90112 p26 p27
theorem p23 : P T 14 9 81920 = true := P_succ_true T 13 8 81920 p24 p25
theorem p19 : P T 15 10 65536 = true := P_succ_true T 14 9 65536 p20 p23
theorem p35 : P T 12 7 110592 = true := P_succ_true T 11 6 110592 p36 p37
theorem p33 : P T 13 8 106496 = true := P_succ_true T 12 7 106496 p34 p35
theorem p31 : P T 14 9 98304 = true := P_succ_true T 13 8 98304 p32 p33
theorem p41 : P T 12 7 118784 = true := P_succ_true T 11 6 118784 p42 p43
theorem p39 : P T 13 8 114688 = true := P_succ_true T 12 7 114688 p40 p41
theorem p45 : P T 12 7 122880 = true := P_succ_true T 11 6 122880 p46 p47
theorem p48 : P T 12 6 126976 = true := P_succ_true T 11 5 126976 p49 p50
theorem p44 : P T 13 7 122880 = true := P_succ_true T 12 6 122880 p45 p48
theorem p38 : P T 14 8 114688 = true := P_succ_true T 13 7 114688 p39 p44
theorem p30 : P T 15 9 98304 = true := P_succ_true T 14 8 98304 p31 p38
theorem p18 : P T 16 10 65536 = true := P_succ_true T 15 9 65536 p19 p30
theorem p0 : P T 17 11 0 = true := P_succ_true T 16 10 0 p1 p18
end XC_17_10_8_11_17
theorem C_17_10_8_11_17 : CovCheck.ok 17 10 8 11 17 XC_17_10_8_11_17.BL = true := ok_of 17 10 8 11 17 XC_17_10_8_11_17.BL XC_17_10_8_11_17.wfp XC_17_10_8_11_17.p0
#print axioms C_17_10_8_11_17
