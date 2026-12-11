import CovSplit
open CovCheck
namespace XC_58_23_3_30
def BL : List (List Nat) :=
  [[2,4,10,12,13,14,15,16,19,20,21,22,28,33,35,36,39,43,45,49,53,54,57],
  [1,2,6,7,12,13,16,17,20,24,26,27,30,33,45,46,47,49,50,51,52,56,57],
  [1,3,4,7,9,10,16,17,19,22,24,26,28,29,35,36,39,40,43,46,51,53,54],
  [3,5,6,7,13,14,15,21,26,28,31,32,33,34,36,37,40,43,49,51,52,56,57],
  [5,8,10,16,19,22,23,25,27,28,31,32,34,35,36,37,38,42,43,44,50,51,52],
  [4,5,11,16,18,23,27,28,31,32,34,36,37,39,42,43,48,50,51,52,53,54,55],
  [3,6,9,13,14,15,16,21,23,27,29,30,32,37,40,41,42,47,50,51,52,56,58],
  [1,2,5,6,9,12,13,15,17,20,23,24,28,29,31,34,36,42,43,45,46,50,56],
  [7,8,9,10,13,15,25,26,29,30,32,33,37,38,39,47,48,49,50,51,53,54,57],
  [1,2,7,12,15,16,17,20,23,24,26,27,32,33,37,41,42,45,46,49,51,57,58],
  [1,2,5,9,12,17,20,24,28,29,30,31,32,34,36,37,41,43,45,46,47,52,58],
  [4,7,9,11,13,15,18,19,22,26,29,30,32,33,35,37,44,47,49,50,51,55,57],
  [1,5,7,8,11,13,14,15,16,17,18,21,24,25,26,31,34,38,44,46,48,51,55],
  [3,5,7,14,21,23,26,28,30,31,33,34,36,40,41,42,43,47,49,50,51,57,58],
  [3,4,6,8,10,12,13,17,18,21,25,32,37,38,40,41,43,45,46,50,55,56,58],
  [2,3,7,8,11,12,13,15,18,20,25,26,27,28,36,38,40,43,44,45,48,51,55],
  [1,2,3,6,11,19,20,21,22,24,32,35,37,39,40,41,44,48,50,53,54,56,58],
  [4,6,7,8,9,13,19,22,23,25,26,29,33,35,38,41,42,48,49,52,56,57,58],
  [6,7,9,10,11,13,18,23,26,29,33,39,41,42,44,49,52,53,54,55,56,57,58],
  [1,3,4,5,10,13,15,17,19,22,24,27,31,33,34,35,39,40,46,49,53,54,57],
  [1,8,9,11,14,17,18,21,24,25,27,28,29,33,36,38,43,44,46,48,49,55,57],
  [1,2,3,4,10,11,12,14,15,17,20,21,23,24,30,40,42,44,45,46,47,48,52],
  [6,11,12,14,15,17,19,22,32,35,37,39,41,44,45,46,48,50,51,53,54,56,58],
  [1,3,8,12,14,18,19,22,23,24,25,30,35,38,39,40,42,45,47,52,53,54,55],
  [1,2,4,6,8,10,11,13,14,15,18,20,24,25,32,37,38,41,50,51,55,56,58],
  [2,3,5,8,9,11,12,16,18,20,25,29,31,33,34,38,40,44,45,48,49,55,57],
  [4,5,6,8,13,16,25,27,28,30,31,34,36,38,39,41,43,44,47,53,54,56,58],
  [5,6,10,11,15,16,18,19,22,27,28,30,31,34,35,36,41,43,47,48,55,56,58],
  [2,4,5,7,9,10,12,14,19,20,21,22,26,27,29,31,34,35,39,45,51,53,54],
  [2,8,11,15,17,18,19,20,21,22,23,25,30,35,38,39,42,46,47,52,53,54,55]]
noncomputable def T : Nat → Bool := fun S => anyL (fun B => hit 58 3 3 S B) (BL.map mask)
theorem wfp : (lenL BL == 30 && allL (wf 58 23) BL) = true := by decide +kernel
theorem p36 : P T 22 3 0 = true := by decide +kernel
theorem p37 : P T 22 2 4194304 = true := by decide +kernel
theorem p38 : P T 23 2 8388608 = true := by decide +kernel
theorem p39 : P T 24 2 16777216 = true := by decide +kernel
theorem p40 : P T 25 2 33554432 = true := by decide +kernel
theorem p41 : P T 26 2 67108864 = true := by decide +kernel
theorem p42 : P T 27 2 134217728 = true := by decide +kernel
theorem p43 : P T 28 2 268435456 = true := by decide +kernel
theorem p44 : P T 29 2 536870912 = true := by decide +kernel
theorem p45 : P T 30 2 1073741824 = true := by decide +kernel
theorem p46 : P T 31 2 2147483648 = true := by decide +kernel
theorem p47 : P T 32 2 4294967296 = true := by decide +kernel
theorem p48 : P T 33 2 8589934592 = true := by decide +kernel
theorem p49 : P T 34 2 17179869184 = true := by decide +kernel
theorem p50 : P T 35 2 34359738368 = true := by decide +kernel
theorem p51 : P T 36 2 68719476736 = true := by decide +kernel
theorem p52 : P T 37 2 137438953472 = true := by decide +kernel
theorem p53 : P T 38 2 274877906944 = true := by decide +kernel
theorem p54 : P T 39 2 549755813888 = true := by decide +kernel
theorem p55 : P T 40 2 1099511627776 = true := by decide +kernel
theorem p56 : P T 41 2 2199023255552 = true := by decide +kernel
theorem p57 : P T 42 2 4398046511104 = true := by decide +kernel
theorem p58 : P T 43 2 8796093022208 = true := by decide +kernel
theorem p59 : P T 44 2 17592186044416 = true := by decide +kernel
theorem p60 : P T 45 2 35184372088832 = true := by decide +kernel
theorem p61 : P T 46 2 70368744177664 = true := by decide +kernel
theorem p62 : P T 47 2 140737488355328 = true := by decide +kernel
theorem p63 : P T 48 2 281474976710656 = true := by decide +kernel
theorem p64 : P T 49 2 562949953421312 = true := by decide +kernel
theorem p65 : P T 50 2 1125899906842624 = true := by decide +kernel
theorem p66 : P T 51 2 2251799813685248 = true := by decide +kernel
theorem p67 : P T 52 2 4503599627370496 = true := by decide +kernel
theorem p68 : P T 53 2 9007199254740992 = true := by decide +kernel
theorem p69 : P T 54 2 18014398509481984 = true := by decide +kernel
theorem p70 : P T 55 2 36028797018963968 = true := by decide +kernel
theorem p71 : P T 56 2 72057594037927936 = true := by decide +kernel
theorem p72 : P T 57 2 144115188075855872 = true := by decide +kernel
theorem p35 : P T 23 3 0 = true := P_succ_true T 22 2 0 p36 p37
theorem p34 : P T 24 3 0 = true := P_succ_true T 23 2 0 p35 p38
theorem p33 : P T 25 3 0 = true := P_succ_true T 24 2 0 p34 p39
theorem p32 : P T 26 3 0 = true := P_succ_true T 25 2 0 p33 p40
theorem p31 : P T 27 3 0 = true := P_succ_true T 26 2 0 p32 p41
theorem p30 : P T 28 3 0 = true := P_succ_true T 27 2 0 p31 p42
theorem p29 : P T 29 3 0 = true := P_succ_true T 28 2 0 p30 p43
theorem p28 : P T 30 3 0 = true := P_succ_true T 29 2 0 p29 p44
theorem p27 : P T 31 3 0 = true := P_succ_true T 30 2 0 p28 p45
theorem p26 : P T 32 3 0 = true := P_succ_true T 31 2 0 p27 p46
theorem p25 : P T 33 3 0 = true := P_succ_true T 32 2 0 p26 p47
theorem p24 : P T 34 3 0 = true := P_succ_true T 33 2 0 p25 p48
theorem p23 : P T 35 3 0 = true := P_succ_true T 34 2 0 p24 p49
theorem p22 : P T 36 3 0 = true := P_succ_true T 35 2 0 p23 p50
theorem p21 : P T 37 3 0 = true := P_succ_true T 36 2 0 p22 p51
theorem p20 : P T 38 3 0 = true := P_succ_true T 37 2 0 p21 p52
theorem p19 : P T 39 3 0 = true := P_succ_true T 38 2 0 p20 p53
theorem p18 : P T 40 3 0 = true := P_succ_true T 39 2 0 p19 p54
theorem p17 : P T 41 3 0 = true := P_succ_true T 40 2 0 p18 p55
theorem p16 : P T 42 3 0 = true := P_succ_true T 41 2 0 p17 p56
theorem p15 : P T 43 3 0 = true := P_succ_true T 42 2 0 p16 p57
theorem p14 : P T 44 3 0 = true := P_succ_true T 43 2 0 p15 p58
theorem p13 : P T 45 3 0 = true := P_succ_true T 44 2 0 p14 p59
theorem p12 : P T 46 3 0 = true := P_succ_true T 45 2 0 p13 p60
theorem p11 : P T 47 3 0 = true := P_succ_true T 46 2 0 p12 p61
theorem p10 : P T 48 3 0 = true := P_succ_true T 47 2 0 p11 p62
theorem p9 : P T 49 3 0 = true := P_succ_true T 48 2 0 p10 p63
theorem p8 : P T 50 3 0 = true := P_succ_true T 49 2 0 p9 p64
theorem p7 : P T 51 3 0 = true := P_succ_true T 50 2 0 p8 p65
theorem p6 : P T 52 3 0 = true := P_succ_true T 51 2 0 p7 p66
theorem p5 : P T 53 3 0 = true := P_succ_true T 52 2 0 p6 p67
theorem p4 : P T 54 3 0 = true := P_succ_true T 53 2 0 p5 p68
theorem p3 : P T 55 3 0 = true := P_succ_true T 54 2 0 p4 p69
theorem p2 : P T 56 3 0 = true := P_succ_true T 55 2 0 p3 p70
theorem p1 : P T 57 3 0 = true := P_succ_true T 56 2 0 p2 p71
theorem p0 : P T 58 3 0 = true := P_succ_true T 57 2 0 p1 p72
end XC_58_23_3_30
theorem C_58_23_3_30 : CovCheck.ok 58 23 3 3 30 XC_58_23_3_30.BL = true := ok_of 58 23 3 3 30 XC_58_23_3_30.BL XC_58_23_3_30.wfp XC_58_23_3_30.p0
#print axioms C_58_23_3_30
