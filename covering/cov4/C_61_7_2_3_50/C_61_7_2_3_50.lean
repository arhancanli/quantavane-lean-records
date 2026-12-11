import S0
import S1
open CovCheck
namespace XC_61_7_2_3_50
theorem p5 : P T 56 3 0 = true := P_succ_true T 55 2 0 p6 p7
theorem p8 : P T 56 2 72057594037927936 = true := P_succ_true T 55 1 72057594037927936 p9 p10
theorem p4 : P T 57 3 0 = true := P_succ_true T 56 2 0 p5 p8
theorem p12 : P T 56 2 144115188075855872 = true := P_succ_true T 55 1 144115188075855872 p13 p14
theorem p11 : P T 57 2 144115188075855872 = true := P_succ_true T 56 1 144115188075855872 p12 p15
theorem p3 : P T 58 3 0 = true := P_succ_true T 57 2 0 p4 p11
theorem p18 : P T 56 2 288230376151711744 = true := P_succ_true T 55 1 288230376151711744 p19 p20
theorem p17 : P T 57 2 288230376151711744 = true := P_succ_true T 56 1 288230376151711744 p18 p21
theorem p16 : P T 58 2 288230376151711744 = true := P_succ_true T 57 1 288230376151711744 p17 p22
theorem p2 : P T 59 3 0 = true := P_succ_true T 58 2 0 p3 p16
theorem p26 : P T 56 2 576460752303423488 = true := P_succ_true T 55 1 576460752303423488 p27 p28
theorem p25 : P T 57 2 576460752303423488 = true := P_succ_true T 56 1 576460752303423488 p26 p29
theorem p24 : P T 58 2 576460752303423488 = true := P_succ_true T 57 1 576460752303423488 p25 p30
theorem p23 : P T 59 2 576460752303423488 = true := P_succ_true T 58 1 576460752303423488 p24 p31
theorem p1 : P T 60 3 0 = true := P_succ_true T 59 2 0 p2 p23
theorem p36 : P T 56 2 1152921504606846976 = true := P_succ_true T 55 1 1152921504606846976 p37 p38
theorem p35 : P T 57 2 1152921504606846976 = true := P_succ_true T 56 1 1152921504606846976 p36 p39
theorem p34 : P T 58 2 1152921504606846976 = true := P_succ_true T 57 1 1152921504606846976 p35 p40
theorem p33 : P T 59 2 1152921504606846976 = true := P_succ_true T 58 1 1152921504606846976 p34 p41
theorem p32 : P T 60 2 1152921504606846976 = true := P_succ_true T 59 1 1152921504606846976 p33 p42
theorem p0 : P T 61 3 0 = true := P_succ_true T 60 2 0 p1 p32
theorem topm : P (fun S => anyL (fun B => hit 61 2 3 S B) (BL.map mask)) 61 3 0 = true := by rw [hMS]; exact p0
end XC_61_7_2_3_50
theorem C_61_7_2_3_50 : CovCheck.ok 61 7 2 3 50 XC_61_7_2_3_50.BL = true := ok_of 61 7 2 3 50 XC_61_7_2_3_50.BL XC_61_7_2_3_50.wfp XC_61_7_2_3_50.topm
#print axioms C_61_7_2_3_50
