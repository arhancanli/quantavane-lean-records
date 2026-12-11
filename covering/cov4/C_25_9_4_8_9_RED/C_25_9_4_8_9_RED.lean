import S0
import S1
open CovCheck
namespace XC_25_9_4_8_9_RED
theorem p3 : P T 22 8 0 = true := P_succ_true T 21 7 0 p4 p5
theorem p6 : P T 22 7 4194304 = true := P_succ_true T 21 6 4194304 p7 p8
theorem p2 : P T 23 8 0 = true := P_succ_true T 22 7 0 p3 p6
theorem p10 : P T 22 7 8388608 = true := P_succ_true T 21 6 8388608 p11 p12
theorem p13 : P T 22 6 12582912 = true := P_succ_true T 21 5 12582912 p14 p15
theorem p9 : P T 23 7 8388608 = true := P_succ_true T 22 6 8388608 p10 p13
theorem p1 : P T 24 8 0 = true := P_succ_true T 23 7 0 p2 p9
theorem p18 : P T 22 7 16777216 = true := P_succ_true T 21 6 16777216 p19 p20
theorem p21 : P T 22 6 20971520 = true := P_succ_true T 21 5 20971520 p22 p23
theorem p17 : P T 23 7 16777216 = true := P_succ_true T 22 6 16777216 p18 p21
theorem p25 : P T 22 6 25165824 = true := P_succ_true T 21 5 25165824 p26 p27
theorem p28 : P T 22 5 29360128 = true := P_succ_true T 21 4 29360128 p29 p30
theorem p24 : P T 23 6 25165824 = true := P_succ_true T 22 5 25165824 p25 p28
theorem p16 : P T 24 7 16777216 = true := P_succ_true T 23 6 16777216 p17 p24
theorem p0 : P T 25 8 0 = true := P_succ_true T 24 7 0 p1 p16
theorem topm : P (fun S => anyL (fun B => hit 25 4 8 S B) (BL.map mask)) 25 8 0 = true := by rw [hMS]; exact p0
end XC_25_9_4_8_9_RED
theorem C_25_9_4_8_9_RED : CovCheck.ok 25 9 4 8 8 XC_25_9_4_8_9_RED.BL = true := ok_of 25 9 4 8 8 XC_25_9_4_8_9_RED.BL XC_25_9_4_8_9_RED.wfp XC_25_9_4_8_9_RED.topm
#print axioms C_25_9_4_8_9_RED
