import S0
import S1
open CovCheck
namespace XC_21_7_5_11_14
theorem p5 : P T 16 11 0 = true := P_succ_true T 15 10 0 p6 p7
theorem p8 : P T 16 10 65536 = true := P_succ_true T 15 9 65536 p9 p10
theorem p4 : P T 17 11 0 = true := P_succ_true T 16 10 0 p5 p8
theorem p12 : P T 16 10 131072 = true := P_succ_true T 15 9 131072 p13 p14
theorem p15 : P T 16 9 196608 = true := P_succ_true T 15 8 196608 p16 p17
theorem p11 : P T 17 10 131072 = true := P_succ_true T 16 9 131072 p12 p15
theorem p3 : P T 18 11 0 = true := P_succ_true T 17 10 0 p4 p11
theorem p20 : P T 16 10 262144 = true := P_succ_true T 15 9 262144 p21 p22
theorem p23 : P T 16 9 327680 = true := P_succ_true T 15 8 327680 p24 p25
theorem p19 : P T 17 10 262144 = true := P_succ_true T 16 9 262144 p20 p23
theorem p27 : P T 16 9 393216 = true := P_succ_true T 15 8 393216 p28 p29
theorem p30 : P T 16 8 458752 = true := P_succ_true T 15 7 458752 p31 p32
theorem p26 : P T 17 9 393216 = true := P_succ_true T 16 8 393216 p27 p30
theorem p18 : P T 18 10 262144 = true := P_succ_true T 17 9 262144 p19 p26
theorem p2 : P T 19 11 0 = true := P_succ_true T 18 10 0 p3 p18
theorem p36 : P T 16 10 524288 = true := P_succ_true T 15 9 524288 p37 p38
theorem p39 : P T 16 9 589824 = true := P_succ_true T 15 8 589824 p40 p41
theorem p35 : P T 17 10 524288 = true := P_succ_true T 16 9 524288 p36 p39
theorem p43 : P T 16 9 655360 = true := P_succ_true T 15 8 655360 p44 p45
theorem p46 : P T 16 8 720896 = true := P_succ_true T 15 7 720896 p47 p48
theorem p42 : P T 17 9 655360 = true := P_succ_true T 16 8 655360 p43 p46
theorem p34 : P T 18 10 524288 = true := P_succ_true T 17 9 524288 p35 p42
theorem p51 : P T 16 9 786432 = true := P_succ_true T 15 8 786432 p52 p53
theorem p54 : P T 16 8 851968 = true := P_succ_true T 15 7 851968 p55 p56
theorem p50 : P T 17 9 786432 = true := P_succ_true T 16 8 786432 p51 p54
theorem p58 : P T 16 8 917504 = true := P_succ_true T 15 7 917504 p59 p60
theorem p61 : P T 16 7 983040 = true := P_succ_true T 15 6 983040 p62 p63
theorem p57 : P T 17 8 917504 = true := P_succ_true T 16 7 917504 p58 p61
theorem p49 : P T 18 9 786432 = true := P_succ_true T 17 8 786432 p50 p57
theorem p33 : P T 19 10 524288 = true := P_succ_true T 18 9 524288 p34 p49
theorem p1 : P T 20 11 0 = true := P_succ_true T 19 10 0 p2 p33
theorem p68 : P T 16 10 1048576 = true := P_succ_true T 15 9 1048576 p69 p70
theorem p71 : P T 16 9 1114112 = true := P_succ_true T 15 8 1114112 p72 p73
theorem p67 : P T 17 10 1048576 = true := P_succ_true T 16 9 1048576 p68 p71
theorem p75 : P T 16 9 1179648 = true := P_succ_true T 15 8 1179648 p76 p77
theorem p78 : P T 16 8 1245184 = true := P_succ_true T 15 7 1245184 p79 p80
theorem p74 : P T 17 9 1179648 = true := P_succ_true T 16 8 1179648 p75 p78
theorem p66 : P T 18 10 1048576 = true := P_succ_true T 17 9 1048576 p67 p74
theorem p83 : P T 16 9 1310720 = true := P_succ_true T 15 8 1310720 p84 p85
theorem p86 : P T 16 8 1376256 = true := P_succ_true T 15 7 1376256 p87 p88
theorem p82 : P T 17 9 1310720 = true := P_succ_true T 16 8 1310720 p83 p86
theorem p90 : P T 16 8 1441792 = true := P_succ_true T 15 7 1441792 p91 p92
theorem p93 : P T 16 7 1507328 = true := P_succ_true T 15 6 1507328 p94 p95
theorem p89 : P T 17 8 1441792 = true := P_succ_true T 16 7 1441792 p90 p93
theorem p81 : P T 18 9 1310720 = true := P_succ_true T 17 8 1310720 p82 p89
theorem p65 : P T 19 10 1048576 = true := P_succ_true T 18 9 1048576 p66 p81
theorem p99 : P T 16 9 1572864 = true := P_succ_true T 15 8 1572864 p100 p101
theorem p102 : P T 16 8 1638400 = true := P_succ_true T 15 7 1638400 p103 p104
theorem p98 : P T 17 9 1572864 = true := P_succ_true T 16 8 1572864 p99 p102
theorem p106 : P T 16 8 1703936 = true := P_succ_true T 15 7 1703936 p107 p108
theorem p109 : P T 16 7 1769472 = true := P_succ_true T 15 6 1769472 p110 p111
theorem p105 : P T 17 8 1703936 = true := P_succ_true T 16 7 1703936 p106 p109
theorem p97 : P T 18 9 1572864 = true := P_succ_true T 17 8 1572864 p98 p105
theorem p114 : P T 16 8 1835008 = true := P_succ_true T 15 7 1835008 p115 p116
theorem p117 : P T 16 7 1900544 = true := P_succ_true T 15 6 1900544 p118 p119
theorem p113 : P T 17 8 1835008 = true := P_succ_true T 16 7 1835008 p114 p117
theorem p121 : P T 16 7 1966080 = true := P_succ_true T 15 6 1966080 p122 p123
theorem p124 : P T 16 6 2031616 = true := P_succ_true T 15 5 2031616 p125 p126
theorem p120 : P T 17 7 1966080 = true := P_succ_true T 16 6 1966080 p121 p124
theorem p112 : P T 18 8 1835008 = true := P_succ_true T 17 7 1835008 p113 p120
theorem p96 : P T 19 9 1572864 = true := P_succ_true T 18 8 1572864 p97 p112
theorem p64 : P T 20 10 1048576 = true := P_succ_true T 19 9 1048576 p65 p96
theorem p0 : P T 21 11 0 = true := P_succ_true T 20 10 0 p1 p64
theorem topm : P (fun S => anyL (fun B => hit 21 5 11 S B) (BL.map mask)) 21 11 0 = true := by rw [hMS]; exact p0
end XC_21_7_5_11_14
theorem C_21_7_5_11_14 : CovCheck.ok 21 7 5 11 14 XC_21_7_5_11_14.BL = true := ok_of 21 7 5 11 14 XC_21_7_5_11_14.BL XC_21_7_5_11_14.wfp XC_21_7_5_11_14.topm
#print axioms C_21_7_5_11_14
