import CovSplit
open CovCheck
namespace XC_37_8_2_3_15
def BL : List (List Nat) :=
  [[1,2,6,18,19,31,35,36],
  [1,5,14,18,21,23,26,31],
  [1,7,13,18,25,27,31,37],
  [2,4,6,7,14,21,27,34],
  [2,5,6,13,23,25,26,37],
  [3,4,10,12,17,28,32,33],
  [3,8,9,11,12,15,16,34],
  [3,12,20,22,24,29,30,34],
  [4,8,9,16,20,22,24,33],
  [4,8,11,15,24,29,30,33],
  [5,7,19,23,26,27,35,36],
  [8,10,17,24,28,32,33,34],
  [9,10,16,17,28,29,30,32],
  [10,11,15,17,20,22,28,32],
  [13,14,19,21,25,35,36,37]]
noncomputable def T : Nat → Bool := fun S => anyL (fun B => hit 37 2 3 S B) (BL.map mask)
theorem wfp : (lenL BL == 15 && allL (wf 37 8) BL) = true := by decide +kernel
theorem p23 : P T 14 3 0 = true := by decide +kernel
theorem p24 : P T 14 2 16384 = true := by decide +kernel
theorem p25 : P T 15 2 32768 = true := by decide +kernel
theorem p26 : P T 16 2 65536 = true := by decide +kernel
theorem p27 : P T 17 2 131072 = true := by decide +kernel
theorem p28 : P T 18 2 262144 = true := by decide +kernel
theorem p29 : P T 19 2 524288 = true := by decide +kernel
theorem p30 : P T 20 2 1048576 = true := by decide +kernel
theorem p31 : P T 21 2 2097152 = true := by decide +kernel
theorem p32 : P T 22 2 4194304 = true := by decide +kernel
theorem p33 : P T 23 2 8388608 = true := by decide +kernel
theorem p34 : P T 24 2 16777216 = true := by decide +kernel
theorem p35 : P T 25 2 33554432 = true := by decide +kernel
theorem p36 : P T 26 2 67108864 = true := by decide +kernel
theorem p37 : P T 27 2 134217728 = true := by decide +kernel
theorem p39 : P T 27 2 268435456 = true := by decide +kernel
theorem p40 : P T 27 1 402653184 = true := by decide +kernel
theorem p43 : P T 27 2 536870912 = true := by decide +kernel
theorem p44 : P T 27 1 671088640 = true := by decide +kernel
theorem p45 : P T 28 1 805306368 = true := by decide +kernel
theorem p49 : P T 27 2 1073741824 = true := by decide +kernel
theorem p50 : P T 27 1 1207959552 = true := by decide +kernel
theorem p51 : P T 28 1 1342177280 = true := by decide +kernel
theorem p52 : P T 29 1 1610612736 = true := by decide +kernel
theorem p57 : P T 27 2 2147483648 = true := by decide +kernel
theorem p58 : P T 27 1 2281701376 = true := by decide +kernel
theorem p59 : P T 28 1 2415919104 = true := by decide +kernel
theorem p60 : P T 29 1 2684354560 = true := by decide +kernel
theorem p61 : P T 30 1 3221225472 = true := by decide +kernel
theorem p67 : P T 27 2 4294967296 = true := by decide +kernel
theorem p68 : P T 27 1 4429185024 = true := by decide +kernel
theorem p69 : P T 28 1 4563402752 = true := by decide +kernel
theorem p70 : P T 29 1 4831838208 = true := by decide +kernel
theorem p71 : P T 30 1 5368709120 = true := by decide +kernel
theorem p72 : P T 31 1 6442450944 = true := by decide +kernel
theorem p79 : P T 27 2 8589934592 = true := by decide +kernel
theorem p80 : P T 27 1 8724152320 = true := by decide +kernel
theorem p81 : P T 28 1 8858370048 = true := by decide +kernel
theorem p82 : P T 29 1 9126805504 = true := by decide +kernel
theorem p83 : P T 30 1 9663676416 = true := by decide +kernel
theorem p84 : P T 31 1 10737418240 = true := by decide +kernel
theorem p85 : P T 32 1 12884901888 = true := by decide +kernel
theorem p93 : P T 27 2 17179869184 = true := by decide +kernel
theorem p94 : P T 27 1 17314086912 = true := by decide +kernel
theorem p95 : P T 28 1 17448304640 = true := by decide +kernel
theorem p96 : P T 29 1 17716740096 = true := by decide +kernel
theorem p97 : P T 30 1 18253611008 = true := by decide +kernel
theorem p98 : P T 31 1 19327352832 = true := by decide +kernel
theorem p99 : P T 32 1 21474836480 = true := by decide +kernel
theorem p100 : P T 33 1 25769803776 = true := by decide +kernel
theorem p109 : P T 27 2 34359738368 = true := by decide +kernel
theorem p110 : P T 27 1 34493956096 = true := by decide +kernel
theorem p111 : P T 28 1 34628173824 = true := by decide +kernel
theorem p112 : P T 29 1 34896609280 = true := by decide +kernel
theorem p113 : P T 30 1 35433480192 = true := by decide +kernel
theorem p114 : P T 31 1 36507222016 = true := by decide +kernel
theorem p115 : P T 32 1 38654705664 = true := by decide +kernel
theorem p116 : P T 33 1 42949672960 = true := by decide +kernel
theorem p117 : P T 34 1 51539607552 = true := by decide +kernel
theorem p127 : P T 27 2 68719476736 = true := by decide +kernel
theorem p128 : P T 27 1 68853694464 = true := by decide +kernel
theorem p129 : P T 28 1 68987912192 = true := by decide +kernel
theorem p130 : P T 29 1 69256347648 = true := by decide +kernel
theorem p131 : P T 30 1 69793218560 = true := by decide +kernel
theorem p132 : P T 31 1 70866960384 = true := by decide +kernel
theorem p133 : P T 32 1 73014444032 = true := by decide +kernel
theorem p134 : P T 33 1 77309411328 = true := by decide +kernel
theorem p135 : P T 34 1 85899345920 = true := by decide +kernel
theorem p136 : P T 35 1 103079215104 = true := by decide +kernel
theorem p22 : P T 15 3 0 = true := P_succ_true T 14 2 0 p23 p24
theorem p21 : P T 16 3 0 = true := P_succ_true T 15 2 0 p22 p25
theorem p20 : P T 17 3 0 = true := P_succ_true T 16 2 0 p21 p26
theorem p19 : P T 18 3 0 = true := P_succ_true T 17 2 0 p20 p27
theorem p18 : P T 19 3 0 = true := P_succ_true T 18 2 0 p19 p28
theorem p17 : P T 20 3 0 = true := P_succ_true T 19 2 0 p18 p29
theorem p16 : P T 21 3 0 = true := P_succ_true T 20 2 0 p17 p30
theorem p15 : P T 22 3 0 = true := P_succ_true T 21 2 0 p16 p31
theorem p14 : P T 23 3 0 = true := P_succ_true T 22 2 0 p15 p32
theorem p13 : P T 24 3 0 = true := P_succ_true T 23 2 0 p14 p33
theorem p12 : P T 25 3 0 = true := P_succ_true T 24 2 0 p13 p34
theorem p11 : P T 26 3 0 = true := P_succ_true T 25 2 0 p12 p35
theorem p10 : P T 27 3 0 = true := P_succ_true T 26 2 0 p11 p36
theorem p9 : P T 28 3 0 = true := P_succ_true T 27 2 0 p10 p37
theorem p38 : P T 28 2 268435456 = true := P_succ_true T 27 1 268435456 p39 p40
theorem p8 : P T 29 3 0 = true := P_succ_true T 28 2 0 p9 p38
theorem p42 : P T 28 2 536870912 = true := P_succ_true T 27 1 536870912 p43 p44
theorem p41 : P T 29 2 536870912 = true := P_succ_true T 28 1 536870912 p42 p45
theorem p7 : P T 30 3 0 = true := P_succ_true T 29 2 0 p8 p41
theorem p48 : P T 28 2 1073741824 = true := P_succ_true T 27 1 1073741824 p49 p50
theorem p47 : P T 29 2 1073741824 = true := P_succ_true T 28 1 1073741824 p48 p51
theorem p46 : P T 30 2 1073741824 = true := P_succ_true T 29 1 1073741824 p47 p52
theorem p6 : P T 31 3 0 = true := P_succ_true T 30 2 0 p7 p46
theorem p56 : P T 28 2 2147483648 = true := P_succ_true T 27 1 2147483648 p57 p58
theorem p55 : P T 29 2 2147483648 = true := P_succ_true T 28 1 2147483648 p56 p59
theorem p54 : P T 30 2 2147483648 = true := P_succ_true T 29 1 2147483648 p55 p60
theorem p53 : P T 31 2 2147483648 = true := P_succ_true T 30 1 2147483648 p54 p61
theorem p5 : P T 32 3 0 = true := P_succ_true T 31 2 0 p6 p53
theorem p66 : P T 28 2 4294967296 = true := P_succ_true T 27 1 4294967296 p67 p68
theorem p65 : P T 29 2 4294967296 = true := P_succ_true T 28 1 4294967296 p66 p69
theorem p64 : P T 30 2 4294967296 = true := P_succ_true T 29 1 4294967296 p65 p70
theorem p63 : P T 31 2 4294967296 = true := P_succ_true T 30 1 4294967296 p64 p71
theorem p62 : P T 32 2 4294967296 = true := P_succ_true T 31 1 4294967296 p63 p72
theorem p4 : P T 33 3 0 = true := P_succ_true T 32 2 0 p5 p62
theorem p78 : P T 28 2 8589934592 = true := P_succ_true T 27 1 8589934592 p79 p80
theorem p77 : P T 29 2 8589934592 = true := P_succ_true T 28 1 8589934592 p78 p81
theorem p76 : P T 30 2 8589934592 = true := P_succ_true T 29 1 8589934592 p77 p82
theorem p75 : P T 31 2 8589934592 = true := P_succ_true T 30 1 8589934592 p76 p83
theorem p74 : P T 32 2 8589934592 = true := P_succ_true T 31 1 8589934592 p75 p84
theorem p73 : P T 33 2 8589934592 = true := P_succ_true T 32 1 8589934592 p74 p85
theorem p3 : P T 34 3 0 = true := P_succ_true T 33 2 0 p4 p73
theorem p92 : P T 28 2 17179869184 = true := P_succ_true T 27 1 17179869184 p93 p94
theorem p91 : P T 29 2 17179869184 = true := P_succ_true T 28 1 17179869184 p92 p95
theorem p90 : P T 30 2 17179869184 = true := P_succ_true T 29 1 17179869184 p91 p96
theorem p89 : P T 31 2 17179869184 = true := P_succ_true T 30 1 17179869184 p90 p97
theorem p88 : P T 32 2 17179869184 = true := P_succ_true T 31 1 17179869184 p89 p98
theorem p87 : P T 33 2 17179869184 = true := P_succ_true T 32 1 17179869184 p88 p99
theorem p86 : P T 34 2 17179869184 = true := P_succ_true T 33 1 17179869184 p87 p100
theorem p2 : P T 35 3 0 = true := P_succ_true T 34 2 0 p3 p86
theorem p108 : P T 28 2 34359738368 = true := P_succ_true T 27 1 34359738368 p109 p110
theorem p107 : P T 29 2 34359738368 = true := P_succ_true T 28 1 34359738368 p108 p111
theorem p106 : P T 30 2 34359738368 = true := P_succ_true T 29 1 34359738368 p107 p112
theorem p105 : P T 31 2 34359738368 = true := P_succ_true T 30 1 34359738368 p106 p113
theorem p104 : P T 32 2 34359738368 = true := P_succ_true T 31 1 34359738368 p105 p114
theorem p103 : P T 33 2 34359738368 = true := P_succ_true T 32 1 34359738368 p104 p115
theorem p102 : P T 34 2 34359738368 = true := P_succ_true T 33 1 34359738368 p103 p116
theorem p101 : P T 35 2 34359738368 = true := P_succ_true T 34 1 34359738368 p102 p117
theorem p1 : P T 36 3 0 = true := P_succ_true T 35 2 0 p2 p101
theorem p126 : P T 28 2 68719476736 = true := P_succ_true T 27 1 68719476736 p127 p128
theorem p125 : P T 29 2 68719476736 = true := P_succ_true T 28 1 68719476736 p126 p129
theorem p124 : P T 30 2 68719476736 = true := P_succ_true T 29 1 68719476736 p125 p130
theorem p123 : P T 31 2 68719476736 = true := P_succ_true T 30 1 68719476736 p124 p131
theorem p122 : P T 32 2 68719476736 = true := P_succ_true T 31 1 68719476736 p123 p132
theorem p121 : P T 33 2 68719476736 = true := P_succ_true T 32 1 68719476736 p122 p133
theorem p120 : P T 34 2 68719476736 = true := P_succ_true T 33 1 68719476736 p121 p134
theorem p119 : P T 35 2 68719476736 = true := P_succ_true T 34 1 68719476736 p120 p135
theorem p118 : P T 36 2 68719476736 = true := P_succ_true T 35 1 68719476736 p119 p136
theorem p0 : P T 37 3 0 = true := P_succ_true T 36 2 0 p1 p118
end XC_37_8_2_3_15
theorem C_37_8_2_3_15 : CovCheck.ok 37 8 2 3 15 XC_37_8_2_3_15.BL = true := ok_of 37 8 2 3 15 XC_37_8_2_3_15.BL XC_37_8_2_3_15.wfp XC_37_8_2_3_15.p0
#print axioms C_37_8_2_3_15
