import CovSplit
open CovCheck
namespace XC_49_13_3_81
def BL : List (List Nat) :=
  [[6,8,13,18,19,20,25,33,37,44,46,48,49],
  [4,5,10,11,17,28,29,33,34,36,46,48,49],
  [4,7,8,10,26,27,30,31,32,33,35,36,44],
  [3,8,11,17,19,23,30,35,36,37,40,47,48],
  [4,6,7,18,26,28,35,39,40,42,45,47,48],
  [8,10,15,16,19,21,22,26,29,37,42,45,48],
  [1,4,6,9,13,16,17,19,30,34,40,42,46],
  [2,9,17,22,23,28,29,32,35,39,41,42,49],
  [2,3,4,14,17,20,27,34,37,41,44,46,47],
  [3,5,8,10,14,18,24,25,26,28,38,40,46],
  [1,3,6,10,18,23,27,29,30,32,38,43,48],
  [2,3,4,10,13,16,18,20,33,36,38,39,45],
  [3,6,10,13,16,17,22,23,25,27,35,44,45],
  [1,4,9,18,19,21,23,24,27,39,44,45,49],
  [2,5,7,8,12,19,24,27,34,37,39,43,48],
  [1,3,6,7,9,11,12,28,30,33,37,40,45],
  [2,6,9,15,27,29,31,33,34,35,37,38,45],
  [2,3,4,6,8,15,20,31,32,40,42,43,49],
  [1,4,9,10,12,15,19,22,25,33,36,43,47],
  [4,7,12,13,14,16,22,25,26,35,37,41,49],
  [3,5,13,23,26,30,31,34,41,42,44,45,48],
  [2,5,7,17,19,21,25,30,33,38,40,41,45],
  [4,5,11,14,15,18,29,30,37,39,41,43,45],
  [3,7,9,14,15,16,23,30,33,39,46,48,49],
  [1,2,12,24,26,32,33,38,42,45,46,48,49],
  [12,17,18,19,26,28,29,30,31,40,43,44,49],
  [4,6,10,14,21,23,24,33,36,37,40,41,42],
  [4,19,20,21,28,30,31,34,36,38,45,47,49],
  [21,22,27,31,33,35,40,41,43,46,47,48,49],
  [1,2,7,8,10,13,17,26,27,40,41,43,45],
  [7,12,16,19,20,22,23,38,40,41,42,43,45],
  [2,6,11,12,15,16,17,18,24,31,36,41,48],
  [1,7,8,11,15,18,23,25,27,41,42,46,47],
  [1,2,3,11,14,22,29,31,36,39,40,42,46],
  [1,7,10,11,14,16,24,31,34,40,43,45,49],
  [1,3,13,15,17,24,25,28,29,37,45,47,49],
  [3,5,6,16,17,22,26,32,33,37,39,43,47],
  [3,8,13,14,19,23,25,26,29,32,33,34,45],
  [7,12,15,20,23,29,32,36,37,40,44,45,46],
  [5,6,9,14,18,21,22,24,32,34,35,37,48],
  [1,7,11,13,17,21,22,32,36,38,39,44,48],
  [10,14,15,17,19,20,22,24,27,30,32,39,40],
  [5,9,10,12,16,27,28,30,32,41,45,46,47],
  [6,13,19,24,26,27,29,36,38,39,41,46,47],
  [4,7,15,17,21,23,24,26,34,35,38,43,46],
  [1,5,15,16,20,25,32,34,35,38,40,47,48],
  [2,8,11,14,22,23,28,33,38,43,44,45,47],
  [5,8,9,13,15,17,22,24,33,40,42,44,45],
  [1,2,16,18,22,23,26,27,28,34,36,37,40],
  [1,4,8,9,14,19,28,31,32,37,38,41,48],
  [3,6,7,9,24,25,28,32,34,36,41,43,44],
  [3,4,7,9,13,15,16,27,28,40,43,44,48],
  [1,5,12,13,14,17,18,20,23,27,31,33,35],
  [3,5,7,8,9,12,15,21,22,26,27,36,49],
  [2,8,9,16,18,21,25,29,30,35,36,43,46],
  [3,7,9,10,12,17,18,21,31,37,38,42,47],
  [8,12,13,14,15,28,30,34,35,36,38,39,42],
  [4,5,6,11,12,22,25,27,29,38,40,42,44],
  [6,7,8,14,16,17,20,21,27,28,29,38,49],
  [9,11,14,17,20,25,26,27,36,42,43,45,48],
  [2,10,11,13,21,25,27,30,32,34,37,42,49],
  [1,2,6,14,15,21,25,26,30,31,39,44,47],
  [1,5,10,20,21,28,35,37,39,42,43,44,46],
  [5,9,13,23,25,31,36,37,38,39,40,43,49],
  [9,11,16,20,22,24,26,30,31,37,38,44,46],
  [2,5,7,14,16,18,19,32,36,42,44,47,49],
  [2,3,4,12,20,21,22,23,24,25,28,30,48],
  [7,13,18,20,22,24,29,30,33,34,42,43,47],
  [6,8,9,10,11,12,20,23,26,34,39,47,49],
  [4,5,8,11,13,16,21,23,24,29,31,32,47],
  [1,5,6,8,20,22,24,30,35,36,41,45,49],
  [1,2,3,4,5,7,9,11,19,20,26,29,35],
  [3,10,11,15,18,19,22,34,35,38,41,44,49],
  [1,3,8,12,16,21,29,33,34,39,40,41,44],
  [2,5,6,7,10,13,15,19,22,23,28,31,46],
  [2,7,10,20,21,25,29,30,31,33,39,41,48],
  [9,11,13,15,18,20,21,26,28,32,33,40,41],
  [4,8,12,17,18,22,25,31,32,34,39,45,46],
  [3,11,16,19,24,25,27,28,31,33,35,39,42],
  [2,9,10,12,13,14,24,29,35,40,44,47,48],
  [3,6,11,12,13,14,19,21,32,35,43,45,46]]
noncomputable def T : Nat → Bool := fun S => anyL (fun B => hit 49 3 3 S B) (BL.map mask)
theorem wfp : (lenL BL == 81 && allL (wf 49 13) BL) = true := by decide +kernel
theorem p33 : P T 16 3 0 = true := by decide +kernel
theorem p34 : P T 16 2 65536 = true := by decide +kernel
theorem p35 : P T 17 2 131072 = true := by decide +kernel
theorem p36 : P T 18 2 262144 = true := by decide +kernel
theorem p37 : P T 19 2 524288 = true := by decide +kernel
theorem p38 : P T 20 2 1048576 = true := by decide +kernel
theorem p39 : P T 21 2 2097152 = true := by decide +kernel
theorem p40 : P T 22 2 4194304 = true := by decide +kernel
theorem p41 : P T 23 2 8388608 = true := by decide +kernel
theorem p42 : P T 24 2 16777216 = true := by decide +kernel
theorem p43 : P T 25 2 33554432 = true := by decide +kernel
theorem p44 : P T 26 2 67108864 = true := by decide +kernel
theorem p45 : P T 27 2 134217728 = true := by decide +kernel
theorem p46 : P T 28 2 268435456 = true := by decide +kernel
theorem p47 : P T 29 2 536870912 = true := by decide +kernel
theorem p48 : P T 30 2 1073741824 = true := by decide +kernel
theorem p49 : P T 31 2 2147483648 = true := by decide +kernel
theorem p50 : P T 32 2 4294967296 = true := by decide +kernel
theorem p51 : P T 33 2 8589934592 = true := by decide +kernel
theorem p52 : P T 34 2 17179869184 = true := by decide +kernel
theorem p53 : P T 35 2 34359738368 = true := by decide +kernel
theorem p55 : P T 35 2 68719476736 = true := by decide +kernel
theorem p56 : P T 35 1 103079215104 = true := by decide +kernel
theorem p59 : P T 35 2 137438953472 = true := by decide +kernel
theorem p60 : P T 35 1 171798691840 = true := by decide +kernel
theorem p61 : P T 36 1 206158430208 = true := by decide +kernel
theorem p65 : P T 35 2 274877906944 = true := by decide +kernel
theorem p66 : P T 35 1 309237645312 = true := by decide +kernel
theorem p67 : P T 36 1 343597383680 = true := by decide +kernel
theorem p68 : P T 37 1 412316860416 = true := by decide +kernel
theorem p73 : P T 35 2 549755813888 = true := by decide +kernel
theorem p74 : P T 35 1 584115552256 = true := by decide +kernel
theorem p75 : P T 36 1 618475290624 = true := by decide +kernel
theorem p76 : P T 37 1 687194767360 = true := by decide +kernel
theorem p77 : P T 38 1 824633720832 = true := by decide +kernel
theorem p83 : P T 35 2 1099511627776 = true := by decide +kernel
theorem p84 : P T 35 1 1133871366144 = true := by decide +kernel
theorem p85 : P T 36 1 1168231104512 = true := by decide +kernel
theorem p86 : P T 37 1 1236950581248 = true := by decide +kernel
theorem p87 : P T 38 1 1374389534720 = true := by decide +kernel
theorem p88 : P T 39 1 1649267441664 = true := by decide +kernel
theorem p95 : P T 35 2 2199023255552 = true := by decide +kernel
theorem p96 : P T 35 1 2233382993920 = true := by decide +kernel
theorem p97 : P T 36 1 2267742732288 = true := by decide +kernel
theorem p98 : P T 37 1 2336462209024 = true := by decide +kernel
theorem p99 : P T 38 1 2473901162496 = true := by decide +kernel
theorem p100 : P T 39 1 2748779069440 = true := by decide +kernel
theorem p101 : P T 40 1 3298534883328 = true := by decide +kernel
theorem p109 : P T 35 2 4398046511104 = true := by decide +kernel
theorem p110 : P T 35 1 4432406249472 = true := by decide +kernel
theorem p111 : P T 36 1 4466765987840 = true := by decide +kernel
theorem p112 : P T 37 1 4535485464576 = true := by decide +kernel
theorem p113 : P T 38 1 4672924418048 = true := by decide +kernel
theorem p114 : P T 39 1 4947802324992 = true := by decide +kernel
theorem p115 : P T 40 1 5497558138880 = true := by decide +kernel
theorem p116 : P T 41 1 6597069766656 = true := by decide +kernel
theorem p125 : P T 35 2 8796093022208 = true := by decide +kernel
theorem p126 : P T 35 1 8830452760576 = true := by decide +kernel
theorem p127 : P T 36 1 8864812498944 = true := by decide +kernel
theorem p128 : P T 37 1 8933531975680 = true := by decide +kernel
theorem p129 : P T 38 1 9070970929152 = true := by decide +kernel
theorem p130 : P T 39 1 9345848836096 = true := by decide +kernel
theorem p131 : P T 40 1 9895604649984 = true := by decide +kernel
theorem p132 : P T 41 1 10995116277760 = true := by decide +kernel
theorem p133 : P T 42 1 13194139533312 = true := by decide +kernel
theorem p143 : P T 35 2 17592186044416 = true := by decide +kernel
theorem p144 : P T 35 1 17626545782784 = true := by decide +kernel
theorem p145 : P T 36 1 17660905521152 = true := by decide +kernel
theorem p146 : P T 37 1 17729624997888 = true := by decide +kernel
theorem p147 : P T 38 1 17867063951360 = true := by decide +kernel
theorem p148 : P T 39 1 18141941858304 = true := by decide +kernel
theorem p149 : P T 40 1 18691697672192 = true := by decide +kernel
theorem p150 : P T 41 1 19791209299968 = true := by decide +kernel
theorem p151 : P T 42 1 21990232555520 = true := by decide +kernel
theorem p152 : P T 43 1 26388279066624 = true := by decide +kernel
theorem p163 : P T 35 2 35184372088832 = true := by decide +kernel
theorem p164 : P T 35 1 35218731827200 = true := by decide +kernel
theorem p165 : P T 36 1 35253091565568 = true := by decide +kernel
theorem p166 : P T 37 1 35321811042304 = true := by decide +kernel
theorem p167 : P T 38 1 35459249995776 = true := by decide +kernel
theorem p168 : P T 39 1 35734127902720 = true := by decide +kernel
theorem p169 : P T 40 1 36283883716608 = true := by decide +kernel
theorem p170 : P T 41 1 37383395344384 = true := by decide +kernel
theorem p171 : P T 42 1 39582418599936 = true := by decide +kernel
theorem p172 : P T 43 1 43980465111040 = true := by decide +kernel
theorem p173 : P T 44 1 52776558133248 = true := by decide +kernel
theorem p185 : P T 35 2 70368744177664 = true := by decide +kernel
theorem p186 : P T 35 1 70403103916032 = true := by decide +kernel
theorem p187 : P T 36 1 70437463654400 = true := by decide +kernel
theorem p188 : P T 37 1 70506183131136 = true := by decide +kernel
theorem p189 : P T 38 1 70643622084608 = true := by decide +kernel
theorem p190 : P T 39 1 70918499991552 = true := by decide +kernel
theorem p191 : P T 40 1 71468255805440 = true := by decide +kernel
theorem p192 : P T 41 1 72567767433216 = true := by decide +kernel
theorem p193 : P T 42 1 74766790688768 = true := by decide +kernel
theorem p194 : P T 43 1 79164837199872 = true := by decide +kernel
theorem p195 : P T 44 1 87960930222080 = true := by decide +kernel
theorem p196 : P T 45 1 105553116266496 = true := by decide +kernel
theorem p209 : P T 35 2 140737488355328 = true := by decide +kernel
theorem p210 : P T 35 1 140771848093696 = true := by decide +kernel
theorem p211 : P T 36 1 140806207832064 = true := by decide +kernel
theorem p212 : P T 37 1 140874927308800 = true := by decide +kernel
theorem p213 : P T 38 1 141012366262272 = true := by decide +kernel
theorem p214 : P T 39 1 141287244169216 = true := by decide +kernel
theorem p215 : P T 40 1 141836999983104 = true := by decide +kernel
theorem p216 : P T 41 1 142936511610880 = true := by decide +kernel
theorem p217 : P T 42 1 145135534866432 = true := by decide +kernel
theorem p218 : P T 43 1 149533581377536 = true := by decide +kernel
theorem p219 : P T 44 1 158329674399744 = true := by decide +kernel
theorem p220 : P T 45 1 175921860444160 = true := by decide +kernel
theorem p221 : P T 46 1 211106232532992 = true := by decide +kernel
theorem p235 : P T 35 2 281474976710656 = true := by decide +kernel
theorem p236 : P T 35 1 281509336449024 = true := by decide +kernel
theorem p237 : P T 36 1 281543696187392 = true := by decide +kernel
theorem p238 : P T 37 1 281612415664128 = true := by decide +kernel
theorem p239 : P T 38 1 281749854617600 = true := by decide +kernel
theorem p240 : P T 39 1 282024732524544 = true := by decide +kernel
theorem p241 : P T 40 1 282574488338432 = true := by decide +kernel
theorem p242 : P T 41 1 283673999966208 = true := by decide +kernel
theorem p243 : P T 42 1 285873023221760 = true := by decide +kernel
theorem p244 : P T 43 1 290271069732864 = true := by decide +kernel
theorem p245 : P T 44 1 299067162755072 = true := by decide +kernel
theorem p246 : P T 45 1 316659348799488 = true := by decide +kernel
theorem p247 : P T 46 1 351843720888320 = true := by decide +kernel
theorem p248 : P T 47 1 422212465065984 = true := by decide +kernel
theorem p32 : P T 17 3 0 = true := P_succ_true T 16 2 0 p33 p34
theorem p31 : P T 18 3 0 = true := P_succ_true T 17 2 0 p32 p35
theorem p30 : P T 19 3 0 = true := P_succ_true T 18 2 0 p31 p36
theorem p29 : P T 20 3 0 = true := P_succ_true T 19 2 0 p30 p37
theorem p28 : P T 21 3 0 = true := P_succ_true T 20 2 0 p29 p38
theorem p27 : P T 22 3 0 = true := P_succ_true T 21 2 0 p28 p39
theorem p26 : P T 23 3 0 = true := P_succ_true T 22 2 0 p27 p40
theorem p25 : P T 24 3 0 = true := P_succ_true T 23 2 0 p26 p41
theorem p24 : P T 25 3 0 = true := P_succ_true T 24 2 0 p25 p42
theorem p23 : P T 26 3 0 = true := P_succ_true T 25 2 0 p24 p43
theorem p22 : P T 27 3 0 = true := P_succ_true T 26 2 0 p23 p44
theorem p21 : P T 28 3 0 = true := P_succ_true T 27 2 0 p22 p45
theorem p20 : P T 29 3 0 = true := P_succ_true T 28 2 0 p21 p46
theorem p19 : P T 30 3 0 = true := P_succ_true T 29 2 0 p20 p47
theorem p18 : P T 31 3 0 = true := P_succ_true T 30 2 0 p19 p48
theorem p17 : P T 32 3 0 = true := P_succ_true T 31 2 0 p18 p49
theorem p16 : P T 33 3 0 = true := P_succ_true T 32 2 0 p17 p50
theorem p15 : P T 34 3 0 = true := P_succ_true T 33 2 0 p16 p51
theorem p14 : P T 35 3 0 = true := P_succ_true T 34 2 0 p15 p52
theorem p13 : P T 36 3 0 = true := P_succ_true T 35 2 0 p14 p53
theorem p54 : P T 36 2 68719476736 = true := P_succ_true T 35 1 68719476736 p55 p56
theorem p12 : P T 37 3 0 = true := P_succ_true T 36 2 0 p13 p54
theorem p58 : P T 36 2 137438953472 = true := P_succ_true T 35 1 137438953472 p59 p60
theorem p57 : P T 37 2 137438953472 = true := P_succ_true T 36 1 137438953472 p58 p61
theorem p11 : P T 38 3 0 = true := P_succ_true T 37 2 0 p12 p57
theorem p64 : P T 36 2 274877906944 = true := P_succ_true T 35 1 274877906944 p65 p66
theorem p63 : P T 37 2 274877906944 = true := P_succ_true T 36 1 274877906944 p64 p67
theorem p62 : P T 38 2 274877906944 = true := P_succ_true T 37 1 274877906944 p63 p68
theorem p10 : P T 39 3 0 = true := P_succ_true T 38 2 0 p11 p62
theorem p72 : P T 36 2 549755813888 = true := P_succ_true T 35 1 549755813888 p73 p74
theorem p71 : P T 37 2 549755813888 = true := P_succ_true T 36 1 549755813888 p72 p75
theorem p70 : P T 38 2 549755813888 = true := P_succ_true T 37 1 549755813888 p71 p76
theorem p69 : P T 39 2 549755813888 = true := P_succ_true T 38 1 549755813888 p70 p77
theorem p9 : P T 40 3 0 = true := P_succ_true T 39 2 0 p10 p69
theorem p82 : P T 36 2 1099511627776 = true := P_succ_true T 35 1 1099511627776 p83 p84
theorem p81 : P T 37 2 1099511627776 = true := P_succ_true T 36 1 1099511627776 p82 p85
theorem p80 : P T 38 2 1099511627776 = true := P_succ_true T 37 1 1099511627776 p81 p86
theorem p79 : P T 39 2 1099511627776 = true := P_succ_true T 38 1 1099511627776 p80 p87
theorem p78 : P T 40 2 1099511627776 = true := P_succ_true T 39 1 1099511627776 p79 p88
theorem p8 : P T 41 3 0 = true := P_succ_true T 40 2 0 p9 p78
theorem p94 : P T 36 2 2199023255552 = true := P_succ_true T 35 1 2199023255552 p95 p96
theorem p93 : P T 37 2 2199023255552 = true := P_succ_true T 36 1 2199023255552 p94 p97
theorem p92 : P T 38 2 2199023255552 = true := P_succ_true T 37 1 2199023255552 p93 p98
theorem p91 : P T 39 2 2199023255552 = true := P_succ_true T 38 1 2199023255552 p92 p99
theorem p90 : P T 40 2 2199023255552 = true := P_succ_true T 39 1 2199023255552 p91 p100
theorem p89 : P T 41 2 2199023255552 = true := P_succ_true T 40 1 2199023255552 p90 p101
theorem p7 : P T 42 3 0 = true := P_succ_true T 41 2 0 p8 p89
theorem p108 : P T 36 2 4398046511104 = true := P_succ_true T 35 1 4398046511104 p109 p110
theorem p107 : P T 37 2 4398046511104 = true := P_succ_true T 36 1 4398046511104 p108 p111
theorem p106 : P T 38 2 4398046511104 = true := P_succ_true T 37 1 4398046511104 p107 p112
theorem p105 : P T 39 2 4398046511104 = true := P_succ_true T 38 1 4398046511104 p106 p113
theorem p104 : P T 40 2 4398046511104 = true := P_succ_true T 39 1 4398046511104 p105 p114
theorem p103 : P T 41 2 4398046511104 = true := P_succ_true T 40 1 4398046511104 p104 p115
theorem p102 : P T 42 2 4398046511104 = true := P_succ_true T 41 1 4398046511104 p103 p116
theorem p6 : P T 43 3 0 = true := P_succ_true T 42 2 0 p7 p102
theorem p124 : P T 36 2 8796093022208 = true := P_succ_true T 35 1 8796093022208 p125 p126
theorem p123 : P T 37 2 8796093022208 = true := P_succ_true T 36 1 8796093022208 p124 p127
theorem p122 : P T 38 2 8796093022208 = true := P_succ_true T 37 1 8796093022208 p123 p128
theorem p121 : P T 39 2 8796093022208 = true := P_succ_true T 38 1 8796093022208 p122 p129
theorem p120 : P T 40 2 8796093022208 = true := P_succ_true T 39 1 8796093022208 p121 p130
theorem p119 : P T 41 2 8796093022208 = true := P_succ_true T 40 1 8796093022208 p120 p131
theorem p118 : P T 42 2 8796093022208 = true := P_succ_true T 41 1 8796093022208 p119 p132
theorem p117 : P T 43 2 8796093022208 = true := P_succ_true T 42 1 8796093022208 p118 p133
theorem p5 : P T 44 3 0 = true := P_succ_true T 43 2 0 p6 p117
theorem p142 : P T 36 2 17592186044416 = true := P_succ_true T 35 1 17592186044416 p143 p144
theorem p141 : P T 37 2 17592186044416 = true := P_succ_true T 36 1 17592186044416 p142 p145
theorem p140 : P T 38 2 17592186044416 = true := P_succ_true T 37 1 17592186044416 p141 p146
theorem p139 : P T 39 2 17592186044416 = true := P_succ_true T 38 1 17592186044416 p140 p147
theorem p138 : P T 40 2 17592186044416 = true := P_succ_true T 39 1 17592186044416 p139 p148
theorem p137 : P T 41 2 17592186044416 = true := P_succ_true T 40 1 17592186044416 p138 p149
theorem p136 : P T 42 2 17592186044416 = true := P_succ_true T 41 1 17592186044416 p137 p150
theorem p135 : P T 43 2 17592186044416 = true := P_succ_true T 42 1 17592186044416 p136 p151
theorem p134 : P T 44 2 17592186044416 = true := P_succ_true T 43 1 17592186044416 p135 p152
theorem p4 : P T 45 3 0 = true := P_succ_true T 44 2 0 p5 p134
theorem p162 : P T 36 2 35184372088832 = true := P_succ_true T 35 1 35184372088832 p163 p164
theorem p161 : P T 37 2 35184372088832 = true := P_succ_true T 36 1 35184372088832 p162 p165
theorem p160 : P T 38 2 35184372088832 = true := P_succ_true T 37 1 35184372088832 p161 p166
theorem p159 : P T 39 2 35184372088832 = true := P_succ_true T 38 1 35184372088832 p160 p167
theorem p158 : P T 40 2 35184372088832 = true := P_succ_true T 39 1 35184372088832 p159 p168
theorem p157 : P T 41 2 35184372088832 = true := P_succ_true T 40 1 35184372088832 p158 p169
theorem p156 : P T 42 2 35184372088832 = true := P_succ_true T 41 1 35184372088832 p157 p170
theorem p155 : P T 43 2 35184372088832 = true := P_succ_true T 42 1 35184372088832 p156 p171
theorem p154 : P T 44 2 35184372088832 = true := P_succ_true T 43 1 35184372088832 p155 p172
theorem p153 : P T 45 2 35184372088832 = true := P_succ_true T 44 1 35184372088832 p154 p173
theorem p3 : P T 46 3 0 = true := P_succ_true T 45 2 0 p4 p153
theorem p184 : P T 36 2 70368744177664 = true := P_succ_true T 35 1 70368744177664 p185 p186
theorem p183 : P T 37 2 70368744177664 = true := P_succ_true T 36 1 70368744177664 p184 p187
theorem p182 : P T 38 2 70368744177664 = true := P_succ_true T 37 1 70368744177664 p183 p188
theorem p181 : P T 39 2 70368744177664 = true := P_succ_true T 38 1 70368744177664 p182 p189
theorem p180 : P T 40 2 70368744177664 = true := P_succ_true T 39 1 70368744177664 p181 p190
theorem p179 : P T 41 2 70368744177664 = true := P_succ_true T 40 1 70368744177664 p180 p191
theorem p178 : P T 42 2 70368744177664 = true := P_succ_true T 41 1 70368744177664 p179 p192
theorem p177 : P T 43 2 70368744177664 = true := P_succ_true T 42 1 70368744177664 p178 p193
theorem p176 : P T 44 2 70368744177664 = true := P_succ_true T 43 1 70368744177664 p177 p194
theorem p175 : P T 45 2 70368744177664 = true := P_succ_true T 44 1 70368744177664 p176 p195
theorem p174 : P T 46 2 70368744177664 = true := P_succ_true T 45 1 70368744177664 p175 p196
theorem p2 : P T 47 3 0 = true := P_succ_true T 46 2 0 p3 p174
theorem p208 : P T 36 2 140737488355328 = true := P_succ_true T 35 1 140737488355328 p209 p210
theorem p207 : P T 37 2 140737488355328 = true := P_succ_true T 36 1 140737488355328 p208 p211
theorem p206 : P T 38 2 140737488355328 = true := P_succ_true T 37 1 140737488355328 p207 p212
theorem p205 : P T 39 2 140737488355328 = true := P_succ_true T 38 1 140737488355328 p206 p213
theorem p204 : P T 40 2 140737488355328 = true := P_succ_true T 39 1 140737488355328 p205 p214
theorem p203 : P T 41 2 140737488355328 = true := P_succ_true T 40 1 140737488355328 p204 p215
theorem p202 : P T 42 2 140737488355328 = true := P_succ_true T 41 1 140737488355328 p203 p216
theorem p201 : P T 43 2 140737488355328 = true := P_succ_true T 42 1 140737488355328 p202 p217
theorem p200 : P T 44 2 140737488355328 = true := P_succ_true T 43 1 140737488355328 p201 p218
theorem p199 : P T 45 2 140737488355328 = true := P_succ_true T 44 1 140737488355328 p200 p219
theorem p198 : P T 46 2 140737488355328 = true := P_succ_true T 45 1 140737488355328 p199 p220
theorem p197 : P T 47 2 140737488355328 = true := P_succ_true T 46 1 140737488355328 p198 p221
theorem p1 : P T 48 3 0 = true := P_succ_true T 47 2 0 p2 p197
theorem p234 : P T 36 2 281474976710656 = true := P_succ_true T 35 1 281474976710656 p235 p236
theorem p233 : P T 37 2 281474976710656 = true := P_succ_true T 36 1 281474976710656 p234 p237
theorem p232 : P T 38 2 281474976710656 = true := P_succ_true T 37 1 281474976710656 p233 p238
theorem p231 : P T 39 2 281474976710656 = true := P_succ_true T 38 1 281474976710656 p232 p239
theorem p230 : P T 40 2 281474976710656 = true := P_succ_true T 39 1 281474976710656 p231 p240
theorem p229 : P T 41 2 281474976710656 = true := P_succ_true T 40 1 281474976710656 p230 p241
theorem p228 : P T 42 2 281474976710656 = true := P_succ_true T 41 1 281474976710656 p229 p242
theorem p227 : P T 43 2 281474976710656 = true := P_succ_true T 42 1 281474976710656 p228 p243
theorem p226 : P T 44 2 281474976710656 = true := P_succ_true T 43 1 281474976710656 p227 p244
theorem p225 : P T 45 2 281474976710656 = true := P_succ_true T 44 1 281474976710656 p226 p245
theorem p224 : P T 46 2 281474976710656 = true := P_succ_true T 45 1 281474976710656 p225 p246
theorem p223 : P T 47 2 281474976710656 = true := P_succ_true T 46 1 281474976710656 p224 p247
theorem p222 : P T 48 2 281474976710656 = true := P_succ_true T 47 1 281474976710656 p223 p248
theorem p0 : P T 49 3 0 = true := P_succ_true T 48 2 0 p1 p222
end XC_49_13_3_81
theorem C_49_13_3_81 : CovCheck.ok 49 13 3 3 81 XC_49_13_3_81.BL = true := ok_of 49 13 3 3 81 XC_49_13_3_81.BL XC_49_13_3_81.wfp XC_49_13_3_81.p0
#print axioms C_49_13_3_81
