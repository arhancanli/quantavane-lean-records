import CovSplit
open CovCheck
namespace XC_21_14_8_10_14
def BL : List (List Nat) :=
  [[1,2,3,4,5,6,8,9,12,13,15,17,18,19],
  [1,2,3,4,5,7,8,9,10,13,14,16,18,20],
  [1,2,3,6,7,10,12,14,15,16,17,19,20,21],
  [1,2,3,7,10,11,12,13,14,15,16,18,19,21],
  [1,2,4,5,8,9,11,12,15,17,18,19,20,21],
  [1,2,6,7,10,11,12,13,14,16,17,18,19,20],
  [1,3,4,5,6,8,9,11,13,15,17,18,20,21],
  [1,3,4,5,7,8,9,10,12,13,14,16,17,19],
  [1,4,5,6,7,8,9,10,11,14,15,16,20,21],
  [2,3,4,5,6,7,8,9,10,11,14,16,17,18],
  [2,3,4,5,6,8,9,11,12,13,15,19,20,21],
  [2,4,5,6,7,8,9,10,13,14,15,16,17,21],
  [3,7,10,11,12,13,14,15,16,17,18,19,20,21],
  [4,5,6,7,8,9,10,12,14,15,16,18,19,21]]
noncomputable def T : Nat → Bool := fun S => anyL (fun B => hit 21 8 10 S B) (BL.map mask)
theorem wfp : (lenL BL == 14 && allL (wf 21 14) BL) = true := by decide +kernel
theorem p7 : P T 14 10 0 = true := by decide +kernel
theorem p8 : P T 14 9 16384 = true := by decide +kernel
theorem p10 : P T 14 9 32768 = true := by decide +kernel
theorem p12 : P T 13 8 49152 = true := by decide +kernel
theorem p13 : P T 13 7 57344 = true := by decide +kernel
theorem p16 : P T 14 9 65536 = true := by decide +kernel
theorem p18 : P T 13 8 81920 = true := by decide +kernel
theorem p19 : P T 13 7 90112 = true := by decide +kernel
theorem p22 : P T 13 8 98304 = true := by decide +kernel
theorem p23 : P T 13 7 106496 = true := by decide +kernel
theorem p25 : P T 13 7 114688 = true := by decide +kernel
theorem p26 : P T 13 6 122880 = true := by decide +kernel
theorem p30 : P T 14 9 131072 = true := by decide +kernel
theorem p32 : P T 13 8 147456 = true := by decide +kernel
theorem p33 : P T 13 7 155648 = true := by decide +kernel
theorem p36 : P T 13 8 163840 = true := by decide +kernel
theorem p37 : P T 13 7 172032 = true := by decide +kernel
theorem p39 : P T 13 7 180224 = true := by decide +kernel
theorem p40 : P T 13 6 188416 = true := by decide +kernel
theorem p44 : P T 13 8 196608 = true := by decide +kernel
theorem p45 : P T 13 7 204800 = true := by decide +kernel
theorem p47 : P T 13 7 212992 = true := by decide +kernel
theorem p48 : P T 13 6 221184 = true := by decide +kernel
theorem p51 : P T 13 7 229376 = true := by decide +kernel
theorem p52 : P T 13 6 237568 = true := by decide +kernel
theorem p54 : P T 13 6 245760 = true := by decide +kernel
theorem p55 : P T 13 5 253952 = true := by decide +kernel
theorem p60 : P T 14 9 262144 = true := by decide +kernel
theorem p62 : P T 13 8 278528 = true := by decide +kernel
theorem p63 : P T 13 7 286720 = true := by decide +kernel
theorem p66 : P T 13 8 294912 = true := by decide +kernel
theorem p67 : P T 13 7 303104 = true := by decide +kernel
theorem p69 : P T 13 7 311296 = true := by decide +kernel
theorem p70 : P T 13 6 319488 = true := by decide +kernel
theorem p74 : P T 13 8 327680 = true := by decide +kernel
theorem p75 : P T 13 7 335872 = true := by decide +kernel
theorem p77 : P T 13 7 344064 = true := by decide +kernel
theorem p78 : P T 13 6 352256 = true := by decide +kernel
theorem p81 : P T 13 7 360448 = true := by decide +kernel
theorem p82 : P T 13 6 368640 = true := by decide +kernel
theorem p84 : P T 13 6 376832 = true := by decide +kernel
theorem p85 : P T 13 5 385024 = true := by decide +kernel
theorem p90 : P T 13 8 393216 = true := by decide +kernel
theorem p91 : P T 13 7 401408 = true := by decide +kernel
theorem p93 : P T 13 7 409600 = true := by decide +kernel
theorem p94 : P T 13 6 417792 = true := by decide +kernel
theorem p97 : P T 13 7 425984 = true := by decide +kernel
theorem p98 : P T 13 6 434176 = true := by decide +kernel
theorem p100 : P T 13 6 442368 = true := by decide +kernel
theorem p101 : P T 13 5 450560 = true := by decide +kernel
theorem p105 : P T 13 7 458752 = true := by decide +kernel
theorem p106 : P T 13 6 466944 = true := by decide +kernel
theorem p108 : P T 13 6 475136 = true := by decide +kernel
theorem p109 : P T 13 5 483328 = true := by decide +kernel
theorem p112 : P T 13 6 491520 = true := by decide +kernel
theorem p113 : P T 13 5 499712 = true := by decide +kernel
theorem p114 : P T 14 5 507904 = true := by decide +kernel
theorem p120 : P T 14 9 524288 = true := by decide +kernel
theorem p122 : P T 13 8 540672 = true := by decide +kernel
theorem p123 : P T 13 7 548864 = true := by decide +kernel
theorem p126 : P T 13 8 557056 = true := by decide +kernel
theorem p127 : P T 13 7 565248 = true := by decide +kernel
theorem p129 : P T 13 7 573440 = true := by decide +kernel
theorem p130 : P T 13 6 581632 = true := by decide +kernel
theorem p134 : P T 13 8 589824 = true := by decide +kernel
theorem p135 : P T 13 7 598016 = true := by decide +kernel
theorem p137 : P T 13 7 606208 = true := by decide +kernel
theorem p138 : P T 13 6 614400 = true := by decide +kernel
theorem p141 : P T 13 7 622592 = true := by decide +kernel
theorem p142 : P T 13 6 630784 = true := by decide +kernel
theorem p144 : P T 13 6 638976 = true := by decide +kernel
theorem p145 : P T 13 5 647168 = true := by decide +kernel
theorem p150 : P T 13 8 655360 = true := by decide +kernel
theorem p151 : P T 13 7 663552 = true := by decide +kernel
theorem p153 : P T 13 7 671744 = true := by decide +kernel
theorem p154 : P T 13 6 679936 = true := by decide +kernel
theorem p157 : P T 13 7 688128 = true := by decide +kernel
theorem p158 : P T 13 6 696320 = true := by decide +kernel
theorem p160 : P T 13 6 704512 = true := by decide +kernel
theorem p161 : P T 13 5 712704 = true := by decide +kernel
theorem p165 : P T 13 7 720896 = true := by decide +kernel
theorem p166 : P T 13 6 729088 = true := by decide +kernel
theorem p168 : P T 13 6 737280 = true := by decide +kernel
theorem p169 : P T 13 5 745472 = true := by decide +kernel
theorem p172 : P T 13 6 753664 = true := by decide +kernel
theorem p173 : P T 13 5 761856 = true := by decide +kernel
theorem p174 : P T 14 5 770048 = true := by decide +kernel
theorem p180 : P T 13 8 786432 = true := by decide +kernel
theorem p181 : P T 13 7 794624 = true := by decide +kernel
theorem p183 : P T 13 7 802816 = true := by decide +kernel
theorem p184 : P T 13 6 811008 = true := by decide +kernel
theorem p187 : P T 13 7 819200 = true := by decide +kernel
theorem p188 : P T 13 6 827392 = true := by decide +kernel
theorem p190 : P T 13 6 835584 = true := by decide +kernel
theorem p191 : P T 13 5 843776 = true := by decide +kernel
theorem p195 : P T 13 7 851968 = true := by decide +kernel
theorem p196 : P T 13 6 860160 = true := by decide +kernel
theorem p198 : P T 13 6 868352 = true := by decide +kernel
theorem p199 : P T 13 5 876544 = true := by decide +kernel
theorem p202 : P T 13 6 884736 = true := by decide +kernel
theorem p203 : P T 13 5 892928 = true := by decide +kernel
theorem p204 : P T 14 5 901120 = true := by decide +kernel
theorem p209 : P T 13 7 917504 = true := by decide +kernel
theorem p210 : P T 13 6 925696 = true := by decide +kernel
theorem p212 : P T 13 6 933888 = true := by decide +kernel
theorem p213 : P T 13 5 942080 = true := by decide +kernel
theorem p216 : P T 13 6 950272 = true := by decide +kernel
theorem p217 : P T 13 5 958464 = true := by decide +kernel
theorem p218 : P T 14 5 966656 = true := by decide +kernel
theorem p222 : P T 13 6 983040 = true := by decide +kernel
theorem p223 : P T 13 5 991232 = true := by decide +kernel
theorem p224 : P T 14 5 999424 = true := by decide +kernel
theorem p226 : P T 14 5 1015808 = true := by decide +kernel
theorem p227 : P T 14 4 1032192 = true := by decide +kernel
theorem p234 : P T 14 9 1048576 = true := by decide +kernel
theorem p236 : P T 13 8 1064960 = true := by decide +kernel
theorem p237 : P T 13 7 1073152 = true := by decide +kernel
theorem p240 : P T 13 8 1081344 = true := by decide +kernel
theorem p241 : P T 13 7 1089536 = true := by decide +kernel
theorem p243 : P T 13 7 1097728 = true := by decide +kernel
theorem p244 : P T 13 6 1105920 = true := by decide +kernel
theorem p248 : P T 13 8 1114112 = true := by decide +kernel
theorem p249 : P T 13 7 1122304 = true := by decide +kernel
theorem p251 : P T 13 7 1130496 = true := by decide +kernel
theorem p252 : P T 13 6 1138688 = true := by decide +kernel
theorem p255 : P T 13 7 1146880 = true := by decide +kernel
theorem p256 : P T 13 6 1155072 = true := by decide +kernel
theorem p258 : P T 13 6 1163264 = true := by decide +kernel
theorem p259 : P T 13 5 1171456 = true := by decide +kernel
theorem p264 : P T 13 8 1179648 = true := by decide +kernel
theorem p265 : P T 13 7 1187840 = true := by decide +kernel
theorem p267 : P T 13 7 1196032 = true := by decide +kernel
theorem p268 : P T 13 6 1204224 = true := by decide +kernel
theorem p271 : P T 13 7 1212416 = true := by decide +kernel
theorem p272 : P T 13 6 1220608 = true := by decide +kernel
theorem p274 : P T 13 6 1228800 = true := by decide +kernel
theorem p275 : P T 13 5 1236992 = true := by decide +kernel
theorem p279 : P T 13 7 1245184 = true := by decide +kernel
theorem p280 : P T 13 6 1253376 = true := by decide +kernel
theorem p282 : P T 13 6 1261568 = true := by decide +kernel
theorem p283 : P T 13 5 1269760 = true := by decide +kernel
theorem p286 : P T 13 6 1277952 = true := by decide +kernel
theorem p287 : P T 13 5 1286144 = true := by decide +kernel
theorem p288 : P T 14 5 1294336 = true := by decide +kernel
theorem p294 : P T 13 8 1310720 = true := by decide +kernel
theorem p295 : P T 13 7 1318912 = true := by decide +kernel
theorem p297 : P T 13 7 1327104 = true := by decide +kernel
theorem p298 : P T 13 6 1335296 = true := by decide +kernel
theorem p301 : P T 13 7 1343488 = true := by decide +kernel
theorem p302 : P T 13 6 1351680 = true := by decide +kernel
theorem p304 : P T 13 6 1359872 = true := by decide +kernel
theorem p305 : P T 13 5 1368064 = true := by decide +kernel
theorem p309 : P T 13 7 1376256 = true := by decide +kernel
theorem p310 : P T 13 6 1384448 = true := by decide +kernel
theorem p312 : P T 13 6 1392640 = true := by decide +kernel
theorem p313 : P T 13 5 1400832 = true := by decide +kernel
theorem p316 : P T 13 6 1409024 = true := by decide +kernel
theorem p317 : P T 13 5 1417216 = true := by decide +kernel
theorem p318 : P T 14 5 1425408 = true := by decide +kernel
theorem p323 : P T 13 7 1441792 = true := by decide +kernel
theorem p324 : P T 13 6 1449984 = true := by decide +kernel
theorem p326 : P T 13 6 1458176 = true := by decide +kernel
theorem p327 : P T 13 5 1466368 = true := by decide +kernel
theorem p330 : P T 13 6 1474560 = true := by decide +kernel
theorem p331 : P T 13 5 1482752 = true := by decide +kernel
theorem p332 : P T 14 5 1490944 = true := by decide +kernel
theorem p336 : P T 13 6 1507328 = true := by decide +kernel
theorem p337 : P T 13 5 1515520 = true := by decide +kernel
theorem p338 : P T 14 5 1523712 = true := by decide +kernel
theorem p340 : P T 14 5 1540096 = true := by decide +kernel
theorem p341 : P T 14 4 1556480 = true := by decide +kernel
theorem p348 : P T 13 8 1572864 = true := by decide +kernel
theorem p349 : P T 13 7 1581056 = true := by decide +kernel
theorem p351 : P T 13 7 1589248 = true := by decide +kernel
theorem p352 : P T 13 6 1597440 = true := by decide +kernel
theorem p355 : P T 13 7 1605632 = true := by decide +kernel
theorem p356 : P T 13 6 1613824 = true := by decide +kernel
theorem p358 : P T 13 6 1622016 = true := by decide +kernel
theorem p359 : P T 13 5 1630208 = true := by decide +kernel
theorem p363 : P T 13 7 1638400 = true := by decide +kernel
theorem p364 : P T 13 6 1646592 = true := by decide +kernel
theorem p366 : P T 13 6 1654784 = true := by decide +kernel
theorem p367 : P T 13 5 1662976 = true := by decide +kernel
theorem p370 : P T 13 6 1671168 = true := by decide +kernel
theorem p371 : P T 13 5 1679360 = true := by decide +kernel
theorem p372 : P T 14 5 1687552 = true := by decide +kernel
theorem p377 : P T 13 7 1703936 = true := by decide +kernel
theorem p378 : P T 13 6 1712128 = true := by decide +kernel
theorem p380 : P T 13 6 1720320 = true := by decide +kernel
theorem p381 : P T 13 5 1728512 = true := by decide +kernel
theorem p384 : P T 13 6 1736704 = true := by decide +kernel
theorem p385 : P T 13 5 1744896 = true := by decide +kernel
theorem p386 : P T 14 5 1753088 = true := by decide +kernel
theorem p390 : P T 13 6 1769472 = true := by decide +kernel
theorem p391 : P T 13 5 1777664 = true := by decide +kernel
theorem p392 : P T 14 5 1785856 = true := by decide +kernel
theorem p394 : P T 14 5 1802240 = true := by decide +kernel
theorem p395 : P T 14 4 1818624 = true := by decide +kernel
theorem p401 : P T 13 7 1835008 = true := by decide +kernel
theorem p402 : P T 13 6 1843200 = true := by decide +kernel
theorem p404 : P T 13 6 1851392 = true := by decide +kernel
theorem p405 : P T 13 5 1859584 = true := by decide +kernel
theorem p408 : P T 13 6 1867776 = true := by decide +kernel
theorem p409 : P T 13 5 1875968 = true := by decide +kernel
theorem p410 : P T 14 5 1884160 = true := by decide +kernel
theorem p414 : P T 13 6 1900544 = true := by decide +kernel
theorem p415 : P T 13 5 1908736 = true := by decide +kernel
theorem p416 : P T 14 5 1916928 = true := by decide +kernel
theorem p418 : P T 14 5 1933312 = true := by decide +kernel
theorem p419 : P T 14 4 1949696 = true := by decide +kernel
theorem p424 : P T 13 6 1966080 = true := by decide +kernel
theorem p425 : P T 13 5 1974272 = true := by decide +kernel
theorem p426 : P T 14 5 1982464 = true := by decide +kernel
theorem p428 : P T 14 5 1998848 = true := by decide +kernel
theorem p429 : P T 14 4 2015232 = true := by decide +kernel
theorem p432 : P T 14 5 2031616 = true := by decide +kernel
theorem p433 : P T 14 4 2048000 = true := by decide +kernel
theorem p434 : P T 15 4 2064384 = true := by decide +kernel
theorem p6 : P T 15 10 0 = true := P_succ_true T 14 9 0 p7 p8
theorem p11 : P T 14 8 49152 = true := P_succ_true T 13 7 49152 p12 p13
theorem p9 : P T 15 9 32768 = true := P_succ_true T 14 8 32768 p10 p11
theorem p5 : P T 16 10 0 = true := P_succ_true T 15 9 0 p6 p9
theorem p17 : P T 14 8 81920 = true := P_succ_true T 13 7 81920 p18 p19
theorem p15 : P T 15 9 65536 = true := P_succ_true T 14 8 65536 p16 p17
theorem p21 : P T 14 8 98304 = true := P_succ_true T 13 7 98304 p22 p23
theorem p24 : P T 14 7 114688 = true := P_succ_true T 13 6 114688 p25 p26
theorem p20 : P T 15 8 98304 = true := P_succ_true T 14 7 98304 p21 p24
theorem p14 : P T 16 9 65536 = true := P_succ_true T 15 8 65536 p15 p20
theorem p4 : P T 17 10 0 = true := P_succ_true T 16 9 0 p5 p14
theorem p31 : P T 14 8 147456 = true := P_succ_true T 13 7 147456 p32 p33
theorem p29 : P T 15 9 131072 = true := P_succ_true T 14 8 131072 p30 p31
theorem p35 : P T 14 8 163840 = true := P_succ_true T 13 7 163840 p36 p37
theorem p38 : P T 14 7 180224 = true := P_succ_true T 13 6 180224 p39 p40
theorem p34 : P T 15 8 163840 = true := P_succ_true T 14 7 163840 p35 p38
theorem p28 : P T 16 9 131072 = true := P_succ_true T 15 8 131072 p29 p34
theorem p43 : P T 14 8 196608 = true := P_succ_true T 13 7 196608 p44 p45
theorem p46 : P T 14 7 212992 = true := P_succ_true T 13 6 212992 p47 p48
theorem p42 : P T 15 8 196608 = true := P_succ_true T 14 7 196608 p43 p46
theorem p50 : P T 14 7 229376 = true := P_succ_true T 13 6 229376 p51 p52
theorem p53 : P T 14 6 245760 = true := P_succ_true T 13 5 245760 p54 p55
theorem p49 : P T 15 7 229376 = true := P_succ_true T 14 6 229376 p50 p53
theorem p41 : P T 16 8 196608 = true := P_succ_true T 15 7 196608 p42 p49
theorem p27 : P T 17 9 131072 = true := P_succ_true T 16 8 131072 p28 p41
theorem p3 : P T 18 10 0 = true := P_succ_true T 17 9 0 p4 p27
theorem p61 : P T 14 8 278528 = true := P_succ_true T 13 7 278528 p62 p63
theorem p59 : P T 15 9 262144 = true := P_succ_true T 14 8 262144 p60 p61
theorem p65 : P T 14 8 294912 = true := P_succ_true T 13 7 294912 p66 p67
theorem p68 : P T 14 7 311296 = true := P_succ_true T 13 6 311296 p69 p70
theorem p64 : P T 15 8 294912 = true := P_succ_true T 14 7 294912 p65 p68
theorem p58 : P T 16 9 262144 = true := P_succ_true T 15 8 262144 p59 p64
theorem p73 : P T 14 8 327680 = true := P_succ_true T 13 7 327680 p74 p75
theorem p76 : P T 14 7 344064 = true := P_succ_true T 13 6 344064 p77 p78
theorem p72 : P T 15 8 327680 = true := P_succ_true T 14 7 327680 p73 p76
theorem p80 : P T 14 7 360448 = true := P_succ_true T 13 6 360448 p81 p82
theorem p83 : P T 14 6 376832 = true := P_succ_true T 13 5 376832 p84 p85
theorem p79 : P T 15 7 360448 = true := P_succ_true T 14 6 360448 p80 p83
theorem p71 : P T 16 8 327680 = true := P_succ_true T 15 7 327680 p72 p79
theorem p57 : P T 17 9 262144 = true := P_succ_true T 16 8 262144 p58 p71
theorem p89 : P T 14 8 393216 = true := P_succ_true T 13 7 393216 p90 p91
theorem p92 : P T 14 7 409600 = true := P_succ_true T 13 6 409600 p93 p94
theorem p88 : P T 15 8 393216 = true := P_succ_true T 14 7 393216 p89 p92
theorem p96 : P T 14 7 425984 = true := P_succ_true T 13 6 425984 p97 p98
theorem p99 : P T 14 6 442368 = true := P_succ_true T 13 5 442368 p100 p101
theorem p95 : P T 15 7 425984 = true := P_succ_true T 14 6 425984 p96 p99
theorem p87 : P T 16 8 393216 = true := P_succ_true T 15 7 393216 p88 p95
theorem p104 : P T 14 7 458752 = true := P_succ_true T 13 6 458752 p105 p106
theorem p107 : P T 14 6 475136 = true := P_succ_true T 13 5 475136 p108 p109
theorem p103 : P T 15 7 458752 = true := P_succ_true T 14 6 458752 p104 p107
theorem p111 : P T 14 6 491520 = true := P_succ_true T 13 5 491520 p112 p113
theorem p110 : P T 15 6 491520 = true := P_succ_true T 14 5 491520 p111 p114
theorem p102 : P T 16 7 458752 = true := P_succ_true T 15 6 458752 p103 p110
theorem p86 : P T 17 8 393216 = true := P_succ_true T 16 7 393216 p87 p102
theorem p56 : P T 18 9 262144 = true := P_succ_true T 17 8 262144 p57 p86
theorem p2 : P T 19 10 0 = true := P_succ_true T 18 9 0 p3 p56
theorem p121 : P T 14 8 540672 = true := P_succ_true T 13 7 540672 p122 p123
theorem p119 : P T 15 9 524288 = true := P_succ_true T 14 8 524288 p120 p121
theorem p125 : P T 14 8 557056 = true := P_succ_true T 13 7 557056 p126 p127
theorem p128 : P T 14 7 573440 = true := P_succ_true T 13 6 573440 p129 p130
theorem p124 : P T 15 8 557056 = true := P_succ_true T 14 7 557056 p125 p128
theorem p118 : P T 16 9 524288 = true := P_succ_true T 15 8 524288 p119 p124
theorem p133 : P T 14 8 589824 = true := P_succ_true T 13 7 589824 p134 p135
theorem p136 : P T 14 7 606208 = true := P_succ_true T 13 6 606208 p137 p138
theorem p132 : P T 15 8 589824 = true := P_succ_true T 14 7 589824 p133 p136
theorem p140 : P T 14 7 622592 = true := P_succ_true T 13 6 622592 p141 p142
theorem p143 : P T 14 6 638976 = true := P_succ_true T 13 5 638976 p144 p145
theorem p139 : P T 15 7 622592 = true := P_succ_true T 14 6 622592 p140 p143
theorem p131 : P T 16 8 589824 = true := P_succ_true T 15 7 589824 p132 p139
theorem p117 : P T 17 9 524288 = true := P_succ_true T 16 8 524288 p118 p131
theorem p149 : P T 14 8 655360 = true := P_succ_true T 13 7 655360 p150 p151
theorem p152 : P T 14 7 671744 = true := P_succ_true T 13 6 671744 p153 p154
theorem p148 : P T 15 8 655360 = true := P_succ_true T 14 7 655360 p149 p152
theorem p156 : P T 14 7 688128 = true := P_succ_true T 13 6 688128 p157 p158
theorem p159 : P T 14 6 704512 = true := P_succ_true T 13 5 704512 p160 p161
theorem p155 : P T 15 7 688128 = true := P_succ_true T 14 6 688128 p156 p159
theorem p147 : P T 16 8 655360 = true := P_succ_true T 15 7 655360 p148 p155
theorem p164 : P T 14 7 720896 = true := P_succ_true T 13 6 720896 p165 p166
theorem p167 : P T 14 6 737280 = true := P_succ_true T 13 5 737280 p168 p169
theorem p163 : P T 15 7 720896 = true := P_succ_true T 14 6 720896 p164 p167
theorem p171 : P T 14 6 753664 = true := P_succ_true T 13 5 753664 p172 p173
theorem p170 : P T 15 6 753664 = true := P_succ_true T 14 5 753664 p171 p174
theorem p162 : P T 16 7 720896 = true := P_succ_true T 15 6 720896 p163 p170
theorem p146 : P T 17 8 655360 = true := P_succ_true T 16 7 655360 p147 p162
theorem p116 : P T 18 9 524288 = true := P_succ_true T 17 8 524288 p117 p146
theorem p179 : P T 14 8 786432 = true := P_succ_true T 13 7 786432 p180 p181
theorem p182 : P T 14 7 802816 = true := P_succ_true T 13 6 802816 p183 p184
theorem p178 : P T 15 8 786432 = true := P_succ_true T 14 7 786432 p179 p182
theorem p186 : P T 14 7 819200 = true := P_succ_true T 13 6 819200 p187 p188
theorem p189 : P T 14 6 835584 = true := P_succ_true T 13 5 835584 p190 p191
theorem p185 : P T 15 7 819200 = true := P_succ_true T 14 6 819200 p186 p189
theorem p177 : P T 16 8 786432 = true := P_succ_true T 15 7 786432 p178 p185
theorem p194 : P T 14 7 851968 = true := P_succ_true T 13 6 851968 p195 p196
theorem p197 : P T 14 6 868352 = true := P_succ_true T 13 5 868352 p198 p199
theorem p193 : P T 15 7 851968 = true := P_succ_true T 14 6 851968 p194 p197
theorem p201 : P T 14 6 884736 = true := P_succ_true T 13 5 884736 p202 p203
theorem p200 : P T 15 6 884736 = true := P_succ_true T 14 5 884736 p201 p204
theorem p192 : P T 16 7 851968 = true := P_succ_true T 15 6 851968 p193 p200
theorem p176 : P T 17 8 786432 = true := P_succ_true T 16 7 786432 p177 p192
theorem p208 : P T 14 7 917504 = true := P_succ_true T 13 6 917504 p209 p210
theorem p211 : P T 14 6 933888 = true := P_succ_true T 13 5 933888 p212 p213
theorem p207 : P T 15 7 917504 = true := P_succ_true T 14 6 917504 p208 p211
theorem p215 : P T 14 6 950272 = true := P_succ_true T 13 5 950272 p216 p217
theorem p214 : P T 15 6 950272 = true := P_succ_true T 14 5 950272 p215 p218
theorem p206 : P T 16 7 917504 = true := P_succ_true T 15 6 917504 p207 p214
theorem p221 : P T 14 6 983040 = true := P_succ_true T 13 5 983040 p222 p223
theorem p220 : P T 15 6 983040 = true := P_succ_true T 14 5 983040 p221 p224
theorem p225 : P T 15 5 1015808 = true := P_succ_true T 14 4 1015808 p226 p227
theorem p219 : P T 16 6 983040 = true := P_succ_true T 15 5 983040 p220 p225
theorem p205 : P T 17 7 917504 = true := P_succ_true T 16 6 917504 p206 p219
theorem p175 : P T 18 8 786432 = true := P_succ_true T 17 7 786432 p176 p205
theorem p115 : P T 19 9 524288 = true := P_succ_true T 18 8 524288 p116 p175
theorem p1 : P T 20 10 0 = true := P_succ_true T 19 9 0 p2 p115
theorem p235 : P T 14 8 1064960 = true := P_succ_true T 13 7 1064960 p236 p237
theorem p233 : P T 15 9 1048576 = true := P_succ_true T 14 8 1048576 p234 p235
theorem p239 : P T 14 8 1081344 = true := P_succ_true T 13 7 1081344 p240 p241
theorem p242 : P T 14 7 1097728 = true := P_succ_true T 13 6 1097728 p243 p244
theorem p238 : P T 15 8 1081344 = true := P_succ_true T 14 7 1081344 p239 p242
theorem p232 : P T 16 9 1048576 = true := P_succ_true T 15 8 1048576 p233 p238
theorem p247 : P T 14 8 1114112 = true := P_succ_true T 13 7 1114112 p248 p249
theorem p250 : P T 14 7 1130496 = true := P_succ_true T 13 6 1130496 p251 p252
theorem p246 : P T 15 8 1114112 = true := P_succ_true T 14 7 1114112 p247 p250
theorem p254 : P T 14 7 1146880 = true := P_succ_true T 13 6 1146880 p255 p256
theorem p257 : P T 14 6 1163264 = true := P_succ_true T 13 5 1163264 p258 p259
theorem p253 : P T 15 7 1146880 = true := P_succ_true T 14 6 1146880 p254 p257
theorem p245 : P T 16 8 1114112 = true := P_succ_true T 15 7 1114112 p246 p253
theorem p231 : P T 17 9 1048576 = true := P_succ_true T 16 8 1048576 p232 p245
theorem p263 : P T 14 8 1179648 = true := P_succ_true T 13 7 1179648 p264 p265
theorem p266 : P T 14 7 1196032 = true := P_succ_true T 13 6 1196032 p267 p268
theorem p262 : P T 15 8 1179648 = true := P_succ_true T 14 7 1179648 p263 p266
theorem p270 : P T 14 7 1212416 = true := P_succ_true T 13 6 1212416 p271 p272
theorem p273 : P T 14 6 1228800 = true := P_succ_true T 13 5 1228800 p274 p275
theorem p269 : P T 15 7 1212416 = true := P_succ_true T 14 6 1212416 p270 p273
theorem p261 : P T 16 8 1179648 = true := P_succ_true T 15 7 1179648 p262 p269
theorem p278 : P T 14 7 1245184 = true := P_succ_true T 13 6 1245184 p279 p280
theorem p281 : P T 14 6 1261568 = true := P_succ_true T 13 5 1261568 p282 p283
theorem p277 : P T 15 7 1245184 = true := P_succ_true T 14 6 1245184 p278 p281
theorem p285 : P T 14 6 1277952 = true := P_succ_true T 13 5 1277952 p286 p287
theorem p284 : P T 15 6 1277952 = true := P_succ_true T 14 5 1277952 p285 p288
theorem p276 : P T 16 7 1245184 = true := P_succ_true T 15 6 1245184 p277 p284
theorem p260 : P T 17 8 1179648 = true := P_succ_true T 16 7 1179648 p261 p276
theorem p230 : P T 18 9 1048576 = true := P_succ_true T 17 8 1048576 p231 p260
theorem p293 : P T 14 8 1310720 = true := P_succ_true T 13 7 1310720 p294 p295
theorem p296 : P T 14 7 1327104 = true := P_succ_true T 13 6 1327104 p297 p298
theorem p292 : P T 15 8 1310720 = true := P_succ_true T 14 7 1310720 p293 p296
theorem p300 : P T 14 7 1343488 = true := P_succ_true T 13 6 1343488 p301 p302
theorem p303 : P T 14 6 1359872 = true := P_succ_true T 13 5 1359872 p304 p305
theorem p299 : P T 15 7 1343488 = true := P_succ_true T 14 6 1343488 p300 p303
theorem p291 : P T 16 8 1310720 = true := P_succ_true T 15 7 1310720 p292 p299
theorem p308 : P T 14 7 1376256 = true := P_succ_true T 13 6 1376256 p309 p310
theorem p311 : P T 14 6 1392640 = true := P_succ_true T 13 5 1392640 p312 p313
theorem p307 : P T 15 7 1376256 = true := P_succ_true T 14 6 1376256 p308 p311
theorem p315 : P T 14 6 1409024 = true := P_succ_true T 13 5 1409024 p316 p317
theorem p314 : P T 15 6 1409024 = true := P_succ_true T 14 5 1409024 p315 p318
theorem p306 : P T 16 7 1376256 = true := P_succ_true T 15 6 1376256 p307 p314
theorem p290 : P T 17 8 1310720 = true := P_succ_true T 16 7 1310720 p291 p306
theorem p322 : P T 14 7 1441792 = true := P_succ_true T 13 6 1441792 p323 p324
theorem p325 : P T 14 6 1458176 = true := P_succ_true T 13 5 1458176 p326 p327
theorem p321 : P T 15 7 1441792 = true := P_succ_true T 14 6 1441792 p322 p325
theorem p329 : P T 14 6 1474560 = true := P_succ_true T 13 5 1474560 p330 p331
theorem p328 : P T 15 6 1474560 = true := P_succ_true T 14 5 1474560 p329 p332
theorem p320 : P T 16 7 1441792 = true := P_succ_true T 15 6 1441792 p321 p328
theorem p335 : P T 14 6 1507328 = true := P_succ_true T 13 5 1507328 p336 p337
theorem p334 : P T 15 6 1507328 = true := P_succ_true T 14 5 1507328 p335 p338
theorem p339 : P T 15 5 1540096 = true := P_succ_true T 14 4 1540096 p340 p341
theorem p333 : P T 16 6 1507328 = true := P_succ_true T 15 5 1507328 p334 p339
theorem p319 : P T 17 7 1441792 = true := P_succ_true T 16 6 1441792 p320 p333
theorem p289 : P T 18 8 1310720 = true := P_succ_true T 17 7 1310720 p290 p319
theorem p229 : P T 19 9 1048576 = true := P_succ_true T 18 8 1048576 p230 p289
theorem p347 : P T 14 8 1572864 = true := P_succ_true T 13 7 1572864 p348 p349
theorem p350 : P T 14 7 1589248 = true := P_succ_true T 13 6 1589248 p351 p352
theorem p346 : P T 15 8 1572864 = true := P_succ_true T 14 7 1572864 p347 p350
theorem p354 : P T 14 7 1605632 = true := P_succ_true T 13 6 1605632 p355 p356
theorem p357 : P T 14 6 1622016 = true := P_succ_true T 13 5 1622016 p358 p359
theorem p353 : P T 15 7 1605632 = true := P_succ_true T 14 6 1605632 p354 p357
theorem p345 : P T 16 8 1572864 = true := P_succ_true T 15 7 1572864 p346 p353
theorem p362 : P T 14 7 1638400 = true := P_succ_true T 13 6 1638400 p363 p364
theorem p365 : P T 14 6 1654784 = true := P_succ_true T 13 5 1654784 p366 p367
theorem p361 : P T 15 7 1638400 = true := P_succ_true T 14 6 1638400 p362 p365
theorem p369 : P T 14 6 1671168 = true := P_succ_true T 13 5 1671168 p370 p371
theorem p368 : P T 15 6 1671168 = true := P_succ_true T 14 5 1671168 p369 p372
theorem p360 : P T 16 7 1638400 = true := P_succ_true T 15 6 1638400 p361 p368
theorem p344 : P T 17 8 1572864 = true := P_succ_true T 16 7 1572864 p345 p360
theorem p376 : P T 14 7 1703936 = true := P_succ_true T 13 6 1703936 p377 p378
theorem p379 : P T 14 6 1720320 = true := P_succ_true T 13 5 1720320 p380 p381
theorem p375 : P T 15 7 1703936 = true := P_succ_true T 14 6 1703936 p376 p379
theorem p383 : P T 14 6 1736704 = true := P_succ_true T 13 5 1736704 p384 p385
theorem p382 : P T 15 6 1736704 = true := P_succ_true T 14 5 1736704 p383 p386
theorem p374 : P T 16 7 1703936 = true := P_succ_true T 15 6 1703936 p375 p382
theorem p389 : P T 14 6 1769472 = true := P_succ_true T 13 5 1769472 p390 p391
theorem p388 : P T 15 6 1769472 = true := P_succ_true T 14 5 1769472 p389 p392
theorem p393 : P T 15 5 1802240 = true := P_succ_true T 14 4 1802240 p394 p395
theorem p387 : P T 16 6 1769472 = true := P_succ_true T 15 5 1769472 p388 p393
theorem p373 : P T 17 7 1703936 = true := P_succ_true T 16 6 1703936 p374 p387
theorem p343 : P T 18 8 1572864 = true := P_succ_true T 17 7 1572864 p344 p373
theorem p400 : P T 14 7 1835008 = true := P_succ_true T 13 6 1835008 p401 p402
theorem p403 : P T 14 6 1851392 = true := P_succ_true T 13 5 1851392 p404 p405
theorem p399 : P T 15 7 1835008 = true := P_succ_true T 14 6 1835008 p400 p403
theorem p407 : P T 14 6 1867776 = true := P_succ_true T 13 5 1867776 p408 p409
theorem p406 : P T 15 6 1867776 = true := P_succ_true T 14 5 1867776 p407 p410
theorem p398 : P T 16 7 1835008 = true := P_succ_true T 15 6 1835008 p399 p406
theorem p413 : P T 14 6 1900544 = true := P_succ_true T 13 5 1900544 p414 p415
theorem p412 : P T 15 6 1900544 = true := P_succ_true T 14 5 1900544 p413 p416
theorem p417 : P T 15 5 1933312 = true := P_succ_true T 14 4 1933312 p418 p419
theorem p411 : P T 16 6 1900544 = true := P_succ_true T 15 5 1900544 p412 p417
theorem p397 : P T 17 7 1835008 = true := P_succ_true T 16 6 1835008 p398 p411
theorem p423 : P T 14 6 1966080 = true := P_succ_true T 13 5 1966080 p424 p425
theorem p422 : P T 15 6 1966080 = true := P_succ_true T 14 5 1966080 p423 p426
theorem p427 : P T 15 5 1998848 = true := P_succ_true T 14 4 1998848 p428 p429
theorem p421 : P T 16 6 1966080 = true := P_succ_true T 15 5 1966080 p422 p427
theorem p431 : P T 15 5 2031616 = true := P_succ_true T 14 4 2031616 p432 p433
theorem p430 : P T 16 5 2031616 = true := P_succ_true T 15 4 2031616 p431 p434
theorem p420 : P T 17 6 1966080 = true := P_succ_true T 16 5 1966080 p421 p430
theorem p396 : P T 18 7 1835008 = true := P_succ_true T 17 6 1835008 p397 p420
theorem p342 : P T 19 8 1572864 = true := P_succ_true T 18 7 1572864 p343 p396
theorem p228 : P T 20 9 1048576 = true := P_succ_true T 19 8 1048576 p229 p342
theorem p0 : P T 21 10 0 = true := P_succ_true T 20 9 0 p1 p228
end XC_21_14_8_10_14
theorem C_21_14_8_10_14 : CovCheck.ok 21 14 8 10 14 XC_21_14_8_10_14.BL = true := ok_of 21 14 8 10 14 XC_21_14_8_10_14.BL XC_21_14_8_10_14.wfp XC_21_14_8_10_14.p0
#print axioms C_21_14_8_10_14
