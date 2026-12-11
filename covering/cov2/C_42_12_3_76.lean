import CovSplit
open CovCheck
namespace XC_42_12_3_76
def BL : List (List Nat) :=
  [[9,11,14,16,22,23,27,28,31,37,38,41],
  [6,7,8,10,16,18,24,25,26,30,33,36],
  [1,2,5,9,10,18,19,20,23,24,31,32],
  [5,7,9,10,12,13,14,23,26,28,36,41],
  [1,3,4,7,12,14,15,16,18,31,33,37],
  [2,7,13,16,17,18,20,22,23,33,38,39],
  [3,11,12,14,17,18,19,21,26,35,38,42],
  [3,5,9,10,12,16,18,19,24,28,34,39],
  [1,3,6,11,13,15,16,24,26,28,29,39],
  [1,7,8,12,13,15,23,24,25,27,30,37],
  [2,7,10,15,19,26,27,34,35,36,37,42],
  [3,4,9,11,19,25,26,33,34,37,38,41],
  [1,5,11,13,18,22,27,31,32,37,39,40],
  [2,4,14,15,18,20,23,28,29,34,35,41],
  [6,7,8,11,15,20,21,32,37,38,39,41],
  [1,5,8,9,10,11,13,14,17,20,33,34],
  [1,9,11,12,14,21,24,33,35,36,38,40],
  [8,10,12,15,27,28,29,31,32,33,38,42],
  [5,6,7,8,12,14,17,19,22,27,35,40],
  [4,5,6,11,14,15,18,19,25,36,39,40],
  [6,9,10,11,12,15,17,23,27,38,39,42],
  [7,9,12,14,16,20,25,34,38,39,40,42],
  [3,5,7,10,11,17,21,22,26,31,32,36],
  [1,2,11,12,13,30,36,37,38,40,41,42],
  [9,12,13,15,17,19,20,24,31,33,36,41],
  [5,7,9,12,15,17,22,25,28,29,37,40],
  [8,11,15,16,19,20,21,28,29,30,35,36],
  [2,4,5,9,12,13,21,26,27,28,31,38],
  [4,10,12,16,21,22,23,25,29,30,34,38],
  [1,4,5,7,10,20,26,29,36,38,39,40],
  [5,6,11,23,24,27,29,30,33,34,36,38],
  [4,10,13,14,15,18,21,22,24,27,40,42],
  [1,3,8,15,16,19,22,23,32,36,38,40],
  [2,4,10,11,16,17,19,25,28,30,40,42],
  [2,3,4,22,24,28,32,33,36,37,39,42],
  [7,9,13,16,18,19,27,29,33,35,40,41],
  [1,2,3,9,12,15,16,17,19,21,34,35],
  [4,8,9,12,13,16,21,27,34,36,39,41],
  [6,14,16,19,20,21,24,26,31,34,37,40],
  [1,5,6,9,10,12,20,21,22,28,35,37],
  [4,5,6,9,16,22,23,24,26,35,38,42],
  [1,4,7,11,13,19,21,23,25,27,32,35],
  [4,5,12,17,23,30,31,35,36,39,40,42],
  [4,8,9,12,14,15,17,18,26,30,32,38],
  [2,5,8,13,14,16,17,29,31,36,37,42],
  [2,6,11,15,22,30,31,33,34,35,39,40],
  [1,4,6,7,9,17,22,24,30,34,41,42],
  [2,3,5,6,9,10,13,14,19,29,38,42],
  [4,8,11,12,19,20,22,24,25,29,31,42],
  [5,15,20,21,22,23,25,26,31,33,40,41],
  [2,6,9,10,12,16,17,24,26,27,32,41],
  [1,12,16,17,19,23,26,29,32,34,37,39],
  [3,4,5,8,9,10,23,30,33,35,37,40],
  [3,7,19,20,24,27,28,30,31,35,38,39],
  [5,9,10,11,17,18,24,29,35,37,38,41],
  [3,6,7,8,9,13,23,29,31,34,40,42],
  [2,3,8,11,12,18,20,23,26,27,30,40],
  [1,6,17,18,25,27,28,31,34,36,38,40],
  [3,6,12,13,18,22,25,29,32,35,36,41],
  [2,5,7,9,11,14,21,24,29,30,32,40],
  [5,8,9,13,18,19,22,26,28,30,34,37],
  [1,3,5,10,15,16,20,25,27,30,41,42],
  [9,13,17,20,25,26,28,32,33,35,40,42],
  [1,2,3,4,6,7,8,12,25,28,31,41],
  [2,5,8,10,13,19,21,22,33,39,41,42],
  [1,8,18,21,26,29,30,31,35,39,41,42],
  [1,2,9,12,14,22,25,26,27,29,33,39],
  [2,6,9,18,20,21,23,25,33,36,37,42],
  [3,8,14,17,21,23,24,25,28,39,40,41],
  [1,6,12,14,19,23,28,30,32,33,41,42],
  [5,7,11,12,16,18,21,28,32,33,34,42],
  [3,4,9,14,20,22,27,29,30,32,34,36],
  [2,5,8,9,13,15,24,25,32,34,35,38],
  [4,5,6,10,12,16,20,31,32,34,40,41],
  [9,10,13,14,16,25,30,31,32,35,37,39],
  [3,4,6,13,17,20,21,27,29,30,33,37]]
noncomputable def T : Nat → Bool := fun S => anyL (fun B => hit 42 3 3 S B) (BL.map mask)
theorem wfp : (lenL BL == 76 && allL (wf 42 12) BL) = true := by decide +kernel
theorem p26 : P T 16 3 0 = true := by decide +kernel
theorem p27 : P T 16 2 65536 = true := by decide +kernel
theorem p28 : P T 17 2 131072 = true := by decide +kernel
theorem p29 : P T 18 2 262144 = true := by decide +kernel
theorem p30 : P T 19 2 524288 = true := by decide +kernel
theorem p31 : P T 20 2 1048576 = true := by decide +kernel
theorem p32 : P T 21 2 2097152 = true := by decide +kernel
theorem p33 : P T 22 2 4194304 = true := by decide +kernel
theorem p34 : P T 23 2 8388608 = true := by decide +kernel
theorem p35 : P T 24 2 16777216 = true := by decide +kernel
theorem p36 : P T 25 2 33554432 = true := by decide +kernel
theorem p37 : P T 26 2 67108864 = true := by decide +kernel
theorem p38 : P T 27 2 134217728 = true := by decide +kernel
theorem p39 : P T 28 2 268435456 = true := by decide +kernel
theorem p40 : P T 29 2 536870912 = true := by decide +kernel
theorem p41 : P T 30 2 1073741824 = true := by decide +kernel
theorem p42 : P T 31 2 2147483648 = true := by decide +kernel
theorem p43 : P T 32 2 4294967296 = true := by decide +kernel
theorem p44 : P T 33 2 8589934592 = true := by decide +kernel
theorem p45 : P T 34 2 17179869184 = true := by decide +kernel
theorem p46 : P T 35 2 34359738368 = true := by decide +kernel
theorem p47 : P T 36 2 68719476736 = true := by decide +kernel
theorem p49 : P T 36 2 137438953472 = true := by decide +kernel
theorem p50 : P T 36 1 206158430208 = true := by decide +kernel
theorem p53 : P T 36 2 274877906944 = true := by decide +kernel
theorem p54 : P T 36 1 343597383680 = true := by decide +kernel
theorem p55 : P T 37 1 412316860416 = true := by decide +kernel
theorem p59 : P T 36 2 549755813888 = true := by decide +kernel
theorem p60 : P T 36 1 618475290624 = true := by decide +kernel
theorem p61 : P T 37 1 687194767360 = true := by decide +kernel
theorem p62 : P T 38 1 824633720832 = true := by decide +kernel
theorem p67 : P T 36 2 1099511627776 = true := by decide +kernel
theorem p68 : P T 36 1 1168231104512 = true := by decide +kernel
theorem p69 : P T 37 1 1236950581248 = true := by decide +kernel
theorem p70 : P T 38 1 1374389534720 = true := by decide +kernel
theorem p71 : P T 39 1 1649267441664 = true := by decide +kernel
theorem p77 : P T 36 2 2199023255552 = true := by decide +kernel
theorem p78 : P T 36 1 2267742732288 = true := by decide +kernel
theorem p79 : P T 37 1 2336462209024 = true := by decide +kernel
theorem p80 : P T 38 1 2473901162496 = true := by decide +kernel
theorem p81 : P T 39 1 2748779069440 = true := by decide +kernel
theorem p82 : P T 40 1 3298534883328 = true := by decide +kernel
theorem p25 : P T 17 3 0 = true := P_succ_true T 16 2 0 p26 p27
theorem p24 : P T 18 3 0 = true := P_succ_true T 17 2 0 p25 p28
theorem p23 : P T 19 3 0 = true := P_succ_true T 18 2 0 p24 p29
theorem p22 : P T 20 3 0 = true := P_succ_true T 19 2 0 p23 p30
theorem p21 : P T 21 3 0 = true := P_succ_true T 20 2 0 p22 p31
theorem p20 : P T 22 3 0 = true := P_succ_true T 21 2 0 p21 p32
theorem p19 : P T 23 3 0 = true := P_succ_true T 22 2 0 p20 p33
theorem p18 : P T 24 3 0 = true := P_succ_true T 23 2 0 p19 p34
theorem p17 : P T 25 3 0 = true := P_succ_true T 24 2 0 p18 p35
theorem p16 : P T 26 3 0 = true := P_succ_true T 25 2 0 p17 p36
theorem p15 : P T 27 3 0 = true := P_succ_true T 26 2 0 p16 p37
theorem p14 : P T 28 3 0 = true := P_succ_true T 27 2 0 p15 p38
theorem p13 : P T 29 3 0 = true := P_succ_true T 28 2 0 p14 p39
theorem p12 : P T 30 3 0 = true := P_succ_true T 29 2 0 p13 p40
theorem p11 : P T 31 3 0 = true := P_succ_true T 30 2 0 p12 p41
theorem p10 : P T 32 3 0 = true := P_succ_true T 31 2 0 p11 p42
theorem p9 : P T 33 3 0 = true := P_succ_true T 32 2 0 p10 p43
theorem p8 : P T 34 3 0 = true := P_succ_true T 33 2 0 p9 p44
theorem p7 : P T 35 3 0 = true := P_succ_true T 34 2 0 p8 p45
theorem p6 : P T 36 3 0 = true := P_succ_true T 35 2 0 p7 p46
theorem p5 : P T 37 3 0 = true := P_succ_true T 36 2 0 p6 p47
theorem p48 : P T 37 2 137438953472 = true := P_succ_true T 36 1 137438953472 p49 p50
theorem p4 : P T 38 3 0 = true := P_succ_true T 37 2 0 p5 p48
theorem p52 : P T 37 2 274877906944 = true := P_succ_true T 36 1 274877906944 p53 p54
theorem p51 : P T 38 2 274877906944 = true := P_succ_true T 37 1 274877906944 p52 p55
theorem p3 : P T 39 3 0 = true := P_succ_true T 38 2 0 p4 p51
theorem p58 : P T 37 2 549755813888 = true := P_succ_true T 36 1 549755813888 p59 p60
theorem p57 : P T 38 2 549755813888 = true := P_succ_true T 37 1 549755813888 p58 p61
theorem p56 : P T 39 2 549755813888 = true := P_succ_true T 38 1 549755813888 p57 p62
theorem p2 : P T 40 3 0 = true := P_succ_true T 39 2 0 p3 p56
theorem p66 : P T 37 2 1099511627776 = true := P_succ_true T 36 1 1099511627776 p67 p68
theorem p65 : P T 38 2 1099511627776 = true := P_succ_true T 37 1 1099511627776 p66 p69
theorem p64 : P T 39 2 1099511627776 = true := P_succ_true T 38 1 1099511627776 p65 p70
theorem p63 : P T 40 2 1099511627776 = true := P_succ_true T 39 1 1099511627776 p64 p71
theorem p1 : P T 41 3 0 = true := P_succ_true T 40 2 0 p2 p63
theorem p76 : P T 37 2 2199023255552 = true := P_succ_true T 36 1 2199023255552 p77 p78
theorem p75 : P T 38 2 2199023255552 = true := P_succ_true T 37 1 2199023255552 p76 p79
theorem p74 : P T 39 2 2199023255552 = true := P_succ_true T 38 1 2199023255552 p75 p80
theorem p73 : P T 40 2 2199023255552 = true := P_succ_true T 39 1 2199023255552 p74 p81
theorem p72 : P T 41 2 2199023255552 = true := P_succ_true T 40 1 2199023255552 p73 p82
theorem p0 : P T 42 3 0 = true := P_succ_true T 41 2 0 p1 p72
end XC_42_12_3_76
theorem C_42_12_3_76 : CovCheck.ok 42 12 3 3 76 XC_42_12_3_76.BL = true := ok_of 42 12 3 3 76 XC_42_12_3_76.BL XC_42_12_3_76.wfp XC_42_12_3_76.p0
#print axioms C_42_12_3_76
