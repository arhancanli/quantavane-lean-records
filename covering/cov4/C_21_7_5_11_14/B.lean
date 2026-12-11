import CovPrune2
open CovCheck
namespace XC_21_7_5_11_14
def BL : List (List Nat) :=
  [[1,2,3,11,13,17,20],
  [1,2,4,5,6,8,9],
  [1,3,11,12,18,19,20],
  [1,7,10,14,16,17,18],
  [1,12,13,15,19,20,21],
  [2,3,12,13,17,18,19],
  [2,6,11,15,18,20,21],
  [2,7,10,12,14,16,19],
  [3,4,5,8,9,15,21],
  [3,6,7,10,13,14,16],
  [4,5,6,8,9,17,20],
  [4,5,8,9,11,13,18],
  [6,11,12,15,17,19,21],
  [7,10,11,14,16,20,21]]
def MS : List Nat := [594951,443,920581,238145,1857537,464902,1721378,305730,1065372,45668,590264,136600,1395744,1615424]
theorem hMS : BL.map mask = MS := by decide +kernel
theorem wfp : (lenL BL == 14 && allL (wf 21 7) BL) = true := by decide +kernel
noncomputable def T : Nat → Bool := fun S => anyL (fun B => hit 21 5 11 S B) MS
theorem htm : (5 : Nat) ≠ 11 := by decide
end XC_21_7_5_11_14
