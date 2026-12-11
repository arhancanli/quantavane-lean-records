import CovPrune2
open CovCheck
namespace XC_25_9_4_8_9_RED
def BL : List (List Nat) :=
  [[1,2,3,4,9,17,20,21,23],
  [1,2,6,9,12,15,18,23,24],
  [1,3,6,12,15,18,20,21,24],
  [1,7,10,11,13,14,19,22,25],
  [2,3,5,8,9,16,20,21,23],
  [4,5,6,13,16,18,19,22,25],
  [4,7,8,10,11,12,14,15,24],
  [5,6,7,10,11,14,16,17,18]]
def MS : List Nat := [5832975,12732707,10111013,19150401,5800342,19304504,8416968,239216]
theorem hMS : BL.map mask = MS := by decide +kernel
theorem wfp : (lenL BL == 8 && allL (wf 25 9) BL) = true := by decide +kernel
noncomputable def T : Nat → Bool := fun S => anyL (fun B => hit 25 4 8 S B) MS
theorem htm : (4 : Nat) ≠ 8 := by decide
end XC_25_9_4_8_9_RED
