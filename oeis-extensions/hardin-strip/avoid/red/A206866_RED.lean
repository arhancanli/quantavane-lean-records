import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A206866_RED
open QVOEIS QVStrip

/-! OEIS A206866. Name: Number of n X 3 0..1 arrays avoiding 0 0 0 horizontally and 1 0 1 vertically. Offset 1. Data terms listed: 22 (the 21 from n = 2 on are checked here).

`a n` below is DEFINED as the number of n X 3 (n rows, 3 columns) binary arrays obeying the rule of the name
(`Avoid3.cntA`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of n X 3 (n rows, 3 columns) 0..1 arrays avoiding 0 0 0 horizontally and 1 0 1 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntA [(0, 0, 0)] [(1, 0, 1)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 0)] 3) (Avoid3.Pa [(1, 0, 1)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 0)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 7]
  e := 0
  ann := [-1, -2, 4, 8, 0, 4]

def claims : List Claim := [⟨[1, -4, 0, -8, -4, 2, 1], 8⟩]
def data : List Int := [50, 211, 889, 3967, 17737, 78799, 350017, 1555843, 6915889, 30739447, 136629265, 607288711, 2699272273, 11997693379, 53327205481, 237028156975, 1053540057337, 4682762813455, 20813890672513, 92513343672307, 411202253906785]

/-- the kernel check (RED: data[0] + 1, this must FAIL) -/
theorem chk : C.check 25 claims 2 data = true := by decide +kernel


end QVStrip.AV.A206866_RED
