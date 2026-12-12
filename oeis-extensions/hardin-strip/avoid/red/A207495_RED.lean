import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207495_RED
open QVOEIS QVStrip

/-! OEIS A207495. Name: Number of n X 3 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 1 0 0 vertically. Offset 1. Data terms listed: 24 (the 23 from n = 2 on are checked here).

`a n` below is DEFINED as the number of n X 3 (n rows, 3 columns) binary arrays obeying the rule of the name
(`Avoid3.cntA`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of n X 3 (n rows, 3 columns) 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 1 0 0 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntA [(0, 0, 0), (0, 1, 1)] [(0, 0, 1), (1, 0, 0)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 0), (0, 1, 1)] 3) (Avoid3.Pa [(0, 0, 1), (1, 0, 0)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 0), (0, 1, 1)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [-1, -1, 8, 6, -14, -2, 5]

def claims : List Claim := [⟨[1, -5, 2, 14, -6, -8, 1, 1], 9⟩]
def data : List Int := [37, 102, 297, 932, 2974, 9723, 32164, 107568, 362291, 1226924, 4170948, 14218841, 48567776, 166128066, 568812225, 1948947544, 6681079858, 22911053867, 78586955264, 269607037796, 925049643523, 3174213970624, 10892652172048]

/-- the kernel check (RED: data[0] + 1, this must FAIL) -/
theorem chk : C.check 27 claims 2 data = true := by decide +kernel


end QVStrip.AV.A207495_RED
