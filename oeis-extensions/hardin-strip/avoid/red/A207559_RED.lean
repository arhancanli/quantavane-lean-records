import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207559_RED
open QVOEIS QVStrip

/-! OEIS A207559. Name: Number of n X 3 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 1 1 and 1 1 0 vertically. Offset 1. Data terms listed: 25 (the 24 from n = 2 on are checked here).

`a n` below is DEFINED as the number of n X 3 (n rows, 3 columns) binary arrays obeying the rule of the name
(`Avoid3.cntA`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of n X 3 (n rows, 3 columns) 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 1 1 and 1 1 0 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntA [(0, 0, 1), (0, 1, 0)] [(0, 1, 1), (1, 1, 0)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (0, 1, 0)] 3) (Avoid3.Pa [(0, 1, 1), (1, 1, 0)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (0, 1, 0)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [-3, 10, 6, -39, 12, 36, -21, -6, 6]

def claims : List Claim := [⟨[1, -6, 6, 21, -36, -12, 39, -6, -10, 3], 11⟩]
def data : List Int := [37, 92, 221, 618, 1690, 4861, 13900, 40452, 117717, 345002, 1012682, 2983173, 8803252, 26036140, 77123437, 228815946, 679742490, 2021736365, 6019369820, 17938267476, 53500929061, 159681492682, 476893979146, 1425053001333]

/-- the kernel check (RED: data[0] + 1, this must FAIL) -/
theorem chk : C.check 28 claims 2 data = true := by decide +kernel


end QVStrip.AV.A207559_RED
