import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207341_RED
open QVOEIS QVStrip

/-! OEIS A207341. Name: Number of nX3 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 0 and 1 1 1 vertically. Offset 1. Data terms listed: 25 (the 24 from n = 2 on are checked here).

`a n` below is DEFINED as the number of n X 3 (n rows, 3 columns) binary arrays obeying the rule of the name
(`Avoid3.cntA`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of n X 3 (n rows, 3 columns) 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 0 and 1 1 1 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntA [(0, 0, 0), (0, 1, 1)] [(0, 0, 0), (1, 1, 1)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 0), (0, 1, 1)] 3) (Avoid3.Pa [(0, 0, 0), (1, 1, 1)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 0), (0, 1, 1)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [0, 0, -1, -2, 2, -8, -17, -10, 13, 16, 4, 0]

def claims : List Claim := [⟨[1, 0, -4, -16, -13, 10, 17, 8, -2, 2, 1], 14⟩]
def data : List Int := [37, 84, 292, 912, 2812, 8928, 28152, 87972, 277292, 872524, 2738692, 8615772, 27093728, 85142632, 267722916, 841747760, 2646047052, 8319199464, 26155059448, 82225749476, 258510349884, 812729058372, 2555098454212, 8032934120092]

/-- the kernel check (RED: data[0] + 1, this must FAIL) -/
theorem chk : C.check 28 claims 2 data = true := by decide +kernel


end QVStrip.AV.A207341_RED
