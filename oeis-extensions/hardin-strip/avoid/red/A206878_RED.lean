import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A206878_RED
open QVOEIS QVStrip

/-! OEIS A206878. Name: Number of nX3 0..1 arrays avoiding 0 1 0 horizontally and 1 0 1 vertically. Offset 1. Data terms listed: 21 (the 20 from n = 2 on are checked here).

`a n` below is DEFINED as the number of n X 3 (n rows, 3 columns) binary arrays obeying the rule of the name
(`Avoid3.cntA`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of n X 3 (n rows, 3 columns) 0..1 arrays avoiding 0 1 0 horizontally and 1 0 1 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntA [(0, 1, 0)] [(1, 0, 1)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 1, 0)] 3) (Avoid3.Pa [(1, 0, 1)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 1, 0)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 7]
  e := 0
  ann := [-1, -1, 13, 11, -44, -22, 32, 11, 8, 24, -7, 5]

def claims : List Claim := [⟨[1, -5, 7, -24, -8, -11, -32, 22, 44, -11, -13, 1, 1], 14⟩]
def data : List Int := [50, 230, 1011, 4705, 22412, 105936, 497727, 2339729, 11013295, 51846666, 244013222, 1148355280, 5404522372, 25435928407, 119711433603, 563405871570, 2651594982047, 12479394172896, 58732688555813, 276417903263710]

/-- the kernel check (RED: data[0] + 1, this must FAIL) -/
theorem chk : C.check 28 claims 2 data = true := by decide +kernel


end QVStrip.AV.A206878_RED
