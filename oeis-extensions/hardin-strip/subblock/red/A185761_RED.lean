import QVStrip

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.A185761_RED
open QVOEIS QVStrip

/-! OEIS A185761. Name: Number of (n+1) X 2 binary arrays with no 2 X 2 subblock trace equal to any horizontal or vertical neighbor 2 X 2 subblock trace. Offset 1. Data terms listed: 26.

`a n` below is DEFINED as the number of (n+1) X 2 binary arrays obeying the rule of the name (`QVStrip.cnt`, a
Fintype.card of a subtype of `Fin (n+1) → Fin 2 → Fin 2`).  The general lemma `QVStrip.strip_sound` (proved once)
turns the kernel check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself. -/

/-- the number of (n+1) X 2 binary arrays with no 2 X 2 subblock trace equal to any horizontal or vertical neighbour 2 X 2 subblock trace -/
noncomputable abbrev a (n : ℕ) : ℕ := cnt trF 2 n

def C : Cert where
  M := mkM (2 ^ 2) (Qc trF 2) (Pc trF 2)
  v := v0 (2 ^ 2) (Qc trF 2)
  u := uL (2 ^ 2)
  n0 := 1
  early := [4]
  e := 0
  ann := [0, 4, 1]

def claims : List Claim := [⟨[1, -1, -4], 3⟩]
def data : List Int := [17, 40, 104, 264, 680, 1736, 4456, 11400, 29224, 74824, 191720, 491016, 1257896, 3221960, 8253544, 21141384, 54155560, 138721096, 355343336, 910227720, 2331601064, 5972511944, 15298916200, 39188963976, 100384628776, 257140484680]

/-- the kernel check (RED: data[0] + 1, this must FAIL) -/
theorem chk : C.check 27 claims 1 data = true := by decide +kernel


end QVStrip.A185761_RED
