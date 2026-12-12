import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207437_RED
open QVOEIS QVStrip

/-! OEIS A207437. Name: Number of n X 3 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 1 0 0 vertically. Offset 1. Data terms listed: 23 (the 22 from n = 2 on are checked here).

`a n` below is DEFINED as the number of n X 3 (n rows, 3 columns) binary arrays obeying the rule of the name
(`Avoid3.cntA`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of n X 3 (n rows, 3 columns) 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 1 0 0 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntA [(0, 0, 1), (0, 1, 0)] [(0, 0, 1), (1, 0, 0)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (0, 1, 0)] 3) (Avoid3.Pa [(0, 0, 1), (1, 0, 0)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (0, 1, 0)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [-2, 9, 2, -35, 16, 32, -22, -5, 6]

def claims : List Claim := [⟨[1, -6, 5, 22, -32, -16, 35, -2, -9, 2], 11⟩]
def data : List Int := [37, 108, 333, 1144, 4048, 14743, 54250, 201098, 747683, 2785178, 10383774, 38732585, 144511028, 539243500, 2012324661, 7509786472, 28026278000, 104594259855, 390348614698, 1456795959866, 5436826706395, 20290493971290]

/-- the kernel check (RED: data[0] + 1, this must FAIL) -/
theorem chk : C.check 26 claims 2 data = true := by decide +kernel


end QVStrip.AV.A207437_RED
