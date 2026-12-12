import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207454_RED
open QVOEIS QVStrip

/-! OEIS A207454. Name: Number of 3 X n 0..1 arrays avoiding 0 0 0 and 0 0 1 horizontally and 0 0 1 and 1 0 1 vertically. Offset 1. Data terms listed: 24 (the 23 from n = 2 on are checked here).

`a n` below is DEFINED as the number of 3 X n (3 rows, n columns) binary arrays obeying the rule of the name
(`Avoid3.cntT`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of 3 X n (3 rows, n columns) 0..1 arrays avoiding 0 0 0 and 0 0 1 horizontally and 0 0 1 and 1 0 1 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntT [(0, 0, 0), (0, 0, 1)] [(0, 0, 1), (1, 0, 1)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (1, 0, 1)] 3) (Avoid3.Pa [(0, 0, 0), (0, 0, 1)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (1, 0, 1)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [0, -4, 2, 7, 1]

def claims : List Claim := [⟨[1, -1, -7, -2, 4], 6⟩]
def data : List Int := [37, 90, 330, 1008, 3354, 10710, 34884, 112530, 364722, 1179360, 3817938, 12352782, 39978180, 129366090, 418647162, 1354755024, 4384104618, 14187219750, 45910873476, 148570600866, 480784736226, 1555851810240, 5034842671650]

/-- the kernel check (RED: data[0] + 1, this must FAIL) -/
theorem chk : C.check 27 claims 2 data = true := by decide +kernel


end QVStrip.AV.A207454_RED
