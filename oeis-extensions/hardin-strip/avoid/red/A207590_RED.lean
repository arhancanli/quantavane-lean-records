import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207590_RED
open QVOEIS QVStrip

/-! OEIS A207590. Name: Number of 3 X n 0..1 arrays avoiding 0 0 0 and 0 0 1 horizontally and 0 0 1 and 1 1 1 vertically. Offset 1. Data terms listed: 28 (the 27 from n = 2 on are checked here).

`a n` below is DEFINED as the number of 3 X n (3 rows, n columns) binary arrays obeying the rule of the name
(`Avoid3.cntT`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of 3 X n (3 rows, n columns) 0..1 arrays avoiding 0 0 0 and 0 0 1 horizontally and 0 0 1 and 1 1 1 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntT [(0, 0, 0), (0, 0, 1)] [(0, 0, 1), (1, 1, 1)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (1, 1, 1)] 3) (Avoid3.Pa [(0, 0, 0), (0, 0, 1)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (1, 1, 1)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [0, 0, 3, 1]

def claims : List Claim := [⟨[1, -1, -3], 5⟩]
def data : List Int := [37, 60, 144, 324, 756, 1728, 3996, 9180, 21168, 48708, 112212, 258336, 594972, 1369980, 3154896, 7264836, 16729524, 38524032, 88712604, 204284700, 470422512, 1083276612, 2494544148, 5744373984, 13228006428, 30461128380, 70145147664]

/-- the kernel check (RED: data[0] + 1, this must FAIL) -/
theorem chk : C.check 31 claims 2 data = true := by decide +kernel


end QVStrip.AV.A207590_RED
