import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207421_RED
open QVOEIS QVStrip

/-! OEIS A207421. Name: Number of nX3 0..1 arrays avoiding 0 0 0 and 0 1 0 horizontally and 0 0 1 and 0 1 0 vertically. Offset 1. Data terms listed: 25 (the 24 from n = 2 on are checked here).

`a n` below is DEFINED as the number of n X 3 (n rows, 3 columns) binary arrays obeying the rule of the name
(`Avoid3.cntA`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of n X 3 (n rows, 3 columns) 0..1 arrays avoiding 0 0 0 and 0 1 0 horizontally and 0 0 1 and 0 1 0 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntA [(0, 0, 0), (0, 1, 0)] [(0, 0, 1), (0, 1, 0)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 0), (0, 1, 0)] 3) (Avoid3.Pa [(0, 0, 1), (0, 1, 0)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 0), (0, 1, 0)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [-1, -1, -2, -7, 4, 20, 35, 14, -42, -76, -34, 28, 56, 50, -29, 3, -30, 13, -4, 4]

def claims : List Claim := [⟨[1, -4, 4, -13, 30, -3, 29, -50, -56, -28, 34, 76, 42, -14, -35, -20, -4, 7, 2, 1, 1], 22⟩]
def data : List Int := [37, 114, 351, 1162, 3633, 11067, 33994, 103972, 315900, 959469, 2913192, 8833205, 26769585, 81116398, 245729000, 744251550, 2253989395, 6825832650, 20669704173, 62589261963, 189520870122, 573861525576, 1737611142984, 5261327251049]

/-- the kernel check (RED: data[0] + 1, this must FAIL) -/
theorem chk : C.check 44 claims 2 data = true := by decide +kernel


end QVStrip.AV.A207421_RED
