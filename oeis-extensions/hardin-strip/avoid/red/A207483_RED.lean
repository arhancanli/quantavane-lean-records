import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207483_RED
open QVOEIS QVStrip

/-! OEIS A207483. Name: Number of n X 3 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 1 1 and 1 1 0 vertically. Offset 1. Data terms listed: 27 (the 26 from n = 2 on are checked here).

`a n` below is DEFINED as the number of n X 3 (n rows, 3 columns) binary arrays obeying the rule of the name
(`Avoid3.cntA`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of n X 3 (n rows, 3 columns) 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 1 1 and 1 1 0 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntA [(0, 0, 0), (0, 1, 1)] [(0, 1, 1), (1, 1, 0)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 0), (0, 1, 1)] 3) (Avoid3.Pa [(0, 1, 1), (1, 1, 0)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 0), (0, 1, 1)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [0, -6, 13, 25, -47, -16, 48, -10, -13, 7]

def claims : List Claim := [⟨[1, -7, 13, 10, -48, 16, 47, -25, -13, 6], 11⟩]
def data : List Int := [37, 82, 177, 408, 942, 2233, 5348, 12994, 31873, 78920, 196862, 494329, 1248164, 3166802, 8067793, 20626904, 52898478, 136020345, 350558596, 905277122, 2341815073, 6067027656, 15738638142, 40874569785, 106260279044, 276481264786]

/-- the kernel check (RED: data[0] + 1, this must FAIL) -/
theorem chk : C.check 30 claims 2 data = true := by decide +kernel


end QVStrip.AV.A207483_RED
