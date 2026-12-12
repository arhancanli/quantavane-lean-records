import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207069_RED
open QVOEIS QVStrip

/-! OEIS A207069. Name: Number of 2 X n 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 1 0 1 vertically. Offset 1. Data terms listed: 29 (the 28 from n = 2 on are checked here).

`a n` below is DEFINED as the number of 2 X n (2 rows, n columns) binary arrays obeying the rule of the name
(`Avoid3.cntT`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of 2 X n (2 rows, n columns) 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 1 0 1 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntT [(0, 0, 1), (0, 1, 0)] [(0, 0, 1), (1, 0, 1)] 2 n

def C : Cert where
  M := mkM (2 ^ 2) (Avoid3.Qa [(0, 0, 1), (1, 0, 1)] 2) (Avoid3.Pa [(0, 0, 1), (0, 1, 0)] 2)
  v := v0 (2 ^ 2) (Avoid3.Qa [(0, 0, 1), (1, 0, 1)] 2)
  u := uL (2 ^ 2)
  n0 := 2
  early := [1, 4]
  e := 0
  ann := [-1, 0, 1, 3, 0, 0, -6, 3, -2, 3]

def claims : List Claim := [⟨[1, -3, 2, -3, 6, 0, 0, -3, -1, 0, 1], 12⟩]
def data : List Int := [17, 36, 81, 196, 441, 961, 2116, 4624, 10000, 21609, 46656, 100489, 216225, 465124, 1000000, 2149156, 4618201, 9922500, 21316689, 45792289, 98366724, 211295296, 453860416, 974875729, 2093977600, 4497714225, 9660727521, 20750402500]

/-- the kernel check (RED: data[0] + 1, this must FAIL) -/
theorem chk : C.check 32 claims 2 data = true := by decide +kernel


end QVStrip.AV.A207069_RED
