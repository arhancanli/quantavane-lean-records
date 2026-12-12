import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207306_RED
open QVOEIS QVStrip

/-! OEIS A207306. Name: Number of 3 X n 0..1 arrays avoiding 0 0 0 and 1 0 1 horizontally and 0 0 1 and 1 1 0 vertically. Offset 1. Data terms listed: 26 (the 25 from n = 2 on are checked here).

`a n` below is DEFINED as the number of 3 X n (3 rows, n columns) binary arrays obeying the rule of the name
(`Avoid3.cntT`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of 3 X n (3 rows, n columns) 0..1 arrays avoiding 0 0 0 and 1 0 1 horizontally and 0 0 1 and 1 1 0 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntT [(0, 0, 0), (1, 0, 1)] [(0, 0, 1), (1, 1, 0)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (1, 1, 0)] 3) (Avoid3.Pa [(0, 0, 0), (1, 0, 1)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (1, 1, 0)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [0, 0, 0, -2, -2, 1, 4, 6, 1, 1]

def claims : List Claim := [⟨[1, -1, -1, -6, -4, -1, 2, 2], 10⟩]
def data : List Int := [37, 98, 271, 665, 1675, 4344, 11081, 28136, 71908, 183709, 468421, 1195165, 3050758, 7784759, 19863812, 50690966, 129357269, 330093729, 842344955, 2149538940, 5485269169, 13997500468, 35719380356, 91150094557, 232600215969]

/-- the kernel check (RED: data[0] + 1, this must FAIL) -/
theorem chk : C.check 29 claims 2 data = true := by decide +kernel


end QVStrip.AV.A207306_RED
