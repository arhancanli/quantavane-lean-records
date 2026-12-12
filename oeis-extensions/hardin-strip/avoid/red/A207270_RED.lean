import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207270_RED
open QVOEIS QVStrip

/-! OEIS A207270. Name: Number of 3 X n 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 1 1 and 1 0 1 vertically. Offset 1. Data terms listed: 29 (the 28 from n = 2 on are checked here).

`a n` below is DEFINED as the number of 3 X n (3 rows, n columns) binary arrays obeying the rule of the name
(`Avoid3.cntT`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of 3 X n (3 rows, n columns) 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 1 1 and 1 0 1 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntT [(0, 0, 0), (0, 1, 1)] [(0, 1, 1), (1, 0, 1)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 1, 1), (1, 0, 1)] 3) (Avoid3.Pa [(0, 0, 0), (0, 1, 1)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 1, 1), (1, 0, 1)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [0, 1, 0, -2, -6, 1, 9, 14, -4, -12, -16, -2, 6, 20, 6, -9, -12, 2, 4, 1]

def claims : List Claim := [⟨[1, -1, -4, -2, 12, 9, -6, -20, -6, 2, 16, 12, 4, -14, -9, -1, 6, 2, 0, -1], 21⟩]
def data : List Int := [37, 82, 217, 499, 1014, 2141, 4188, 8150, 15670, 29517, 55523, 103348, 191593, 353916, 651316, 1196664, 2193747, 4017137, 7347906, 13429145, 24530862, 44784850, 81739060, 149141623, 272067741, 496250336, 905026713, 1650411906]

/-- the kernel check (RED: data[0] + 1, this must FAIL) -/
theorem chk : C.check 43 claims 2 data = true := by decide +kernel


end QVStrip.AV.A207270_RED
