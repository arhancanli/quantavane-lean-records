import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207025_RED
open QVOEIS QVStrip

/-! OEIS A207025. Name: Number of 2 X n 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 1 0 1 vertically. Offset 1. Data terms listed: 31 (the 30 from n = 2 on are checked here).

`a n` below is DEFINED as the number of 2 X n (2 rows, n columns) binary arrays obeying the rule of the name
(`Avoid3.cntT`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of 2 X n (2 rows, n columns) 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 1 0 1 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntT [(0, 0, 0), (0, 1, 1)] [(0, 0, 1), (1, 0, 1)] 2 n

def C : Cert where
  M := mkM (2 ^ 2) (Avoid3.Qa [(0, 0, 1), (1, 0, 1)] 2) (Avoid3.Pa [(0, 0, 0), (0, 1, 1)] 2)
  v := v0 (2 ^ 2) (Avoid3.Qa [(0, 0, 1), (1, 0, 1)] 2)
  u := uL (2 ^ 2)
  n0 := 2
  early := [1, 4]
  e := 0
  ann := [-1, 1, 0, 1, 0, 2, -4, -1, 1, 2]

def claims : List Claim := [⟨[1, -2, -1, 1, 4, -2, 0, -1, 0, -1, 1], 12⟩]
def data : List Int := [17, 36, 81, 169, 324, 625, 1156, 2116, 3844, 6889, 12321, 21904, 38809, 68644, 121104, 213444, 375769, 660969, 1162084, 2042041, 3587236, 6300100, 11062276, 19421649, 34093921, 59845696, 105042001, 184362084, 323568144, 567868900]

/-- the kernel check (RED: data[0] + 1, this must FAIL) -/
theorem chk : C.check 34 claims 2 data = true := by decide +kernel


end QVStrip.AV.A207025_RED
