import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207243_RED
open QVOEIS QVStrip

/-! OEIS A207243. Name: Number of 3Xn 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 0 1 0 vertically. Offset 1. Data terms listed: 28 (the 27 from n = 2 on are checked here).

`a n` below is DEFINED as the number of 3 X n (3 rows, n columns) binary arrays obeying the rule of the name
(`Avoid3.cntT`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of 3 X n (3 rows, n columns) 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 0 1 0 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntT [(0, 0, 0), (0, 1, 1)] [(0, 0, 1), (0, 1, 0)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (0, 1, 0)] 3) (Avoid3.Pa [(0, 0, 0), (0, 1, 1)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (0, 1, 0)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [0, 0, 1, -2, 1, -1, -1, 0, 8, -2, -4, 2, -6, -6, 8, 12, -7, -6, 1, 3]

def claims : List Claim := [⟨[1, -4, 3, 3, 4, -16, 8, -2, 8, -10, 14, -12, 4, -4, 5, -4, 3, -1], 19⟩]
def data : List Int := [37, 102, 283, 699, 1526, 3355, 6888, 13954, 27816, 54211, 105147, 201340, 382799, 723838, 1359688, 2544322, 4740623, 8801291, 16292518, 30071783, 55371672, 101727342, 186506700, 341316455, 623552411, 1137394900, 2071676507]

/-- the kernel check (RED: data[0] + 1, this must FAIL) -/
theorem chk : C.check 41 claims 2 data = true := by decide +kernel


end QVStrip.AV.A207243_RED
