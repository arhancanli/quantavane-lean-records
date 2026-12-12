import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207112_RED
open QVOEIS QVStrip

/-! OEIS A207112. Name: Number of 3Xn 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 1 1 0 vertically. Offset 1. Data terms listed: 28 (the 27 from n = 2 on are checked here).

`a n` below is DEFINED as the number of 3 X n (3 rows, n columns) binary arrays obeying the rule of the name
(`Avoid3.cntT`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of 3 X n (3 rows, n columns) 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 1 1 0 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntT [(0, 0, 0), (0, 1, 1)] [(0, 0, 1), (1, 1, 0)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (1, 1, 0)] 3) (Avoid3.Pa [(0, 0, 0), (0, 1, 1)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (1, 1, 0)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [1, -2, -2, 1, 8, -2, -1, -3, -2, -12, 9, 13, 3, -13, -2, 3, 2]

def claims : List Claim := [⟨[1, -2, -3, 2, 13, -3, -13, -9, 12, 2, 3, 1, 2, -8, -1, 2, 2, -1], 19⟩]
def data : List Int := [37, 98, 271, 677, 1504, 3399, 7220, 15184, 31664, 64749, 132543, 268994, 544151, 1099824, 2215226, 4461522, 8974915, 18040615, 36261642, 72844037, 146324852, 293885650, 590165228, 1185140667, 2379732659, 4778367860, 9594547523]

/-- the kernel check (RED: data[0] + 1, this must FAIL) -/
theorem chk : C.check 38 claims 2 data = true := by decide +kernel


end QVStrip.AV.A207112_RED
