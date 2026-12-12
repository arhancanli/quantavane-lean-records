import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207070_RED
open QVOEIS QVStrip

/-! OEIS A207070. Name: Number of 3Xn 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 1 0 1 vertically. Offset 1. Data terms listed: 26 (the 25 from n = 2 on are checked here).

`a n` below is DEFINED as the number of 3 X n (3 rows, n columns) binary arrays obeying the rule of the name
(`Avoid3.cntT`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of 3 X n (3 rows, n columns) 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 1 0 1 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntT [(0, 0, 1), (0, 1, 0)] [(0, 0, 1), (1, 0, 1)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (1, 0, 1)] 3) (Avoid3.Pa [(0, 0, 1), (0, 1, 0)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (1, 0, 1)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [-16, 0, 24, 80, -4, -56, -228, 36, 39, 323, -64, 46, -305, 117, -119, 192, -89, 64, -56, 21, -9, 5]

def claims : List Claim := [⟨[1, -5, 9, -21, 56, -64, 89, -192, 119, -117, 305, -46, 64, -323, -39, -36, 228, 56, 4, -80, -24, 0, 16], 24⟩]
def data : List Int := [37, 102, 288, 896, 2499, 6634, 17848, 47192, 122200, 315315, 809784, 2063670, 5238225, 13261490, 33465000, 84237826, 211676500, 531027000, 1330245423, 3328592562, 8320844952, 20782671568, 51871277456, 129387019195, 322571437760]

/-- the kernel check (RED: data[0] + 1, this must FAIL) -/
theorem chk : C.check 48 claims 2 data = true := by decide +kernel


end QVStrip.AV.A207070_RED
