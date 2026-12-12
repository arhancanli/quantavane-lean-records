import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207427_RED
open QVOEIS QVStrip

/-! OEIS A207427. Name: Number of 3Xn 0..1 arrays avoiding 0 0 0 and 0 1 0 horizontally and 0 0 1 and 0 1 0 vertically. Offset 1. Data terms listed: 23 (the 22 from n = 2 on are checked here).

`a n` below is DEFINED as the number of 3 X n (3 rows, n columns) binary arrays obeying the rule of the name
(`Avoid3.cntT`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of 3 X n (3 rows, n columns) 0..1 arrays avoiding 0 0 0 and 0 1 0 horizontally and 0 0 1 and 0 1 0 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntT [(0, 0, 0), (0, 1, 0)] [(0, 0, 1), (0, 1, 0)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (0, 1, 0)] 3) (Avoid3.Pa [(0, 0, 0), (0, 1, 0)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (0, 1, 0)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [1, -5, 5, -2, -27, 153, -202, 315, -285, -288, 261, -693, 592, 307, -115, 430, -315, -183, 54, -53, 35, 16, -3, 3]

def claims : List Claim := [⟨[1, -3, 3, -16, -35, 53, -54, 183, 315, -430, 115, -307, -592, 693, -261, 288, 285, -315, 202, -153, 27, 2, -5, 5, -1], 26⟩]
def data : List Int := [37, 114, 361, 1425, 5625, 20550, 75076, 282494, 1062961, 3953885, 14707225, 54963220, 205406224, 766145724, 2857650849, 10667504721, 39821399809, 148599935192, 554524472896, 2069606677336, 7724225004001, 28826640215153]

/-- the kernel check (RED: data[0] + 1, this must FAIL) -/
theorem chk : C.check 52 claims 2 data = true := by decide +kernel


end QVStrip.AV.A207427_RED
