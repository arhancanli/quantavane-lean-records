import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207026_RED
open QVOEIS QVStrip

/-! OEIS A207026. Name: Number of 3Xn 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 1 0 1 vertically. Offset 1. Data terms listed: 29 (the 28 from n = 2 on are checked here).

`a n` below is DEFINED as the number of 3 X n (3 rows, n columns) binary arrays obeying the rule of the name
(`Avoid3.cntT`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of 3 X n (3 rows, n columns) 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 1 0 1 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntT [(0, 0, 0), (0, 1, 1)] [(0, 0, 1), (1, 0, 1)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (1, 0, 1)] 3) (Avoid3.Pa [(0, 0, 0), (0, 1, 1)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (1, 0, 1)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [0, 1, -1, 0, -2, 0, -4, 9, 3, 3, -7, 1, -15, 1, 11, 12, -10, -5, 1, 3]

def claims : List Claim := [⟨[1, -3, -1, 5, 10, -12, -11, -1, 15, -1, 7, -3, -3, -9, 4, 0, 2, 0, 1, -1], 21⟩]
def data : List Int := [37, 90, 252, 624, 1350, 3025, 6256, 12788, 25792, 50630, 99012, 190920, 365041, 694038, 1309524, 2460150, 4599952, 8565768, 15899422, 29415965, 54278252, 99908040, 183482116, 336298170, 615243752, 1123669472, 2049072321, 3731220822]

/-- the kernel check (RED: data[0] + 1, this must FAIL) -/
theorem chk : C.check 43 claims 2 data = true := by decide +kernel


end QVStrip.AV.A207026_RED
