import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207443_RED
open QVOEIS QVStrip

/-! OEIS A207443. Name: Number of 3Xn 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 1 0 0 vertically. Offset 1. Data terms listed: 25 (the 24 from n = 2 on are checked here).

`a n` below is DEFINED as the number of 3 X n (3 rows, n columns) binary arrays obeying the rule of the name
(`Avoid3.cntT`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of 3 X n (3 rows, n columns) 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 1 0 0 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntT [(0, 0, 1), (0, 1, 0)] [(0, 0, 1), (1, 0, 0)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (1, 0, 0)] 3) (Avoid3.Pa [(0, 0, 1), (0, 1, 0)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (1, 0, 0)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [2, 0, 5, -11, -16, -27, 32, 43, 76, -52, -54, -92, 52, 12, 80, -48, 19, -35, 16, -5, 4]

def claims : List Claim := [⟨[1, -4, 5, -16, 35, -19, 48, -80, -12, -52, 92, 54, 52, -76, -43, -32, 27, 16, 11, -5, 0, -2], 23⟩]
def data : List Int := [37, 108, 323, 1058, 3223, 9515, 28426, 84486, 249106, 734637, 2166526, 6380211, 18782449, 55296998, 162765970, 479038288, 1409873905, 4149367138, 12211531035, 35938252497, 105765419940, 311263342522, 916033572652, 2695845174863]

/-- the kernel check (RED: data[0] + 1, this must FAIL) -/
theorem chk : C.check 46 claims 2 data = true := by decide +kernel


end QVStrip.AV.A207443_RED
