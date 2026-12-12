import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207089_RED
open QVOEIS QVStrip

/-! OEIS A207089. Name: Number of 3 X n 0..1 arrays avoiding 0 0 0 horizontally and 0 0 1 vertically. Offset 1. Data terms listed: 20 (the 19 from n = 2 on are checked here).

`a n` below is DEFINED as the number of 3 X n (3 rows, n columns) binary arrays obeying the rule of the name
(`Avoid3.cntT`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of 3 X n (3 rows, n columns) 0..1 arrays avoiding 0 0 0 horizontally and 0 0 1 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntT [(0, 0, 0)] [(0, 0, 1)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 1)] 3) (Avoid3.Pa [(0, 0, 0)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 1)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 7]
  e := 0
  ann := [64, -32, -8, -111, 6, 29, 48, 11, 2]

def claims : List Claim := [⟨[1, -2, -11, -48, -29, -6, 111, 8, 32, -64], 11⟩]
def data : List Int := [50, 241, 1393, 7915, 44065, 248525, 1398065, 7855615, 44186849, 248469913, 1397116033, 7856468163, 44178243889, 248421665301, 1396925252001, 7855169243255, 44171085215953, 248382373987585, 1396700728871121]

/-- the kernel check (RED: data[0] + 1, this must FAIL) -/
theorem chk : C.check 23 claims 2 data = true := by decide +kernel


end QVStrip.AV.A207089_RED
