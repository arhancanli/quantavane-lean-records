import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A206780_RED
open QVOEIS QVStrip

/-! OEIS A206780. Name: Number of nX3 0..1 arrays avoiding 0 0 1 horizontally and 0 1 1 vertically. Offset 1. Data terms listed: 23 (the 22 from n = 2 on are checked here).

`a n` below is DEFINED as the number of n X 3 (n rows, 3 columns) binary arrays obeying the rule of the name
(`Avoid3.cntA`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of n X 3 (n rows, 3 columns) 0..1 arrays avoiding 0 0 1 horizontally and 0 1 1 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntA [(0, 0, 1)] [(0, 1, 1)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 1)] 3) (Avoid3.Pa [(0, 1, 1)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 1)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 7]
  e := 0
  ann := [2, -5, -13, 34, 21, -75, 6, 57, -23, -10, 7]

def claims : List Claim := [⟨[1, -7, 10, 23, -57, -6, 75, -21, -34, 13, 5, -2], 13⟩]
def data : List Int := [50, 230, 1020, 4120, 16109, 61003, 227197, 834806, 3041436, 11009856, 39680145, 142545383, 510891025, 1827957230, 6532356532, 23322885552, 83216416445, 296774223739, 1058010185133, 3770863749966, 13437211488900, 47875876583016]

/-- the kernel check (RED: data[0] + 1, this must FAIL) -/
theorem chk : C.check 26 claims 2 data = true := by decide +kernel


end QVStrip.AV.A206780_RED
