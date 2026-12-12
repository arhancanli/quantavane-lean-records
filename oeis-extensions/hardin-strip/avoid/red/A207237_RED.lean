import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207237_RED
open QVOEIS QVStrip

/-! OEIS A207237. Name: Number of nX3 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 0 1 0 vertically. Offset 1. Data terms listed: 25 (the 24 from n = 2 on are checked here).

`a n` below is DEFINED as the number of n X 3 (n rows, 3 columns) binary arrays obeying the rule of the name
(`Avoid3.cntA`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of n X 3 (n rows, 3 columns) 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 0 1 0 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntA [(0, 0, 0), (0, 1, 1)] [(0, 0, 1), (0, 1, 0)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 0), (0, 1, 1)] 3) (Avoid3.Pa [(0, 0, 1), (0, 1, 0)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 0), (0, 1, 1)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [1, 0, -4, -4, -2, 11, 13, 8, -10, -8, -12, 6, -1, 3]

def claims : List Claim := [⟨[1, -3, 1, -6, 12, 8, 10, -8, -13, -11, 2, 4, 4, 0, -1], 16⟩]
def data : List Int := [37, 102, 287, 882, 2491, 6759, 18528, 50244, 134284, 357919, 951428, 2517507, 6644999, 17514496, 46087746, 121122382, 318060011, 834615854, 2188807497, 5737757291, 15035923244, 39391026514, 103174230894, 270192214787]

/-- the kernel check (RED: data[0] + 1, this must FAIL) -/
theorem chk : C.check 32 claims 2 data = true := by decide +kernel


end QVStrip.AV.A207237_RED
