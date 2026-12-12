import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207363_RED
open QVOEIS QVStrip

/-! OEIS A207363. Name: Number of n X 3 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 0 1 1 vertically. Offset 1. Data terms listed: 36 (the 35 from n = 2 on are checked here).

`a n` below is DEFINED as the number of n X 3 (n rows, 3 columns) binary arrays obeying the rule of the name
(`Avoid3.cntA`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of n X 3 (n rows, 3 columns) 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 0 1 1 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntA [(0, 0, 0), (0, 1, 1)] [(0, 0, 1), (0, 1, 1)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 0), (0, 1, 1)] 3) (Avoid3.Pa [(0, 0, 1), (0, 1, 1)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 0), (0, 1, 1)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [1, -2, -2, 6, 0, -6, 2, 2]

def claims : List Claim := [⟨[1, -2, -2, 6, 0, -6, 2, 2, -1], 10⟩]
def data : List Int := [37, 90, 225, 420, 784, 1260, 2025, 2970, 4356, 6006, 8281, 10920, 14400, 18360, 23409, 29070, 36100, 43890, 53361, 63756, 76176, 89700, 105625, 122850, 142884, 164430, 189225, 215760, 246016, 278256, 314721, 353430, 396900, 442890, 494209]

/-- the kernel check (RED: data[0] + 1, this must FAIL) -/
theorem chk : C.check 39 claims 2 data = true := by decide +kernel


end QVStrip.AV.A207363_RED
