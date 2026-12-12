import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207584_RED
open QVOEIS QVStrip

/-! OEIS A207584. Name: Number of n X 3 0..1 arrays avoiding 0 0 0 and 0 0 1 horizontally and 0 0 1 and 1 1 1 vertically. Offset 1. Data terms listed: 29 (the 28 from n = 2 on are checked here).

`a n` below is DEFINED as the number of n X 3 (n rows, 3 columns) binary arrays obeying the rule of the name
(`Avoid3.cntA`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of n X 3 (n rows, 3 columns) 0..1 arrays avoiding 0 0 0 and 0 0 1 horizontally and 0 0 1 and 1 1 1 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntA [(0, 0, 0), (0, 0, 1)] [(0, 0, 1), (1, 1, 1)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 0), (0, 0, 1)] 3) (Avoid3.Pa [(0, 0, 1), (1, 1, 1)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 0), (0, 0, 1)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [0, -1, 0, -2, 3, -3, 1, -8, -1, -2, 4, 1, 1]

def claims : List Claim := [⟨[1, -1, -1, -4, 2, 1, 8, -1, 3, -3, 2, 0, 1], 15⟩]
def data : List Int := [37, 60, 144, 312, 612, 1250, 2516, 4968, 9796, 19256, 37740, 73704, 143810, 280340, 545664, 1061676, 2064584, 4012968, 7798252, 15150258, 29428972, 57157720, 111001924, 215555184, 418562876, 812728688, 1578038530, 3063930012]

/-- the kernel check (RED: data[0] + 1, this must FAIL) -/
theorem chk : C.check 32 claims 2 data = true := by decide +kernel


end QVStrip.AV.A207584_RED
