import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207462_RED
open QVOEIS QVStrip

/-! OEIS A207462. Name: Number of n X 3 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 1 0 and 1 0 1 vertically. Offset 1. Data terms listed: 24 (the 23 from n = 2 on are checked here).

`a n` below is DEFINED as the number of n X 3 (n rows, 3 columns) binary arrays obeying the rule of the name
(`Avoid3.cntA`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of n X 3 (n rows, 3 columns) 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 1 0 and 1 0 1 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntA [(0, 0, 0), (0, 1, 1)] [(0, 1, 0), (1, 0, 1)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 0), (0, 1, 1)] 3) (Avoid3.Pa [(0, 1, 0), (1, 0, 1)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 0), (0, 1, 1)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [1, 1, -7, 4, -17, -23, 4, 15, 11, -4, 1, 3]

def claims : List Claim := [⟨[1, -3, -1, 4, -11, -15, -4, 23, 17, -4, 7, -1, -1], 14⟩]
def data : List Int := [37, 98, 358, 1152, 3910, 12994, 43596, 145678, 487502, 1630196, 5453054, 18238998, 61008244, 204063338, 682563198, 2283064944, 7636504950, 25542956650, 85437392020, 285775310062, 955875582398, 3197260259292, 10694355621414]

/-- the kernel check (RED: data[0] + 1, this must FAIL) -/
theorem chk : C.check 28 claims 2 data = true := by decide +kernel


end QVStrip.AV.A207462_RED
