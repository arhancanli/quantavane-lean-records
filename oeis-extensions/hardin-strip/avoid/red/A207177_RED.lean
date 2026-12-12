import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207177_RED
open QVOEIS QVStrip

/-! OEIS A207177. Name: Number of n X 3 0..1 arrays avoiding 0 0 0 horizontally and 0 1 0 vertically. Offset 1. Data terms listed: 21 (the 20 from n = 2 on are checked here).

`a n` below is DEFINED as the number of n X 3 (n rows, 3 columns) binary arrays obeying the rule of the name
(`Avoid3.cntA`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of n X 3 (n rows, 3 columns) 0..1 arrays avoiding 0 0 0 horizontally and 0 1 0 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntA [(0, 0, 0)] [(0, 1, 0)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 0)] 3) (Avoid3.Pa [(0, 1, 0)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 0)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 7]
  e := 0
  ann := [-1, -2, -1, 6, 23, 12, 2, 4]

def claims : List Claim := [⟨[1, -4, -2, -12, -23, -6, 1, 2, 1], 10⟩]
def data : List Int := [50, 241, 1171, 5917, 30067, 151981, 767377, 3877045, 19592047, 98998267, 500220187, 2527540111, 12771357967, 64532102977, 326072549563, 1647603384079, 8325132536305, 42065847045655, 212553428463613, 1074005709153595]

/-- the kernel check (RED: data[0] + 1, this must FAIL) -/
theorem chk : C.check 24 claims 2 data = true := by decide +kernel


end QVStrip.AV.A207177_RED
