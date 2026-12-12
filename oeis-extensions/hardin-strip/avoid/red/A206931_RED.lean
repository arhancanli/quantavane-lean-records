import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A206931_RED
open QVOEIS QVStrip

/-! OEIS A206931. Name: Number of n X 3 0..1 arrays avoiding 0 0 0 horizontally and 0 1 1 vertically. Offset 1. Data terms listed: 24 (the 23 from n = 2 on are checked here).

`a n` below is DEFINED as the number of n X 3 (n rows, 3 columns) binary arrays obeying the rule of the name
(`Avoid3.cntA`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of n X 3 (n rows, 3 columns) 0..1 arrays avoiding 0 0 0 horizontally and 0 1 1 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntA [(0, 0, 0)] [(0, 1, 1)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 0)] 3) (Avoid3.Pa [(0, 1, 1)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 0)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 7]
  e := 0
  ann := [1, 0, -9, 0, 18, -6, -9, 6]

def claims : List Claim := [⟨[1, -6, 9, 6, -18, 0, 9, 0, -1], 10⟩]
def data : List Int := [50, 211, 811, 2791, 9055, 28081, 84403, 247705, 713857, 2027929, 5695201, 15845455, 43747201, 120004363, 327401947, 889103743, 2404885423, 6482464537, 17421401395, 46696588561, 124877198881, 333267920209, 887801858209]

/-- the kernel check (RED: data[0] + 1, this must FAIL) -/
theorem chk : C.check 27 claims 2 data = true := by decide +kernel


end QVStrip.AV.A206931_RED
