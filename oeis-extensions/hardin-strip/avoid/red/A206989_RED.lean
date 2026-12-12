import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A206989_RED
open QVOEIS QVStrip

/-! OEIS A206989. Name: Number of n X 3 0..1 arrays avoiding 0 0 0 horizontally and 1 1 1 vertically. Offset 1. Data terms listed: 22 (the 21 from n = 2 on are checked here).

`a n` below is DEFINED as the number of n X 3 (n rows, 3 columns) binary arrays obeying the rule of the name
(`Avoid3.cntA`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of n X 3 (n rows, 3 columns) 0..1 arrays avoiding 0 0 0 horizontally and 1 1 1 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntA [(0, 0, 0)] [(1, 1, 1)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 0)] 3) (Avoid3.Pa [(1, 1, 1)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 0)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 7]
  e := 0
  ann := [0, 1, -3, 1, -5, 11, 5, 3]

def claims : List Claim := [⟨[1, -3, -5, -11, 5, -1, 3, -1], 10⟩]
def data : List Int := [50, 174, 840, 3858, 17460, 80070, 365784, 1670838, 7636416, 34893438, 159444240, 728589330, 3329288484, 15213221238, 69517022592, 317658800982, 1451545657152, 6632855083422, 30308909178984, 138496917825186, 632863297956804]

/-- the kernel check (RED: data[0] + 1, this must FAIL) -/
theorem chk : C.check 25 claims 2 data = true := by decide +kernel


end QVStrip.AV.A206989_RED
