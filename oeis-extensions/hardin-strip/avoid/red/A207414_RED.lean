import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207414_RED
open QVOEIS QVStrip

/-! OEIS A207414. Name: Number of nX3 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 1 1 and 1 0 1 vertically. Offset 1. Data terms listed: 26 (the 25 from n = 2 on are checked here).

`a n` below is DEFINED as the number of n X 3 (n rows, 3 columns) binary arrays obeying the rule of the name
(`Avoid3.cntA`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of n X 3 (n rows, 3 columns) 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 1 1 and 1 0 1 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntA [(0, 0, 1), (0, 1, 0)] [(0, 1, 1), (1, 0, 1)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (0, 1, 0)] 3) (Avoid3.Pa [(0, 1, 1), (1, 0, 1)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (0, 1, 0)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [-3, -3, 4, 17, 9, -7, -35, -13, 7, 33, -1, 7, -21, 7, -4, 4]

def claims : List Claim := [⟨[1, -4, 4, -7, 21, -7, 1, -33, -7, 13, 35, 7, -9, -17, -4, 3, 3], 18⟩]
def data : List Int := [37, 92, 241, 720, 1889, 4719, 12102, 30414, 74588, 182737, 445468, 1075185, 2583413, 6187826, 14753420, 35052328, 83069841, 196345572, 462972905, 1089545883, 2559508250, 6002666694, 14057272936, 32876868289, 76799290072]

/-- the kernel check (RED: data[0] + 1, this must FAIL) -/
theorem chk : C.check 36 claims 2 data = true := by decide +kernel


end QVStrip.AV.A207414_RED
