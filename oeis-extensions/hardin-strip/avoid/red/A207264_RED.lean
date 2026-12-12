import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207264_RED
open QVOEIS QVStrip

/-! OEIS A207264. Name: Number of nX3 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 1 1 and 1 0 1 vertically. Offset 1. Data terms listed: 28 (the 27 from n = 2 on are checked here).

`a n` below is DEFINED as the number of n X 3 (n rows, 3 columns) binary arrays obeying the rule of the name
(`Avoid3.cntA`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of n X 3 (n rows, 3 columns) 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 1 1 and 1 0 1 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntA [(0, 0, 0), (0, 1, 1)] [(0, 1, 1), (1, 0, 1)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 0), (0, 1, 1)] 3) (Avoid3.Pa [(0, 1, 1), (1, 0, 1)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 0), (0, 1, 1)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [0, -2, 2, 1, 6, -6, 1, -17, 21, -16, 25, -22, 12, -9, 5]

def claims : List Claim := [⟨[1, -5, 9, -12, 22, -25, 16, -21, 17, -1, 6, -6, -1, -2, 2], 16⟩]
def data : List Int := [37, 82, 193, 488, 1087, 2305, 4932, 10416, 21716, 45333, 94798, 198291, 415803, 874740, 1845166, 3902324, 8273999, 17581622, 37429453, 79812519, 170419522, 364296166, 779456642, 1669010171, 3575965948, 7665561753, 16438759769]

/-- the kernel check (RED: data[0] + 1, this must FAIL) -/
theorem chk : C.check 33 claims 2 data = true := by decide +kernel


end QVStrip.AV.A207264_RED
