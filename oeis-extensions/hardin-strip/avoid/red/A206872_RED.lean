import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A206872_RED
open QVOEIS QVStrip

/-! OEIS A206872. Name: Number of 3 X n 0..1 arrays avoiding 0 0 0 horizontally and 1 0 1 vertically. Offset 1. Data terms listed: 21 (the 20 from n = 2 on are checked here).

`a n` below is DEFINED as the number of 3 X n (3 rows, n columns) binary arrays obeying the rule of the name
(`Avoid3.cntT`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of 3 X n (3 rows, n columns) 0..1 arrays avoiding 0 0 0 horizontally and 1 0 1 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntT [(0, 0, 0)] [(1, 0, 1)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(1, 0, 1)] 3) (Avoid3.Pa [(0, 0, 0)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(1, 0, 1)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 7]
  e := 0
  ann := [4, -2, 5, -31, 1, -13, 27, 7, 3]

def claims : List Claim := [⟨[1, -3, -7, -27, 13, -1, 31, -5, 2, -4], 11⟩]
def data : List Int := [50, 211, 1153, 6139, 31529, 165783, 867545, 4529439, 23698777, 123917699, 647878921, 3387923179, 17715041713, 92629806615, 484357042545, 2532662234303, 13243089222385, 69247131747475, 362087861614577, 1893329530949883]

/-- the kernel check (RED: data[0] + 1, this must FAIL) -/
theorem chk : C.check 24 claims 2 data = true := by decide +kernel


end QVStrip.AV.A206872_RED
