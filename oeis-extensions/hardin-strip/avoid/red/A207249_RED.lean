import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207249_RED
open QVOEIS QVStrip

/-! OEIS A207249. Name: Number of n X 3 0..1 arrays avoiding 0 0 1 and 1 0 1 horizontally and 0 1 0 and 1 0 1 vertically. Offset 1. Data terms listed: 23 (the 22 from n = 2 on are checked here).

`a n` below is DEFINED as the number of n X 3 (n rows, 3 columns) binary arrays obeying the rule of the name
(`Avoid3.cntA`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of n X 3 (n rows, 3 columns) 0..1 arrays avoiding 0 0 1 and 1 0 1 horizontally and 0 1 0 and 1 0 1 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntA [(0, 0, 1), (1, 0, 1)] [(0, 1, 0), (1, 0, 1)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (1, 0, 1)] 3) (Avoid3.Pa [(0, 1, 0), (1, 0, 1)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (1, 0, 1)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [-1, 0, 0, 8, 7, 0, 4, 2]

def claims : List Claim := [⟨[1, -2, -4, 0, -7, -8, 0, 0, 1], 10⟩]
def data : List Int := [37, 102, 370, 1232, 4238, 14406, 49164, 167530, 571202, 1947168, 6638170, 22629802, 77146700, 262997994, 896578158, 3056494736, 10419796218, 35521783770, 121096145300, 412824884294, 1407347734502, 4797742864320]

/-- the kernel check (RED: data[0] + 1, this must FAIL) -/
theorem chk : C.check 26 claims 2 data = true := by decide +kernel


end QVStrip.AV.A207249_RED
