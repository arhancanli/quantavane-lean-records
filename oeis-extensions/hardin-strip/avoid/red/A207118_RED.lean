import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207118_RED
open QVOEIS QVStrip

/-! OEIS A207118. Name: Number of n X 3 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 0 1 1 vertically. Offset 1. Data terms listed: 33 (the 32 from n = 2 on are checked here).

`a n` below is DEFINED as the number of n X 3 (n rows, 3 columns) binary arrays obeying the rule of the name
(`Avoid3.cntA`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of n X 3 (n rows, 3 columns) 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 0 1 1 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntA [(0, 0, 1), (0, 1, 0)] [(0, 0, 1), (0, 1, 1)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (0, 1, 0)] 3) (Avoid3.Pa [(0, 0, 1), (0, 1, 1)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (0, 1, 0)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [1, -2, -4, 10, 5, -20, 0, 20, -5, -10, 4, 2]

def claims : List Claim := [⟨[1, -2, -4, 10, 5, -20, 0, 20, -5, -10, 4, 2, -1], 14⟩]
def data : List Int := [37, 102, 289, 612, 1296, 2340, 4225, 6890, 11236, 17066, 25921, 37352, 53824, 74472, 103041, 138030, 184900, 241230, 314721, 401676, 512656, 642252, 804609, 992082, 1223236, 1487570, 1809025, 2173520, 2611456, 3104336, 3690241, 4345302]

/-- the kernel check (RED: data[0] + 1, this must FAIL) -/
theorem chk : C.check 36 claims 2 data = true := by decide +kernel


end QVStrip.AV.A207118_RED
