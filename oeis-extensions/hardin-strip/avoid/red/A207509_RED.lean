import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207509_RED
open QVOEIS QVStrip

/-! OEIS A207509. Name: Number of n X 3 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 1 1 1 vertically. Offset 1. Data terms listed: 33 (the 32 from n = 2 on are checked here).

`a n` below is DEFINED as the number of n X 3 (n rows, 3 columns) binary arrays obeying the rule of the name
(`Avoid3.cntA`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of n X 3 (n rows, 3 columns) 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 1 1 1 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntA [(0, 0, 0), (0, 1, 1)] [(0, 0, 1), (1, 1, 1)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 0), (0, 1, 1)] 3) (Avoid3.Pa [(0, 0, 1), (1, 1, 1)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 0), (0, 1, 1)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [0, -1, 2, -1, 5, -4, 1, -5, 2, 0, 2]

def claims : List Claim := [⟨[1, -2, 0, -2, 5, -1, 4, -5, 1, -2, 1], 12⟩]
def data : List Int := [37, 72, 166, 360, 660, 1292, 2400, 4396, 8096, 14580, 26346, 47336, 84502, 150976, 268594, 477130, 846850, 1500112, 2655880, 4697786, 8303004, 14669200, 25901790, 45719422, 80675866, 142317030, 251007562, 442623618, 780396916, 1375769956, 2425093620, 4274396712]

/-- the kernel check (RED: data[0] + 1, this must FAIL) -/
theorem chk : C.check 36 claims 2 data = true := by decide +kernel


end QVStrip.AV.A207509_RED
