import QVStrip

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.A185459_RED
open QVOEIS QVStrip

/-! OEIS A185459. Name: Number of (n+1) X 2 binary arrays with no 2 X 2 subblock determinant equal to any horizontal or vertical neighbor 2 X 2 subblock determinant. Offset 1. Data terms listed: 26.

`a n` below is DEFINED as the number of (n+1) X 2 binary arrays obeying the rule of the name (`QVStrip.cnt`, a
Fintype.card of a subtype of `Fin (n+1) → Fin 2 → Fin 2`).  The general lemma `QVStrip.strip_sound` (proved once)
turns the kernel check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself. -/

/-- the number of (n+1) X 2 binary arrays with no 2 X 2 subblock determinant equal to any horizontal or vertical neighbour 2 X 2 subblock determinant -/
noncomputable abbrev a (n : ℕ) : ℕ := cnt detF 2 n

def C : Cert where
  M := mkM (2 ^ 2) (Qc detF 2) (Pc detF 2)
  v := v0 (2 ^ 2) (Qc detF 2)
  u := uL (2 ^ 2)
  n0 := 1
  early := [4]
  e := 0
  ann := [0, 2, 3, 2, 1]

def claims : List Claim := [⟨[1, -1, -2, -3, -2], 6⟩]
def data : List Int := [17, 34, 92, 218, 540, 1320, 3238, 7934, 19450, 47672, 116850, 286412, 702028, 1720746, 4217738, 10338138, 25339908, 62110890, 152240596, 373158376, 914652054, 2241912374, 5495172802, 13469270464, 33014657298, 80922541380]

/-- the kernel check (RED: data[0] + 1, this must FAIL) -/
theorem chk : C.check 27 claims 1 data = true := by decide +kernel


end QVStrip.A185459_RED
