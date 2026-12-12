import QVStrip

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.A185460_RED
open QVOEIS QVStrip

/-! OEIS A185460. Name: Number of (n+1) X 3 binary arrays with no 2 X 2 subblock determinant equal to any horizontal or vertical neighbor 2 X 2 subblock determinant. Offset 1. Data terms listed: 25.

`a n` below is DEFINED as the number of (n+1) X 3 binary arrays obeying the rule of the name (`QVStrip.cnt`, a
Fintype.card of a subtype of `Fin (n+1) → Fin 3 → Fin 2`).  The general lemma `QVStrip.strip_sound` (proved once)
turns the kernel check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself. -/

/-- the number of (n+1) X 3 binary arrays with no 2 X 2 subblock determinant equal to any horizontal or vertical neighbour 2 X 2 subblock determinant -/
noncomputable abbrev a (n : ℕ) : ℕ := cnt detF 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Qc detF 3) (Pc detF 3)
  v := v0 (2 ^ 3) (Qc detF 3)
  u := uL (2 ^ 3)
  n0 := 1
  early := [8]
  e := 0
  ann := [0, 0, 3, 0, -1, -8, 4, 4, 5, 0]

def claims : List Claim := [⟨[1, 0, -5, -4, -4, 8, 1, 0, -3], 11⟩]
def data : List Int := [35, 92, 240, 672, 1646, 4452, 11050, 29506, 74092, 195978, 496142, 1303446, 3318830, 8676824, 22183736, 57796628, 148199862, 385159228, 989675770, 2567545726, 6607214940, 17119703570, 44102038206, 114168385010, 294332423078]

/-- the kernel check (RED: data[0] + 1, this must FAIL) -/
theorem chk : C.check 26 claims 1 data = true := by decide +kernel


end QVStrip.A185460_RED
