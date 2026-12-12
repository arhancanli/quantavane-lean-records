import QVValid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.A185763_RED
open QVOEIS QVStrip

/-! OEIS A185763. Name: Number of (n+1) X 4 binary arrays with no 2 X 2 subblock trace equal to any horizontal or vertical neighbor 2 X 2 subblock trace. Offset 1. Data terms listed: 22.

`a n` below is DEFINED as the number of (n+1) X 4 binary arrays obeying the rule of the name (`QVStrip.cnt`, a
Fintype.card of a subtype of `Fin (n+1) → Fin 4 → Fin 2`).  The general lemmas `QVStrip.cnt_eq_dot` + `QVValid.valid_sound` (proved once)
turns the kernel check `chk` of the valid-state transfer-matrix certificate (104 states, 368 pairs) into theorems about `a` itself. -/

/-- the number of (n+1) X 4 binary arrays with no 2 X 2 subblock trace equal to any horizontal or vertical neighbour 2 X 2 subblock trace -/
noncomputable abbrev a (n : ℕ) : ℕ := cnt trF 4 n

/-- the explicit sparse transfer relation over the 104 valid states: row i lists the j with an (i, j) pair (368 pairs) -/
def E : List (List ℕ) := [[26, 27, 28, 29], [32, 33, 34, 35, 36, 37, 38, 39], [62, 63, 64, 65], [72, 73], [42, 43, 44, 45], [48, 49], [52, 53], [56, 57], [62, 63, 64, 65, 66, 67], [74, 75], [2, 3], [6, 7, 8, 9], [26, 27, 28, 29], [32, 33, 34, 35, 36, 37, 38, 39, 40, 41], [46, 47], [50, 51], [80, 81], [88, 89, 90, 91, 92, 93], [98, 99], [102, 103], [16, 17, 18, 19], [24, 25], [30, 31], [34, 35, 38, 39, 40, 41], [82, 83], [90, 91, 92, 93], [10, 11, 12, 13], [20, 21], [62, 63, 64, 65, 68, 69], [72, 73], [78, 79], [84, 85, 86, 87], [0, 1], [4, 5], [10, 11, 12, 13, 14, 15], [22, 23], [52, 53], [56, 57], [62, 63, 64, 65, 66, 67, 68, 69, 70, 71], [74, 75, 76, 77], [94, 95, 96, 97], [100, 101], [28, 29], [36, 37, 38, 39, 40, 41], [46, 47], [50, 51], [54, 55], [58, 59, 60, 61], [30, 31], [38, 39, 40, 41], [64, 65, 66, 67, 68, 69, 70, 71], [74, 75, 76, 77], [26, 27, 28, 29], [32, 33, 34, 35, 36, 37, 38, 39], [62, 63, 64, 65], [72, 73], [42, 43, 44, 45], [48, 49], [52, 53], [56, 57], [62, 63, 64, 65, 66, 67], [74, 75], [2, 3], [6, 7, 8, 9], [26, 27, 28, 29], [32, 33, 34, 35, 36, 37, 38, 39, 40, 41], [46, 47], [50, 51], [80, 81], [88, 89, 90, 91, 92, 93], [98, 99], [102, 103], [16, 17, 18, 19], [24, 25], [30, 31], [34, 35, 38, 39, 40, 41], [82, 83], [90, 91, 92, 93], [10, 11, 12, 13], [20, 21], [62, 63, 64, 65, 68, 69], [72, 73], [78, 79], [84, 85, 86, 87], [0, 1], [4, 5], [10, 11, 12, 13, 14, 15], [22, 23], [52, 53], [56, 57], [62, 63, 64, 65, 66, 67, 68, 69, 70, 71], [74, 75, 76, 77], [94, 95, 96, 97], [100, 101], [28, 29], [36, 37, 38, 39, 40, 41], [46, 47], [50, 51], [54, 55], [58, 59, 60, 61], [30, 31], [38, 39, 40, 41], [64, 65, 66, 67, 68, 69, 70, 71], [74, 75, 76, 77]]

/-- the explicit pairs ARE the valid-state matrix of the rule (one kernel check, own declaration) -/
theorem hM : QVValid.densify 104 E = QVValid.mkMV (2 ^ 4) (Qc trF 4) (Pc trF 4) := by decide +kernel

theorem hv : (List.replicate 104 1 : List ℤ) = QVValid.vV (2 ^ 4) (Qc trF 4) := by decide +kernel

def C : Cert where
  M := QVValid.densify 104 E
  v := List.replicate 104 1
  u := List.replicate 104 1
  n0 := 1
  early := [16]
  e := 0
  ann := [0, 0, 0, 1, -5, 3, 10, 1]

def claims : List Claim := [⟨[1, -1, -10, -3, 5, -1], 7⟩]
def data : List Int := [105, 368, 1408, 5272, 19992, 75192, 284256, 1071200, 4044648, 15253448, 57567440, 217164120, 819446824, 3091567752, 11664944600, 44010709432, 166054788688, 626518324872, 2363865184800, 8918824197024, 33650767785632, 126964068474600]

/-- the kernel check (RED: data[0] + 1, this must FAIL) -/
theorem chk : C.check 23 claims 1 data = true := by decide +kernel


end QVStrip.A185763_RED
