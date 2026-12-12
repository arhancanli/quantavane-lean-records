import QVValid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.A185461
open QVOEIS QVStrip

/-! OEIS A185461. Name: Number of (n+1) X 4 binary arrays with no 2 X 2 subblock determinant equal to any horizontal or vertical neighbor 2 X 2 subblock determinant. Offset 1. Data terms listed: 23.

`a n` below is DEFINED as the number of (n+1) X 4 binary arrays obeying the rule of the name (`QVStrip.cnt`, a
Fintype.card of a subtype of `Fin (n+1) → Fin 4 → Fin 2`).  The general lemmas `QVStrip.cnt_eq_dot` + `QVValid.valid_sound` (proved once)
turns the kernel check `chk` of the valid-state transfer-matrix certificate (92 states, 240 pairs) into theorems about `a` itself. -/

/-- the number of (n+1) X 4 binary arrays with no 2 X 2 subblock determinant equal to any horizontal or vertical neighbour 2 X 2 subblock determinant -/
noncomputable abbrev a (n : ℕ) : ℕ := cnt detF 4 n

/-- the explicit sparse transfer relation over the 92 valid states: row i lists the j with an (i, j) pair (240 pairs) -/
def E : List (List ℕ) := [[], [26, 27, 28, 29], [33, 35], [41, 42, 43], [], [70, 71], [77, 78], [86, 88, 89], [], [26, 27, 28, 29], [40, 41, 43], [], [70, 71], [86, 87, 88], [], [], [33, 35], [40, 43], [49, 51, 53, 55], [57, 60], [76, 77, 81], [85, 86, 91], [], [], [33, 35], [40], [48, 49, 50, 51, 52, 53, 54, 55], [56, 57, 58, 59, 60, 61], [75, 76, 77, 80, 81], [84, 85, 90, 91], [], [], [26, 27, 28, 29], [], [49, 51, 53, 55], [82, 83, 84, 90], [], [], [], [26, 27, 28, 29], [], [48, 49, 50, 51, 52, 53, 54, 55], [57, 60], [74, 75, 76, 80, 81], [30, 31, 32, 34], [37, 38, 39, 42], [74, 79, 80, 81], [83, 89, 90, 91], [], [22, 23, 24, 25, 26, 27, 28, 29], [33, 35], [36, 37, 41, 42, 43], [], [68, 69, 70, 71, 72, 73], [78], [82, 83, 88, 89], [], [22, 23, 24, 25, 26, 27, 28, 29], [36, 40, 41, 43], [], [68, 69, 70, 71, 72, 73], [82, 87, 88], [], [], [49, 51, 53, 55], [57, 60], [76, 77, 78], [85, 86, 87], [], [], [48, 49, 50, 51, 52, 53, 54, 55], [56, 57, 58, 59, 60, 61], [75, 76, 77, 78], [84, 85, 87], [], [], [22, 23, 24, 25, 26, 27, 28, 29], [36, 37, 38, 41, 42], [], [49, 51, 53, 55], [], [70, 71], [], [], [], [22, 23, 24, 25, 26, 27, 28, 29], [30, 31, 32, 34], [], [48, 49, 50, 51, 52, 53, 54, 55], [57, 60], [], [70, 71]]

/-- the explicit pairs ARE the valid-state matrix of the rule (one kernel check, own declaration) -/
theorem hM : QVValid.densify 92 E = QVValid.mkMV (2 ^ 4) (Qc detF 4) (Pc detF 4) := by decide +kernel

theorem hv : (List.replicate 92 1 : List ℤ) = QVValid.vV (2 ^ 4) (Qc detF 4) := by decide +kernel

def C : Cert where
  M := QVValid.densify 92 E
  v := List.replicate 92 1
  u := List.replicate 92 1
  n0 := 1
  early := [16]
  e := 0
  ann := [0, 0, 0, 0, 0, 0, 2, 4, 2, 3, 2, 2]

def claims : List Claim := [⟨[1, -2, -2, -3, -2, -4, -2], 13⟩]
def data : List Int := [92, 240, 866, 2766, 8762, 27102, 83688, 258056, 795746, 2453840, 7566872, 23333794, 71953944, 221882868, 684215602, 2109901528, 6506259672, 20063218306, 61868531104, 190782709036, 588312691858, 1814167673456, 5594311312512]

/-- the kernel check (certificate, every claim, every listed term) -/
theorem chk : C.check 25 claims 1 data = true := by decide +kernel

theorem sound : (∀ cl, cl ∈ claims → cl.ρ.length ≤ cl.start → ∀ n, cl.start ≤ n →
      resid cl.ρ (fun n => (cnt detF 4 n : ℤ)) n = 0) ∧
    (∀ i, i < data.length → (cnt detF 4 (1 + i) : ℤ) = nth data i) :=
  QVValid.valid_sound (2 ^ 4) (Qc detF 4) (Pc detF 4) (cnt detF 4) (cnt_eq_dot detF 4) C 25 claims 1 data hM hv hv rfl (Nat.le_refl 1) chk

/-- every listed OEIS term: a(1), a(2), ... -/
theorem data_match : ∀ i, i < data.length → (a (1 + i) : ℤ) = nth data i := sound.2

/-- OEIS A185461 formula (verbatim): `Empirical: a(n) = 2*a(n-1) + 2*a(n-2) + 3*a(n-3) + 2*a(n-4) + 4*a(n-5) + 2*a(n-6) for n>12.` -- here proved for every n >= 13 -/
theorem formula_1 : ∀ n : ℕ, 13 ≤ n → (a n : ℤ) = 2 * (a (n - 1) : ℤ) + 2 * (a (n - 2) : ℤ) + 3 * (a (n - 3) : ℤ) + 2 * (a (n - 4) : ℤ) + 4 * (a (n - 5) : ℤ) + 2 * (a (n - 6) : ℤ) := by
  intro n hn
  have h := sound.1 ⟨[1, -2, -2, -3, -2, -4, -2], 13⟩ (by simp [claims]) (by decide) n hn
  simp only [resid, lsum_cons, lsum_nil, Nat.zero_add, Nat.reduceAdd, Nat.sub_zero, Int.one_mul, Int.add_zero] at h
  try simp only [a]
  omega

#print axioms data_match
#print axioms formula_1

end QVStrip.A185461
