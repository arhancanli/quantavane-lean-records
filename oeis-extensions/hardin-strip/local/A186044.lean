import QVLocal

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVLocal.L.A186044
open QVOEIS QVLocal

/-! OEIS A186044. Name: Number of (n+2) X 3 binary arrays with each 3 X 3 subblock singular. Offset 1. Data terms listed: 18 (the 18 from n = 1 on are checked here).

`a n` below is DEFINED as the number of (n+2) X 3 arrays over 0..1 obeying `QVLocal.LocRule t2 t3` (a Fintype.card
of a subtype of `Fin R → Fin 3 → Fin 2`): every 2 X 2 subblock (top-left, top-right, bottom-left, bottom-right)
passes `t2`, every entry's 3 X 3 neighbourhood (row by row, value 2 for cells outside the array) passes `t3`.
Family SUB3. The general lemma `QVLocal.loc_sound` (proved once) turns the kernel check `chk` of the
valid-state certificate (64 states, 338 pairs, boundary rows via `vE`/`uS`) into theorems about `a` itself. -/

/-- the 2 X 2 subblock test -/
def t2 : List ℕ → Bool :=
  fun _ => true

/-- the 3 X 3 neighbourhood test -/
def t3 : List ℕ → Bool
  | [x0, x1, x2, x3, x4, x5, x6, x7, x8] => [x0, x1, x2, x3, x4, x5, x6, x7, x8].contains 2 || decide ((x0 : ℤ) * ((x4 : ℤ) * x8 - (x5 : ℤ) * x7) - (x1 : ℤ) * ((x3 : ℤ) * x8 - (x5 : ℤ) * x6) + (x2 : ℤ) * ((x3 : ℤ) * x7 - (x4 : ℤ) * x6) = 0)
  | _ => false

/-- Number of (n+2) X 3 binary arrays with each 3 X 3 subblock singular. -/
noncomputable def a (n : ℕ) : ℕ := cntL 2 t2 t3 3 (n + 2)

def E : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29, 30, 31], [32, 33, 34, 35, 36, 37, 38, 39], [40, 41, 42, 43, 44, 45, 46, 47], [48, 49, 50, 51, 52, 53, 54, 55], [56, 57, 58, 59, 60, 61, 62, 63], [0, 1, 2, 3, 4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19], [24, 25, 26, 27], [32, 33, 36, 37], [40, 41, 44, 45], [48, 49, 54, 55], [56, 57, 62, 63], [0, 1, 2, 3, 4, 5, 6, 7], [8, 9, 10, 11], [16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27], [32, 34, 36, 38], [40, 42, 45, 47], [48, 50, 52, 54], [56, 58, 61, 63], [0, 1, 2, 3, 4, 5, 6, 7], [8, 9, 10, 11], [16, 17, 18, 19], [24, 25, 26, 27, 28, 29, 30, 31], [32, 35, 36, 39], [40, 43, 45], [48, 51, 54], [56, 59, 60, 63], [0, 1, 2, 3, 4, 5, 6, 7], [8, 9, 12, 13], [16, 18, 20, 22], [24, 27, 28, 31], [32, 33, 34, 35, 36, 37, 38, 39], [40, 41, 44, 45], [48, 50, 52, 54], [56, 59, 60, 63], [0, 1, 2, 3, 4, 5, 6, 7], [8, 9, 12, 13], [16, 18, 21, 23], [24, 27, 29], [32, 33, 36, 37], [40, 41, 42, 43, 44, 45, 46, 47], [48, 53, 54], [56, 58, 61, 63], [0, 1, 2, 3, 4, 5, 6, 7], [8, 9, 14, 15], [16, 18, 20, 22], [24, 27, 30], [32, 34, 36, 38], [40, 45, 46], [48, 49, 50, 51, 52, 53, 54, 55], [56, 57, 62, 63], [0, 1, 2, 3, 4, 5, 6, 7], [8, 9, 14, 15], [16, 18, 21, 23], [24, 27, 28, 31], [32, 35, 36, 39], [40, 42, 45, 47], [48, 49, 54, 55], [56, 57, 58, 59, 60, 61, 62, 63]]

theorem hM : QVValid.densify 64 E = QVValid.mkMV (2 ^ 3) (Q2 2 3 t2) (P3 2 3 t3) := by decide +kernel

theorem hv : ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] : List ℤ) = vE (2 ^ 3) (Q2 2 3 t2) (fun x y => P3 2 3 t3 x y (2 ^ 3)) := by decide +kernel

theorem hu : ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] : List ℤ) = uS (2 ^ 3) (Q2 2 3 t2) (P3 2 3 t3 (2 ^ 3)) := by decide +kernel

def C : Cert where
  M := QVValid.densify 64 E
  v := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  u := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  n0 := 0
  early := []
  e := 0
  ann := [-72, -24, -40, 18, 4, 5]

def claims : List Claim := [⟨[1, -5, -4, -18, 40, 24, 72], 7⟩]

def data : List Int := [338, 2038, 12278, 72802, 434174, 2588842, 15426974, 91951882, 548068238, 3266618650, 19470028382, 116047125514, 691674559982, 4122582893626, 24571800071294, 146455111766122, 872915295745934, 5202830428855834]

/-- the kernel check (certificate, every claim, every listed term) -/
theorem chk : C.check 23 claims 1 data = true := by decide +kernel

theorem sound : (∀ cl, cl ∈ claims → cl.ρ.length + 0 ≤ cl.start + 1 → ∀ n, cl.start ≤ n →
      resid cl.ρ (fun n => (a n : ℤ)) n = 0) ∧
    (∀ i, i < data.length → (a (1 + i) : ℤ) = nth data i) :=
  loc_sound 2 3 t2 t3 (fun n => a n) 0 (fun _ => rfl) C 23 claims 1 data hM hv hu rfl (by decide) chk

/-- every listed OEIS term from n = 1 on -/
theorem data_match : ∀ i, i < data.length → (a (1 + i) : ℤ) = nth data i := sound.2

/-- OEIS A186044 formula (verbatim): `Empirical: a(n) = 5*a(n-1) + 4*a(n-2) + 18*a(n-3) - 40*a(n-4) - 24*a(n-5) - 72*a(n-6).` -- here proved for every n >= 7 -/
theorem formula_1 : ∀ n : ℕ, 7 ≤ n → (a n : ℤ) = 5 * (a (n - 1) : ℤ) + 4 * (a (n - 2) : ℤ) + 18 * (a (n - 3) : ℤ) - 40 * (a (n - 4) : ℤ) - 24 * (a (n - 5) : ℤ) - 72 * (a (n - 6) : ℤ) := by
  intro n hn
  have h := sound.1 ⟨[1, -5, -4, -18, 40, 24, 72], 7⟩ (by simp [claims]) (by decide) n hn
  simp only [resid, lsum_cons, lsum_nil, Nat.zero_add, Nat.reduceAdd, Nat.sub_zero, Int.one_mul, Int.add_zero] at h
  omega

#print axioms data_match
#print axioms formula_1

end QVLocal.L.A186044
