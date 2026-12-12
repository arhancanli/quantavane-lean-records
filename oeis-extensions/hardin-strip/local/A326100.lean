import QVLocal

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVLocal.L.A326100
open QVOEIS QVLocal

/-! OEIS A326100. Name: Number of nX3 0..1 arrays with every element equal to 0, 1, 2, 3 or 6 horizontally, vertically or antidiagonally adjacent elements, with upper left element zero. Offset 1. Data terms listed: 20 (the 19 from n = 2 on are checked here).

`a n` below is DEFINED as the number of n X 3 arrays over 0..1 obeying `QVLocal.LocRule t2 t3` (a Fintype.card
of a subtype of `Fin R → Fin 3 → Fin 2`): every 2 X 2 subblock (top-left, top-right, bottom-left, bottom-right)
passes `t2`, every entry's 3 X 3 neighbourhood (row by row, value 2 for cells outside the array) passes `t3`.
Family NBR. The general lemma `QVLocal.loc_sound` (proved once) turns the kernel check `chk` of the
valid-state certificate (64 states, 330 pairs, boundary rows via `vE`/`uS`) into theorems about `a` itself. -/

/-- the 2 X 2 subblock test -/
def t2 : List ℕ → Bool :=
  fun _ => true

/-- the 3 X 3 neighbourhood test -/
def t3 : List ℕ → Bool
  | [x0, x1, x2, x3, x4, x5, x6, x7, x8] =>
      (!(x1 == 2 && x3 == 2) || x4 == 0) && [0, 1, 2, 3, 6].contains ([x1, x2, x3, x5, x6, x7].countP (fun y => y == x4))
  | _ => false

/-- Number of nX3 0..1 arrays with every element equal to 0, 1, 2, 3 or 6 horizontally, vertically or antidiagonally adjacent elements, with upper left element zero. -/
noncomputable def a (n : ℕ) : ℕ := cntL 2 t2 t3 3 n

def E : List (List ℕ) := [[], [11, 15], [16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29, 30, 31], [35, 39], [41, 42, 43, 45, 46, 47], [48, 49, 50, 51, 52, 53, 54, 55], [56, 57, 58, 60, 61, 62], [4], [11, 15], [16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29, 30, 31], [35, 39], [41, 42, 43, 45, 46, 47], [48, 49, 50, 51, 52, 53, 54, 55], [56, 57, 58, 60, 61, 62], [3, 7], [10, 11, 13, 14, 15], [16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 28, 29, 30], [33, 34, 35, 37, 38, 39], [40, 41, 42, 43, 44, 45, 46, 47], [48, 49, 50, 52, 53, 54], [56, 60], [3, 7], [10, 11, 13, 14, 15], [16, 17, 18, 19, 20, 21, 22, 23], [24, 26, 28, 30], [33, 34, 35, 37, 38, 39], [40, 41, 42, 43, 44, 45, 46, 47], [48, 49, 50, 52, 53, 54], [56, 60], [3, 7], [9, 10, 11, 13, 14, 15], [16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 28, 29, 30], [33, 35, 37, 39], [40, 41, 42, 43, 44, 45, 46, 47], [48, 49, 50, 52, 53], [56, 60], [3, 7], [9, 10, 11, 13, 14, 15], [16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 28, 29, 30], [33, 34, 35, 37, 38, 39], [40, 41, 42, 43, 44, 45, 46, 47], [48, 49, 50, 52, 53], [56, 60], [1, 2, 3, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 20, 21, 22], [24, 28], [32, 33, 34, 35, 36, 37, 38, 39], [40, 41, 42, 43, 44, 45, 46, 47], [48, 52], [59], [1, 2, 3, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 20, 21, 22], [24, 28], [32, 33, 34, 35, 36, 37, 38, 39], [40, 41, 42, 43, 44, 45, 46, 47], [48, 52], []]

theorem hM : QVValid.densify 64 E = QVValid.mkMV (2 ^ 3) (Q2 2 3 t2) (P3 2 3 t3) := by decide +kernel

theorem hv : ([0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0] : List ℤ) = vE (2 ^ 3) (Q2 2 3 t2) (fun x y => P3 2 3 t3 x y (2 ^ 3)) := by decide +kernel

theorem hu : ([0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ) = uS (2 ^ 3) (Q2 2 3 t2) (P3 2 3 t3 (2 ^ 3)) := by decide +kernel

def C : Cert where
  M := QVValid.densify 64 E
  v := [0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0]
  u := [0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  n0 := 2
  early := [0, 0]
  e := 0
  ann := [0, -1, -1, -2, -3, 0, 0, -2, 5, 5]

def claims : List Claim := [⟨[1, -5, -5, 2, 0, 0, 3, 2, 1, 1], 11⟩]

def data : List Int := [29, 161, 929, 5383, 31236, 181227, 1051456, 6100399, 35393679, 205349281, 1191408438, 6912388772, 40104734047, 232682180647, 1349990181408, 7832458355125, 45442851903417, 263653210203742, 1529679858088141]

/-- the kernel check (certificate, every claim, every listed term) -/
theorem chk : C.check 25 claims 2 data = true := by decide +kernel

theorem sound : (∀ cl, cl ∈ claims → cl.ρ.length + 2 ≤ cl.start + 1 → ∀ n, cl.start ≤ n →
      resid cl.ρ (fun n => (a n : ℤ)) n = 0) ∧
    (∀ i, i < data.length → (a (2 + i) : ℤ) = nth data i) :=
  loc_sound 2 3 t2 t3 (fun n => a n) 2 (fun _ => rfl) C 25 claims 2 data hM hv hu rfl (by decide) chk

/-- every listed OEIS term from n = 2 on -/
theorem data_match : ∀ i, i < data.length → (a (2 + i) : ℤ) = nth data i := sound.2

/-- OEIS A326100 formula (verbatim): `Empirical: a(n) = 5*a(n-1) +5*a(n-2) -2*a(n-3) -3*a(n-6) -2*a(n-7) -a(n-8) -a(n-9)` -- here proved for every n >= 11 -/
theorem formula_1 : ∀ n : ℕ, 11 ≤ n → (a n : ℤ) = 5 * (a (n - 1) : ℤ) + 5 * (a (n - 2) : ℤ) - 2 * (a (n - 3) : ℤ) - 3 * (a (n - 6) : ℤ) - 2 * (a (n - 7) : ℤ) - 1 * (a (n - 8) : ℤ) - 1 * (a (n - 9) : ℤ) := by
  intro n hn
  have h := sound.1 ⟨[1, -5, -5, 2, 0, 0, 3, 2, 1, 1], 11⟩ (by simp [claims]) (by decide) n hn
  simp only [resid, lsum_cons, lsum_nil, Nat.zero_add, Nat.reduceAdd, Nat.sub_zero, Int.one_mul, Int.add_zero] at h
  omega

#print axioms data_match
#print axioms formula_1

end QVLocal.L.A326100
