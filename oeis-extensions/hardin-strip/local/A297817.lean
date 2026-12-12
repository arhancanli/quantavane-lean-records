import QVLocal

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVLocal.L.A297817
open QVOEIS QVLocal

/-! OEIS A297817. Name: Number of nX2 0..1 arrays with every element equal to 1, 2 or 3 king-move adjacent elements, with upper left element zero. Offset 1. Data terms listed: 25 (the 24 from n = 2 on are checked here).

`a n` below is DEFINED as the number of n X 2 arrays over 0..1 obeying `QVLocal.LocRule t2 t3` (a Fintype.card
of a subtype of `Fin R → Fin 2 → Fin 2`): every 2 X 2 subblock (top-left, top-right, bottom-left, bottom-right)
passes `t2`, every entry's 3 X 3 neighbourhood (row by row, value 2 for cells outside the array) passes `t3`.
Family NBR. The general lemma `QVLocal.loc_sound` (proved once) turns the kernel check `chk` of the
valid-state certificate (16 states, 50 pairs, boundary rows via `vE`/`uS`) into theorems about `a` itself. -/

/-- the 2 X 2 subblock test -/
def t2 : List ℕ → Bool :=
  fun _ => true

/-- the 3 X 3 neighbourhood test -/
def t3 : List ℕ → Bool
  | [x0, x1, x2, x3, x4, x5, x6, x7, x8] =>
      (!(x1 == 2 && x3 == 2) || x4 == 0) && [1, 2, 3].contains ([x0, x1, x2, x3, x5, x6, x7, x8].countP (fun y => y == x4))
  | _ => false

/-- Number of nX2 0..1 arrays with every element equal to 1, 2 or 3 king-move adjacent elements, with upper left element zero. -/
noncomputable def a (n : ℕ) : ℕ := cntL 2 t2 t3 2 n

def E : List (List ℕ) := [[3], [5, 6, 7], [9, 10, 11], [12, 13, 14, 15], [1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14], [1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14], [0, 1, 2, 3], [4, 5, 6], [8, 9, 10], [12]]

theorem hM : QVValid.densify 16 E = QVValid.mkMV (2 ^ 2) (Q2 2 2 t2) (P3 2 2 t3) := by decide +kernel

theorem hv : ([1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1] : List ℤ) = vE (2 ^ 2) (Q2 2 2 t2) (fun x y => P3 2 2 t3 x y (2 ^ 2)) := by decide +kernel

theorem hu : ([1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0] : List ℤ) = uS (2 ^ 2) (Q2 2 2 t2) (P3 2 2 t3 (2 ^ 2)) := by decide +kernel

def C : Cert where
  M := QVValid.densify 16 E
  v := [1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1]
  u := [1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0]
  n0 := 2
  early := [0, 0]
  e := 0
  ann := [-4, -2, 2, 1, 3]

def claims : List Claim := [⟨[1, -3, -1, -2, 2, 4], 7⟩]

def data : List Int := [4, 17, 49, 166, 573, 1933, 6538, 22165, 75089, 254350, 861661, 2919029, 9888610, 33499125, 113483321, 384441606, 1302353053, 4411914717, 14946017274, 50631856149, 171522942625, 581059476926, 1968425392285, 6668333757637]

/-- the kernel check (certificate, every claim, every listed term) -/
theorem chk : C.check 30 claims 2 data = true := by decide +kernel

theorem sound : (∀ cl, cl ∈ claims → cl.ρ.length + 2 ≤ cl.start + 1 → ∀ n, cl.start ≤ n →
      resid cl.ρ (fun n => (a n : ℤ)) n = 0) ∧
    (∀ i, i < data.length → (a (2 + i) : ℤ) = nth data i) :=
  loc_sound 2 2 t2 t3 (fun n => a n) 2 (fun _ => rfl) C 30 claims 2 data hM hv hu rfl (by decide) chk

/-- every listed OEIS term from n = 2 on -/
theorem data_match : ∀ i, i < data.length → (a (2 + i) : ℤ) = nth data i := sound.2

/-- OEIS A297817 formula (verbatim): `Empirical: a(n) = 3*a(n-1) +a(n-2) +2*a(n-3) -2*a(n-4) -4*a(n-5) for n>6` -- here proved for every n >= 7 -/
theorem formula_1 : ∀ n : ℕ, 7 ≤ n → (a n : ℤ) = 3 * (a (n - 1) : ℤ) + 1 * (a (n - 2) : ℤ) + 2 * (a (n - 3) : ℤ) - 2 * (a (n - 4) : ℤ) - 4 * (a (n - 5) : ℤ) := by
  intro n hn
  have h := sound.1 ⟨[1, -3, -1, -2, 2, 4], 7⟩ (by simp [claims]) (by decide) n hn
  simp only [resid, lsum_cons, lsum_nil, Nat.zero_add, Nat.reduceAdd, Nat.sub_zero, Int.one_mul, Int.add_zero] at h
  omega

#print axioms data_match
#print axioms formula_1

end QVLocal.L.A297817
