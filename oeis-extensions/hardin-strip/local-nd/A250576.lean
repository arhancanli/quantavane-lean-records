import QVLocal

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVLocal.L.A250576
open QVOEIS QVLocal

/-! OEIS A250576. Name: Number of (n+1) X (1+1) 0..1 arrays with nondecreasing max(x(i,j),x(i,j-1)) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction. Offset 1. Data terms listed: 28 (the 28 from n = 1 on are checked here).

`a n` below is DEFINED as the number of (n+1) X 2 arrays over 0..1 obeying `QVLocal.LocRule t2 t3` (a Fintype.card
of a subtype of `Fin R → Fin 2 → Fin 2`): every 2 X 2 subblock (top-left, top-right, bottom-left, bottom-right)
passes `t2`, every entry's 3 X 3 neighbourhood (row by row, value 2 for cells outside the array) passes `t3`.
Family SUB2. The general lemma `QVLocal.loc_sound` (proved once) turns the kernel check `chk` of the
valid-state certificate (10 states, 24 pairs, boundary rows via `vE`/`uS`) into theorems about `a` itself. -/

/-- the 2 X 2 subblock test -/
def t2 : List ℕ → Bool
  | [a, b, c, d] => decide ((max (b : ℤ) a) ≤ (max (d : ℤ) c)) && decide ((min (c : ℤ) a) ≤ (min (d : ℤ) b))
  | _ => false

/-- the 3 X 3 neighbourhood test -/
def t3 : List ℕ → Bool :=
  fun _ => true

/-- Number of (n+1) X (1+1) 0..1 arrays with nondecreasing max(x(i,j),x(i,j-1)) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction. -/
noncomputable def a (n : ℕ) : ℕ := cntL 2 t2 t3 2 (n + 1)

def E : List (List ℕ) := [[0, 1, 2, 3], [4], [5, 6, 7], [8, 9], [5, 6, 7], [4], [5, 6, 7], [8, 9], [5, 6, 7], [8, 9]]

theorem hM : QVValid.densify 10 E = QVValid.mkMV (2 ^ 2) (Q2 2 2 t2) (P3 2 2 t3) := by decide +kernel

theorem hv : ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1] : List ℤ) = vE (2 ^ 2) (Q2 2 2 t2) (fun x y => P3 2 2 t3 x y (2 ^ 2)) := by decide +kernel

theorem hu : ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1] : List ℤ) = uS (2 ^ 2) (Q2 2 2 t2) (P3 2 2 t3 (2 ^ 2)) := by decide +kernel

def C : Cert where
  M := QVValid.densify 10 E
  v := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  u := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  n0 := 1
  early := [0]
  e := 0
  ann := [1, -2, -1, 3]

def claims : List Claim := [⟨[1, -3, 1, 2, -1], 5⟩]

def data : List Int := [10, 24, 55, 125, 282, 635, 1428, 3210, 7214, 16211, 36427, 81852, 183921, 413268, 928606, 2086560, 4688459, 10534873, 23671646, 53189707, 119516188, 268550438, 603427358, 1355888967, 3046654855, 6845771320, 15382308529, 34563733524]

/-- the kernel check (certificate, every claim, every listed term) -/
theorem chk : C.check 33 claims 1 data = true := by decide +kernel

theorem sound : (∀ cl, cl ∈ claims → cl.ρ.length + 1 ≤ cl.start + 1 → ∀ n, cl.start ≤ n →
      resid cl.ρ (fun n => (a n : ℤ)) n = 0) ∧
    (∀ i, i < data.length → (a (1 + i) : ℤ) = nth data i) :=
  loc_sound 2 2 t2 t3 (fun n => a n) 1 (fun _ => rfl) C 33 claims 1 data hM hv hu rfl (by decide) chk

/-- every listed OEIS term from n = 1 on -/
theorem data_match : ∀ i, i < data.length → (a (1 + i) : ℤ) = nth data i := sound.2

/-- OEIS A250576 formula (verbatim): `Empirical: a(n) = 3*a(n-1) - a(n-2) - 2*a(n-3) +a(n-4).` -- here proved for every n >= 5 -/
theorem formula_1 : ∀ n : ℕ, 5 ≤ n → (a n : ℤ) = 3 * (a (n - 1) : ℤ) - 1 * (a (n - 2) : ℤ) - 2 * (a (n - 3) : ℤ) + 1 * (a (n - 4) : ℤ) := by
  intro n hn
  have h := sound.1 ⟨[1, -3, 1, 2, -1], 5⟩ (by simp [claims]) (by decide) n hn
  simp only [resid, lsum_cons, lsum_nil, Nat.zero_add, Nat.reduceAdd, Nat.sub_zero, Int.one_mul, Int.add_zero] at h
  omega

#print axioms data_match
#print axioms formula_1

end QVLocal.L.A250576
