import QVLocalT

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVLocal.L.A297339
open QVOEIS QVLocal

/-! OEIS A297339. Name: Number of 2 X n 0..1 arrays with every 1 horizontally or antidiagonally adjacent to 0 or 2 neighboring 1s. Offset 1. Data terms listed: 28 (the 27 from n = 2 on are checked here).

`a n` below is DEFINED as the number of 2 X n arrays (2 rows; TRANSPOSED form, `QVLocal.cntT`) over 0..1 obeying `QVLocal.LocRule t2 t3` (a Fintype.card
of a subtype of `Fin 2 → Fin C → Fin 2`): every 2 X 2 subblock (top-left, top-right, bottom-left, bottom-right)
passes `t2`, every entry's 3 X 3 neighbourhood (row by row, value 2 for cells outside the array) passes `t3`.
Family NBR. The general lemma `QVLocal.locT_sound` (QVLocalT.lean, via the transpose `cntT_eq`) (proved once) turns the kernel check `chk` of the
valid-state certificate (16 states, 36 pairs, boundary rows via `vE`/`uS`) into theorems about `a` itself. -/

/-- the 2 X 2 subblock test -/
def t2 : List ℕ → Bool :=
  fun _ => true

/-- the 3 X 3 neighbourhood test -/
def t3 : List ℕ → Bool
  | [x0, x1, x2, x3, x4, x5, x6, x7, x8] => x4 != 1 || [0, 2].contains ([x2, x3, x5, x6].countP (fun y => y == 1))
  | _ => false

/-- Number of 2 X n 0..1 arrays with every 1 horizontally or antidiagonally adjacent to 0 or 2 neighboring 1s. -/
noncomputable def a (n : ℕ) : ℕ := cntT 2 t2 t3 2 n

def E : List (List ℕ) := [[0, 1, 2, 3], [4, 6], [8, 11], [12], [0, 1, 2, 3], [5, 7], [8, 11], [15], [0, 1, 2, 3], [5, 7], [9, 10], [13], [0, 1, 2, 3], [4, 6], [9, 10], [14]]

theorem hM : QVValid.densify 16 E = QVValid.mkMV (2 ^ 2) (Q2 2 2 (fun w => t2 (tr2 w))) (P3 2 2 (fun w => t3 (tr3 w))) := by decide +kernel

theorem hv : ([1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0] : List ℤ) = vE (2 ^ 2) (Q2 2 2 (fun w => t2 (tr2 w))) (fun x y => P3 2 2 (fun w => t3 (tr3 w)) x y (2 ^ 2)) := by decide +kernel

theorem hu : ([1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0] : List ℤ) = uS (2 ^ 2) (Q2 2 2 (fun w => t2 (tr2 w))) (P3 2 2 (fun w => t3 (tr3 w)) (2 ^ 2)) := by decide +kernel

def C : Cert where
  M := QVValid.densify 16 E
  v := [1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0]
  u := [1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0]
  n0 := 2
  early := [0, 0]
  e := 0
  ann := [-1, 0, 2, 3, 1]

def claims : List Claim := [⟨[1, -1, -3, -2, 0, 1], 7⟩]

def data : List Int := [8, 22, 53, 134, 333, 833, 2078, 5190, 12956, 32349, 80764, 201645, 503445, 1256952, 3138228, 7835210, 19562153, 48840794, 121940721, 304449181, 760117722, 1897784554, 4738195288, 11829843673, 29535549464, 73741353337, 184109904521]

/-- the kernel check (certificate, every claim, every listed term) -/
theorem chk : C.check 33 claims 2 data = true := by decide +kernel

theorem sound : (∀ cl, cl ∈ claims → cl.ρ.length + 2 ≤ cl.start + 1 → ∀ n, cl.start ≤ n →
      resid cl.ρ (fun n => (a n : ℤ)) n = 0) ∧
    (∀ i, i < data.length → (a (2 + i) : ℤ) = nth data i) :=
  locT_sound 2 2 t2 t3 (fun n => a n) 2 (fun _ => rfl) C 33 claims 2 data hM hv hu rfl (by decide) chk

/-- every listed OEIS term from n = 2 on -/
theorem data_match : ∀ i, i < data.length → (a (2 + i) : ℤ) = nth data i := sound.2

/-- OEIS A297339 formula (verbatim): `Empirical: a(n) = a(n-1) + 3*a(n-2) + 2*a(n-3) - a(n-5).` -- here proved for every n >= 7 -/
theorem formula_1 : ∀ n : ℕ, 7 ≤ n → (a n : ℤ) = 1 * (a (n - 1) : ℤ) + 3 * (a (n - 2) : ℤ) + 2 * (a (n - 3) : ℤ) - 1 * (a (n - 5) : ℤ) := by
  intro n hn
  have h := sound.1 ⟨[1, -1, -3, -2, 0, 1], 7⟩ (by simp [claims]) (by decide) n hn
  simp only [resid, lsum_cons, lsum_nil, Nat.zero_add, Nat.reduceAdd, Nat.sub_zero, Int.one_mul, Int.add_zero] at h
  omega

#print axioms data_match
#print axioms formula_1

end QVLocal.L.A297339
