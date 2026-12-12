import QVLocal

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVLocal.L.A183625
open QVOEIS QVLocal

/-! OEIS A183625. Name: Number of (n+1) X 3 0..2 arrays with every 2 X 2 subblock summing to 4. Offset 1. Data terms listed: 25 (the 25 from n = 1 on are checked here).

`a n` below is DEFINED as the number of (n+1) X 3 arrays over 0..2 obeying `QVLocal.LocRule t2 t3` (a Fintype.card
of a subtype of `Fin R → Fin 3 → Fin 3`): every 2 X 2 subblock (top-left, top-right, bottom-left, bottom-right)
passes `t2`, every entry's 3 X 3 neighbourhood (row by row, value 3 for cells outside the array) passes `t3`.
Family SUB2. The general lemma `QVLocal.loc_sound` (proved once) turns the kernel check `chk` of the
valid-state certificate (45 states, 87 pairs, boundary rows via `vE`/`uS`) into theorems about `a` itself. -/

/-- the 2 X 2 subblock test -/
def t2 : List ℕ → Bool
  | [a, b, c, d] => a + b + c + d == 4
  | _ => false

/-- the 3 X 3 neighbourhood test -/
def t3 : List ℕ → Bool :=
  fun _ => true

/-- Number of (n+1) X 3 0..2 arrays with every 2 X 2 subblock summing to 4. -/
noncomputable def a (n : ℕ) : ℕ := cntL 3 t2 t3 3 (n + 1)

def E : List (List ℕ) := [[44], [43], [42], [28, 29], [40, 41], [26, 27], [38, 39], [37], [8, 9, 10], [21, 22, 23], [34, 35, 36], [19, 20], [32, 33], [31], [30], [28, 29], [40, 41], [26, 27], [38, 39], [11, 12], [24, 25], [8, 9, 10], [21, 22, 23], [34, 35, 36], [19, 20], [32, 33], [5, 6], [17, 18], [3, 4], [15, 16], [14], [13], [11, 12], [24, 25], [8, 9, 10], [21, 22, 23], [34, 35, 36], [7], [5, 6], [17, 18], [3, 4], [15, 16], [2], [1], [0]]

theorem hM : QVValid.densify 45 E = QVValid.mkMV (3 ^ 3) (Q2 3 3 t2) (P3 3 3 t3) := by decide +kernel

theorem hv : ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] : List ℤ) = vE (3 ^ 3) (Q2 3 3 t2) (fun x y => P3 3 3 t3 x y (3 ^ 3)) := by decide +kernel

theorem hu : ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] : List ℤ) = uS (3 ^ 3) (Q2 3 3 t2) (P3 3 3 t3 (3 ^ 3)) := by decide +kernel

def C : Cert where
  M := QVValid.densify 45 E
  v := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  u := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  n0 := 1
  early := [0]
  e := 0
  ann := [6, -11, 6]

def claims : List Claim := [⟨[1, -6, 11, -6], 4⟩]

def data : List Int := [45, 87, 189, 447, 1125, 2967, 8109, 22767, 65205, 189447, 556029, 1643487, 4881285, 14545527, 43439949, 129926607, 388993365, 1165407207, 3493075869, 10472936127, 31406225445, 94193510487, 282530199789, 847489936047, 2542268481525]

/-- the kernel check (certificate, every claim, every listed term) -/
theorem chk : C.check 30 claims 1 data = true := by decide +kernel

theorem sound : (∀ cl, cl ∈ claims → cl.ρ.length + 1 ≤ cl.start + 1 → ∀ n, cl.start ≤ n →
      resid cl.ρ (fun n => (a n : ℤ)) n = 0) ∧
    (∀ i, i < data.length → (a (1 + i) : ℤ) = nth data i) :=
  loc_sound 3 3 t2 t3 (fun n => a n) 1 (fun _ => rfl) C 30 claims 1 data hM hv hu rfl (by decide) chk

/-- every listed OEIS term from n = 1 on -/
theorem data_match : ∀ i, i < data.length → (a (1 + i) : ℤ) = nth data i := sound.2

/-- OEIS A183625 formula (verbatim): `Empirical: a(n) = 6*a(n-1) - 11*a(n-2) + 6*a(n-3).` -- here proved for every n >= 4 -/
theorem formula_1 : ∀ n : ℕ, 4 ≤ n → (a n : ℤ) = 6 * (a (n - 1) : ℤ) - 11 * (a (n - 2) : ℤ) + 6 * (a (n - 3) : ℤ) := by
  intro n hn
  have h := sound.1 ⟨[1, -6, 11, -6], 4⟩ (by simp [claims]) (by decide) n hn
  simp only [resid, lsum_cons, lsum_nil, Nat.zero_add, Nat.reduceAdd, Nat.sub_zero, Int.one_mul, Int.add_zero] at h
  omega

#print axioms data_match
#print axioms formula_1

end QVLocal.L.A183625
