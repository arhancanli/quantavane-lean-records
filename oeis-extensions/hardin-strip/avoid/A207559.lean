import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207559
open QVOEIS QVStrip

/-! OEIS A207559. Name: Number of n X 3 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 1 1 and 1 1 0 vertically. Offset 1. Data terms listed: 25 (the 24 from n = 2 on are checked here).

`a n` below is DEFINED as the number of n X 3 (n rows, 3 columns) binary arrays obeying the rule of the name
(`Avoid3.cntA`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of n X 3 (n rows, 3 columns) 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 1 1 and 1 1 0 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntA [(0, 0, 1), (0, 1, 0)] [(0, 1, 1), (1, 1, 0)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (0, 1, 0)] 3) (Avoid3.Pa [(0, 1, 1), (1, 1, 0)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (0, 1, 0)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [-3, 10, 6, -39, 12, 36, -21, -6, 6]

def claims : List Claim := [⟨[1, -6, 6, 21, -36, -12, 39, -6, -10, 3], 11⟩]
def data : List Int := [36, 92, 221, 618, 1690, 4861, 13900, 40452, 117717, 345002, 1012682, 2983173, 8803252, 26036140, 77123437, 228815946, 679742490, 2021736365, 6019369820, 17938267476, 53500929061, 159681492682, 476893979146, 1425053001333]

/-- the kernel check (certificate, every claim, every listed term from n = 2) -/
theorem chk : C.check 28 claims 2 data = true := by decide +kernel

theorem sound : (∀ cl, cl ∈ claims → cl.ρ.length + 1 ≤ cl.start → ∀ n, cl.start ≤ n →
      resid cl.ρ (fun n => (Avoid3.cntA [(0, 0, 1), (0, 1, 0)] [(0, 1, 1), (1, 1, 0)] 3 n : ℤ)) n = 0) ∧
    (∀ i, i < data.length → (Avoid3.cntA [(0, 0, 1), (0, 1, 0)] [(0, 1, 1), (1, 1, 0)] 3 (2 + i) : ℤ) = nth data i) :=
  Avoid3.avoid_sound (fun n => Avoid3.cntA [(0, 0, 1), (0, 1, 0)] [(0, 1, 1), (1, 1, 0)] 3 n) C 28 claims 2 data (fun n hn => Avoid3.cntA_eq_cert [(0, 0, 1), (0, 1, 0)] [(0, 1, 1), (1, 1, 0)] 3 C rfl rfl rfl rfl n hn) (Nat.le_refl 2) chk

/-- every listed OEIS term from n = 2 on: a(2), a(3), ... -/
theorem data_match : ∀ i, i < data.length → (a (2 + i) : ℤ) = nth data i := sound.2

/-- OEIS A207559 formula (verbatim): `Empirical: a(n) = 6*a(n-1) - 6*a(n-2) - 21*a(n-3) + 36*a(n-4) + 12*a(n-5) - 39*a(n-6) + 6*a(n-7) + 10*a(n-8) - 3*a(n-9) for n>10.` -- here proved for every n >= 11 -/
theorem formula_1 : ∀ n : ℕ, 11 ≤ n → (a n : ℤ) = 6 * (a (n - 1) : ℤ) - 6 * (a (n - 2) : ℤ) - 21 * (a (n - 3) : ℤ) + 36 * (a (n - 4) : ℤ) + 12 * (a (n - 5) : ℤ) - 39 * (a (n - 6) : ℤ) + 6 * (a (n - 7) : ℤ) + 10 * (a (n - 8) : ℤ) - 3 * (a (n - 9) : ℤ) := by
  intro n hn
  have h := sound.1 ⟨[1, -6, 6, 21, -36, -12, 39, -6, -10, 3], 11⟩ (by simp [claims]) (by decide) n hn
  simp only [resid, lsum_cons, lsum_nil, Nat.zero_add, Nat.reduceAdd, Nat.sub_zero, Int.one_mul, Int.add_zero] at h
  try simp only [a]
  omega

#print axioms data_match
#print axioms formula_1

end QVStrip.AV.A207559
