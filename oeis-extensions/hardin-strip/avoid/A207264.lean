import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207264
open QVOEIS QVStrip

/-! OEIS A207264. Name: Number of nX3 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 1 1 and 1 0 1 vertically. Offset 1. Data terms listed: 28 (the 27 from n = 2 on are checked here).

`a n` below is DEFINED as the number of n X 3 (n rows, 3 columns) binary arrays obeying the rule of the name
(`Avoid3.cntA`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of n X 3 (n rows, 3 columns) 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 1 1 and 1 0 1 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntA [(0, 0, 0), (0, 1, 1)] [(0, 1, 1), (1, 0, 1)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 0), (0, 1, 1)] 3) (Avoid3.Pa [(0, 1, 1), (1, 0, 1)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 0), (0, 1, 1)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [0, -2, 2, 1, 6, -6, 1, -17, 21, -16, 25, -22, 12, -9, 5]

def claims : List Claim := [⟨[1, -5, 9, -12, 22, -25, 16, -21, 17, -1, 6, -6, -1, -2, 2], 16⟩]
def data : List Int := [36, 82, 193, 488, 1087, 2305, 4932, 10416, 21716, 45333, 94798, 198291, 415803, 874740, 1845166, 3902324, 8273999, 17581622, 37429453, 79812519, 170419522, 364296166, 779456642, 1669010171, 3575965948, 7665561753, 16438759769]

/-- the kernel check (certificate, every claim, every listed term from n = 2) -/
theorem chk : C.check 33 claims 2 data = true := by decide +kernel

theorem sound : (∀ cl, cl ∈ claims → cl.ρ.length + 1 ≤ cl.start → ∀ n, cl.start ≤ n →
      resid cl.ρ (fun n => (Avoid3.cntA [(0, 0, 0), (0, 1, 1)] [(0, 1, 1), (1, 0, 1)] 3 n : ℤ)) n = 0) ∧
    (∀ i, i < data.length → (Avoid3.cntA [(0, 0, 0), (0, 1, 1)] [(0, 1, 1), (1, 0, 1)] 3 (2 + i) : ℤ) = nth data i) :=
  Avoid3.avoid_sound (fun n => Avoid3.cntA [(0, 0, 0), (0, 1, 1)] [(0, 1, 1), (1, 0, 1)] 3 n) C 33 claims 2 data (fun n hn => Avoid3.cntA_eq_cert [(0, 0, 0), (0, 1, 1)] [(0, 1, 1), (1, 0, 1)] 3 C rfl rfl rfl rfl n hn) (Nat.le_refl 2) chk

/-- every listed OEIS term from n = 2 on: a(2), a(3), ... -/
theorem data_match : ∀ i, i < data.length → (a (2 + i) : ℤ) = nth data i := sound.2

/-- OEIS A207264 formula (verbatim): `Empirical: a(n) = 5*a(n-1) -9*a(n-2) +12*a(n-3) -22*a(n-4) +25*a(n-5) -16*a(n-6) +21*a(n-7) -17*a(n-8) +a(n-9) -6*a(n-10) +6*a(n-11) +a(n-12) +2*a(n-13) -2*a(n-14) for n>15` -- here proved for every n >= 16 -/
theorem formula_1 : ∀ n : ℕ, 16 ≤ n → (a n : ℤ) = 5 * (a (n - 1) : ℤ) - 9 * (a (n - 2) : ℤ) + 12 * (a (n - 3) : ℤ) - 22 * (a (n - 4) : ℤ) + 25 * (a (n - 5) : ℤ) - 16 * (a (n - 6) : ℤ) + 21 * (a (n - 7) : ℤ) - 17 * (a (n - 8) : ℤ) + 1 * (a (n - 9) : ℤ) - 6 * (a (n - 10) : ℤ) + 6 * (a (n - 11) : ℤ) + 1 * (a (n - 12) : ℤ) + 2 * (a (n - 13) : ℤ) - 2 * (a (n - 14) : ℤ) := by
  intro n hn
  have h := sound.1 ⟨[1, -5, 9, -12, 22, -25, 16, -21, 17, -1, 6, -6, -1, -2, 2], 16⟩ (by simp [claims]) (by decide) n hn
  simp only [resid, lsum_cons, lsum_nil, Nat.zero_add, Nat.reduceAdd, Nat.sub_zero, Int.one_mul, Int.add_zero] at h
  try simp only [a]
  omega

#print axioms data_match
#print axioms formula_1

end QVStrip.AV.A207264
