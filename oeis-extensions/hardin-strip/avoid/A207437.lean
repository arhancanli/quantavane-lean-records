import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207437
open QVOEIS QVStrip

/-! OEIS A207437. Name: Number of n X 3 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 1 0 0 vertically. Offset 1. Data terms listed: 23 (the 22 from n = 2 on are checked here).

`a n` below is DEFINED as the number of n X 3 (n rows, 3 columns) binary arrays obeying the rule of the name
(`Avoid3.cntA`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of n X 3 (n rows, 3 columns) 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 1 0 0 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntA [(0, 0, 1), (0, 1, 0)] [(0, 0, 1), (1, 0, 0)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (0, 1, 0)] 3) (Avoid3.Pa [(0, 0, 1), (1, 0, 0)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (0, 1, 0)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [-2, 9, 2, -35, 16, 32, -22, -5, 6]

def claims : List Claim := [⟨[1, -6, 5, 22, -32, -16, 35, -2, -9, 2], 11⟩]
def data : List Int := [36, 108, 333, 1144, 4048, 14743, 54250, 201098, 747683, 2785178, 10383774, 38732585, 144511028, 539243500, 2012324661, 7509786472, 28026278000, 104594259855, 390348614698, 1456795959866, 5436826706395, 20290493971290]

/-- the kernel check (certificate, every claim, every listed term from n = 2) -/
theorem chk : C.check 26 claims 2 data = true := by decide +kernel

theorem sound : (∀ cl, cl ∈ claims → cl.ρ.length + 1 ≤ cl.start → ∀ n, cl.start ≤ n →
      resid cl.ρ (fun n => (Avoid3.cntA [(0, 0, 1), (0, 1, 0)] [(0, 0, 1), (1, 0, 0)] 3 n : ℤ)) n = 0) ∧
    (∀ i, i < data.length → (Avoid3.cntA [(0, 0, 1), (0, 1, 0)] [(0, 0, 1), (1, 0, 0)] 3 (2 + i) : ℤ) = nth data i) :=
  Avoid3.avoid_sound (fun n => Avoid3.cntA [(0, 0, 1), (0, 1, 0)] [(0, 0, 1), (1, 0, 0)] 3 n) C 26 claims 2 data (fun n hn => Avoid3.cntA_eq_cert [(0, 0, 1), (0, 1, 0)] [(0, 0, 1), (1, 0, 0)] 3 C rfl rfl rfl rfl n hn) (Nat.le_refl 2) chk

/-- every listed OEIS term from n = 2 on: a(2), a(3), ... -/
theorem data_match : ∀ i, i < data.length → (a (2 + i) : ℤ) = nth data i := sound.2

/-- OEIS A207437 formula (verbatim): `Empirical: a(n) = 6*a(n-1) - 5*a(n-2) - 22*a(n-3) + 32*a(n-4) + 16*a(n-5) - 35*a(n-6) + 2*a(n-7) + 9*a(n-8) - 2*a(n-9) for n>10.` -- here proved for every n >= 11 -/
theorem formula_1 : ∀ n : ℕ, 11 ≤ n → (a n : ℤ) = 6 * (a (n - 1) : ℤ) - 5 * (a (n - 2) : ℤ) - 22 * (a (n - 3) : ℤ) + 32 * (a (n - 4) : ℤ) + 16 * (a (n - 5) : ℤ) - 35 * (a (n - 6) : ℤ) + 2 * (a (n - 7) : ℤ) + 9 * (a (n - 8) : ℤ) - 2 * (a (n - 9) : ℤ) := by
  intro n hn
  have h := sound.1 ⟨[1, -6, 5, 22, -32, -16, 35, -2, -9, 2], 11⟩ (by simp [claims]) (by decide) n hn
  simp only [resid, lsum_cons, lsum_nil, Nat.zero_add, Nat.reduceAdd, Nat.sub_zero, Int.one_mul, Int.add_zero] at h
  try simp only [a]
  omega

#print axioms data_match
#print axioms formula_1

end QVStrip.AV.A207437
