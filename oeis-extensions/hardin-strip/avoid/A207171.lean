import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207171
open QVOEIS QVStrip

/-! OEIS A207171. Name: Number of 3 X n 0..1 arrays avoiding 0 0 0 and 1 0 1 horizontally and 0 0 1 and 1 0 1 vertically. Offset 1. Data terms listed: 27 (the 26 from n = 2 on are checked here).

`a n` below is DEFINED as the number of 3 X n (3 rows, n columns) binary arrays obeying the rule of the name
(`Avoid3.cntT`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of 3 X n (3 rows, n columns) 0..1 arrays avoiding 0 0 0 and 1 0 1 horizontally and 0 0 1 and 1 0 1 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntT [(0, 0, 0), (1, 0, 1)] [(0, 0, 1), (1, 0, 1)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (1, 0, 1)] 3) (Avoid3.Pa [(0, 0, 0), (1, 0, 1)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (1, 0, 1)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [0, 0, 8, 0, -8, -12, 2, 2, 9, 0, 1]

def claims : List Claim := [⟨[1, -1, 0, -9, -2, -2, 12, 8, 0, -8], 12⟩]
def data : List Int := [36, 90, 261, 624, 1482, 3808, 9512, 23280, 58080, 144996, 359100, 891940, 2220008, 5514460, 13697376, 34051032, 84622140, 210256020, 522523332, 1298558624, 3226860476, 8018895456, 19927723520, 49521161364, 123062138780, 305817249300]

/-- the kernel check (certificate, every claim, every listed term from n = 2) -/
theorem chk : C.check 30 claims 2 data = true := by decide +kernel

theorem sound : (∀ cl, cl ∈ claims → cl.ρ.length + 1 ≤ cl.start → ∀ n, cl.start ≤ n →
      resid cl.ρ (fun n => (Avoid3.cntT [(0, 0, 0), (1, 0, 1)] [(0, 0, 1), (1, 0, 1)] 3 n : ℤ)) n = 0) ∧
    (∀ i, i < data.length → (Avoid3.cntT [(0, 0, 0), (1, 0, 1)] [(0, 0, 1), (1, 0, 1)] 3 (2 + i) : ℤ) = nth data i) :=
  Avoid3.avoid_sound (fun n => Avoid3.cntT [(0, 0, 0), (1, 0, 1)] [(0, 0, 1), (1, 0, 1)] 3 n) C 30 claims 2 data (fun n hn => by rw [Avoid3.cntT_eq]; exact Avoid3.cntA_eq_cert [(0, 0, 1), (1, 0, 1)] [(0, 0, 0), (1, 0, 1)] 3 C rfl rfl rfl rfl n hn) (Nat.le_refl 2) chk

/-- every listed OEIS term from n = 2 on: a(2), a(3), ... -/
theorem data_match : ∀ i, i < data.length → (a (2 + i) : ℤ) = nth data i := sound.2

/-- OEIS A207171 formula (verbatim): `Empirical: a(n) = a(n-1) + 9*a(n-3) + 2*a(n-4) + 2*a(n-5) - 12*a(n-6) - 8*a(n-7) + 8*a(n-9) for n>11.` -- here proved for every n >= 12 -/
theorem formula_1 : ∀ n : ℕ, 12 ≤ n → (a n : ℤ) = 1 * (a (n - 1) : ℤ) + 9 * (a (n - 3) : ℤ) + 2 * (a (n - 4) : ℤ) + 2 * (a (n - 5) : ℤ) - 12 * (a (n - 6) : ℤ) - 8 * (a (n - 7) : ℤ) + 8 * (a (n - 9) : ℤ) := by
  intro n hn
  have h := sound.1 ⟨[1, -1, 0, -9, -2, -2, 12, 8, 0, -8], 12⟩ (by simp [claims]) (by decide) n hn
  simp only [resid, lsum_cons, lsum_nil, Nat.zero_add, Nat.reduceAdd, Nat.sub_zero, Int.one_mul, Int.add_zero] at h
  try simp only [a]
  omega

#print axioms data_match
#print axioms formula_1

end QVStrip.AV.A207171
