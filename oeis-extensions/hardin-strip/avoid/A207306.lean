import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207306
open QVOEIS QVStrip

/-! OEIS A207306. Name: Number of 3 X n 0..1 arrays avoiding 0 0 0 and 1 0 1 horizontally and 0 0 1 and 1 1 0 vertically. Offset 1. Data terms listed: 26 (the 25 from n = 2 on are checked here).

`a n` below is DEFINED as the number of 3 X n (3 rows, n columns) binary arrays obeying the rule of the name
(`Avoid3.cntT`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of 3 X n (3 rows, n columns) 0..1 arrays avoiding 0 0 0 and 1 0 1 horizontally and 0 0 1 and 1 1 0 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntT [(0, 0, 0), (1, 0, 1)] [(0, 0, 1), (1, 1, 0)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (1, 1, 0)] 3) (Avoid3.Pa [(0, 0, 0), (1, 0, 1)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (1, 1, 0)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [0, 0, 0, -2, -2, 1, 4, 6, 1, 1]

def claims : List Claim := [⟨[1, -1, -1, -6, -4, -1, 2, 2], 10⟩]
def data : List Int := [36, 98, 271, 665, 1675, 4344, 11081, 28136, 71908, 183709, 468421, 1195165, 3050758, 7784759, 19863812, 50690966, 129357269, 330093729, 842344955, 2149538940, 5485269169, 13997500468, 35719380356, 91150094557, 232600215969]

/-- the kernel check (certificate, every claim, every listed term from n = 2) -/
theorem chk : C.check 29 claims 2 data = true := by decide +kernel

theorem sound : (∀ cl, cl ∈ claims → cl.ρ.length + 1 ≤ cl.start → ∀ n, cl.start ≤ n →
      resid cl.ρ (fun n => (Avoid3.cntT [(0, 0, 0), (1, 0, 1)] [(0, 0, 1), (1, 1, 0)] 3 n : ℤ)) n = 0) ∧
    (∀ i, i < data.length → (Avoid3.cntT [(0, 0, 0), (1, 0, 1)] [(0, 0, 1), (1, 1, 0)] 3 (2 + i) : ℤ) = nth data i) :=
  Avoid3.avoid_sound (fun n => Avoid3.cntT [(0, 0, 0), (1, 0, 1)] [(0, 0, 1), (1, 1, 0)] 3 n) C 29 claims 2 data (fun n hn => by rw [Avoid3.cntT_eq]; exact Avoid3.cntA_eq_cert [(0, 0, 1), (1, 1, 0)] [(0, 0, 0), (1, 0, 1)] 3 C rfl rfl rfl rfl n hn) (Nat.le_refl 2) chk

/-- every listed OEIS term from n = 2 on: a(2), a(3), ... -/
theorem data_match : ∀ i, i < data.length → (a (2 + i) : ℤ) = nth data i := sound.2

/-- OEIS A207306 formula (verbatim): `Empirical: a(n) = a(n-1) + a(n-2) + 6*a(n-3) + 4*a(n-4) + a(n-5) - 2*a(n-6) - 2*a(n-7) for n>9.` -- here proved for every n >= 10 -/
theorem formula_1 : ∀ n : ℕ, 10 ≤ n → (a n : ℤ) = 1 * (a (n - 1) : ℤ) + 1 * (a (n - 2) : ℤ) + 6 * (a (n - 3) : ℤ) + 4 * (a (n - 4) : ℤ) + 1 * (a (n - 5) : ℤ) - 2 * (a (n - 6) : ℤ) - 2 * (a (n - 7) : ℤ) := by
  intro n hn
  have h := sound.1 ⟨[1, -1, -1, -6, -4, -1, 2, 2], 10⟩ (by simp [claims]) (by decide) n hn
  simp only [resid, lsum_cons, lsum_nil, Nat.zero_add, Nat.reduceAdd, Nat.sub_zero, Int.one_mul, Int.add_zero] at h
  try simp only [a]
  omega

#print axioms data_match
#print axioms formula_1

end QVStrip.AV.A207306
