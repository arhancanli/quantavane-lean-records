import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207270
open QVOEIS QVStrip

/-! OEIS A207270. Name: Number of 3 X n 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 1 1 and 1 0 1 vertically. Offset 1. Data terms listed: 29 (the 28 from n = 2 on are checked here).

`a n` below is DEFINED as the number of 3 X n (3 rows, n columns) binary arrays obeying the rule of the name
(`Avoid3.cntT`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of 3 X n (3 rows, n columns) 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 1 1 and 1 0 1 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntT [(0, 0, 0), (0, 1, 1)] [(0, 1, 1), (1, 0, 1)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 1, 1), (1, 0, 1)] 3) (Avoid3.Pa [(0, 0, 0), (0, 1, 1)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 1, 1), (1, 0, 1)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [0, 1, 0, -2, -6, 1, 9, 14, -4, -12, -16, -2, 6, 20, 6, -9, -12, 2, 4, 1]

def claims : List Claim := [⟨[1, -1, -4, -2, 12, 9, -6, -20, -6, 2, 16, 12, 4, -14, -9, -1, 6, 2, 0, -1], 21⟩]
def data : List Int := [36, 82, 217, 499, 1014, 2141, 4188, 8150, 15670, 29517, 55523, 103348, 191593, 353916, 651316, 1196664, 2193747, 4017137, 7347906, 13429145, 24530862, 44784850, 81739060, 149141623, 272067741, 496250336, 905026713, 1650411906]

/-- the kernel check (certificate, every claim, every listed term from n = 2) -/
theorem chk : C.check 43 claims 2 data = true := by decide +kernel

theorem sound : (∀ cl, cl ∈ claims → cl.ρ.length + 1 ≤ cl.start → ∀ n, cl.start ≤ n →
      resid cl.ρ (fun n => (Avoid3.cntT [(0, 0, 0), (0, 1, 1)] [(0, 1, 1), (1, 0, 1)] 3 n : ℤ)) n = 0) ∧
    (∀ i, i < data.length → (Avoid3.cntT [(0, 0, 0), (0, 1, 1)] [(0, 1, 1), (1, 0, 1)] 3 (2 + i) : ℤ) = nth data i) :=
  Avoid3.avoid_sound (fun n => Avoid3.cntT [(0, 0, 0), (0, 1, 1)] [(0, 1, 1), (1, 0, 1)] 3 n) C 43 claims 2 data (fun n hn => by rw [Avoid3.cntT_eq]; exact Avoid3.cntA_eq_cert [(0, 1, 1), (1, 0, 1)] [(0, 0, 0), (0, 1, 1)] 3 C rfl rfl rfl rfl n hn) (Nat.le_refl 2) chk

/-- every listed OEIS term from n = 2 on: a(2), a(3), ... -/
theorem data_match : ∀ i, i < data.length → (a (2 + i) : ℤ) = nth data i := sound.2

/-- OEIS A207270 formula (verbatim): `Empirical: a(n) = a(n-1) +4*a(n-2) +2*a(n-3) -12*a(n-4) -9*a(n-5) +6*a(n-6) +20*a(n-7) +6*a(n-8) -2*a(n-9) -16*a(n-10) -12*a(n-11) -4*a(n-12) +14*a(n-13) +9*a(n-14) +a(n-15) -6*a(n-16) -2*a(n-17) +a(n-19).` -- here proved for every n >= 21 (OEIS range starts earlier; earlier n not claimed) -/
theorem formula_1 : ∀ n : ℕ, 21 ≤ n → (a n : ℤ) = 1 * (a (n - 1) : ℤ) + 4 * (a (n - 2) : ℤ) + 2 * (a (n - 3) : ℤ) - 12 * (a (n - 4) : ℤ) - 9 * (a (n - 5) : ℤ) + 6 * (a (n - 6) : ℤ) + 20 * (a (n - 7) : ℤ) + 6 * (a (n - 8) : ℤ) - 2 * (a (n - 9) : ℤ) - 16 * (a (n - 10) : ℤ) - 12 * (a (n - 11) : ℤ) - 4 * (a (n - 12) : ℤ) + 14 * (a (n - 13) : ℤ) + 9 * (a (n - 14) : ℤ) + 1 * (a (n - 15) : ℤ) - 6 * (a (n - 16) : ℤ) - 2 * (a (n - 17) : ℤ) + 1 * (a (n - 19) : ℤ) := by
  intro n hn
  have h := sound.1 ⟨[1, -1, -4, -2, 12, 9, -6, -20, -6, 2, 16, 12, 4, -14, -9, -1, 6, 2, 0, -1], 21⟩ (by simp [claims]) (by decide) n hn
  simp only [resid, lsum_cons, lsum_nil, Nat.zero_add, Nat.reduceAdd, Nat.sub_zero, Int.one_mul, Int.add_zero] at h
  try simp only [a]
  omega

#print axioms data_match
#print axioms formula_1

end QVStrip.AV.A207270
