import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207026
open QVOEIS QVStrip

/-! OEIS A207026. Name: Number of 3Xn 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 1 0 1 vertically. Offset 1. Data terms listed: 29 (the 28 from n = 2 on are checked here).

`a n` below is DEFINED as the number of 3 X n (3 rows, n columns) binary arrays obeying the rule of the name
(`Avoid3.cntT`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of 3 X n (3 rows, n columns) 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 1 0 1 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntT [(0, 0, 0), (0, 1, 1)] [(0, 0, 1), (1, 0, 1)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (1, 0, 1)] 3) (Avoid3.Pa [(0, 0, 0), (0, 1, 1)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (1, 0, 1)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [0, 1, -1, 0, -2, 0, -4, 9, 3, 3, -7, 1, -15, 1, 11, 12, -10, -5, 1, 3]

def claims : List Claim := [⟨[1, -3, -1, 5, 10, -12, -11, -1, 15, -1, 7, -3, -3, -9, 4, 0, 2, 0, 1, -1], 21⟩]
def data : List Int := [36, 90, 252, 624, 1350, 3025, 6256, 12788, 25792, 50630, 99012, 190920, 365041, 694038, 1309524, 2460150, 4599952, 8565768, 15899422, 29415965, 54278252, 99908040, 183482116, 336298170, 615243752, 1123669472, 2049072321, 3731220822]

/-- the kernel check (certificate, every claim, every listed term from n = 2) -/
theorem chk : C.check 43 claims 2 data = true := by decide +kernel

theorem sound : (∀ cl, cl ∈ claims → cl.ρ.length + 1 ≤ cl.start → ∀ n, cl.start ≤ n →
      resid cl.ρ (fun n => (Avoid3.cntT [(0, 0, 0), (0, 1, 1)] [(0, 0, 1), (1, 0, 1)] 3 n : ℤ)) n = 0) ∧
    (∀ i, i < data.length → (Avoid3.cntT [(0, 0, 0), (0, 1, 1)] [(0, 0, 1), (1, 0, 1)] 3 (2 + i) : ℤ) = nth data i) :=
  Avoid3.avoid_sound (fun n => Avoid3.cntT [(0, 0, 0), (0, 1, 1)] [(0, 0, 1), (1, 0, 1)] 3 n) C 43 claims 2 data (fun n hn => by rw [Avoid3.cntT_eq]; exact Avoid3.cntA_eq_cert [(0, 0, 1), (1, 0, 1)] [(0, 0, 0), (0, 1, 1)] 3 C rfl rfl rfl rfl n hn) (Nat.le_refl 2) chk

/-- every listed OEIS term from n = 2 on: a(2), a(3), ... -/
theorem data_match : ∀ i, i < data.length → (a (2 + i) : ℤ) = nth data i := sound.2

/-- OEIS A207026 formula (verbatim): `Empirical: a(n) = 3*a(n-1) +a(n-2) -5*a(n-3) -10*a(n-4) +12*a(n-5) +11*a(n-6) +a(n-7) -15*a(n-8) +a(n-9) -7*a(n-10) +3*a(n-11) +3*a(n-12) +9*a(n-13) -4*a(n-14) -2*a(n-16) -a(n-18) +a(n-19)` -- here proved for every n >= 21 (OEIS range starts earlier; earlier n not claimed) -/
theorem formula_1 : ∀ n : ℕ, 21 ≤ n → (a n : ℤ) = 3 * (a (n - 1) : ℤ) + 1 * (a (n - 2) : ℤ) - 5 * (a (n - 3) : ℤ) - 10 * (a (n - 4) : ℤ) + 12 * (a (n - 5) : ℤ) + 11 * (a (n - 6) : ℤ) + 1 * (a (n - 7) : ℤ) - 15 * (a (n - 8) : ℤ) + 1 * (a (n - 9) : ℤ) - 7 * (a (n - 10) : ℤ) + 3 * (a (n - 11) : ℤ) + 3 * (a (n - 12) : ℤ) + 9 * (a (n - 13) : ℤ) - 4 * (a (n - 14) : ℤ) - 2 * (a (n - 16) : ℤ) - 1 * (a (n - 18) : ℤ) + 1 * (a (n - 19) : ℤ) := by
  intro n hn
  have h := sound.1 ⟨[1, -3, -1, 5, 10, -12, -11, -1, 15, -1, 7, -3, -3, -9, 4, 0, 2, 0, 1, -1], 21⟩ (by simp [claims]) (by decide) n hn
  simp only [resid, lsum_cons, lsum_nil, Nat.zero_add, Nat.reduceAdd, Nat.sub_zero, Int.one_mul, Int.add_zero] at h
  try simp only [a]
  omega

#print axioms data_match
#print axioms formula_1

end QVStrip.AV.A207026
