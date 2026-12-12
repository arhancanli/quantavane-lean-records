import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207427
open QVOEIS QVStrip

/-! OEIS A207427. Name: Number of 3Xn 0..1 arrays avoiding 0 0 0 and 0 1 0 horizontally and 0 0 1 and 0 1 0 vertically. Offset 1. Data terms listed: 23 (the 22 from n = 2 on are checked here).

`a n` below is DEFINED as the number of 3 X n (3 rows, n columns) binary arrays obeying the rule of the name
(`Avoid3.cntT`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of 3 X n (3 rows, n columns) 0..1 arrays avoiding 0 0 0 and 0 1 0 horizontally and 0 0 1 and 0 1 0 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntT [(0, 0, 0), (0, 1, 0)] [(0, 0, 1), (0, 1, 0)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (0, 1, 0)] 3) (Avoid3.Pa [(0, 0, 0), (0, 1, 0)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (0, 1, 0)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [1, -5, 5, -2, -27, 153, -202, 315, -285, -288, 261, -693, 592, 307, -115, 430, -315, -183, 54, -53, 35, 16, -3, 3]

def claims : List Claim := [⟨[1, -3, 3, -16, -35, 53, -54, 183, 315, -430, 115, -307, -592, 693, -261, 288, 285, -315, 202, -153, 27, 2, -5, 5, -1], 26⟩]
def data : List Int := [36, 114, 361, 1425, 5625, 20550, 75076, 282494, 1062961, 3953885, 14707225, 54963220, 205406224, 766145724, 2857650849, 10667504721, 39821399809, 148599935192, 554524472896, 2069606677336, 7724225004001, 28826640215153]

/-- the kernel check (certificate, every claim, every listed term from n = 2) -/
theorem chk : C.check 52 claims 2 data = true := by decide +kernel

theorem sound : (∀ cl, cl ∈ claims → cl.ρ.length + 1 ≤ cl.start → ∀ n, cl.start ≤ n →
      resid cl.ρ (fun n => (Avoid3.cntT [(0, 0, 0), (0, 1, 0)] [(0, 0, 1), (0, 1, 0)] 3 n : ℤ)) n = 0) ∧
    (∀ i, i < data.length → (Avoid3.cntT [(0, 0, 0), (0, 1, 0)] [(0, 0, 1), (0, 1, 0)] 3 (2 + i) : ℤ) = nth data i) :=
  Avoid3.avoid_sound (fun n => Avoid3.cntT [(0, 0, 0), (0, 1, 0)] [(0, 0, 1), (0, 1, 0)] 3 n) C 52 claims 2 data (fun n hn => by rw [Avoid3.cntT_eq]; exact Avoid3.cntA_eq_cert [(0, 0, 1), (0, 1, 0)] [(0, 0, 0), (0, 1, 0)] 3 C rfl rfl rfl rfl n hn) (Nat.le_refl 2) chk

/-- every listed OEIS term from n = 2 on: a(2), a(3), ... -/
theorem data_match : ∀ i, i < data.length → (a (2 + i) : ℤ) = nth data i := sound.2

/-- OEIS A207427 formula (verbatim): `Empirical: a(n) = 3*a(n-1) -3*a(n-2) +16*a(n-3) +35*a(n-4) -53*a(n-5) +54*a(n-6) -183*a(n-7) -315*a(n-8) +430*a(n-9) -115*a(n-10) +307*a(n-11) +592*a(n-12) -693*a(n-13) +261*a(n-14) -288*a(n-15) -285*a(n-16) +315*a(n-17) -202*a(n-18) +153*a(n-19) -27*a(n-20) -2*a(n-21) +5*a(n-22) -5*a(n-23) +a(n-24)` -- here proved for every n >= 26 (OEIS range starts earlier; earlier n not claimed) -/
theorem formula_1 : ∀ n : ℕ, 26 ≤ n → (a n : ℤ) = 3 * (a (n - 1) : ℤ) - 3 * (a (n - 2) : ℤ) + 16 * (a (n - 3) : ℤ) + 35 * (a (n - 4) : ℤ) - 53 * (a (n - 5) : ℤ) + 54 * (a (n - 6) : ℤ) - 183 * (a (n - 7) : ℤ) - 315 * (a (n - 8) : ℤ) + 430 * (a (n - 9) : ℤ) - 115 * (a (n - 10) : ℤ) + 307 * (a (n - 11) : ℤ) + 592 * (a (n - 12) : ℤ) - 693 * (a (n - 13) : ℤ) + 261 * (a (n - 14) : ℤ) - 288 * (a (n - 15) : ℤ) - 285 * (a (n - 16) : ℤ) + 315 * (a (n - 17) : ℤ) - 202 * (a (n - 18) : ℤ) + 153 * (a (n - 19) : ℤ) - 27 * (a (n - 20) : ℤ) - 2 * (a (n - 21) : ℤ) + 5 * (a (n - 22) : ℤ) - 5 * (a (n - 23) : ℤ) + 1 * (a (n - 24) : ℤ) := by
  intro n hn
  have h := sound.1 ⟨[1, -3, 3, -16, -35, 53, -54, 183, 315, -430, 115, -307, -592, 693, -261, 288, 285, -315, 202, -153, 27, 2, -5, 5, -1], 26⟩ (by simp [claims]) (by decide) n hn
  simp only [resid, lsum_cons, lsum_nil, Nat.zero_add, Nat.reduceAdd, Nat.sub_zero, Int.one_mul, Int.add_zero] at h
  try simp only [a]
  omega

#print axioms data_match
#print axioms formula_1

end QVStrip.AV.A207427
