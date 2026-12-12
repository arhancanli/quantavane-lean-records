import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207243
open QVOEIS QVStrip

/-! OEIS A207243. Name: Number of 3Xn 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 0 1 0 vertically. Offset 1. Data terms listed: 28 (the 27 from n = 2 on are checked here).

`a n` below is DEFINED as the number of 3 X n (3 rows, n columns) binary arrays obeying the rule of the name
(`Avoid3.cntT`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of 3 X n (3 rows, n columns) 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 0 1 0 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntT [(0, 0, 0), (0, 1, 1)] [(0, 0, 1), (0, 1, 0)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (0, 1, 0)] 3) (Avoid3.Pa [(0, 0, 0), (0, 1, 1)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (0, 1, 0)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [0, 0, 1, -2, 1, -1, -1, 0, 8, -2, -4, 2, -6, -6, 8, 12, -7, -6, 1, 3]

def claims : List Claim := [⟨[1, -4, 3, 3, 4, -16, 8, -2, 8, -10, 14, -12, 4, -4, 5, -4, 3, -1], 19⟩]
def data : List Int := [36, 102, 283, 699, 1526, 3355, 6888, 13954, 27816, 54211, 105147, 201340, 382799, 723838, 1359688, 2544322, 4740623, 8801291, 16292518, 30071783, 55371672, 101727342, 186506700, 341316455, 623552411, 1137394900, 2071676507]

/-- the kernel check (certificate, every claim, every listed term from n = 2) -/
theorem chk : C.check 41 claims 2 data = true := by decide +kernel

theorem sound : (∀ cl, cl ∈ claims → cl.ρ.length + 1 ≤ cl.start → ∀ n, cl.start ≤ n →
      resid cl.ρ (fun n => (Avoid3.cntT [(0, 0, 0), (0, 1, 1)] [(0, 0, 1), (0, 1, 0)] 3 n : ℤ)) n = 0) ∧
    (∀ i, i < data.length → (Avoid3.cntT [(0, 0, 0), (0, 1, 1)] [(0, 0, 1), (0, 1, 0)] 3 (2 + i) : ℤ) = nth data i) :=
  Avoid3.avoid_sound (fun n => Avoid3.cntT [(0, 0, 0), (0, 1, 1)] [(0, 0, 1), (0, 1, 0)] 3 n) C 41 claims 2 data (fun n hn => by rw [Avoid3.cntT_eq]; exact Avoid3.cntA_eq_cert [(0, 0, 1), (0, 1, 0)] [(0, 0, 0), (0, 1, 1)] 3 C rfl rfl rfl rfl n hn) (Nat.le_refl 2) chk

/-- every listed OEIS term from n = 2 on: a(2), a(3), ... -/
theorem data_match : ∀ i, i < data.length → (a (2 + i) : ℤ) = nth data i := sound.2

/-- OEIS A207243 formula (verbatim): `Empirical: a(n) = 4*a(n-1) -3*a(n-2) -3*a(n-3) -4*a(n-4) +16*a(n-5) -8*a(n-6) +2*a(n-7) -8*a(n-8) +10*a(n-9) -14*a(n-10) +12*a(n-11) -4*a(n-12) +4*a(n-13) -5*a(n-14) +4*a(n-15) -3*a(n-16) +a(n-17)` -- here proved for every n >= 19 (OEIS range starts earlier; earlier n not claimed) -/
theorem formula_1 : ∀ n : ℕ, 19 ≤ n → (a n : ℤ) = 4 * (a (n - 1) : ℤ) - 3 * (a (n - 2) : ℤ) - 3 * (a (n - 3) : ℤ) - 4 * (a (n - 4) : ℤ) + 16 * (a (n - 5) : ℤ) - 8 * (a (n - 6) : ℤ) + 2 * (a (n - 7) : ℤ) - 8 * (a (n - 8) : ℤ) + 10 * (a (n - 9) : ℤ) - 14 * (a (n - 10) : ℤ) + 12 * (a (n - 11) : ℤ) - 4 * (a (n - 12) : ℤ) + 4 * (a (n - 13) : ℤ) - 5 * (a (n - 14) : ℤ) + 4 * (a (n - 15) : ℤ) - 3 * (a (n - 16) : ℤ) + 1 * (a (n - 17) : ℤ) := by
  intro n hn
  have h := sound.1 ⟨[1, -4, 3, 3, 4, -16, 8, -2, 8, -10, 14, -12, 4, -4, 5, -4, 3, -1], 19⟩ (by simp [claims]) (by decide) n hn
  simp only [resid, lsum_cons, lsum_nil, Nat.zero_add, Nat.reduceAdd, Nat.sub_zero, Int.one_mul, Int.add_zero] at h
  try simp only [a]
  omega

#print axioms data_match
#print axioms formula_1

end QVStrip.AV.A207243
