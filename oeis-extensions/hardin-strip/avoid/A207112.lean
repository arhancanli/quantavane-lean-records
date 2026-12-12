import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207112
open QVOEIS QVStrip

/-! OEIS A207112. Name: Number of 3Xn 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 1 1 0 vertically. Offset 1. Data terms listed: 28 (the 27 from n = 2 on are checked here).

`a n` below is DEFINED as the number of 3 X n (3 rows, n columns) binary arrays obeying the rule of the name
(`Avoid3.cntT`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of 3 X n (3 rows, n columns) 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 1 1 0 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntT [(0, 0, 0), (0, 1, 1)] [(0, 0, 1), (1, 1, 0)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (1, 1, 0)] 3) (Avoid3.Pa [(0, 0, 0), (0, 1, 1)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (1, 1, 0)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [1, -2, -2, 1, 8, -2, -1, -3, -2, -12, 9, 13, 3, -13, -2, 3, 2]

def claims : List Claim := [⟨[1, -2, -3, 2, 13, -3, -13, -9, 12, 2, 3, 1, 2, -8, -1, 2, 2, -1], 19⟩]
def data : List Int := [36, 98, 271, 677, 1504, 3399, 7220, 15184, 31664, 64749, 132543, 268994, 544151, 1099824, 2215226, 4461522, 8974915, 18040615, 36261642, 72844037, 146324852, 293885650, 590165228, 1185140667, 2379732659, 4778367860, 9594547523]

/-- the kernel check (certificate, every claim, every listed term from n = 2) -/
theorem chk : C.check 38 claims 2 data = true := by decide +kernel

theorem sound : (∀ cl, cl ∈ claims → cl.ρ.length + 1 ≤ cl.start → ∀ n, cl.start ≤ n →
      resid cl.ρ (fun n => (Avoid3.cntT [(0, 0, 0), (0, 1, 1)] [(0, 0, 1), (1, 1, 0)] 3 n : ℤ)) n = 0) ∧
    (∀ i, i < data.length → (Avoid3.cntT [(0, 0, 0), (0, 1, 1)] [(0, 0, 1), (1, 1, 0)] 3 (2 + i) : ℤ) = nth data i) :=
  Avoid3.avoid_sound (fun n => Avoid3.cntT [(0, 0, 0), (0, 1, 1)] [(0, 0, 1), (1, 1, 0)] 3 n) C 38 claims 2 data (fun n hn => by rw [Avoid3.cntT_eq]; exact Avoid3.cntA_eq_cert [(0, 0, 1), (1, 1, 0)] [(0, 0, 0), (0, 1, 1)] 3 C rfl rfl rfl rfl n hn) (Nat.le_refl 2) chk

/-- every listed OEIS term from n = 2 on: a(2), a(3), ... -/
theorem data_match : ∀ i, i < data.length → (a (2 + i) : ℤ) = nth data i := sound.2

/-- OEIS A207112 formula (verbatim): `Empirical: a(n) = 2*a(n-1) +3*a(n-2) -2*a(n-3) -13*a(n-4) +3*a(n-5) +13*a(n-6) +9*a(n-7) -12*a(n-8) -2*a(n-9) -3*a(n-10) -a(n-11) -2*a(n-12) +8*a(n-13) +a(n-14) -2*a(n-15) -2*a(n-16) +a(n-17)` -- here proved for every n >= 19 (OEIS range starts earlier; earlier n not claimed) -/
theorem formula_1 : ∀ n : ℕ, 19 ≤ n → (a n : ℤ) = 2 * (a (n - 1) : ℤ) + 3 * (a (n - 2) : ℤ) - 2 * (a (n - 3) : ℤ) - 13 * (a (n - 4) : ℤ) + 3 * (a (n - 5) : ℤ) + 13 * (a (n - 6) : ℤ) + 9 * (a (n - 7) : ℤ) - 12 * (a (n - 8) : ℤ) - 2 * (a (n - 9) : ℤ) - 3 * (a (n - 10) : ℤ) - 1 * (a (n - 11) : ℤ) - 2 * (a (n - 12) : ℤ) + 8 * (a (n - 13) : ℤ) + 1 * (a (n - 14) : ℤ) - 2 * (a (n - 15) : ℤ) - 2 * (a (n - 16) : ℤ) + 1 * (a (n - 17) : ℤ) := by
  intro n hn
  have h := sound.1 ⟨[1, -2, -3, 2, 13, -3, -13, -9, 12, 2, 3, 1, 2, -8, -1, 2, 2, -1], 19⟩ (by simp [claims]) (by decide) n hn
  simp only [resid, lsum_cons, lsum_nil, Nat.zero_add, Nat.reduceAdd, Nat.sub_zero, Int.one_mul, Int.add_zero] at h
  try simp only [a]
  omega

#print axioms data_match
#print axioms formula_1

end QVStrip.AV.A207112
