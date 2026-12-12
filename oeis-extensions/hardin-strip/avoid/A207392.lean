import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207392
open QVOEIS QVStrip

/-! OEIS A207392. Name: Number of 3Xn 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 1 1 0 vertically. Offset 1. Data terms listed: 25 (the 24 from n = 2 on are checked here).

`a n` below is DEFINED as the number of 3 X n (3 rows, n columns) binary arrays obeying the rule of the name
(`Avoid3.cntT`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of 3 X n (3 rows, n columns) 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 1 1 0 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntT [(0, 0, 1), (0, 1, 0)] [(0, 0, 1), (1, 1, 0)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (1, 1, 0)] 3) (Avoid3.Pa [(0, 0, 1), (0, 1, 0)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (1, 1, 0)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [0, -2, 4, -1, 11, -12, -2, -25, 16, -5, 37, -21, 15, -24, 11, -5, 4]

def claims : List Claim := [⟨[1, -3, 2, -9, 15, 0, 21, -16, -11, -27, -2, 0, 12, 1, 2, -2], 17⟩]
def data : List Int := [36, 98, 271, 834, 2307, 6115, 16544, 44250, 116526, 307117, 808976, 2122787, 5564987, 14588870, 38216326, 100064540, 261992129, 685862456, 1795255303, 4698927663, 12298716264, 32188880680, 84245176534, 220486127041]

/-- the kernel check (certificate, every claim, every listed term from n = 2) -/
theorem chk : C.check 36 claims 2 data = true := by decide +kernel

theorem sound : (∀ cl, cl ∈ claims → cl.ρ.length + 1 ≤ cl.start → ∀ n, cl.start ≤ n →
      resid cl.ρ (fun n => (Avoid3.cntT [(0, 0, 1), (0, 1, 0)] [(0, 0, 1), (1, 1, 0)] 3 n : ℤ)) n = 0) ∧
    (∀ i, i < data.length → (Avoid3.cntT [(0, 0, 1), (0, 1, 0)] [(0, 0, 1), (1, 1, 0)] 3 (2 + i) : ℤ) = nth data i) :=
  Avoid3.avoid_sound (fun n => Avoid3.cntT [(0, 0, 1), (0, 1, 0)] [(0, 0, 1), (1, 1, 0)] 3 n) C 36 claims 2 data (fun n hn => by rw [Avoid3.cntT_eq]; exact Avoid3.cntA_eq_cert [(0, 0, 1), (1, 1, 0)] [(0, 0, 1), (0, 1, 0)] 3 C rfl rfl rfl rfl n hn) (Nat.le_refl 2) chk

/-- every listed OEIS term from n = 2 on: a(2), a(3), ... -/
theorem data_match : ∀ i, i < data.length → (a (2 + i) : ℤ) = nth data i := sound.2

/-- OEIS A207392 formula (verbatim): `Empirical: a(n) = 3*a(n-1) -2*a(n-2) +9*a(n-3) -15*a(n-4) -21*a(n-6) +16*a(n-7) +11*a(n-8) +27*a(n-9) +2*a(n-10) -12*a(n-12) -a(n-13) -2*a(n-14) +2*a(n-15)` -- here proved for every n >= 17 (OEIS range starts earlier; earlier n not claimed) -/
theorem formula_1 : ∀ n : ℕ, 17 ≤ n → (a n : ℤ) = 3 * (a (n - 1) : ℤ) - 2 * (a (n - 2) : ℤ) + 9 * (a (n - 3) : ℤ) - 15 * (a (n - 4) : ℤ) - 21 * (a (n - 6) : ℤ) + 16 * (a (n - 7) : ℤ) + 11 * (a (n - 8) : ℤ) + 27 * (a (n - 9) : ℤ) + 2 * (a (n - 10) : ℤ) - 12 * (a (n - 12) : ℤ) - 1 * (a (n - 13) : ℤ) - 2 * (a (n - 14) : ℤ) + 2 * (a (n - 15) : ℤ) := by
  intro n hn
  have h := sound.1 ⟨[1, -3, 2, -9, 15, 0, 21, -16, -11, -27, -2, 0, 12, 1, 2, -2], 17⟩ (by simp [claims]) (by decide) n hn
  simp only [resid, lsum_cons, lsum_nil, Nat.zero_add, Nat.reduceAdd, Nat.sub_zero, Int.one_mul, Int.add_zero] at h
  try simp only [a]
  omega

#print axioms data_match
#print axioms formula_1

end QVStrip.AV.A207392
