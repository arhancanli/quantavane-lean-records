import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207509
open QVOEIS QVStrip

/-! OEIS A207509. Name: Number of n X 3 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 1 1 1 vertically. Offset 1. Data terms listed: 33 (the 32 from n = 2 on are checked here).

`a n` below is DEFINED as the number of n X 3 (n rows, 3 columns) binary arrays obeying the rule of the name
(`Avoid3.cntA`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of n X 3 (n rows, 3 columns) 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 1 1 1 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntA [(0, 0, 0), (0, 1, 1)] [(0, 0, 1), (1, 1, 1)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 0), (0, 1, 1)] 3) (Avoid3.Pa [(0, 0, 1), (1, 1, 1)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 0), (0, 1, 1)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [0, -1, 2, -1, 5, -4, 1, -5, 2, 0, 2]

def claims : List Claim := [⟨[1, -2, 0, -2, 5, -1, 4, -5, 1, -2, 1], 12⟩]
def data : List Int := [36, 72, 166, 360, 660, 1292, 2400, 4396, 8096, 14580, 26346, 47336, 84502, 150976, 268594, 477130, 846850, 1500112, 2655880, 4697786, 8303004, 14669200, 25901790, 45719422, 80675866, 142317030, 251007562, 442623618, 780396916, 1375769956, 2425093620, 4274396712]

/-- the kernel check (certificate, every claim, every listed term from n = 2) -/
theorem chk : C.check 36 claims 2 data = true := by decide +kernel

theorem sound : (∀ cl, cl ∈ claims → cl.ρ.length + 1 ≤ cl.start → ∀ n, cl.start ≤ n →
      resid cl.ρ (fun n => (Avoid3.cntA [(0, 0, 0), (0, 1, 1)] [(0, 0, 1), (1, 1, 1)] 3 n : ℤ)) n = 0) ∧
    (∀ i, i < data.length → (Avoid3.cntA [(0, 0, 0), (0, 1, 1)] [(0, 0, 1), (1, 1, 1)] 3 (2 + i) : ℤ) = nth data i) :=
  Avoid3.avoid_sound (fun n => Avoid3.cntA [(0, 0, 0), (0, 1, 1)] [(0, 0, 1), (1, 1, 1)] 3 n) C 36 claims 2 data (fun n hn => Avoid3.cntA_eq_cert [(0, 0, 0), (0, 1, 1)] [(0, 0, 1), (1, 1, 1)] 3 C rfl rfl rfl rfl n hn) (Nat.le_refl 2) chk

/-- every listed OEIS term from n = 2 on: a(2), a(3), ... -/
theorem data_match : ∀ i, i < data.length → (a (2 + i) : ℤ) = nth data i := sound.2

/-- OEIS A207509 formula (verbatim): `Empirical: a(n) = 2*a(n-1) + 2*a(n-3) - 5*a(n-4) + a(n-5) - 4*a(n-6) + 5*a(n-7) - a(n-8) + 2*a(n-9) - a(n-10) for n>11.` -- here proved for every n >= 12 -/
theorem formula_1 : ∀ n : ℕ, 12 ≤ n → (a n : ℤ) = 2 * (a (n - 1) : ℤ) + 2 * (a (n - 3) : ℤ) - 5 * (a (n - 4) : ℤ) + 1 * (a (n - 5) : ℤ) - 4 * (a (n - 6) : ℤ) + 5 * (a (n - 7) : ℤ) - 1 * (a (n - 8) : ℤ) + 2 * (a (n - 9) : ℤ) - 1 * (a (n - 10) : ℤ) := by
  intro n hn
  have h := sound.1 ⟨[1, -2, 0, -2, 5, -1, 4, -5, 1, -2, 1], 12⟩ (by simp [claims]) (by decide) n hn
  simp only [resid, lsum_cons, lsum_nil, Nat.zero_add, Nat.reduceAdd, Nat.sub_zero, Int.one_mul, Int.add_zero] at h
  try simp only [a]
  omega

#print axioms data_match
#print axioms formula_1

end QVStrip.AV.A207509
