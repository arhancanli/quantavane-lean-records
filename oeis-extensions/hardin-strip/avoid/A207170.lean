import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207170
open QVOEIS QVStrip

/-! OEIS A207170. Name: Number of 2 X n 0..1 arrays avoiding 0 0 0 and 1 0 1 horizontally and 0 0 1 and 1 0 1 vertically. Offset 1. Data terms listed: 29 (the 28 from n = 2 on are checked here).

`a n` below is DEFINED as the number of 2 X n (2 rows, n columns) binary arrays obeying the rule of the name
(`Avoid3.cntT`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of 2 X n (2 rows, n columns) 0..1 arrays avoiding 0 0 0 and 1 0 1 horizontally and 0 0 1 and 1 0 1 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntT [(0, 0, 0), (1, 0, 1)] [(0, 0, 1), (1, 0, 1)] 2 n

def C : Cert where
  M := mkM (2 ^ 2) (Avoid3.Qa [(0, 0, 1), (1, 0, 1)] 2) (Avoid3.Pa [(0, 0, 0), (1, 0, 1)] 2)
  v := v0 (2 ^ 2) (Avoid3.Qa [(0, 0, 1), (1, 0, 1)] 2)
  u := uL (2 ^ 2)
  n0 := 2
  early := [1, 4]
  e := 0
  ann := [-1, -1, 1, 3, 1, 1]

def claims : List Claim := [⟨[1, -1, -1, -3, -1, 1, 1], 8⟩]
def data : List Int := [16, 36, 81, 169, 361, 784, 1681, 3600, 7744, 16641, 35721, 76729, 164836, 354025, 760384, 1633284, 3508129, 7535025, 16184529, 34762816, 74666881, 160376896, 344473600, 739894401, 1589218225, 3413480625, 7331811876, 15747991081]

/-- the kernel check (certificate, every claim, every listed term from n = 2) -/
theorem chk : C.check 32 claims 2 data = true := by decide +kernel

theorem sound : (∀ cl, cl ∈ claims → cl.ρ.length + 1 ≤ cl.start → ∀ n, cl.start ≤ n →
      resid cl.ρ (fun n => (Avoid3.cntT [(0, 0, 0), (1, 0, 1)] [(0, 0, 1), (1, 0, 1)] 2 n : ℤ)) n = 0) ∧
    (∀ i, i < data.length → (Avoid3.cntT [(0, 0, 0), (1, 0, 1)] [(0, 0, 1), (1, 0, 1)] 2 (2 + i) : ℤ) = nth data i) :=
  Avoid3.avoid_sound (fun n => Avoid3.cntT [(0, 0, 0), (1, 0, 1)] [(0, 0, 1), (1, 0, 1)] 2 n) C 32 claims 2 data (fun n hn => by rw [Avoid3.cntT_eq]; exact Avoid3.cntA_eq_cert [(0, 0, 1), (1, 0, 1)] [(0, 0, 0), (1, 0, 1)] 2 C rfl rfl rfl rfl n hn) (Nat.le_refl 2) chk

/-- every listed OEIS term from n = 2 on: a(2), a(3), ... -/
theorem data_match : ∀ i, i < data.length → (a (2 + i) : ℤ) = nth data i := sound.2

/-- OEIS A207170 formula (verbatim): `Empirical: a(n) = a(n-1) +a(n-2) +3*a(n-3) +a(n-4) -a(n-5) -a(n-6) for n>7.` -- here proved for every n >= 8 -/
theorem formula_1 : ∀ n : ℕ, 8 ≤ n → (a n : ℤ) = 1 * (a (n - 1) : ℤ) + 1 * (a (n - 2) : ℤ) + 3 * (a (n - 3) : ℤ) + 1 * (a (n - 4) : ℤ) - 1 * (a (n - 5) : ℤ) - 1 * (a (n - 6) : ℤ) := by
  intro n hn
  have h := sound.1 ⟨[1, -1, -1, -3, -1, 1, 1], 8⟩ (by simp [claims]) (by decide) n hn
  simp only [resid, lsum_cons, lsum_nil, Nat.zero_add, Nat.reduceAdd, Nat.sub_zero, Int.one_mul, Int.add_zero] at h
  try simp only [a]
  omega

#print axioms data_match
#print axioms formula_1

end QVStrip.AV.A207170
