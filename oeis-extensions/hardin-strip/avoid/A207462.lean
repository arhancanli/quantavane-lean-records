import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207462
open QVOEIS QVStrip

/-! OEIS A207462. Name: Number of n X 3 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 1 0 and 1 0 1 vertically. Offset 1. Data terms listed: 24 (the 23 from n = 2 on are checked here).

`a n` below is DEFINED as the number of n X 3 (n rows, 3 columns) binary arrays obeying the rule of the name
(`Avoid3.cntA`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of n X 3 (n rows, 3 columns) 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 1 0 and 1 0 1 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntA [(0, 0, 0), (0, 1, 1)] [(0, 1, 0), (1, 0, 1)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 0), (0, 1, 1)] 3) (Avoid3.Pa [(0, 1, 0), (1, 0, 1)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 0), (0, 1, 1)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [1, 1, -7, 4, -17, -23, 4, 15, 11, -4, 1, 3]

def claims : List Claim := [⟨[1, -3, -1, 4, -11, -15, -4, 23, 17, -4, 7, -1, -1], 14⟩]
def data : List Int := [36, 98, 358, 1152, 3910, 12994, 43596, 145678, 487502, 1630196, 5453054, 18238998, 61008244, 204063338, 682563198, 2283064944, 7636504950, 25542956650, 85437392020, 285775310062, 955875582398, 3197260259292, 10694355621414]

/-- the kernel check (certificate, every claim, every listed term from n = 2) -/
theorem chk : C.check 28 claims 2 data = true := by decide +kernel

theorem sound : (∀ cl, cl ∈ claims → cl.ρ.length + 1 ≤ cl.start → ∀ n, cl.start ≤ n →
      resid cl.ρ (fun n => (Avoid3.cntA [(0, 0, 0), (0, 1, 1)] [(0, 1, 0), (1, 0, 1)] 3 n : ℤ)) n = 0) ∧
    (∀ i, i < data.length → (Avoid3.cntA [(0, 0, 0), (0, 1, 1)] [(0, 1, 0), (1, 0, 1)] 3 (2 + i) : ℤ) = nth data i) :=
  Avoid3.avoid_sound (fun n => Avoid3.cntA [(0, 0, 0), (0, 1, 1)] [(0, 1, 0), (1, 0, 1)] 3 n) C 28 claims 2 data (fun n hn => Avoid3.cntA_eq_cert [(0, 0, 0), (0, 1, 1)] [(0, 1, 0), (1, 0, 1)] 3 C rfl rfl rfl rfl n hn) (Nat.le_refl 2) chk

/-- every listed OEIS term from n = 2 on: a(2), a(3), ... -/
theorem data_match : ∀ i, i < data.length → (a (2 + i) : ℤ) = nth data i := sound.2

/-- OEIS A207462 formula (verbatim): `Empirical: a(n) = 3*a(n-1) +a(n-2) -4*a(n-3) +11*a(n-4) +15*a(n-5) +4*a(n-6) -23*a(n-7) -17*a(n-8) +4*a(n-9) -7*a(n-10) +a(n-11) +a(n-12).` -- here proved for every n >= 14 (OEIS range starts earlier; earlier n not claimed) -/
theorem formula_1 : ∀ n : ℕ, 14 ≤ n → (a n : ℤ) = 3 * (a (n - 1) : ℤ) + 1 * (a (n - 2) : ℤ) - 4 * (a (n - 3) : ℤ) + 11 * (a (n - 4) : ℤ) + 15 * (a (n - 5) : ℤ) + 4 * (a (n - 6) : ℤ) - 23 * (a (n - 7) : ℤ) - 17 * (a (n - 8) : ℤ) + 4 * (a (n - 9) : ℤ) - 7 * (a (n - 10) : ℤ) + 1 * (a (n - 11) : ℤ) + 1 * (a (n - 12) : ℤ) := by
  intro n hn
  have h := sound.1 ⟨[1, -3, -1, 4, -11, -15, -4, 23, 17, -4, 7, -1, -1], 14⟩ (by simp [claims]) (by decide) n hn
  simp only [resid, lsum_cons, lsum_nil, Nat.zero_add, Nat.reduceAdd, Nat.sub_zero, Int.one_mul, Int.add_zero] at h
  try simp only [a]
  omega

#print axioms data_match
#print axioms formula_1

end QVStrip.AV.A207462
