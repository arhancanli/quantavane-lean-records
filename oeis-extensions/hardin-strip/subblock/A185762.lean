import QVStrip

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.A185762
open QVOEIS QVStrip

/-! OEIS A185762. Name: Number of (n+1) X 3 binary arrays with no 2 X 2 subblock trace equal to any horizontal or vertical neighbor 2 X 2 subblock trace. Offset 1. Data terms listed: 24.

`a n` below is DEFINED as the number of (n+1) X 3 binary arrays obeying the rule of the name (`QVStrip.cnt`, a
Fintype.card of a subtype of `Fin (n+1) → Fin 3 → Fin 2`).  The general lemma `QVStrip.strip_sound` (proved once)
turns the kernel check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself. -/

/-- the number of (n+1) X 3 binary arrays with no 2 X 2 subblock trace equal to any horizontal or vertical neighbour 2 X 2 subblock trace -/
noncomputable abbrev a (n : ℕ) : ℕ := cnt trF 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Qc trF 3) (Pc trF 3)
  v := v0 (2 ^ 3) (Qc trF 3)
  u := uL (2 ^ 3)
  n0 := 1
  early := [8]
  e := 0
  ann := [0, 0, 1, 6, 1]

def claims : List Claim := [⟨[1, -1, -6, -1], 4⟩]
def data : List Int := [40, 120, 368, 1128, 3456, 10592, 32456, 99464, 304792, 934032, 2862248, 8771232, 26878752, 82368392, 252412136, 773501240, 2370342448, 7263762024, 22259317952, 68212232544, 209031902280, 640564615496, 1962968261720, 6015387856976]

/-- the kernel check (certificate, every claim, every listed term) -/
theorem chk : C.check 25 claims 1 data = true := by decide +kernel

theorem sound : (∀ cl, cl ∈ claims → cl.ρ.length ≤ cl.start → ∀ n, cl.start ≤ n →
      resid cl.ρ (fun n => (cnt trF 3 n : ℤ)) n = 0) ∧
    (∀ i, i < data.length → (cnt trF 3 (1 + i) : ℤ) = nth data i) :=
  strip_sound trF 3 C 25 claims 1 data rfl rfl rfl rfl (Nat.le_refl 1) chk

/-- every listed OEIS term: a(1), a(2), ... -/
theorem data_match : ∀ i, i < data.length → (a (1 + i) : ℤ) = nth data i := sound.2

/-- OEIS A185762 formula (verbatim): `Empirical: a(n) = a(n-1) + 6*a(n-2) + a(n-3).` -- here proved for every n >= 4 -/
theorem formula_1 : ∀ n : ℕ, 4 ≤ n → (a n : ℤ) = 1 * (a (n - 1) : ℤ) + 6 * (a (n - 2) : ℤ) + 1 * (a (n - 3) : ℤ) := by
  intro n hn
  have h := sound.1 ⟨[1, -1, -6, -1], 4⟩ (by simp [claims]) (by decide) n hn
  simp only [resid, lsum_cons, lsum_nil, Nat.zero_add, Nat.reduceAdd, Nat.sub_zero, Int.one_mul, Int.add_zero] at h
  try simp only [a]
  omega

#print axioms data_match
#print axioms formula_1

end QVStrip.A185762
