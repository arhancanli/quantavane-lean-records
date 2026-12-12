import QVStrip

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.A185459
open QVOEIS QVStrip

/-! OEIS A185459. Name: Number of (n+1) X 2 binary arrays with no 2 X 2 subblock determinant equal to any horizontal or vertical neighbor 2 X 2 subblock determinant. Offset 1. Data terms listed: 26.

`a n` below is DEFINED as the number of (n+1) X 2 binary arrays obeying the rule of the name (`QVStrip.cnt`, a
Fintype.card of a subtype of `Fin (n+1) → Fin 2 → Fin 2`).  The general lemma `QVStrip.strip_sound` (proved once)
turns the kernel check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself. -/

/-- the number of (n+1) X 2 binary arrays with no 2 X 2 subblock determinant equal to any horizontal or vertical neighbour 2 X 2 subblock determinant -/
noncomputable abbrev a (n : ℕ) : ℕ := cnt detF 2 n

def C : Cert where
  M := mkM (2 ^ 2) (Qc detF 2) (Pc detF 2)
  v := v0 (2 ^ 2) (Qc detF 2)
  u := uL (2 ^ 2)
  n0 := 1
  early := [4]
  e := 0
  ann := [0, 2, 3, 2, 1]

def claims : List Claim := [⟨[1, -1, -2, -3, -2], 6⟩]
def data : List Int := [16, 34, 92, 218, 540, 1320, 3238, 7934, 19450, 47672, 116850, 286412, 702028, 1720746, 4217738, 10338138, 25339908, 62110890, 152240596, 373158376, 914652054, 2241912374, 5495172802, 13469270464, 33014657298, 80922541380]

/-- the kernel check (certificate, every claim, every listed term) -/
theorem chk : C.check 27 claims 1 data = true := by decide +kernel

theorem sound : (∀ cl, cl ∈ claims → cl.ρ.length ≤ cl.start → ∀ n, cl.start ≤ n →
      resid cl.ρ (fun n => (cnt detF 2 n : ℤ)) n = 0) ∧
    (∀ i, i < data.length → (cnt detF 2 (1 + i) : ℤ) = nth data i) :=
  strip_sound detF 2 C 27 claims 1 data rfl rfl rfl rfl (Nat.le_refl 1) chk

/-- every listed OEIS term: a(1), a(2), ... -/
theorem data_match : ∀ i, i < data.length → (a (1 + i) : ℤ) = nth data i := sound.2

/-- OEIS A185459 formula (verbatim): `Empirical: a(n) = a(n-1) + 2*a(n-2) + 3*a(n-3) + 2*a(n-4) for n>5.` -- here proved for every n >= 6 -/
theorem formula_1 : ∀ n : ℕ, 6 ≤ n → (a n : ℤ) = 1 * (a (n - 1) : ℤ) + 2 * (a (n - 2) : ℤ) + 3 * (a (n - 3) : ℤ) + 2 * (a (n - 4) : ℤ) := by
  intro n hn
  have h := sound.1 ⟨[1, -1, -2, -3, -2], 6⟩ (by simp [claims]) (by decide) n hn
  simp only [resid, lsum_cons, lsum_nil, Nat.zero_add, Nat.reduceAdd, Nat.sub_zero, Int.one_mul, Int.add_zero] at h
  try simp only [a]
  omega

#print axioms data_match
#print axioms formula_1

end QVStrip.A185459
