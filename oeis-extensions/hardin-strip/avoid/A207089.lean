import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207089
open QVOEIS QVStrip

/-! OEIS A207089. Name: Number of 3 X n 0..1 arrays avoiding 0 0 0 horizontally and 0 0 1 vertically. Offset 1. Data terms listed: 20 (the 19 from n = 2 on are checked here).

`a n` below is DEFINED as the number of 3 X n (3 rows, n columns) binary arrays obeying the rule of the name
(`Avoid3.cntT`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of 3 X n (3 rows, n columns) 0..1 arrays avoiding 0 0 0 horizontally and 0 0 1 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntT [(0, 0, 0)] [(0, 0, 1)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 1)] 3) (Avoid3.Pa [(0, 0, 0)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 1)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 7]
  e := 0
  ann := [64, -32, -8, -111, 6, 29, 48, 11, 2]

def claims : List Claim := [⟨[1, -2, -11, -48, -29, -6, 111, 8, 32, -64], 11⟩]
def data : List Int := [49, 241, 1393, 7915, 44065, 248525, 1398065, 7855615, 44186849, 248469913, 1397116033, 7856468163, 44178243889, 248421665301, 1396925252001, 7855169243255, 44171085215953, 248382373987585, 1396700728871121]

/-- the kernel check (certificate, every claim, every listed term from n = 2) -/
theorem chk : C.check 23 claims 2 data = true := by decide +kernel

theorem sound : (∀ cl, cl ∈ claims → cl.ρ.length + 1 ≤ cl.start → ∀ n, cl.start ≤ n →
      resid cl.ρ (fun n => (Avoid3.cntT [(0, 0, 0)] [(0, 0, 1)] 3 n : ℤ)) n = 0) ∧
    (∀ i, i < data.length → (Avoid3.cntT [(0, 0, 0)] [(0, 0, 1)] 3 (2 + i) : ℤ) = nth data i) :=
  Avoid3.avoid_sound (fun n => Avoid3.cntT [(0, 0, 0)] [(0, 0, 1)] 3 n) C 23 claims 2 data (fun n hn => by rw [Avoid3.cntT_eq]; exact Avoid3.cntA_eq_cert [(0, 0, 1)] [(0, 0, 0)] 3 C rfl rfl rfl rfl n hn) (Nat.le_refl 2) chk

/-- every listed OEIS term from n = 2 on: a(2), a(3), ... -/
theorem data_match : ∀ i, i < data.length → (a (2 + i) : ℤ) = nth data i := sound.2

/-- OEIS A207089 formula (verbatim): `Empirical: a(n) = 2*a(n-1) + 11*a(n-2) + 48*a(n-3) + 29*a(n-4) + 6*a(n-5) - 111*a(n-6) - 8*a(n-7) - 32*a(n-8) + 64*a(n-9).` -- here proved for every n >= 11 (OEIS range starts earlier; earlier n not claimed) -/
theorem formula_1 : ∀ n : ℕ, 11 ≤ n → (a n : ℤ) = 2 * (a (n - 1) : ℤ) + 11 * (a (n - 2) : ℤ) + 48 * (a (n - 3) : ℤ) + 29 * (a (n - 4) : ℤ) + 6 * (a (n - 5) : ℤ) - 111 * (a (n - 6) : ℤ) - 8 * (a (n - 7) : ℤ) - 32 * (a (n - 8) : ℤ) + 64 * (a (n - 9) : ℤ) := by
  intro n hn
  have h := sound.1 ⟨[1, -2, -11, -48, -29, -6, 111, 8, 32, -64], 11⟩ (by simp [claims]) (by decide) n hn
  simp only [resid, lsum_cons, lsum_nil, Nat.zero_add, Nat.reduceAdd, Nat.sub_zero, Int.one_mul, Int.add_zero] at h
  try simp only [a]
  omega

#print axioms data_match
#print axioms formula_1

end QVStrip.AV.A207089
