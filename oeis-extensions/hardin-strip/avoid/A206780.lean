import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A206780
open QVOEIS QVStrip

/-! OEIS A206780. Name: Number of nX3 0..1 arrays avoiding 0 0 1 horizontally and 0 1 1 vertically. Offset 1. Data terms listed: 23 (the 22 from n = 2 on are checked here).

`a n` below is DEFINED as the number of n X 3 (n rows, 3 columns) binary arrays obeying the rule of the name
(`Avoid3.cntA`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of n X 3 (n rows, 3 columns) 0..1 arrays avoiding 0 0 1 horizontally and 0 1 1 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntA [(0, 0, 1)] [(0, 1, 1)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 1)] 3) (Avoid3.Pa [(0, 1, 1)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 1)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 7]
  e := 0
  ann := [2, -5, -13, 34, 21, -75, 6, 57, -23, -10, 7]

def claims : List Claim := [⟨[1, -7, 10, 23, -57, -6, 75, -21, -34, 13, 5, -2], 13⟩]
def data : List Int := [49, 230, 1020, 4120, 16109, 61003, 227197, 834806, 3041436, 11009856, 39680145, 142545383, 510891025, 1827957230, 6532356532, 23322885552, 83216416445, 296774223739, 1058010185133, 3770863749966, 13437211488900, 47875876583016]

/-- the kernel check (certificate, every claim, every listed term from n = 2) -/
theorem chk : C.check 26 claims 2 data = true := by decide +kernel

theorem sound : (∀ cl, cl ∈ claims → cl.ρ.length + 1 ≤ cl.start → ∀ n, cl.start ≤ n →
      resid cl.ρ (fun n => (Avoid3.cntA [(0, 0, 1)] [(0, 1, 1)] 3 n : ℤ)) n = 0) ∧
    (∀ i, i < data.length → (Avoid3.cntA [(0, 0, 1)] [(0, 1, 1)] 3 (2 + i) : ℤ) = nth data i) :=
  Avoid3.avoid_sound (fun n => Avoid3.cntA [(0, 0, 1)] [(0, 1, 1)] 3 n) C 26 claims 2 data (fun n hn => Avoid3.cntA_eq_cert [(0, 0, 1)] [(0, 1, 1)] 3 C rfl rfl rfl rfl n hn) (Nat.le_refl 2) chk

/-- every listed OEIS term from n = 2 on: a(2), a(3), ... -/
theorem data_match : ∀ i, i < data.length → (a (2 + i) : ℤ) = nth data i := sound.2

/-- OEIS A206780 formula (verbatim): `Empirical: a(n) = 7*a(n-1) -10*a(n-2) -23*a(n-3) +57*a(n-4) +6*a(n-5) -75*a(n-6) +21*a(n-7) +34*a(n-8) -13*a(n-9) -5*a(n-10) +2*a(n-11)` -- here proved for every n >= 13 (OEIS range starts earlier; earlier n not claimed) -/
theorem formula_1 : ∀ n : ℕ, 13 ≤ n → (a n : ℤ) = 7 * (a (n - 1) : ℤ) - 10 * (a (n - 2) : ℤ) - 23 * (a (n - 3) : ℤ) + 57 * (a (n - 4) : ℤ) + 6 * (a (n - 5) : ℤ) - 75 * (a (n - 6) : ℤ) + 21 * (a (n - 7) : ℤ) + 34 * (a (n - 8) : ℤ) - 13 * (a (n - 9) : ℤ) - 5 * (a (n - 10) : ℤ) + 2 * (a (n - 11) : ℤ) := by
  intro n hn
  have h := sound.1 ⟨[1, -7, 10, 23, -57, -6, 75, -21, -34, 13, 5, -2], 13⟩ (by simp [claims]) (by decide) n hn
  simp only [resid, lsum_cons, lsum_nil, Nat.zero_add, Nat.reduceAdd, Nat.sub_zero, Int.one_mul, Int.add_zero] at h
  try simp only [a]
  omega

#print axioms data_match
#print axioms formula_1

end QVStrip.AV.A206780
