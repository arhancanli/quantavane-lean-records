import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A206989
open QVOEIS QVStrip

/-! OEIS A206989. Name: Number of n X 3 0..1 arrays avoiding 0 0 0 horizontally and 1 1 1 vertically. Offset 1. Data terms listed: 22 (the 21 from n = 2 on are checked here).

`a n` below is DEFINED as the number of n X 3 (n rows, 3 columns) binary arrays obeying the rule of the name
(`Avoid3.cntA`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of n X 3 (n rows, 3 columns) 0..1 arrays avoiding 0 0 0 horizontally and 1 1 1 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntA [(0, 0, 0)] [(1, 1, 1)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 0)] 3) (Avoid3.Pa [(1, 1, 1)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 0)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 7]
  e := 0
  ann := [0, 1, -3, 1, -5, 11, 5, 3]

def claims : List Claim := [⟨[1, -3, -5, -11, 5, -1, 3, -1], 10⟩]
def data : List Int := [49, 174, 840, 3858, 17460, 80070, 365784, 1670838, 7636416, 34893438, 159444240, 728589330, 3329288484, 15213221238, 69517022592, 317658800982, 1451545657152, 6632855083422, 30308909178984, 138496917825186, 632863297956804]

/-- the kernel check (certificate, every claim, every listed term from n = 2) -/
theorem chk : C.check 25 claims 2 data = true := by decide +kernel

theorem sound : (∀ cl, cl ∈ claims → cl.ρ.length + 1 ≤ cl.start → ∀ n, cl.start ≤ n →
      resid cl.ρ (fun n => (Avoid3.cntA [(0, 0, 0)] [(1, 1, 1)] 3 n : ℤ)) n = 0) ∧
    (∀ i, i < data.length → (Avoid3.cntA [(0, 0, 0)] [(1, 1, 1)] 3 (2 + i) : ℤ) = nth data i) :=
  Avoid3.avoid_sound (fun n => Avoid3.cntA [(0, 0, 0)] [(1, 1, 1)] 3 n) C 25 claims 2 data (fun n hn => Avoid3.cntA_eq_cert [(0, 0, 0)] [(1, 1, 1)] 3 C rfl rfl rfl rfl n hn) (Nat.le_refl 2) chk

/-- every listed OEIS term from n = 2 on: a(2), a(3), ... -/
theorem data_match : ∀ i, i < data.length → (a (2 + i) : ℤ) = nth data i := sound.2

/-- OEIS A206989 formula (verbatim): `Empirical: a(n) = 3*a(n-1) + 5*a(n-2) + 11*a(n-3) - 5*a(n-4) + a(n-5) - 3*a(n-6) + a(n-7) for n>9.` -- here proved for every n >= 10 -/
theorem formula_1 : ∀ n : ℕ, 10 ≤ n → (a n : ℤ) = 3 * (a (n - 1) : ℤ) + 5 * (a (n - 2) : ℤ) + 11 * (a (n - 3) : ℤ) - 5 * (a (n - 4) : ℤ) + 1 * (a (n - 5) : ℤ) - 3 * (a (n - 6) : ℤ) + 1 * (a (n - 7) : ℤ) := by
  intro n hn
  have h := sound.1 ⟨[1, -3, -5, -11, 5, -1, 3, -1], 10⟩ (by simp [claims]) (by decide) n hn
  simp only [resid, lsum_cons, lsum_nil, Nat.zero_add, Nat.reduceAdd, Nat.sub_zero, Int.one_mul, Int.add_zero] at h
  try simp only [a]
  omega

#print axioms data_match
#print axioms formula_1

end QVStrip.AV.A206989
