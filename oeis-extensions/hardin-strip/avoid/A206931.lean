import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A206931
open QVOEIS QVStrip

/-! OEIS A206931. Name: Number of n X 3 0..1 arrays avoiding 0 0 0 horizontally and 0 1 1 vertically. Offset 1. Data terms listed: 24 (the 23 from n = 2 on are checked here).

`a n` below is DEFINED as the number of n X 3 (n rows, 3 columns) binary arrays obeying the rule of the name
(`Avoid3.cntA`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of n X 3 (n rows, 3 columns) 0..1 arrays avoiding 0 0 0 horizontally and 0 1 1 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntA [(0, 0, 0)] [(0, 1, 1)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 0)] 3) (Avoid3.Pa [(0, 1, 1)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 0)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 7]
  e := 0
  ann := [1, 0, -9, 0, 18, -6, -9, 6]

def claims : List Claim := [⟨[1, -6, 9, 6, -18, 0, 9, 0, -1], 10⟩]
def data : List Int := [49, 211, 811, 2791, 9055, 28081, 84403, 247705, 713857, 2027929, 5695201, 15845455, 43747201, 120004363, 327401947, 889103743, 2404885423, 6482464537, 17421401395, 46696588561, 124877198881, 333267920209, 887801858209]

/-- the kernel check (certificate, every claim, every listed term from n = 2) -/
theorem chk : C.check 27 claims 2 data = true := by decide +kernel

theorem sound : (∀ cl, cl ∈ claims → cl.ρ.length + 1 ≤ cl.start → ∀ n, cl.start ≤ n →
      resid cl.ρ (fun n => (Avoid3.cntA [(0, 0, 0)] [(0, 1, 1)] 3 n : ℤ)) n = 0) ∧
    (∀ i, i < data.length → (Avoid3.cntA [(0, 0, 0)] [(0, 1, 1)] 3 (2 + i) : ℤ) = nth data i) :=
  Avoid3.avoid_sound (fun n => Avoid3.cntA [(0, 0, 0)] [(0, 1, 1)] 3 n) C 27 claims 2 data (fun n hn => Avoid3.cntA_eq_cert [(0, 0, 0)] [(0, 1, 1)] 3 C rfl rfl rfl rfl n hn) (Nat.le_refl 2) chk

/-- every listed OEIS term from n = 2 on: a(2), a(3), ... -/
theorem data_match : ∀ i, i < data.length → (a (2 + i) : ℤ) = nth data i := sound.2

/-- OEIS A206931 formula (verbatim): `Empirical: a(n) = 6*a(n-1) - 9*a(n-2) - 6*a(n-3) + 18*a(n-4) - 9*a(n-6) + a(n-8).` -- here proved for every n >= 10 (OEIS range starts earlier; earlier n not claimed) -/
theorem formula_1 : ∀ n : ℕ, 10 ≤ n → (a n : ℤ) = 6 * (a (n - 1) : ℤ) - 9 * (a (n - 2) : ℤ) - 6 * (a (n - 3) : ℤ) + 18 * (a (n - 4) : ℤ) - 9 * (a (n - 6) : ℤ) + 1 * (a (n - 8) : ℤ) := by
  intro n hn
  have h := sound.1 ⟨[1, -6, 9, 6, -18, 0, 9, 0, -1], 10⟩ (by simp [claims]) (by decide) n hn
  simp only [resid, lsum_cons, lsum_nil, Nat.zero_add, Nat.reduceAdd, Nat.sub_zero, Int.one_mul, Int.add_zero] at h
  try simp only [a]
  omega

#print axioms data_match
#print axioms formula_1

end QVStrip.AV.A206931
