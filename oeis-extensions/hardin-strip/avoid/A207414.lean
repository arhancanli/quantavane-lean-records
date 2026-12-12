import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207414
open QVOEIS QVStrip

/-! OEIS A207414. Name: Number of nX3 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 1 1 and 1 0 1 vertically. Offset 1. Data terms listed: 26 (the 25 from n = 2 on are checked here).

`a n` below is DEFINED as the number of n X 3 (n rows, 3 columns) binary arrays obeying the rule of the name
(`Avoid3.cntA`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of n X 3 (n rows, 3 columns) 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 1 1 and 1 0 1 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntA [(0, 0, 1), (0, 1, 0)] [(0, 1, 1), (1, 0, 1)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (0, 1, 0)] 3) (Avoid3.Pa [(0, 1, 1), (1, 0, 1)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (0, 1, 0)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [-3, -3, 4, 17, 9, -7, -35, -13, 7, 33, -1, 7, -21, 7, -4, 4]

def claims : List Claim := [⟨[1, -4, 4, -7, 21, -7, 1, -33, -7, 13, 35, 7, -9, -17, -4, 3, 3], 18⟩]
def data : List Int := [36, 92, 241, 720, 1889, 4719, 12102, 30414, 74588, 182737, 445468, 1075185, 2583413, 6187826, 14753420, 35052328, 83069841, 196345572, 462972905, 1089545883, 2559508250, 6002666694, 14057272936, 32876868289, 76799290072]

/-- the kernel check (certificate, every claim, every listed term from n = 2) -/
theorem chk : C.check 36 claims 2 data = true := by decide +kernel

theorem sound : (∀ cl, cl ∈ claims → cl.ρ.length + 1 ≤ cl.start → ∀ n, cl.start ≤ n →
      resid cl.ρ (fun n => (Avoid3.cntA [(0, 0, 1), (0, 1, 0)] [(0, 1, 1), (1, 0, 1)] 3 n : ℤ)) n = 0) ∧
    (∀ i, i < data.length → (Avoid3.cntA [(0, 0, 1), (0, 1, 0)] [(0, 1, 1), (1, 0, 1)] 3 (2 + i) : ℤ) = nth data i) :=
  Avoid3.avoid_sound (fun n => Avoid3.cntA [(0, 0, 1), (0, 1, 0)] [(0, 1, 1), (1, 0, 1)] 3 n) C 36 claims 2 data (fun n hn => Avoid3.cntA_eq_cert [(0, 0, 1), (0, 1, 0)] [(0, 1, 1), (1, 0, 1)] 3 C rfl rfl rfl rfl n hn) (Nat.le_refl 2) chk

/-- every listed OEIS term from n = 2 on: a(2), a(3), ... -/
theorem data_match : ∀ i, i < data.length → (a (2 + i) : ℤ) = nth data i := sound.2

/-- OEIS A207414 formula (verbatim): `Empirical: a(n) = 4*a(n-1) -4*a(n-2) +7*a(n-3) -21*a(n-4) +7*a(n-5) -a(n-6) +33*a(n-7) +7*a(n-8) -13*a(n-9) -35*a(n-10) -7*a(n-11) +9*a(n-12) +17*a(n-13) +4*a(n-14) -3*a(n-15) -3*a(n-16)` -- here proved for every n >= 18 (OEIS range starts earlier; earlier n not claimed) -/
theorem formula_1 : ∀ n : ℕ, 18 ≤ n → (a n : ℤ) = 4 * (a (n - 1) : ℤ) - 4 * (a (n - 2) : ℤ) + 7 * (a (n - 3) : ℤ) - 21 * (a (n - 4) : ℤ) + 7 * (a (n - 5) : ℤ) - 1 * (a (n - 6) : ℤ) + 33 * (a (n - 7) : ℤ) + 7 * (a (n - 8) : ℤ) - 13 * (a (n - 9) : ℤ) - 35 * (a (n - 10) : ℤ) - 7 * (a (n - 11) : ℤ) + 9 * (a (n - 12) : ℤ) + 17 * (a (n - 13) : ℤ) + 4 * (a (n - 14) : ℤ) - 3 * (a (n - 15) : ℤ) - 3 * (a (n - 16) : ℤ) := by
  intro n hn
  have h := sound.1 ⟨[1, -4, 4, -7, 21, -7, 1, -33, -7, 13, 35, 7, -9, -17, -4, 3, 3], 18⟩ (by simp [claims]) (by decide) n hn
  simp only [resid, lsum_cons, lsum_nil, Nat.zero_add, Nat.reduceAdd, Nat.sub_zero, Int.one_mul, Int.add_zero] at h
  try simp only [a]
  omega

#print axioms data_match
#print axioms formula_1

end QVStrip.AV.A207414
