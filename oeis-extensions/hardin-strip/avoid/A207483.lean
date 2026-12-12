import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207483
open QVOEIS QVStrip

/-! OEIS A207483. Name: Number of n X 3 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 1 1 and 1 1 0 vertically. Offset 1. Data terms listed: 27 (the 26 from n = 2 on are checked here).

`a n` below is DEFINED as the number of n X 3 (n rows, 3 columns) binary arrays obeying the rule of the name
(`Avoid3.cntA`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of n X 3 (n rows, 3 columns) 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 1 1 and 1 1 0 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntA [(0, 0, 0), (0, 1, 1)] [(0, 1, 1), (1, 1, 0)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 0), (0, 1, 1)] 3) (Avoid3.Pa [(0, 1, 1), (1, 1, 0)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 0), (0, 1, 1)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [0, -6, 13, 25, -47, -16, 48, -10, -13, 7]

def claims : List Claim := [⟨[1, -7, 13, 10, -48, 16, 47, -25, -13, 6], 11⟩]
def data : List Int := [36, 82, 177, 408, 942, 2233, 5348, 12994, 31873, 78920, 196862, 494329, 1248164, 3166802, 8067793, 20626904, 52898478, 136020345, 350558596, 905277122, 2341815073, 6067027656, 15738638142, 40874569785, 106260279044, 276481264786]

/-- the kernel check (certificate, every claim, every listed term from n = 2) -/
theorem chk : C.check 30 claims 2 data = true := by decide +kernel

theorem sound : (∀ cl, cl ∈ claims → cl.ρ.length + 1 ≤ cl.start → ∀ n, cl.start ≤ n →
      resid cl.ρ (fun n => (Avoid3.cntA [(0, 0, 0), (0, 1, 1)] [(0, 1, 1), (1, 1, 0)] 3 n : ℤ)) n = 0) ∧
    (∀ i, i < data.length → (Avoid3.cntA [(0, 0, 0), (0, 1, 1)] [(0, 1, 1), (1, 1, 0)] 3 (2 + i) : ℤ) = nth data i) :=
  Avoid3.avoid_sound (fun n => Avoid3.cntA [(0, 0, 0), (0, 1, 1)] [(0, 1, 1), (1, 1, 0)] 3 n) C 30 claims 2 data (fun n hn => Avoid3.cntA_eq_cert [(0, 0, 0), (0, 1, 1)] [(0, 1, 1), (1, 1, 0)] 3 C rfl rfl rfl rfl n hn) (Nat.le_refl 2) chk

/-- every listed OEIS term from n = 2 on: a(2), a(3), ... -/
theorem data_match : ∀ i, i < data.length → (a (2 + i) : ℤ) = nth data i := sound.2

/-- OEIS A207483 formula (verbatim): `Empirical: a(n) = 7*a(n-1) - 13*a(n-2) - 10*a(n-3) + 48*a(n-4) - 16*a(n-5) - 47*a(n-6) + 25*a(n-7) + 13*a(n-8) - 6*a(n-9) for n>10.` -- here proved for every n >= 11 -/
theorem formula_1 : ∀ n : ℕ, 11 ≤ n → (a n : ℤ) = 7 * (a (n - 1) : ℤ) - 13 * (a (n - 2) : ℤ) - 10 * (a (n - 3) : ℤ) + 48 * (a (n - 4) : ℤ) - 16 * (a (n - 5) : ℤ) - 47 * (a (n - 6) : ℤ) + 25 * (a (n - 7) : ℤ) + 13 * (a (n - 8) : ℤ) - 6 * (a (n - 9) : ℤ) := by
  intro n hn
  have h := sound.1 ⟨[1, -7, 13, 10, -48, 16, 47, -25, -13, 6], 11⟩ (by simp [claims]) (by decide) n hn
  simp only [resid, lsum_cons, lsum_nil, Nat.zero_add, Nat.reduceAdd, Nat.sub_zero, Int.one_mul, Int.add_zero] at h
  try simp only [a]
  omega

#print axioms data_match
#print axioms formula_1

end QVStrip.AV.A207483
