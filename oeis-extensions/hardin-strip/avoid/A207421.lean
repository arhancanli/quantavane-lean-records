import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207421
open QVOEIS QVStrip

/-! OEIS A207421. Name: Number of nX3 0..1 arrays avoiding 0 0 0 and 0 1 0 horizontally and 0 0 1 and 0 1 0 vertically. Offset 1. Data terms listed: 25 (the 24 from n = 2 on are checked here).

`a n` below is DEFINED as the number of n X 3 (n rows, 3 columns) binary arrays obeying the rule of the name
(`Avoid3.cntA`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of n X 3 (n rows, 3 columns) 0..1 arrays avoiding 0 0 0 and 0 1 0 horizontally and 0 0 1 and 0 1 0 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntA [(0, 0, 0), (0, 1, 0)] [(0, 0, 1), (0, 1, 0)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 0), (0, 1, 0)] 3) (Avoid3.Pa [(0, 0, 1), (0, 1, 0)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 0), (0, 1, 0)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [-1, -1, -2, -7, 4, 20, 35, 14, -42, -76, -34, 28, 56, 50, -29, 3, -30, 13, -4, 4]

def claims : List Claim := [⟨[1, -4, 4, -13, 30, -3, 29, -50, -56, -28, 34, 76, 42, -14, -35, -20, -4, 7, 2, 1, 1], 22⟩]
def data : List Int := [36, 114, 351, 1162, 3633, 11067, 33994, 103972, 315900, 959469, 2913192, 8833205, 26769585, 81116398, 245729000, 744251550, 2253989395, 6825832650, 20669704173, 62589261963, 189520870122, 573861525576, 1737611142984, 5261327251049]

/-- the kernel check (certificate, every claim, every listed term from n = 2) -/
theorem chk : C.check 44 claims 2 data = true := by decide +kernel

theorem sound : (∀ cl, cl ∈ claims → cl.ρ.length + 1 ≤ cl.start → ∀ n, cl.start ≤ n →
      resid cl.ρ (fun n => (Avoid3.cntA [(0, 0, 0), (0, 1, 0)] [(0, 0, 1), (0, 1, 0)] 3 n : ℤ)) n = 0) ∧
    (∀ i, i < data.length → (Avoid3.cntA [(0, 0, 0), (0, 1, 0)] [(0, 0, 1), (0, 1, 0)] 3 (2 + i) : ℤ) = nth data i) :=
  Avoid3.avoid_sound (fun n => Avoid3.cntA [(0, 0, 0), (0, 1, 0)] [(0, 0, 1), (0, 1, 0)] 3 n) C 44 claims 2 data (fun n hn => Avoid3.cntA_eq_cert [(0, 0, 0), (0, 1, 0)] [(0, 0, 1), (0, 1, 0)] 3 C rfl rfl rfl rfl n hn) (Nat.le_refl 2) chk

/-- every listed OEIS term from n = 2 on: a(2), a(3), ... -/
theorem data_match : ∀ i, i < data.length → (a (2 + i) : ℤ) = nth data i := sound.2

/-- OEIS A207421 formula (verbatim): `Empirical: a(n) = 4*a(n-1) -4*a(n-2) +13*a(n-3) -30*a(n-4) +3*a(n-5) -29*a(n-6) +50*a(n-7) +56*a(n-8) +28*a(n-9) -34*a(n-10) -76*a(n-11) -42*a(n-12) +14*a(n-13) +35*a(n-14) +20*a(n-15) +4*a(n-16) -7*a(n-17) -2*a(n-18) -a(n-19) -a(n-20)` -- here proved for every n >= 22 (OEIS range starts earlier; earlier n not claimed) -/
theorem formula_1 : ∀ n : ℕ, 22 ≤ n → (a n : ℤ) = 4 * (a (n - 1) : ℤ) - 4 * (a (n - 2) : ℤ) + 13 * (a (n - 3) : ℤ) - 30 * (a (n - 4) : ℤ) + 3 * (a (n - 5) : ℤ) - 29 * (a (n - 6) : ℤ) + 50 * (a (n - 7) : ℤ) + 56 * (a (n - 8) : ℤ) + 28 * (a (n - 9) : ℤ) - 34 * (a (n - 10) : ℤ) - 76 * (a (n - 11) : ℤ) - 42 * (a (n - 12) : ℤ) + 14 * (a (n - 13) : ℤ) + 35 * (a (n - 14) : ℤ) + 20 * (a (n - 15) : ℤ) + 4 * (a (n - 16) : ℤ) - 7 * (a (n - 17) : ℤ) - 2 * (a (n - 18) : ℤ) - 1 * (a (n - 19) : ℤ) - 1 * (a (n - 20) : ℤ) := by
  intro n hn
  have h := sound.1 ⟨[1, -4, 4, -13, 30, -3, 29, -50, -56, -28, 34, 76, 42, -14, -35, -20, -4, 7, 2, 1, 1], 22⟩ (by simp [claims]) (by decide) n hn
  simp only [resid, lsum_cons, lsum_nil, Nat.zero_add, Nat.reduceAdd, Nat.sub_zero, Int.one_mul, Int.add_zero] at h
  try simp only [a]
  omega

#print axioms data_match
#print axioms formula_1

end QVStrip.AV.A207421
