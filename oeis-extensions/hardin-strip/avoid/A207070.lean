import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207070
open QVOEIS QVStrip

/-! OEIS A207070. Name: Number of 3Xn 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 1 0 1 vertically. Offset 1. Data terms listed: 26 (the 25 from n = 2 on are checked here).

`a n` below is DEFINED as the number of 3 X n (3 rows, n columns) binary arrays obeying the rule of the name
(`Avoid3.cntT`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of 3 X n (3 rows, n columns) 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 1 0 1 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntT [(0, 0, 1), (0, 1, 0)] [(0, 0, 1), (1, 0, 1)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (1, 0, 1)] 3) (Avoid3.Pa [(0, 0, 1), (0, 1, 0)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (1, 0, 1)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [-16, 0, 24, 80, -4, -56, -228, 36, 39, 323, -64, 46, -305, 117, -119, 192, -89, 64, -56, 21, -9, 5]

def claims : List Claim := [⟨[1, -5, 9, -21, 56, -64, 89, -192, 119, -117, 305, -46, 64, -323, -39, -36, 228, 56, 4, -80, -24, 0, 16], 24⟩]
def data : List Int := [36, 102, 288, 896, 2499, 6634, 17848, 47192, 122200, 315315, 809784, 2063670, 5238225, 13261490, 33465000, 84237826, 211676500, 531027000, 1330245423, 3328592562, 8320844952, 20782671568, 51871277456, 129387019195, 322571437760]

/-- the kernel check (certificate, every claim, every listed term from n = 2) -/
theorem chk : C.check 48 claims 2 data = true := by decide +kernel

theorem sound : (∀ cl, cl ∈ claims → cl.ρ.length + 1 ≤ cl.start → ∀ n, cl.start ≤ n →
      resid cl.ρ (fun n => (Avoid3.cntT [(0, 0, 1), (0, 1, 0)] [(0, 0, 1), (1, 0, 1)] 3 n : ℤ)) n = 0) ∧
    (∀ i, i < data.length → (Avoid3.cntT [(0, 0, 1), (0, 1, 0)] [(0, 0, 1), (1, 0, 1)] 3 (2 + i) : ℤ) = nth data i) :=
  Avoid3.avoid_sound (fun n => Avoid3.cntT [(0, 0, 1), (0, 1, 0)] [(0, 0, 1), (1, 0, 1)] 3 n) C 48 claims 2 data (fun n hn => by rw [Avoid3.cntT_eq]; exact Avoid3.cntA_eq_cert [(0, 0, 1), (1, 0, 1)] [(0, 0, 1), (0, 1, 0)] 3 C rfl rfl rfl rfl n hn) (Nat.le_refl 2) chk

/-- every listed OEIS term from n = 2 on: a(2), a(3), ... -/
theorem data_match : ∀ i, i < data.length → (a (2 + i) : ℤ) = nth data i := sound.2

/-- OEIS A207070 formula (verbatim): `Empirical: a(n) = 5*a(n-1) -9*a(n-2) +21*a(n-3) -56*a(n-4) +64*a(n-5) -89*a(n-6) +192*a(n-7) -119*a(n-8) +117*a(n-9) -305*a(n-10) +46*a(n-11) -64*a(n-12) +323*a(n-13) +39*a(n-14) +36*a(n-15) -228*a(n-16) -56*a(n-17) -4*a(n-18) +80*a(n-19) +24*a(n-20) -16*a(n-22)` -- here proved for every n >= 24 (OEIS range starts earlier; earlier n not claimed) -/
theorem formula_1 : ∀ n : ℕ, 24 ≤ n → (a n : ℤ) = 5 * (a (n - 1) : ℤ) - 9 * (a (n - 2) : ℤ) + 21 * (a (n - 3) : ℤ) - 56 * (a (n - 4) : ℤ) + 64 * (a (n - 5) : ℤ) - 89 * (a (n - 6) : ℤ) + 192 * (a (n - 7) : ℤ) - 119 * (a (n - 8) : ℤ) + 117 * (a (n - 9) : ℤ) - 305 * (a (n - 10) : ℤ) + 46 * (a (n - 11) : ℤ) - 64 * (a (n - 12) : ℤ) + 323 * (a (n - 13) : ℤ) + 39 * (a (n - 14) : ℤ) + 36 * (a (n - 15) : ℤ) - 228 * (a (n - 16) : ℤ) - 56 * (a (n - 17) : ℤ) - 4 * (a (n - 18) : ℤ) + 80 * (a (n - 19) : ℤ) + 24 * (a (n - 20) : ℤ) - 16 * (a (n - 22) : ℤ) := by
  intro n hn
  have h := sound.1 ⟨[1, -5, 9, -21, 56, -64, 89, -192, 119, -117, 305, -46, 64, -323, -39, -36, 228, 56, 4, -80, -24, 0, 16], 24⟩ (by simp [claims]) (by decide) n hn
  simp only [resid, lsum_cons, lsum_nil, Nat.zero_add, Nat.reduceAdd, Nat.sub_zero, Int.one_mul, Int.add_zero] at h
  try simp only [a]
  omega

#print axioms data_match
#print axioms formula_1

end QVStrip.AV.A207070
