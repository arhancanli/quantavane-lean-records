import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207443
open QVOEIS QVStrip

/-! OEIS A207443. Name: Number of 3Xn 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 1 0 0 vertically. Offset 1. Data terms listed: 25 (the 24 from n = 2 on are checked here).

`a n` below is DEFINED as the number of 3 X n (3 rows, n columns) binary arrays obeying the rule of the name
(`Avoid3.cntT`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of 3 X n (3 rows, n columns) 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 1 0 0 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntT [(0, 0, 1), (0, 1, 0)] [(0, 0, 1), (1, 0, 0)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (1, 0, 0)] 3) (Avoid3.Pa [(0, 0, 1), (0, 1, 0)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 1), (1, 0, 0)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [2, 0, 5, -11, -16, -27, 32, 43, 76, -52, -54, -92, 52, 12, 80, -48, 19, -35, 16, -5, 4]

def claims : List Claim := [⟨[1, -4, 5, -16, 35, -19, 48, -80, -12, -52, 92, 54, 52, -76, -43, -32, 27, 16, 11, -5, 0, -2], 23⟩]
def data : List Int := [36, 108, 323, 1058, 3223, 9515, 28426, 84486, 249106, 734637, 2166526, 6380211, 18782449, 55296998, 162765970, 479038288, 1409873905, 4149367138, 12211531035, 35938252497, 105765419940, 311263342522, 916033572652, 2695845174863]

/-- the kernel check (certificate, every claim, every listed term from n = 2) -/
theorem chk : C.check 46 claims 2 data = true := by decide +kernel

theorem sound : (∀ cl, cl ∈ claims → cl.ρ.length + 1 ≤ cl.start → ∀ n, cl.start ≤ n →
      resid cl.ρ (fun n => (Avoid3.cntT [(0, 0, 1), (0, 1, 0)] [(0, 0, 1), (1, 0, 0)] 3 n : ℤ)) n = 0) ∧
    (∀ i, i < data.length → (Avoid3.cntT [(0, 0, 1), (0, 1, 0)] [(0, 0, 1), (1, 0, 0)] 3 (2 + i) : ℤ) = nth data i) :=
  Avoid3.avoid_sound (fun n => Avoid3.cntT [(0, 0, 1), (0, 1, 0)] [(0, 0, 1), (1, 0, 0)] 3 n) C 46 claims 2 data (fun n hn => by rw [Avoid3.cntT_eq]; exact Avoid3.cntA_eq_cert [(0, 0, 1), (1, 0, 0)] [(0, 0, 1), (0, 1, 0)] 3 C rfl rfl rfl rfl n hn) (Nat.le_refl 2) chk

/-- every listed OEIS term from n = 2 on: a(2), a(3), ... -/
theorem data_match : ∀ i, i < data.length → (a (2 + i) : ℤ) = nth data i := sound.2

/-- OEIS A207443 formula (verbatim): `Empirical: a(n) = 4*a(n-1) -5*a(n-2) +16*a(n-3) -35*a(n-4) +19*a(n-5) -48*a(n-6) +80*a(n-7) +12*a(n-8) +52*a(n-9) -92*a(n-10) -54*a(n-11) -52*a(n-12) +76*a(n-13) +43*a(n-14) +32*a(n-15) -27*a(n-16) -16*a(n-17) -11*a(n-18) +5*a(n-19) +2*a(n-21)` -- here proved for every n >= 23 (OEIS range starts earlier; earlier n not claimed) -/
theorem formula_1 : ∀ n : ℕ, 23 ≤ n → (a n : ℤ) = 4 * (a (n - 1) : ℤ) - 5 * (a (n - 2) : ℤ) + 16 * (a (n - 3) : ℤ) - 35 * (a (n - 4) : ℤ) + 19 * (a (n - 5) : ℤ) - 48 * (a (n - 6) : ℤ) + 80 * (a (n - 7) : ℤ) + 12 * (a (n - 8) : ℤ) + 52 * (a (n - 9) : ℤ) - 92 * (a (n - 10) : ℤ) - 54 * (a (n - 11) : ℤ) - 52 * (a (n - 12) : ℤ) + 76 * (a (n - 13) : ℤ) + 43 * (a (n - 14) : ℤ) + 32 * (a (n - 15) : ℤ) - 27 * (a (n - 16) : ℤ) - 16 * (a (n - 17) : ℤ) - 11 * (a (n - 18) : ℤ) + 5 * (a (n - 19) : ℤ) + 2 * (a (n - 21) : ℤ) := by
  intro n hn
  have h := sound.1 ⟨[1, -4, 5, -16, 35, -19, 48, -80, -12, -52, 92, 54, 52, -76, -43, -32, 27, 16, 11, -5, 0, -2], 23⟩ (by simp [claims]) (by decide) n hn
  simp only [resid, lsum_cons, lsum_nil, Nat.zero_add, Nat.reduceAdd, Nat.sub_zero, Int.one_mul, Int.add_zero] at h
  try simp only [a]
  omega

#print axioms data_match
#print axioms formula_1

end QVStrip.AV.A207443
