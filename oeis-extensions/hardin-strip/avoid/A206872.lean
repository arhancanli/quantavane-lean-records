import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A206872
open QVOEIS QVStrip

/-! OEIS A206872. Name: Number of 3 X n 0..1 arrays avoiding 0 0 0 horizontally and 1 0 1 vertically. Offset 1. Data terms listed: 21 (the 20 from n = 2 on are checked here).

`a n` below is DEFINED as the number of 3 X n (3 rows, n columns) binary arrays obeying the rule of the name
(`Avoid3.cntT`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of 3 X n (3 rows, n columns) 0..1 arrays avoiding 0 0 0 horizontally and 1 0 1 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntT [(0, 0, 0)] [(1, 0, 1)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(1, 0, 1)] 3) (Avoid3.Pa [(0, 0, 0)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(1, 0, 1)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 7]
  e := 0
  ann := [4, -2, 5, -31, 1, -13, 27, 7, 3]

def claims : List Claim := [⟨[1, -3, -7, -27, 13, -1, 31, -5, 2, -4], 11⟩]
def data : List Int := [49, 211, 1153, 6139, 31529, 165783, 867545, 4529439, 23698777, 123917699, 647878921, 3387923179, 17715041713, 92629806615, 484357042545, 2532662234303, 13243089222385, 69247131747475, 362087861614577, 1893329530949883]

/-- the kernel check (certificate, every claim, every listed term from n = 2) -/
theorem chk : C.check 24 claims 2 data = true := by decide +kernel

theorem sound : (∀ cl, cl ∈ claims → cl.ρ.length + 1 ≤ cl.start → ∀ n, cl.start ≤ n →
      resid cl.ρ (fun n => (Avoid3.cntT [(0, 0, 0)] [(1, 0, 1)] 3 n : ℤ)) n = 0) ∧
    (∀ i, i < data.length → (Avoid3.cntT [(0, 0, 0)] [(1, 0, 1)] 3 (2 + i) : ℤ) = nth data i) :=
  Avoid3.avoid_sound (fun n => Avoid3.cntT [(0, 0, 0)] [(1, 0, 1)] 3 n) C 24 claims 2 data (fun n hn => by rw [Avoid3.cntT_eq]; exact Avoid3.cntA_eq_cert [(1, 0, 1)] [(0, 0, 0)] 3 C rfl rfl rfl rfl n hn) (Nat.le_refl 2) chk

/-- every listed OEIS term from n = 2 on: a(2), a(3), ... -/
theorem data_match : ∀ i, i < data.length → (a (2 + i) : ℤ) = nth data i := sound.2

/-- OEIS A206872 formula (verbatim): `Empirical: a(n) = 3*a(n-1) + 7*a(n-2) + 27*a(n-3) - 13*a(n-4) + a(n-5) - 31*a(n-6) + 5*a(n-7) - 2*a(n-8) + 4*a(n-9).` -- here proved for every n >= 11 (OEIS range starts earlier; earlier n not claimed) -/
theorem formula_1 : ∀ n : ℕ, 11 ≤ n → (a n : ℤ) = 3 * (a (n - 1) : ℤ) + 7 * (a (n - 2) : ℤ) + 27 * (a (n - 3) : ℤ) - 13 * (a (n - 4) : ℤ) + 1 * (a (n - 5) : ℤ) - 31 * (a (n - 6) : ℤ) + 5 * (a (n - 7) : ℤ) - 2 * (a (n - 8) : ℤ) + 4 * (a (n - 9) : ℤ) := by
  intro n hn
  have h := sound.1 ⟨[1, -3, -7, -27, 13, -1, 31, -5, 2, -4], 11⟩ (by simp [claims]) (by decide) n hn
  simp only [resid, lsum_cons, lsum_nil, Nat.zero_add, Nat.reduceAdd, Nat.sub_zero, Int.one_mul, Int.add_zero] at h
  try simp only [a]
  omega

#print axioms data_match
#print axioms formula_1

end QVStrip.AV.A206872
