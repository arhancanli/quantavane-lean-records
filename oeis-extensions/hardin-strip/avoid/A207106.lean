import QVAvoid

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVStrip.AV.A207106
open QVOEIS QVStrip

/-! OEIS A207106. Name: Number of n X 3 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 1 1 0 vertically. Offset 1. Data terms listed: 40 (the 39 from n = 2 on are checked here).

`a n` below is DEFINED as the number of n X 3 (n rows, 3 columns) binary arrays obeying the rule of the name
(`Avoid3.cntA`, a Fintype.card of a subtype of arrays; a pattern (x, y, z) is the word x y z read left to right
horizontally, top to bottom vertically). The general lemma `Avoid3.avoid_sound` (proved once) turns the kernel
check `chk` of the explicit transfer-matrix certificate into theorems about `a` itself, for n >= 2. -/

/-- the number of n X 3 (n rows, 3 columns) 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 1 1 0 vertically -/
noncomputable abbrev a (n : ℕ) : ℕ := Avoid3.cntA [(0, 0, 0), (0, 1, 1)] [(0, 0, 1), (1, 1, 0)] 3 n

def C : Cert where
  M := mkM (2 ^ 3) (Avoid3.Qa [(0, 0, 0), (0, 1, 1)] 3) (Avoid3.Pa [(0, 0, 1), (1, 1, 0)] 3)
  v := v0 (2 ^ 3) (Avoid3.Qa [(0, 0, 0), (0, 1, 1)] 3)
  u := uL (2 ^ 3)
  n0 := 2
  early := [1, 6]
  e := 0
  ann := [-1, 4, -6, 4]

def claims : List Claim := []
def data : List Int := [36, 98, 200, 350, 556, 826, 1168, 1590, 2100, 2706, 3416, 4238, 5180, 6250, 7456, 8806, 10308, 11970, 13800, 15806, 17996, 20378, 22960, 25750, 28756, 31986, 35448, 39150, 43100, 47306, 51776, 56518, 61540, 66850, 72456, 78366, 84588, 91130, 98000]

/-- the kernel check (certificate, every claim, every listed term from n = 2) -/
theorem chk : C.check 43 claims 2 data = true := by decide +kernel

theorem sound : (∀ cl, cl ∈ claims → cl.ρ.length + 1 ≤ cl.start → ∀ n, cl.start ≤ n →
      resid cl.ρ (fun n => (Avoid3.cntA [(0, 0, 0), (0, 1, 1)] [(0, 0, 1), (1, 1, 0)] 3 n : ℤ)) n = 0) ∧
    (∀ i, i < data.length → (Avoid3.cntA [(0, 0, 0), (0, 1, 1)] [(0, 0, 1), (1, 1, 0)] 3 (2 + i) : ℤ) = nth data i) :=
  Avoid3.avoid_sound (fun n => Avoid3.cntA [(0, 0, 0), (0, 1, 1)] [(0, 0, 1), (1, 1, 0)] 3 n) C 43 claims 2 data (fun n hn => Avoid3.cntA_eq_cert [(0, 0, 0), (0, 1, 1)] [(0, 0, 1), (1, 1, 0)] 3 C rfl rfl rfl rfl n hn) (Nat.le_refl 2) chk

/-- every listed OEIS term from n = 2 on: a(2), a(3), ... -/
theorem data_match : ∀ i, i < data.length → (a (2 + i) : ℤ) = nth data i := sound.2

#print axioms data_match

end QVStrip.AV.A207106
