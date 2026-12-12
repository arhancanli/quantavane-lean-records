import QVLocal
/-!
# QVLocalT: the transposed local-rule count (D3 step 56, 12 Dec 2026)
Many OEIS strip entries are stated as `K X n` arrays (K rows fixed, n columns growing), e.g. "Number of 2Xn 0..1
arrays with every element equal to 1, 2 or 3 king-move adjacent elements". `QVLocal` counts `n X K` arrays.
* `cntT q t2 t3 k n` = the number of `k X n` arrays (k rows, n columns) obeying `LocRule t2 t3`, with `t2`, `t3`
  read in THAT orientation (windows row by row, top-left first).
* `cntT_eq`: `cntT q t2 t3 k n = cntL q (t2 ∘ tr2) (t3 ∘ tr3) k n` (transpose the array, transpose each window).
* `locT_sound`: the `QVLocal.loc_sound` certificate check for the transposed tests gives every claimed recurrence
  and every listed term for the `k X n` count itself.  No `sorry`, no native code.
-/
set_option autoImplicit false

namespace QVLocal

/-- the transpose of a 2 X 2 window `[tl, tr, bl, br]` -/
def tr2 : List ℕ → List ℕ
  | [a, b, c, d] => [a, c, b, d]
  | w => w

/-- the transpose of a 3 X 3 window given row by row -/
def tr3 : List ℕ → List ℕ
  | [x0, x1, x2, x3, x4, x5, x6, x7, x8] => [x0, x3, x6, x1, x4, x7, x2, x5, x8]
  | w => w

/-- the transposed array -/
def trA {q R k : ℕ} (A : Fin R → Fin k → Fin q) : Fin k → Fin R → Fin q := fun j i => A i j

theorem pe_tr {q R k : ℕ} (A : Fin R → Fin k → Fin q) (a b : ℕ) : pe (trA A) a b = pe A b a := by
  match a, b with
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 =>
    show (if h : a < k ∧ b < R then ((trA A ⟨a, h.1⟩ ⟨b, h.2⟩ : Fin q) : ℕ) else q) =
      (if h : b < R ∧ a < k then ((A ⟨b, h.1⟩ ⟨a, h.2⟩ : Fin q) : ℕ) else q)
    by_cases h : a < k ∧ b < R
    · rw [dif_pos h, dif_pos ⟨h.2, h.1⟩]
      rfl
    · rw [dif_neg h, dif_neg (fun h' => h ⟨h'.2, h'.1⟩)]

theorem win3_tr {q R k : ℕ} (A : Fin R → Fin k → Fin q) (i j : ℕ) : win3 (trA A) i j = tr3 (win3 A j i) := by
  unfold win3
  simp only [pe_tr]
  try rfl

theorem win2_tr {q R k : ℕ} (A : Fin R → Fin k → Fin q) (i j : ℕ) : win2 (trA A) i j = tr2 (win2 A j i) := by
  unfold win2
  simp only [pe_tr]
  try rfl

theorem rule_tr (t2 t3 : List ℕ → Bool) {q R k : ℕ} (A : Fin R → Fin k → Fin q) :
    LocRule t2 t3 (trA A) ↔ LocRule (fun w => t2 (tr2 w)) (fun w => t3 (tr3 w)) A := by
  unfold LocRule
  simp only [win2_tr, win3_tr]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i j hi hj => h1 j i hj hi, fun i j hi hj => h2 j i hj hi⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i j hi hj => h1 j i hj hi, fun i j hi hj => h2 j i hj hi⟩

open Classical in
/-- the number of `k X n` arrays (k rows, n columns) over `0..q-1` obeying `LocRule t2 t3` -/
noncomputable def cntT (q : ℕ) (t2 t3 : List ℕ → Bool) (k n : ℕ) : ℕ :=
  Fintype.card {B : Fin k → Fin n → Fin q // LocRule t2 t3 B}

open Classical in
theorem cntT_eq (q : ℕ) (t2 t3 : List ℕ → Bool) (k n : ℕ) :
    cntT q t2 t3 k n = cntL q (fun w => t2 (tr2 w)) (fun w => t3 (tr3 w)) k n := by
  unfold cntT cntL
  exact Fintype.card_congr (Equiv.subtypeEquiv
    { toFun := fun B a b => B b a, invFun := fun A b a => A a b,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    (fun B => rule_tr t2 t3 (fun a b => B b a)))

/-- THE TRANSPOSED TEMPLATE THEOREM: `c (m + n0)` = the number of `k X (m + 2)` arrays obeying the local rule -/
theorem locT_sound (q k : ℕ) (t2 t3 : List ℕ → Bool) (c : ℕ → ℕ) (n0 : ℕ)
    (hc : ∀ m, c (m + n0) = cntT q t2 t3 k (m + 1 + 1))
    (C : QVOEIS.Cert) (K : ℕ) (claims : List QVOEIS.Claim) (off : ℕ) (data : List ℤ)
    (hM : C.M = QVValid.mkMV (q ^ k) (Q2 q k (fun w => t2 (tr2 w))) (P3 q k (fun w => t3 (tr3 w))))
    (hv : C.v = vE (q ^ k) (Q2 q k (fun w => t2 (tr2 w))) (fun x y => P3 q k (fun w => t3 (tr3 w)) x y (q ^ k)))
    (hu : C.u = uS (q ^ k) (Q2 q k (fun w => t2 (tr2 w))) (P3 q k (fun w => t3 (tr3 w)) (q ^ k)))
    (hn0 : C.n0 = n0) (hoff : n0 ≤ off) (h : C.check K claims off data = true) :
    (∀ cl, cl ∈ claims → cl.ρ.length + n0 ≤ cl.start + 1 → ∀ n, cl.start ≤ n →
        QVOEIS.resid cl.ρ (fun n => (c n : ℤ)) n = 0) ∧
    (∀ i, i < data.length → (c (off + i) : ℤ) = QVOEIS.nth data i) :=
  loc_sound q k (fun w => t2 (tr2 w)) (fun w => t3 (tr3 w)) c n0
    (fun m => by rw [hc m]; exact cntT_eq q t2 t3 k (m + 1 + 1)) C K claims off data hM hv hu hn0 hoff h

end QVLocal

#print axioms QVLocal.locT_sound
