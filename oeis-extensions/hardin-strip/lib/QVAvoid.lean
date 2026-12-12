import QVStrip

/-!
# QVAvoid: binary arrays avoiding 3-letter patterns horizontally and vertically (D3 step 53, 12 Dec 2026)

Hardin's family "Number of n X k 0..1 arrays avoiding <patterns H> horizontally and <patterns V> vertically" and its
transpose "Number of k X n 0..1 arrays avoiding ..." (469 OEIS entries carry an Empirical recurrence / g.f.).
Proved once, for every pattern lists `H`, `V` of 3-letter patterns and every width `k`:

* `avoid_iff`: for at least two rows, `Avoid H V A` (the rule of the name, stated on the entries of `A`) is the
  word rule of `QVStrip.WValid` on the row codes (`finFunctionFinEquiv`, alphabet `2 ^ k`), with window-2 test `Qa`
  (both rows avoid `H`) and window-3 test `Pa` (no column reads a pattern of `V` downwards).
* `cntT_eq`: the k X n count (k rows, n columns) equals the n X k count with `H` and `V` exchanged (transpose).
* `cntA_eq_cert`, `avoid_sound`: a passing `Cert.check` on the explicit transfer matrix gives every claimed
  recurrence (from the first index whose window has only n >= 2) and every listed term from n = 2 on,
  FOR THE ARRAY COUNT ITSELF.
No `sorry`, no native code.
-/

set_option autoImplicit false

namespace QVStrip.Avoid3
open QVStrip

/-- entry `(i, j)` of a binary array as a natural number, `2` (no letter) outside the array -/
def ent {R k : ℕ} (A : Fin R → Fin k → Fin 2) (i j : ℕ) : ℕ :=
  if h : i < R ∧ j < k then (A ⟨i, h.1⟩ ⟨j, h.2⟩ : ℕ) else 2

/-- "avoiding every pattern of `H` horizontally and every pattern of `V` vertically": the triple `(a, b, c)` is the
    pattern `a b c`, read left to right in a row (horizontally) or top to bottom in a column (vertically) -/
def Avoid (H V : List (ℕ × ℕ × ℕ)) {R k : ℕ} (A : Fin R → Fin k → Fin 2) : Prop :=
  (∀ p ∈ H, ∀ i j, i < R → j + 2 < k →
      ¬ (ent A i j = p.1 ∧ ent A i (j + 1) = p.2.1 ∧ ent A i (j + 2) = p.2.2)) ∧
  (∀ p ∈ V, ∀ i j, i + 2 < R → j < k →
      ¬ (ent A i j = p.1 ∧ ent A (i + 1) j = p.2.1 ∧ ent A (i + 2) j = p.2.2))

/-- digit `j` of a row code, `2` outside the row -/
def bitN (k x j : ℕ) : ℕ := if j < k then x / 2 ^ j % 2 else 2

/-- the row with code `x` avoids every pattern of `H` -/
def rowOK (H : List (ℕ × ℕ × ℕ)) (k x : ℕ) : Bool :=
  decide (∀ p ∈ H, ∀ j, j < k → j + 2 < k →
    ¬ (bitN k x j = p.1 ∧ bitN k x (j + 1) = p.2.1 ∧ bitN k x (j + 2) = p.2.2))

/-- window-2 test on row codes -/
def Qa (H : List (ℕ × ℕ × ℕ)) (k x y : ℕ) : Bool := rowOK H k x && rowOK H k y

/-- window-3 test on row codes: no column of three consecutive rows reads a pattern of `V` -/
def Pa (V : List (ℕ × ℕ × ℕ)) (k x y z : ℕ) : Bool :=
  decide (∀ p ∈ V, ∀ j, j < k → ¬ (bitN k x j = p.1 ∧ bitN k y j = p.2.1 ∧ bitN k z j = p.2.2))

theorem ent_eq {R k : ℕ} (A : Fin R → Fin k → Fin 2) (i j : ℕ) (hi : i < R) :
    ent A i j = bitN k (finFunctionFinEquiv (A ⟨i, hi⟩)).val j := by
  unfold ent bitN
  by_cases hj : j < k
  · rw [dif_pos ⟨hi, hj⟩, if_pos hj, QVStrip.bit_of_row (A ⟨i, hi⟩) ⟨j, hj⟩]
  · rw [dif_neg (fun h => hj h.2), if_neg hj]

theorem avoid_iff (H V : List (ℕ × ℕ × ℕ)) {R k : ℕ} (A : Fin R → Fin k → Fin 2) (hR : 2 ≤ R) :
    Avoid H V A ↔ WValid (2 ^ k) (Qa H k) (Pa V k) (fun i => finFunctionFinEquiv (A i)) := by
  unfold Avoid WValid Qa Pa rowOK
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ⟨fun p hp j _ hj hm => ?_, fun p hp j _ hj hm => ?_⟩, fun i hi p hp j hj hm => ?_⟩
    · apply h1 p hp i j (by omega) hj
      rw [ent_eq A i j (by omega), ent_eq A i (j + 1) (by omega), ent_eq A i (j + 2) (by omega)]
      exact hm
    · apply h1 p hp (i + 1) j hi hj
      rw [ent_eq A (i + 1) j hi, ent_eq A (i + 1) (j + 1) hi, ent_eq A (i + 1) (j + 2) hi]
      exact hm
    · apply h2 p hp i j (by omega) hj
      rw [ent_eq A i j (by omega), ent_eq A (i + 1) j (by omega), ent_eq A (i + 2) j (by omega)]
      exact hm
  · rintro ⟨h1, h2⟩
    refine ⟨fun p hp i j hi hj hm => ?_, fun p hp i j hi hj hm => ?_⟩
    · rcases Nat.lt_or_ge (i + 1) R with h | h
      · apply (h1 i h).1 p hp j (by omega) hj
        rw [ent_eq A i j (by omega), ent_eq A i (j + 1) (by omega), ent_eq A i (j + 2) (by omega)] at hm
        exact hm
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        apply (h1 i' hi).2 p hp j (by omega) hj
        rw [ent_eq A (i' + 1) j hi, ent_eq A (i' + 1) (j + 1) hi, ent_eq A (i' + 1) (j + 2) hi] at hm
        exact hm
    · apply h2 i (by omega) p hp j hj
      rw [ent_eq A i j (by omega), ent_eq A (i + 1) j (by omega), ent_eq A (i + 2) j hi] at hm
      exact hm

/-- the transpose -/
def tr {R k : ℕ} (A : Fin R → Fin k → Fin 2) : Fin k → Fin R → Fin 2 := fun b a => A a b

theorem ent_tr {R k : ℕ} (A : Fin R → Fin k → Fin 2) (i j : ℕ) : ent (tr A) j i = ent A i j := by
  unfold ent tr
  by_cases h : i < R ∧ j < k
  · rw [dif_pos ⟨h.2, h.1⟩, dif_pos h]
  · rw [dif_neg (fun h' => h ⟨h'.2, h'.1⟩), dif_neg h]

theorem avoid_tr (H V : List (ℕ × ℕ × ℕ)) {R k : ℕ} (A : Fin R → Fin k → Fin 2) :
    Avoid H V (tr A) ↔ Avoid V H A := by
  unfold Avoid
  simp only [ent_tr]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun p hp i j hi hj => h2 p hp j i hj hi, fun p hp i j hi hj => h1 p hp j i hj hi⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun p hp i j hi hj => h2 p hp j i hj hi, fun p hp i j hi hj => h1 p hp j i hj hi⟩

open Classical in
/-- the number of n X k binary arrays (n rows, k columns) avoiding `H` horizontally and `V` vertically -/
noncomputable def cntA (H V : List (ℕ × ℕ × ℕ)) (k n : ℕ) : ℕ :=
  Fintype.card {A : Fin n → Fin k → Fin 2 // Avoid H V A}

open Classical in
/-- the number of k X n binary arrays (k rows, n columns) avoiding `H` horizontally and `V` vertically -/
noncomputable def cntT (H V : List (ℕ × ℕ × ℕ)) (k n : ℕ) : ℕ :=
  Fintype.card {A : Fin k → Fin n → Fin 2 // Avoid H V A}

open Classical in
theorem cntT_eq (H V : List (ℕ × ℕ × ℕ)) (k n : ℕ) : cntT H V k n = cntA V H k n := by
  unfold cntT cntA
  exact Fintype.card_congr (Equiv.subtypeEquiv
    { toFun := fun B a b => B b a, invFun := fun A b a => A a b,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    (fun B => avoid_tr H V (fun a b => B b a)))

open Classical in
theorem cntA_eq_dot (H V : List (ℕ × ℕ × ℕ)) (k m : ℕ) :
    (cntA H V k (m + 1 + 1) : ℤ) =
      QVOEIS.dot (uL (2 ^ k)) (QVOEIS.pw (mkM (2 ^ k) (Qa H k) (Pa V k)) m (v0 (2 ^ k) (Qa H k))) := by
  rw [← card_eq_dot]
  unfold cntA
  congr 1
  first
  | exact Fintype.card_congr
      (Equiv.subtypeEquiv (Equiv.piCongrRight fun _ => finFunctionFinEquiv) (fun A => avoid_iff H V A (by omega)))
  | exact Fintype.card_congr
      (Equiv.subtypeEquiv (Equiv.arrowCongr (Equiv.refl _) finFunctionFinEquiv) (fun A => avoid_iff H V A (by omega)))

/-- any certificate built on the explicit matrix computes the n X k count from n = 2 on -/
theorem cntA_eq_cert (H V : List (ℕ × ℕ × ℕ)) (k : ℕ) (C : QVOEIS.Cert)
    (hM : C.M = mkM (2 ^ k) (Qa H k) (Pa V k)) (hv : C.v = v0 (2 ^ k) (Qa H k)) (hu : C.u = uL (2 ^ k))
    (hn0 : C.n0 = 2) (n : ℕ) (hn : 2 ≤ n) : (cntA H V k n : ℤ) = C.a n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by omega⟩
  unfold QVOEIS.Cert.a
  rw [hn0, if_neg (by omega), show m + 1 + 1 - 2 = m by omega, hM, hv, hu]
  exact cntA_eq_dot H V k m

/-- a passing check gives every claimed relation (claims whose window stays in n >= 2) and every listed term from
    `off >= 2` on, for any count `c` that agrees with the certificate from n = 2 on -/
theorem avoid_sound (c : ℕ → ℕ) (C : QVOEIS.Cert) (K : ℕ) (claims : List QVOEIS.Claim) (off : ℕ) (data : List ℤ)
    (hc : ∀ n, 2 ≤ n → (c n : ℤ) = C.a n) (hoff : 2 ≤ off) (h : C.check K claims off data = true) :
    (∀ cl, cl ∈ claims → cl.ρ.length + 1 ≤ cl.start → ∀ n, cl.start ≤ n →
        QVOEIS.resid cl.ρ (fun n => (c n : ℤ)) n = 0) ∧
    (∀ i, i < data.length → (c (off + i) : ℤ) = QVOEIS.nth data i) := by
  obtain ⟨hcl, hdata⟩ := QVOEIS.Cert.sound C K claims off data h
  refine ⟨fun cl hmem hlen n hn => ?_, fun i hi => ?_⟩
  · have hr : QVOEIS.resid cl.ρ (fun n => (c n : ℤ)) n = QVOEIS.resid cl.ρ C.a n := by
      unfold QVOEIS.resid
      apply QVOEIS.lsum_congr
      intro j hj
      exact hc (n - j) (by omega)
    rw [hr]
    exact hcl cl hmem n hn
  · rw [hc (off + i) (by omega)]
    exact hdata i hi

end QVStrip.Avoid3
