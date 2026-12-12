import Mathlib
import SCPHF
/-! Row 37, class CA (D3 step 49, 12 Dec 2026): the bridge SCPHF certificate -> covering array, t = 3, q prime.
Construction (Sherwood-Martirosyan-Colbourn; Colbourn-Lanus): certificate symbol s < q^2 is the point (s / q, s % q) of
AG(2, q). For each certificate row r < n, each nonzero y = (y0, y1) (encoded k = y0 q + y1 in 1 .. q^2 - 1) and each
x0 < q, the CA row is  col |-> (x0 + (s/q) y0 + (s%q) y1) mod q  with s = col[r]; plus the q constant rows.
Number of rows N = n (q^3 - q) + q.  The N x K array A[rho][i] = (rows3 q n)[rho] (cols[i]) is a CA(N; 3, K, q):
every three columns (a length-3 sublist [a, b, c] of the column list, i.e. positions i < j < k) and every value triple
(va, vb, vc) < q occur together in some row.  bridge3 proves this from SCPHF.ok 3 q n K cols = true (kernel-checked per
array by the split files) and q prime. -/
open SCPHF
namespace SCPHF

theorem lenL_eq {α : Type} (l : List α) : lenL l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => show lenL l + 1 = _; rw [ih]; rfl

theorem allL_iff {α : Type} (p : α → Bool) (l : List α) : allL p l = true ↔ ∀ x ∈ l, p x = true := by
  induction l with
  | nil => show true = true ↔ _; simp
  | cons a l ih =>
    show (p a && allL p l) = true ↔ _
    rw [Bool.and_eq_true, ih]; simp

theorem allT_sub {α : Type} (f : α → List α → Bool) : ∀ (l : List α), allT f l = true →
    ∀ (a : α) (m : List α), (a :: m).Sublist l → ∃ r, m.Sublist r ∧ f a r = true := by
  intro l
  induction l with
  | nil => intro _ a m hs; exact absurd hs (by simp)
  | cons x l ih =>
    intro h a m hs
    have h' : (f x l && allT f l) = true := h
    rw [Bool.and_eq_true] at h'
    cases hs with
    | cons _ hs => exact ih h'.2 a m hs
    | cons_cons _ hs => exact ⟨l, hs, h'.1⟩

theorem g3_spec (q : Nat) : ∀ (as bs cs : List Nat), g3 q as bs cs = true →
    ∃ r, r < as.length ∧ nc3 q (as.getD r 0) (bs.getD r 0) (cs.getD r 0) = true := by
  intro as
  induction as with
  | nil => intro bs cs h; exact absurd h (by show ¬ (false = true); simp)
  | cons s as ih =>
    intro bs cs h
    cases bs with
    | nil => exact absurd h (by show ¬ (false = true); simp)
    | cons b bs =>
      cases cs with
      | nil => exact absurd h (by show ¬ (false = true); simp)
      | cons c cs =>
        have h' : (nc3 q s b c || g3 q as bs cs) = true := h
        rw [Bool.or_eq_true] at h'
        rcases h' with h0 | h1
        · exact ⟨0, by simp, by simpa using h0⟩
        · obtain ⟨r, hr, hn⟩ := ih bs cs h1
          exact ⟨r + 1, by simpa using hr, by simpa using hn⟩

theorem ok3_spec {q n K : Nat} {cols : List (List Nat)} (h : ok 3 q n K cols = true) :
    cols.length = K ∧ (∀ c ∈ cols, c.length = n ∧ ∀ s ∈ c, s < q ^ 2) ∧
    ∀ a b c, [a, b, c].Sublist cols → ∃ r, r < n ∧ nc3 q (a.getD r 0) (b.getD r 0) (c.getD r 0) = true := by
  have h' : (hdr 3 q n K cols && body 3 q cols) = true := h
  rw [Bool.and_eq_true] at h'
  obtain ⟨hh, hb⟩ := h'
  have hh' : (lenL cols == K && allL (wf 3 q n) cols) = true := hh
  rw [Bool.and_eq_true, beq_iff_eq, lenL_eq, allL_iff] at hh'
  have hw : ∀ c ∈ cols, c.length = n ∧ ∀ s ∈ c, s < q ^ 2 := by
    intro c hc
    have h2 : (lenL c == n && allL (fun s => decide (s < q ^ (3 - 1))) c) = true := hh'.2 c hc
    rw [Bool.and_eq_true, beq_iff_eq, lenL_eq, allL_iff] at h2
    exact ⟨h2.1, fun s hs => by simpa using h2.2 s hs⟩
  have hb' : ((3 == 3 && allT (F3 q) cols) || (3 == 4 && allT (F4 q) cols)) = true := hb
  have hF : allT (F3 q) cols = true := by simpa using hb'
  refine ⟨hh'.1, hw, fun a b c hs => ?_⟩
  obtain ⟨r1, hs1, hf1⟩ := allT_sub (F3 q) cols hF a [b, c] hs
  have hf1' : allT (fun b r2 => allL (fun c => g3 q a b c) r2) r1 = true := hf1
  obtain ⟨r2, hs2, hf2⟩ := allT_sub _ r1 hf1' b [c] hs1
  have hf2' := (allL_iff _ _).1 hf2
  have hc : c ∈ r2 := hs2.subset (by simp)
  obtain ⟨r, hr, hn⟩ := g3_spec q a b c (hf2' c hc)
  have ha : a ∈ cols := hs.subset (by simp)
  exact ⟨r, by rw [← (hw a ha).1]; exact hr, hn⟩

theorem sb_cast (q a b : Nat) (hb : b ≤ a + q) : ((sb q a b : ℕ) : ZMod q) = (a : ZMod q) - b := by
  unfold sb; rw [ZMod.natCast_mod, Nat.cast_sub hb, Nat.cast_add, ZMod.natCast_self, add_zero]

theorem nc3_det (q s1 s2 s3 : Nat) (hq : 0 < q) (h1 : s1 < q ^ 2) (h : nc3 q s1 s2 s3 = true) :
    (((s2 / q : ℕ) : ZMod q) - ((s1 / q : ℕ) : ZMod q)) * (((s3 % q : ℕ) : ZMod q) - ((s1 % q : ℕ) : ZMod q)) -
    (((s3 / q : ℕ) : ZMod q) - ((s1 / q : ℕ) : ZMod q)) * (((s2 % q : ℕ) : ZMod q) - ((s1 % q : ℕ) : ZMod q)) ≠ 0 := by
  have hx1 : s1 / q < q := by rw [Nat.div_lt_iff_lt_mul hq]; simpa [pow_two] using h1
  have hy1 : s1 % q < q := Nat.mod_lt _ hq
  have hne : ¬ (sb q (s2 / q) (s1 / q) * sb q (s3 % q) (s1 % q) % q =
      sb q (s3 / q) (s1 / q) * sb q (s2 % q) (s1 % q) % q) := by
    intro he; have h0 : nc3 q s1 s2 s3 = false := by simp [nc3, he]
    rw [h] at h0; exact absurd h0 (by decide)
  intro hD
  apply hne
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, Nat.cast_mul,
    sb_cast q _ _ (le_trans (le_of_lt hx1) (Nat.le_add_left q _)), sb_cast q _ _ (le_trans (le_of_lt hy1) (Nat.le_add_left q _)),
    sb_cast q _ _ (le_trans (le_of_lt hx1) (Nat.le_add_left q _)), sb_cast q _ _ (le_trans (le_of_lt hy1) (Nat.le_add_left q _))]
  exact sub_eq_zero.mp hD

theorem solve3 {F : Type*} [Field F] (X1 X2 X3 Y1 Y2 Y3 V1 V2 V3 : F)
    (hD : (X2 - X1) * (Y3 - Y1) - (X3 - X1) * (Y2 - Y1) ≠ 0) :
    ∃ x0 y0 y1 : F, x0 + X1 * y0 + Y1 * y1 = V1 ∧ x0 + X2 * y0 + Y2 * y1 = V2 ∧ x0 + X3 * y0 + Y3 * y1 = V3 := by
  have hI : ((X2 - X1) * (Y3 - Y1) - (X3 - X1) * (Y2 - Y1)) * ((X2 - X1) * (Y3 - Y1) - (X3 - X1) * (Y2 - Y1))⁻¹ = 1 :=
    mul_inv_cancel₀ hD
  refine ⟨V1 - X1 * (((X2 - X1) * (Y3 - Y1) - (X3 - X1) * (Y2 - Y1))⁻¹ * ((Y3 - Y1) * (V2 - V1) - (Y2 - Y1) * (V3 - V1)))
      - Y1 * (((X2 - X1) * (Y3 - Y1) - (X3 - X1) * (Y2 - Y1))⁻¹ * ((X2 - X1) * (V3 - V1) - (X3 - X1) * (V2 - V1))),
    ((X2 - X1) * (Y3 - Y1) - (X3 - X1) * (Y2 - Y1))⁻¹ * ((Y3 - Y1) * (V2 - V1) - (Y2 - Y1) * (V3 - V1)),
    ((X2 - X1) * (Y3 - Y1) - (X3 - X1) * (Y2 - Y1))⁻¹ * ((X2 - X1) * (V3 - V1) - (X3 - X1) * (V2 - V1)), ?_, ?_, ?_⟩
  · ring
  · linear_combination (V2 - V1) * hI
  · linear_combination (V3 - V1) * hI

/-- the rows of the covering array built from an SCPHF(n; K, q^2, 3); columns are certificate columns (lists of n symbols) -/
noncomputable def rows3 (q n : Nat) : List (List Nat → Nat) :=
  (List.range n).flatMap (fun r => (List.range (q * q - 1)).flatMap (fun k => (List.range q).map (fun x0 =>
    fun col : List Nat => (x0 + col.getD r 0 / q * ((k + 1) / q) + col.getD r 0 % q * ((k + 1) % q)) % q)))
  ++ (List.range q).map (fun v => fun _ : List Nat => v)

theorem rows3_length (q n : Nat) : (rows3 q n).length = n * (q ^ 3 - q) + q := by
  have h3 : q ^ 3 - q = (q * q - 1) * q := by rw [Nat.sub_mul, one_mul, pow_succ, sq]
  simp [rows3, List.length_flatMap, h3]

theorem rows3_lt (q n : Nat) (hq : 0 < q) : ∀ row ∈ rows3 q n, ∀ col, row col < q := by
  intro row h col
  simp only [rows3, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at h
  rcases h with ⟨r, _, k, _, x0, _, rfl⟩ | ⟨v, hv, rfl⟩
  · exact Nat.mod_lt _ hq
  · exact hv

theorem eq_of_cast {q v w : Nat} (hv : v < q) (hw : w < q) (h : (v : ZMod q) = (w : ZMod q)) : v = w := by
  have := (ZMod.natCast_eq_natCast_iff' v w q).mp h
  rwa [Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hw] at this

theorem cover3 (q n : Nat) [Fact q.Prime] (a b c : List Nat) (r : Nat) (hr : r < n)
    (ha : a.getD r 0 < q ^ 2) (hn : nc3 q (a.getD r 0) (b.getD r 0) (c.getD r 0) = true)
    (va vb vc : Nat) (hva : va < q) (hvb : vb < q) (hvc : vc < q) :
    ∃ row ∈ rows3 q n, row a = va ∧ row b = vb ∧ row c = vc := by
  have hq : 0 < q := (Fact.out : q.Prime).pos
  have hD := nc3_det q _ _ _ hq ha hn
  obtain ⟨x0, y0, y1, e1, e2, e3⟩ := solve3 _ _ _ _ _ _ (va : ZMod q) vb vc hD
  have key : ∀ (s v : Nat), v < q → x0 + ((s / q : ℕ) : ZMod q) * y0 + ((s % q : ℕ) : ZMod q) * y1 = v →
      (x0.val + s / q * y0.val + s % q * y1.val) % q = v := by
    intro s v hv he
    apply eq_of_cast (Nat.mod_lt _ hq) hv
    rw [ZMod.natCast_mod]
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
    exact he
  by_cases h0 : y0 = 0 ∧ y1 = 0
  · obtain ⟨rfl, rfl⟩ := h0
    simp only [mul_zero, add_zero] at e1 e2 e3
    have hab : vb = va := eq_of_cast hvb hva (e2.symm.trans e1)
    have hac : vc = va := eq_of_cast hvc hva (e3.symm.trans e1)
    refine ⟨fun _ => va, ?_, rfl, hab.symm, hac.symm⟩
    exact List.mem_append_right _ (List.mem_map.2 ⟨va, List.mem_range.2 hva, rfl⟩)
  · have hy0 := ZMod.val_lt y0
    have hy1 := ZMod.val_lt y1
    obtain ⟨k, hk⟩ : ∃ k, k = y0.val * q + y1.val := ⟨_, rfl⟩
    have hk1 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · exfalso; apply h0; rw [hk0] at hk
        have h00 : y0.val * q = 0 ∧ y1.val = 0 := by omega
        have h01 : y0.val = 0 := by
          rcases Nat.mul_eq_zero.1 h00.1 with h | h
          · exact h
          · omega
        exact ⟨(ZMod.val_eq_zero y0).1 h01, (ZMod.val_eq_zero y1).1 h00.2⟩
      · exact hk0
    have hlt : k < q * q := by
      rw [hk]; nlinarith [Nat.mul_le_mul_right q (hy0 : y0.val + 1 ≤ q)]
    have hdiv : k / q = y0.val := by
      rw [hk, Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hy1, zero_add]
    have hmod : k % q = y1.val := by
      rw [hk, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy1]
    have hmem : (fun col : List Nat => (x0.val + col.getD r 0 / q * ((k - 1 + 1) / q) +
        col.getD r 0 % q * ((k - 1 + 1) % q)) % q) ∈ rows3 q n := by
      apply List.mem_append_left
      refine List.mem_flatMap.2 ⟨r, List.mem_range.2 hr, ?_⟩
      refine List.mem_flatMap.2 ⟨k - 1, List.mem_range.2 (by omega), ?_⟩
      exact List.mem_map.2 ⟨x0.val, List.mem_range.2 (ZMod.val_lt x0), rfl⟩
    rw [Nat.sub_add_cancel hk1, hdiv, hmod] at hmem
    exact ⟨_, hmem, key _ _ hva e1, key _ _ hvb e2, key _ _ hvc e3⟩

/-- THE BRIDGE (t = 3): an SCPHF(n; K, q^2, 3) certificate (q prime) gives a CA(n (q^3 - q) + q; 3, K, q). -/
theorem bridge3 (q n K : Nat) [Fact q.Prime] (cols : List (List Nat)) (h : ok 3 q n K cols = true) :
    cols.length = K ∧ (rows3 q n).length = n * (q ^ 3 - q) + q ∧ (∀ row ∈ rows3 q n, ∀ col, row col < q) ∧
    ∀ a b c, [a, b, c].Sublist cols → ∀ va vb vc, va < q → vb < q → vc < q →
      ∃ row ∈ rows3 q n, row a = va ∧ row b = vb ∧ row c = vc := by
  obtain ⟨hK, hw, hs⟩ := ok3_spec h
  refine ⟨hK, rows3_length q n, rows3_lt q n (Fact.out : q.Prime).pos, ?_⟩
  intro a b c hsub va vb vc hva hvb hvc
  obtain ⟨r, hr, hn⟩ := hs a b c hsub
  have ha : a ∈ cols := hsub.subset (by simp)
  have hla := hw a ha
  have hra : r < a.length := by rw [hla.1]; exact hr
  have hlt : a.getD r 0 < q ^ 2 := by
    rw [List.getD_eq_getElem _ _ hra]
    exact hla.2 _ (List.getElem_mem _)
  exact cover3 q n a b c r hr hlt hn va vb vc hva hvb hvc

end SCPHF

-- sanity instance: AG(2,3), K = 3 columns, n = 1: CA(1 * 24 + 3; 3, 3, 3)
instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩
theorem SCPHF.sanity3 : ∃ row ∈ SCPHF.rows3 3 1, row [0] = 2 ∧ row [1] = 0 ∧ row [3] = 1 :=
  (SCPHF.bridge3 3 1 3 [[0], [1], [3]] SCPHF.s3_pos).2.2.2 [0] [1] [3] (List.Sublist.refl _) 2 0 1
    (by norm_num) (by norm_num) (by norm_num)
#print axioms SCPHF.bridge3
#print axioms SCPHF.sanity3
