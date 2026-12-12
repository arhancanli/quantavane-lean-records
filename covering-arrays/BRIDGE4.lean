import BRIDGE
/-! Row 37, class CA (D3 step 50, 12 Dec 2026): the bridge SCPHF certificate -> covering array, t = 4, q prime.
Same pattern as the green t = 3 BRIDGE.lean. Certificate symbol s < q^3 is the point (s / q^2, s / q % q, s % q) of
AG(3, q). For each certificate row r < n, each nonzero y = (y0, y1, y2) (encoded k = y0 q^2 + y1 q + y2 in 1 .. q^3 - 1)
and each x0 < q, the CA row is  col |-> (x0 + (s/q^2) y0 + (s/q%q) y1 + (s%q) y2) mod q  with s = col[r]; plus the q
constant rows. Number of rows N = n (q^4 - q) + q. bridge4 proves from SCPHF.ok 4 q n K cols = true (kernel-checked per
array by the split files) and q prime: every four columns (a length-4 sublist [a, b, c, d] of the column list) and every
value quadruple (va, vb, vc, vd) < q occur together in some row. Algebra: nc4 = the 3x3 determinant of the differences
P2-P1, P3-P1, P4-P1 is nonzero mod q; Cramer's rule over the field ZMod q gives (y0, y1, y2), then x0. -/
open SCPHF
namespace SCPHF

theorem g4_spec (q : Nat) : ∀ (as bs cs ds : List Nat), g4 q as bs cs ds = true →
    ∃ r, r < as.length ∧ nc4 q (as.getD r 0) (bs.getD r 0) (cs.getD r 0) (ds.getD r 0) = true := by
  intro as
  induction as with
  | nil => intro bs cs ds h; exact absurd h (by show ¬ (false = true); simp)
  | cons s as ih =>
    intro bs cs ds h
    cases bs with
    | nil => exact absurd h (by show ¬ (false = true); simp)
    | cons b bs =>
      cases cs with
      | nil => exact absurd h (by show ¬ (false = true); simp)
      | cons c cs =>
        cases ds with
        | nil => exact absurd h (by show ¬ (false = true); simp)
        | cons d ds =>
          have h' : (nc4 q s b c d || g4 q as bs cs ds) = true := h
          rw [Bool.or_eq_true] at h'
          rcases h' with h0 | h1
          · exact ⟨0, by simp, by simpa using h0⟩
          · obtain ⟨r, hr, hn⟩ := ih bs cs ds h1
            exact ⟨r + 1, by simpa using hr, by simpa using hn⟩

theorem ok4_spec {q n K : Nat} {cols : List (List Nat)} (h : ok 4 q n K cols = true) :
    cols.length = K ∧ (∀ c ∈ cols, c.length = n ∧ ∀ s ∈ c, s < q ^ 3) ∧
    ∀ a b c d, [a, b, c, d].Sublist cols → ∃ r, r < n ∧
      nc4 q (a.getD r 0) (b.getD r 0) (c.getD r 0) (d.getD r 0) = true := by
  have h' : (hdr 4 q n K cols && body 4 q cols) = true := h
  rw [Bool.and_eq_true] at h'
  obtain ⟨hh, hb⟩ := h'
  have hh' : (lenL cols == K && allL (wf 4 q n) cols) = true := hh
  rw [Bool.and_eq_true, beq_iff_eq, lenL_eq, allL_iff] at hh'
  have hw : ∀ c ∈ cols, c.length = n ∧ ∀ s ∈ c, s < q ^ 3 := by
    intro c hc
    have h2 : (lenL c == n && allL (fun s => decide (s < q ^ (4 - 1))) c) = true := hh'.2 c hc
    rw [Bool.and_eq_true, beq_iff_eq, lenL_eq, allL_iff] at h2
    exact ⟨h2.1, fun s hs => by simpa using h2.2 s hs⟩
  have hb' : ((4 == 3 && allT (F3 q) cols) || (4 == 4 && allT (F4 q) cols)) = true := hb
  have hF : allT (F4 q) cols = true := by simpa using hb'
  refine ⟨hh'.1, hw, fun a b c d hs => ?_⟩
  obtain ⟨r1, hs1, hf1⟩ := allT_sub (F4 q) cols hF a [b, c, d] hs
  have hf1' : allT (G4 q a) r1 = true := hf1
  obtain ⟨r2, hs2, hf2⟩ := allT_sub (G4 q a) r1 hf1' b [c, d] hs1
  have hf2' : allT (fun c r3 => allL (fun d => g4 q a b c d) r3) r2 = true := hf2
  obtain ⟨r3, hs3, hf3⟩ := allT_sub _ r2 hf2' c [d] hs2
  have hf3' := (allL_iff _ _).1 hf3
  have hd : d ∈ r3 := hs3.subset (by simp)
  obtain ⟨r, hr, hn⟩ := g4_spec q a b c d (hf3' d hd)
  have ha : a ∈ cols := hs.subset (by simp)
  exact ⟨r, by rw [← (hw a ha).1]; exact hr, hn⟩

/-- 3x3 determinant with rows (u1,u2,u3), (v1,v2,v3), (w1,w2,w3), in the same expansion as nc4 (pos - neg) -/
def det3 {R : Type*} [CommRing R] (u1 u2 u3 v1 v2 v3 w1 w2 w3 : R) : R :=
  (u1 * (v2 * w3) + u2 * (v3 * w1) + u3 * (v1 * w2)) - (u1 * (v3 * w2) + u2 * (v1 * w3) + u3 * (v2 * w1))

/-- Cramer's rule, 3 x 3, over a field -/
theorem solve3x3 {F : Type*} [Field F] (u1 u2 u3 v1 v2 v3 w1 w2 w3 e1 e2 e3 : F)
    (hD : det3 u1 u2 u3 v1 v2 v3 w1 w2 w3 ≠ 0) :
    ∃ y0 y1 y2 : F, u1 * y0 + u2 * y1 + u3 * y2 = e1 ∧ v1 * y0 + v2 * y1 + v3 * y2 = e2 ∧
      w1 * y0 + w2 * y1 + w3 * y2 = e3 := by
  unfold det3 at hD
  obtain ⟨Di, hI⟩ : ∃ Di : F, ((u1 * (v2 * w3) + u2 * (v3 * w1) + u3 * (v1 * w2)) -
      (u1 * (v3 * w2) + u2 * (v1 * w3) + u3 * (v2 * w1))) * Di = 1 := ⟨_, mul_inv_cancel₀ hD⟩
  refine ⟨Di * (e1 * (v2 * w3 - v3 * w2) + e2 * (w2 * u3 - w3 * u2) + e3 * (u2 * v3 - u3 * v2)),
    Di * (e1 * (v3 * w1 - v1 * w3) + e2 * (w3 * u1 - w1 * u3) + e3 * (u3 * v1 - u1 * v3)),
    Di * (e1 * (v1 * w2 - v2 * w1) + e2 * (w1 * u2 - w2 * u1) + e3 * (u1 * v2 - u2 * v1)), ?_, ?_, ?_⟩
  · linear_combination e1 * hI
  · linear_combination e2 * hI
  · linear_combination e3 * hI

theorem solve4 {F : Type*} [Field F] (A1 A2 A3 A4 B1 B2 B3 B4 C1 C2 C3 C4 V1 V2 V3 V4 : F)
    (hD : det3 (A2 - A1) (B2 - B1) (C2 - C1) (A3 - A1) (B3 - B1) (C3 - C1) (A4 - A1) (B4 - B1) (C4 - C1) ≠ 0) :
    ∃ x0 y0 y1 y2 : F, x0 + A1 * y0 + B1 * y1 + C1 * y2 = V1 ∧ x0 + A2 * y0 + B2 * y1 + C2 * y2 = V2 ∧
      x0 + A3 * y0 + B3 * y1 + C3 * y2 = V3 ∧ x0 + A4 * y0 + B4 * y1 + C4 * y2 = V4 := by
  obtain ⟨y0, y1, y2, h2, h3, h4⟩ := solve3x3 _ _ _ _ _ _ _ _ _ (V2 - V1) (V3 - V1) (V4 - V1) hD
  refine ⟨V1 - A1 * y0 - B1 * y1 - C1 * y2, y0, y1, y2, by ring, ?_, ?_, ?_⟩
  · linear_combination h2
  · linear_combination h3
  · linear_combination h4

/-- the three AG(3, q) coordinates of a certificate symbol, cast to ZMod q -/
def zA (q s : Nat) : ZMod q := ((s / (q * q) : ℕ) : ZMod q)
def zB (q s : Nat) : ZMod q := ((s / q % q : ℕ) : ZMod q)
def zC (q s : Nat) : ZMod q := ((s % q : ℕ) : ZMod q)

theorem nc4_det (q s1 s2 s3 s4 : Nat) (hq : 0 < q) (h1 : s1 < q ^ 3) (h : nc4 q s1 s2 s3 s4 = true) :
    det3 (zA q s2 - zA q s1) (zB q s2 - zB q s1) (zC q s2 - zC q s1) (zA q s3 - zA q s1) (zB q s3 - zB q s1)
      (zC q s3 - zC q s1) (zA q s4 - zA q s1) (zB q s4 - zB q s1) (zC q s4 - zC q s1) ≠ 0 := by
  have hx1 : s1 / (q * q) < q := by
    rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hq hq)]
    calc s1 < q ^ 3 := h1
      _ = q * (q * q) := by ring
  have hy1 : s1 / q % q < q := Nat.mod_lt _ hq
  have hz1 : s1 % q < q := Nat.mod_lt _ hq
  have eA : ∀ x, ((sb q x (s1 / (q * q)) : ℕ) : ZMod q) = (x : ZMod q) - ((s1 / (q * q) : ℕ) : ZMod q) :=
    fun x => sb_cast q x _ (le_trans (le_of_lt hx1) (Nat.le_add_left q x))
  have eB : ∀ x, ((sb q x (s1 / q % q) : ℕ) : ZMod q) = (x : ZMod q) - ((s1 / q % q : ℕ) : ZMod q) :=
    fun x => sb_cast q x _ (le_trans (le_of_lt hy1) (Nat.le_add_left q x))
  have eC : ∀ x, ((sb q x (s1 % q) : ℕ) : ZMod q) = (x : ZMod q) - ((s1 % q : ℕ) : ZMod q) :=
    fun x => sb_cast q x _ (le_trans (le_of_lt hz1) (Nat.le_add_left q x))
  intro hD
  have h' : (!((sb q (s2 / (q * q)) (s1 / (q * q)) * (sb q (s3 / q % q) (s1 / q % q) * sb q (s4 % q) (s1 % q)) +
      sb q (s2 / q % q) (s1 / q % q) * (sb q (s3 % q) (s1 % q) * sb q (s4 / (q * q)) (s1 / (q * q))) +
      sb q (s2 % q) (s1 % q) * (sb q (s3 / (q * q)) (s1 / (q * q)) * sb q (s4 / q % q) (s1 / q % q))) % q ==
    (sb q (s2 / (q * q)) (s1 / (q * q)) * (sb q (s3 % q) (s1 % q) * sb q (s4 / q % q) (s1 / q % q)) +
      sb q (s2 / q % q) (s1 / q % q) * (sb q (s3 / (q * q)) (s1 / (q * q)) * sb q (s4 % q) (s1 % q)) +
      sb q (s2 % q) (s1 % q) * (sb q (s3 / q % q) (s1 / q % q) * sb q (s4 / (q * q)) (s1 / (q * q)))) % q)) = true := h
  have hne : (sb q (s2 / (q * q)) (s1 / (q * q)) * (sb q (s3 / q % q) (s1 / q % q) * sb q (s4 % q) (s1 % q)) +
      sb q (s2 / q % q) (s1 / q % q) * (sb q (s3 % q) (s1 % q) * sb q (s4 / (q * q)) (s1 / (q * q))) +
      sb q (s2 % q) (s1 % q) * (sb q (s3 / (q * q)) (s1 / (q * q)) * sb q (s4 / q % q) (s1 / q % q))) % q =
    (sb q (s2 / (q * q)) (s1 / (q * q)) * (sb q (s3 % q) (s1 % q) * sb q (s4 / q % q) (s1 / q % q)) +
      sb q (s2 / q % q) (s1 / q % q) * (sb q (s3 / (q * q)) (s1 / (q * q)) * sb q (s4 % q) (s1 % q)) +
      sb q (s2 % q) (s1 % q) * (sb q (s3 / q % q) (s1 / q % q) * sb q (s4 / (q * q)) (s1 / (q * q)))) % q := by
    rw [← ZMod.natCast_eq_natCast_iff']
    simp only [Nat.cast_add, Nat.cast_mul, eA, eB, eC]
    unfold det3 zA zB zC at hD
    linear_combination hD
  rw [hne] at h'
  simp at h'

/-- the rows of the covering array built from an SCPHF(n; K, q^3, 4); columns are certificate columns (lists of n symbols) -/
noncomputable def rows4 (q n : Nat) : List (List Nat → Nat) :=
  (List.range n).flatMap (fun r => (List.range (q ^ 3 - 1)).flatMap (fun k => (List.range q).map (fun x0 =>
    fun col : List Nat => (x0 + col.getD r 0 / (q * q) * ((k + 1) / q / q) + col.getD r 0 / q % q * ((k + 1) / q % q) +
      col.getD r 0 % q * ((k + 1) % q)) % q)))
  ++ (List.range q).map (fun v => fun _ : List Nat => v)

theorem rows4_length (q n : Nat) : (rows4 q n).length = n * (q ^ 4 - q) + q := by
  have h4 : q ^ 4 - q = (q ^ 3 - 1) * q := by rw [Nat.sub_mul, one_mul, show q ^ 4 = q ^ 3 * q by ring]
  simp [rows4, List.length_flatMap, h4]

theorem rows4_lt (q n : Nat) (hq : 0 < q) : ∀ row ∈ rows4 q n, ∀ col, row col < q := by
  intro row h col
  simp only [rows4, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at h
  rcases h with ⟨r, _, k, _, x0, _, rfl⟩ | ⟨v, hv, rfl⟩
  · exact Nat.mod_lt _ hq
  · exact hv

theorem lt_mix {a b q m : Nat} (ha : a < q) (hb : b < m) : a + q * b < q * m := by
  have h := Nat.mul_le_mul_left q (show b + 1 ≤ m from hb)
  rw [Nat.mul_add, Nat.mul_one] at h
  omega

theorem cover4 (q n : Nat) [Fact q.Prime] (a b c d : List Nat) (r : Nat) (hr : r < n)
    (ha : a.getD r 0 < q ^ 3) (hn : nc4 q (a.getD r 0) (b.getD r 0) (c.getD r 0) (d.getD r 0) = true)
    (va vb vc vd : Nat) (hva : va < q) (hvb : vb < q) (hvc : vc < q) (hvd : vd < q) :
    ∃ row ∈ rows4 q n, row a = va ∧ row b = vb ∧ row c = vc ∧ row d = vd := by
  have hq : 0 < q := (Fact.out : q.Prime).pos
  have hD := nc4_det q _ _ _ _ hq ha hn
  obtain ⟨x0, y0, y1, y2, e1, e2, e3, e4⟩ := solve4 _ _ _ _ _ _ _ _ _ _ _ _ (va : ZMod q) vb vc vd hD
  have key : ∀ (s v : Nat), v < q → x0 + zA q s * y0 + zB q s * y1 + zC q s * y2 = v →
      (x0.val + s / (q * q) * y0.val + s / q % q * y1.val + s % q * y2.val) % q = v := by
    intro s v hv he
    apply eq_of_cast (Nat.mod_lt _ hq) hv
    rw [ZMod.natCast_mod (x0.val + s / (q * q) * y0.val + s / q % q * y1.val + s % q * y2.val) q]
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
    exact he
  by_cases h0 : y0 = 0 ∧ y1 = 0 ∧ y2 = 0
  · obtain ⟨rfl, rfl, rfl⟩ := h0
    simp only [mul_zero, add_zero] at e1 e2 e3 e4
    have hab : vb = va := eq_of_cast hvb hva (e2.symm.trans e1)
    have hac : vc = va := eq_of_cast hvc hva (e3.symm.trans e1)
    have had : vd = va := eq_of_cast hvd hva (e4.symm.trans e1)
    refine ⟨fun _ => va, ?_, rfl, hab.symm, hac.symm, had.symm⟩
    exact List.mem_append_right _ (List.mem_map.2 ⟨va, List.mem_range.2 hva, rfl⟩)
  · have hy0 := ZMod.val_lt y0
    have hy1 := ZMod.val_lt y1
    have hy2 := ZMod.val_lt y2
    obtain ⟨m, hm⟩ : ∃ m, m = y1.val + q * y0.val := ⟨_, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k, k = y2.val + q * m := ⟨_, rfl⟩
    have hmlt : m < q * q := by rw [hm]; exact lt_mix hy1 hy0
    have hklt : k < q ^ 3 := by
      rw [hk, show q ^ 3 = q * (q * q) by ring]; exact lt_mix hy2 hmlt
    have hk1 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · exfalso; apply h0
        have h2 : y2.val = 0 ∧ q * m = 0 := by omega
        have hm0 : m = 0 := by
          rcases Nat.mul_eq_zero.1 h2.2 with h | h
          · omega
          · exact h
        have h1 : y1.val = 0 ∧ q * y0.val = 0 := by omega
        have h00 : y0.val = 0 := by
          rcases Nat.mul_eq_zero.1 h1.2 with h | h
          · omega
          · exact h
        exact ⟨(ZMod.val_eq_zero y0).1 h00, (ZMod.val_eq_zero y1).1 h1.1, (ZMod.val_eq_zero y2).1 h2.1⟩
      · exact hk0
    have hmod : k % q = y2.val := by
      rw [hk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy2]
    have hdiv : k / q = m := by
      rw [hk, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hy2, zero_add]
    have hdm : k / q % q = y1.val := by
      rw [hdiv, hm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy1]
    have hdd : k / q / q = y0.val := by
      rw [hdiv, hm, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hy1, zero_add]
    have hmem : (fun col : List Nat => (x0.val + col.getD r 0 / (q * q) * ((k - 1 + 1) / q / q) +
        col.getD r 0 / q % q * ((k - 1 + 1) / q % q) + col.getD r 0 % q * ((k - 1 + 1) % q)) % q) ∈ rows4 q n := by
      apply List.mem_append_left
      refine List.mem_flatMap.2 ⟨r, List.mem_range.2 hr, ?_⟩
      refine List.mem_flatMap.2 ⟨k - 1, List.mem_range.2 (by omega), ?_⟩
      exact List.mem_map.2 ⟨x0.val, List.mem_range.2 (ZMod.val_lt x0), rfl⟩
    rw [Nat.sub_add_cancel hk1, hdd, hdm, hmod] at hmem
    exact ⟨_, hmem, key _ _ hva e1, key _ _ hvb e2, key _ _ hvc e3, key _ _ hvd e4⟩

/-- THE BRIDGE (t = 4): an SCPHF(n; K, q^3, 4) certificate (q prime) gives a CA(n (q^4 - q) + q; 4, K, q). -/
theorem bridge4 (q n K : Nat) [Fact q.Prime] (cols : List (List Nat)) (h : ok 4 q n K cols = true) :
    cols.length = K ∧ (rows4 q n).length = n * (q ^ 4 - q) + q ∧ (∀ row ∈ rows4 q n, ∀ col, row col < q) ∧
    ∀ a b c d, [a, b, c, d].Sublist cols → ∀ va vb vc vd, va < q → vb < q → vc < q → vd < q →
      ∃ row ∈ rows4 q n, row a = va ∧ row b = vb ∧ row c = vc ∧ row d = vd := by
  obtain ⟨hK, hw, hs⟩ := ok4_spec h
  refine ⟨hK, rows4_length q n, rows4_lt q n (Fact.out : q.Prime).pos, ?_⟩
  intro a b c d hsub va vb vc vd hva hvb hvc hvd
  obtain ⟨r, hr, hn⟩ := hs a b c d hsub
  have ha : a ∈ cols := hsub.subset (by simp)
  have hla := hw a ha
  have hra : r < a.length := by rw [hla.1]; exact hr
  have hlt : a.getD r 0 < q ^ 3 := by
    rw [List.getD_eq_getElem _ _ hra]
    exact hla.2 _ (List.getElem_mem _)
  exact cover4 q n a b c d r hr hlt hn va vb vc vd hva hvb hvc hvd

end SCPHF

-- sanity instance: AG(3,2), K = 4 columns, n = 1: CA(1 * 14 + 2; 4, 4, 2)
instance qv_fact_prime_two_b4 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
theorem SCPHF.sanity4 : ∃ row ∈ SCPHF.rows4 2 1, row [0] = 1 ∧ row [1] = 0 ∧ row [2] = 1 ∧ row [4] = 1 :=
  (SCPHF.bridge4 2 1 4 [[0], [1], [2], [4]] SCPHF.s4_pos).2.2.2 [0] [1] [2] [4] (List.Sublist.refl _) 1 0 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
#print axioms SCPHF.bridge4
#print axioms SCPHF.sanity4
