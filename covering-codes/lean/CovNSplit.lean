/-
CovNSplit.lean (D3 step 23, 12 Dec 2026). Core Lean 4 only (no Mathlib). Builds on CovADS.lean (Normal) and
CovSplit.lean (layer, dst_split). Split NORMALITY checker, so that the normality of a long code is proved in chunks.
A word y < 2^(m+k) is split into its low part u = y % 2^m and its high part v = y >>> m. For a fixed chunk v and a
sub-list l, `wb m k v l s` is the bitset of the low parts u with d(u + 2^m v, l) <= s: it starts from the layer of
codewords whose high part equals v and grows by one flip round per step, adding the layer at high distance s + 1.
`nck m k R i v l` checks that every u < 2^m in chunk v has d(y, C^0) + d(y, C^1) <= 2R+1, where C^b = codewords with
coordinate i equal to b (i may lie in the low or the high part). `nck_sound` proves it, and `normal_of_chunks`
glues the 2^k chunk theorems into `Normal (m + k) R i l` of CovADS (the hypothesis of `ads_cover`).
-/
import CovADS
namespace CovCode

/-- Codewords whose coordinate i equals b (recursor form). -/
noncomputable def flt (i : Nat) (b : Bool) : List Nat → List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun c _ ih => if c.testBit i = b then c :: ih else ih)

theorem flt_sound (i : Nat) (b : Bool) (l : List Nat) (c : Nat) (h : c ∈ flt i b l) :
    c ∈ l ∧ c.testBit i = b := by
  induction l with
  | nil =>
    have e : flt i b [] = [] := rfl
    rw [e] at h
    simp at h
  | cons d t ih =>
    have e : flt i b (d :: t) = (if d.testBit i = b then d :: flt i b t else flt i b t) := rfl
    rw [e] at h
    by_cases hd : d.testBit i = b
    · rw [if_pos hd] at h
      rcases List.mem_cons.1 h with h | h
      · subst h
        exact ⟨List.mem_cons.2 (Or.inl rfl), hd⟩
      · obtain ⟨h1, h2⟩ := ih h
        exact ⟨List.mem_cons.2 (Or.inr h1), h2⟩
    · rw [if_neg hd] at h
      obtain ⟨h1, h2⟩ := ih h
      exact ⟨List.mem_cons.2 (Or.inr h1), h2⟩

/-- Chunk v: low parts u with distance <= s from y = u + 2^m v to l (one flip round per step). -/
noncomputable def wb (m k v : Nat) (l : List Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) (layer m k v 0 l) (fun s acc => rdAux m acc m ||| layer m k v (s + 1) l)

theorem wb_sound (m k v : Nat) (l : List Nat) : ∀ s u, (wb m k v l s).testBit u = true →
    ∃ c, c ∈ l ∧ dst u (c % 2 ^ m) m + dk v (c >>> m) k ≤ s := by
  intro s
  induction s with
  | zero =>
    intro u h
    have e : wb m k v l 0 = layer m k v 0 l := rfl
    rw [e] at h
    obtain ⟨c, hc, hj, hu⟩ := layer_sound m k v 0 l u h
    exact ⟨c, hc, by rw [hu, dst_self]; omega⟩
  | succ s ih =>
    intro u h
    have e : wb m k v l (s + 1) = (rdAux m (wb m k v l s) m ||| layer m k v (s + 1) l) := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · rcases rdAux_sound m (wb m k v l s) u m h with h1 | ⟨i, u', h1, h2⟩
      · obtain ⟨c, hc, hd⟩ := ih u h1
        exact ⟨c, hc, by omega⟩
      · obtain ⟨c, hc, hd⟩ := ih u' h1
        have h3 := (dst_flip u u' (c % 2 ^ m) i h2 m).1
        exact ⟨c, hc, by omega⟩
    · obtain ⟨c, hc, hj, hu⟩ := layer_sound m k v (s + 1) l u h
      exact ⟨c, hc, by rw [hu, dst_self]; omega⟩

/-- OR over s = 0..J of (distance to l0 <= s) AND (distance to l1 <= T - s), on chunk v. -/
noncomputable def nus (m k T v : Nat) (l0 l1 : List Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) (wb m k v l0 0 &&& wb m k v l1 T)
    (fun s acc => acc ||| (wb m k v l0 (s + 1) &&& wb m k v l1 (T - (s + 1))))

/-- Chunk normality checker of l at coordinate i, radius R, split m + k, chunk v. -/
noncomputable def nck (m k R i v : Nat) (l : List Nat) : Bool :=
  Nat.beq (nus m k (2 * R + 1) v (flt i false l) (flt i true l) (2 * R + 1) &&& (2 ^ (2 ^ m) - 1)) (2 ^ (2 ^ m) - 1)

theorem nus_sound (m k T v : Nat) (l0 l1 : List Nat) (u : Nat) : ∀ J, J ≤ T →
    (nus m k T v l0 l1 J).testBit u = true → ∃ c0 c1, c0 ∈ l0 ∧ c1 ∈ l1 ∧
      (dst u (c0 % 2 ^ m) m + dk v (c0 >>> m) k) + (dst u (c1 % 2 ^ m) m + dk v (c1 >>> m) k) ≤ T := by
  intro J
  induction J with
  | zero =>
    intro _ h
    have e : nus m k T v l0 l1 0 = (wb m k v l0 0 &&& wb m k v l1 T) := rfl
    rw [e, Nat.testBit_and, Bool.and_eq_true] at h
    obtain ⟨c0, h0, d0⟩ := wb_sound m k v l0 0 u h.1
    obtain ⟨c1, h1, d1⟩ := wb_sound m k v l1 T u h.2
    exact ⟨c0, c1, h0, h1, by omega⟩
  | succ J ih =>
    intro hJ h
    have e : nus m k T v l0 l1 (J + 1) =
        (nus m k T v l0 l1 J ||| (wb m k v l0 (J + 1) &&& wb m k v l1 (T - (J + 1)))) := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true] at h
    rcases h with h | h
    · exact ih (by omega) h
    · obtain ⟨c0, h0, d0⟩ := wb_sound m k v l0 (J + 1) u h.1
      obtain ⟨c1, h1, d1⟩ := wb_sound m k v l1 (T - (J + 1)) u h.2
      exact ⟨c0, c1, h0, h1, by omega⟩

theorem nck_sound (m k R i v : Nat) (l : List Nat) (h : nck m k R i v l = true) :
    ∀ y, y >>> m = v → ∃ c0 c1, c0 ∈ l ∧ c0.testBit i = false ∧ c1 ∈ l ∧ c1.testBit i = true ∧
      dst y c0 (m + k) + dst y c1 (m + k) ≤ 2 * R + 1 := by
  intro y hy
  unfold nck at h
  have e := Nat.eq_of_beq_eq_true h
  have hu : y % 2 ^ m < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)
  have hb : (nus m k (2 * R + 1) v (flt i false l) (flt i true l) (2 * R + 1)).testBit (y % 2 ^ m) = true := by
    have h8 := congrArg (fun z => Nat.testBit z (y % 2 ^ m)) e
    simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one] at h8
    simp [hu] at h8
    exact h8
  obtain ⟨c0, c1, h0, h1, hd⟩ := nus_sound m k _ v _ _ (y % 2 ^ m) _ (Nat.le_refl _) hb
  obtain ⟨m0, b0⟩ := flt_sound i false l c0 h0
  obtain ⟨m1, b1⟩ := flt_sound i true l c1 h1
  refine ⟨c0, c1, m0, b0, m1, b1, ?_⟩
  rw [dk_eq, dk_eq] at hd
  rw [dst_split y c0 m k, dst_split y c1 m k, hy]
  omega

/-- Glue: if every chunk v < 2^k passes, l is normal at coordinate i with radius R (length m + k). -/
theorem normal_of_chunks (m k R i : Nat) (l : List Nat) (h : ∀ v, v < 2 ^ k → nck m k R i v l = true) :
    Normal (m + k) R i l := by
  intro y hy
  have hv : y >>> m < 2 ^ k := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m), ← Nat.pow_add, Nat.add_comm k m]
    exact hy
  exact nck_sound m k R i _ l (h _ hv) y rfl

-- Sanity 1: {000,111} is normal at coordinate 2 (in the high part) and at coordinate 0 (low part), radius 1.
theorem rep3_ns2 : Normal (2 + 1) 1 2 [0, 7] :=
  normal_of_chunks 2 1 1 2 [0, 7] (all_lt_succ (P := fun v => nck 2 1 1 2 v [0, 7] = true) 1
    (all_lt_succ (P := fun v => nck 2 1 1 2 v [0, 7] = true) 0 all_lt_zero (by decide +kernel)) (by decide +kernel))
theorem rep3_ns0 : Normal (2 + 1) 1 0 [0, 7] :=
  normal_of_chunks 2 1 1 0 [0, 7] (all_lt_succ (P := fun v => nck 2 1 1 0 v [0, 7] = true) 1
    (all_lt_succ (P := fun v => nck 2 1 1 0 v [0, 7] = true) 0 all_lt_zero (by decide +kernel)) (by decide +kernel))
-- Sanity 2 (negatives): radius 0 fails on a chunk; the Hamming [7,4] code is normal at coordinate 0 (split 4 + 3,
-- all 8 chunks agree with nchk), and with one word removed a chunk fails.
theorem rep3_ns_r0 : nck 2 1 0 2 0 [0, 7] = false := by decide +kernel
theorem ham7_n : nchk 7 1 0 [0, 15, 51, 60, 85, 90, 102, 105, 22, 25, 37, 42, 67, 76, 112, 127] = true := by decide +kernel
theorem ham7_ns : (List.range 8).all (fun v => nck 4 3 1 0 v [0, 15, 51, 60, 85, 90, 102, 105, 22, 25, 37, 42, 67, 76, 112, 127]) = true := by decide +kernel
theorem ham7_ns_minus : (List.range 8).all (fun v => nck 4 3 1 0 v [15, 51, 60, 85, 90, 102, 105, 22, 25, 37, 42, 67, 76, 112, 127]) = false := by decide +kernel

#print axioms normal_of_chunks
#print axioms rep3_ns2

end CovCode
