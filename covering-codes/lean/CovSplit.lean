/-
CovSplit.lean (D3 step 19, 12 Dec 2026). Core Lean 4 only (no Mathlib). Builds on CovCode.lean.
Split covering check for long binary codes: a word y < 2^(m+k) is split into its low part u = y % 2^m (first m
coordinates) and its high part v = y >>> m (last k coordinates). For a fixed chunk v, the codewords are sorted into
layers j = 0..R by the distance of their high part to v; u is covered iff u lies within R - j flips of the low part of
a layer-j codeword for some j. `chk m k R v code` computes this on 2^m-bit sets (one chunk), `chk_sound` proves it,
and `cover_of_chunks` glues the 2^k chunk theorems into the full statement of CovCode.cover_of_check.
Also `incr`: a linear-time strict-increase test that proves List.Nodup (used for the codeword count).
-/
import CovCode
namespace CovCode

/-- Hamming distance on the first k coordinates, recursor form (kernel-friendly). -/
noncomputable def dk (a b : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i acc => acc + (if a.testBit i = b.testBit i then 0 else 1))

theorem dk_eq (a b : Nat) : ∀ k, dk a b k = dst a b k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [dst]
    rw [← ih]
    rfl

/-- Bitset of low parts c % 2^m of the codewords c whose high part c >>> m is at distance j from v. -/
noncomputable def layer (m k v j : Nat) (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0
    (fun c _ ih => if dk v (c >>> m) k = j then 2 ^ (c % 2 ^ m) ||| ih else ih) l

theorem layer_sound (m k v j : Nat) (l : List Nat) (u : Nat) (h : (layer m k v j l).testBit u = true) :
    ∃ c, c ∈ l ∧ dk v (c >>> m) k = j ∧ c % 2 ^ m = u := by
  induction l with
  | nil =>
    have e : layer m k v j [] = 0 := rfl
    rw [e] at h
    simp at h
  | cons c t ih =>
    have e : layer m k v j (c :: t) =
        (if dk v (c >>> m) k = j then 2 ^ (c % 2 ^ m) ||| layer m k v j t else layer m k v j t) := rfl
    rw [e] at h
    by_cases hc : dk v (c >>> m) k = j
    · rw [if_pos hc, Nat.testBit_or, Nat.testBit_two_pow] at h
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with h | h
      · exact ⟨c, List.mem_cons.2 (Or.inl rfl), hc, h⟩
      · obtain ⟨c', h1, h2, h3⟩ := ih h
        exact ⟨c', List.mem_cons.2 (Or.inr h1), h2, h3⟩
    · rw [if_neg hc] at h
      obtain ⟨c', h1, h2, h3⟩ := ih h
      exact ⟨c', List.mem_cons.2 (Or.inr h1), h2, h3⟩

/-- Union over layers j = 0..J of the layer-j set dilated R - j times. -/
noncomputable def uni (m k R v : Nat) (l : List Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) (dil m (layer m k v 0 l) R)
    (fun j acc => acc ||| dil m (layer m k v (j + 1) l) (R - (j + 1)))

/-- Chunk checker: every low part u < 2^m of the chunk v is covered. -/
noncomputable def chk (m k R v : Nat) (l : List Nat) : Bool :=
  Nat.beq (uni m k R v l R &&& (2 ^ (2 ^ m) - 1)) (2 ^ (2 ^ m) - 1)

theorem uni_sound (m k R v : Nat) (l : List Nat) (u : Nat) : ∀ J, J ≤ R → (uni m k R v l J).testBit u = true →
    ∃ c, c ∈ l ∧ dst u (c % 2 ^ m) m + dk v (c >>> m) k ≤ R := by
  intro J
  induction J with
  | zero =>
    intro _ h
    have e : uni m k R v l 0 = dil m (layer m k v 0 l) R := rfl
    rw [e] at h
    obtain ⟨c', hc', hd⟩ := dil_sound m _ R u h
    obtain ⟨c, hc, hj, hu⟩ := layer_sound m k v 0 l c' hc'
    exact ⟨c, hc, by rw [hu]; omega⟩
  | succ J ih =>
    intro hJ h
    have e : uni m k R v l (J + 1) = uni m k R v l J ||| dil m (layer m k v (J + 1) l) (R - (J + 1)) := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih (by omega) h
    · obtain ⟨c', hc', hd⟩ := dil_sound m _ _ u h
      obtain ⟨c, hc, hj, hu⟩ := layer_sound m k v (J + 1) l c' hc'
      exact ⟨c, hc, by rw [hu]; omega⟩

theorem dst_congr (y y' c c' : Nat) : ∀ n, (∀ i, i < n → y.testBit i = y'.testBit i) →
    (∀ i, i < n → c.testBit i = c'.testBit i) → dst y c n = dst y' c' n := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro h1 h2
    simp only [dst]
    rw [ih (fun i hi => h1 i (by omega)) (fun i hi => h2 i (by omega)), h1 n (by omega), h2 n (by omega)]

theorem dst_split (y c m : Nat) : ∀ k,
    dst y c (m + k) = dst (y % 2 ^ m) (c % 2 ^ m) m + dst (y >>> m) (c >>> m) k := by
  intro k
  induction k with
  | zero =>
    have h := dst_congr y (y % 2 ^ m) c (c % 2 ^ m) m
      (fun i hi => by rw [Nat.testBit_mod_two_pow]; simp [hi])
      (fun i hi => by rw [Nat.testBit_mod_two_pow]; simp [hi])
    have e0 : dst (y >>> m) (c >>> m) 0 = 0 := rfl
    rw [e0, Nat.add_zero, Nat.add_zero]
    exact h
  | succ k ih =>
    rw [← Nat.add_assoc]
    simp only [dst]
    rw [ih, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.add_assoc]

theorem chk_sound (m k R v : Nat) (l : List Nat) (h : chk m k R v l = true) :
    ∀ y, y >>> m = v → ∃ c, c ∈ l ∧ dst y c (m + k) ≤ R := by
  intro y hy
  unfold chk at h
  have e := Nat.eq_of_beq_eq_true h
  have hu : y % 2 ^ m < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)
  have hb : (uni m k R v l R).testBit (y % 2 ^ m) = true := by
    have h8 := congrArg (fun z => Nat.testBit z (y % 2 ^ m)) e
    simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one] at h8
    simp [hu] at h8
    exact h8
  obtain ⟨c, hc, hd⟩ := uni_sound m k R v l (y % 2 ^ m) R (Nat.le_refl R) hb
  refine ⟨c, hc, ?_⟩
  rw [dk_eq] at hd
  rw [dst_split, hy]
  exact hd

theorem all_lt_zero {P : Nat → Prop} : ∀ v, v < 0 → P v := fun v h => absurd h (Nat.not_lt_zero v)

theorem all_lt_succ {P : Nat → Prop} (n : Nat) (h1 : ∀ v, v < n → P v) (h2 : P n) : ∀ v, v < n + 1 → P v := by
  intro v hv
  by_cases e : v = n
  · subst e; exact h2
  · exact h1 v (by omega)

/-- Glue: if every chunk v < 2^k passes, the code covers F_2^(m+k) with radius R. -/
theorem cover_of_chunks (m k R : Nat) (l : List Nat) (h : ∀ v, v < 2 ^ k → chk m k R v l = true) :
    ∀ y, y < 2 ^ (m + k) → ∃ c, c ∈ l ∧ dst y c (m + k) ≤ R := by
  intro y hy
  have hv : y >>> m < 2 ^ k := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m), ← Nat.pow_add, Nat.add_comm k m]
    exact hy
  exact chk_sound m k R _ l (h _ hv) y rfl

/-- Linear-time strict increase test: incr l a = true iff a < l[0] < l[1] < ... -/
noncomputable def incr : List Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun b _ ih a => decide (a < b) && ih b)

theorem incr_lt : ∀ (l : List Nat) (a : Nat), incr l a = true → ∀ x, x ∈ l → a < x := by
  intro l
  induction l with
  | nil => intro a _ x hx; simp at hx
  | cons b t ih =>
    intro a h x hx
    have e : incr (b :: t) a = (decide (a < b) && incr t b) := rfl
    rw [e, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.1 hx with hx | hx
    · subst hx; exact h.1
    · have := ih b h.2 x hx; omega

theorem incr_nodup : ∀ (l : List Nat) (a : Nat), incr l a = true → l.Nodup := by
  intro l
  induction l with
  | nil => intros; exact List.nodup_nil
  | cons b t ih =>
    intro a h
    have e : incr (b :: t) a = (decide (a < b) && incr t b) := rfl
    rw [e, Bool.and_eq_true] at h
    refine List.nodup_cons.2 ⟨fun hb => ?_, ih b h.2⟩
    have := incr_lt t b h.2 b hb
    omega

theorem nodup_of_incr (h : Nat) (t : List Nat) (hi : incr t h = true) : (h :: t).Nodup := by
  refine List.nodup_cons.2 ⟨fun hb => ?_, incr_nodup t h hi⟩
  have := incr_lt t h hi h hb
  omega

-- Sanity: the Hamming [7,4] code split as m = 4 low and k = 3 high coordinates.
theorem ham7_split : ∀ y, y < 2 ^ (4 + 3) →
    ∃ c, c ∈ [0, 15, 51, 60, 85, 90, 102, 105, 22, 25, 37, 42, 67, 76, 112, 127] ∧ dst y c (4 + 3) ≤ 1 :=
  cover_of_chunks 4 3 1 _ (by intro v hv; revert v; decide +kernel)
theorem ham7_split_minus : chk 4 3 1 0 [15, 51, 60, 85, 90, 102, 105, 22, 25, 37, 42, 67, 76, 112, 127] = false := by
  decide +kernel
theorem ham7_nodup : [0, 15, 22, 25, 37, 42, 51, 60, 67, 76, 85, 90, 102, 105, 112, 127].Nodup :=
  nodup_of_incr 0 _ (by decide +kernel)

end CovCode
