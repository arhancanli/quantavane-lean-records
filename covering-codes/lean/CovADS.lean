/-
CovADS.lean (D3 step 21, 12 Dec 2026). Core Lean 4 only (no Mathlib). Builds on CovCode.lean and CovSplit.lean (dst_split).
Amalgamated direct sum (ADS) of binary covering codes, proved once for all lengths and radii.
Layout: C1 has length a+1 and its distinguished coordinate is a (its last); C2 has length b+1 and its distinguished
coordinate is 0 (its first). The ADS word of a compatible pair (c1.testBit a = c2.testBit 0) is
  join = c1 % 2^a + 2^a * c2   (length a + (b+1) = n1 + n2 - 1; the two distinguished coordinates are merged).
`Normal n R i l`: every x < 2^n has d(x, C^0) + d(x, C^1) <= 2R+1, where C^b = codewords with coordinate i = b.
`ads_cover`: Normal (a+1) R1 a l1 -> Normal (b+1) R2 0 l2 -> the ADS list covers F_2^(a+(b+1)) with radius R1+R2.
`nchk` is a bitset normality checker (dilation layers of C^0 and C^1); `normal_of_nchk` proves it sound.
-/
import CovSplit
namespace CovCode

/-- Bitset of the codewords whose coordinate i equals b. -/
noncomputable def cmb (i : Nat) (b : Bool) (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun c _ ih => if c.testBit i = b then 2 ^ c ||| ih else ih) l

theorem cmb_sound (i : Nat) (b : Bool) (l : List Nat) (y : Nat) (h : (cmb i b l).testBit y = true) :
    y ∈ l ∧ y.testBit i = b := by
  induction l with
  | nil =>
    have e : cmb i b [] = 0 := rfl
    rw [e] at h
    simp at h
  | cons c t ih =>
    have e : cmb i b (c :: t) = (if c.testBit i = b then 2 ^ c ||| cmb i b t else cmb i b t) := rfl
    rw [e] at h
    by_cases hc : c.testBit i = b
    · rw [if_pos hc, Nat.testBit_or, Nat.testBit_two_pow] at h
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with h | h
      · subst h
        exact ⟨List.mem_cons.2 (Or.inl rfl), hc⟩
      · obtain ⟨h1, h2⟩ := ih h
        exact ⟨List.mem_cons.2 (Or.inr h1), h2⟩
    · rw [if_neg hc] at h
      obtain ⟨h1, h2⟩ := ih h
      exact ⟨List.mem_cons.2 (Or.inr h1), h2⟩

/-- OR over j = 0..J of (A dilated j times) AND (B dilated T - j times). -/
noncomputable def nuni (n T A B : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) (dil n A 0 &&& dil n B T)
    (fun j acc => acc ||| (dil n A (j + 1) &&& dil n B (T - (j + 1))))

/-- Normality checker of l at coordinate i, radius R, length n. -/
noncomputable def nchk (n R i : Nat) (l : List Nat) : Bool :=
  Nat.beq (nuni n (2 * R + 1) (cmb i false l) (cmb i true l) (2 * R + 1) &&& (2 ^ (2 ^ n) - 1)) (2 ^ (2 ^ n) - 1)

theorem nuni_sound (n T A B x : Nat) : ∀ J, J ≤ T → (nuni n T A B J).testBit x = true →
    ∃ p q, A.testBit p = true ∧ B.testBit q = true ∧ dst x p n + dst x q n ≤ T := by
  intro J
  induction J with
  | zero =>
    intro _ h
    have e : nuni n T A B 0 = (dil n A 0 &&& dil n B T) := rfl
    rw [e, Nat.testBit_and, Bool.and_eq_true] at h
    obtain ⟨p, hp, hdp⟩ := dil_sound n A 0 x h.1
    obtain ⟨q, hq, hdq⟩ := dil_sound n B T x h.2
    exact ⟨p, q, hp, hq, by omega⟩
  | succ J ih =>
    intro hJ h
    have e : nuni n T A B (J + 1) = (nuni n T A B J ||| (dil n A (J + 1) &&& dil n B (T - (J + 1)))) := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true] at h
    rcases h with h | h
    · exact ih (by omega) h
    · obtain ⟨p, hp, hdp⟩ := dil_sound n A (J + 1) x h.1
      obtain ⟨q, hq, hdq⟩ := dil_sound n B (T - (J + 1)) x h.2
      exact ⟨p, q, hp, hq, by omega⟩

/-- Normality of a binary code l of length n at coordinate i with radius R. -/
def Normal (n R i : Nat) (l : List Nat) : Prop :=
  ∀ x, x < 2 ^ n → ∃ c0 c1, c0 ∈ l ∧ c0.testBit i = false ∧ c1 ∈ l ∧ c1.testBit i = true ∧
    dst x c0 n + dst x c1 n ≤ 2 * R + 1

theorem normal_of_nchk (n R i : Nat) (l : List Nat) (h : nchk n R i l = true) : Normal n R i l := by
  intro x hx
  unfold nchk at h
  have e := Nat.eq_of_beq_eq_true h
  have hb : (nuni n (2 * R + 1) (cmb i false l) (cmb i true l) (2 * R + 1)).testBit x = true := by
    have h8 := congrArg (fun z => Nat.testBit z x) e
    simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one] at h8
    simp [hx] at h8
    exact h8
  obtain ⟨p, q, hp, hq, hd⟩ := nuni_sound n _ _ _ x (2 * R + 1) (Nat.le_refl _) hb
  obtain ⟨hp1, hp2⟩ := cmb_sound i false l p hp
  obtain ⟨hq1, hq2⟩ := cmb_sound i true l q hq
  exact ⟨p, q, hp1, hp2, hq1, hq2, hd⟩

/-- The ADS list: all join words of compatible pairs. -/
def ads (a : Nat) (l1 l2 : List Nat) : List Nat :=
  l1.flatMap (fun c1 => (l2.filter (fun c2 => c2.testBit 0 == c1.testBit a)).map (fun c2 => c1 % 2 ^ a + 2 ^ a * c2))

theorem mem_ads (a c1 c2 : Nat) (l1 l2 : List Nat) (h1 : c1 ∈ l1) (h2 : c2 ∈ l2)
    (h3 : c2.testBit 0 = c1.testBit a) : c1 % 2 ^ a + 2 ^ a * c2 ∈ ads a l1 l2 := by
  simp only [ads, List.mem_flatMap, List.mem_map, List.mem_filter]
  refine ⟨c1, h1, c2, ⟨h2, ?_⟩, rfl⟩
  simp [h3]

theorem join_mod (a c1 c2 : Nat) : (c1 % 2 ^ a + 2 ^ a * c2) % 2 ^ a = c1 % 2 ^ a := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_mod]

theorem join_shr (a c1 c2 : Nat) : (c1 % 2 ^ a + 2 ^ a * c2) >>> a = c2 := by
  have hp : 0 < 2 ^ a := Nat.two_pow_pos a
  have hl : c1 % 2 ^ a < 2 ^ a := Nat.mod_lt _ hp
  rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hl, Nat.zero_add]

/-- The ADS covering theorem. -/
theorem ads_cover (a b R1 R2 : Nat) (l1 l2 : List Nat) (h1 : Normal (a + 1) R1 a l1)
    (h2 : Normal (b + 1) R2 0 l2) :
    ∀ y, y < 2 ^ (a + (b + 1)) → ∃ c, c ∈ ads a l1 l2 ∧ dst y c (a + (b + 1)) ≤ R1 + R2 := by
  intro y hy
  have hx1 : y % 2 ^ (a + 1) < 2 ^ (a + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hx2 : y >>> a < 2 ^ (b + 1) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos a), ← Nat.pow_add, Nat.add_comm (b + 1) a]
    exact hy
  obtain ⟨c10, c11, m10, b10, m11, b11, hs1⟩ := h1 _ hx1
  obtain ⟨c20, c21, m20, b20, m21, b21, hs2⟩ := h2 _ hx2
  -- x1 = y % 2^(a+1); its low a bits are those of y
  have hmm : y % 2 ^ (a + 1) % 2 ^ a = y % 2 ^ a :=
    Nat.mod_mod_of_dvd y (Nat.pow_dvd_pow 2 (Nat.le_succ a))
  -- distance of x1 to c (length a+1) = low part + the bit-a term
  have he : ∀ (β : Bool) (c : Nat), c.testBit a = β →
      dst ((y % 2 ^ (a + 1)) >>> a) (c >>> a) 1 = (if ((y % 2 ^ (a + 1)) >>> a).testBit 0 = β then 0 else 1) := by
    intro β c hc
    have h0 : (c >>> a).testBit 0 = β := by rw [Nat.testBit_shiftRight, Nat.add_zero]; exact hc
    have h1' : dst ((y % 2 ^ (a + 1)) >>> a) (c >>> a) 1 = dst ((y % 2 ^ (a + 1)) >>> a) (c >>> a) 0 +
        (if ((y % 2 ^ (a + 1)) >>> a).testBit 0 = (c >>> a).testBit 0 then 0 else 1) := rfl
    rw [h1', h0]
    simp [dst]
  have hsum : dst ((y % 2 ^ (a + 1)) >>> a) (c10 >>> a) 1 + dst ((y % 2 ^ (a + 1)) >>> a) (c11 >>> a) 1 = 1 := by
    rw [he false c10 b10, he true c11 b11]
    cases ((y % 2 ^ (a + 1)) >>> a).testBit 0 <;> simp
  have hd10 := dst_split (y % 2 ^ (a + 1)) c10 a 1
  have hd11 := dst_split (y % 2 ^ (a + 1)) c11 a 1
  rw [hmm] at hd10 hd11
  -- distance of y to the two candidate join words
  have hz0 := dst_split y (c10 % 2 ^ a + 2 ^ a * c20) a (b + 1)
  have hz1 := dst_split y (c11 % 2 ^ a + 2 ^ a * c21) a (b + 1)
  rw [join_mod, join_shr] at hz0 hz1
  have mem0 := mem_ads a c10 c20 l1 l2 m10 m20 (by rw [b10, b20])
  have mem1 := mem_ads a c11 c21 l1 l2 m11 m21 (by rw [b11, b21])
  by_cases hle : dst y (c10 % 2 ^ a + 2 ^ a * c20) (a + (b + 1)) ≤ R1 + R2
  · exact ⟨_, mem0, hle⟩
  · exact ⟨_, mem1, by omega⟩

-- Sanity: ADS of the repetition codes {000,111} (normal at every coordinate) is the repetition code of length 5,
-- radius 2.
theorem rep3_n2 : nchk 3 1 2 [0, 7] = true := by decide +kernel
theorem rep3_n0 : nchk 3 1 0 [0, 7] = true := by decide +kernel
theorem rep5 : ∀ y, y < 2 ^ (2 + (2 + 1)) → ∃ c, c ∈ ads 2 [0, 7] [0, 7] ∧ dst y c (2 + (2 + 1)) ≤ 1 + 1 :=
  ads_cover 2 2 1 1 _ _ (normal_of_nchk 3 1 2 _ rep3_n2) (normal_of_nchk 3 1 0 _ rep3_n0)
theorem rep5_list : ads 2 [0, 7] [0, 7] = [0, 31] := by decide +kernel
-- Negative: {000,111} is not normal with radius 0.
theorem rep3_n_r0 : nchk 3 0 2 [0, 7] = false := by decide +kernel

#print axioms ads_cover
#print axioms normal_of_nchk
#print axioms rep5

end CovCode
