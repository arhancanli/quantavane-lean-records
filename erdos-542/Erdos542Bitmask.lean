/-
Erdos Problem 542, variant `only_two` (formal-conjectures `ErdosProblems/542.lean`,
`erdos_542.variants.only_two`), restricted to n <= 12, proved for the Mathlib Finset/Real statement.
Repair of the 12 Dec 2026 12:56 negative (Erdos542Bridge.lean: `decide` on the Finset powerset hit
"(kernel) deep recursion"). Route: the kernel only evaluates a Bool check on bitmasks (bit a <-> element a,
integer weights 27720/a, 27720 = lcm(1..12)), chunked into 13 separate kernel terms (one per n). A decoder
lemma proved once (Mathlib `Finset.toFinset_bitIndices_sum_two_pow`) turns any finset A into the mask
m = sum_{a in A} 2^a with testBit m i = decide (i in A); the real sum is linked to the integer sum by a proved
identity. Finite range only, not a resolution of the problem.
-/
import Mathlib

namespace Erdos542

/-- Copied verbatim from formal-conjectures (12 Dec 2026). -/
def IsLcmFree (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 n ∧ (A : Set ℕ).Pairwise fun a b ↦ n < Nat.lcm a b

/-- Bool: the mask `m` is lcm-free for `n` (bits `i < j` both set force `n < lcm i j`). -/
def lcmFreeB (n m : ℕ) : Bool :=
  (List.range (n+1)).all fun i => (List.range (n+1)).all fun j =>
    !(decide (i < j) && m.testBit i && m.testBit j) || decide (n < Nat.lcm i j)

/-- Integer weight sum of the mask over bits `0 .. k-1` (weight of bit `i` is `27720 / i`). -/
def wsum (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => wsum m k + (if m.testBit k then 27720 / k else 0)

/-- Every mask below `2^(n+1)`: bit 0 set, or not lcm-free, or weight sum `≤ 27720`, or `{2,3,5}` (44),
or `{3,4,5,7,11}` (2232). -/
def okN (n : ℕ) : Bool :=
  (List.range (2^(n+1))).all fun m =>
    !(lcmFreeB n m) || decide (wsum m (n+1) ≤ 27720) || m.testBit 0 || m == 44 || m == 2232

/-- The kernel check, chunked: 13 separate kernel evaluations, one per `n`. -/
theorem okN_spec (n : ℕ) (hn : n ≤ 12) : okN n = true := by
  interval_cases n <;> decide +kernel

/-- Decoder, proved once: bit `i` of `∑ a ∈ A, 2^a` is set iff `i ∈ A`. -/
theorem decode (A : Finset ℕ) (i : ℕ) : (∑ a ∈ A, 2 ^ a).testBit i = decide (i ∈ A) := by
  have key : i ∈ A ↔ (∑ a ∈ A, 2 ^ a).testBit i = true := by
    rw [← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]
  by_cases h : i ∈ A
  · rw [decide_eq_true h]; exact key.mp h
  · rw [decide_eq_false h]
    cases hb : (∑ a ∈ A, 2 ^ a).testBit i
    · rfl
    · exact absurd (key.mpr hb) h

theorem wsum_eq (m k : ℕ) :
    wsum m k = ∑ i ∈ Finset.range k, (if m.testBit i then 27720 / i else 0) := by
  induction k with
  | zero => simp [wsum]
  | succ k ih => simp only [wsum, ih, Finset.sum_range_succ]

/-- The real sum of reciprocals equals the integer-weight sum divided by 27720. -/
theorem sum_cast (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 12) :
    (∑ a ∈ A, (1 : ℝ) / a) = ((∑ a ∈ A, 27720 / a : ℕ) : ℝ) / 27720 := by
  rw [Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a ha => ?_
  have h1 := Finset.mem_Icc.mp (hA ha)
  have hd : a ∣ 27720 := by
    obtain ⟨h1, h2⟩ := h1
    interval_cases a <;> norm_num
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  rw [Nat.cast_div hd ha0]
  push_cast
  field_simp

theorem ok_unpack {a b c d e : Bool} (h : (!a || b || c || d || e) = true) (ha : a = true)
    (hb : b = false) (hc : c = false) : d = true ∨ e = true := by
  subst ha hb hc; revert h; cases d <;> cases e <;> decide

/-- `erdos_542.variants.only_two` for every `n ≤ 12`. -/
theorem only_two_le_12 (n : ℕ) (hn : n ≤ 12) (A : Finset ℕ) (hA : IsLcmFree n A)
    (h1 : 1 < ∑ a ∈ A, (1 : ℝ) / a) : A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11} := by
  obtain ⟨m, hm⟩ : ∃ m, m = ∑ a ∈ A, 2 ^ a := ⟨_, rfl⟩
  have hdec : ∀ i, m.testBit i = decide (i ∈ A) := fun i => by rw [hm]; exact decode A i
  have hsubI : A ⊆ Finset.Icc 1 n := hA.1
  have hsub : A ⊆ Finset.range (n+1) := fun a ha => by
    have := Finset.mem_Icc.mp (hsubI ha); exact Finset.mem_range.mpr (by omega)
  have hsub12 : A ⊆ Finset.Icc 1 12 := hsubI.trans (Finset.Icc_subset_Icc le_rfl hn)
  have hlt : m < 2 ^ (n+1) := Nat.lt_pow_two_of_testBit m (fun i hi => by
    rw [hdec]; exact decide_eq_false (fun h => by have := Finset.mem_range.mp (hsub h); omega))
  have hm' : (!(lcmFreeB n m) || decide (wsum m (n+1) ≤ 27720) || m.testBit 0 || m == 44
      || m == 2232) = true := List.all_eq_true.mp (okN_spec n hn) m (List.mem_range.mpr hlt)
  have hlf : lcmFreeB n m = true := by
    unfold lcmFreeB
    rw [List.all_eq_true]; intro i _
    rw [List.all_eq_true]; intro j _
    rw [hdec i, hdec j]
    by_cases hij : i < j ∧ i ∈ A ∧ j ∈ A
    · have hl : n < Nat.lcm i j :=
        hA.2 (Finset.mem_coe.mpr hij.2.1) (Finset.mem_coe.mpr hij.2.2) (Nat.ne_of_lt hij.1)
      rw [decide_eq_true hl, Bool.or_true]
    · have hf : (decide (i < j) && decide (i ∈ A) && decide (j ∈ A)) = false := by
        cases h1 : decide (i < j) <;> cases h2 : decide (i ∈ A) <;> cases h3 : decide (j ∈ A) <;>
          simp_all
      rw [hf]; rfl
  have hw : ∑ a ∈ A, 27720 / a = wsum m (n+1) := by
    rw [wsum_eq]
    calc ∑ a ∈ A, 27720 / a = ∑ a ∈ A, (if m.testBit a then 27720 / a else 0) :=
          Finset.sum_congr rfl (fun a ha => by simp [hdec, ha])
      _ = _ := Finset.sum_subset hsub (fun i _ hi => by simp [hdec, hi])
  have h27 : 27720 < ∑ a ∈ A, 27720 / a := by
    rw [sum_cast A hsub12, lt_div_iff₀ (by norm_num : (0 : ℝ) < 27720), one_mul] at h1
    exact_mod_cast h1
  have h0 : m.testBit 0 = false := by
    rw [hdec]; exact decide_eq_false (fun h => by have := (Finset.mem_Icc.mp (hsubI h)).1; omega)
  have ext_of : ∀ B : Finset ℕ, m = ∑ b ∈ B, 2 ^ b → A = B := fun B hB => by
    ext i
    have h2 := hdec i
    rw [hB, decode B i] at h2
    exact (decide_eq_decide.mp h2).symm
  rcases ok_unpack hm' hlf (decide_eq_false (by omega)) h0 with h | h
  · left; apply ext_of; rw [beq_iff_eq.mp h]; rfl
  · right; apply ext_of; rw [beq_iff_eq.mp h]; rfl

end Erdos542

#print axioms Erdos542.only_two_le_12
