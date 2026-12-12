/-
CovADSNodup.lean (D3 step 24, 12 Dec 2026). Core Lean 4 only. Builds on CovADS.lean.
`ads_nodup`: if C1 and C2 have no repeated word and every word of C1 is < 2^(a+1), the ADS list `ads a C1 C2`
has no repeated word. So the size of an ADS code is the length of its list, proved once for all a, C1, C2.
Why: a join word c1 % 2^a + 2^a * c2 determines c2 (shift right by a) and the low a bits of c1; the compatibility
condition c2.testBit 0 = c1.testBit a then gives bit a of c1, and c1 < 2^(a+1) has no higher bits.
-/
import CovADS
namespace CovCode

theorem eq_of_low_bit (a c d : Nat) (hc : c < 2 ^ (a + 1)) (hd : d < 2 ^ (a + 1))
    (hm : c % 2 ^ a = d % 2 ^ a) (hb : c.testBit a = d.testBit a) : c = d := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h1 : i < a
  · have e1 := Nat.testBit_mod_two_pow c a i
    have e2 := Nat.testBit_mod_two_pow d a i
    rw [hm] at e1
    rw [e1] at e2
    simpa [h1] using e2
  · by_cases h2 : i = a
    · subst h2; exact hb
    · have hi : a + 1 ≤ i := by omega
      have hp : 2 ^ (a + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc hp), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hd hp)]

/-- Words of `ads a l1 l2` coming from one c1. -/
theorem nodup_row (a c1 : Nat) : ∀ l2 : List Nat, l2.Nodup →
    ((l2.filter (fun c2 => c2.testBit 0 == c1.testBit a)).map (fun c2 => c1 % 2 ^ a + 2 ^ a * c2)).Nodup := by
  intro l2
  induction l2 with
  | nil => intro _; exact List.nodup_nil
  | cons c2 t ih =>
    intro h
    rw [List.nodup_cons] at h
    obtain ⟨hn, ht⟩ := h
    rw [List.filter_cons]
    split
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih ht⟩
      intro hm
      rw [List.mem_map] at hm
      obtain ⟨c2', hc2', he⟩ := hm
      have e : c2' = c2 := by
        have := congrArg (fun z => z >>> a) he
        simpa only [join_shr] using this
      rw [List.mem_filter] at hc2'
      exact hn (e ▸ hc2'.1)
    · exact ih ht

theorem mem_row (a c1 x : Nat) (l2 : List Nat)
    (h : x ∈ (l2.filter (fun c2 => c2.testBit 0 == c1.testBit a)).map (fun c2 => c1 % 2 ^ a + 2 ^ a * c2)) :
    ∃ c2, c2.testBit 0 = c1.testBit a ∧ x = c1 % 2 ^ a + 2 ^ a * c2 := by
  rw [List.mem_map] at h
  obtain ⟨c2, hc2, he⟩ := h
  rw [List.mem_filter] at hc2
  exact ⟨c2, by simpa using hc2.2, he.symm⟩

theorem mem_ads_inv (a x : Nat) (l1 l2 : List Nat) (h : x ∈ ads a l1 l2) :
    ∃ c1, c1 ∈ l1 ∧ ∃ c2, c2.testBit 0 = c1.testBit a ∧ x = c1 % 2 ^ a + 2 ^ a * c2 := by
  unfold ads at h
  rw [List.mem_flatMap] at h
  obtain ⟨c1, hc1, hx⟩ := h
  exact ⟨c1, hc1, mem_row a c1 x l2 hx⟩

/-- The ADS list has no repeated word. -/
theorem ads_nodup (a : Nat) (l2 : List Nat) (h2 : l2.Nodup) : ∀ l1 : List Nat, l1.Nodup →
    (∀ c, c ∈ l1 → c < 2 ^ (a + 1)) → (ads a l1 l2).Nodup := by
  intro l1
  induction l1 with
  | nil => intro _ _; exact List.nodup_nil
  | cons c1 t ih =>
    intro h1 hb
    rw [List.nodup_cons] at h1
    obtain ⟨hn, ht⟩ := h1
    have hbt : ∀ c, c ∈ t → c < 2 ^ (a + 1) := fun c hc => hb c (List.mem_cons_of_mem _ hc)
    have hb1 : c1 < 2 ^ (a + 1) := hb c1 (List.mem_cons_self)
    have hrest := ih ht hbt
    unfold ads at hrest ⊢
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨nodup_row a c1 l2 h2, hrest, ?_⟩
    intro x hx y hy hxy
    obtain ⟨c2, b2, e2⟩ := mem_row a c1 x l2 hx
    have hy' : y ∈ ads a t l2 := by unfold ads; exact hy
    obtain ⟨d1, hd1, d2, b3, e3⟩ := mem_ads_inv a y t l2 hy'
    subst e2 e3
    have es : c2 = d2 := by
      have := congrArg (fun z => z >>> a) hxy
      simpa only [join_shr] using this
    have em : c1 % 2 ^ a = d1 % 2 ^ a := by
      have := congrArg (fun z => z % 2 ^ a) hxy
      simpa only [join_mod] using this
    have eb : c1.testBit a = d1.testBit a := by rw [← b2, ← b3, es]
    have := eq_of_low_bit a c1 d1 hb1 (hbt d1 hd1) em eb
    exact hn (this ▸ hd1)

/-- Decidable form: Bool checks on the two small lists give Nodup of the ADS list. -/
theorem ads_nodup_of_check (a : Nat) (l1 l2 : List Nat) (h1 : l1.Nodup) (h2 : l2.Nodup)
    (hb : l1.all (· < 2 ^ (a + 1)) = true) : (ads a l1 l2).Nodup := by
  apply ads_nodup a l2 h2 l1 h1
  intro c hc
  have := List.all_eq_true.mp hb c hc
  simpa using this

-- Sanity: the repetition-code ADS.
theorem rep5_nodup : (ads 2 [0, 7] [0, 7]).Nodup := ads_nodup_of_check 2 _ _ (by decide) (by decide) (by decide)
end CovCode
#print axioms CovCode.ads_nodup_of_check
