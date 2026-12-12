import C6Glue

/-! C6V (D2 step 34, 12 Dec 2026; hand-written): step 2 of PLAN.md. The 20-term sequence V over
H_{3,5} = C_2^3 × C_3^5 (davenport-c6 NOTES step 3) is zero-sumfree, and ha = V 14 = (000;20102), hb = V 17 = (000;11112)
have order 3.
Method (kernel-checked, no native_decide): a subset-sum DP over a 1,944-bit Nat bitset. enc : G → ℕ (< 1944) is the
mixed-radix code; addC is the code of the sum (enc_add). A_0 = {0}, A_{k+1} = A_k ∪ (A_k + s_k) (`step`, a fold over all
codes); `reach`: every subsum of the first k terms has its bit set in A_k (over-approximation is enough). The check
`okStep`: no set bit c of A_k has addC c (enc s_k) = 0. Soundness `zsf_of_check`: a zero sum with largest index k would be
(subsum of the first k) + s_k = 0. `V_check` is one `decide +kernel`. -/

open Finset

namespace C6V

abbrev G := (Fin 3 → ZMod 2) × (Fin 5 → ZMod 3)

def encB (v : Fin 3 → ZMod 2) : ℕ := (v 0).val + 2 * (v 1).val + 4 * (v 2).val
def encT (v : Fin 5 → ZMod 3) : ℕ :=
  (v 0).val + 3 * (v 1).val + 9 * (v 2).val + 27 * (v 3).val + 81 * (v 4).val
def enc (x : G) : ℕ := encB x.1 + 8 * encT x.2

def addC (c d : ℕ) : ℕ :=
  (c % 2 + d % 2) % 2 + 2 * ((c / 2 % 2 + d / 2 % 2) % 2) + 4 * ((c / 4 % 2 + d / 4 % 2) % 2)
  + 8 * ((c / 8 % 3 + d / 8 % 3) % 3 + 3 * ((c / 24 % 3 + d / 24 % 3) % 3) + 9 * ((c / 72 % 3 + d / 72 % 3) % 3)
    + 27 * ((c / 216 % 3 + d / 216 % 3) % 3) + 81 * ((c / 648 % 3 + d / 648 % 3) % 3))

theorem digits (x : G) : enc x % 2 = (x.1 0).val ∧ enc x / 2 % 2 = (x.1 1).val ∧ enc x / 4 % 2 = (x.1 2).val ∧
    enc x / 8 % 3 = (x.2 0).val ∧ enc x / 24 % 3 = (x.2 1).val ∧ enc x / 72 % 3 = (x.2 2).val ∧
    enc x / 216 % 3 = (x.2 3).val ∧ enc x / 648 % 3 = (x.2 4).val := by
  have b0 := (x.1 0).val_lt; have b1 := (x.1 1).val_lt; have b2 := (x.1 2).val_lt
  have t0 := (x.2 0).val_lt; have t1 := (x.2 1).val_lt; have t2 := (x.2 2).val_lt
  have t3 := (x.2 3).val_lt; have t4 := (x.2 4).val_lt
  simp only [enc, encB, encT]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem enc_lt (x : G) : enc x < 1944 := by
  have b0 := (x.1 0).val_lt; have b1 := (x.1 1).val_lt; have b2 := (x.1 2).val_lt
  have t0 := (x.2 0).val_lt; have t1 := (x.2 1).val_lt; have t2 := (x.2 2).val_lt
  have t3 := (x.2 3).val_lt; have t4 := (x.2 4).val_lt
  simp only [enc, encB, encT]
  omega

theorem enc_zero : enc 0 = 0 := by simp [enc, encB, encT]

theorem enc_add (x y : G) : enc (x + y) = addC (enc x) (enc y) := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ := digits x
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7⟩ := digits y
  simp only [addC]
  rw [x0, x1, x2, x3, x4, x5, x6, x7, y0, y1, y2, y3, y4, y5, y6, y7]
  simp only [enc, encB, encT, Prod.fst_add, Prod.snd_add, Pi.add_apply, ZMod.val_add]

def stepF (A sk acc c : ℕ) : ℕ := cond (A.testBit c) (acc ||| (1 <<< addC c sk)) acc

def step (A sk : ℕ) : ℕ := (List.range 1944).foldl (stepF A sk) A

theorem fold_mono (A sk : ℕ) : ∀ (L : List ℕ) (acc j : ℕ), acc.testBit j = true →
    (L.foldl (stepF A sk) acc).testBit j = true
  | [], _, _, h => h
  | c :: L, acc, j, h => by
    rw [List.foldl_cons]
    apply fold_mono A sk L
    cases hc : A.testBit c <;> simp [stepF, hc, Nat.testBit_or, h]

theorem fold_hit (A sk c : ℕ) (hc : A.testBit c = true) : ∀ (L : List ℕ) (acc : ℕ), c ∈ L →
    (L.foldl (stepF A sk) acc).testBit (addC c sk) = true
  | [], _, h => by simp at h
  | d :: L, acc, h => by
    rw [List.foldl_cons]
    rcases List.mem_cons.1 h with rfl | h'
    · apply fold_mono
      simp [stepF, hc, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow_self]
    · exact fold_hit A sk c hc L _ h'

def Aseq (s : ℕ → G) : ℕ → ℕ
  | 0 => 1
  | k + 1 => step (Aseq s k) (enc (s k))

theorem reach (s : ℕ → G) : ∀ (k : ℕ) (I : Finset ℕ), I ⊆ range k →
    (Aseq s k).testBit (enc (∑ i ∈ I, s i)) = true
  | 0, I, hI => by
    rw [range_zero, subset_empty] at hI
    subst hI
    rw [sum_empty, enc_zero]
    show Nat.testBit 1 0 = true
    decide
  | k + 1, I, hI => by
    show (step (Aseq s k) (enc (s k))).testBit _ = true
    unfold step
    by_cases hk : k ∈ I
    · have hsub : I.erase k ⊆ range k := by
        intro x hx
        rw [mem_erase] at hx
        have := hI hx.2
        rw [mem_range] at this ⊢
        omega
      have h1 := reach s k (I.erase k) hsub
      rw [← add_sum_erase I s hk, add_comm, enc_add]
      exact fold_hit _ _ _ h1 (List.range 1944) _ (List.mem_range.2 (enc_lt _))
    · have hsub : I ⊆ range k := by
        intro x hx
        have h2 := hI hx
        have hxk : x ≠ k := fun h => hk (h ▸ hx)
        rw [mem_range] at h2 ⊢
        omega
      exact fold_mono _ _ _ _ _ (reach s k I hsub)

def okStep (A sk : ℕ) : Bool := (List.range 1944).all (fun c => !(A.testBit c) || (addC c sk != 0))

theorem okStep_sound {A sk : ℕ} (h : okStep A sk = true) (c : ℕ) (hc : c < 1944) (hb : A.testBit c = true) :
    addC c sk ≠ 0 := by
  have := List.all_eq_true.1 h c (List.mem_range.2 hc)
  simpa [hb] using this

def go (s : ℕ → G) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, k, A => okStep A (enc (s k)) && go s f (k + 1) (step A (enc (s k)))

theorem go_sound (s : ℕ → G) : ∀ (f k : ℕ), go s f k (Aseq s k) = true →
    ∀ j, k ≤ j → j < k + f → okStep (Aseq s j) (enc (s j)) = true
  | 0, k, _, j, h1, h2 => by omega
  | f + 1, k, h, j, h1, h2 => by
    simp only [go, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact go_sound s f (k + 1) h.2 j hlt (by omega)

theorem zsf_of_check (s : ℕ → G) (n : ℕ) (h : go s n 0 (Aseq s 0) = true) (I : Finset ℕ) (hI : I ⊆ range n)
    (hne : I.Nonempty) : ∑ i ∈ I, s i ≠ 0 := by
  intro hz
  obtain ⟨k, hk, hmax⟩ := exists_max_image I id hne
  have hkn : k < n := mem_range.1 (hI hk)
  have hsub : I.erase k ⊆ range k := by
    intro x hx
    rw [mem_erase] at hx
    rw [mem_range]
    exact lt_of_le_of_ne (hmax x hx.2) hx.1
  have hr := reach s k (I.erase k) hsub
  have hok := okStep_sound (go_sound s n 0 h k (Nat.zero_le _) (by omega)) _ (enc_lt _) hr
  have he : enc (∑ i ∈ I, s i) = 0 := by rw [hz, enc_zero]
  rw [← add_sum_erase I s hk, add_comm, enc_add] at he
  exact hok he

/-- V (NOTES step 3), ordered as written there. -/
def V : Fin 20 → G := ![
    (![1, 0, 0], ![1, 0, 0, 0, 0]),
    (![1, 0, 0], ![1, 0, 0, 0, 0]),
    (![1, 0, 0], ![1, 0, 0, 0, 0]),
    (![0, 1, 0], ![0, 1, 0, 0, 0]),
    (![0, 1, 0], ![0, 1, 0, 0, 0]),
    (![0, 1, 0], ![0, 1, 0, 0, 0]),
    (![0, 1, 0], ![0, 1, 0, 0, 0]),
    (![0, 1, 1], ![0, 0, 1, 0, 0]),
    (![1, 0, 1], ![2, 1, 1, 0, 0]),
    (![1, 0, 1], ![2, 1, 1, 0, 0]),
    (![0, 0, 1], ![0, 0, 0, 1, 0]),
    (![1, 1, 1], ![1, 2, 1, 1, 0]),
    (![1, 1, 1], ![1, 2, 1, 1, 0]),
    (![1, 0, 1], ![0, 0, 0, 0, 1]),
    (![0, 0, 0], ![2, 0, 1, 0, 2]),
    (![0, 1, 1], ![1, 1, 0, 0, 1]),
    (![0, 0, 1], ![2, 0, 0, 2, 1]),
    (![0, 0, 0], ![1, 1, 1, 1, 2]),
    (![1, 1, 1], ![0, 1, 2, 1, 2]),
    (![0, 0, 1], ![0, 1, 1, 1, 1])]

def sN (j : ℕ) : G := if h : j < 20 then V ⟨j, h⟩ else 0

theorem V_check : go sN 20 0 (Aseq sN 0) = true := by decide +kernel

theorem V_zsf : C6Glue.ZSF V := by
  intro I hne hz
  refine zsf_of_check sN 20 V_check (I.map Fin.valEmbedding) ?_ (hne.map) ?_
  · intro x hx
    rw [mem_map] at hx
    obtain ⟨a, _, rfl⟩ := hx
    exact mem_range.2 a.2
  · rw [sum_map, ← hz]
    exact sum_congr rfl (fun a _ => by simp [sN, a.2])

/-- the two order-3 terms used by the two gluings. -/
theorem ha_val : V 14 = (![0, 0, 0], ![2, 0, 1, 0, 2]) := by decide
theorem hb_val : V 17 = (![0, 0, 0], ![1, 1, 1, 1, 2]) := by decide
theorem ha_order3 : 3 • V 14 = 0 := by decide
theorem hb_order3 : 3 • V 17 = 0 := by decide
theorem ha_ne : V 14 ≠ 0 := by decide
theorem hb_ne : V 17 ≠ 0 := by decide

end C6V

#print axioms C6V.enc_add
#print axioms C6V.zsf_of_check
#print axioms C6V.V_check
#print axioms C6V.V_zsf
#print axioms C6V.ha_order3
