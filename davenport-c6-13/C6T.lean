import C6Glue

/-! C6T (D2 step 35, 12 Dec 2026; hand-written): step 3 of PLAN.md. The paper's 25-term sequence T.h over C_6^5
(arXiv 2611.24775 Lemma 3.1; seeds/paper_sequences_2611.24775.json; h = (0,0,2,0,4) first, then T as in src/build_c6_13.py)
is zero-sumfree, and h has order 3. Same kernel-checked subset-sum DP as C6V, over a 7,776-bit Nat bitset
(enc = base-6 code of the five coordinates). No native_decide. -/

open Finset

namespace C6T

abbrev G := Fin 5 → ZMod 6

def enc (x : G) : ℕ := (x 0).val + 6 * (x 1).val + 36 * (x 2).val + 216 * (x 3).val + 1296 * (x 4).val

def addC (c d : ℕ) : ℕ :=
  (c % 6 + d % 6) % 6 + 6 * ((c / 6 % 6 + d / 6 % 6) % 6) + 36 * ((c / 36 % 6 + d / 36 % 6) % 6)
  + 216 * ((c / 216 % 6 + d / 216 % 6) % 6) + 1296 * ((c / 1296 % 6 + d / 1296 % 6) % 6)

theorem digits (x : G) : enc x % 6 = (x 0).val ∧ enc x / 6 % 6 = (x 1).val ∧ enc x / 36 % 6 = (x 2).val ∧
    enc x / 216 % 6 = (x 3).val ∧ enc x / 1296 % 6 = (x 4).val := by
  have t0 := (x 0).val_lt; have t1 := (x 1).val_lt; have t2 := (x 2).val_lt
  have t3 := (x 3).val_lt; have t4 := (x 4).val_lt
  simp only [enc]
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem enc_lt (x : G) : enc x < 7776 := by
  have t0 := (x 0).val_lt; have t1 := (x 1).val_lt; have t2 := (x 2).val_lt
  have t3 := (x 3).val_lt; have t4 := (x 4).val_lt
  simp only [enc]
  omega

theorem enc_zero : enc 0 = 0 := by simp [enc]

theorem enc_add (x y : G) : enc (x + y) = addC (enc x) (enc y) := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := digits x
  obtain ⟨y0, y1, y2, y3, y4⟩ := digits y
  simp only [addC]
  rw [x0, x1, x2, x3, x4, y0, y1, y2, y3, y4]
  simp only [enc, Pi.add_apply, ZMod.val_add]

def stepF (A sk acc c : ℕ) : ℕ := cond (A.testBit c) (acc ||| (1 <<< addC c sk)) acc

def step (A sk : ℕ) : ℕ := (List.range 7776).foldl (stepF A sk) A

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
      exact fold_hit _ _ _ h1 (List.range 7776) _ (List.mem_range.2 (enc_lt _))
    · have hsub : I ⊆ range k := by
        intro x hx
        have h2 := hI hx
        have hxk : x ≠ k := fun h => hk (h ▸ hx)
        rw [mem_range] at h2 ⊢
        omega
      exact fold_mono _ _ _ _ _ (reach s k I hsub)

def okStep (A sk : ℕ) : Bool := (List.range 7776).all (fun c => !(A.testBit c) || (addC c sk != 0))

theorem okStep_sound {A sk : ℕ} (h : okStep A sk = true) (c : ℕ) (hc : c < 7776) (hb : A.testBit c = true) :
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

/-- T.h: h first, then T (basis vectors e0 x3, e1 x4, e2 x4, e3 x3, then the pairs z, z + d of the five rows). -/
def Th : Fin 25 → G := ![
    ![0, 0, 2, 0, 4],
    ![1, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0],
    ![0, 1, 0, 0, 0],
    ![0, 1, 0, 0, 0],
    ![0, 1, 0, 0, 0],
    ![0, 0, 1, 0, 0],
    ![0, 0, 1, 0, 0],
    ![0, 0, 1, 0, 0],
    ![0, 0, 1, 0, 0],
    ![0, 0, 0, 1, 0],
    ![0, 0, 0, 1, 0],
    ![0, 0, 0, 1, 0],
    ![3, 0, 5, 0, 5],
    ![3, 0, 5, 0, 5],
    ![2, 2, 2, 4, 1],
    ![4, 5, 2, 2, 1],
    ![1, 4, 3, 2, 4],
    ![5, 1, 3, 5, 4],
    ![4, 4, 5, 2, 3],
    ![2, 1, 5, 5, 3],
    ![1, 0, 0, 5, 0],
    ![1, 3, 0, 2, 0]]

def sN (j : ℕ) : G := if h : j < 25 then Th ⟨j, h⟩ else 0

theorem Th_check : go sN 25 0 (Aseq sN 0) = true := by decide +kernel

theorem Th_zsf : C6Glue.ZSF Th := by
  intro I hne hz
  refine zsf_of_check sN 25 Th_check (I.map Fin.valEmbedding) ?_ (hne.map) ?_
  · intro x hx
    rw [mem_map] at hx
    obtain ⟨a, _, rfl⟩ := hx
    exact mem_range.2 a.2
  · rw [sum_map, ← hz]
    exact sum_congr rfl (fun a _ => by simp [sN, a.2])

/-- h = Th 0 = (0,0,2,0,4) has order 3 (used by both gluings). -/
theorem h_val : Th 0 = ![0, 0, 2, 0, 4] := by decide
theorem h_order3 : 3 • Th 0 = 0 := by decide
theorem h_ne : Th 0 ≠ 0 := by decide

end C6T

#print axioms C6T.enc_add
#print axioms C6T.zsf_of_check
#print axioms C6T.Th_check
#print axioms C6T.Th_zsf
#print axioms C6T.h_order3
