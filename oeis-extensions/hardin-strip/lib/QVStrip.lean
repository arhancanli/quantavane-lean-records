import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import QVOEIS.Basic

/-!
# QVStrip: the general strip counting lemma (D3 step 51, 12 Dec 2026)

Proved once, for every alphabet size `N` and every local rule given by a window-2 test `Q` and a window-3 test `P`:

* `card_words`: the number of words `w : Fin (m+2) → Fin N` with `Q (w i) (w (i+1))` for every adjacent pair and
  `P (w i) (w (i+1)) (w (i+2))` for every window of three equals `∑_a ∑_b H m a b`, where `H` is the transfer
  (dynamic-programming) recursion.
* `nth_pw`, `card_eq_dot`: `H` is read off the powers of the explicit transfer matrix `mkM N Q P` (states = ordered
  pairs of letters, coded `a * N + b`), so the count is `u · M^m v` with the QVOEIS list arithmetic.
* The Hardin family "(n+1) X k binary arrays with no 2 X 2 subblock <f> equal to any horizontal or vertical neighbour
  2 X 2 subblock <f>" (any subblock function `f`, e.g. determinant, trace) is such a strip: rows are letters
  (`finFunctionFinEquiv`, N = 2^k), `SubRule f A ↔ WValid ...` (`rule_iff`), hence `cnt_eq_cert`: for every
  certificate whose matrix, vectors and start index are the explicit ones, `Cert.a n` IS the array count.
* `strip_sound`: a passing `Cert.check` gives every claimed recurrence and every listed term FOR THE ARRAY COUNT.
No `sorry`, no native code; per entry only `decide +kernel` on `Cert.check`.
-/

set_option autoImplicit false

namespace QVStrip
open Finset

/-! ## Part A: words with a window-2 and a window-3 rule -/

section words
variable (N : ℕ) (Q : ℕ → ℕ → Bool) (P : ℕ → ℕ → ℕ → Bool)

/-- the local rule on a word: every adjacent pair passes `Q`, every window of three passes `P` -/
def WValid {n : ℕ} (w : Fin n → Fin N) : Prop :=
  (∀ i (h : i + 1 < n), Q (w ⟨i, by omega⟩).val (w ⟨i + 1, h⟩).val = true) ∧
  (∀ i (h : i + 1 + 1 < n), P (w ⟨i, by omega⟩).val (w ⟨i + 1, by omega⟩).val (w ⟨i + 1 + 1, h⟩).val = true)

/-- `H m a b` = number of valid words of length `m + 2` starting with the letters `a, b` -/
def H : ℕ → ℕ → ℕ → ℕ
  | 0, a, b => if Q a b = true then 1 else 0
  | m + 1, a, b => if Q a b = true then ∑ c ∈ range N, (if P a b c = true then H m b c else 0) else 0

theorem H_zero (a b : ℕ) : H N Q P 0 a b = if Q a b = true then 1 else 0 := by
  first
  | rfl
  | simp [H]

theorem H_succ (m a b : ℕ) :
    H N Q P (m + 1) a b = if Q a b = true then ∑ c ∈ range N, (if P a b c = true then H N Q P m b c else 0) else 0 := by
  first
  | rfl
  | simp [H]

theorem cons_zero' {n : ℕ} (a : Fin N) (w : Fin n → Fin N) (h : 0 < n + 1) :
    (Fin.cons a w : Fin (n + 1) → Fin N) ⟨0, h⟩ = a := by
  first
  | rfl
  | exact Fin.cons_zero (α := fun _ => Fin N) a w

theorem cons_succ' {n : ℕ} (a : Fin N) (w : Fin n → Fin N) (i : ℕ) (h : i + 1 < n + 1) :
    (Fin.cons a w : Fin (n + 1) → Fin N) ⟨i + 1, h⟩ = w ⟨i, Nat.lt_of_succ_lt_succ h⟩ := by
  first
  | rfl
  | exact Fin.cons_succ (α := fun _ => Fin N) a w ⟨i, Nat.lt_of_succ_lt_succ h⟩

theorem valid_two (w : Fin (0 + 1 + 1) → Fin N) :
    WValid N Q P w ↔ Q (w ⟨0, by omega⟩).val (w ⟨0 + 1, by omega⟩).val = true := by
  constructor
  · rintro ⟨hq, -⟩
    exact hq 0 (by omega)
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => absurd hi (by omega)⟩
    obtain rfl : i = 0 := by omega
    exact h

theorem valid_cons3 {m : ℕ} (a b c : Fin N) (w : Fin m → Fin N) :
    WValid N Q P (Fin.cons a (Fin.cons b (Fin.cons c w)) : Fin (m + 1 + 1 + 1) → Fin N) ↔
      (Q a.val b.val = true ∧ P a.val b.val c.val = true) ∧
        WValid N Q P (Fin.cons b (Fin.cons c w) : Fin (m + 1 + 1) → Fin N) := by
  constructor
  · rintro ⟨hq, hp⟩
    refine ⟨⟨?_, ?_⟩, fun i hi => ?_, fun i hi => ?_⟩
    · have h := hq 0 (by omega)
      rw [cons_zero', cons_succ', cons_zero'] at h
      exact h
    · have h := hp 0 (by omega)
      rw [cons_zero', cons_succ', cons_succ', cons_zero', cons_succ', cons_zero'] at h
      exact h
    · have h := hq (i + 1) (by omega)
      rw [cons_succ', cons_succ'] at h
      exact h
    · have h := hp (i + 1) (by omega)
      rw [cons_succ', cons_succ', cons_succ'] at h
      exact h
  · rintro ⟨⟨h0, h1⟩, hq, hp⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · cases i with
      | zero =>
        rw [cons_zero', cons_succ', cons_zero']
        exact h0
      | succ j =>
        rw [cons_succ', cons_succ']
        exact hq j (by omega)
    · cases i with
      | zero =>
        rw [cons_zero', cons_succ', cons_succ', cons_zero', cons_succ', cons_zero']
        exact h1
      | succ j =>
        rw [cons_succ', cons_succ', cons_succ']
        exact hp j (by omega)

/-- splitting a sum over words by the first letter -/
theorem sum_cons {m : ℕ} (F : (Fin (m + 1) → Fin N) → ℕ) :
    ∑ w, F w = ∑ c : Fin N, ∑ w : Fin m → Fin N, F (Fin.cons c w) := by
  let e : Fin N × (Fin m → Fin N) ≃ (Fin (m + 1) → Fin N) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun w => (w 0, Fin.tail w)
      left_inv := fun p => by
        first
        | simp
        | exact Prod.ext (Fin.cons_zero _ _) (Fin.tail_cons _ _)
      right_inv := fun w => by
        first
        | exact Fin.cons_self_tail w
        | exact Fin.cons_self_tail
        | simp }
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv e (fun p => F (Fin.cons p.1 p.2)) F (fun _ => rfl)).symm

open Classical in
theorem count_from (m : ℕ) : ∀ (a b : Fin N),
    (∑ w : Fin m → Fin N,
      if WValid N Q P (Fin.cons a (Fin.cons b w) : Fin (m + 1 + 1) → Fin N) then 1 else 0) =
      H N Q P m a.val b.val := by
  induction m with
  | zero =>
    intro a b
    first
    | rw [Fintype.sum_unique]
    | rw [Finset.univ_unique, Finset.sum_singleton]
    rw [H_zero]
    by_cases hq : Q a.val b.val = true
    · rw [if_pos hq, if_pos]
      apply (valid_two N Q P _).mpr
      rw [cons_zero', cons_succ', cons_zero']
      exact hq
    · rw [if_neg hq, if_neg]
      intro hv
      have h := (valid_two N Q P _).mp hv
      rw [cons_zero', cons_succ', cons_zero'] at h
      exact hq h
  | succ m ih =>
    intro a b
    rw [sum_cons N]
    have key : ∀ c : Fin N,
        (∑ w : Fin m → Fin N,
          if WValid N Q P (Fin.cons a (Fin.cons b (Fin.cons c w)) : Fin (m + 1 + 1 + 1) → Fin N) then 1 else 0) =
          if (Q a.val b.val = true ∧ P a.val b.val c.val = true) then H N Q P m b.val c.val else 0 := by
      intro c
      rw [← ih b c]
      by_cases hc : (Q a.val b.val = true ∧ P a.val b.val c.val = true)
      · rw [if_pos hc]
        apply Finset.sum_congr rfl
        intro w _
        by_cases hv : WValid N Q P (Fin.cons b (Fin.cons c w) : Fin (m + 1 + 1) → Fin N)
        · rw [if_pos hv, if_pos ((valid_cons3 N Q P a b c w).mpr ⟨hc, hv⟩)]
        · rw [if_neg hv, if_neg (fun h => hv ((valid_cons3 N Q P a b c w).mp h).2)]
      · rw [if_neg hc]
        apply Finset.sum_eq_zero
        intro w _
        rw [if_neg (fun h => hc ((valid_cons3 N Q P a b c w).mp h).1)]
    first
    | rw [Finset.sum_congr rfl (fun c _ => key c)]
    | simp only [key]
    rw [H_succ]
    by_cases hq : Q a.val b.val = true
    · rw [if_pos hq, ← Fin.sum_univ_eq_sum_range
        (fun c => if P a.val b.val c = true then H N Q P m b.val c else 0) N]
      apply Finset.sum_congr rfl
      intro c _
      by_cases hp : P a.val b.val c.val = true <;> simp [hq, hp]
    · rw [if_neg hq]
      apply Finset.sum_eq_zero
      intro c _
      simp [hq]

open Classical in
/-- THE COUNTING LEMMA: valid words of length m + 2 are counted by the transfer recursion -/
theorem card_words (m : ℕ) :
    Fintype.card {w : Fin (m + 1 + 1) → Fin N // WValid N Q P w} =
      ∑ a ∈ range N, ∑ b ∈ range N, H N Q P m a b := by
  rw [Fintype.card_subtype, Finset.card_filter, sum_cons N]
  rw [← Fin.sum_univ_eq_sum_range (fun a => ∑ b ∈ range N, H N Q P m a b) N]
  apply Finset.sum_congr rfl
  intro a _
  rw [sum_cons N, ← Fin.sum_univ_eq_sum_range (fun b => H N Q P m a.val b) N]
  apply Finset.sum_congr rfl
  intro b _
  exact count_from N Q P m a b

end words

/-! ## Part B: the explicit transfer matrix (states = ordered pairs `a * N + b`) in QVOEIS list arithmetic -/

/-- `[f s, f (s+1), ..., f (s+L-1)]` -/
def genL (f : ℕ → ℤ) : ℕ → ℕ → List ℤ
  | _, 0 => []
  | s, L + 1 => f s :: genL f (s + 1) L

def genR (g : ℕ → List ℤ) : ℕ → ℕ → List (List ℤ)
  | _, 0 => []
  | s, L + 1 => g s :: genR g (s + 1) L

theorem nth_genL (f : ℕ → ℤ) : ∀ (L s t : ℕ), QVOEIS.nth (genL f s L) t = if t < L then f (s + t) else 0
  | 0, s, t => by simp [genL]
  | L + 1, s, 0 => by simp [genL]
  | L + 1, s, t + 1 => by
      simp only [genL, QVOEIS.nth_cons_succ]
      rw [nth_genL f L (s + 1) t]
      by_cases h : t < L
      · rw [if_pos h, if_pos (by omega), show s + 1 + t = s + (t + 1) by omega]
      · rw [if_neg h, if_neg (by omega)]

theorem length_genL (f : ℕ → ℤ) : ∀ (L s : ℕ), (genL f s L).length = L
  | 0, _ => rfl
  | L + 1, s => by simp [genL, length_genL f L (s + 1)]

theorem row_genR (g : ℕ → List ℤ) : ∀ (L s t : ℕ), t < L → QVOEIS.row (genR g s L) t = g (s + t)
  | 0, _, _, h => absurd h (by omega)
  | L + 1, s, 0, _ => by simp [genR, QVOEIS.row]
  | L + 1, s, t + 1, h => by
      simp only [genR, QVOEIS.row]
      rw [row_genR g L (s + 1) t (by omega), show s + 1 + t = s + (t + 1) by omega]

theorem dot_eq_sum : ∀ (r x : List ℤ),
    QVOEIS.dot r x = ∑ j ∈ range r.length, QVOEIS.nth r j * QVOEIS.nth x j
  | [], x => by simp [QVOEIS.dot]
  | c :: r, [] => by simp [QVOEIS.dot]
  | c :: r, y :: x => by
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [QVOEIS.dot, QVOEIS.nth_cons_succ, QVOEIS.nth_cons_zero]
      rw [dot_eq_sum r x]
      ring

theorem sum_pairs (N : ℕ) (f : ℕ → ℤ) : ∀ K : ℕ,
    ∑ t ∈ range (K * N), f t = ∑ b ∈ range K, ∑ c ∈ range N, f (b * N + c)
  | 0 => by simp
  | K + 1 => by
      rw [Nat.add_mul, Nat.one_mul, Finset.sum_range_add, sum_pairs N f K, Finset.sum_range_succ]

theorem divmod (N b c : ℕ) (hc : c < N) : (b * N + c) / N = b ∧ (b * N + c) % N = c := by
  have hN : 0 < N := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right c b hN, Nat.div_eq_of_lt hc, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]

theorem pair_lt (N b c : ℕ) (hb : b < N) (hc : c < N) : b * N + c < N * N := by
  have h1 : (b + 1) * N ≤ N * N := Nat.mul_le_mul_right N hb
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

section matrix
variable (N : ℕ) (Q : ℕ → ℕ → Bool) (P : ℕ → ℕ → ℕ → Bool)

/-- matrix entry: state `s = a N + b` goes to state `t = b N + c` when `Q a b` and `P a b c` -/
def tm (s t : ℕ) : ℤ :=
  if Q (s / N) (s % N) = true ∧ t / N = s % N ∧ P (s / N) (s % N) (t % N) = true then 1 else 0

/-- the explicit transfer matrix, `N^2 X N^2` -/
def mkM : List (List ℤ) := genR (fun s => genL (tm N Q P s) 0 (N * N)) 0 (N * N)

/-- start vector: 1 on the pairs that pass `Q` -/
def v0 : List ℤ := genL (fun s => if Q (s / N) (s % N) = true then 1 else 0) 0 (N * N)

/-- readout vector: all ones -/
def uL : List ℤ := genL (fun _ => 1) 0 (N * N)

theorem nth_pw (n : ℕ) : ∀ s, s < N * N →
    QVOEIS.nth (QVOEIS.pw (mkM N Q P) n (v0 N Q)) s = (H N Q P n (s / N) (s % N) : ℤ) := by
  induction n with
  | zero =>
    intro s hs
    simp only [QVOEIS.pw, v0]
    rw [nth_genL, if_pos hs, Nat.zero_add, H_zero]
    split_ifs <;> simp
  | succ n ih =>
    intro s hs
    have hN : 0 < N := by
      rcases Nat.eq_zero_or_pos N with h | h
      · subst h; simp at hs
      · exact h
    have hrow : QVOEIS.row (mkM N Q P) s = genL (tm N Q P s) 0 (N * N) := by
      unfold mkM; rw [row_genR _ _ _ _ hs, Nat.zero_add]
    have step1 : QVOEIS.nth (QVOEIS.pw (mkM N Q P) (n + 1) (v0 N Q)) s =
        ∑ t ∈ range (N * N), tm N Q P s t * (H N Q P n (t / N) (t % N) : ℤ) := by
      show QVOEIS.nth (QVOEIS.mulVec (mkM N Q P) (QVOEIS.pw (mkM N Q P) n (v0 N Q))) s = _
      rw [QVOEIS.nth_mulVec, hrow, dot_eq_sum, length_genL]
      apply Finset.sum_congr rfl
      intro t ht
      rw [nth_genL, if_pos (mem_range.mp ht), Nat.zero_add, ih t (mem_range.mp ht)]
    rw [step1, sum_pairs N _ N]
    have step2 : ∀ b ∈ range N, ∀ c ∈ range N,
        tm N Q P s (b * N + c) * (H N Q P n ((b * N + c) / N) ((b * N + c) % N) : ℤ) =
          if (Q (s / N) (s % N) = true ∧ b = s % N ∧ P (s / N) (s % N) c = true) then (H N Q P n b c : ℤ) else 0 := by
      intro b _ c hc
      obtain ⟨h1, h2⟩ := divmod N b c (mem_range.mp hc)
      unfold tm
      rw [h1, h2]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun b hb => Finset.sum_congr rfl (fun c hc => step2 b hb c hc))]
    rw [Finset.sum_eq_single (s % N)]
    · rw [H_succ]
      by_cases hq : Q (s / N) (s % N) = true
      · rw [if_pos hq, Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro c _
        by_cases hp : P (s / N) (s % N) c = true <;> simp [hq, hp]
      · rw [if_neg hq, Nat.cast_zero]
        apply Finset.sum_eq_zero
        intro c _
        simp [hq]
    · intro b _ hne
      apply Finset.sum_eq_zero
      intro c _
      first
      | rw [if_neg (fun h => hne h.2.1)]
      | simp [hne]
    · intro h
      exact absurd (mem_range.mpr (Nat.mod_lt s hN)) h

/-- the readout: `u · M^n v = ∑_a ∑_b H n a b` -/
theorem dot_pw (n : ℕ) :
    QVOEIS.dot (uL N) (QVOEIS.pw (mkM N Q P) n (v0 N Q)) =
      ∑ a ∈ range N, ∑ b ∈ range N, (H N Q P n a b : ℤ) := by
  rw [dot_eq_sum, uL, length_genL, sum_pairs N _ N]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  have hlt := pair_lt N a b (mem_range.mp ha) (mem_range.mp hb)
  obtain ⟨h1, h2⟩ := divmod N a b (mem_range.mp hb)
  rw [nth_genL, if_pos hlt, Int.one_mul, nth_pw N Q P n _ hlt, h1, h2]

open Classical in
/-- words of length n + 2 are counted by `u · M^n v` -/
theorem card_eq_dot (n : ℕ) :
    (Fintype.card {w : Fin (n + 1 + 1) → Fin N // WValid N Q P w} : ℤ) =
      QVOEIS.dot (uL N) (QVOEIS.pw (mkM N Q P) n (v0 N Q)) := by
  rw [dot_pw, card_words, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Nat.cast_sum]

end matrix

/-! ## Part C: Hardin's subblock family -/

/-- entry `(i, j)` of a binary array as an integer, `0` outside the array -/
def ent {R k : ℕ} (A : Fin R → Fin k → Fin 2) (i j : ℕ) : ℤ :=
  if h : i < R ∧ j < k then ((A ⟨i, h.1⟩ ⟨j, h.2⟩ : ℕ) : ℤ) else 0

/-- the value `f` of the 2 X 2 subblock with top-left corner `(i, j)`; `f` takes
    (top-left, top-right, bottom-left, bottom-right) -/
def sval (f : ℤ → ℤ → ℤ → ℤ → ℤ) {R k : ℕ} (A : Fin R → Fin k → Fin 2) (i j : ℕ) : ℤ :=
  f (ent A i j) (ent A i (j + 1)) (ent A (i + 1) j) (ent A (i + 1) (j + 1))

/-- "no 2 X 2 subblock <f> equal to any horizontal or vertical neighbour 2 X 2 subblock <f>" -/
def SubRule (f : ℤ → ℤ → ℤ → ℤ → ℤ) {R k : ℕ} (A : Fin R → Fin k → Fin 2) : Prop :=
  (∀ i j, i + 1 < R → j + 1 + 1 < k → sval f A i j ≠ sval f A i (j + 1)) ∧
  (∀ i j, i + 1 + 1 < R → j + 1 < k → sval f A i j ≠ sval f A (i + 1) j)

/-- determinant of a 2 X 2 block -/
def detF (a b c d : ℤ) : ℤ := a * d - b * c
/-- trace of a 2 X 2 block -/
def trF (a _b _c d : ℤ) : ℤ := a + d

/-- bit `j` of a row code -/
def bitZ (k x j : ℕ) : ℤ := if j < k then ((x / 2 ^ j % 2 : ℕ) : ℤ) else 0

def cval (f : ℤ → ℤ → ℤ → ℤ → ℤ) (k x y j : ℕ) : ℤ :=
  f (bitZ k x j) (bitZ k x (j + 1)) (bitZ k y j) (bitZ k y (j + 1))

/-- window-2 test on row codes (horizontal neighbours inside two rows) -/
def Qc (f : ℤ → ℤ → ℤ → ℤ → ℤ) (k : ℕ) (x y : ℕ) : Bool :=
  decide (∀ j, j < k → j + 1 + 1 < k → cval f k x y j ≠ cval f k x y (j + 1))

/-- window-3 test on row codes (vertical neighbours) -/
def Pc (f : ℤ → ℤ → ℤ → ℤ → ℤ) (k : ℕ) (x y z : ℕ) : Bool :=
  decide (∀ j, j < k → j + 1 < k → cval f k x y j ≠ cval f k y z j)

theorem bit_of_row {k : ℕ} (r : Fin k → Fin 2) (j : Fin k) :
    ((r j : Fin 2) : ℕ) = (finFunctionFinEquiv r : ℕ) / 2 ^ (j : ℕ) % 2 := by
  have h : (finFunctionFinEquiv.symm (finFunctionFinEquiv r)) j = r j := by rw [Equiv.symm_apply_apply]
  rw [← h]
  first
  | rfl
  | simp [finFunctionFinEquiv_symm_apply_val]

theorem ent_eq {R k : ℕ} (A : Fin R → Fin k → Fin 2) (i j : ℕ) (hi : i < R) :
    ent A i j = bitZ k (finFunctionFinEquiv (A ⟨i, hi⟩)).val j := by
  unfold ent bitZ
  by_cases hj : j < k
  · rw [dif_pos ⟨hi, hj⟩, if_pos hj, bit_of_row (A ⟨i, hi⟩) ⟨j, hj⟩]
  · rw [dif_neg (fun h => hj h.2), if_neg hj]

theorem sval_eq (f : ℤ → ℤ → ℤ → ℤ → ℤ) {R k : ℕ} (A : Fin R → Fin k → Fin 2) (i j : ℕ) (h : i + 1 < R) :
    sval f A i j = cval f k (finFunctionFinEquiv (A ⟨i, by omega⟩)).val (finFunctionFinEquiv (A ⟨i + 1, h⟩)).val j := by
  unfold sval cval
  rw [ent_eq A i j (by omega), ent_eq A i (j + 1) (by omega), ent_eq A (i + 1) j h, ent_eq A (i + 1) (j + 1) h]

theorem rule_iff (f : ℤ → ℤ → ℤ → ℤ → ℤ) {R k : ℕ} (A : Fin R → Fin k → Fin 2) :
    SubRule f A ↔ WValid (2 ^ k) (Qc f k) (Pc f k) (fun i => finFunctionFinEquiv (A i)) := by
  unfold SubRule WValid Qc Pc
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi j _ hj => ?_, fun i hi j _ hj => ?_⟩
    · rw [← sval_eq f A i j hi, ← sval_eq f A i (j + 1) hi]
      exact h1 i j hi hj
    · rw [← sval_eq f A i j (by omega), ← sval_eq f A (i + 1) j hi]
      exact h2 i j hi hj
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j hi hj => ?_, fun i j hi hj => ?_⟩
    · rw [sval_eq f A i j hi, sval_eq f A i (j + 1) hi]
      exact h1 i hi j (by omega) hj
    · rw [sval_eq f A i j (by omega), sval_eq f A (i + 1) j hi]
      exact h2 i hi j (by omega) hj

open Classical in
/-- the number of (n+1) X k binary arrays obeying the subblock rule -/
noncomputable def cnt (f : ℤ → ℤ → ℤ → ℤ → ℤ) (k n : ℕ) : ℕ :=
  Fintype.card {A : Fin (n + 1) → Fin k → Fin 2 // SubRule f A}

open Classical in
theorem cnt_eq_dot (f : ℤ → ℤ → ℤ → ℤ → ℤ) (k m : ℕ) :
    (cnt f k (m + 1) : ℤ) =
      QVOEIS.dot (uL (2 ^ k)) (QVOEIS.pw (mkM (2 ^ k) (Qc f k) (Pc f k)) m (v0 (2 ^ k) (Qc f k))) := by
  rw [← card_eq_dot]
  unfold cnt
  congr 1
  first
  | exact Fintype.card_congr
      (Equiv.subtypeEquiv (Equiv.piCongrRight fun _ => finFunctionFinEquiv) (fun A => rule_iff f A))
  | exact Fintype.card_congr
      (Equiv.subtypeEquiv (Equiv.arrowCongr (Equiv.refl _) finFunctionFinEquiv) (fun A => rule_iff f A))

/-- any certificate built on the explicit matrix computes the array count from n = 1 on -/
theorem cnt_eq_cert (f : ℤ → ℤ → ℤ → ℤ → ℤ) (k : ℕ) (C : QVOEIS.Cert)
    (hM : C.M = mkM (2 ^ k) (Qc f k) (Pc f k)) (hv : C.v = v0 (2 ^ k) (Qc f k)) (hu : C.u = uL (2 ^ k))
    (hn0 : C.n0 = 1) (n : ℕ) (hn : 1 ≤ n) : (cnt f k n : ℤ) = C.a n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold QVOEIS.Cert.a
  rw [if_neg (by omega), hn0, Nat.add_sub_cancel, hM, hv, hu]
  exact cnt_eq_dot f k m

/-- a passing check gives every claimed relation and every listed term FOR THE ARRAY COUNT -/
theorem strip_sound (f : ℤ → ℤ → ℤ → ℤ → ℤ) (k : ℕ) (C : QVOEIS.Cert) (K : ℕ) (claims : List QVOEIS.Claim)
    (off : ℕ) (data : List ℤ)
    (hM : C.M = mkM (2 ^ k) (Qc f k) (Pc f k)) (hv : C.v = v0 (2 ^ k) (Qc f k)) (hu : C.u = uL (2 ^ k))
    (hn0 : C.n0 = 1) (hoff : 1 ≤ off) (h : C.check K claims off data = true) :
    (∀ cl, cl ∈ claims → cl.ρ.length ≤ cl.start → ∀ n, cl.start ≤ n →
        QVOEIS.resid cl.ρ (fun n => (cnt f k n : ℤ)) n = 0) ∧
    (∀ i, i < data.length → (cnt f k (off + i) : ℤ) = QVOEIS.nth data i) := by
  obtain ⟨hcl, hdata⟩ := QVOEIS.Cert.sound C K claims off data h
  refine ⟨fun cl hmem hlen n hn => ?_, fun i hi => ?_⟩
  · have hr : QVOEIS.resid cl.ρ (fun n => (cnt f k n : ℤ)) n = QVOEIS.resid cl.ρ C.a n := by
      unfold QVOEIS.resid
      apply QVOEIS.lsum_congr
      intro j hj
      exact cnt_eq_cert f k C hM hv hu hn0 (n - j) (by omega)
    rw [hr]
    exact hcl cl hmem n hn
  · rw [cnt_eq_cert f k C hM hv hu hn0 (off + i) (by omega)]
    exact hdata i hi

end QVStrip
