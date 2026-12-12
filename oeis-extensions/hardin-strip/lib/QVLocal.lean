import QVValid

/-!
# QVLocal: arrays with a LOCAL rule, boundary rows included (D3 step 55, 12 Dec 2026)

Three Hardin classes of the row-42 pool are not covered by `QVStrip` (no boundary tests) or `QVAvoid` (binary
patterns): (1) "every element equal/unequal to <counts> king-move (or horizontally/diagonally/...) adjacent
elements", a per-entry rule on the 3 X 3 neighbourhood with FEWER neighbours on the border; (2) "every 2 X 2
subblock <test>" over `0..q-1`; (3) "every 3 X 3 subblock <test>" over `0..q-1`.  One general rule covers all three:

* `LocRule t2 t3 A`: every 2 X 2 subblock of `A` passes `t2` and every entry's 3 X 3 neighbourhood passes `t3`,
  where cells outside the array read as the value `q` (the alphabet is `0..q-1`, so `q` is a sentinel).
  Class (1): `t2` true, `t3` counts the equal/unequal neighbours that are not `q`.  Class (2): `t3` true.
  Class (3): `t2` true, `t3` = "the window contains `q` (an edge entry) or the block passes the test".

Proved once, for every `N`, `Q`, `P` and every start test `S` and end test `E` (Part A, B):
* `card_wordsB`: words of length `m + 2` valid for `Q`, `P`, with first pair passing `S` and last pair passing
  `E` number `∑_a ∑_b [S a b] HB m a b` (`HB` = the transfer recursion with the end test in its base case);
* `card_eq_dotB`: this is `uS · M_V^m vE` over the VALID states (`QVValid.mkMV`), `vE` / `uS` = end / start test;
* `bnd_sound`: a passing `Cert.check` on `(mkMV, vE, uS)` gives every claimed recurrence and every listed term.
Part C: rows are letters (`finFunctionFinEquiv`, base `q`), the top and bottom sentinel row is the code `q ^ k`,
`rule_iffL`: `LocRule t2 t3 A ↔ BValid ...` with `S = P3 (q^k)` (first row) and `E = P3 _ _ (q^k)` (last row),
hence `cntL_eq_dot` and `loc_sound` for the array count itself.  No `sorry`, no native code.
-/

set_option autoImplicit false

namespace QVLocal
open Finset QVStrip

/-! ## Part A: words with a window-2 rule, a window-3 rule, a start test and an end test -/

section bnd
variable (N : ℕ) (Q : ℕ → ℕ → Bool) (P : ℕ → ℕ → ℕ → Bool) (S E : ℕ → ℕ → Bool)

/-- `HB m a b` = number of `Q`, `P`-valid words of length `m + 2` starting `a, b` whose last pair passes `E` -/
def HB : ℕ → ℕ → ℕ → ℕ
  | 0, a, b => if Q a b = true ∧ E a b = true then 1 else 0
  | m + 1, a, b => if Q a b = true then ∑ c ∈ range N, (if P a b c = true then HB m b c else 0) else 0

theorem HB_zero (a b : ℕ) : HB N Q P E 0 a b = if Q a b = true ∧ E a b = true then 1 else 0 := by
  first
  | rfl
  | simp [HB]

theorem HB_succ (m a b : ℕ) :
    HB N Q P E (m + 1) a b =
      if Q a b = true then ∑ c ∈ range N, (if P a b c = true then HB N Q P E m b c else 0) else 0 := by
  first
  | rfl
  | simp [HB]

theorem HB_notQ (n a b : ℕ) (h : ¬ Q a b = true) : HB N Q P E n a b = 0 := by
  cases n with
  | zero => rw [HB_zero, if_neg (fun h' => h h'.1)]
  | succ m => rw [HB_succ, if_neg h]

/-- the end test on the last pair of a word of length `m + 2` -/
def lastOK {m : ℕ} (w : Fin (m + 1 + 1) → Fin N) : Prop :=
  E (w ⟨m, by omega⟩).val (w ⟨m + 1, by omega⟩).val = true

/-- valid for `Q` and `P`, first pair passing `S`, last pair passing `E` -/
def BValid {m : ℕ} (w : Fin (m + 1 + 1) → Fin N) : Prop :=
  WValid N Q P w ∧ S (w ⟨0, by omega⟩).val (w ⟨0 + 1, by omega⟩).val = true ∧ lastOK N E w

theorem lastOK_cons {m : ℕ} (a : Fin N) (v : Fin (m + 1 + 1) → Fin N) :
    lastOK N E (Fin.cons a v : Fin (m + 1 + 1 + 1) → Fin N) ↔ lastOK N E v := by
  unfold lastOK
  rw [cons_succ', cons_succ']

open Classical in
theorem count_fromB (m : ℕ) : ∀ (a b : Fin N),
    (∑ w : Fin m → Fin N,
      if (WValid N Q P (Fin.cons a (Fin.cons b w) : Fin (m + 1 + 1) → Fin N) ∧
          lastOK N E (Fin.cons a (Fin.cons b w) : Fin (m + 1 + 1) → Fin N)) then 1 else 0) =
      HB N Q P E m a.val b.val := by
  induction m with
  | zero =>
    intro a b
    have key : ∀ w : Fin 0 → Fin N,
        (if (WValid N Q P (Fin.cons a (Fin.cons b w) : Fin (0 + 1 + 1) → Fin N) ∧
          lastOK N E (Fin.cons a (Fin.cons b w) : Fin (0 + 1 + 1) → Fin N)) then 1 else 0) =
          HB N Q P E 0 a.val b.val := by
      intro w
      have e0 := valid_two N Q P (Fin.cons a (Fin.cons b w) : Fin (0 + 1 + 1) → Fin N)
      rw [cons_zero', cons_succ', cons_zero'] at e0
      have e1 : lastOK N E (Fin.cons a (Fin.cons b w) : Fin (0 + 1 + 1) → Fin N) ↔ E a.val b.val = true := by
        unfold lastOK
        rw [cons_zero', cons_succ', cons_zero']
      rw [HB_zero]
      by_cases h : Q a.val b.val = true ∧ E a.val b.val = true
      · rw [if_pos h, if_pos (And.intro (e0.mpr h.1) (e1.mpr h.2))]
      · rw [if_neg h, if_neg (fun hv => h (And.intro (e0.mp hv.1) (e1.mp hv.2)))]
    first
    | (rw [Fintype.sum_unique]; exact key _)
    | (rw [Finset.univ_unique, Finset.sum_singleton]; exact key _)
  | succ m ih =>
    intro a b
    rw [sum_cons N]
    have key : ∀ c : Fin N,
        (∑ w : Fin m → Fin N,
          if (WValid N Q P (Fin.cons a (Fin.cons b (Fin.cons c w)) : Fin (m + 1 + 1 + 1) → Fin N) ∧
            lastOK N E (Fin.cons a (Fin.cons b (Fin.cons c w)) : Fin (m + 1 + 1 + 1) → Fin N)) then 1 else 0) =
          if (Q a.val b.val = true ∧ P a.val b.val c.val = true) then HB N Q P E m b.val c.val else 0 := by
      intro c
      rw [← ih b c]
      by_cases hc : (Q a.val b.val = true ∧ P a.val b.val c.val = true)
      · rw [if_pos hc]
        apply Finset.sum_congr rfl
        intro w _
        by_cases hv : (WValid N Q P (Fin.cons b (Fin.cons c w) : Fin (m + 1 + 1) → Fin N) ∧
            lastOK N E (Fin.cons b (Fin.cons c w) : Fin (m + 1 + 1) → Fin N))
        · rw [if_pos hv, if_pos (And.intro ((valid_cons3 N Q P a b c w).mpr ⟨hc, hv.1⟩)
            ((lastOK_cons N E a (Fin.cons b (Fin.cons c w))).mpr hv.2))]
        · rw [if_neg hv, if_neg (fun h => hv (And.intro ((valid_cons3 N Q P a b c w).mp h.1).2
            ((lastOK_cons N E a (Fin.cons b (Fin.cons c w))).mp h.2)))]
      · rw [if_neg hc]
        apply Finset.sum_eq_zero
        intro w _
        rw [if_neg (fun h => hc ((valid_cons3 N Q P a b c w).mp h.1).1)]
    first
    | rw [Finset.sum_congr rfl (fun c _ => key c)]
    | simp only [key]
    rw [HB_succ]
    by_cases hq : Q a.val b.val = true
    · rw [if_pos hq, ← Fin.sum_univ_eq_sum_range
        (fun c => if P a.val b.val c = true then HB N Q P E m b.val c else 0) N]
      apply Finset.sum_congr rfl
      intro c _
      by_cases hp : P a.val b.val c.val = true <;> simp [hq, hp]
    · rw [if_neg hq]
      apply Finset.sum_eq_zero
      intro c _
      simp [hq]

open Classical in
/-- THE COUNTING LEMMA with boundary tests -/
theorem card_wordsB (m : ℕ) :
    Fintype.card {w : Fin (m + 1 + 1) → Fin N // BValid N Q P S E w} =
      ∑ a ∈ range N, ∑ b ∈ range N, (if S a b = true then HB N Q P E m a b else 0) := by
  rw [Fintype.card_subtype, Finset.card_filter, sum_cons N]
  rw [← Fin.sum_univ_eq_sum_range (fun a => ∑ b ∈ range N, (if S a b = true then HB N Q P E m a b else 0)) N]
  apply Finset.sum_congr rfl
  intro a _
  rw [sum_cons N, ← Fin.sum_univ_eq_sum_range (fun b => if S a.val b = true then HB N Q P E m a.val b else 0) N]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hS : S a.val b.val = true
  · rw [if_pos hS, ← count_fromB N Q P E m a b]
    apply Finset.sum_congr rfl
    intro w _
    have hiff : BValid N Q P S E (Fin.cons a (Fin.cons b w) : Fin (m + 1 + 1) → Fin N) ↔
        (WValid N Q P (Fin.cons a (Fin.cons b w) : Fin (m + 1 + 1) → Fin N) ∧
          lastOK N E (Fin.cons a (Fin.cons b w) : Fin (m + 1 + 1) → Fin N)) := by
      unfold BValid
      rw [cons_zero', cons_succ', cons_zero']
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hS, h.2⟩⟩
    by_cases hv : BValid N Q P S E (Fin.cons a (Fin.cons b w) : Fin (m + 1 + 1) → Fin N)
    · rw [if_pos hv, if_pos (hiff.mp hv)]
    · rw [if_neg hv, if_neg (fun h => hv (hiff.mpr h))]
  · rw [if_neg hS]
    apply Finset.sum_eq_zero
    intro w _
    rw [if_neg]
    intro hv
    unfold BValid at hv
    rw [cons_zero', cons_succ', cons_zero'] at hv
    exact hS hv.2.1

/-! ## Part B: the valid-state matrix with end vector `vE` and readout `uS` -/

/-- start vector: the end test on the valid states -/
def vE : List ℤ := (QVValid.states N Q).map (fun s => if E (s / N) (s % N) = true then 1 else 0)

/-- readout vector: the start test on the valid states -/
def uS : List ℤ := (QVValid.states N Q).map (fun s => if S (s / N) (s % N) = true then 1 else 0)

theorem stepB (n s : ℕ) (hs : s ∈ QVValid.states N Q) :
    ((QVValid.states N Q).map (fun t => QVValid.ent N Q P s t * (HB N Q P E n (t / N) (t % N) : ℤ))).sum =
      (HB N Q P E (n + 1) (s / N) (s % N) : ℤ) := by
  obtain ⟨hq, hlt⟩ := QVValid.mem_states N Q s hs
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp at hlt
    · exact h
  rw [QVValid.sum_states, sum_pairs N _ N, HB_succ, if_pos hq, Nat.cast_sum]
  rw [Finset.sum_eq_single (s % N)]
  · apply Finset.sum_congr rfl
    intro c hc
    have hc' := mem_range.mp hc
    obtain ⟨h1, h2⟩ := divmod N (s % N) c hc'
    try beta_reduce
    rw [h1, h2]
    by_cases hQ : Q (s % N) c = true
    · unfold QVValid.ent
      by_cases hP : P (s / N) (s % N) c = true
      · rw [if_pos hQ, if_pos ((QVValid.mem_tgt N Q P _ _ c hc').mpr ⟨hQ, hP⟩), if_pos hP]
        simp
      · rw [if_pos hQ, if_neg (fun h => hP ((QVValid.mem_tgt N Q P _ _ c hc').mp h).2), if_neg hP]
        simp
    · rw [if_neg hQ, HB_notQ N Q P E n _ _ hQ]
      simp
  · intro b _ hne
    apply Finset.sum_eq_zero
    intro c hc
    obtain ⟨h1, h2⟩ := divmod N b c (mem_range.mp hc)
    try beta_reduce
    rw [h1, h2]
    unfold QVValid.ent
    rw [if_neg (QVValid.not_mem_tgt N Q P _ _ _ c (mem_range.mp hc) hne)]
    simp
  · intro h
    exact absurd (mem_range.mpr (Nat.mod_lt s hN)) h

theorem pwB (n : ℕ) :
    QVOEIS.pw (QVValid.mkMV N Q P) n (vE N Q E) =
      (QVValid.states N Q).map (fun t => (HB N Q P E n (t / N) (t % N) : ℤ)) := by
  induction n with
  | zero =>
    show vE N Q E = _
    unfold vE
    first
    | refine List.map_congr_left (fun t ht => ?_)
    | refine List.map_inj_left.mpr (fun t ht => ?_)
    rw [HB_zero]
    have hq := (QVValid.mem_states N Q t ht).1
    by_cases he : E (t / N) (t % N) = true
    · rw [if_pos he, if_pos (And.intro hq he)]
      simp
    · rw [if_neg he, if_neg (fun h => he h.2)]
      simp
  | succ n ih =>
    show QVOEIS.mulVec (QVValid.mkMV N Q P) (QVOEIS.pw (QVValid.mkMV N Q P) n (vE N Q E)) = _
    rw [ih]
    unfold QVOEIS.mulVec QVValid.mkMV
    rw [List.map_map]
    first
    | refine List.map_congr_left (fun s hs => ?_)
    | refine List.map_inj_left.mpr (fun s hs => ?_)
    try simp only [Function.comp_apply]
    rw [QVValid.dot_map_map, stepB N Q P E n s hs]

theorem dotB (n : ℕ) :
    QVOEIS.dot (uS N Q S) (QVOEIS.pw (QVValid.mkMV N Q P) n (vE N Q E)) =
      ∑ a ∈ range N, ∑ b ∈ range N, (if S a b = true then (HB N Q P E n a b : ℤ) else 0) := by
  rw [pwB, uS, QVValid.dot_map_map, QVValid.sum_states, sum_pairs N _ N]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b hb
  obtain ⟨h1, h2⟩ := divmod N a b (mem_range.mp hb)
  try beta_reduce
  rw [h1, h2]
  by_cases hQ : Q a b = true
  · rw [if_pos hQ]
    by_cases hS : S a b = true
    · simp [hS]
    · simp [hS]
  · rw [if_neg hQ, HB_notQ N Q P E n a b hQ]
    simp

open Classical in
theorem card_eq_dotB (m : ℕ) :
    (Fintype.card {w : Fin (m + 1 + 1) → Fin N // BValid N Q P S E w} : ℤ) =
      QVOEIS.dot (uS N Q S) (QVOEIS.pw (QVValid.mkMV N Q P) m (vE N Q E)) := by
  rw [dotB, card_wordsB, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hS : S a b = true <;> simp [hS]

theorem bnd_eq_cert (c : ℕ → ℕ) (n0 : ℕ)
    (hc : ∀ m, (c (m + n0) : ℤ) = QVOEIS.dot (uS N Q S) (QVOEIS.pw (QVValid.mkMV N Q P) m (vE N Q E)))
    (C : QVOEIS.Cert) (hM : C.M = QVValid.mkMV N Q P) (hv : C.v = vE N Q E) (hu : C.u = uS N Q S)
    (hn0 : C.n0 = n0) (n : ℕ) (hn : n0 ≤ n) : (c n : ℤ) = C.a n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + n0 := ⟨n - n0, by omega⟩
  unfold QVOEIS.Cert.a
  rw [hn0, if_neg (by omega), Nat.add_sub_cancel, hM, hv, hu, hc]

/-- a passing check gives every claimed relation (from a start index past `n0`) and every listed term -/
theorem bnd_sound (c : ℕ → ℕ) (n0 : ℕ)
    (hc : ∀ m, (c (m + n0) : ℤ) = QVOEIS.dot (uS N Q S) (QVOEIS.pw (QVValid.mkMV N Q P) m (vE N Q E)))
    (C : QVOEIS.Cert) (K : ℕ) (claims : List QVOEIS.Claim) (off : ℕ) (data : List ℤ)
    (hM : C.M = QVValid.mkMV N Q P) (hv : C.v = vE N Q E) (hu : C.u = uS N Q S)
    (hn0 : C.n0 = n0) (hoff : n0 ≤ off) (h : C.check K claims off data = true) :
    (∀ cl, cl ∈ claims → cl.ρ.length + n0 ≤ cl.start + 1 → ∀ n, cl.start ≤ n →
        QVOEIS.resid cl.ρ (fun n => (c n : ℤ)) n = 0) ∧
    (∀ i, i < data.length → (c (off + i) : ℤ) = QVOEIS.nth data i) := by
  obtain ⟨hcl, hdata⟩ := QVOEIS.Cert.sound C K claims off data h
  refine ⟨fun cl hmem hlen n hn => ?_, fun i hi => ?_⟩
  · have hr : QVOEIS.resid cl.ρ (fun n => (c n : ℤ)) n = QVOEIS.resid cl.ρ C.a n := by
      unfold QVOEIS.resid
      apply QVOEIS.lsum_congr
      intro j hj
      exact bnd_eq_cert N Q P S E c n0 hc C hM hv hu hn0 (n - j) (by omega)
    rw [hr]
    exact hcl cl hmem n hn
  · rw [bnd_eq_cert N Q P S E c n0 hc C hM hv hu hn0 (off + i) (by omega)]
    exact hdata i hi

end bnd

/-! ## Part C: arrays over `0..q-1` with a local rule (`q` = outside the array) -/

/-- digit `c - 1` (base `q`) of the row code `x`, padded: `q` for `c = 0`, for `c > k`, and for the sentinel `x = q ^ k` -/
def dg (q k x : ℕ) : ℕ → ℕ
  | 0 => q
  | c + 1 => if x < q ^ k ∧ c < k then x / q ^ c % q else q

/-- the 3 X 3 window at padded columns `j .. j + 2` of three row codes -/
def w3 (q k x y z j : ℕ) : List ℕ :=
  [dg q k x j, dg q k x (j + 1), dg q k x (j + 1 + 1), dg q k y j, dg q k y (j + 1), dg q k y (j + 1 + 1),
    dg q k z j, dg q k z (j + 1), dg q k z (j + 1 + 1)]

/-- the 2 X 2 block at real columns `j, j + 1` of two row codes -/
def w2 (q k x y j : ℕ) : List ℕ := [dg q k x (j + 1), dg q k x (j + 1 + 1), dg q k y (j + 1), dg q k y (j + 1 + 1)]

/-- window-2 test on row codes: every 2 X 2 block of the two rows passes `t2` -/
def Q2 (q k : ℕ) (t2 : List ℕ → Bool) (x y : ℕ) : Bool :=
  decide (∀ j, j < k → j + 1 < k → t2 (w2 q k x y j) = true)

/-- window-3 test on row codes: every entry of the middle row has its 3 X 3 neighbourhood passing `t3` -/
def P3 (q k : ℕ) (t3 : List ℕ → Bool) (x y z : ℕ) : Bool :=
  decide (∀ j, j < k → t3 (w3 q k x y z j) = true)

section arr
variable {q R k : ℕ}

/-- padded entry: `pe A (i + 1) (j + 1)` is entry `(i, j)` of `A`; `q` outside the array -/
def pe (A : Fin R → Fin k → Fin q) : ℕ → ℕ → ℕ
  | 0, _ => q
  | _ + 1, 0 => q
  | a + 1, b + 1 => if h : a < R ∧ b < k then ((A ⟨a, h.1⟩ ⟨b, h.2⟩ : Fin q) : ℕ) else q

/-- the 3 X 3 neighbourhood of entry `(i, j)`, row by row, top-left first (`q` for cells outside the array) -/
def win3 (A : Fin R → Fin k → Fin q) (i j : ℕ) : List ℕ :=
  [pe A i j, pe A i (j + 1), pe A i (j + 1 + 1), pe A (i + 1) j, pe A (i + 1) (j + 1), pe A (i + 1) (j + 1 + 1),
    pe A (i + 1 + 1) j, pe A (i + 1 + 1) (j + 1), pe A (i + 1 + 1) (j + 1 + 1)]

/-- the 2 X 2 subblock with top-left entry `(i, j)`: top-left, top-right, bottom-left, bottom-right -/
def win2 (A : Fin R → Fin k → Fin q) (i j : ℕ) : List ℕ :=
  [pe A (i + 1) (j + 1), pe A (i + 1) (j + 1 + 1), pe A (i + 1 + 1) (j + 1), pe A (i + 1 + 1) (j + 1 + 1)]

/-- THE RULE: every 2 X 2 subblock passes `t2`, every entry's 3 X 3 neighbourhood passes `t3` -/
def LocRule (t2 t3 : List ℕ → Bool) (A : Fin R → Fin k → Fin q) : Prop :=
  (∀ i j, i + 1 < R → j + 1 < k → t2 (win2 A i j) = true) ∧ (∀ i j, i < R → j < k → t3 (win3 A i j) = true)

/-- padded row code: `rc A (i + 1)` is the code of row `i`; the sentinel `q ^ k` outside -/
def rc (A : Fin R → Fin k → Fin q) : ℕ → ℕ
  | 0 => q ^ k
  | a + 1 => if h : a < R then (finFunctionFinEquiv (A ⟨a, h⟩) : ℕ) else q ^ k

theorem dig_row (r : Fin k → Fin q) (j : Fin k) :
    ((r j : Fin q) : ℕ) = (finFunctionFinEquiv r : ℕ) / q ^ (j : ℕ) % q := by
  have h : (finFunctionFinEquiv.symm (finFunctionFinEquiv r)) j = r j := by rw [Equiv.symm_apply_apply]
  rw [← h]
  first
  | rfl
  | simp [finFunctionFinEquiv_symm_apply_val]

theorem rc_succ (A : Fin R → Fin k → Fin q) (i : ℕ) (h : i < R) :
    rc A (i + 1) = (finFunctionFinEquiv (A ⟨i, h⟩) : ℕ) := by
  show (if h' : i < R then (finFunctionFinEquiv (A ⟨i, h'⟩) : ℕ) else q ^ k) = _
  rw [dif_pos h]

theorem rc_out (A : Fin R → Fin k → Fin q) : rc A (R + 1) = q ^ k := by
  show (if h' : R < R then (finFunctionFinEquiv (A ⟨R, h'⟩) : ℕ) else q ^ k) = _
  rw [dif_neg (Nat.lt_irrefl R)]

theorem pe_eq (A : Fin R → Fin k → Fin q) (a b : ℕ) : pe A a b = dg q k (rc A a) b := by
  cases a with
  | zero =>
    cases b with
    | zero => rfl
    | succ b =>
      show q = (if q ^ k < q ^ k ∧ b < k then q ^ k / q ^ b % q else q)
      rw [if_neg (fun h => Nat.lt_irrefl _ h.1)]
  | succ a =>
    cases b with
    | zero => rfl
    | succ b =>
      by_cases ha : a < R
      · rw [rc_succ A a ha]
        show (if h : a < R ∧ b < k then ((A ⟨a, h.1⟩ ⟨b, h.2⟩ : Fin q) : ℕ) else q) =
          (if (finFunctionFinEquiv (A ⟨a, ha⟩) : ℕ) < q ^ k ∧ b < k then
            (finFunctionFinEquiv (A ⟨a, ha⟩) : ℕ) / q ^ b % q else q)
        by_cases hb : b < k
        · rw [dif_pos (And.intro ha hb), if_pos (And.intro (finFunctionFinEquiv (A ⟨a, ha⟩)).isLt hb)]
          exact dig_row (A ⟨a, ha⟩) ⟨b, hb⟩
        · rw [dif_neg (fun h => hb h.2), if_neg (fun h => hb h.2)]
      · have hr : rc A (a + 1) = q ^ k := by
          show (if h' : a < R then (finFunctionFinEquiv (A ⟨a, h'⟩) : ℕ) else q ^ k) = _
          rw [dif_neg ha]
        rw [hr]
        show (if h : a < R ∧ b < k then ((A ⟨a, h.1⟩ ⟨b, h.2⟩ : Fin q) : ℕ) else q) =
          (if q ^ k < q ^ k ∧ b < k then q ^ k / q ^ b % q else q)
        rw [dif_neg (fun h => ha h.1), if_neg (fun h => Nat.lt_irrefl _ h.1)]

theorem win3_eq (A : Fin R → Fin k → Fin q) (i j : ℕ) :
    win3 A i j = w3 q k (rc A i) (rc A (i + 1)) (rc A (i + 1 + 1)) j := by
  unfold win3 w3
  simp only [pe_eq]

theorem win2_eq (A : Fin R → Fin k → Fin q) (i j : ℕ) :
    win2 A i j = w2 q k (rc A (i + 1)) (rc A (i + 1 + 1)) j := by
  unfold win2 w2
  simp only [pe_eq]

/-- the rule on the array IS the bounded word rule on its row codes -/
theorem rule_iffL (t2 t3 : List ℕ → Bool) {m : ℕ} (A : Fin (m + 1 + 1) → Fin k → Fin q) :
    LocRule t2 t3 A ↔ BValid (q ^ k) (Q2 q k t2) (P3 q k t3) (P3 q k t3 (q ^ k)) (fun x y => P3 q k t3 x y (q ^ k))
      (fun i => finFunctionFinEquiv (A i)) := by
  have r1 : ∀ i (h : i < m + 1 + 1), rc A (i + 1) = (finFunctionFinEquiv (A ⟨i, h⟩) : ℕ) :=
    fun i h => rc_succ A i h
  have rE : rc A (m + 1 + 1 + 1) = q ^ k := rc_out A
  have r0 : rc A 0 = q ^ k := rfl
  unfold LocRule BValid WValid lastOK
  constructor
  · rintro ⟨h2, h3⟩
    refine ⟨⟨fun i hi => ?_, fun i hi => ?_⟩, ?_, ?_⟩
    · have hx : ∀ j, j < k → j + 1 < k → t2 (w2 q k (rc A (i + 1)) (rc A (i + 1 + 1)) j) = true := by
        intro j _ hj
        rw [← win2_eq]
        exact h2 i j hi hj
      rw [r1 i (by omega), r1 (i + 1) hi] at hx
      simp only [Q2, decide_eq_true_eq]
      exact hx
    · simp only [P3, decide_eq_true_eq]
      intro j hj
      have hx := h3 (i + 1) j (by omega) hj
      rw [win3_eq, r1 i (by omega), r1 (i + 1) (by omega), r1 (i + 1 + 1) hi] at hx
      exact hx
    · simp only [P3, decide_eq_true_eq]
      intro j hj
      have hx := h3 0 j (by omega) hj
      rw [win3_eq, r0, r1 0 (by omega), r1 (0 + 1) (by omega)] at hx
      exact hx
    · simp only [P3, decide_eq_true_eq]
      intro j hj
      have hx := h3 (m + 1) j (by omega) hj
      rw [win3_eq, r1 m (by omega), r1 (m + 1) (by omega), rE] at hx
      exact hx
  · rintro ⟨⟨hQ, hP⟩, hS, hE⟩
    refine ⟨fun i j hi hj => ?_, fun i j hi hj => ?_⟩
    · have hx := hQ i hi
      simp only [Q2, decide_eq_true_eq] at hx
      rw [win2_eq, r1 i (by omega), r1 (i + 1) hi]
      exact hx j (by omega) hj
    · rw [win3_eq]
      cases i with
      | zero =>
        simp only [P3, decide_eq_true_eq] at hS
        rw [r0, r1 0 (by omega), r1 (0 + 1) (by omega)]
        exact hS j hj
      | succ i =>
        rcases Nat.lt_or_ge (i + 1 + 1) (m + 1 + 1) with hlt | hge
        · have hx := hP i hlt
          simp only [P3, decide_eq_true_eq] at hx
          rw [r1 i (by omega), r1 (i + 1) (by omega), r1 (i + 1 + 1) hlt]
          exact hx j hj
        · obtain rfl : i = m := by omega
          simp only [P3, decide_eq_true_eq] at hE
          first
          | (rw [r1 i (by omega), r1 (i + 1) (by omega), rE]; exact hE j hj)
          | (rw [r1 m (by omega), r1 (m + 1) (by omega), rE]; exact hE j hj)

end arr

open Classical in
/-- the number of `R X k` arrays over `0..q-1` obeying `LocRule t2 t3` -/
noncomputable def cntL (q : ℕ) (t2 t3 : List ℕ → Bool) (k R : ℕ) : ℕ :=
  Fintype.card {A : Fin R → Fin k → Fin q // LocRule t2 t3 A}

open Classical in
theorem cntL_eq_dot (q k : ℕ) (t2 t3 : List ℕ → Bool) (m : ℕ) :
    (cntL q t2 t3 k (m + 1 + 1) : ℤ) =
      QVOEIS.dot (uS (q ^ k) (Q2 q k t2) (P3 q k t3 (q ^ k)))
        (QVOEIS.pw (QVValid.mkMV (q ^ k) (Q2 q k t2) (P3 q k t3)) m
          (vE (q ^ k) (Q2 q k t2) (fun x y => P3 q k t3 x y (q ^ k)))) := by
  rw [← card_eq_dotB]
  unfold cntL
  congr 1
  first
  | exact Fintype.card_congr
      (Equiv.subtypeEquiv (Equiv.piCongrRight fun _ => finFunctionFinEquiv) (fun A => rule_iffL t2 t3 A))
  | exact Fintype.card_congr
      (Equiv.subtypeEquiv (Equiv.arrowCongr (Equiv.refl _) finFunctionFinEquiv) (fun A => rule_iffL t2 t3 A))

/-- THE TEMPLATE THEOREM: for any count `c` with `c (m + n0)` = the number of `(m + 2) X k` arrays obeying the
    local rule, a passing kernel check gives every claimed recurrence and every listed term FOR `c` -/
theorem loc_sound (q k : ℕ) (t2 t3 : List ℕ → Bool) (c : ℕ → ℕ) (n0 : ℕ)
    (hc : ∀ m, c (m + n0) = cntL q t2 t3 k (m + 1 + 1))
    (C : QVOEIS.Cert) (K : ℕ) (claims : List QVOEIS.Claim) (off : ℕ) (data : List ℤ)
    (hM : C.M = QVValid.mkMV (q ^ k) (Q2 q k t2) (P3 q k t3))
    (hv : C.v = vE (q ^ k) (Q2 q k t2) (fun x y => P3 q k t3 x y (q ^ k)))
    (hu : C.u = uS (q ^ k) (Q2 q k t2) (P3 q k t3 (q ^ k)))
    (hn0 : C.n0 = n0) (hoff : n0 ≤ off) (h : C.check K claims off data = true) :
    (∀ cl, cl ∈ claims → cl.ρ.length + n0 ≤ cl.start + 1 → ∀ n, cl.start ≤ n →
        QVOEIS.resid cl.ρ (fun n => (c n : ℤ)) n = 0) ∧
    (∀ i, i < data.length → (c (off + i) : ℤ) = QVOEIS.nth data i) :=
  bnd_sound (q ^ k) (Q2 q k t2) (P3 q k t3) (P3 q k t3 (q ^ k)) (fun x y => P3 q k t3 x y (q ^ k)) c n0
    (fun m => by rw [hc m]; exact cntL_eq_dot q k t2 t3 m) C K claims off data hM hv hu hn0 hoff h

end QVLocal
