import QVStrip

/-!
# QVValid: the strip transfer matrix over VALID STATES ONLY (D3 step 54, 12 Dec 2026)

`QVStrip.mkM` is the dense `N^2 X N^2` matrix on all ordered letter pairs; at width 5 (`N = 32`) that is 1024 X 1024
and the kernel builds died at 3.9-7 GB.  Here, proved once for every `N`, `Q`, `P`:

* `states`: the valid states only, the codes `a * N + b` of the pairs passing `Q`, in increasing order.
* `tgt a b`: the successor codes `b * N + c` of state `(a, b)` (letters `c` with `Q b c` and `P a b c`): the sparse
  transfer relation, `N` tests per state instead of `N^2`.
* `mkMV`: the transfer matrix restricted to valid states (entry `(s, t)` is `1` iff `t ∈ tgt s`); `vV`: all ones.
* `pwV`: `M_V^n v_V` IS the list of the walk counts `H n a b` over the valid states (the valid-state walks).
* `dense_eq_valid`: `u · M^n v` (dense, `QVStrip.card_eq_dot`) `= v_V · M_V^n v_V`; so every count already proved
  equal to the dense readout (`QVStrip.cnt_eq_dot`, `QVAvoid.cntA_eq_dot`) is the valid-state readout.
* `valid_eq_cert`, `valid_sound`: a passing `Cert.check` on `(mkMV, vV, vV)` gives every claimed recurrence and every
  listed term for the count itself.
* `densify`: the explicit sparse `(i, j)` pairs as dense rows (checked equal to `mkMV` per instance).
No `sorry`, no native code.
-/

set_option autoImplicit false

namespace QVValid
open Finset QVStrip

section valid
variable (N : ℕ) (Q : ℕ → ℕ → Bool) (P : ℕ → ℕ → ℕ → Bool)

/-- the valid states: codes `a * N + b` of the letter pairs passing `Q`, increasing -/
def states : List ℕ := (List.range (N * N)).filter (fun s => Q (s / N) (s % N))

/-- successor codes of state `(a, b)`: `b * N + c` with `Q b c` and `P a b c` -/
def tgt (a b : ℕ) : List ℕ := ((List.range N).filter (fun c => Q b c && P a b c)).map (fun c => b * N + c)

/-- matrix entry on valid states -/
def ent (s t : ℕ) : ℤ := if t ∈ tgt N Q P (s / N) (s % N) then 1 else 0

/-- the transfer matrix over valid states only, `|states| X |states|` -/
def mkMV : List (List ℤ) := (states N Q).map (fun s => (states N Q).map (fun t => ent N Q P s t))

/-- start and readout vector: all ones on the valid states -/
def vV : List ℤ := (states N Q).map (fun _ => 1)

theorem H_notQ (n a b : ℕ) (h : ¬ Q a b = true) : H N Q P n a b = 0 := by
  cases n with
  | zero => rw [H_zero, if_neg h]
  | succ m => rw [H_succ, if_neg h]

theorem dot_map_map (f g : ℕ → ℤ) : ∀ L : List ℕ,
    QVOEIS.dot (L.map f) (L.map g) = (L.map (fun t => f t * g t)).sum
  | [] => by first | rfl | simp [QVOEIS.dot]
  | t :: L => by
      simp only [List.map_cons, List.sum_cons, QVOEIS.dot]
      rw [dot_map_map f g L]

theorem sum_filter_range (p : ℕ → Bool) (g : ℕ → ℤ) : ∀ M : ℕ,
    (((List.range M).filter p).map g).sum = ∑ t ∈ range M, if p t = true then g t else 0
  | 0 => by simp
  | M + 1 => by
      rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, sum_filter_range p g M,
        Finset.sum_range_succ]
      by_cases h : p M = true
      · simp [List.filter, h]
      · simp [List.filter, h]

theorem sum_states (g : ℕ → ℤ) :
    ((states N Q).map g).sum = ∑ t ∈ range (N * N), if Q (t / N) (t % N) = true then g t else 0 := by
  unfold states
  exact sum_filter_range (fun s => Q (s / N) (s % N)) g (N * N)

theorem mem_states (s : ℕ) (h : s ∈ states N Q) : Q (s / N) (s % N) = true ∧ s < N * N := by
  unfold states at h
  have h' := List.mem_filter.mp h
  exact ⟨h'.2, List.mem_range.mp h'.1⟩

theorem pair_inj (b c b' c' : ℕ) (hc : c < N) (hc' : c' < N) (h : b * N + c = b' * N + c') : b = b' ∧ c = c' := by
  have h1 := divmod N b c hc
  have h2 := divmod N b' c' hc'
  rw [h] at h1
  exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩

theorem mem_tgt (a b c : ℕ) (hc : c < N) : b * N + c ∈ tgt N Q P a b ↔ (Q b c = true ∧ P a b c = true) := by
  unfold tgt
  rw [List.mem_map]
  constructor
  · rintro ⟨c', hc', he⟩
    have hm := List.mem_filter.mp hc'
    have hcc := (pair_inj N b c' b c (List.mem_range.mp hm.1) hc he).2
    subst hcc
    simpa [Bool.and_eq_true] using hm.2
  · rintro ⟨h1, h2⟩
    exact ⟨c, List.mem_filter.mpr ⟨List.mem_range.mpr hc, by simp [h1, h2]⟩, rfl⟩

theorem not_mem_tgt (a b b' c : ℕ) (hc : c < N) (hne : b' ≠ b) : b' * N + c ∉ tgt N Q P a b := by
  unfold tgt
  rw [List.mem_map]
  rintro ⟨c', hc', he⟩
  exact hne (pair_inj N b c' b' c (List.mem_range.mp (List.mem_filter.mp hc').1) hc he).1.symm

/-- one transfer step over valid states is the recursion `H` -/
theorem step (n s : ℕ) (hs : s ∈ states N Q) :
    ((states N Q).map (fun t => ent N Q P s t * (H N Q P n (t / N) (t % N) : ℤ))).sum =
      (H N Q P (n + 1) (s / N) (s % N) : ℤ) := by
  obtain ⟨hq, hlt⟩ := mem_states N Q s hs
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp at hlt
    · exact h
  rw [sum_states, sum_pairs N _ N, H_succ, if_pos hq, Nat.cast_sum]
  rw [Finset.sum_eq_single (s % N)]
  · apply Finset.sum_congr rfl
    intro c hc
    have hc' := mem_range.mp hc
    obtain ⟨h1, h2⟩ := divmod N (s % N) c hc'
    try beta_reduce
    rw [h1, h2]
    by_cases hQ : Q (s % N) c = true
    · unfold ent
      by_cases hP : P (s / N) (s % N) c = true
      · rw [if_pos hQ, if_pos ((mem_tgt N Q P _ _ c hc').mpr ⟨hQ, hP⟩), if_pos hP]
        simp
      · rw [if_pos hQ, if_neg (fun h => hP ((mem_tgt N Q P _ _ c hc').mp h).2), if_neg hP]
        simp
    · rw [if_neg hQ, H_notQ N Q P n _ _ hQ]
      simp
  · intro b _ hne
    apply Finset.sum_eq_zero
    intro c hc
    obtain ⟨h1, h2⟩ := divmod N b c (mem_range.mp hc)
    try beta_reduce
    rw [h1, h2]
    unfold ent
    rw [if_neg (not_mem_tgt N Q P _ _ _ c (mem_range.mp hc) hne)]
    simp
  · intro h
    exact absurd (mem_range.mpr (Nat.mod_lt s hN)) h

/-- the valid-state walks: `M_V^n v_V` is the list of `H n a b` over the valid states -/
theorem pwV (n : ℕ) :
    QVOEIS.pw (mkMV N Q P) n (vV N Q) = (states N Q).map (fun t => (H N Q P n (t / N) (t % N) : ℤ)) := by
  induction n with
  | zero =>
    show vV N Q = _
    unfold vV
    first
    | refine List.map_congr_left (fun t ht => ?_)
    | refine List.map_inj_left.mpr (fun t ht => ?_)
    rw [H_zero, if_pos (mem_states N Q t ht).1]
    simp
  | succ n ih =>
    show QVOEIS.mulVec (mkMV N Q P) (QVOEIS.pw (mkMV N Q P) n (vV N Q)) = _
    rw [ih]
    unfold QVOEIS.mulVec mkMV
    rw [List.map_map]
    first
    | refine List.map_congr_left (fun s hs => ?_)
    | refine List.map_inj_left.mpr (fun s hs => ?_)
    try simp only [Function.comp_apply]
    rw [dot_map_map, step N Q P n s hs]

/-- the readout over valid states is the sum of all walk counts -/
theorem dotV (n : ℕ) :
    QVOEIS.dot (vV N Q) (QVOEIS.pw (mkMV N Q P) n (vV N Q)) = ∑ a ∈ range N, ∑ b ∈ range N, (H N Q P n a b : ℤ) := by
  rw [pwV, vV, dot_map_map, sum_states, sum_pairs N _ N]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b hb
  obtain ⟨h1, h2⟩ := divmod N a b (mem_range.mp hb)
  try beta_reduce
  rw [h1, h2]
  by_cases hQ : Q a b = true
  · rw [if_pos hQ]
    simp
  · rw [if_neg hQ, H_notQ N Q P n a b hQ]
    simp

/-- dense readout = valid-state readout, for every `n` -/
theorem dense_eq_valid (n : ℕ) :
    QVOEIS.dot (uL N) (QVOEIS.pw (mkM N Q P) n (v0 N Q)) =
      QVOEIS.dot (vV N Q) (QVOEIS.pw (mkMV N Q P) n (vV N Q)) := by
  rw [dot_pw, dotV]

end valid

/-- any count equal to the dense readout from `n0` on is `Cert.a` of a certificate on the valid-state matrix -/
theorem valid_eq_cert (N : ℕ) (Q : ℕ → ℕ → Bool) (P : ℕ → ℕ → ℕ → Bool) (c : ℕ → ℕ) (n0 : ℕ)
    (hc : ∀ m, (c (m + n0) : ℤ) = QVOEIS.dot (uL N) (QVOEIS.pw (mkM N Q P) m (v0 N Q)))
    (C : QVOEIS.Cert) (hM : C.M = mkMV N Q P) (hv : C.v = vV N Q) (hu : C.u = vV N Q) (hn0 : C.n0 = n0)
    (n : ℕ) (hn : n0 ≤ n) : (c n : ℤ) = C.a n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + n0 := ⟨n - n0, by omega⟩
  unfold QVOEIS.Cert.a
  rw [hn0, if_neg (by omega), Nat.add_sub_cancel, hM, hv, hu, hc, dense_eq_valid]

/-- a passing check on the valid-state certificate gives every claimed relation and every listed term FOR THE COUNT
    (offset-1 families, e.g. `QVStrip.cnt f k` with `QVStrip.cnt_eq_dot f k`) -/
theorem valid_sound (N : ℕ) (Q : ℕ → ℕ → Bool) (P : ℕ → ℕ → ℕ → Bool) (c : ℕ → ℕ)
    (hc : ∀ m, (c (m + 1) : ℤ) = QVOEIS.dot (uL N) (QVOEIS.pw (mkM N Q P) m (v0 N Q)))
    (C : QVOEIS.Cert) (K : ℕ) (claims : List QVOEIS.Claim) (off : ℕ) (data : List ℤ)
    (hM : C.M = mkMV N Q P) (hv : C.v = vV N Q) (hu : C.u = vV N Q)
    (hn0 : C.n0 = 1) (hoff : 1 ≤ off) (h : C.check K claims off data = true) :
    (∀ cl, cl ∈ claims → cl.ρ.length ≤ cl.start → ∀ n, cl.start ≤ n →
        QVOEIS.resid cl.ρ (fun n => (c n : ℤ)) n = 0) ∧
    (∀ i, i < data.length → (c (off + i) : ℤ) = QVOEIS.nth data i) := by
  obtain ⟨hcl, hdata⟩ := QVOEIS.Cert.sound C K claims off data h
  refine ⟨fun cl hmem hlen n hn => ?_, fun i hi => ?_⟩
  · have hr : QVOEIS.resid cl.ρ (fun n => (c n : ℤ)) n = QVOEIS.resid cl.ρ C.a n := by
      unfold QVOEIS.resid
      apply QVOEIS.lsum_congr
      intro j hj
      exact valid_eq_cert N Q P c 1 hc C hM hv hu hn0 (n - j) (by omega)
    rw [hr]
    exact hcl cl hmem n hn
  · rw [valid_eq_cert N Q P c 1 hc C hM hv hu hn0 (off + i) (by omega)]
    exact hdata i hi

/-- a dense 0/1 matrix from explicit sparse rows: row `i` has a `1` exactly at the indices listed in `E[i]`
    (the explicit `(i, j)` pairs of the generator; an instance proves `densify n E = mkMV N Q P` by one kernel check,
    in its own declaration, so the certificate check only reads the cheap literal form) -/
def densify (n : ℕ) (E : List (List ℕ)) : List (List ℤ) :=
  E.map (fun js => (List.range n).map (fun j => if j ∈ js then 1 else 0))

end QVValid
