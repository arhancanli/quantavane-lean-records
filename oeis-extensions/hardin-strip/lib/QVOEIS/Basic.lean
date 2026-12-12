set_option linter.deprecated false
/-
Quantavane lean-oeis lane: the bridging lemma, written once by hand (18 Nov 2026).

Plain Lean 4 core (no Mathlib).  Setting: an integer matrix `M` (dense rows), a start vector `v`, a
readout vector `u`, a start index `n0` and a list `early` of the terms before `n0`.  The sequence is

    a n = early[n]                    for n < n0
    a n = u · M^(n - n0) v            for n ≥ n0.

`Cert.check` is a Bool-valued finite computation.  When it returns `true` (shown per entry by the kernel,
`decide +kernel`), `Cert.sound` gives:
  * every claimed linear relation  Σ_{i ≤ d} ρ_i a(n - i) = 0  holds for ALL n ≥ its start s, and
  * the terms a(off), ..., a(off + len - 1) equal the listed data.
The proof of "for all n" is the window argument: the check verifies an annihilating relation of the Krylov
vectors, W(e + D) = Σ_{j<D} c_j W(e + j) with W(k) = M^k v (an exact vector identity), which makes every
residual R(n) = Σ_i ρ_i a(n - i) satisfy R(n + D) = Σ_j c_j R(n + j) once n ≥ n0 + e + d; the check then
verifies R = 0 on every n from s up to a full window of length D past that point, and induction does the rest.
No Cayley-Hamilton, no native code: every step is a kernel-checked computation or a lemma below.
-/

namespace QVOEIS

/-! ## Lists of integers as vectors -/

/-- entry `i` of a list of integers, `0` past the end -/
def nth : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => nth xs i

@[simp] theorem nth_nil (i : Nat) : nth [] i = 0 := by cases i <;> rfl
@[simp] theorem nth_cons_zero (x : Int) (xs : List Int) : nth (x :: xs) 0 = x := rfl
@[simp] theorem nth_cons_succ (x : Int) (xs : List Int) (i : Nat) : nth (x :: xs) (i + 1) = nth xs i := rfl

/-- `lsum [c_0, c_1, ...] f = Σ_j c_j * f j` -/
def lsum : List Int → (Nat → Int) → Int
  | [], _ => 0
  | c :: cs, f => c * f 0 + lsum cs (fun j => f (j + 1))

@[simp] theorem lsum_nil (f : Nat → Int) : lsum [] f = 0 := rfl
@[simp] theorem lsum_cons (c : Int) (cs : List Int) (f : Nat → Int) :
    lsum (c :: cs) f = c * f 0 + lsum cs (fun j => f (j + 1)) := rfl

theorem lsum_congr (cs : List Int) (f g : Nat → Int) (h : ∀ j, j < cs.length → f j = g j) :
    lsum cs f = lsum cs g := by
  induction cs generalizing f g with
  | nil => rfl
  | cons c cs ih =>
    simp only [lsum_cons]
    rw [h 0 (by simp), ih (fun j => f (j + 1)) (fun j => g (j + 1))
      (fun j hj => h (j + 1) (by simp; omega))]

theorem lsum_zero (cs : List Int) : lsum cs (fun _ => 0) = 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [lsum_cons, ih]; omega

theorem lsum_add (cs : List Int) (f g : Nat → Int) :
    lsum cs (fun j => f j + g j) = lsum cs f + lsum cs g := by
  induction cs generalizing f g with
  | nil => rfl
  | cons c cs ih =>
    simp only [lsum_cons]
    rw [ih (fun j => f (j + 1)) (fun j => g (j + 1)), Int.mul_add]
    omega

theorem lsum_sub (cs : List Int) (f g : Nat → Int) :
    lsum cs (fun j => f j - g j) = lsum cs f - lsum cs g := by
  induction cs generalizing f g with
  | nil => rfl
  | cons c cs ih =>
    simp only [lsum_cons]
    rw [ih (fun j => f (j + 1)) (fun j => g (j + 1)), Int.mul_sub]
    omega

theorem lsum_smul (cs : List Int) (k : Int) (f : Nat → Int) :
    lsum cs (fun j => k * f j) = k * lsum cs f := by
  induction cs generalizing f with
  | nil => simp
  | cons c cs ih =>
    simp only [lsum_cons]
    rw [ih (fun j => f (j + 1)), Int.mul_add, Int.mul_left_comm]

theorem lsum_swap (cs ps : List Int) (g : Nat → Nat → Int) :
    lsum cs (fun j => lsum ps (fun i => g i j)) = lsum ps (fun i => lsum cs (fun j => g i j)) := by
  induction cs generalizing g with
  | nil => simp [lsum_zero]
  | cons c cs ih =>
    simp only [lsum_cons]
    rw [ih (fun i j => g i (j + 1)), ← lsum_smul ps c, ← lsum_add]

/-! ## Dense matrices and the Krylov iterates -/

/-- dot product, zip form (fast in the kernel) -/
def dot : List Int → List Int → Int
  | [], _ => 0
  | _ :: _, [] => 0
  | c :: u, y :: x => c * y + dot u x

theorem dot_eq_lsum : ∀ (u x : List Int), dot u x = lsum u (nth x)
  | [], _ => rfl
  | c :: u, [] => by
      simp [dot, lsum_cons, nth_nil, lsum_zero]
  | c :: u, y :: x => by
      simp only [dot, lsum_cons, nth_cons_zero, nth_cons_succ]
      rw [dot_eq_lsum u x]

/-- row `i` of a matrix, `[]` past the end -/
def row : List (List Int) → Nat → List Int
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, i + 1 => row rs i

@[simp] theorem dot_nil_right (u : List Int) : dot u [] = 0 := by cases u <;> rfl

def mulVec (M : List (List Int)) (x : List Int) : List Int := M.map (fun r => dot r x)

theorem nth_mulVec (M : List (List Int)) (x : List Int) (i : Nat) :
    nth (mulVec M x) i = dot (row M i) x := by
  induction M generalizing i with
  | nil => simp [mulVec, row, dot]
  | cons r rs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

/-- `x ≈ y` : equal as vectors (same entries, zero padding ignored) -/
def Eqv (x y : List Int) : Prop := ∀ i, nth x i = nth y i

theorem dot_eqv (r x y : List Int) (h : Eqv x y) : dot r x = dot r y := by
  rw [dot_eq_lsum, dot_eq_lsum]
  exact lsum_congr r _ _ (fun j _ => h j)

theorem mulVec_eqv (M : List (List Int)) (x y : List Int) (h : Eqv x y) : mulVec M x = mulVec M y := by
  unfold mulVec
  induction M with
  | nil => rfl
  | cons r rs ih => simp only [List.map_cons, dot_eqv r x y h, ih]

/-! ## Linear combinations of vectors -/

def addV : List Int → List Int → List Int
  | [], y => y
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x + y) :: addV xs ys

def smul (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => c * x :: smul c xs

theorem nth_addV : ∀ (x y : List Int) (i : Nat), nth (addV x y) i = nth x i + nth y i
  | [], y, i => by simp [addV]
  | x :: xs, [], i => by simp [addV]
  | x :: xs, y :: ys, 0 => rfl
  | x :: xs, y :: ys, i + 1 => by simp only [addV, nth_cons_succ]; exact nth_addV xs ys i

theorem nth_smul (c : Int) : ∀ (x : List Int) (i : Nat), nth (smul c x) i = c * nth x i
  | [], i => by simp [smul]
  | x :: xs, 0 => rfl
  | x :: xs, i + 1 => by simp only [smul, nth_cons_succ]; exact nth_smul c xs i

/-- vector `j` of a list of vectors, `[]` past the end -/
def vget : List (List Int) → Nat → List Int
  | [], _ => []
  | w :: _, 0 => w
  | _ :: ws, j + 1 => vget ws j

/-- `lcL [c_0, ...] [w_0, ...] = Σ_j c_j w_j` -/
def lcL : List Int → List (List Int) → List Int
  | c :: cs, w :: ws => addV (smul c w) (lcL cs ws)
  | _, _ => []

theorem nth_lcL : ∀ (cs : List Int) (ws : List (List Int)) (i : Nat),
    nth (lcL cs ws) i = lsum cs (fun j => nth (vget ws j) i)
  | [], ws, i => by simp [lcL]
  | c :: cs, [], i => by
      simp [lcL, nth_nil, vget, lsum_zero]
  | c :: cs, w :: ws, i => by
      simp only [lcL, nth_addV, nth_smul, lsum_cons, vget]
      rw [nth_lcL cs ws i]

theorem dot_lcL (r : List Int) (cs : List Int) (ws : List (List Int)) :
    dot r (lcL cs ws) = lsum cs (fun j => dot r (vget ws j)) := by
  rw [dot_eq_lsum, show nth (lcL cs ws) = fun i => lsum cs (fun j => nth (vget ws j) i) from funext (nth_lcL cs ws)]
  rw [lsum_swap]
  apply lsum_congr; intro j _
  rw [dot_eq_lsum]

/-- powers: `pw M k x = M^k x` -/
def pw (M : List (List Int)) : Nat → List Int → List Int
  | 0, x => x
  | k + 1, x => mulVec M (pw M k x)

theorem pw_succ' (M : List (List Int)) : ∀ (k : Nat) (x : List Int), pw M (k + 1) x = pw M k (mulVec M x)
  | 0, x => rfl
  | k + 1, x => by
      show mulVec M (pw M (k + 1) x) = mulVec M (pw M k (mulVec M x))
      rw [pw_succ' M k x]

theorem pw_add (M : List (List Int)) (x : List Int) : ∀ (j k : Nat), pw M (j + k) x = pw M j (pw M k x)
  | 0, k => by simp [pw]
  | j + 1, k => by
      rw [Nat.add_right_comm]
      show mulVec M (pw M (j + k) x) = mulVec M (pw M j (pw M k x))
      rw [pw_add M x j k]

/-- the iterates `[x, M x, ..., M^(n-1) x]`, computed incrementally -/
def iters (M : List (List Int)) : Nat → List Int → List (List Int)
  | 0, _ => []
  | n + 1, x => x :: iters M n (mulVec M x)

theorem vget_iters (M : List (List Int)) : ∀ (n j : Nat) (x : List Int), j < n → vget (iters M n x) j = pw M j x
  | 0, j, x, h => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, x, _ => rfl
  | n + 1, j + 1, x, h => by
      show vget (iters M n (mulVec M x)) j = pw M (j + 1) x
      rw [vget_iters M n j _ (by omega), pw_succ']

theorem vget_drop : ∀ (ws : List (List Int)) (e j : Nat), vget (ws.drop e) j = vget ws (e + j)
  | [], e, j => by cases e <;> simp [vget]
  | w :: ws, 0, j => by simp
  | w :: ws, e + 1, j => by
      simp only [List.drop_succ_cons]
      rw [vget_drop ws e j, Nat.add_right_comm]; rfl

theorem length_iters (M : List (List Int)) : ∀ (n : Nat) (x : List Int), (iters M n x).length = n
  | 0, _ => rfl
  | n + 1, x => by simp [iters, length_iters M n]

/-! ## The annihilator: from one exact vector identity to all k ≥ e -/

/-- the list `[f 0, ..., f (D-1)]` -/
def tab (f : Nat → List Int) : Nat → List (List Int)
  | 0 => []
  | D + 1 => f 0 :: tab (fun j => f (j + 1)) D

theorem vget_tab : ∀ (D : Nat) (f : Nat → List Int) (j : Nat), j < D → vget (tab f D) j = f j
  | 0, f, j, h => absurd h (Nat.not_lt_zero _)
  | D + 1, f, 0, _ => rfl
  | D + 1, f, j + 1, h => by
      show vget (tab (fun j => f (j + 1)) D) j = f (j + 1)
      exact vget_tab D _ j (by omega)

theorem lcL_eqv_lsum (cs : List Int) (ws : List (List Int)) (f : Nat → List Int)
    (h : ∀ j, j < cs.length → vget ws j = f j) (i : Nat) :
    nth (lcL cs ws) i = lsum cs (fun j => nth (f j) i) := by
  rw [nth_lcL]; exact lsum_congr cs _ _ (fun j hj => by rw [h j hj])

/-- one exact vector identity at k = e gives the identity for every k ≥ e (entrywise) -/
theorem ann_all (M : List (List Int)) (v : List Int) (cs : List Int) (e : Nat)
    (h0 : ∀ i, nth (pw M (e + cs.length) v) i = lsum cs (fun j => nth (pw M (e + j) v) i)) :
    ∀ t i, nth (pw M (e + t + cs.length) v) i = lsum cs (fun j => nth (pw M (e + t + j) v) i) := by
  intro t
  induction t with
  | zero => simpa using h0
  | succ t ih =>
    intro i
    -- W(e+t+1+D) = M W(e+t+D) and W(e+t+D) ≈ Σ c_j W(e+t+j)
    have hstep : pw M (e + (t + 1) + cs.length) v = mulVec M (pw M (e + t + cs.length) v) := by
      rw [show e + (t + 1) + cs.length = (e + t + cs.length) + 1 by omega]; rfl
    rw [hstep, nth_mulVec]
    -- replace the vector by the linear combination (equal entrywise)
    let L := lcL cs (tab (fun j => pw M (e + t + j) v) cs.length)
    have hL : Eqv (pw M (e + t + cs.length) v) L := by
      intro i'
      rw [ih i', lcL_eqv_lsum cs _ (fun j => pw M (e + t + j) v) (fun j hj => vget_tab _ _ j hj)]
    rw [dot_eqv _ _ _ hL, dot_lcL]
    apply lsum_congr; intro j hj
    rw [vget_tab _ _ j hj, ← nth_mulVec]
    rw [show e + (t + 1) + j = (e + t + j) + 1 by omega]; rfl

/-! ## Certificates -/

/-- a transfer-matrix certificate in uniform form -/
structure Cert where
  /-- the (lumped) transfer matrix, dense rows -/
  M : List (List Int)
  /-- start vector -/
  v : List Int
  /-- readout vector -/
  u : List Int
  /-- a n = u · M^(n - n0) v for n ≥ n0 -/
  n0 : Nat
  /-- a n for n < n0 -/
  early : List Int
  /-- iterate from which the annihilating relation holds -/
  e : Nat
  /-- annihilating relation of the Krylov vectors: W(e+D) = Σ_j ann_j W(e+j), D = ann.length -/
  ann : List Int

/-- the certified sequence -/
def Cert.a (C : Cert) (n : Nat) : Int :=
  if n < C.n0 then nth C.early n else dot C.u (pw C.M (n - C.n0) C.v)

/-- the sequence satisfies the annihilating recurrence from n0 + e on -/
theorem Cert.a_ann (C : Cert)
    (h0 : ∀ i, nth (pw C.M (C.e + C.ann.length) C.v) i = lsum C.ann (fun j => nth (pw C.M (C.e + j) C.v) i)) :
    ∀ k, C.n0 + C.e ≤ k → C.a (k + C.ann.length) = lsum C.ann (fun j => C.a (k + j)) := by
  intro k hk
  have hA := ann_all C.M C.v C.ann C.e h0 (k - C.n0 - C.e)
  have hk' : C.e + (k - C.n0 - C.e) = k - C.n0 := by omega
  rw [hk'] at hA
  unfold Cert.a
  rw [if_neg (by omega)]
  rw [show k + C.ann.length - C.n0 = k - C.n0 + C.ann.length by omega]
  rw [dot_eq_lsum]
  rw [lsum_congr C.u _ (fun i => lsum C.ann (fun j => nth (pw C.M (k - C.n0 + j) C.v) i)) (fun i _ => hA i)]
  rw [lsum_swap]
  apply lsum_congr; intro j _
  rw [if_neg (by omega), dot_eq_lsum, show k + j - C.n0 = k - C.n0 + j by omega]

/-- residual of a linear relation: R n = Σ_{i ≤ d} ρ_i a(n - i) -/
def resid (ρ : List Int) (a : Nat → Int) (n : Nat) : Int := lsum ρ (fun i => a (n - i))

/-- the window lemma: an annihilated sequence; a residual zero on a full window is zero from there on -/
theorem window (a : Nat → Int) (cs ρ : List Int) (K0 m : Nat)
    (hann : ∀ k, K0 ≤ k → a (k + cs.length) = lsum cs (fun j => a (k + j)))
    (hm : K0 + ρ.length ≤ m + 1)
    (hwin : ∀ n, m ≤ n → n < m + cs.length → resid ρ a n = 0) :
    ∀ n, m ≤ n → resid ρ a n = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    by_cases hlt : n < m + cs.length
    · exact hwin n hn hlt
    · -- n = k + D with k ≥ m
      obtain ⟨k, rfl⟩ : ∃ k, n = k + cs.length := ⟨n - cs.length, by omega⟩
      have key : resid ρ a (k + cs.length) = lsum cs (fun j => resid ρ a (k + j)) := by
        unfold resid
        rw [lsum_swap]
        apply lsum_congr; intro i hi
        rw [show k + cs.length - i = (k - i) + cs.length by omega, hann (k - i) (by omega)]
        apply lsum_congr; intro j _
        rw [show k - i + j = k + j - i by omega]
      rw [key, lsum_congr cs _ (fun _ => 0) (fun j hj => ih _ (by omega) (by omega)), lsum_zero]

/-! ## The finite check (run by the kernel) -/

/-- scan the terms with a reversed buffer; return true iff every residual at n ∈ [lo, hi) is zero.
    `buf` = [a(n-1), ..., a(0)] when the next term is a(n) -/
def scanZero (ρ : List Int) (lo hi : Nat) : Nat → List Int → List Int → Bool
  | _, _, [] => true
  | n, buf, x :: xs =>
      ((decide (n < lo) || decide (hi ≤ n)) || dot ρ (x :: buf) == 0) && scanZero ρ lo hi (n + 1) (x :: buf) xs

/-- the terms list a(0), ..., a(n0 + K - 1) from the iterates -/
def Cert.terms (C : Cert) (ws : List (List Int)) : List Int := C.early ++ ws.map (fun w => dot C.u w)

/-- one claimed relation: Σ_{i<ρ.length} ρ_i a(n - i) = 0 for every n ≥ start -/
structure Claim where
  ρ : List Int
  start : Nat

/-- check of one claim on the terms list -/
def claimOK (C : Cert) (T : List Int) (cl : Claim) : Bool :=
  let m := max cl.start (C.n0 + C.e + cl.ρ.length)
  decide (cl.ρ.length ≤ cl.start + 1) && decide (m + C.ann.length ≤ T.length) &&
    scanZero cl.ρ cl.start (m + C.ann.length) 0 [] T

/-- data check: a(off + i) = data[i] for every listed term, read from the terms list -/
def dataOK (T : List Int) : Nat → List Int → Bool
  | _, [] => true
  | off, d :: ds => (nth T off == d) && decide (off < T.length) && dataOK T (off + 1) ds

theorem dataOK_sound (T : List Int) : ∀ (ds : List Int) (off : Nat), dataOK T off ds = true →
    ∀ i, i < ds.length → nth T (off + i) = nth ds i ∧ off + i < T.length
  | [], _, _, i, hi => absurd hi (by simp)
  | d :: ds, off, h, i, hi => by
      simp only [dataOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      cases i with
      | zero => exact ⟨by simpa using h1, by simpa using h2⟩
      | succ i =>
        have := dataOK_sound T ds (off + 1) h3 i (by simp at hi; omega)
        rw [show off + (i + 1) = off + 1 + i by omega]
        exact ⟨by simpa using this.1, this.2⟩

/-- the whole check on a supplied list of iterates `ws` (equal to `iters C.M K C.v`, see `Cert.check`):
    lengths, the exact vector identity, every claim, the data -/
def Cert.checkWith (C : Cert) (K : Nat) (ws : List (List Int)) (claims : List Claim) (off : Nat) (data : List Int) : Bool :=
  let T := C.terms ws
  decide (C.early.length = C.n0) && decide (C.e + C.ann.length < K) &&
    (vget ws (C.e + C.ann.length) == lcL C.ann (ws.drop C.e)) &&
    claims.all (claimOK C T) && dataOK T off data

/-- the whole check -/
def Cert.check (C : Cert) (K : Nat) (claims : List Claim) (off : Nat) (data : List Int) : Bool :=
  C.checkWith K (iters C.M K C.v) claims off data

/-! ## Soundness of the check -/

theorem nth_append_left : ∀ (xs ys : List Int) (n : Nat), n < xs.length → nth (xs ++ ys) n = nth xs n
  | [], ys, n, h => absurd h (Nat.not_lt_zero _)
  | x :: xs, ys, 0, _ => rfl
  | x :: xs, ys, n + 1, h => by
      simp only [List.cons_append, nth_cons_succ]
      exact nth_append_left xs ys n (by simp at h; omega)

theorem nth_append_right : ∀ (xs ys : List Int) (n : Nat), nth (xs ++ ys) (xs.length + n) = nth ys n
  | [], ys, n => by simp
  | x :: xs, ys, n => by
      simp only [List.cons_append, List.length_cons]
      rw [show xs.length + 1 + n = (xs.length + n) + 1 by omega, nth_cons_succ]
      exact nth_append_right xs ys n

theorem nth_map_vget (f : List Int → Int) (hf : f [] = 0) :
    ∀ (ws : List (List Int)) (j : Nat), nth (ws.map f) j = f (vget ws j)
  | [], j => by simp [vget, hf]
  | w :: ws, 0 => rfl
  | w :: ws, j + 1 => by simp only [List.map_cons, nth_cons_succ]; exact nth_map_vget f hf ws j

/-- the terms list holds the sequence -/
theorem Cert.nth_terms (C : Cert) (K : Nat) (hlen : C.early.length = C.n0) (n : Nat) (hn : n < C.n0 + K) :
    nth (C.terms (iters C.M K C.v)) n = C.a n := by
  unfold Cert.terms Cert.a
  by_cases h : n < C.n0
  · rw [if_pos h, nth_append_left _ _ _ (by omega)]
  · rw [if_neg h]
    have : n = C.early.length + (n - C.n0) := by omega
    rw [this, nth_append_right, nth_map_vget _ (dot_nil_right _), vget_iters _ _ _ _ (by omega)]
    congr 2; omega

theorem length_terms (C : Cert) (K : Nat) (hlen : C.early.length = C.n0) :
    (C.terms (iters C.M K C.v)).length = C.n0 + K := by
  simp [Cert.terms, length_iters, hlen]

/-- buffer invariant of scanZero -/
theorem scanZero_sound (ρ : List Int) (lo hi : Nat) (a : Nat → Int) :
    ∀ (xs : List Int) (n : Nat) (buf : List Int),
      (∀ i, i < n → nth buf i = a (n - 1 - i)) → buf.length = n →
      (∀ i, i < xs.length → nth xs i = a (n + i)) →
      ρ.length ≤ lo + 1 →
      scanZero ρ lo hi n buf xs = true →
      ∀ t, n ≤ t → t < n + xs.length → lo ≤ t → t < hi → resid ρ a t = 0
  | [], n, buf, _, _, _, _, _, t, h1, h2, _, _ => by simp at h2; omega
  | x :: xs, n, buf, hbuf, hblen, hxs, hρ, hs, t, h1, h2, h3, h4 => by
      simp only [scanZero, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
      obtain ⟨hhere, hrest⟩ := hs
      have hbuf' : ∀ i, i < n + 1 → nth (x :: buf) i = a (n + 1 - 1 - i) := by
        intro i hi
        cases i with
        | zero => simpa using hxs 0 (by simp)
        | succ i => simp only [nth_cons_succ]; rw [hbuf i (by omega)]; congr 1; omega
      by_cases ht : t = n
      · subst ht
        rcases hhere with (h | h) | h
        · omega
        · omega
        · -- dot ρ (x :: buf) = resid ρ a t
          rw [dot_eq_lsum] at h
          unfold resid
          rw [← h]
          apply lsum_congr; intro i hi
          rw [hbuf' i (by omega)]
          all_goals (congr 1 <;> omega)
      · exact scanZero_sound ρ lo hi a xs (n + 1) (x :: buf) hbuf' (by simp [hblen])
          (fun i hi => by rw [show n + 1 + i = n + (i + 1) by omega]; exact hxs (i + 1) (by simp; omega))
          hρ hrest t (by omega) (by simp at h2; omega) h3 h4

/-- **Soundness.**  If the check passes, every claim holds for all n ≥ its start, and the data match. -/
theorem Cert.sound (C : Cert) (K : Nat) (claims : List Claim) (off : Nat) (data : List Int)
    (h : C.check K claims off data = true) :
    (∀ cl, cl ∈ claims → ∀ n, cl.start ≤ n → resid cl.ρ C.a n = 0) ∧
    (∀ i, i < data.length → C.a (off + i) = nth data i) := by
  simp only [Cert.check, Cert.checkWith, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hlen, hK⟩, hvec⟩, hcl⟩, hdata⟩ := h
  have hT := length_terms C K hlen
  have hterm := C.nth_terms K hlen
  -- the exact vector identity, entrywise
  have h0 : ∀ i, nth (pw C.M (C.e + C.ann.length) C.v) i = lsum C.ann (fun j => nth (pw C.M (C.e + j) C.v) i) := by
    intro i
    have hv := congrArg (fun w => nth w i) hvec
    rw [vget_iters _ _ _ _ hK] at hv
    rw [hv, nth_lcL]
    apply lsum_congr; intro j hj
    rw [vget_drop, vget_iters _ _ _ _ (by omega)]
  have hann := C.a_ann h0
  refine ⟨?_, ?_⟩
  · intro cl hmem n hn
    have hc := hcl cl hmem
    simp only [claimOK, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hρ, hm⟩, hscan⟩ := hc
    rw [hT] at hm
    let m := max cl.start (C.n0 + C.e + cl.ρ.length)
    have hwin : ∀ t, cl.start ≤ t → t < m + C.ann.length → resid cl.ρ C.a t = 0 := by
      intro t h1 h2
      exact scanZero_sound cl.ρ cl.start (m + C.ann.length) C.a (C.terms (iters C.M K C.v)) 0 []
        (fun i hi => absurd hi (Nat.not_lt_zero _)) rfl
        (fun i hi => by rw [Nat.zero_add]; exact hterm i (by rw [hT] at hi; omega))
        hρ hscan t (Nat.zero_le _) (by rw [hT]; omega) h1 h2
    by_cases hnm : n < m
    · exact hwin n hn (by omega)
    · exact window C.a C.ann cl.ρ (C.n0 + C.e) m hann (by omega)
        (fun t h1 h2 => hwin t (by omega) h2) n (by omega)
  · intro i hi
    have hd := dataOK_sound _ data off hdata i hi
    rw [← hd.1, hterm (off + i) (by rw [hT] at hd; exact hd.2)]

end QVOEIS
