import CovSplit
/-! Pruned covering check (12 Dec 2026, desk D3). Core Lean only, no Mathlib, no native code.
`D v t ms n r off` walks the same subset tree as `P` (CovSplit) but stops at a node as soon as the points already
chosen (`off`) meet some block in at least `t` points (`pr`): every extension is then covered, because adding
points never lowers an intersection size (`pc_mono`). `Dsound` proves `D ... = true → P T n r off = true` for the
covering test T of `ok` whenever t ≠ m, so a design file can replace `decide` on P by `decide` on D. -/
namespace CovCheck
noncomputable def pr (v t : Nat) (ms : List Nat) (off : Nat) : Bool := anyL (fun B => decide (t ≤ pc v (off &&& B))) ms
noncomputable def D (v t : Nat) (ms : List Nat) (n : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool)
    (fun r off => pr v t ms off || r != 0)
    (fun n ih r off => pr v t ms off || Nat.casesOn (motive := fun _ => Bool) r false
      (fun r' => Nat.blt n r' || (ih (r' + 1) off && ih r' (off + 2 ^ n)))) n
theorem D_zero (v t : Nat) (ms : List Nat) (r off : Nat) : D v t ms 0 r off = (pr v t ms off || r != 0) := rfl
theorem D_s0 (v t : Nat) (ms : List Nat) (n off : Nat) : D v t ms (n + 1) 0 off = (pr v t ms off || false) := rfl
theorem D_ss (v t : Nat) (ms : List Nat) (n r off : Nat) : D v t ms (n + 1) (r + 1) off =
    (pr v t ms off || (Nat.blt n r || (D v t ms n (r + 1) off && D v t ms n r (off + 2 ^ n)))) := rfl
theorem pc_succ (f x : Nat) : pc (f + 1) x = x % 2 + pc f (x / 2) := rfl
theorem anyL_mono {α : Type} (p q : α → Bool) (hpq : ∀ a, p a = true → q a = true) :
    ∀ l : List α, anyL p l = true → anyL q l = true := by
  intro l; induction l with
  | nil => intro h; exact h
  | cons a l ih =>
    intro h
    show (q a || anyL q l) = true
    have h' : (p a || anyL p l) = true := h
    rw [Bool.or_eq_true] at h' ⊢
    rcases h' with h1 | h1
    · exact Or.inl (hpq a h1)
    · exact Or.inr (ih h1)
/-- adding a point never lowers an intersection size -/
theorem pc_mono : ∀ (f n q B : Nat), pc f ((2 ^ (n + 1) * q) &&& B) ≤ pc f ((2 ^ (n + 1) * q + 2 ^ n) &&& B) := by
  intro f; induction f with
  | zero => intro n q B; exact Nat.le_refl 0
  | succ f ih =>
    intro n q B
    rw [pc_succ, pc_succ]
    have e0 : (2 ^ (n + 1) * q) % 2 = 0 := by
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 q, ← Nat.mul_assoc]; exact Nat.mul_mod_left _ 2
    have a0 : ((2 ^ (n + 1) * q) &&& B) % 2 = 0 := by
      have h := (@Nat.and_mod_two_eq_one (2 ^ (n + 1) * q) B)
      have h2 : ((2 ^ (n + 1) * q) &&& B) % 2 < 2 := Nat.mod_lt _ (by decide)
      rw [e0] at h
      omega
    rw [a0, Nat.and_div_two, Nat.and_div_two]
    cases n with
    | zero =>
      have e1 : (2 ^ (0 + 1) * q + 2 ^ 0) / 2 = 2 ^ (0 + 1) * q / 2 := by
        rw [Nat.pow_zero, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; omega
      rw [e1, Nat.zero_add]; exact Nat.le_add_left _ _
    | succ n =>
      have e2 : 2 ^ (n + 1 + 1) * q / 2 = 2 ^ (n + 1) * q := by
        rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 q, ← Nat.mul_assoc]; exact Nat.mul_div_cancel _ (by decide)
      have e3 : (2 ^ (n + 1 + 1) * q + 2 ^ (n + 1)) / 2 = 2 ^ (n + 1) * q + 2 ^ n := by
        rw [Nat.pow_succ 2 (n + 1), Nat.pow_succ 2 n, Nat.mul_assoc, Nat.mul_comm 2 q, ← Nat.mul_assoc, ← Nat.add_mul]
        exact Nat.mul_div_cancel _ (by decide)
      rw [e2, e3, Nat.zero_add]; exact Nat.le_trans (ih n q (B / 2)) (Nat.le_add_left _ _)
theorem pr_step (v t : Nat) (ms : List Nat) (n off : Nat) (hd : off % 2 ^ (n + 1) = 0) (h : pr v t ms off = true) :
    pr v t ms (off + 2 ^ n) = true := by
  have hq : off = 2 ^ (n + 1) * (off / 2 ^ (n + 1)) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)).symm
  refine anyL_mono _ _ ?_ ms h
  intro B hB
  have hB' := of_decide_eq_true hB
  apply decide_eq_true
  rw [hq] at hB' ⊢
  exact Nat.le_trans hB' (pc_mono v n _ B)
theorem mod_down (n off : Nat) (hd : off % 2 ^ (n + 1) = 0) : off % 2 ^ n = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ n)) (Nat.dvd_of_mod_eq_zero hd))
theorem mod_up (n off : Nat) (hd : off % 2 ^ (n + 1) = 0) : (off + 2 ^ n) % 2 ^ n = 0 := by
  rw [Nat.add_mod_right]; exact mod_down n off hd
theorem T_pr (v t m : Nat) (ms : List Nat) (ht : t ≠ m) (S : Nat) :
    anyL (fun B => hit v t m S B) ms = pr v t ms S := by
  have : (fun B => hit v t m S B) = (fun B => decide (t ≤ pc v (S &&& B))) := by
    funext B; unfold hit; rw [if_neg ht]
  rw [this]; rfl
theorem P_empty (T : Nat → Bool) : ∀ (n r off : Nat), n < r → P T n r off = true := by
  intro n; induction n with
  | zero => intro r off h; cases r with
    | zero => exact absurd h (Nat.lt_irrefl 0)
    | succ r => rfl
  | succ n ih => intro r off h; cases r with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ r => exact P_succ_true T n r off (ih (r + 1) off (by omega)) (ih r (off + 2 ^ n) (by omega))
theorem P_r0 (T : Nat → Bool) (n off : Nat) (h : T off = true) : P T n 0 off = true := by
  cases n with
  | zero => show (T (0 + off) && true) = true; rw [Nat.zero_add, h]; rfl
  | succ n => show (T (0 + off) && true) = true; rw [Nat.zero_add, h]; rfl
theorem P_prune (v t m : Nat) (ms : List Nat) (ht : t ≠ m) : ∀ (n r off : Nat), off % 2 ^ n = 0 →
    pr v t ms off = true → P (fun S => anyL (fun B => hit v t m S B) ms) n r off = true := by
  intro n; induction n with
  | zero => intro r off _ h; cases r with
    | zero => exact P_r0 _ 0 off (by rw [T_pr v t m ms ht]; exact h)
    | succ r => rfl
  | succ n ih => intro r off hd h; cases r with
    | zero => exact P_r0 _ (n + 1) off (by rw [T_pr v t m ms ht]; exact h)
    | succ r => exact P_succ_true _ n r off (ih (r + 1) off (mod_down n off hd) h)
                 (ih r (off + 2 ^ n) (mod_up n off hd) (pr_step v t ms n off hd h))
theorem Dsound (v t m : Nat) (ms : List Nat) (ht : t ≠ m) : ∀ (n r off : Nat), off % 2 ^ n = 0 →
    D v t ms n r off = true → P (fun S => anyL (fun B => hit v t m S B) ms) n r off = true := by
  intro n; induction n with
  | zero => intro r off hd h; cases r with
    | zero => rw [D_zero] at h; simp at h; exact P_prune v t m ms ht 0 0 off hd h
    | succ r => rfl
  | succ n ih =>
    intro r off hd h
    cases hp : pr v t ms off with
    | true => exact P_prune v t m ms ht (n + 1) r off hd hp
    | false => cases r with
      | zero => rw [D_s0, hp] at h; exact absurd h (by decide)
      | succ r =>
        rw [D_ss, hp, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
        rcases h with h | ⟨h1, h2⟩
        · exact P_empty _ (n + 1) (r + 1) off (by omega)
        · exact P_succ_true _ n r off (ih (r + 1) off (mod_down n off hd) h1) (ih r (off + 2 ^ n) (mod_up n off hd) h2)
end CovCheck
