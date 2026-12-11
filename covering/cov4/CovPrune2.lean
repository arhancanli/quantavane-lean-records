import CovPrune
/-! Pruned walk with incremental intersection counts (12 Dec 2026, desk D3). Same use as `Dsound`, but each node
costs one bit test per block instead of a popcount: `cs` carries, for each block, a lower bound on |off ∩ B|
(`invB`), updated by `upd` when point n is added (`inv_step`, from `pc_step`). Core Lean only. -/
namespace CovCheck
noncomputable def prc (t : Nat) (cs : List Nat) : Bool := anyL (fun c => decide (t ≤ c)) cs
noncomputable def upd (n : Nat) (ms : List Nat) : List Nat → List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun B _ ih cs => List.casesOn (motive := fun _ => List Nat) cs [] (fun c cs' => (c + B / 2 ^ n % 2) :: ih cs')) ms
noncomputable def invB (v off : Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => true
  | B :: ms, c :: cs => decide (c ≤ pc v (off &&& B)) && invB v off ms cs
noncomputable def E (t : Nat) (ms : List Nat) (n : Nat) : Nat → Nat → List Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → List Nat → Bool)
    (fun r _ cs => prc t cs || r != 0)
    (fun n ih r off cs => prc t cs || Nat.casesOn (motive := fun _ => Bool) r false
      (fun r' => Nat.blt n r' || (ih (r' + 1) off cs && ih r' (off + 2 ^ n) (upd n ms cs)))) n
theorem E_zero (t : Nat) (ms : List Nat) (r off : Nat) (cs : List Nat) : E t ms 0 r off cs = (prc t cs || r != 0) := rfl
theorem E_s0 (t : Nat) (ms : List Nat) (n off : Nat) (cs : List Nat) : E t ms (n + 1) 0 off cs = (prc t cs || false) := rfl
theorem E_ss (t : Nat) (ms : List Nat) (n r off : Nat) (cs : List Nat) : E t ms (n + 1) (r + 1) off cs =
    (prc t cs || (Nat.blt n r || (E t ms n (r + 1) off cs && E t ms n r (off + 2 ^ n) (upd n ms cs)))) := rfl
theorem upd_cc (n B c : Nat) (ms cs : List Nat) : upd n (B :: ms) (c :: cs) = (c + B / 2 ^ n % 2) :: upd n ms cs := rfl
theorem upd_cn (n B : Nat) (ms : List Nat) : upd n (B :: ms) [] = [] := rfl
/-- adding point n (below f) to off raises |off ∩ B| by the bit n of B -/
theorem pc_step : ∀ (f n q B : Nat), n < f →
    pc f ((2 ^ (n + 1) * q) &&& B) + B / 2 ^ n % 2 ≤ pc f ((2 ^ (n + 1) * q + 2 ^ n) &&& B) := by
  intro f; induction f with
  | zero => intro n q B h; exact absurd h (Nat.not_lt_zero _)
  | succ f ih =>
    intro n q B hn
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
      simp only [Nat.pow_zero, Nat.div_one]
      generalize hA : 2 ^ (0 + 1) * q = A at *
      have e1 : (A + 1) / 2 = A / 2 := by omega
      have hx : ((A + 1) &&& B) % 2 = B % 2 := by
        have h3 := Nat.mod_lt ((A + 1) &&& B) (show 2 > 0 by decide)
        have h4 := Nat.mod_lt B (show 2 > 0 by decide)
        by_cases hb : B % 2 = 1
        · rw [hb]; exact Nat.and_mod_two_eq_one.mpr ⟨by omega, hb⟩
        · have : ¬ ((A + 1) &&& B) % 2 = 1 := fun h => hb (Nat.and_mod_two_eq_one.mp h).2
          omega
      rw [e1, hx]; omega
    | succ n =>
      have e2 : 2 ^ (n + 1 + 1) * q / 2 = 2 ^ (n + 1) * q := by
        rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 q, ← Nat.mul_assoc]; exact Nat.mul_div_cancel _ (by decide)
      have e3 : (2 ^ (n + 1 + 1) * q + 2 ^ (n + 1)) / 2 = 2 ^ (n + 1) * q + 2 ^ n := by
        rw [Nat.pow_succ 2 (n + 1), Nat.pow_succ 2 n, Nat.mul_assoc, Nat.mul_comm 2 q, ← Nat.mul_assoc, ← Nat.add_mul]
        exact Nat.mul_div_cancel _ (by decide)
      have e4 : B / 2 ^ (n + 1) = B / 2 / 2 ^ n := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
      have := ih n q (B / 2) (by omega)
      rw [e2, e3, e4]
      omega
theorem prc_pr (v t off : Nat) : ∀ (ms cs : List Nat), invB v off ms cs = true → prc t cs = true → pr v t ms off = true := by
  intro ms; induction ms with
  | nil => intro cs hi h; cases cs with
    | nil => have h0 : prc t [] = false := rfl
             rw [h0] at h; exact Bool.noConfusion h
    | cons c cs => have h0 : invB v off [] (c :: cs) = false := rfl
                   rw [h0] at hi; exact Bool.noConfusion hi
  | cons B ms ih => intro cs hi h; cases cs with
    | nil => have h0 : prc t [] = false := rfl
             rw [h0] at h; exact Bool.noConfusion h
    | cons c cs =>
      simp only [invB, Bool.and_eq_true, decide_eq_true_eq] at hi
      have h' : (decide (t ≤ c) || prc t cs) = true := h
      show (decide (t ≤ pc v (off &&& B)) || pr v t ms off) = true
      rw [Bool.or_eq_true, decide_eq_true_eq] at h' ⊢
      rcases h' with h1 | h1
      · exact Or.inl (Nat.le_trans h1 hi.1)
      · exact Or.inr (ih cs hi.2 h1)
theorem inv_step (v n off : Nat) (hd : off % 2 ^ (n + 1) = 0) (hn : n < v) :
    ∀ (ms cs : List Nat), invB v off ms cs = true → invB v (off + 2 ^ n) ms (upd n ms cs) = true := by
  have hq : off = 2 ^ (n + 1) * (off / 2 ^ (n + 1)) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)).symm
  intro ms; induction ms with
  | nil => intro cs hi; cases cs with
    | nil => rfl
    | cons c cs => have h0 : invB v off [] (c :: cs) = false := rfl
                   rw [h0] at hi; exact Bool.noConfusion hi
  | cons B ms ih => intro cs hi; cases cs with
    | nil => rw [upd_cn]; rfl
    | cons c cs =>
      rw [upd_cc]
      simp only [invB, Bool.and_eq_true, decide_eq_true_eq] at hi ⊢
      refine ⟨?_, ih cs hi.2⟩
      have h1 := hi.1
      rw [hq] at h1 ⊢
      have := pc_step v n (off / 2 ^ (n + 1)) B hn
      omega
theorem Esound (v t m : Nat) (ms : List Nat) (ht : t ≠ m) : ∀ (n r off : Nat) (cs : List Nat), n ≤ v → off % 2 ^ n = 0 →
    invB v off ms cs = true → E t ms n r off cs = true → P (fun S => anyL (fun B => hit v t m S B) ms) n r off = true := by
  intro n; induction n with
  | zero => intro r off cs _ hd hi h; cases r with
    | zero => rw [E_zero] at h; simp at h; exact P_prune v t m ms ht 0 0 off hd (prc_pr v t off ms cs hi h)
    | succ r => rfl
  | succ n ih =>
    intro r off cs hv hd hi h
    cases hp : prc t cs with
    | true => exact P_prune v t m ms ht (n + 1) r off hd (prc_pr v t off ms cs hi hp)
    | false => cases r with
      | zero => rw [E_s0, hp] at h; exact absurd h (by decide)
      | succ r =>
        rw [E_ss, hp, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
        rcases h with h | ⟨h1, h2⟩
        · exact P_empty _ (n + 1) (r + 1) off (by omega)
        · exact P_succ_true _ n r off (ih (r + 1) off cs (by omega) (mod_down n off hd) hi h1)
            (ih r (off + 2 ^ n) (upd n ms cs) (by omega) (mod_up n off hd) (inv_step v n off hd (by omega) ms cs hi) h2)
end CovCheck
