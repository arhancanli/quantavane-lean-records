import CovCheck
namespace CovCheck
noncomputable def P (T : Nat → Bool) (n r off : Nat) : Bool := allL (fun S => T (S + off)) (subs n r)
theorem allL_append {α : Type} (p : α → Bool) (a b : List α) : allL p (a ++ b) = (allL p a && allL p b) := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    show (p x && allL p (xs ++ b)) = ((p x && allL p xs) && allL p b)
    rw [ih, Bool.and_assoc]
theorem allL_map {α β : Type} (p : β → Bool) (f : α → β) (l : List α) : allL p (l.map f) = allL (fun a => p (f a)) l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    show (p (f x) && allL p (xs.map f)) = (p (f x) && allL (fun a => p (f a)) xs)
    rw [ih]
theorem subs_ss (n m : Nat) : subs (n + 1) (m + 1) = subs n (m + 1) ++ (subs n m).map (· + 2 ^ n) := rfl
theorem P_succ (T : Nat → Bool) (n r off : Nat) : P T (n + 1) (r + 1) off = (P T n (r + 1) off && P T n r (off + 2 ^ n)) := by
  unfold P
  rw [subs_ss, allL_append, allL_map]
  have h : (fun a => T (a + 2 ^ n + off)) = (fun S => T (S + (off + 2 ^ n))) := by
    funext a; rw [Nat.add_assoc, Nat.add_comm (2 ^ n) off]
  rw [h]
theorem P_succ_true (T : Nat → Bool) (n r off : Nat) (h1 : P T n (r + 1) off = true) (h2 : P T n r (off + 2 ^ n) = true) :
    P T (n + 1) (r + 1) off = true := by
  rw [P_succ, h1, h2]; rfl
theorem ok_of (v k t m nb : Nat) (bl : List (List Nat)) (h1 : (lenL bl == nb && allL (wf v k) bl) = true)
    (h2 : P (fun S => anyL (fun B => hit v t m S B) (bl.map mask)) v m 0 = true) : ok v k t m nb bl = true := by
  have h3 : allL (fun S => anyL (fun B => hit v t m S B) (bl.map mask)) (subs v m) = true := h2
  unfold ok; rw [h1]; exact h3
-- sanity: a split proof of the Fano plane through the same lemmas, and the red Fano (6 blocks) cannot be stated true
end CovCheck
