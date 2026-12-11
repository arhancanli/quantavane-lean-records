namespace CovCheck
-- Every recursion is an explicit Nat.rec / List.rec (no brecOn tuples): the kernel reduces these directly.
/-- number of set bits among the lowest `f` bits of `x` -/
noncomputable def pc (f : Nat) : Nat → Nat := Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun _ ih x => x % 2 + ih (x / 2)) f
/-- all `m`-subsets of {0..n-1} as bitmasks -/
noncomputable def subs (n : Nat) : Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun m => if m = 0 then [0] else [])
    (fun n ih m => Nat.casesOn (motive := fun _ => List Nat) m [0] (fun m' => ih (m' + 1) ++ (ih m').map (· + 2 ^ n))) n
noncomputable def allL {α : Type} (p : α → Bool) (l : List α) : Bool := List.rec (motive := fun _ => Bool) true (fun a _ ih => p a && ih) l
noncomputable def anyL {α : Type} (p : α → Bool) (l : List α) : Bool := List.rec (motive := fun _ => Bool) false (fun a _ ih => p a || ih) l
noncomputable def lenL {α : Type} (l : List α) : Nat := List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => ih + 1) l
/-- bitmask of a block of points in 1..v -/
noncomputable def mask (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun p _ ih => 2 ^ (p - 1) ||| ih) l
noncomputable def wf (v k : Nat) (b : List Nat) : Bool :=
  allL (fun p => 1 ≤ p && p ≤ v) b && pc v (mask b) == k && lenL b == k
/-- S meets B in at least t points; for t = |S| this is "S lies in B" (one AND) -/
noncomputable def hit (v t m S B : Nat) : Bool := if t = m then S &&& B == S else t ≤ pc v (S &&& B)
noncomputable def ok (v k t m nb : Nat) (bl : List (List Nat)) : Bool :=
  lenL bl == nb && allL (wf v k) bl &&
  (let ms := bl.map mask
   allL (fun S => anyL (fun B => hit v t m S B) ms) (subs v m))
-- sanity: the enumerator and popcount behave as specified on small cases
theorem subs_5_2 : lenL (subs 5 2) = 10 := by decide +kernel
theorem subs_6_3 : allL (fun S => pc 6 S == 3) (subs 6 3) = true := by decide +kernel
theorem subs_6_3_len : lenL (subs 6 3) = 20 := by decide +kernel
theorem fano : ok 7 3 2 2 7 [[1,2,4],[2,3,5],[3,4,6],[4,5,7],[5,6,1],[6,7,2],[7,1,3]] = true := by decide +kernel
theorem fano_minus : ok 7 3 2 2 6 [[1,2,4],[2,3,5],[3,4,6],[4,5,7],[5,6,1],[6,7,2]] = false := by decide +kernel
end CovCheck
