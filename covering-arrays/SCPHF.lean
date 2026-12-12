namespace SCPHF
-- explicit List.rec / casesOn only (no brecOn): the kernel reduces these directly; Nat ops are GMP-accelerated.
noncomputable def allL {α : Type} (p : α → Bool) (l : List α) : Bool := List.rec (motive := fun _ => Bool) true (fun a _ ih => p a && ih) l
noncomputable def lenL {α : Type} (l : List α) : Nat := List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => ih + 1) l
/-- f a rest over every tail a :: rest -/
noncomputable def allT {α : Type} (f : α → List α → Bool) (l : List α) : Bool := List.rec (motive := fun _ => Bool) true (fun a rest ih => f a rest && ih) l
noncomputable def sb (q a b : Nat) : Nat := (a + q - b) % q
/-- t = 3: points (s / q, s % q); non-collinear iff (x2-x1)(y3-y1) != (x3-x1)(y2-y1) mod q -/
noncomputable def nc3 (q s1 s2 s3 : Nat) : Bool :=
  let x1 := s1 / q; let y1 := s1 % q; let x2 := s2 / q; let y2 := s2 % q; let x3 := s3 / q; let y3 := s3 % q
  !(sb q x2 x1 * sb q y3 y1 % q == sb q x3 x1 * sb q y2 y1 % q)
/-- t = 4: points (s / q^2, s / q % q, s % q); independent iff det of the 3 differences != 0 mod q -/
noncomputable def nc4 (q s1 s2 s3 s4 : Nat) : Bool :=
  let a := fun s => s / (q * q); let b := fun s => s / q % q; let c := fun s => s % q
  let u1 := sb q (a s2) (a s1); let u2 := sb q (b s2) (b s1); let u3 := sb q (c s2) (c s1)
  let v1 := sb q (a s3) (a s1); let v2 := sb q (b s3) (b s1); let v3 := sb q (c s3) (c s1)
  let w1 := sb q (a s4) (a s1); let w2 := sb q (b s4) (b s1); let w3 := sb q (c s4) (c s1)
  let pos := (u1 * (v2 * w3) + u2 * (v3 * w1) + u3 * (v1 * w2)) % q
  let neg := (u1 * (v3 * w2) + u2 * (v1 * w3) + u3 * (v2 * w1)) % q
  !(pos == neg)
noncomputable def g3 (q : Nat) : List Nat → List Nat → List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → List Nat → Bool) (fun _ _ => false)
    (fun s _ ih bs cs => List.casesOn (motive := fun _ => Bool) bs false (fun t bs' =>
      List.casesOn (motive := fun _ => Bool) cs false (fun u cs' => nc3 q s t u || ih bs' cs')))
noncomputable def g4 (q : Nat) : List Nat → List Nat → List Nat → List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → List Nat → List Nat → Bool) (fun _ _ _ => false)
    (fun s _ ih bs cs ds => List.casesOn (motive := fun _ => Bool) bs false (fun t bs' =>
      List.casesOn (motive := fun _ => Bool) cs false (fun u cs' =>
        List.casesOn (motive := fun _ => Bool) ds false (fun w ds' => nc4 q s t u w || ih bs' cs' ds'))))
theorem allT_step {α : Type} (f : α → List α → Bool) (a : α) (l : List α) (h1 : f a l = true)
    (h2 : allT f l = true) : allT f (a :: l) = true := by
  show (f a l && allT f l) = true
  simp only [h1, h2, Bool.and_self]
noncomputable def F3 (q : Nat) (a : List Nat) (r1 : List (List Nat)) : Bool := allT (fun b r2 => allL (fun c => g3 q a b c) r2) r1
noncomputable def G4 (q : Nat) (a b : List Nat) (r2 : List (List Nat)) : Bool := allT (fun c r3 => allL (fun d => g4 q a b c d) r3) r2
noncomputable def F4 (q : Nat) (a : List Nat) (r1 : List (List Nat)) : Bool := allT (G4 q a) r1
noncomputable def wf (t q n : Nat) (col : List Nat) : Bool := lenL col == n && allL (fun s => s < q ^ (t - 1)) col
noncomputable def hdr (t q n K : Nat) (cols : List (List Nat)) : Bool := lenL cols == K && allL (wf t q n) cols
noncomputable def body (t q : Nat) (cols : List (List Nat)) : Bool := (t == 3 && allT (F3 q) cols) || (t == 4 && allT (F4 q) cols)
/-- every t columns (t = 3 or 4) have a row whose t points are affinely independent -/
noncomputable def ok (t q n K : Nat) (cols : List (List Nat)) : Bool := hdr t q n K cols && body t q cols
theorem ok_of (t q n K : Nat) (cols : List (List Nat)) (h1 : hdr t q n K cols = true) (h2 : body t q cols = true) :
    ok t q n K cols = true := by
  show (hdr t q n K cols && body t q cols) = true
  simp only [h1, h2, Bool.and_self]
theorem body3 (q : Nat) (cols : List (List Nat)) (h : allT (F3 q) cols = true) : body 3 q cols = true := by
  show ((3 == 3 && allT (F3 q) cols) || (3 == 4 && allT (F4 q) cols)) = true
  simp [h]
theorem body4 (q : Nat) (cols : List (List Nat)) (h : allT (F4 q) cols = true) : body 4 q cols = true := by
  show ((4 == 3 && allT (F3 q) cols) || (4 == 4 && allT (F4 q) cols)) = true
  simp [h]
-- sanity: AG(2,3) points (0,0),(0,1),(1,0) independent; (0,0),(0,1),(0,2) collinear; a 4-column t=3 example and its failure
theorem s3_pos : ok 3 3 1 3 [[0],[1],[3]] = true := by decide +kernel
theorem s3_neg : ok 3 3 1 3 [[0],[1],[2]] = false := by decide +kernel
theorem s4_pos : ok 4 2 1 4 [[0],[1],[2],[4]] = true := by decide +kernel
theorem s4_neg : ok 4 3 1 4 [[0],[1],[2],[4]] = false := by decide +kernel
end SCPHF
