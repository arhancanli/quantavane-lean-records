def e64 (n : Nat) : GF64 := ⟨g4 n, g4 (n / 4), g4 (n / 16)⟩
def eK (n : Nat) : GF262144 := ⟨e64 n, e64 (n / 64), e64 (n / 4096)⟩
def xsF (i : Nat) : GF262144 :=
  if i < 4096 then ⟨1, e64 (i / 64), e64 (i % 64)⟩ else if i < 4160 then ⟨0, 1, e64 (i - 4096)⟩ else ⟨0, 0, 1⟩
theorem xsF_1 {i : Nat} (h : i < 4096) : xsF i = ⟨1, e64 (i / 64), e64 (i % 64)⟩ := by unfold xsF; rw [if_pos h]
theorem xsF_2 {i : Nat} (h1 : ¬ i < 4096) (h2 : i < 4160) : xsF i = ⟨0, 1, e64 (i - 4096)⟩ := by
  unfold xsF; rw [if_neg h1, if_pos h2]
theorem xsF_3 {i : Nat} (h1 : ¬ i < 4096) (h2 : ¬ i < 4160) : xsF i = ⟨0, 0, 1⟩ := by
  unfold xsF; rw [if_neg h1, if_neg h2]
theorem e64_inj : ∀ x y : Fin 64, e64 x.val = e64 y.val → x = y := by decide +kernel
theorem e64_inj' {x y : Nat} (hx : x < 64) (hy : y < 64) (h : e64 x = e64 y) : x = y :=
  congrArg Fin.val (e64_inj ⟨x, hx⟩ ⟨y, hy⟩ h)
theorem hdN (i j : Nat) (hi : i < 4161) (hj : j < 4161) (hij : i ≠ j) : indep2 (xsF i) (xsF j) := by
  by_cases a1 : i < 4096 <;> by_cases a2 : j < 4096
  · rw [xsF_1 a1, xsF_1 a2]
    apply L11
    rintro ⟨h1, h2⟩
    have := e64_inj' (by omega) (by omega) h1
    have := e64_inj' (by omega) (by omega) h2
    omega
  · rw [xsF_1 a1]
    by_cases b2 : j < 4160
    · rw [xsF_2 a2 b2]; exact L12 _ _ _
    · rw [xsF_3 a2 b2]; exact L13 _ _
  · rw [xsF_1 a2]
    apply indep2_symm
    by_cases b1 : i < 4160
    · rw [xsF_2 a1 b1]; exact L12 _ _ _
    · rw [xsF_3 a1 b1]; exact L13 _ _
  · by_cases b1 : i < 4160 <;> by_cases b2 : j < 4160
    · rw [xsF_2 a1 b1, xsF_2 a2 b2]
      apply L22
      intro h
      have := e64_inj' (by omega) (by omega) h
      omega
    · rw [xsF_2 a1 b1, xsF_3 a2 b2]; exact L23 _
    · rw [xsF_3 a1 b1, xsF_2 a2 b2]; exact indep2_symm (L23 _)
    · omega

/-! ## Inverses: one linear Bool pass, with soundness -/
def invOK : Nat → List Nat → Bool
  | _, [] => true
  | i, n :: ns => decide (xsF i * eK n = 1) && invOK (i + 1) ns
theorem invOK_sound : ∀ (l : List Nat) (i : Nat), invOK i l = true →
    ∀ j, j < l.length → xsF (i + j) * eK (l.getD j 0) = 1
  | [], _, _, j, hj => by simp at hj
  | n :: ns, i, h, j, hj => by
    simp only [invOK, Bool.and_eq_true, decide_eq_true_eq] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have := invOK_sound ns (i + 1) h.2 j (by simp at hj; omega)
      have e : i + 1 + j = i + (j + 1) := by omega
      rw [e] at this; simpa using this
theorem isL_len : isL.length = 4161 := by decide +kernel
theorem hinvOK : invOK 0 isL = true := by decide +kernel

def xq (i : Fin 4161) : GF262144 := xsF i.val
def iq (i : Fin 4161) : GF262144 := eK (isL.getD i.val 0)
theorem hinv : ∀ i : Fin 4161, xq i * iq i = 1 := fun i => by
  have := invOK_sound isL 0 hinvOK i.val (by rw [isL_len]; exact i.2)
  simpa [xq, iq] using this
theorem hd : ∀ i i' : Fin 4161, i ≠ i' → indep2 (xq i) (xq i') :=
  fun i i' h => hdN i.val i'.val i.2 i'.2 (fun e => h (Fin.ext e))
/-- The explicit CPHF(3; 8322, 64, 3): 3 rows, 8322 columns, entries in GF(64)^3. -/
theorem cphf_q64 : IsCPHF3 3 8322 (tkArray xq iq) := cphf_of_reps b64_noncube xq iq hinv hd
end TKGF64C
#print axioms TKGF64C.cphf_q64
