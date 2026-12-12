def xs4 (i : Fin 21) : GF64 := XSL.getD i.val 0
def is4 (i : Fin 21) : GF64 := ISL.getD i.val 0
theorem hinv4 : ∀ i : Fin 21, xs4 i * is4 i = 1 := by decide +kernel
theorem hdec4 : ∀ i j : Fin 21, i ≠ j →
    det (xs4 i) (xs4 j) (⟨1, 0, 0⟩ : GF64) ≠ 0 ∨ det (xs4 i) (xs4 j) (bb : GF64) ≠ 0 ∨
      det (xs4 i) (xs4 j) (bsq : GF64) ≠ 0 := by decide +kernel
/-- the 3 x 42 array over GF(4) is a CPHF(3; 42, 4, 3) -/
theorem cphf_q4 : IsCPHF3 3 42 (tkArray xs4 is4) :=
  cphf_of_reps TKG4.w_noncube xs4 is4 hinv4 (fun i j h => indep_of (hdec4 i j h))
end TKGF
#print axioms TKGF.theoremK_q16
#print axioms TKGF.field_q16
#print axioms TKGF.theoremK_q64
#print axioms TKGF.field_q64
#print axioms TKGF.cphf_of_reps
#print axioms TKGF.cphf_q4
