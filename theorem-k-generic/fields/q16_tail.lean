def xs16 (i : Fin 273) : GF4096 := xsL.getD i.val 0
def is16 (i : Fin 273) : GF4096 := isL.getD i.val 0
theorem hinv16 : ∀ i : Fin 273, xs16 i * is16 i = 1 := by decide +kernel
theorem pairs16 : pairsB indepB xsL = true := by decide +kernel
theorem hd16 : ∀ i j : Fin 273, i ≠ j → indep2 (xs16 i) (xs16 j) := hd_of_pairsB xsL (by decide +kernel) pairs16
/-- the 3 x 546 array over GF(16) is a CPHF(3; 546, 16, 3) -/
theorem cphf_q16 : IsCPHF3 3 546 (tkArray xs16 is16) := cphf_of_reps c16_noncube xs16 is16 hinv16 hd16
end TKGF16C
#print axioms TKGF16C.cphf_q16
