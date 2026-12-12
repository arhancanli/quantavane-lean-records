import TK16R.Defs
namespace TK16R
theorem mask_2_6 : allB 4 (fun d => maskLine 2 (24 + d)) = true := by decide +kernel
theorem mask_2_7 : allB 4 (fun d => maskLine 2 (28 + d)) = true := by decide +kernel
theorem mask_2_8 : allB 4 (fun d => maskLine 2 (32 + d)) = true := by decide +kernel
theorem mask_2_9 : allB 4 (fun d => maskLine 2 (36 + d)) = true := by decide +kernel
theorem mask_2_10 : allB 4 (fun d => maskLine 2 (40 + d)) = true := by decide +kernel
theorem mask_2_11 : allB 4 (fun d => maskLine 2 (44 + d)) = true := by decide +kernel
theorem mask_2_12 : allB 4 (fun d => maskLine 2 (48 + d)) = true := by decide +kernel
theorem mask_2_13 : allB 4 (fun d => maskLine 2 (52 + d)) = true := by decide +kernel
end TK16R
