import TK16R.Defs
namespace TK16R
theorem mask_1_11 : allB 4 (fun d => maskLine 1 (44 + d)) = true := by decide +kernel
theorem mask_1_12 : allB 4 (fun d => maskLine 1 (48 + d)) = true := by decide +kernel
theorem mask_1_13 : allB 4 (fun d => maskLine 1 (52 + d)) = true := by decide +kernel
theorem mask_1_14 : allB 4 (fun d => maskLine 1 (56 + d)) = true := by decide +kernel
theorem mask_1_15 : allB 4 (fun d => maskLine 1 (60 + d)) = true := by decide +kernel
theorem mask_1_16 : allB 4 (fun d => maskLine 1 (64 + d)) = true := by decide +kernel
theorem mask_1_17 : allB 4 (fun d => maskLine 1 (68 + d)) = true := by decide +kernel
theorem mask_1_18 : allB 4 (fun d => maskLine 1 (72 + d)) = true := by decide +kernel
end TK16R
