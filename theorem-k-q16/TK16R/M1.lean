import TK16R.Defs
namespace TK16R
theorem mask_0_8 : allB 4 (fun d => maskLine 0 (32 + d)) = true := by decide +kernel
theorem mask_0_9 : allB 4 (fun d => maskLine 0 (36 + d)) = true := by decide +kernel
theorem mask_0_10 : allB 4 (fun d => maskLine 0 (40 + d)) = true := by decide +kernel
theorem mask_0_11 : allB 4 (fun d => maskLine 0 (44 + d)) = true := by decide +kernel
theorem mask_0_12 : allB 4 (fun d => maskLine 0 (48 + d)) = true := by decide +kernel
theorem mask_0_13 : allB 4 (fun d => maskLine 0 (52 + d)) = true := by decide +kernel
theorem mask_0_14 : allB 4 (fun d => maskLine 0 (56 + d)) = true := by decide +kernel
theorem mask_0_15 : allB 4 (fun d => maskLine 0 (60 + d)) = true := by decide +kernel
end TK16R
