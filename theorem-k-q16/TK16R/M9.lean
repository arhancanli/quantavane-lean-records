import TK16R.Defs
namespace TK16R
theorem mask_1_3 : allB 4 (fun d => maskLine 1 (12 + d)) = true := by decide +kernel
theorem mask_1_4 : allB 4 (fun d => maskLine 1 (16 + d)) = true := by decide +kernel
theorem mask_1_5 : allB 4 (fun d => maskLine 1 (20 + d)) = true := by decide +kernel
theorem mask_1_6 : allB 4 (fun d => maskLine 1 (24 + d)) = true := by decide +kernel
theorem mask_1_7 : allB 4 (fun d => maskLine 1 (28 + d)) = true := by decide +kernel
theorem mask_1_8 : allB 4 (fun d => maskLine 1 (32 + d)) = true := by decide +kernel
theorem mask_1_9 : allB 4 (fun d => maskLine 1 (36 + d)) = true := by decide +kernel
theorem mask_1_10 : allB 4 (fun d => maskLine 1 (40 + d)) = true := by decide +kernel
end TK16R
