import TK16R.Defs
namespace TK16R
theorem mask_2_14 : allB 4 (fun d => maskLine 2 (56 + d)) = true := by decide +kernel
theorem mask_2_15 : allB 4 (fun d => maskLine 2 (60 + d)) = true := by decide +kernel
theorem mask_2_16 : allB 4 (fun d => maskLine 2 (64 + d)) = true := by decide +kernel
theorem mask_2_17 : allB 4 (fun d => maskLine 2 (68 + d)) = true := by decide +kernel
theorem mask_2_18 : allB 4 (fun d => maskLine 2 (72 + d)) = true := by decide +kernel
theorem mask_2_19 : allB 4 (fun d => maskLine 2 (76 + d)) = true := by decide +kernel
theorem mask_2_20 : allB 4 (fun d => maskLine 2 (80 + d)) = true := by decide +kernel
theorem mask_2_21 : allB 4 (fun d => maskLine 2 (84 + d)) = true := by decide +kernel
end TK16R
