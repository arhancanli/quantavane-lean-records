import TK16R.Defs
namespace TK16R
theorem mask_0_16 : allB 4 (fun d => maskLine 0 (64 + d)) = true := by decide +kernel
theorem mask_0_17 : allB 4 (fun d => maskLine 0 (68 + d)) = true := by decide +kernel
theorem mask_0_18 : allB 4 (fun d => maskLine 0 (72 + d)) = true := by decide +kernel
theorem mask_0_19 : allB 4 (fun d => maskLine 0 (76 + d)) = true := by decide +kernel
theorem mask_0_20 : allB 4 (fun d => maskLine 0 (80 + d)) = true := by decide +kernel
theorem mask_0_21 : allB 4 (fun d => maskLine 0 (84 + d)) = true := by decide +kernel
theorem mask_0_22 : allB 4 (fun d => maskLine 0 (88 + d)) = true := by decide +kernel
theorem mask_0_23 : allB 4 (fun d => maskLine 0 (92 + d)) = true := by decide +kernel
end TK16R
