import TK16R.Defs
namespace TK16R
theorem mask_0_0 : allB 4 (fun d => maskLine 0 (0 + d)) = true := by decide +kernel
theorem mask_0_1 : allB 4 (fun d => maskLine 0 (4 + d)) = true := by decide +kernel
theorem mask_0_2 : allB 4 (fun d => maskLine 0 (8 + d)) = true := by decide +kernel
theorem mask_0_3 : allB 4 (fun d => maskLine 0 (12 + d)) = true := by decide +kernel
theorem mask_0_4 : allB 4 (fun d => maskLine 0 (16 + d)) = true := by decide +kernel
theorem mask_0_5 : allB 4 (fun d => maskLine 0 (20 + d)) = true := by decide +kernel
theorem mask_0_6 : allB 4 (fun d => maskLine 0 (24 + d)) = true := by decide +kernel
theorem mask_0_7 : allB 4 (fun d => maskLine 0 (28 + d)) = true := by decide +kernel
end TK16R
