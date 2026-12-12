import TK4R.Defs
namespace TK4R
theorem mask_0_0 : allB 4 (fun d => maskLine 0 (0 + d)) = true := by decide +kernel
theorem mask_0_1 : allB 4 (fun d => maskLine 0 (4 + d)) = true := by decide +kernel
theorem mask_0_2 : allB 4 (fun d => maskLine 0 (8 + d)) = true := by decide +kernel
theorem mask_0_3 : allB 4 (fun d => maskLine 0 (12 + d)) = true := by decide +kernel
theorem mask_0_4 : allB 4 (fun d => maskLine 0 (16 + d)) = true := by decide +kernel
theorem mask_0_5 : allB 1 (fun d => maskLine 0 (20 + d)) = true := by decide +kernel
theorem mask_1_0 : allB 4 (fun d => maskLine 1 (0 + d)) = true := by decide +kernel
theorem mask_1_1 : allB 4 (fun d => maskLine 1 (4 + d)) = true := by decide +kernel
end TK4R
