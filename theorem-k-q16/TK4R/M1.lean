import TK4R.Defs
namespace TK4R
theorem mask_1_2 : allB 4 (fun d => maskLine 1 (8 + d)) = true := by decide +kernel
theorem mask_1_3 : allB 4 (fun d => maskLine 1 (12 + d)) = true := by decide +kernel
theorem mask_1_4 : allB 4 (fun d => maskLine 1 (16 + d)) = true := by decide +kernel
theorem mask_1_5 : allB 1 (fun d => maskLine 1 (20 + d)) = true := by decide +kernel
theorem mask_2_0 : allB 4 (fun d => maskLine 2 (0 + d)) = true := by decide +kernel
theorem mask_2_1 : allB 4 (fun d => maskLine 2 (4 + d)) = true := by decide +kernel
theorem mask_2_2 : allB 4 (fun d => maskLine 2 (8 + d)) = true := by decide +kernel
theorem mask_2_3 : allB 4 (fun d => maskLine 2 (12 + d)) = true := by decide +kernel
end TK4R
