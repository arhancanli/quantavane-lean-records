import TK16R.Defs
namespace TK16R
theorem mask_1_67 : allB 4 (fun d => maskLine 1 (268 + d)) = true := by decide +kernel
theorem mask_1_68 : allB 1 (fun d => maskLine 1 (272 + d)) = true := by decide +kernel
theorem mask_2_0 : allB 4 (fun d => maskLine 2 (0 + d)) = true := by decide +kernel
theorem mask_2_1 : allB 4 (fun d => maskLine 2 (4 + d)) = true := by decide +kernel
theorem mask_2_2 : allB 4 (fun d => maskLine 2 (8 + d)) = true := by decide +kernel
theorem mask_2_3 : allB 4 (fun d => maskLine 2 (12 + d)) = true := by decide +kernel
theorem mask_2_4 : allB 4 (fun d => maskLine 2 (16 + d)) = true := by decide +kernel
theorem mask_2_5 : allB 4 (fun d => maskLine 2 (20 + d)) = true := by decide +kernel
end TK16R
