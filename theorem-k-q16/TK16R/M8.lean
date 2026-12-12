import TK16R.Defs
namespace TK16R
theorem mask_0_64 : allB 4 (fun d => maskLine 0 (256 + d)) = true := by decide +kernel
theorem mask_0_65 : allB 4 (fun d => maskLine 0 (260 + d)) = true := by decide +kernel
theorem mask_0_66 : allB 4 (fun d => maskLine 0 (264 + d)) = true := by decide +kernel
theorem mask_0_67 : allB 4 (fun d => maskLine 0 (268 + d)) = true := by decide +kernel
theorem mask_0_68 : allB 1 (fun d => maskLine 0 (272 + d)) = true := by decide +kernel
theorem mask_1_0 : allB 4 (fun d => maskLine 1 (0 + d)) = true := by decide +kernel
theorem mask_1_1 : allB 4 (fun d => maskLine 1 (4 + d)) = true := by decide +kernel
theorem mask_1_2 : allB 4 (fun d => maskLine 1 (8 + d)) = true := by decide +kernel
end TK16R
