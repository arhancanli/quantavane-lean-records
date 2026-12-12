import TK16R.Defs
namespace TK16R
theorem mask_0_32 : allB 4 (fun d => maskLine 0 (128 + d)) = true := by decide +kernel
theorem mask_0_33 : allB 4 (fun d => maskLine 0 (132 + d)) = true := by decide +kernel
theorem mask_0_34 : allB 4 (fun d => maskLine 0 (136 + d)) = true := by decide +kernel
theorem mask_0_35 : allB 4 (fun d => maskLine 0 (140 + d)) = true := by decide +kernel
theorem mask_0_36 : allB 4 (fun d => maskLine 0 (144 + d)) = true := by decide +kernel
theorem mask_0_37 : allB 4 (fun d => maskLine 0 (148 + d)) = true := by decide +kernel
theorem mask_0_38 : allB 4 (fun d => maskLine 0 (152 + d)) = true := by decide +kernel
theorem mask_0_39 : allB 4 (fun d => maskLine 0 (156 + d)) = true := by decide +kernel
end TK16R
