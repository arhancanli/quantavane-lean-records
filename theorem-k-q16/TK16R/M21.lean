import TK16R.Defs
namespace TK16R
theorem mask_2_30 : allB 4 (fun d => maskLine 2 (120 + d)) = true := by decide +kernel
theorem mask_2_31 : allB 4 (fun d => maskLine 2 (124 + d)) = true := by decide +kernel
theorem mask_2_32 : allB 4 (fun d => maskLine 2 (128 + d)) = true := by decide +kernel
theorem mask_2_33 : allB 4 (fun d => maskLine 2 (132 + d)) = true := by decide +kernel
theorem mask_2_34 : allB 4 (fun d => maskLine 2 (136 + d)) = true := by decide +kernel
theorem mask_2_35 : allB 4 (fun d => maskLine 2 (140 + d)) = true := by decide +kernel
theorem mask_2_36 : allB 4 (fun d => maskLine 2 (144 + d)) = true := by decide +kernel
theorem mask_2_37 : allB 4 (fun d => maskLine 2 (148 + d)) = true := by decide +kernel
end TK16R
