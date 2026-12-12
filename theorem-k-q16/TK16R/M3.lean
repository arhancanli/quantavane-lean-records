import TK16R.Defs
namespace TK16R
theorem mask_0_24 : allB 4 (fun d => maskLine 0 (96 + d)) = true := by decide +kernel
theorem mask_0_25 : allB 4 (fun d => maskLine 0 (100 + d)) = true := by decide +kernel
theorem mask_0_26 : allB 4 (fun d => maskLine 0 (104 + d)) = true := by decide +kernel
theorem mask_0_27 : allB 4 (fun d => maskLine 0 (108 + d)) = true := by decide +kernel
theorem mask_0_28 : allB 4 (fun d => maskLine 0 (112 + d)) = true := by decide +kernel
theorem mask_0_29 : allB 4 (fun d => maskLine 0 (116 + d)) = true := by decide +kernel
theorem mask_0_30 : allB 4 (fun d => maskLine 0 (120 + d)) = true := by decide +kernel
theorem mask_0_31 : allB 4 (fun d => maskLine 0 (124 + d)) = true := by decide +kernel
end TK16R
