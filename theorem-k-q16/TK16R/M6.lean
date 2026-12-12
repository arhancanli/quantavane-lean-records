import TK16R.Defs
namespace TK16R
theorem mask_0_48 : allB 4 (fun d => maskLine 0 (192 + d)) = true := by decide +kernel
theorem mask_0_49 : allB 4 (fun d => maskLine 0 (196 + d)) = true := by decide +kernel
theorem mask_0_50 : allB 4 (fun d => maskLine 0 (200 + d)) = true := by decide +kernel
theorem mask_0_51 : allB 4 (fun d => maskLine 0 (204 + d)) = true := by decide +kernel
theorem mask_0_52 : allB 4 (fun d => maskLine 0 (208 + d)) = true := by decide +kernel
theorem mask_0_53 : allB 4 (fun d => maskLine 0 (212 + d)) = true := by decide +kernel
theorem mask_0_54 : allB 4 (fun d => maskLine 0 (216 + d)) = true := by decide +kernel
theorem mask_0_55 : allB 4 (fun d => maskLine 0 (220 + d)) = true := by decide +kernel
end TK16R
