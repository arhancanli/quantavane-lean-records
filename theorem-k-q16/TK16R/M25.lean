import TK16R.Defs
namespace TK16R
theorem mask_2_62 : allB 4 (fun d => maskLine 2 (248 + d)) = true := by decide +kernel
theorem mask_2_63 : allB 4 (fun d => maskLine 2 (252 + d)) = true := by decide +kernel
theorem mask_2_64 : allB 4 (fun d => maskLine 2 (256 + d)) = true := by decide +kernel
theorem mask_2_65 : allB 4 (fun d => maskLine 2 (260 + d)) = true := by decide +kernel
theorem mask_2_66 : allB 4 (fun d => maskLine 2 (264 + d)) = true := by decide +kernel
theorem mask_2_67 : allB 4 (fun d => maskLine 2 (268 + d)) = true := by decide +kernel
theorem mask_2_68 : allB 1 (fun d => maskLine 2 (272 + d)) = true := by decide +kernel
end TK16R
