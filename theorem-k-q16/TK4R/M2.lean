import TK4R.Defs
namespace TK4R
theorem mask_2_4 : allB 4 (fun d => maskLine 2 (16 + d)) = true := by decide +kernel
theorem mask_2_5 : allB 1 (fun d => maskLine 2 (20 + d)) = true := by decide +kernel
end TK4R
