import TK16R.Defs
namespace TK16R
theorem rows_16 : allB 2 (fun d => rowOK (32 + d)) = true := by decide +kernel
theorem rows_17 : allB 2 (fun d => rowOK (34 + d)) = true := by decide +kernel
theorem rows_18 : allB 2 (fun d => rowOK (36 + d)) = true := by decide +kernel
theorem rows_19 : allB 2 (fun d => rowOK (38 + d)) = true := by decide +kernel
theorem rows_20 : allB 2 (fun d => rowOK (40 + d)) = true := by decide +kernel
theorem rows_21 : allB 2 (fun d => rowOK (42 + d)) = true := by decide +kernel
theorem rows_22 : allB 3 (fun d => rowOK (44 + d)) = true := by decide +kernel
theorem rows_23 : allB 3 (fun d => rowOK (47 + d)) = true := by decide +kernel
end TK16R
