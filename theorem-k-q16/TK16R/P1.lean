import TK16R.Defs
namespace TK16R
theorem rows_8 : allB 2 (fun d => rowOK (16 + d)) = true := by decide +kernel
theorem rows_9 : allB 2 (fun d => rowOK (18 + d)) = true := by decide +kernel
theorem rows_10 : allB 2 (fun d => rowOK (20 + d)) = true := by decide +kernel
theorem rows_11 : allB 2 (fun d => rowOK (22 + d)) = true := by decide +kernel
theorem rows_12 : allB 2 (fun d => rowOK (24 + d)) = true := by decide +kernel
theorem rows_13 : allB 2 (fun d => rowOK (26 + d)) = true := by decide +kernel
theorem rows_14 : allB 2 (fun d => rowOK (28 + d)) = true := by decide +kernel
theorem rows_15 : allB 2 (fun d => rowOK (30 + d)) = true := by decide +kernel
end TK16R
