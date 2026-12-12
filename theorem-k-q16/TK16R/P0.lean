import TK16R.Defs
namespace TK16R
theorem rows_0 : allB 2 (fun d => rowOK (0 + d)) = true := by decide +kernel
theorem rows_1 : allB 2 (fun d => rowOK (2 + d)) = true := by decide +kernel
theorem rows_2 : allB 2 (fun d => rowOK (4 + d)) = true := by decide +kernel
theorem rows_3 : allB 2 (fun d => rowOK (6 + d)) = true := by decide +kernel
theorem rows_4 : allB 2 (fun d => rowOK (8 + d)) = true := by decide +kernel
theorem rows_5 : allB 2 (fun d => rowOK (10 + d)) = true := by decide +kernel
theorem rows_6 : allB 2 (fun d => rowOK (12 + d)) = true := by decide +kernel
theorem rows_7 : allB 2 (fun d => rowOK (14 + d)) = true := by decide +kernel
end TK16R
