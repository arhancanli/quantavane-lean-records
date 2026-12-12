import TK16R.Defs
namespace TK16R
theorem rows_80 : allB 4 (fun d => rowOK (234 + d)) = true := by decide +kernel
theorem rows_81 : allB 4 (fun d => rowOK (238 + d)) = true := by decide +kernel
theorem rows_82 : allB 4 (fun d => rowOK (242 + d)) = true := by decide +kernel
theorem rows_83 : allB 5 (fun d => rowOK (246 + d)) = true := by decide +kernel
theorem rows_84 : allB 5 (fun d => rowOK (251 + d)) = true := by decide +kernel
theorem rows_85 : allB 5 (fun d => rowOK (256 + d)) = true := by decide +kernel
theorem rows_86 : allB 5 (fun d => rowOK (261 + d)) = true := by decide +kernel
theorem rows_87 : allB 5 (fun d => rowOK (266 + d)) = true := by decide +kernel
end TK16R
