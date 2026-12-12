import TK16R.Defs
namespace TK16R
theorem rows_112 : allB 18 (fun d => rowOK (455 + d)) = true := by decide +kernel
theorem rows_113 : allB 25 (fun d => rowOK (473 + d)) = true := by decide +kernel
theorem rows_114 : allB 48 (fun d => rowOK (498 + d)) = true := by decide +kernel
end TK16R
