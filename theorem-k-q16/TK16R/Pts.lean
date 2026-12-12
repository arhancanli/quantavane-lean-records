import TK16R.Defs
namespace TK16R
/-- the N points are distinct normalized vectors, so they are all of PG(2,q) -/
theorem pts_0 : allB 40 (fun d => allB (0 + d) (fun j => pt (0 + d) != pt j)) = true := by decide +kernel
theorem pts_1 : allB 40 (fun d => allB (40 + d) (fun j => pt (40 + d) != pt j)) = true := by decide +kernel
theorem pts_2 : allB 40 (fun d => allB (80 + d) (fun j => pt (80 + d) != pt j)) = true := by decide +kernel
theorem pts_3 : allB 40 (fun d => allB (120 + d) (fun j => pt (120 + d) != pt j)) = true := by decide +kernel
theorem pts_4 : allB 40 (fun d => allB (160 + d) (fun j => pt (160 + d) != pt j)) = true := by decide +kernel
theorem pts_5 : allB 40 (fun d => allB (200 + d) (fun j => pt (200 + d) != pt j)) = true := by decide +kernel
theorem pts_6 : allB 33 (fun d => allB (240 + d) (fun j => pt (240 + d) != pt j)) = true := by decide +kernel
end TK16R
