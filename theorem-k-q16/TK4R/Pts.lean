import TK4R.Defs
namespace TK4R
/-- the N points are distinct normalized vectors, so they are all of PG(2,q) -/
theorem pts_0 : allB 21 (fun d => allB (0 + d) (fun j => pt (0 + d) != pt j)) = true := by decide +kernel
end TK4R
