import TK64RI.Alg
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace TK64R
noncomputable section
theorem pc_0_1 : allR 1001 1000 (fun b => pairX 0 b) = true := by decide +kernel

end
end TK64R
