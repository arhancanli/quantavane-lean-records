import TK64RI.Alg
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace TK64R
noncomputable section
theorem pc_N_2 : allR 6162 1000 (fun b => pairX N b) = true := by decide +kernel

end
end TK64R
