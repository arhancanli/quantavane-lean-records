import TK64RI.Alg
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace TK64R
noncomputable section
theorem pc_N_4 : allR 8162 160 (fun b => pairX N b) = true := by decide +kernel

end
end TK64R
