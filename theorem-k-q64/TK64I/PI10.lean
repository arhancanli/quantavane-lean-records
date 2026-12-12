import TK64I.Alg
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace TK64
noncomputable section
theorem pc_N_1 : allR 5162 1000 (fun b => pairX N b) = true := by decide +kernel

end
end TK64
