import TK64I.Alg
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace TK64
noncomputable section
theorem pc_0_8 : allR 8001 321 (fun b => pairX 0 b) = true := by decide +kernel

end
end TK64
