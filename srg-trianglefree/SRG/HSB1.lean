import SRG.HSD
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace SRG.HS
theorem b1 : allR (rowOK 100 22 0 6 adj) 10 10 = true := by decide +kernel
end SRG.HS
