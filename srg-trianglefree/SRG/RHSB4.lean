import SRG.RHSD
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace SRG.RHS
theorem b4 : allR (rowOK 100 22 0 6 adj) 40 10 = true := by decide +kernel
end SRG.RHS
