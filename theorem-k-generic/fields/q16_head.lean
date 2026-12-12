/- The explicit CPHF(3; 546, 16, 3) from Theorem K (Quantavane D3, 12 Dec 2026, step 38).TAG
The 273 points of PG(2,16) as g^k (k < 273) in GF(4096) = GF(16)[b]/(b^3 - c16), with inverses g^(4095-k);
pairwise independence decided for i < j (kernel), then TKGF.cphf_of_reps. -/
import TKGF
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
namespace TKGF16C
open Lean.Grind TKG TKG4 TKGF
attribute [local instance] Semiring.natCast Ring.intCast
abbrev GF4096 := K3 GF16 c16
