import SRG.Common
/-! Gewirtz: the graph built by trianglefree_srg.py gewirtz (Golay code / S(3,6,22)); GREEN.
Vertex u has adjacency row `row u` (bit v set iff u ~ v). Theorems: srg(56,10,0,2) and triangle-free. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace SRG.Gewirtz
def row (u : Nat) : Nat := (cond (Nat.blt u 28) (cond (Nat.blt u 14) (cond (Nat.blt u 7) (cond (Nat.blt u 3) (cond (Nat.blt u 1) 45826132817215488 (cond (Nat.blt u 2) 23649975959289856 38387561650978816)) (cond (Nat.blt u 5) (cond (Nat.blt u 4) 4805356781830144 31648342937174016) (cond (Nat.blt u 6) 21113921841135616 3408760996888576))) (cond (Nat.blt u 10) (cond (Nat.blt u 8) 37717758766612480 (cond (Nat.blt u 9) 36319096052383744 6966511063662592)) (cond (Nat.blt u 12) (cond (Nat.blt u 11) 9289263046459392 18159879925858304) (cond (Nat.blt u 13) 161679758524416 10133240369774592)))) (cond (Nat.blt u 21) (cond (Nat.blt u 17) (cond (Nat.blt u 15) 44191506825216 (cond (Nat.blt u 16) 598702676836352 53198770598369280)) (cond (Nat.blt u 19) (cond (Nat.blt u 18) 18340678585037440 1742863368982272) (cond (Nat.blt u 20) 40708404406133856 18647729018262592))) (cond (Nat.blt u 24) (cond (Nat.blt u 22) 96804267927584 (cond (Nat.blt u 23) 27023900403598144 2819221096509712)) (cond (Nat.blt u 26) (cond (Nat.blt u 25) 9029209083101856 1267497462415664) (cond (Nat.blt u 27) 423455858131152 2262813720448144))))) (cond (Nat.blt u 42) (cond (Nat.blt u 35) (cond (Nat.blt u 31) (cond (Nat.blt u 29) 19289832022901772 (cond (Nat.blt u 30) 1002754742968326 36034294745965064)) (cond (Nat.blt u 33) (cond (Nat.blt u 32) 4506348491385092 36031270997739010) (cond (Nat.blt u 34) 11434920932016522 70781212594434))) (cond (Nat.blt u 38) (cond (Nat.blt u 36) 4508135152686212 (cond (Nat.blt u 37) 72018024745096 20266249930170377)) (cond (Nat.blt u 40) (cond (Nat.blt u 39) 9570170716686412 2269462900409347) (cond (Nat.blt u 41) 9016065208356902 1161090859798569)))) (cond (Nat.blt u 49) (cond (Nat.blt u 45) (cond (Nat.blt u 43) 316694807447619 (cond (Nat.blt u 44) 4504699543896385 36029347330789464)) (cond (Nat.blt u 47) (cond (Nat.blt u 46) 6605660667924 1407460786045461) (cond (Nat.blt u 48) 9496435201 74767394866472))) (cond (Nat.blt u 52) (cond (Nat.blt u 50) 4503875051880609 (cond (Nat.blt u 51) 72568069759170 695927374436)) (cond (Nat.blt u 54) (cond (Nat.blt u 53) 571782554255898 1383000515601) (cond (Nat.blt u 55) 36028934731728946 18031996064825733))))))
def adj (u v : Nat) : Bool := bit (row u) v
theorem chk_ok : chk 56 10 0 2 adj = true := by decide +kernel
theorem srg : IsSRG 56 10 0 2 adj := chk_sound _ _ _ _ _ chk_ok
theorem triangle_free : ∀ u v w, u < 56 → v < 56 → w < 56 →
    adj u v = true → adj u w = true → adj v w = true → False := trianglefree _ _ _ _ srg
end SRG.Gewirtz
#print axioms SRG.Gewirtz.srg
#print axioms SRG.Gewirtz.triangle_free
