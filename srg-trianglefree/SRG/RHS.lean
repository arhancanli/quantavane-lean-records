import SRG.RHSB0
import SRG.RHSB1
import SRG.RHSB2
import SRG.RHSB3
import SRG.RHSB4
import SRG.RHSB5
import SRG.RHSB6
import SRG.RHSB7
import SRG.RHSB8
import SRG.RHSB9
/-! RHS (RED: edge 0-1 removed, block 0 must FAIL): the Higman-Sims graph (trianglefree_srg.py hs) is srg(100,22,0,6) and triangle-free. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace SRG.RHS
theorem chk_ok : chk 100 22 0 6 adj = true := by
  rw [chk_eq]; apply allB_of; intro u hu
  by_cases h0 : u < 10
  · exact allR_spec _ 0 10 b0 u (by omega) (by omega)
  by_cases h1 : u < 20
  · exact allR_spec _ 10 10 b1 u (by omega) (by omega)
  by_cases h2 : u < 30
  · exact allR_spec _ 20 10 b2 u (by omega) (by omega)
  by_cases h3 : u < 40
  · exact allR_spec _ 30 10 b3 u (by omega) (by omega)
  by_cases h4 : u < 50
  · exact allR_spec _ 40 10 b4 u (by omega) (by omega)
  by_cases h5 : u < 60
  · exact allR_spec _ 50 10 b5 u (by omega) (by omega)
  by_cases h6 : u < 70
  · exact allR_spec _ 60 10 b6 u (by omega) (by omega)
  by_cases h7 : u < 80
  · exact allR_spec _ 70 10 b7 u (by omega) (by omega)
  by_cases h8 : u < 90
  · exact allR_spec _ 80 10 b8 u (by omega) (by omega)
  exact allR_spec _ 90 10 b9 u (by omega) (by omega)
theorem srg : IsSRG 100 22 0 6 adj := chk_sound _ _ _ _ _ chk_ok
theorem triangle_free : ∀ u v w, u < 100 → v < 100 → w < 100 →
    adj u v = true → adj u w = true → adj v w = true → False := trianglefree _ _ _ _ srg
end SRG.RHS
#print axioms SRG.RHS.srg
#print axioms SRG.RHS.triangle_free
