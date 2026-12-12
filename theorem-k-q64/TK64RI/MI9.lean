import TK64RI.Alg
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace TK64R
noncomputable section
theorem mk_2_0_4 : allR 4112 4 (fun l => dot (pt l) (ent 2 0) != 0 || maskLine 2 l) = true := by decide +kernel
theorem mk_2_0_5 : allR 4116 4 (fun l => dot (pt l) (ent 2 0) != 0 || maskLine 2 l) = true := by decide +kernel
theorem mk_2_0_6 : allR 4120 4 (fun l => dot (pt l) (ent 2 0) != 0 || maskLine 2 l) = true := by decide +kernel
theorem mk_2_0_7 : allR 4124 4 (fun l => dot (pt l) (ent 2 0) != 0 || maskLine 2 l) = true := by decide +kernel
theorem mk_2_0_8 : allR 4128 4 (fun l => dot (pt l) (ent 2 0) != 0 || maskLine 2 l) = true := by decide +kernel
theorem mk_2_0_9 : allR 4132 4 (fun l => dot (pt l) (ent 2 0) != 0 || maskLine 2 l) = true := by decide +kernel
theorem mk_2_0_10 : allR 4136 4 (fun l => dot (pt l) (ent 2 0) != 0 || maskLine 2 l) = true := by decide +kernel
theorem mk_2_0_11 : allR 4140 4 (fun l => dot (pt l) (ent 2 0) != 0 || maskLine 2 l) = true := by decide +kernel

end
end TK64R
