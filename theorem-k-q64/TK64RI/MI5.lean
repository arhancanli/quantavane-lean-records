import TK64RI.Alg
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace TK64R
noncomputable section
theorem mk_1_0_6 : allR 4120 4 (fun l => dot (pt l) (ent 1 0) != 0 || maskLine 1 l) = true := by decide +kernel
theorem mk_1_0_7 : allR 4124 4 (fun l => dot (pt l) (ent 1 0) != 0 || maskLine 1 l) = true := by decide +kernel
theorem mk_1_0_8 : allR 4128 4 (fun l => dot (pt l) (ent 1 0) != 0 || maskLine 1 l) = true := by decide +kernel
theorem mk_1_0_9 : allR 4132 4 (fun l => dot (pt l) (ent 1 0) != 0 || maskLine 1 l) = true := by decide +kernel
theorem mk_1_0_10 : allR 4136 4 (fun l => dot (pt l) (ent 1 0) != 0 || maskLine 1 l) = true := by decide +kernel
theorem mk_1_0_11 : allR 4140 4 (fun l => dot (pt l) (ent 1 0) != 0 || maskLine 1 l) = true := by decide +kernel
theorem mk_1_0_12 : allR 4144 4 (fun l => dot (pt l) (ent 1 0) != 0 || maskLine 1 l) = true := by decide +kernel
theorem mk_1_0_13 : allR 4148 4 (fun l => dot (pt l) (ent 1 0) != 0 || maskLine 1 l) = true := by decide +kernel

end
end TK64R
