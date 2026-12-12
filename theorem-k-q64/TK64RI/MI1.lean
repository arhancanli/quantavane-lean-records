import TK64RI.Alg
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace TK64R
noncomputable section
theorem mk_0_0_8 : allR 4128 4 (fun l => dot (pt l) (ent 0 0) != 0 || maskLine 0 l) = true := by decide +kernel
theorem mk_0_0_9 : allR 4132 4 (fun l => dot (pt l) (ent 0 0) != 0 || maskLine 0 l) = true := by decide +kernel
theorem mk_0_0_10 : allR 4136 4 (fun l => dot (pt l) (ent 0 0) != 0 || maskLine 0 l) = true := by decide +kernel
theorem mk_0_0_11 : allR 4140 4 (fun l => dot (pt l) (ent 0 0) != 0 || maskLine 0 l) = true := by decide +kernel
theorem mk_0_0_12 : allR 4144 4 (fun l => dot (pt l) (ent 0 0) != 0 || maskLine 0 l) = true := by decide +kernel
theorem mk_0_0_13 : allR 4148 4 (fun l => dot (pt l) (ent 0 0) != 0 || maskLine 0 l) = true := by decide +kernel
theorem mk_0_0_14 : allR 4152 4 (fun l => dot (pt l) (ent 0 0) != 0 || maskLine 0 l) = true := by decide +kernel
theorem mk_0_0_15 : allR 4156 4 (fun l => dot (pt l) (ent 0 0) != 0 || maskLine 0 l) = true := by decide +kernel

end
end TK64R
