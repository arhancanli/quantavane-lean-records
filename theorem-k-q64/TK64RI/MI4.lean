import TK64RI.Alg
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace TK64R
noncomputable section
theorem mk_0_N_15 : allR 4156 4 (fun l => dot (pt l) (ent 0 N) != 0 || maskLine 0 l) = true := by decide +kernel
theorem mk_0_N_16 : allR 4160 1 (fun l => dot (pt l) (ent 0 N) != 0 || maskLine 0 l) = true := by decide +kernel
theorem mk_1_0_0 : allR 0 4100 (fun l => dot (pt l) (ent 1 0) != 0 || maskLine 1 l) = true := by decide +kernel
theorem mk_1_0_1 : allR 4100 4 (fun l => dot (pt l) (ent 1 0) != 0 || maskLine 1 l) = true := by decide +kernel
theorem mk_1_0_2 : allR 4104 4 (fun l => dot (pt l) (ent 1 0) != 0 || maskLine 1 l) = true := by decide +kernel
theorem mk_1_0_3 : allR 4108 4 (fun l => dot (pt l) (ent 1 0) != 0 || maskLine 1 l) = true := by decide +kernel
theorem mk_1_0_4 : allR 4112 4 (fun l => dot (pt l) (ent 1 0) != 0 || maskLine 1 l) = true := by decide +kernel
theorem mk_1_0_5 : allR 4116 4 (fun l => dot (pt l) (ent 1 0) != 0 || maskLine 1 l) = true := by decide +kernel

end
end TK64R
