import TK64RI.Alg
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace TK64R
noncomputable section
theorem mk_1_0_14 : allR 4152 4 (fun l => dot (pt l) (ent 1 0) != 0 || maskLine 1 l) = true := by decide +kernel
theorem mk_1_0_15 : allR 4156 4 (fun l => dot (pt l) (ent 1 0) != 0 || maskLine 1 l) = true := by decide +kernel
theorem mk_1_0_16 : allR 4160 1 (fun l => dot (pt l) (ent 1 0) != 0 || maskLine 1 l) = true := by decide +kernel
theorem mk_1_N_0 : allR 0 4 (fun l => dot (pt l) (ent 1 N) != 0 || maskLine 1 l) = true := by decide +kernel
theorem mk_1_N_1 : allR 4 4 (fun l => dot (pt l) (ent 1 N) != 0 || maskLine 1 l) = true := by decide +kernel
theorem mk_1_N_2 : allR 8 4 (fun l => dot (pt l) (ent 1 N) != 0 || maskLine 1 l) = true := by decide +kernel
theorem mk_1_N_3 : allR 12 4 (fun l => dot (pt l) (ent 1 N) != 0 || maskLine 1 l) = true := by decide +kernel
theorem mk_1_N_4 : allR 16 4 (fun l => dot (pt l) (ent 1 N) != 0 || maskLine 1 l) = true := by decide +kernel

end
end TK64R
