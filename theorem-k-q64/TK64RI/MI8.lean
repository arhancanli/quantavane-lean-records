import TK64RI.Alg
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace TK64R
noncomputable section
theorem mk_1_N_13 : allR 52 4 (fun l => dot (pt l) (ent 1 N) != 0 || maskLine 1 l) = true := by decide +kernel
theorem mk_1_N_14 : allR 56 4 (fun l => dot (pt l) (ent 1 N) != 0 || maskLine 1 l) = true := by decide +kernel
theorem mk_1_N_15 : allR 60 4 (fun l => dot (pt l) (ent 1 N) != 0 || maskLine 1 l) = true := by decide +kernel
theorem mk_1_N_16 : allR 64 4097 (fun l => dot (pt l) (ent 1 N) != 0 || maskLine 1 l) = true := by decide +kernel
theorem mk_2_0_0 : allR 0 4100 (fun l => dot (pt l) (ent 2 0) != 0 || maskLine 2 l) = true := by decide +kernel
theorem mk_2_0_1 : allR 4100 4 (fun l => dot (pt l) (ent 2 0) != 0 || maskLine 2 l) = true := by decide +kernel
theorem mk_2_0_2 : allR 4104 4 (fun l => dot (pt l) (ent 2 0) != 0 || maskLine 2 l) = true := by decide +kernel
theorem mk_2_0_3 : allR 4108 4 (fun l => dot (pt l) (ent 2 0) != 0 || maskLine 2 l) = true := by decide +kernel

end
end TK64R
