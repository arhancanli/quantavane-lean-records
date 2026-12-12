import TK64RI.Alg
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace TK64R
noncomputable section
theorem mk_1_N_5 : allR 20 4 (fun l => dot (pt l) (ent 1 N) != 0 || maskLine 1 l) = true := by decide +kernel
theorem mk_1_N_6 : allR 24 4 (fun l => dot (pt l) (ent 1 N) != 0 || maskLine 1 l) = true := by decide +kernel
theorem mk_1_N_7 : allR 28 4 (fun l => dot (pt l) (ent 1 N) != 0 || maskLine 1 l) = true := by decide +kernel
theorem mk_1_N_8 : allR 32 4 (fun l => dot (pt l) (ent 1 N) != 0 || maskLine 1 l) = true := by decide +kernel
theorem mk_1_N_9 : allR 36 4 (fun l => dot (pt l) (ent 1 N) != 0 || maskLine 1 l) = true := by decide +kernel
theorem mk_1_N_10 : allR 40 4 (fun l => dot (pt l) (ent 1 N) != 0 || maskLine 1 l) = true := by decide +kernel
theorem mk_1_N_11 : allR 44 4 (fun l => dot (pt l) (ent 1 N) != 0 || maskLine 1 l) = true := by decide +kernel
theorem mk_1_N_12 : allR 48 4 (fun l => dot (pt l) (ent 1 N) != 0 || maskLine 1 l) = true := by decide +kernel

end
end TK64R
