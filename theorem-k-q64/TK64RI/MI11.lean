import TK64RI.Alg
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace TK64R
noncomputable section
theorem mk_2_N_3 : allR 12 4 (fun l => dot (pt l) (ent 2 N) != 0 || maskLine 2 l) = true := by decide +kernel
theorem mk_2_N_4 : allR 16 4 (fun l => dot (pt l) (ent 2 N) != 0 || maskLine 2 l) = true := by decide +kernel
theorem mk_2_N_5 : allR 20 4 (fun l => dot (pt l) (ent 2 N) != 0 || maskLine 2 l) = true := by decide +kernel
theorem mk_2_N_6 : allR 24 4 (fun l => dot (pt l) (ent 2 N) != 0 || maskLine 2 l) = true := by decide +kernel
theorem mk_2_N_7 : allR 28 4 (fun l => dot (pt l) (ent 2 N) != 0 || maskLine 2 l) = true := by decide +kernel
theorem mk_2_N_8 : allR 32 4 (fun l => dot (pt l) (ent 2 N) != 0 || maskLine 2 l) = true := by decide +kernel
theorem mk_2_N_9 : allR 36 4 (fun l => dot (pt l) (ent 2 N) != 0 || maskLine 2 l) = true := by decide +kernel
theorem mk_2_N_10 : allR 40 4 (fun l => dot (pt l) (ent 2 N) != 0 || maskLine 2 l) = true := by decide +kernel

end
end TK64R
