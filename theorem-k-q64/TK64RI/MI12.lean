import TK64RI.Alg
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace TK64R
noncomputable section
theorem mk_2_N_11 : allR 44 4 (fun l => dot (pt l) (ent 2 N) != 0 || maskLine 2 l) = true := by decide +kernel
theorem mk_2_N_12 : allR 48 4 (fun l => dot (pt l) (ent 2 N) != 0 || maskLine 2 l) = true := by decide +kernel
theorem mk_2_N_13 : allR 52 4 (fun l => dot (pt l) (ent 2 N) != 0 || maskLine 2 l) = true := by decide +kernel
theorem mk_2_N_14 : allR 56 4 (fun l => dot (pt l) (ent 2 N) != 0 || maskLine 2 l) = true := by decide +kernel
theorem mk_2_N_15 : allR 60 4 (fun l => dot (pt l) (ent 2 N) != 0 || maskLine 2 l) = true := by decide +kernel
theorem mk_2_N_16 : allR 64 4097 (fun l => dot (pt l) (ent 2 N) != 0 || maskLine 2 l) = true := by decide +kernel

end
end TK64R
