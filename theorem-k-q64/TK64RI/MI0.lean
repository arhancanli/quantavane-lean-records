import TK64RI.Alg
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace TK64R
noncomputable section
theorem mk_0_0_0 : allR 0 4100 (fun l => dot (pt l) (ent 0 0) != 0 || maskLine 0 l) = true := by decide +kernel
theorem mk_0_0_1 : allR 4100 4 (fun l => dot (pt l) (ent 0 0) != 0 || maskLine 0 l) = true := by decide +kernel
theorem mk_0_0_2 : allR 4104 4 (fun l => dot (pt l) (ent 0 0) != 0 || maskLine 0 l) = true := by decide +kernel
theorem mk_0_0_3 : allR 4108 4 (fun l => dot (pt l) (ent 0 0) != 0 || maskLine 0 l) = true := by decide +kernel
theorem mk_0_0_4 : allR 4112 4 (fun l => dot (pt l) (ent 0 0) != 0 || maskLine 0 l) = true := by decide +kernel
theorem mk_0_0_5 : allR 4116 4 (fun l => dot (pt l) (ent 0 0) != 0 || maskLine 0 l) = true := by decide +kernel
theorem mk_0_0_6 : allR 4120 4 (fun l => dot (pt l) (ent 0 0) != 0 || maskLine 0 l) = true := by decide +kernel
theorem mk_0_0_7 : allR 4124 4 (fun l => dot (pt l) (ent 0 0) != 0 || maskLine 0 l) = true := by decide +kernel

end
end TK64R
