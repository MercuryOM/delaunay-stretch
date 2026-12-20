import Grid22
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
open DT.Path19 DT.Anchored19
namespace DT.Central22
noncomputable section

open DT.I22 DT.I22.B
variable {U X z a : ℝ} {x : ℝ → ℝ} {i j : B}
set_option maxHeartbeats 15000000
set_option maxRecDepth 16384
theorem ok256 : run pitch 256 32 = true := by rfl
theorem ok288 : run pitch 288 32 = true := by rfl
theorem ok320 : run pitch 320 32 = true := by rfl
theorem ok352 : run pitch 352 32 = true := by rfl
theorem ok384 : run pitch 384 32 = true := by rfl
theorem ok416 : run pitch 416 32 = true := by rfl
theorem ok448 : run pitch 448 32 = true := by rfl
theorem ok480 : run pitch 480 32 = true := by rfl
theorem batch1 : run pitch 256 256 = true :=
  group 256 32 224 ok256 (group 288 32 192 ok288 (group 320 32 160 ok320 (group 352 32 128 ok352 (group 384 32 96 ok384 (group 416 32 64 ok416 (group 448 32 32 ok448 (ok480)))))))
#print axioms batch1
end
end DT.Central22
