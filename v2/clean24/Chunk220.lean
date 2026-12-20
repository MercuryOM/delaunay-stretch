import Grid22
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
open DT.Path19 DT.Anchored19
namespace DT.Central22
noncomputable section

open DT.I22 DT.I22.B
variable {U X z a : ℝ} {x : ℝ → ℝ} {i j : B}
set_option maxHeartbeats 15000000
set_option maxRecDepth 16384
theorem ok0 : run pitch 0 32 = true := by rfl
theorem ok32 : run pitch 32 32 = true := by rfl
theorem ok64 : run pitch 64 32 = true := by rfl
theorem ok96 : run pitch 96 32 = true := by rfl
theorem ok128 : run pitch 128 32 = true := by rfl
theorem ok160 : run pitch 160 32 = true := by rfl
theorem ok192 : run pitch 192 32 = true := by rfl
theorem ok224 : run pitch 224 32 = true := by rfl
theorem batch0 : run pitch 0 256 = true :=
  group 0 32 224 ok0 (group 32 32 192 ok32 (group 64 32 160 ok64 (group 96 32 128 ok96 (group 128 32 96 ok128 (group 160 32 64 ok160 (group 192 32 32 ok192 (ok224)))))))
#print axioms batch0
end
end DT.Central22
