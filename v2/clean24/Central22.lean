import United21
import Chunk220
import Chunk221
import Glue22
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
open DT.Path19 DT.Anchored19
namespace DT.Central22
noncomputable section

open DT.I22 DT.I22.B
variable {U X z a : ℝ} {x : ℝ → ℝ} {i j : B}

theorem all_tests : run pitch 0 512 = true := group 0 256 256 batch0 batch1
theorem curvature (b : Branch U X x) :
    ∀ a ∈ Icc (prop3A X) (prop3A X+prop3Rad),
      prop3PhiPP U (profile U x) (D1 U x) (D2 U x) prop3Slope X a ≤ 0 :=
  PP b all_tests
theorem central (b : Branch U X x) : CentralTest U X x := from_run b all_tests
theorem central_comparison (b : Branch U X x) : Property3 U X (profile U x) :=
  prop_threeZ b.a.hx.1 b.a.hx.2 b.a.eq b.tr b.a.init (central b)
open DT.Layer20
theorem target {lag : ℕ} (m : 0 < lag) (lo : fixed.Compare lag) (c : CJ UOut)
    (s : BaseSwitch UOut fixed.X)
    (out : ∀ y, Branch fixed.U fixed.X y → Exterior fixed.U (profile fixed.U y))
    (mix : ∀ y, Branch fixed.U fixed.X y → MixCheck fixed.U (profile fixed.U y)) :
    DT.Target := Outer21.target m lo c s fun y b => ⟨out y b,central b,mix y b⟩
#print axioms all_tests
#print axioms curvature
#print axioms central_comparison
#print axioms target
#check target
end
end DT.Central22
