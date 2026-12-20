import Attain26
import Round21
open Real Set Filter Topology Metric DT
open scoped RealInnerProductSpace Classical
namespace DT.GP26
noncomputable section
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1800000

open DT.Lean13K DT.Layer20
variable {D : RealConfigJointData} {i j : Idx} {x y : P}

theorem via_comparison (p : Plan) {lag : ℕ} (m : 0 < lag) (c : p.Compare lag) :
    ∃ T, Family p.U (mirrorX p.E) p.E T := by
  obtain ⟨w,i,h⟩ := p.comparisons m c
  obtain ⟨a,b⟩ := p.head_unit (by linarith [w.numbers.ml])
  exact of_tests h a.c b.c (p.head_axis w) (p.unit_axis w) a.w b.w (p.boundary w)
    ((div_eq_iff p.ideal.gap.ne').mp p.ideal.ratio)
#print axioms via_comparison

end
end DT.GP26

