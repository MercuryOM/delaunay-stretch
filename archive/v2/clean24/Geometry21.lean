import Lean21A
import Lean21C
import Lean21D
import Lean21E
import Lean21F
import Lean21G
import Lean21H
import Lean21I
import Lean21J
import Lean21K
import Lean21L
import Lean21M
import Lean21N
import Lower20
open Real Set Filter Topology DT DT.Lean13K DT.Lean16H DT.CoverageLedger
open scoped RealInnerProductSpace Classical
namespace DT.Layer20
noncomputable section
open DT.Lean13E DT.Path19 DT.Anchored19
open DT.Lean20M

namespace Plan
variable (p : Plan)

lemma core_split : p.Core = ground p.primary ∪ ground p.outer := image_union _ _ _
theorem geometry (a : p.Data) : p.Layout := by
  have b := p.bounds a
  refine ⟨b, Lean21F.outer_atAxis p b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Lean21N.clear0_T0 b⟩
  · rw [p.core_split]
    exact coreBand.union (Lean21C.primaryBand_of_bounds p b) (Lean21F.outer_coreBand p b)
  · rw [p.unit_ground]
    exact poolBand.union (poolBand.union (Lean21D.circleBand_of_bounds p b)
      (Lean21E.secondBand p)) (Lean21G.inner_poolBand p b)
  · rw [p.core_split]
    exact merge p.front_empty (Lean21I.central_empty_outer_core_boundary p b)
  · rw [p.core_split]
    exact (p.main_zero (Lean21J.clear_zero_central p b).touch).union (Lean21I.switch0_touch_outer p b)
  · rw [p.core_split]
    exact (Lean21J.clear_one_primary p b).touch.union (Lean21I.switch1_touch_outer p b)
  · exact touch.union (Lean21K.touch_zero_second p) (Lean21M.touch_zero_inner p b)
  · rw [p.unit_ground]
    exact ((Lean21D.clear_one_arc_of_data p a).touch.union (Lean21K.touch_one_second p)).union
      (Lean21M.touch_one_inner p b)
  · rw [p.unit_ground]
    exact ((Lean21L.touch_two_arc_of_data p a).union (Lean21K.clear_two_second p b).touch).union
      (Lean21M.touch_two_inner p b)

theorem barricade (a : p.Data) (w : p.Layout) :
    FourGuards (rightPool (p.config w)) p.E p.m := Lean21H.fourGuards p a

open DT.Lean20D
theorem inputs (gx : OG0Box.mem (p.s.O p.G 0)) (gy : OG1Box.mem (p.s.O p.G 1))
    (hx : OH0Box.mem (p.s.O p.H 0)) (hy : OH1Box.mem (p.s.O p.H 1)) : p.Data :=
  ⟨Lean21A.plan_rg p, Lean21A.plan_rh p, gx, gy, hx, hy⟩
#print axioms geometry
#print axioms barricade
#print axioms inputs
end Plan
end
end DT.Layer20
