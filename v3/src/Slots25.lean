import Stops25
import Lean25K
import Lean25N
import Lean25O
import Lean25R
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

open DT.Lean23J DT.Lean24M
set_option maxHeartbeats 2500000
theorem k01a11_ok (p : Plan) : Won p true (.main 1) (.copy 0 3) := by
  unfold Won
  rw [jumpB]
  apply Lean25K.seam0_tiles_of_CT_agrees
  exact Lean25A.main_upper_self_tiles p _ ⟨-p.X,⟨le_rfl,p.pars.hXG⟩,rfl⟩ _
    (Lean23L.topSite_mem_upper_negX p)
theorem k10a19_ok (p : Plan) : Won p false (.copy 0 2) (.copy 1 3) := by
  unfold Won
  rw [jumpT,jumpB]
  apply Lean25K.seam1_tiles_pool_of_WY_agrees
  rw [Lean23L.rep_one_upperH_eq_exitSite]
  exact k10a10_ok p _ (locExit p) _ (locP p)
theorem k05a08_ok (p : Plan) : Won p true (.main 5) (.copy 0 0) := by
  unfold Won
  rw [loc0]
  exact tiles_symm (Lean25O.tiles_turn_rb p)
theorem k07a16_ok (p : Plan) : Won p true (.main 7) (.copy 1 0) := by
  exact tiles_symm (Lean25O.tiles_rep1_turn_ru p)
theorem k14a24_ok (p : Plan) : Won p false (.copy 0 6) (.copy 2 0) := by
  unfold Won
  rw [loc0]
  exact tiles_symm (Lean25O.tiles_rep2_turn_rr0_pool p)
theorem k08a12_ok (p : Plan) : Won p false (.copy 0 0) (.copy 0 4) := by
  unfold Won
  rw [loc0,loc0]
  exact Lean25N.tiles_turn_rw0 p
theorem k10a12_ok (p : Plan) : Won p false (.copy 0 2) (.copy 0 4) := by
  unfold Won
  rw [loc0,loc0]
  exact tiles_symm (Lean25R.tiles_rw0_rep1_upper p)
#print axioms k01a11_ok
#print axioms k10a19_ok
#print axioms k05a08_ok
#print axioms k07a16_ok
#print axioms k14a24_ok
#print axioms k08a12_ok
#print axioms k10a12_ok

end DT.Tiles25

