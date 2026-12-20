import Hinge25
import Branch25
import SolvedT25
import Wing0x0Z25
import Wing0x1Z25
import Wing0x2Z25
import Wing0x3Z25
import Wing0x4Z25
import Wing0x5Z25
import Wing0x6Z25
import Wing1x0Z25
import Wing1x1Z25
import Wing1x2Z25
import Wing1x3Z25
import Wing1x4Z25
import Wing1x5Z25
import Wing1x6Z25
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

open DT.Lean24M DT.Lean23J
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
theorem k07a11_ok (p : Plan) : Won p true (.main 7) (.copy 0 3) := by
  unfold Won
  rw [jumpB]
  exact SolvedT25.tiles_ru_rep1_lower_short_K p
theorem k14a19_ok (p : Plan) : Won p false (.copy 0 6) (.copy 1 3) := by
  unfold Won
  rw [loc0,jumpB]
  exact SolvedT25.tiles_rr0_rep2_lower_short_pool p

theorem e0L (p : Plan) : Won p true (.copy 0 3) (.copy 1 0) := by
  apply seam_done (j:=0)
  refine Partial.west 50000000000000000000 ?_ (Partial.west 75000000000000000000 ?_ ?_)
  · exact (Partial.east 50000000000000000000 (Partial.east 25000000000000000000 (Partial.east 12500000000000000000 (Partial.east 6250000000000000000 (Partial.east 3125000000000000000 (wing0x0y5 p) (wing0x0y4 p)) (wing0x0y3 p)) (wing0x0y2 p)) (wing0x0y1 p)) (wing0x0y0 p))
  · exact (Partial.east 50000000000000000000 (Partial.east 25000000000000000000 (Partial.east 12500000000000000000 (Partial.east 6250000000000000000 (Partial.east 3125000000000000000 (wing0x1y5 p) (wing0x1y4 p)) (wing0x1y3 p)) (wing0x1y2 p)) (wing0x1y1 p)) (wing0x1y0 p))
  · exact (Partial.east 50000000000000000000 (Partial.east 25000000000000000000 (Partial.east 12500000000000000000 (Partial.east 6250000000000000000 (Partial.east 3125000000000000000 (hook0 p) (wing0x2y4 p)) (wing0x2y3 p)) (wing0x2y2 p)) (wing0x2y1 p)) (wing0x2y0 p))

theorem e1L (p : Plan) : Won p false (.copy 1 3) (.copy 2 0) := by
  apply seam_done (j:=1)
  refine Partial.west 50000000000000000000 ?_ (Partial.west 75000000000000000000 ?_ ?_)
  · exact (Partial.east 50000000000000000000 (Partial.east 25000000000000000000 (Partial.east 12500000000000000000 (Partial.east 6250000000000000000 (Partial.east 3125000000000000000 (wing1x0y5 p) (wing1x0y4 p)) (wing1x0y3 p)) (wing1x0y2 p)) (wing1x0y1 p)) (wing1x0y0 p))
  · exact (Partial.east 50000000000000000000 (Partial.east 25000000000000000000 (Partial.east 12500000000000000000 (Partial.east 6250000000000000000 (Partial.east 3125000000000000000 (wing1x1y5 p) (wing1x1y4 p)) (wing1x1y3 p)) (wing1x1y2 p)) (wing1x1y1 p)) (wing1x1y0 p))
  · exact (Partial.east 50000000000000000000 (Partial.east 25000000000000000000 (Partial.east 12500000000000000000 (Partial.east 6250000000000000000 (Partial.east 3125000000000000000 (hook1 p) (wing1x2y4 p)) (wing1x2y3 p)) (wing1x2y2 p)) (wing1x2y1 p)) (wing1x2y0 p))

theorem nodeL (p : Plan) : Duet p 3 0 1 := ⟨e0L p,e1L p⟩
#print axioms k07a11_ok
#print axioms k14a19_ok
#print axioms nodeL

end DT.Tiles25

