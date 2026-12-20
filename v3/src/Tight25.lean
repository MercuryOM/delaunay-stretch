import Tight0P25
import Tight1P25
import Tight2P25
import Tight3P25
import Fence25
import Fine25
open DT.Layer20
namespace DT.Tiles25
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000
theorem k10a13_ok (p : Plan) : Won p false (.copy 0 2) (.copy 0 5) := by
  refine finish false (joint1013 p) (by decide) (by decide) (k10a10_ok p) (k13a13_ok p) ?_
  refine Partial.west 50000000000000000000 (tight1 p) ?_
  refine Partial.west 75000000000000000000 (tight2 p) ?_
  refine Partial.west 87500000000000000000 (tight3 p) ?_
  refine Partial.west 93750000000000000000 (tight4 p) ?_
  refine Partial.west 96875000000000000000 (tight5 p) ?_
  refine Partial.west 98437500000000000000 (tight6 p) ?_
  refine Partial.west 99218750000000000000 (tight7 p) ?_
  refine Partial.east 38 (tight0 p) ?_
  exact caught (r:=.shortT) (b:=.p) false 91200000000000000000 rfl rfl rfl rfl rfl rfl rfl rfl (joint1013 p)
#print axioms k10a13_ok
end DT.Tiles25
