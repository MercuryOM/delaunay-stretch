import Stops25
import Glide25
import Crop25
import Climb25
import Bound25T
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

open DT.Lean23J DT.Lean24M
set_option maxHeartbeats 1500000
set_option maxRecDepth 16384
theorem k01a10_ok (p : Plan) : Won p true (.main 1) (.copy 0 2) := by
  refine total ((y01a10_ok p).inLast ?_)
  rw [upperBaseT]
  exact fromPool (k09a10_ok p)
theorem k01a12_ok (p : Plan) : Won p true (.main 1) (.copy 0 4) := by
  exact total ((y01a12_ok p).outFirst (tiles_mono_parts Subset.rfl (exitsub p 0) (k01a08_ok p)))
theorem k02a11_ok (p : Plan) : Won p true (.main 2) (.copy 0 3) := by
  refine total ((y02a11_ok p).outFirst ?_)
  rw [locQ];exact k02a09_ok p
theorem k05a11_ok (p : Plan) : Won p true (.main 5) (.copy 0 3) := by
  refine total ((y05a11_ok p).outFirst ?_)
  rw [locQ];exact k05a09_ok p
theorem k06a10_ok (p : Plan) : Won p true (.main 6) (.copy 0 2) := by
  refine total ((y06a10_ok p).inFirst ?_)
  rw [rayBaseT];exact fromPool (k09a10_ok p)
theorem k07a19_ok (p : Plan) : Won p true (.main 7) (.copy 1 3) := by
  refine total ((y07a19_ok p).outFirst ?_)
  rw [locQ];exact k07a17_ok p
theorem k08a11_ok (p : Plan) : Won p false (.copy 0 0) (.copy 0 3) := by
  refine total (((y08a11_ok p).inLast ?_).outFirst ?_)
  · rw [highArc,rep_zero]
    exact tiles_mono_parts (singleton_subset_iff.mpr (locExit p)) Subset.rfl (k10a11_ok p)
  · rw [locQ];exact k08a09_ok p
theorem k10a16_ok (p : Plan) : Won p false (.copy 0 2) (.copy 1 0) := by
  refine total (((y10a16_ok p).inLast ?_).outFirst ?_)
  · rw [highShortT]
    exact Lean23F.tiles_rep_topSite_turn p _ 1
  · exact tiles_mono_parts Subset.rfl (shortBsub p) (k10a11_ok p)
theorem k10a18_ok (p : Plan) : Won p false (.copy 0 2) (.copy 1 2) := by
  refine total ((y10a18_ok p).inLast ?_)
  rw [highShortT,← locTop]
  exact qShortT p 1
theorem k10a20_ok (p : Plan) : Won p false (.copy 0 2) (.copy 1 4) := by
  exact total ((y10a20_ok p).outFirst (tiles_mono_parts Subset.rfl (exitsub p 1) (k10a16_ok p)))
theorem k11a13_ok (p : Plan) : Won p false (.copy 0 3) (.copy 0 5) := by
  refine total ((y11a13_ok p).outFirst ?_)
  rw [locPset];exact k11a17_ok p
theorem k11a19_ok (p : Plan) : Won p false (.copy 0 3) (.copy 1 3) := by
  refine total ((y11a19_ok p).outFirst ?_)
  rw [locQ];exact k11a17_ok p
theorem k13a18_ok (p : Plan) : Won p false (.copy 0 5) (.copy 1 2) := by
  refine total ((y13a18_ok p).inFirst ?_)
  rw [locPset];exact qShortT p 1
theorem k14a27_ok (p : Plan) : Won p false (.copy 0 6) (.copy 2 3) := by
  refine total ((y14a27_ok p).outFirst ?_)
  rw [locQ];exact k14a25_ok p
#print axioms k01a10_ok
#print axioms k01a12_ok
#print axioms k02a11_ok
#print axioms k05a11_ok
#print axioms k06a10_ok
#print axioms k07a19_ok
#print axioms k08a11_ok
#print axioms k10a16_ok
#print axioms k10a18_ok
#print axioms k10a20_ok
#print axioms k11a13_ok
#print axioms k11a19_ok
#print axioms k13a18_ok
#print axioms k14a27_ok

end DT.Tiles25

