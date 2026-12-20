import Fan25
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
theorem k02a10_ok (p : Plan) : Won p true (.main 2) (.copy 0 2) := by
  exact start (west 50000000000000000000 (west 25000000000000000000 (fan 0 25000000000000000000 (by decide) (by decide) rfl rfl rfl) (fan 0 25000000000000000000 (by decide) (by decide) rfl rfl rfl)) (west 75000000000000000000 (fan 0 25000000000000000000 (by decide) (by decide) rfl rfl rfl) (west 87500000000000000000 (fan 0 50000000000000000000 (by decide) (by decide) rfl rfl rfl) (fan 0 50000000000000000000 (by decide) (by decide) rfl rfl rfl))))
#print axioms k02a10_ok
theorem k02a12_ok (p : Plan) : Won p true (.main 2) (.copy 0 4) := by
  exact start (west 50000000000000000000 (west 25000000000000000000 (fan 0 25000000000000000000 (by decide) (by decide) rfl rfl rfl) (fan 0 25000000000000000000 (by decide) (by decide) rfl rfl rfl)) (west 75000000000000000000 (fan 0 25000000000000000000 (by decide) (by decide) rfl rfl rfl) (west 87500000000000000000 (fan 0 50000000000000000000 (by decide) (by decide) rfl rfl rfl) (fan 0 50000000000000000000 (by decide) (by decide) rfl rfl rfl))))
#print axioms k02a12_ok
theorem k05a10_ok (p : Plan) : Won p true (.main 5) (.copy 0 2) := by
  exact start (fan 0 50000000000000000000 (by decide) (by decide) rfl rfl rfl)
#print axioms k05a10_ok
theorem k05a12_ok (p : Plan) : Won p true (.main 5) (.copy 0 4) := by
  exact start (fan 0 50000000000000000000 (by decide) (by decide) rfl rfl rfl)
#print axioms k05a12_ok
theorem k07a18_ok (p : Plan) : Won p true (.main 7) (.copy 1 2) := by
  exact start (fan 1 50000000000000000000 (by decide) (by decide) rfl rfl rfl)
#print axioms k07a18_ok
theorem k07a20_ok (p : Plan) : Won p true (.main 7) (.copy 1 4) := by
  exact start (fan 1 50000000000000000000 (by decide) (by decide) rfl rfl rfl)
#print axioms k07a20_ok
theorem k11a18_ok (p : Plan) : Won p false (.copy 0 3) (.copy 1 2) := by
  exact start (west 50000000000000000000 (fan 1 50000000000000000000 (by decide) (by decide) rfl rfl rfl) (fan 1 50000000000000000000 (by decide) (by decide) rfl rfl rfl))
#print axioms k11a18_ok
theorem k11a20_ok (p : Plan) : Won p false (.copy 0 3) (.copy 1 4) := by
  exact start (west 50000000000000000000 (fan 1 50000000000000000000 (by decide) (by decide) rfl rfl rfl) (fan 1 50000000000000000000 (by decide) (by decide) rfl rfl rfl))
#print axioms k11a20_ok
theorem k14a26_ok (p : Plan) : Won p false (.copy 0 6) (.copy 2 2) := by
  exact start (fan 2 50000000000000000000 (by decide) (by decide) rfl rfl rfl)
#print axioms k14a26_ok
theorem k14a28_ok (p : Plan) : Won p false (.copy 0 6) (.copy 2 4) := by
  exact start (fan 2 50000000000000000000 (by decide) (by decide) rfl rfl rfl)
#print axioms k14a28_ok

end DT.Tiles25
