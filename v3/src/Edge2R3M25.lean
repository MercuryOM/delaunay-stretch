import Fence25
open DT.Layer20
namespace DT.Tiles25
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000
def box2z3w0c0 : Wide := (.small .gap)
theorem box2z3w0c0_test : breezeTest true noFirst noFirst (Cell.mk (.main 2) 0 3125000000000000000) (Cell.mk (.main 3) 0 0) box2z3w0c0 = true := by rfl
theorem box2z3w0 (p : Plan) : Partial p true (Cell.mk (.main 2) 0 3125000000000000000) (Cell.mk (.main 3) 0 0) noFirst noFirst := glide p box2z3w0c0_test
def box2z3w1c0 : Wide := (.west 75000000000000000000 (.west 62500000000000000000 (.west 56250000000000000000 (.east 4 (.small .gap) (.small (.use (.left true) (.right true)))) (.east 4 (.small .gap) (.small (.use (.left true) (.right true))))) (.west 68750000000000000000 (.east 4 (.small .gap) (.small (.use (.left true) (.right true)))) (.small (.use (.left true) (.right true))))) (.west 87500000000000000000 (.small (.use (.left true) (.right true))) (.small (.use (.left true) (.right true)))))
theorem box2z3w1c0_test : breezeTest true noFirst noFirst (Cell.mk (.main 2) 50000000000000000000 100000000000000000000) (Cell.mk (.main 3) 0 46) box2z3w1c0 = true := by rfl
theorem box2z3w1 (p : Plan) : Partial p true (Cell.mk (.main 2) 50000000000000000000 100000000000000000000) (Cell.mk (.main 3) 0 46) noFirst noFirst := glide p box2z3w1c0_test
def box2z3w2c0 : Wide := (.west 37500000000000000000 (.west 31250000000000000000 (.east 4 (.small .gap) (.triple (.right false) (.right true) (.left true))) (.east 4 (.small .gap) (.triple (.right false) (.right true) (.left true)))) (.west 43750000000000000000 (.east 4 (.small .gap) (.triple (.right false) (.right true) (.left true))) (.east 4 (.small .gap) (.triple (.right false) (.right true) (.left true)))))
theorem box2z3w2c0_test : breezeTest true noFirst noFirst (Cell.mk (.main 2) 25000000000000000000 50000000000000000000) (Cell.mk (.main 3) 0 46) box2z3w2c0 = true := by rfl
theorem box2z3w2 (p : Plan) : Partial p true (Cell.mk (.main 2) 25000000000000000000 50000000000000000000) (Cell.mk (.main 3) 0 46) noFirst noFirst := glide p box2z3w2c0_test
def box2z3w3c0 : Wide := (.west 18750000000000000000 (.east 4 (.small .gap) (.triple (.right false) (.right true) (.left true))) (.east 4 (.small .gap) (.triple (.right false) (.right true) (.left true))))
theorem box2z3w3c0_test : breezeTest true noFirst noFirst (Cell.mk (.main 2) 12500000000000000000 25000000000000000000) (Cell.mk (.main 3) 0 46) box2z3w3c0 = true := by rfl
theorem box2z3w3 (p : Plan) : Partial p true (Cell.mk (.main 2) 12500000000000000000 25000000000000000000) (Cell.mk (.main 3) 0 46) noFirst noFirst := glide p box2z3w3c0_test
def box2z3w4c0 : Wide := (.east 4 (.small .gap) (.west 9375000000000000000 (.east 9 (.small .gap) (.triple (.right false) (.right true) (.left true))) (.triple (.right false) (.right true) (.left true))))
theorem box2z3w4c0_test : breezeTest true noFirst noFirst (Cell.mk (.main 2) 6250000000000000000 12500000000000000000) (Cell.mk (.main 3) 0 46) box2z3w4c0 = true := by rfl
theorem box2z3w4 (p : Plan) : Partial p true (Cell.mk (.main 2) 6250000000000000000 12500000000000000000) (Cell.mk (.main 3) 0 46) noFirst noFirst := glide p box2z3w4c0_test
def box2z3w5c0 : Wide := (.east 4 (.small .gap) (.east 9 (.small .gap) (.west 4687500000000000000 (.east 14 (.west 3906250000000000000 (.east 12 (.small .gap) (.small (.use (.right false) (.left true)))) (.small (.use (.right false) (.left true)))) (.triple (.right false) (.right true) (.left true))) (.triple (.right false) (.right true) (.left true)))))
theorem box2z3w5c0_test : breezeTest true noFirst noFirst (Cell.mk (.main 2) 3125000000000000000 6250000000000000000) (Cell.mk (.main 3) 0 46) box2z3w5c0 = true := by rfl
theorem box2z3w5 (p : Plan) : Partial p true (Cell.mk (.main 2) 3125000000000000000 6250000000000000000) (Cell.mk (.main 3) 0 46) noFirst noFirst := glide p box2z3w5c0_test
theorem k02a03_ok (p : Plan) : Won p true (.main 2) (.main 3) := by
  refine finish true (joint23 p) (by decide) (by decide) (k02a02_ok p) (k03a03_ok p) ?_
  refine Partial.west 50000000000000000000 ?_ (box2z3w1 p)
  refine Partial.west 25000000000000000000 ?_ (box2z3w2 p)
  refine Partial.west 12500000000000000000 ?_ (box2z3w3 p)
  refine Partial.west 6250000000000000000 ?_ (box2z3w4 p)
  refine Partial.west 3125000000000000000 ?_ (box2z3w5 p)
  refine Partial.east 0 (box2z3w0 p) ?_
  exact caught (r:=.bot) (b:=.z) true 75600000000000000000 rfl rfl rfl rfl rfl rfl rfl rfl (joint23 p)
#print axioms k02a03_ok
end DT.Tiles25
