import Fence25
open DT.Layer20
namespace DT.Tiles25
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000
def box1z4w0c0 : Wide := (.small .gap)
theorem box1z4w0c0_test : breezeTest true noFirst noFirst (Cell.mk (.main 1) 0 6250000000000000000) (Cell.mk (.main 4) 0 0) box1z4w0c0 = true := by rfl
theorem box1z4w0 (p : Plan) : Partial p true (Cell.mk (.main 1) 0 6250000000000000000) (Cell.mk (.main 4) 0 0) noFirst noFirst := glide p box1z4w0c0_test
def box1z4w1c0 : Wide := (.west 75000000000000000000 (.west 62500000000000000000 (.triple (.right true) (.fixed ⟨(.main 6), 4⟩) (.left true)) (.triple (.right true) (.fixed ⟨(.main 6), 5⟩) (.left true))) (.triple (.right true) (.fixed ⟨(.main 6), 6⟩) (.left true)))
theorem box1z4w1c0_test : breezeTest true noFirst noFirst (Cell.mk (.main 1) 50000000000000000000 100000000000000000000) (Cell.mk (.main 4) 0 46) box1z4w1c0 = true := by rfl
theorem box1z4w1 (p : Plan) : Partial p true (Cell.mk (.main 1) 50000000000000000000 100000000000000000000) (Cell.mk (.main 4) 0 46) noFirst noFirst := glide p box1z4w1c0_test
def box1z4w2c0 : Wide := (.west 37500000000000000000 (.west 31250000000000000000 (.west 28125000000000000000 (.east 4 (.small .gap) (.triple (.right true) (.right false) (.left true))) (.east 4 (.small .gap) (.triple (.right true) (.right false) (.left true)))) (.west 34375000000000000000 (.east 4 (.small .gap) (.triple (.right true) (.right false) (.left true))) (.triple (.right true) (.fixed ⟨(.main 6), 3⟩) (.left true)))) (.west 43750000000000000000 (.triple (.right true) (.fixed ⟨(.main 6), 3⟩) (.left true)) (.triple (.right true) (.fixed ⟨(.main 6), 4⟩) (.left true))))
theorem box1z4w2c0_test : breezeTest true noFirst noFirst (Cell.mk (.main 1) 25000000000000000000 50000000000000000000) (Cell.mk (.main 4) 0 46) box1z4w2c0 = true := by rfl
theorem box1z4w2 (p : Plan) : Partial p true (Cell.mk (.main 1) 25000000000000000000 50000000000000000000) (Cell.mk (.main 4) 0 46) noFirst noFirst := glide p box1z4w2c0_test
def box1z4w3c0 : Wide := (.west 18750000000000000000 (.west 15625000000000000000 (.east 4 (.small .gap) (.triple (.right true) (.right false) (.left true))) (.east 4 (.small .gap) (.triple (.right true) (.right false) (.left true)))) (.west 21875000000000000000 (.east 4 (.small .gap) (.triple (.right true) (.right false) (.left true))) (.east 4 (.small .gap) (.triple (.right true) (.right false) (.left true)))))
theorem box1z4w3c0_test : breezeTest true noFirst noFirst (Cell.mk (.main 1) 12500000000000000000 25000000000000000000) (Cell.mk (.main 4) 0 46) box1z4w3c0 = true := by rfl
theorem box1z4w3 (p : Plan) : Partial p true (Cell.mk (.main 1) 12500000000000000000 25000000000000000000) (Cell.mk (.main 4) 0 46) noFirst noFirst := glide p box1z4w3c0_test
def box1z4w4c0 : Wide := (.west 9375000000000000000 (.east 4 (.small .gap) (.west 7812500000000000000 (.west 7031250000000000000 (.east 9 (.small .gap) (.triple (.right true) (.right false) (.left true))) (.triple (.right true) (.right false) (.left true))) (.triple (.right true) (.right false) (.left true)))) (.east 4 (.small .gap) (.triple (.right true) (.right false) (.left true))))
theorem box1z4w4c0_test : breezeTest true noFirst noFirst (Cell.mk (.main 1) 6250000000000000000 12500000000000000000) (Cell.mk (.main 4) 0 46) box1z4w4c0 = true := by rfl
theorem box1z4w4 (p : Plan) : Partial p true (Cell.mk (.main 1) 6250000000000000000 12500000000000000000) (Cell.mk (.main 4) 0 46) noFirst noFirst := glide p box1z4w4c0_test
theorem k01a04_ok (p : Plan) : Won p true (.main 1) (.main 4) := by
  refine finish true (joint14 p) (by decide) (by decide) (k01a01_ok p) (k04a04_ok p) ?_
  refine Partial.west 50000000000000000000 ?_ (box1z4w1 p)
  refine Partial.west 25000000000000000000 ?_ (box1z4w2 p)
  refine Partial.west 12500000000000000000 ?_ (box1z4w3 p)
  refine Partial.west 6250000000000000000 ?_ (box1z4w4 p)
  refine Partial.east 0 (box1z4w0 p) ?_
  exact caught (r:=.top) (b:=.c) true 55200000000000000000 rfl rfl rfl rfl rfl rfl rfl rfl (joint14 p)
#print axioms k01a04_ok
end DT.Tiles25
