import Sail25
open DT.Layer20
namespace DT.Tiles25
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000
def y01a12x0 : Sail := (.west 50000000000000000000 (.use (.fixed ⟨(.copy 1 0), 75000000000000000000⟩) (.right true)) (.use (.fixed ⟨(.copy 1 0), 65625000000000000000⟩) (.right true)))
theorem y01a12x0_test : blow true keep noFirst (root (.main 1)) (root (.copy 0 4)) y01a12x0 = true := by rfl
theorem y01a12_ok (p : Plan) : Retained p true (.main 1) (.copy 0 4) keep noFirst := voyage p y01a12x0_test
#print axioms y01a12_ok
def y02a11x0 : Sail := (.west 50000000000000000000 (.west 25000000000000000000 (.use (.right true) (.left false)) (.use (.right true) (.left false))) (.west 75000000000000000000 (.use (.right true) (.left false)) (.west 87500000000000000000 (.use (.right true) (.left false)) (.use (.right true) (.fixed ⟨(.copy 0 0), 75000000000000000000⟩)))))
theorem y02a11x0_test : blow true keep noFirst (root (.main 2)) (root (.copy 0 3)) y02a11x0 = true := by rfl
theorem y02a11_ok (p : Plan) : Retained p true (.main 2) (.copy 0 3) keep noFirst := voyage p y02a11x0_test
#print axioms y02a11_ok
def y05a11x0 : Sail := (.use (.right true) (.fixed ⟨(.copy 0 0), 40625000000000000000⟩))
theorem y05a11x0_test : blow true keep noFirst (root (.main 5)) (root (.copy 0 3)) y05a11x0 = true := by rfl
theorem y05a11_ok (p : Plan) : Retained p true (.main 5) (.copy 0 3) keep noFirst := voyage p y05a11x0_test
#print axioms y05a11_ok
def y06a10x0 : Sail := (.west 4 .gap (.west 9 .gap (.west 14 .gap (.use (.fixed ⟨(.copy 1 0), 37500000000000000000⟩) (.left true)))))
theorem y06a10x0_test : blow true noFirst keep (root (.main 6)) (root (.copy 0 2)) y06a10x0 = true := by rfl
theorem y06a10_ok (p : Plan) : Retained p true (.main 6) (.copy 0 2) noFirst keep := voyage p y06a10x0_test
#print axioms y06a10_ok
def y07a19x0 : Sail := (.use (.fixed ⟨(.copy 1 0), 34375000000000000000⟩) (.right true))
theorem y07a19x0_test : blow true keep noFirst (root (.main 7)) (root (.copy 1 3)) y07a19x0 = true := by rfl
theorem y07a19_ok (p : Plan) : Retained p true (.main 7) (.copy 1 3) keep noFirst := voyage p y07a19x0_test
#print axioms y07a19_ok
def y10a18x0 : Sail := (.west 50000000000000000000 (.west 25000000000000000000 (.west 12500000000000000000 (.use (.left false) (.fixed ⟨(.copy 1 3), 62500000000000000000⟩)) (.use (.left false) (.fixed ⟨(.copy 1 3), 59375000000000000000⟩))) (.west 37500000000000000000 (.use (.left false) (.fixed ⟨(.copy 1 3), 56250000000000000000⟩)) (.use (.left false) (.fixed ⟨(.copy 1 3), 53125000000000000000⟩)))) (.west 75000000000000000000 (.west 62500000000000000000 (.use (.left false) (.fixed ⟨(.copy 1 3), 46875000000000000000⟩)) (.use (.left false) (.fixed ⟨(.copy 1 3), 43750000000000000000⟩))) (.west 87500000000000000000 (.use (.left false) (.fixed ⟨(.copy 1 3), 37500000000000000000⟩)) (.use (.left false) (.fixed ⟨(.copy 1 3), 100000000000000000000⟩)))))
theorem y10a18x0_test : blow false noLast keep (root (.copy 0 2)) (root (.copy 1 2)) y10a18x0 = true := by rfl
theorem y10a18_ok (p : Plan) : Retained p false (.copy 0 2) (.copy 1 2) noLast keep := voyage p y10a18x0_test
#print axioms y10a18_ok
def y10a20x0 : Sail := (.use (.right true) (.fixed ⟨(.copy 1 2), 90625000000000000000⟩))
theorem y10a20x0_test : blow false keep noFirst (root (.copy 0 2)) (root (.copy 1 4)) y10a20x0 = true := by rfl
theorem y10a20_ok (p : Plan) : Retained p false (.copy 0 2) (.copy 1 4) keep noFirst := voyage p y10a20x0_test
#print axioms y10a20_ok
def y11a19x0 : Sail := (.west 50000000000000000000 (.use (.left false) (.right true)) (.use (.fixed ⟨(.copy 1 0), 75000000000000000000⟩) (.right true)))
theorem y11a19x0_test : blow false keep noFirst (root (.copy 0 3)) (root (.copy 1 3)) y11a19x0 = true := by rfl
theorem y11a19_ok (p : Plan) : Retained p false (.copy 0 3) (.copy 1 3) keep noFirst := voyage p y11a19x0_test
#print axioms y11a19_ok
def y13a18x0 : Sail := (.use (.left true) (.fixed ⟨(.copy 2 0), 6250000000000000000⟩))
theorem y13a18x0_test : blow false noFirst keep (root (.copy 0 5)) (root (.copy 1 2)) y13a18x0 = true := by rfl
theorem y13a18_ok (p : Plan) : Retained p false (.copy 0 5) (.copy 1 2) noFirst keep := voyage p y13a18x0_test
#print axioms y13a18_ok
def y14a27x0 : Sail := (.use (.right true) (.fixed ⟨(.copy 2 0), 34375000000000000000⟩))
theorem y14a27x0_test : blow false keep noFirst (root (.copy 0 6)) (root (.copy 2 3)) y14a27x0 = true := by rfl
theorem y14a27_ok (p : Plan) : Retained p false (.copy 0 6) (.copy 2 3) keep noFirst := voyage p y14a27x0_test
#print axioms y14a27_ok
end DT.Tiles25
