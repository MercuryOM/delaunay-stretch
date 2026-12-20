import Sail25
open DT.Layer20
namespace DT.Tiles25
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000
def y11a13x0 : Sail := (.use (.fixed ⟨(.copy 1 0), 90625000000000000000⟩) (.right true))
theorem y11a13x0_test : blow false keep noFirst (root (.copy 0 3)) (root (.copy 0 5)) y11a13x0 = true := by rfl
theorem y11a13_ok (p : Plan) : Retained p false (.copy 0 3) (.copy 0 5) keep noFirst := voyage p y11a13x0_test
#print axioms y11a13_ok
end DT.Tiles25
