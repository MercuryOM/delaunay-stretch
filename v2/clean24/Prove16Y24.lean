import Values24
import Net16X24
open DT.Lanes24
namespace DT.Fast24
set_option maxHeartbeats 200000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 100000000
set_option shiftLeft.threshold 100000000
theorem align16y : confirm 896 r16y (yRun 896 win16y form16 1) = true := by rfl
#print axioms align16y
theorem align16v : confirm 2112 r16v (yRun 2112 win16v form16 (-1)) = true := by rfl
#print axioms align16v
theorem align16d : confirm 768 r16d (dRun 768 win16y form16) = true := by rfl
#print axioms align16d

end DT.Fast24
