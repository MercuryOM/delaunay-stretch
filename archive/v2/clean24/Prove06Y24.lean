import Values24
import Net06X24
open DT.Lanes24
namespace DT.Fast24
set_option maxHeartbeats 200000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 100000000
set_option shiftLeft.threshold 100000000
theorem align06y : confirm 896 r06y (yRun 896 win06y form06 1) = true := by rfl
#print axioms align06y
theorem align06v : confirm 2112 r06v (yRun 2112 win06v form06 (-1)) = true := by rfl
#print axioms align06v
theorem align06d : confirm 768 r06d (dRun 768 win06y form06) = true := by rfl
#print axioms align06d

end DT.Fast24
