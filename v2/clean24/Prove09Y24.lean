import Values24
import Net09X24
open DT.Lanes24
namespace DT.Fast24
set_option maxHeartbeats 200000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 100000000
set_option shiftLeft.threshold 100000000
theorem align09y : confirm 896 r09y (yRun 896 win09y form09 1) = true := by rfl
#print axioms align09y
theorem align09v : confirm 2112 r09v (yRun 2112 win09v form09 (-1)) = true := by rfl
#print axioms align09v
theorem align09d : confirm 768 r09d (dRun 768 win09y form09) = true := by rfl
#print axioms align09d

end DT.Fast24
