import Values24
import Net14X24
open DT.Lanes24
namespace DT.Fast24
set_option maxHeartbeats 200000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 100000000
set_option shiftLeft.threshold 100000000
theorem align14y : confirm 896 r14y (yRun 896 win14y form14 1) = true := by rfl
#print axioms align14y
theorem align14v : confirm 2112 r14v (yRun 2112 win14v form14 (-1)) = true := by rfl
#print axioms align14v
theorem align14d : confirm 768 r14d (dRun 768 win14y form14) = true := by rfl
#print axioms align14d

end DT.Fast24
