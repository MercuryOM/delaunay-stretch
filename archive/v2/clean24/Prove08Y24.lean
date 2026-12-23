import Values24
import Net08X24
open DT.Lanes24
namespace DT.Fast24
set_option maxHeartbeats 200000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 100000000
set_option shiftLeft.threshold 100000000
theorem align08y : confirm 896 r08y (yRun 896 win08y form08 1) = true := by rfl
#print axioms align08y
theorem align08v : confirm 2112 r08v (yRun 2112 win08v form08 (-1)) = true := by rfl
#print axioms align08v
theorem align08d : confirm 768 r08d (dRun 768 win08y form08) = true := by rfl
#print axioms align08d

end DT.Fast24
