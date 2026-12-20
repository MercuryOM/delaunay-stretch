import Values24
import Net19X24
open DT.Lanes24
namespace DT.Fast24
set_option maxHeartbeats 200000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 100000000
set_option shiftLeft.threshold 100000000
theorem align19y : confirm 1344 r19y (yRun 1344 win19y form19 1) = true := by rfl
#print axioms align19y
theorem align19v : confirm 2432 r19v (yRun 2432 win19v form19 (-1)) = true := by rfl
#print axioms align19v
theorem align19d : confirm 896 r19d (dRun 896 win19y form19) = true := by rfl
#print axioms align19d

end DT.Fast24
