import Values24
import Net05X24
open DT.Lanes24
namespace DT.Fast24
set_option maxHeartbeats 200000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 100000000
set_option shiftLeft.threshold 100000000
theorem align05y : confirm 896 r05y (yRun 896 win05y form05 1) = true := by rfl
#print axioms align05y
theorem align05v : confirm 2112 r05v (yRun 2112 win05v form05 (-1)) = true := by rfl
#print axioms align05v
theorem align05d : confirm 768 r05d (dRun 768 win05y form05) = true := by rfl
#print axioms align05d

end DT.Fast24
