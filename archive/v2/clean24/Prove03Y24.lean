import Values24
import Net03X24
open DT.Lanes24
namespace DT.Fast24
set_option maxHeartbeats 200000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 100000000
set_option shiftLeft.threshold 100000000
theorem align03y : confirm 896 r03y (yRun 896 win03y form03 1) = true := by rfl
#print axioms align03y
theorem align03v : confirm 2112 r03v (yRun 2112 win03v form03 (-1)) = true := by rfl
#print axioms align03v
theorem align03d : confirm 768 r03d (dRun 768 win03y form03) = true := by rfl
#print axioms align03d

end DT.Fast24
