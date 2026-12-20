import Values24
import Net10X24
open DT.Lanes24
namespace DT.Fast24
set_option maxHeartbeats 200000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 100000000
set_option shiftLeft.threshold 100000000
theorem align10y : confirm 896 r10y (yRun 896 win10y form10 1) = true := by rfl
#print axioms align10y
theorem align10v : confirm 2112 r10v (yRun 2112 win10v form10 (-1)) = true := by rfl
#print axioms align10v
theorem align10d : confirm 768 r10d (dRun 768 win10y form10) = true := by rfl
#print axioms align10d

end DT.Fast24
