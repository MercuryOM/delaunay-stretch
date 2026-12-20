import Values24
import Net01X24
open DT.Lanes24
namespace DT.Fast24
set_option maxHeartbeats 200000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 100000000
set_option shiftLeft.threshold 100000000
theorem align01y : confirm 896 r01y (yRun 896 win01y form01 1) = true := by rfl
#print axioms align01y
theorem align01v : confirm 2112 r01v (yRun 2112 win01v form01 (-1)) = true := by rfl
#print axioms align01v
theorem align01d : confirm 768 r01d (dRun 768 win01y form01) = true := by rfl
#print axioms align01d

end DT.Fast24
