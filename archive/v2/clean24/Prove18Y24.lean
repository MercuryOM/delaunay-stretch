import Values24
import Net18X24
open DT.Lanes24
namespace DT.Fast24
set_option maxHeartbeats 200000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 100000000
set_option shiftLeft.threshold 100000000
theorem align18y : confirm 896 r18y (yRun 896 win18y form18 1) = true := by rfl
#print axioms align18y
theorem align18v : confirm 2112 r18v (yRun 2112 win18v form18 (-1)) = true := by rfl
#print axioms align18v
theorem align18d : confirm 768 r18d (dRun 768 win18y form18) = true := by rfl
#print axioms align18d

end DT.Fast24
