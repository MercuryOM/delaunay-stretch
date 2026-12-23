import Values24
import Net02X24
open DT.Lanes24
namespace DT.Fast24
set_option maxHeartbeats 200000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 100000000
set_option shiftLeft.threshold 100000000
theorem align02y : confirm 896 r02y (yRun 896 win02y form02 1) = true := by rfl
#print axioms align02y
theorem align02v : confirm 2112 r02v (yRun 2112 win02v form02 (-1)) = true := by rfl
#print axioms align02v
theorem align02d : confirm 768 r02d (dRun 768 win02y form02) = true := by rfl
#print axioms align02d

end DT.Fast24
