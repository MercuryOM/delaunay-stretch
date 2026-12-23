import Values24
import Net12X24
open DT.Lanes24
namespace DT.Fast24
set_option maxHeartbeats 200000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 100000000
set_option shiftLeft.threshold 100000000
theorem align12y : confirm 896 r12y (yRun 896 win12y form12 1) = true := by rfl
#print axioms align12y
theorem align12v : confirm 2112 r12v (yRun 2112 win12v form12 (-1)) = true := by rfl
#print axioms align12v
theorem align12d : confirm 768 r12d (dRun 768 win12y form12) = true := by rfl
#print axioms align12d

end DT.Fast24
