import Values24
import Net21X24
open DT.Lanes24
namespace DT.Fast24
set_option maxHeartbeats 200000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 100000000
set_option shiftLeft.threshold 100000000
theorem align21y : confirm 1344 r21y (yRun 1344 win21y form21 1) = true := by rfl
#print axioms align21y
theorem align21v : confirm 2432 r21v (yRun 2432 win21v form21 (-1)) = true := by rfl
#print axioms align21v
theorem align21d : confirm 896 r21d (dRun 896 win21y form21) = true := by rfl
#print axioms align21d

end DT.Fast24
