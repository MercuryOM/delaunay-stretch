import Values24
import Net20X24
open DT.Lanes24
namespace DT.Fast24
set_option maxHeartbeats 200000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 100000000
set_option shiftLeft.threshold 100000000
theorem align20y : confirm 1344 r20y (yRun 1344 win20y form20 1) = true := by rfl
#print axioms align20y
theorem align20v : confirm 2432 r20v (yRun 2432 win20v form20 (-1)) = true := by rfl
#print axioms align20v
theorem align20d : confirm 896 r20d (dRun 896 win20y form20) = true := by rfl
#print axioms align20d

end DT.Fast24
