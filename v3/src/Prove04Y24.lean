import Values24
import Net04X24
open DT.Lanes24
namespace DT.Fast24
set_option maxHeartbeats 200000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 100000000
set_option shiftLeft.threshold 100000000
theorem align04y : confirm 896 r04y (yRun 896 win04y form04 1) = true := by rfl
#print axioms align04y
theorem align04v : confirm 2112 r04v (yRun 2112 win04v form04 (-1)) = true := by rfl
#print axioms align04v
theorem align04d : confirm 768 r04d (dRun 768 win04y form04) = true := by rfl
#print axioms align04d

end DT.Fast24
