import Values24
import Net07X24
open DT.Lanes24
namespace DT.Fast24
set_option maxHeartbeats 200000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 100000000
set_option shiftLeft.threshold 100000000
theorem align07y : confirm 896 r07y (yRun 896 win07y form07 1) = true := by rfl
#print axioms align07y
theorem align07v : confirm 2112 r07v (yRun 2112 win07v form07 (-1)) = true := by rfl
#print axioms align07v
theorem align07d : confirm 768 r07d (dRun 768 win07y form07) = true := by rfl
#print axioms align07d

end DT.Fast24
