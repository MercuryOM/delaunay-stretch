import Values24
import Net13X24
open DT.Lanes24
namespace DT.Fast24
set_option maxHeartbeats 200000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 100000000
set_option shiftLeft.threshold 100000000
theorem align13y : confirm 896 r13y (yRun 896 win13y form13 1) = true := by rfl
#print axioms align13y
theorem align13v : confirm 2112 r13v (yRun 2112 win13v form13 (-1)) = true := by rfl
#print axioms align13v
theorem align13d : confirm 768 r13d (dRun 768 win13y form13) = true := by rfl
#print axioms align13d

end DT.Fast24
