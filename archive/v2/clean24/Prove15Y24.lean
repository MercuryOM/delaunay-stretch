import Values24
import Net15X24
open DT.Lanes24
namespace DT.Fast24
set_option maxHeartbeats 200000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 100000000
set_option shiftLeft.threshold 100000000
theorem align15y : confirm 896 r15y (yRun 896 win15y form15 1) = true := by rfl
#print axioms align15y
theorem align15v : confirm 2112 r15v (yRun 2112 win15v form15 (-1)) = true := by rfl
#print axioms align15v
theorem align15d : confirm 768 r15d (dRun 768 win15y form15) = true := by rfl
#print axioms align15d

end DT.Fast24
