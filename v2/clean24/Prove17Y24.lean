import Values24
import Net17X24
open DT.Lanes24
namespace DT.Fast24
set_option maxHeartbeats 200000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 100000000
set_option shiftLeft.threshold 100000000
theorem align17y : confirm 896 r17y (yRun 896 win17y form17 1) = true := by rfl
#print axioms align17y
theorem align17v : confirm 2112 r17v (yRun 2112 win17v form17 (-1)) = true := by rfl
#print axioms align17v
theorem align17d : confirm 768 r17d (dRun 768 win17y form17) = true := by rfl
#print axioms align17d

end DT.Fast24
