import Values24
import Net11X24
open DT.Lanes24
namespace DT.Fast24
set_option maxHeartbeats 200000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 100000000
set_option shiftLeft.threshold 100000000
theorem align11y : confirm 896 r11y (yRun 896 win11y form11 1) = true := by rfl
#print axioms align11y
theorem align11v : confirm 2112 r11v (yRun 2112 win11v form11 (-1)) = true := by rfl
#print axioms align11v
theorem align11d : confirm 768 r11d (dRun 768 win11y form11) = true := by rfl
#print axioms align11d

end DT.Fast24
