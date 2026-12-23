import Values24
import Net22X24
open DT.Lanes24
namespace DT.Fast24
set_option maxHeartbeats 200000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 100000000
set_option shiftLeft.threshold 100000000
theorem align22y : confirm 576 r22y (loc (radix 576) tinyBox (tinyY (radix 576))) = true := by rfl
#print axioms align22y
theorem align22v : confirm 384 r22v (loc (radix 384) tinyBox (fun a x _ => tinyV (radix 384) a x)) = true := by rfl
#print axioms align22v
theorem align22d : confirm 384 r22d (loc (radix 384) tinyBox (tinyD (radix 384))) = true := by rfl
#print axioms align22d

end DT.Fast24
