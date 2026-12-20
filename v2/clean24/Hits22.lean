import Polys22
open DT.Half22
namespace DT.Mixed22
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000
theorem hit0 : cert ff (-15710000) (-8400000) (-10000000) (10000000) (.Z (.Z .Y .Y) (.Z .Y .Y)) = true := by rfl
#print axioms hit0
theorem hit1 : cert loss (-8400000) (-4600000) (-10000000) (10000000) (.Z .Y (.Z .Y (.Z .Y (.X .Y (.Z (.X .Y (.Z (.X .Y (.Z .Y .Y)) .Y)) .Y))))) = true := by rfl
#print axioms hit1
theorem hit2 : cert (endpoint false) (-4600000) (4600000) (-10000000) (2400000) .Y = true := by rfl
#print axioms hit2
theorem hit3 : cert (endpoint true) (-4600000) (4600000) (-10000000) (2400000) .Y = true := by rfl
#print axioms hit3
end
end DT.Mixed22