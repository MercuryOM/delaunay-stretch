import Data22
namespace DT.Path22
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem roll0 : group true 0 8 = true := by rfl
theorem roll8 : group true 8 8 = true := by rfl
theorem roll16 : group true 16 8 = true := by rfl
theorem roll24 : group true 24 8 = true := by rfl

theorem left_roll : group false 0 5 = true := by rfl
#print axioms roll0
end
end DT.Path22
