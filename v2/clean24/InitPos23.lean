import Net23
open DT.Lanes23 DT.Safe23
set_option maxHeartbeats 30000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1000000
set_option shiftLeft.threshold 1000000
theorem DT.Safe23.corr_pos : packed 1 posIn = true := by rfl
#print axioms DT.Safe23.corr_pos

