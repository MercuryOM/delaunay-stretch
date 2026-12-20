import Test25
open DT.Layer20
namespace DT.Tiles25
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000
def k12a19x0 : Proof := (.west 4 (.east 50000000000000000000 (.byPair ⟨(.copy 0 2), 56250000000000000000⟩ ⟨(.copy 0 5), 1⟩) (.byPair ⟨(.copy 0 5), 6⟩ ⟨(.copy 0 7), 4⟩)) (.east 50000000000000000000 (.east 25000000000000000000 (.west 9 (.byPair ⟨(.copy 0 2), 53125000000000000000⟩ ⟨(.copy 0 5), 4⟩) (.east 12500000000000000000 (.west 14 (.byPair ⟨(.copy 0 2), 50000000000000000000⟩ ⟨(.copy 0 5), 6⟩) (.east 6250000000000000000 (.byPair ⟨(.copy 0 2), 40625000000000000000⟩ ⟨(.copy 0 5), 7⟩) (.byPair ⟨(.copy 0 2), 43750000000000000000⟩ ⟨(.copy 0 5), 11⟩))) (.byPair ⟨(.copy 0 2), 46875000000000000000⟩ ⟨(.copy 0 5), 7⟩))) (.byPair ⟨(.copy 0 2), 53125000000000000000⟩ ⟨(.copy 0 5), 3⟩)) (.byPair ⟨(.copy 0 2), 50000000000000000000⟩ ⟨(.copy 0 5), 0⟩)))
theorem k12a19x0_test : examine false (root (.copy 0 4)) (root (.copy 1 3)) k12a19x0 = true := by rfl
theorem k12a19_ok (p : Plan) : Won p false (.copy 0 4) (.copy 1 3) := win p k12a19x0_test
#print axioms k12a19_ok
def k01a25x0 : Proof := (.west 50000000000000000000 (.west 25000000000000000000 (.west 12500000000000000000 (.byPair ⟨(.copy 1 4), 7⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 1 4), 7⟩ ⟨(.copy 1 3), 0⟩)) (.west 37500000000000000000 (.byPair ⟨(.copy 1 4), 7⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 1 4), 8⟩ ⟨(.copy 1 3), 0⟩))) (.west 75000000000000000000 (.west 62500000000000000000 (.byPair ⟨(.copy 1 4), 9⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 1 4), 11⟩ ⟨(.copy 1 3), 0⟩)) (.west 87500000000000000000 (.byPair ⟨(.copy 1 4), 13⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 1 4), 16⟩ ⟨(.copy 1 3), 0⟩))))
theorem k01a25x0_test : examine true (root (.main 1)) (root (.copy 2 1)) k01a25x0 = true := by rfl
theorem k01a25_ok (p : Plan) : Won p true (.main 1) (.copy 2 1) := win p k01a25x0_test
#print axioms k01a25_ok
def k01a26x0 : Proof := (.west 50000000000000000000 (.west 25000000000000000000 (.west 12500000000000000000 (.byPair ⟨(.copy 1 0), 99902343750000000000⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 1 0), 99902343750000000000⟩ ⟨(.copy 1 3), 0⟩)) (.west 37500000000000000000 (.byPair ⟨(.copy 1 0), 99902343750000000000⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 3 0), 12500000000000000000⟩ ⟨(.copy 1 3), 0⟩))) (.west 75000000000000000000 (.west 62500000000000000000 (.byPair ⟨(.copy 3 0), 12500000000000000000⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 1 4), 0⟩ ⟨(.copy 1 3), 0⟩)) (.west 87500000000000000000 (.byPair ⟨(.copy 1 4), 0⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 1 4), 2⟩ ⟨(.copy 1 3), 0⟩))))
theorem k01a26x0_test : examine true (root (.main 1)) (root (.copy 2 2)) k01a26x0 = true := by rfl
theorem k01a26_ok (p : Plan) : Won p true (.main 1) (.copy 2 2) := win p k01a26x0_test
#print axioms k01a26_ok
def k01a28x0 : Proof := (.west 50000000000000000000 (.west 25000000000000000000 (.west 12500000000000000000 (.byPair ⟨(.copy 1 0), 99902343750000000000⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 1 0), 99902343750000000000⟩ ⟨(.copy 1 3), 0⟩)) (.west 37500000000000000000 (.byPair ⟨(.copy 3 0), 12500000000000000000⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 3 0), 12500000000000000000⟩ ⟨(.copy 1 3), 0⟩))) (.west 75000000000000000000 (.west 62500000000000000000 (.byPair ⟨(.copy 3 0), 9375000000000000000⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 3 0), 6250000000000000000⟩ ⟨(.copy 1 3), 0⟩)) (.west 87500000000000000000 (.byPair ⟨(.copy 1 0), 99951171875000000000⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 1 6), 8⟩ ⟨(.copy 1 3), 0⟩))))
theorem k01a28x0_test : examine true (root (.main 1)) (root (.copy 2 4)) k01a28x0 = true := by rfl
theorem k01a28_ok (p : Plan) : Won p true (.main 1) (.copy 2 4) := win p k01a28x0_test
#print axioms k01a28_ok
def k01a29x0 : Proof := (.west 50000000000000000000 (.west 25000000000000000000 (.west 12500000000000000000 (.byPair ⟨(.copy 1 0), 99902343750000000000⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 3 0), 15625000000000000000⟩ ⟨(.copy 1 3), 0⟩)) (.west 37500000000000000000 (.byPair ⟨(.copy 3 0), 15625000000000000000⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 3 0), 12500000000000000000⟩ ⟨(.copy 1 3), 0⟩))) (.west 75000000000000000000 (.west 62500000000000000000 (.byPair ⟨(.copy 3 0), 12500000000000000000⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 1 4), 0⟩ ⟨(.copy 1 3), 0⟩)) (.west 87500000000000000000 (.byPair ⟨(.copy 1 4), 1⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 1 4), 2⟩ ⟨(.copy 1 3), 0⟩))))
theorem k01a29x0_test : examine true (root (.main 1)) (root (.copy 2 5)) k01a29x0 = true := by rfl
theorem k01a29_ok (p : Plan) : Won p true (.main 1) (.copy 2 5) := win p k01a29x0_test
#print axioms k01a29_ok
def k01a31x0 : Proof := (.west 50000000000000000000 (.west 25000000000000000000 (.west 12500000000000000000 (.byPair ⟨(.copy 1 0), 21875000000000000000⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 1 0), 18750000000000000000⟩ ⟨(.copy 1 3), 0⟩)) (.west 37500000000000000000 (.byPair ⟨(.copy 1 0), 18750000000000000000⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 1 7), 4⟩ ⟨(.copy 1 3), 0⟩))) (.west 75000000000000000000 (.west 62500000000000000000 (.byPair ⟨(.copy 1 7), 4⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 1 0), 99902343750000000000⟩ ⟨(.copy 1 3), 0⟩)) (.west 87500000000000000000 (.byPair ⟨(.copy 1 0), 99902343750000000000⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 1 0), 99902343750000000000⟩ ⟨(.copy 1 3), 0⟩))))
theorem k01a31x0_test : examine true (root (.main 1)) (root (.copy 2 7)) k01a31x0 = true := by rfl
theorem k01a31_ok (p : Plan) : Won p true (.main 1) (.copy 2 7) := win p k01a31x0_test
#print axioms k01a31_ok
def k01a33x0 : Proof := (.west 50000000000000000000 (.west 25000000000000000000 (.west 12500000000000000000 (.byPair ⟨(.copy 3 0), 15625000000000000000⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 3 0), 15625000000000000000⟩ ⟨(.copy 1 3), 0⟩)) (.west 37500000000000000000 (.byPair ⟨(.copy 3 0), 15625000000000000000⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 3 0), 12500000000000000000⟩ ⟨(.copy 1 3), 0⟩))) (.west 75000000000000000000 (.west 62500000000000000000 (.byPair ⟨(.copy 3 0), 9375000000000000000⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 1 4), 0⟩ ⟨(.copy 1 3), 0⟩)) (.west 87500000000000000000 (.byPair ⟨(.copy 1 0), 99951171875000000000⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 1 6), 2⟩ ⟨(.copy 1 3), 0⟩))))
theorem k01a33x0_test : examine true (root (.main 1)) (root (.copy 3 1)) k01a33x0 = true := by rfl
theorem k01a33_ok (p : Plan) : Won p true (.main 1) (.copy 3 1) := win p k01a33x0_test
#print axioms k01a33_ok
def k01a34x0 : Proof := (.west 50000000000000000000 (.west 25000000000000000000 (.west 12500000000000000000 (.byPair ⟨(.copy 1 0), 99902343750000000000⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 3 0), 18750000000000000000⟩ ⟨(.copy 1 3), 0⟩)) (.west 37500000000000000000 (.byPair ⟨(.copy 3 0), 18750000000000000000⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 3 0), 15625000000000000000⟩ ⟨(.copy 1 3), 0⟩))) (.west 75000000000000000000 (.west 62500000000000000000 (.byPair ⟨(.copy 3 0), 15625000000000000000⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 3 0), 12500000000000000000⟩ ⟨(.copy 1 3), 0⟩)) (.west 87500000000000000000 (.byPair ⟨(.copy 3 0), 9375000000000000000⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 3 0), 6250000000000000000⟩ ⟨(.copy 1 3), 0⟩))))
theorem k01a34x0_test : examine true (root (.main 1)) (root (.copy 3 2)) k01a34x0 = true := by rfl
theorem k01a34_ok (p : Plan) : Won p true (.main 1) (.copy 3 2) := win p k01a34x0_test
#print axioms k01a34_ok
def k01a35x0 : Proof := (.west 50000000000000000000 (.west 25000000000000000000 (.west 12500000000000000000 (.byPair ⟨(.copy 1 0), 99902343750000000000⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 3 0), 15625000000000000000⟩ ⟨(.copy 1 3), 0⟩)) (.west 37500000000000000000 (.byPair ⟨(.copy 3 0), 15625000000000000000⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 3 0), 12500000000000000000⟩ ⟨(.copy 1 3), 0⟩))) (.west 75000000000000000000 (.west 62500000000000000000 (.byPair ⟨(.copy 3 0), 12500000000000000000⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 1 4), 0⟩ ⟨(.copy 1 3), 0⟩)) (.west 87500000000000000000 (.byPair ⟨(.copy 3 0), 6250000000000000000⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 1 4), 2⟩ ⟨(.copy 1 3), 0⟩))))
theorem k01a35x0_test : examine true (root (.main 1)) (root (.copy 3 3)) k01a35x0 = true := by rfl
theorem k01a35_ok (p : Plan) : Won p true (.main 1) (.copy 3 3) := win p k01a35x0_test
#print axioms k01a35_ok
def k01a36x0 : Proof := (.west 50000000000000000000 (.west 25000000000000000000 (.west 12500000000000000000 (.byPair ⟨(.copy 1 0), 99902343750000000000⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 3 0), 18750000000000000000⟩ ⟨(.copy 1 3), 0⟩)) (.west 37500000000000000000 (.byPair ⟨(.copy 3 0), 18750000000000000000⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 3 0), 15625000000000000000⟩ ⟨(.copy 1 3), 0⟩))) (.west 75000000000000000000 (.west 62500000000000000000 (.byPair ⟨(.copy 3 0), 15625000000000000000⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 3 0), 12500000000000000000⟩ ⟨(.copy 1 3), 0⟩)) (.west 87500000000000000000 (.byPair ⟨(.copy 3 0), 9375000000000000000⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 3 0), 6250000000000000000⟩ ⟨(.copy 1 3), 0⟩))))
theorem k01a36x0_test : examine true (root (.main 1)) (root (.copy 3 4)) k01a36x0 = true := by rfl
theorem k01a36_ok (p : Plan) : Won p true (.main 1) (.copy 3 4) := win p k01a36x0_test
#print axioms k01a36_ok
def k01a37x0 : Proof := (.west 50000000000000000000 (.west 25000000000000000000 (.west 12500000000000000000 (.byPair ⟨(.copy 1 0), 99902343750000000000⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 3 0), 18750000000000000000⟩ ⟨(.copy 1 3), 0⟩)) (.west 37500000000000000000 (.byPair ⟨(.copy 3 0), 18750000000000000000⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 3 0), 15625000000000000000⟩ ⟨(.copy 1 3), 0⟩))) (.west 75000000000000000000 (.west 62500000000000000000 (.byPair ⟨(.copy 3 0), 15625000000000000000⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 3 0), 12500000000000000000⟩ ⟨(.copy 1 3), 0⟩)) (.west 87500000000000000000 (.byPair ⟨(.copy 3 0), 9375000000000000000⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 3 0), 6250000000000000000⟩ ⟨(.copy 1 3), 0⟩))))
theorem k01a37x0_test : examine true (root (.main 1)) (root (.copy 3 5)) k01a37x0 = true := by rfl
theorem k01a37_ok (p : Plan) : Won p true (.main 1) (.copy 3 5) := win p k01a37x0_test
#print axioms k01a37_ok
def k01a39x0 : Proof := (.west 50000000000000000000 (.west 25000000000000000000 (.west 12500000000000000000 (.byPair ⟨(.copy 3 0), 21875000000000000000⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 1 0), 99902343750000000000⟩ ⟨(.copy 1 3), 0⟩)) (.west 37500000000000000000 (.byPair ⟨(.copy 3 0), 18750000000000000000⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 3 0), 18750000000000000000⟩ ⟨(.copy 1 3), 0⟩))) (.west 75000000000000000000 (.west 62500000000000000000 (.byPair ⟨(.copy 3 0), 15625000000000000000⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 3 0), 12500000000000000000⟩ ⟨(.copy 1 3), 0⟩)) (.west 87500000000000000000 (.byPair ⟨(.copy 3 0), 9375000000000000000⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 1 0), 99951171875000000000⟩ ⟨(.copy 1 3), 0⟩))))
theorem k01a39x0_test : examine true (root (.main 1)) (root (.copy 3 7)) k01a39x0 = true := by rfl
theorem k01a39_ok (p : Plan) : Won p true (.main 1) (.copy 3 7) := win p k01a39x0_test
#print axioms k01a39_ok
def k05a15x0 : Proof := (.west 4 (.byPair ⟨(.copy 0 0), 3125000000000000000⟩ ⟨(.copy 0 0), 6250000000000000000⟩) (.west 9 (.byPair ⟨(.copy 0 0), 781250000000000000⟩ ⟨(.copy 0 0), 3125000000000000000⟩) (.west 14 (.byPair ⟨(.copy 0 0), 390625000000000000⟩ ⟨(.copy 0 0), 1562500000000000000⟩) (.east 2 (.byPair ⟨(.copy 0 0), 99902343750000000000⟩ ⟨(.copy 0 0), 99609375000000000000⟩) (.east 4 (.west 19 (.byPair ⟨(.copy 0 0), 195312500000000000⟩ ⟨(.copy 0 0), 781250000000000000⟩) (.east 3 (.byPair ⟨(.copy 0 0), 99609375000000000000⟩ ⟨(.copy 0 0), 99218750000000000000⟩) (.byPair ⟨(.copy 0 0), 99951171875000000000⟩ ⟨(.copy 0 0), 99902343750000000000⟩))) (.byPair ⟨(.copy 0 0), 99218750000000000000⟩ ⟨(.copy 0 0), 98437500000000000000⟩))))))
theorem k05a15x0_test : examine true (root (.main 5)) (root (.copy 0 7)) k05a15x0 = true := by rfl
theorem k05a15_ok (p : Plan) : Won p true (.main 5) (.copy 0 7) := win p k05a15x0_test
#print axioms k05a15_ok
def k12a16x0 : Proof := (.east 50000000000000000000 .byGap (.east 75000000000000000000 .byGap (.east 87500000000000000000 .byGap (.east 93750000000000000000 .byGap (.east 96875000000000000000 .byGap (.east 98437500000000000000 .byGap (.east 99218750000000000000 .byGap (.byPair ⟨(.copy 0 2), 53125000000000000000⟩ ⟨(.copy 2 0), 21875000000000000000⟩))))))))
theorem k12a16x0_test : examine false (root (.copy 0 4)) (root (.copy 1 0)) k12a16x0 = true := by rfl
theorem k12a16_ok (p : Plan) : Won p false (.copy 0 4) (.copy 1 0) := win p k12a16x0_test
#print axioms k12a16_ok
def k15a19x0 : Proof := (.west 2 (.west 1 (.west 0 .byGap .byGap) .byGap) (.west 4 (.west 3 .byGap (.east 50000000000000000000 .byGap (.east 75000000000000000000 (.byPair ⟨(.copy 0 5), 0⟩ ⟨(.copy 0 7), 0⟩) (.byPair ⟨(.copy 0 5), 0⟩ ⟨(.copy 0 7), 0⟩)))) .byGap))
theorem k15a19x0_test : examine false (root (.copy 0 7)) (root (.copy 1 3)) k15a19x0 = true := by rfl
theorem k15a19_ok (p : Plan) : Won p false (.copy 0 7) (.copy 1 3) := win p k15a19x0_test
#print axioms k15a19_ok
def k04a16x0 : Proof := (.west 4 (.byPair ⟨(.main 6), 11⟩ ⟨(.main 1), 40625000000000000000⟩) (.east 50000000000000000000 (.west 9 (.byPair ⟨(.main 6), 14⟩ ⟨(.main 1), 31250000000000000000⟩) (.east 25000000000000000000 (.byPair ⟨(.main 6), 16⟩ ⟨(.main 1), 34375000000000000000⟩) (.byPair ⟨(.main 6), 15⟩ ⟨(.main 1), 25000000000000000000⟩))) (.west 9 (.byPair ⟨(.main 6), 13⟩ ⟨(.main 1), 34375000000000000000⟩) (.east 75000000000000000000 (.byPair ⟨(.main 6), 15⟩ ⟨(.main 1), 25000000000000000000⟩) (.byPair ⟨(.main 6), 16⟩ ⟨(.main 1), 31250000000000000000⟩)))))
theorem k04a16x0_test : examine true (root (.main 4)) (root (.copy 1 0)) k04a16x0 = true := by rfl
theorem k04a16_ok (p : Plan) : Won p true (.main 4) (.copy 1 0) := win p k04a16x0_test
#print axioms k04a16_ok
def k06a15x0 : Proof := (.west 4 .byGap (.west 9 .byGap (.west 14 .byGap (.west 19 .byGap (.west 24 (.byPair ⟨(.copy 1 0), 15625000000000000000⟩ ⟨(.copy 0 3), 68750000000000000000⟩) (.east 2 (.byPair ⟨(.copy 1 0), 93750000000000000000⟩ ⟨(.copy 1 3), 93750000000000000000⟩) (.byPair ⟨(.copy 0 3), 100000000000000000000⟩ ⟨(.copy 0 2), 21875000000000000000⟩)))))))
theorem k06a15x0_test : examine true (root (.main 6)) (root (.copy 0 7)) k06a15x0 = true := by rfl
theorem k06a15_ok (p : Plan) : Won p true (.main 6) (.copy 0 7) := win p k06a15x0_test
#print axioms k06a15_ok
def k06a18x0 : Proof := (.west 4 .byGap (.west 9 .byGap (.west 14 .byGap (.west 19 (.byPair ⟨(.copy 1 0), 37500000000000000000⟩ ⟨(.copy 1 0), 9375000000000000000⟩) (.west 24 (.byPair ⟨(.copy 1 0), 9375000000000000000⟩ ⟨(.copy 0 3), 71875000000000000000⟩) (.west 29 (.byPair ⟨(.copy 0 3), 65625000000000000000⟩ ⟨(.copy 0 3), 31250000000000000000⟩) (.byPair ⟨(.copy 0 3), 100000000000000000000⟩ ⟨(.copy 1 3), 0⟩)))))))
theorem k06a18x0_test : examine true (root (.main 6)) (root (.copy 1 2)) k06a18x0 = true := by rfl
theorem k06a18_ok (p : Plan) : Won p true (.main 6) (.copy 1 2) := win p k06a18x0_test
#print axioms k06a18_ok
def k06a20x0 : Proof := (.west 4 .byGap (.west 9 .byGap (.west 14 .byGap (.west 19 (.byPair ⟨(.copy 1 0), 37500000000000000000⟩ ⟨(.copy 1 0), 9375000000000000000⟩) (.west 24 (.byPair ⟨(.copy 1 0), 9375000000000000000⟩ ⟨(.copy 0 3), 71875000000000000000⟩) (.west 29 (.byPair ⟨(.copy 0 3), 65625000000000000000⟩ ⟨(.copy 0 3), 31250000000000000000⟩) (.byPair ⟨(.copy 0 3), 100000000000000000000⟩ ⟨(.copy 1 3), 0⟩)))))))
theorem k06a20x0_test : examine true (root (.main 6)) (root (.copy 1 4)) k06a20x0 = true := by rfl
theorem k06a20_ok (p : Plan) : Won p true (.main 6) (.copy 1 4) := win p k06a20x0_test
#print axioms k06a20_ok
def k06a23x0 : Proof := (.west 4 .byGap (.west 9 .byGap (.west 14 .byGap (.west 19 (.byPair ⟨(.copy 1 0), 37500000000000000000⟩ ⟨(.copy 1 0), 9375000000000000000⟩) (.west 24 (.byPair ⟨(.copy 1 0), 9375000000000000000⟩ ⟨(.copy 0 3), 71875000000000000000⟩) (.west 29 (.byPair ⟨(.copy 0 3), 65625000000000000000⟩ ⟨(.copy 0 3), 31250000000000000000⟩) (.byPair ⟨(.copy 0 3), 100000000000000000000⟩ ⟨(.copy 1 3), 0⟩)))))))
theorem k06a23x0_test : examine true (root (.main 6)) (root (.copy 1 7)) k06a23x0 = true := by rfl
theorem k06a23_ok (p : Plan) : Won p true (.main 6) (.copy 1 7) := win p k06a23x0_test
#print axioms k06a23_ok
def k06a32x0 : Proof := (.west 4 .byGap (.west 9 .byGap (.west 14 .byGap (.west 19 (.byPair ⟨(.copy 1 0), 37500000000000000000⟩ ⟨(.copy 1 0), 9375000000000000000⟩) (.west 24 (.byPair ⟨(.copy 1 0), 9375000000000000000⟩ ⟨(.copy 0 3), 71875000000000000000⟩) (.west 29 (.byPair ⟨(.copy 0 3), 65625000000000000000⟩ ⟨(.copy 0 3), 31250000000000000000⟩) (.byPair ⟨(.copy 0 3), 100000000000000000000⟩ ⟨(.copy 1 3), 0⟩)))))))
theorem k06a32x0_test : examine true (root (.main 6)) (root (.copy 3 0)) k06a32x0 = true := by rfl
theorem k06a32_ok (p : Plan) : Won p true (.main 6) (.copy 3 0) := win p k06a32x0_test
#print axioms k06a32_ok
def k02a19x0 : Proof := (.west 50000000000000000000 (.west 25000000000000000000 (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 0), 100000000000000000000⟩) (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 0), 99987792968750000000⟩)) (.west 75000000000000000000 (.west 62500000000000000000 (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 0), 99975585937500000000⟩) (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 0), 99951171875000000000⟩)) (.west 87500000000000000000 (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 0), 99951171875000000000⟩) (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 0), 99902343750000000000⟩))))
theorem k02a19x0_test : examine true (root (.main 2)) (root (.copy 1 3)) k02a19x0 = true := by rfl
theorem k02a19_ok (p : Plan) : Won p true (.main 2) (.copy 1 3) := win p k02a19x0_test
#print axioms k02a19_ok
def k07a23x0 : Proof := (.west 4 (.byPair ⟨(.copy 1 0), 3125000000000000000⟩ ⟨(.copy 1 0), 781250000000000000⟩) (.east 2 (.byPair ⟨(.copy 1 0), 99609375000000000000⟩ ⟨(.copy 1 0), 99902343750000000000⟩) (.east 4 (.west 9 (.byPair ⟨(.copy 1 0), 781250000000000000⟩ ⟨(.copy 1 0), 390625000000000000⟩) (.east 3 (.byPair ⟨(.copy 1 0), 99218750000000000000⟩ ⟨(.copy 1 0), 99609375000000000000⟩) (.byPair ⟨(.copy 1 0), 99902343750000000000⟩ ⟨(.copy 1 0), 99951171875000000000⟩))) (.byPair ⟨(.copy 1 0), 98437500000000000000⟩ ⟨(.copy 1 0), 99218750000000000000⟩))))
theorem k07a23x0_test : examine true (root (.main 7)) (root (.copy 1 7)) k07a23x0 = true := by rfl
theorem k07a23_ok (p : Plan) : Won p true (.main 7) (.copy 1 7) := win p k07a23x0_test
#print axioms k07a23_ok
def k10a26x0 : Proof := (.west 50000000000000000000 (.west 25000000000000000000 (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 96875000000000000000⟩) (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 87500000000000000000⟩)) (.west 75000000000000000000 (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 78125000000000000000⟩) (.west 87500000000000000000 (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 40625000000000000000⟩) (.west 93750000000000000000 (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 21875000000000000000⟩) (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 100000000000000000000⟩)))))
theorem k10a26x0_test : examine false (root (.copy 0 2)) (root (.copy 2 2)) k10a26x0 = true := by rfl
theorem k10a26_ok (p : Plan) : Won p false (.copy 0 2) (.copy 2 2) := win p k10a26x0_test
#print axioms k10a26_ok
def k10a28x0 : Proof := (.west 50000000000000000000 (.west 25000000000000000000 (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 96875000000000000000⟩) (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 87500000000000000000⟩)) (.west 75000000000000000000 (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 78125000000000000000⟩) (.west 87500000000000000000 (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 40625000000000000000⟩) (.west 93750000000000000000 (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 21875000000000000000⟩) (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 100000000000000000000⟩)))))
theorem k10a28x0_test : examine false (root (.copy 0 2)) (root (.copy 2 4)) k10a28x0 = true := by rfl
theorem k10a28_ok (p : Plan) : Won p false (.copy 0 2) (.copy 2 4) := win p k10a28x0_test
#print axioms k10a28_ok
end DT.Tiles25
