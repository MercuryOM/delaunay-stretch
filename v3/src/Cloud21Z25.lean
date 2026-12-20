import Test25
open DT.Layer20
namespace DT.Tiles25
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000
def k10a31x0 : Proof := (.west 50000000000000000000 (.west 25000000000000000000 (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 98437500000000000000⟩) (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 90625000000000000000⟩)) (.west 75000000000000000000 (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 81250000000000000000⟩) (.west 87500000000000000000 (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 40625000000000000000⟩) (.west 93750000000000000000 (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 21875000000000000000⟩) (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 100000000000000000000⟩)))))
theorem k10a31x0_test : examine false (root (.copy 0 2)) (root (.copy 2 7)) k10a31x0 = true := by rfl
theorem k10a31_ok (p : Plan) : Won p false (.copy 0 2) (.copy 2 7) := win p k10a31x0_test
#print axioms k10a31_ok
def k10a40x0 : Proof := (.west 50000000000000000000 (.west 25000000000000000000 (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 96875000000000000000⟩) (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 87500000000000000000⟩)) (.west 75000000000000000000 (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 78125000000000000000⟩) (.west 87500000000000000000 (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 40625000000000000000⟩) (.west 93750000000000000000 (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 21875000000000000000⟩) (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 100000000000000000000⟩)))))
theorem k10a40x0_test : examine false (root (.copy 0 2)) (root (.copy 4 0)) k10a40x0 = true := by rfl
theorem k10a40_ok (p : Plan) : Won p false (.copy 0 2) (.copy 4 0) := win p k10a40x0_test
#print axioms k10a40_ok
def k12a13x0 : Proof := (.west 4 (.east 4 (.west 2 (.east 2 (.west 1 (.byPair ⟨(.copy 0 2), 40625000000000000000⟩ ⟨(.copy 0 7), 4⟩) (.byPair ⟨(.copy 0 2), 37500000000000000000⟩ ⟨(.copy 0 4), 1⟩)) (.byPair ⟨(.copy 0 2), 46875000000000000000⟩ ⟨(.copy 0 5), 0⟩)) (.byPair ⟨(.copy 0 2), 37500000000000000000⟩ ⟨(.copy 0 4), 2⟩)) (.byPair ⟨(.copy 0 2), 53125000000000000000⟩ ⟨(.copy 0 5), 0⟩)) (.byPair ⟨(.copy 0 2), 37500000000000000000⟩ ⟨(.copy 0 4), 2⟩))
theorem k12a13x0_test : examine false (root (.copy 0 4)) (root (.copy 0 5)) k12a13x0 = true := by rfl
theorem k12a13_ok (p : Plan) : Won p false (.copy 0 4) (.copy 0 5) := win p k12a13x0_test
#print axioms k12a13_ok
def k14a31x0 : Proof := (.west 4 (.byPair ⟨(.copy 2 0), 781250000000000000⟩ ⟨(.copy 2 0), 3125000000000000000⟩) (.east 2 (.byPair ⟨(.copy 2 0), 99902343750000000000⟩ ⟨(.copy 2 0), 99609375000000000000⟩) (.east 4 (.west 9 (.byPair ⟨(.copy 2 0), 390625000000000000⟩ ⟨(.copy 2 0), 781250000000000000⟩) (.east 3 (.byPair ⟨(.copy 2 0), 99609375000000000000⟩ ⟨(.copy 2 0), 99218750000000000000⟩) (.byPair ⟨(.copy 2 0), 99951171875000000000⟩ ⟨(.copy 2 0), 99902343750000000000⟩))) (.byPair ⟨(.copy 2 0), 99218750000000000000⟩ ⟨(.copy 2 0), 98437500000000000000⟩))))
theorem k14a31x0_test : examine false (root (.copy 0 6)) (root (.copy 2 7)) k14a31x0 = true := by rfl
theorem k14a31_ok (p : Plan) : Won p false (.copy 0 6) (.copy 2 7) := win p k14a31x0_test
#print axioms k14a31_ok
def k15a23x0 : Proof := (.west 2 (.west 1 (.west 0 .byGap .byGap) .byGap) (.west 4 (.west 3 (.byPair ⟨(.copy 0 7), 1⟩ ⟨(.copy 0 7), 2⟩) (.byPair ⟨(.copy 2 0), 25000000000000000000⟩ ⟨(.copy 0 7), 0⟩)) .byGap))
theorem k15a23x0_test : examine false (root (.copy 0 7)) (root (.copy 1 7)) k15a23x0 = true := by rfl
theorem k15a23_ok (p : Plan) : Won p false (.copy 0 7) (.copy 1 7) := win p k15a23x0_test
#print axioms k15a23_ok
def k00a07x0 : Proof := (.west 50000000000000000000 (.west 25000000000000000000 (.byPair ⟨(.main 1), 78125000000000000000⟩ ⟨(.main 1), 98437500000000000000⟩) (.byPair ⟨(.main 4), 17⟩ ⟨(.main 1), 96875000000000000000⟩)) (.west 75000000000000000000 (.byPair ⟨(.main 6), 19⟩ ⟨(.main 1), 96875000000000000000⟩) (.west 87500000000000000000 (.byPair ⟨(.main 6), 19⟩ ⟨(.main 1), 87500000000000000000⟩) (.byPair ⟨(.main 6), 18⟩ ⟨(.main 1), 96875000000000000000⟩))))
theorem k00a07x0_test : examine true (root (.main 0)) (root (.main 7)) k00a07x0 = true := by rfl
theorem k00a07_ok (p : Plan) : Won p true (.main 0) (.main 7) := win p k00a07x0_test
#print axioms k00a07_ok
def k00a14x0 : Proof := (.west 50000000000000000000 (.byPair ⟨(.copy 1 0), 6250000000000000000⟩ ⟨(.copy 1 3), 0⟩) (.west 75000000000000000000 (.byPair ⟨(.copy 1 0), 28125000000000000000⟩ ⟨(.copy 1 3), 0⟩) (.west 87500000000000000000 (.byPair ⟨(.copy 1 0), 34375000000000000000⟩ ⟨(.copy 1 3), 0⟩) (.west 93750000000000000000 (.byPair ⟨(.copy 1 0), 28125000000000000000⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 1 0), 31250000000000000000⟩ ⟨(.copy 1 3), 0⟩)))))
theorem k00a14x0_test : examine true (root (.main 0)) (root (.copy 0 6)) k00a14x0 = true := by rfl
theorem k00a14_ok (p : Plan) : Won p true (.main 0) (.copy 0 6) := win p k00a14x0_test
#print axioms k00a14_ok
def k00a22x0 : Proof := (.west 50000000000000000000 (.west 25000000000000000000 (.byPair ⟨(.copy 1 2), 12500000000000000000⟩ ⟨(.copy 1 5), 14⟩) (.byPair ⟨(.copy 1 0), 781250000000000000⟩ ⟨(.copy 1 2), 81250000000000000000⟩)) (.west 75000000000000000000 (.byPair ⟨(.copy 1 0), 99902343750000000000⟩ ⟨(.copy 1 2), 78125000000000000000⟩) (.west 87500000000000000000 (.byPair ⟨(.copy 1 0), 37500000000000000000⟩ ⟨(.copy 1 2), 37500000000000000000⟩) (.byPair ⟨(.copy 1 0), 99804687500000000000⟩ ⟨(.copy 1 5), 8⟩))))
theorem k00a22x0_test : examine true (root (.main 0)) (root (.copy 1 6)) k00a22x0 = true := by rfl
theorem k00a22_ok (p : Plan) : Won p true (.main 0) (.copy 1 6) := win p k00a22x0_test
#print axioms k00a22_ok
def k00a30x0 : Proof := (.west 50000000000000000000 (.byPair ⟨(.copy 1 4), 1⟩ ⟨(.copy 3 3), 0⟩) (.west 75000000000000000000 (.byPair ⟨(.copy 1 7), 4⟩ ⟨(.copy 3 3), 0⟩) (.west 87500000000000000000 (.byPair ⟨(.copy 3 0), 34375000000000000000⟩ ⟨(.copy 3 3), 0⟩) (.west 93750000000000000000 (.byPair ⟨(.copy 1 7), 4⟩ ⟨(.main 6), 45⟩) (.byPair ⟨(.copy 3 0), 31250000000000000000⟩ ⟨(.copy 3 3), 0⟩)))))
theorem k00a30x0_test : examine true (root (.main 0)) (root (.copy 2 6)) k00a30x0 = true := by rfl
theorem k00a30_ok (p : Plan) : Won p true (.main 0) (.copy 2 6) := win p k00a30x0_test
#print axioms k00a30_ok
def k00a38x0 : Proof := (.west 50000000000000000000 (.west 25000000000000000000 (.byPair ⟨(.copy 3 2), 12500000000000000000⟩ ⟨(.copy 3 5), 14⟩) (.byPair ⟨(.copy 1 6), 5⟩ ⟨(.copy 3 2), 81250000000000000000⟩)) (.west 75000000000000000000 (.byPair ⟨(.copy 3 0), 31250000000000000000⟩ ⟨(.copy 3 2), 78125000000000000000⟩) (.west 87500000000000000000 (.byPair ⟨(.copy 3 0), 37500000000000000000⟩ ⟨(.copy 3 2), 37500000000000000000⟩) (.byPair ⟨(.copy 3 0), 99804687500000000000⟩ ⟨(.copy 3 5), 8⟩))))
theorem k00a38x0_test : examine true (root (.main 0)) (root (.copy 3 6)) k00a38x0 = true := by rfl
theorem k00a38_ok (p : Plan) : Won p true (.main 0) (.copy 3 6) := win p k00a38x0_test
#print axioms k00a38_ok
def k01a14x0 : Proof := (.west 50000000000000000000 (.west 25000000000000000000 (.byPair ⟨(.copy 1 0), 34375000000000000000⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 1 0), 31250000000000000000⟩ ⟨(.copy 1 3), 0⟩)) (.west 75000000000000000000 (.byPair ⟨(.copy 1 0), 28125000000000000000⟩ ⟨(.copy 1 3), 0⟩) (.west 87500000000000000000 (.byPair ⟨(.copy 1 0), 9375000000000000000⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 1 0), 100000000000000000000⟩ ⟨(.copy 1 3), 0⟩))))
theorem k01a14x0_test : examine true (root (.main 1)) (root (.copy 0 6)) k01a14x0 = true := by rfl
theorem k01a14_ok (p : Plan) : Won p true (.main 1) (.copy 0 6) := win p k01a14x0_test
#print axioms k01a14_ok
def k03a16x0 : Proof := (.west 4 (.byPair ⟨(.main 2), 6250000000000000000⟩ ⟨(.main 2), 15625000000000000000⟩) (.west 9 (.byPair ⟨(.main 2), 1562500000000000000⟩ ⟨(.main 2), 9375000000000000000⟩) (.west 14 (.byPair ⟨(.main 2), 781250000000000000⟩ ⟨(.main 2), 3125000000000000000⟩) (.east 50000000000000000000 (.byPair ⟨(.main 1), 21875000000000000000⟩ ⟨(.main 2), 1562500000000000000⟩) (.byPair ⟨(.main 1), 34375000000000000000⟩ ⟨(.main 2), 1562500000000000000⟩)))))
theorem k03a16x0_test : examine true (root (.main 3)) (root (.copy 1 0)) k03a16x0 = true := by rfl
theorem k03a16_ok (p : Plan) : Won p true (.main 3) (.copy 1 0) := win p k03a16x0_test
#print axioms k03a16_ok
def k06a21x0 : Proof := (.west 4 .byGap (.west 9 .byGap (.west 14 .byGap (.west 19 (.byPair ⟨(.copy 1 0), 99902343750000000000⟩ ⟨(.copy 1 4), 11⟩) (.byPair ⟨(.copy 1 0), 99951171875000000000⟩ ⟨(.copy 1 3), 0⟩)))))
theorem k06a21x0_test : examine true (root (.main 6)) (root (.copy 1 5)) k06a21x0 = true := by rfl
theorem k06a21_ok (p : Plan) : Won p true (.main 6) (.copy 1 5) := win p k06a21x0_test
#print axioms k06a21_ok
def k06a25x0 : Proof := (.west 4 .byGap (.west 9 .byGap (.west 14 .byGap (.west 19 (.byPair ⟨(.copy 1 4), 3⟩ ⟨(.copy 1 4), 11⟩) (.byPair ⟨(.copy 1 4), 13⟩ ⟨(.copy 1 3), 0⟩)))))
theorem k06a25x0_test : examine true (root (.main 6)) (root (.copy 2 1)) k06a25x0 = true := by rfl
theorem k06a25_ok (p : Plan) : Won p true (.main 6) (.copy 2 1) := win p k06a25x0_test
#print axioms k06a25_ok
def k06a26x0 : Proof := (.west 4 .byGap (.west 9 .byGap (.west 14 .byGap (.west 19 (.byPair ⟨(.copy 1 0), 99804687500000000000⟩ ⟨(.copy 1 4), 1⟩) (.byPair ⟨(.copy 1 0), 99951171875000000000⟩ ⟨(.copy 1 3), 0⟩)))))
theorem k06a26x0_test : examine true (root (.main 6)) (root (.copy 2 2)) k06a26x0 = true := by rfl
theorem k06a26_ok (p : Plan) : Won p true (.main 6) (.copy 2 2) := win p k06a26x0_test
#print axioms k06a26_ok
def k06a27x0 : Proof := (.west 4 .byGap (.west 9 .byGap (.west 14 .byGap (.west 19 (.byPair ⟨(.copy 1 0), 37500000000000000000⟩ ⟨(.copy 1 0), 9375000000000000000⟩) (.byPair ⟨(.copy 1 0), 99902343750000000000⟩ ⟨(.copy 1 3), 0⟩)))))
theorem k06a27x0_test : examine true (root (.main 6)) (root (.copy 2 3)) k06a27x0 = true := by rfl
theorem k06a27_ok (p : Plan) : Won p true (.main 6) (.copy 2 3) := win p k06a27x0_test
#print axioms k06a27_ok
def k06a28x0 : Proof := (.west 4 .byGap (.west 9 .byGap (.west 14 .byGap (.west 19 (.byPair ⟨(.copy 1 0), 99804687500000000000⟩ ⟨(.copy 1 4), 1⟩) (.byPair ⟨(.copy 1 5), 0⟩ ⟨(.copy 1 3), 0⟩)))))
theorem k06a28x0_test : examine true (root (.main 6)) (root (.copy 2 4)) k06a28x0 = true := by rfl
theorem k06a28_ok (p : Plan) : Won p true (.main 6) (.copy 2 4) := win p k06a28x0_test
#print axioms k06a28_ok
def k06a29x0 : Proof := (.west 4 .byGap (.west 9 .byGap (.west 14 .byGap (.west 19 (.byPair ⟨(.copy 1 0), 99804687500000000000⟩ ⟨(.copy 3 0), 6250000000000000000⟩) (.byPair ⟨(.copy 1 0), 99951171875000000000⟩ ⟨(.copy 1 3), 0⟩)))))
theorem k06a29x0_test : examine true (root (.main 6)) (root (.copy 2 5)) k06a29x0 = true := by rfl
theorem k06a29_ok (p : Plan) : Won p true (.main 6) (.copy 2 5) := win p k06a29x0_test
#print axioms k06a29_ok
def k06a31x0 : Proof := (.west 4 .byGap (.west 9 .byGap (.west 14 .byGap (.west 19 (.byPair ⟨(.copy 1 7), 0⟩ ⟨(.copy 1 0), 99951171875000000000⟩) (.byPair ⟨(.copy 1 0), 99902343750000000000⟩ ⟨(.copy 1 3), 0⟩)))))
theorem k06a31x0_test : examine true (root (.main 6)) (root (.copy 2 7)) k06a31x0 = true := by rfl
theorem k06a31_ok (p : Plan) : Won p true (.main 6) (.copy 2 7) := win p k06a31x0_test
#print axioms k06a31_ok
def k06a35x0 : Proof := (.west 4 .byGap (.west 9 .byGap (.west 14 .byGap (.west 19 (.byPair ⟨(.copy 1 0), 99804687500000000000⟩ ⟨(.copy 3 0), 6250000000000000000⟩) (.byPair ⟨(.copy 1 0), 99951171875000000000⟩ ⟨(.copy 1 3), 0⟩)))))
theorem k06a35x0_test : examine true (root (.main 6)) (root (.copy 3 3)) k06a35x0 = true := by rfl
theorem k06a35_ok (p : Plan) : Won p true (.main 6) (.copy 3 3) := win p k06a35x0_test
#print axioms k06a35_ok
def k09a19x0 : Proof := (.east 50000000000000000000 (.east 25000000000000000000 (.east 12500000000000000000 (.east 6250000000000000000 (.byPair ⟨(.copy 0 3), 1562500000000000000⟩ ⟨(.copy 0 2), 25000000000000000000⟩) (.byPair ⟨(.copy 0 3), 1562500000000000000⟩ ⟨(.copy 1 3), 0⟩)) (.byPair ⟨(.copy 0 3), 1562500000000000000⟩ ⟨(.copy 1 3), 0⟩)) (.byPair ⟨(.copy 0 3), 1562500000000000000⟩ ⟨(.copy 1 3), 0⟩)) (.byPair ⟨(.copy 0 3), 1562500000000000000⟩ ⟨(.copy 1 3), 0⟩))
theorem k09a19x0_test : examine false (root (.copy 0 1)) (root (.copy 1 3)) k09a19x0 = true := by rfl
theorem k09a19_ok (p : Plan) : Won p false (.copy 0 1) (.copy 1 3) := win p k09a19x0_test
#print axioms k09a19_ok
def k10a15x0 : Proof := (.east 2 (.east 1 .byGap .byGap) (.east 4 (.east 3 .byGap .byGap) .byGap))
theorem k10a15x0_test : examine false (root (.copy 0 2)) (root (.copy 0 7)) k10a15x0 = true := by rfl
theorem k10a15_ok (p : Plan) : Won p false (.copy 0 2) (.copy 0 7) := win p k10a15x0_test
#print axioms k10a15_ok
def k15a31x0 : Proof := (.west 2 (.west 1 (.byPair ⟨(.copy 2 0), 53125000000000000000⟩ ⟨(.copy 1 7), 5⟩) .byGap) (.west 4 (.west 3 (.byPair ⟨(.copy 2 0), 90625000000000000000⟩ ⟨(.copy 0 7), 2⟩) (.byPair ⟨(.copy 2 0), 28125000000000000000⟩ ⟨(.copy 2 0), 31250000000000000000⟩)) .byGap))
theorem k15a31x0_test : examine false (root (.copy 0 7)) (root (.copy 2 7)) k15a31x0 = true := by rfl
theorem k15a31_ok (p : Plan) : Won p false (.copy 0 7) (.copy 2 7) := win p k15a31x0_test
#print axioms k15a31_ok
def k15a32x0 : Proof := (.west 2 (.west 1 (.byPair ⟨(.copy 2 0), 46875000000000000000⟩ ⟨(.copy 1 7), 5⟩) .byGap) (.west 4 (.west 3 (.byPair ⟨(.copy 2 0), 81250000000000000000⟩ ⟨(.copy 0 7), 2⟩) (.byPair ⟨(.copy 2 0), 25000000000000000000⟩ ⟨(.copy 2 0), 31250000000000000000⟩)) .byGap))
theorem k15a32x0_test : examine false (root (.copy 0 7)) (root (.copy 3 0)) k15a32x0 = true := by rfl
theorem k15a32_ok (p : Plan) : Won p false (.copy 0 7) (.copy 3 0) := win p k15a32x0_test
#print axioms k15a32_ok
def k01a30x0 : Proof := (.west 50000000000000000000 (.west 25000000000000000000 (.byPair ⟨(.copy 3 0), 34375000000000000000⟩ ⟨(.copy 3 3), 0⟩) (.byPair ⟨(.copy 3 0), 31250000000000000000⟩ ⟨(.copy 3 3), 0⟩)) (.west 75000000000000000000 (.byPair ⟨(.copy 1 7), 4⟩ ⟨(.copy 3 3), 0⟩) (.byPair ⟨(.copy 3 0), 25000000000000000000⟩ ⟨(.copy 3 3), 0⟩)))
theorem k01a30x0_test : examine true (root (.main 1)) (root (.copy 2 6)) k01a30x0 = true := by rfl
theorem k01a30_ok (p : Plan) : Won p true (.main 1) (.copy 2 6) := win p k01a30x0_test
#print axioms k01a30_ok
def k02a13x0 : Proof := (.west 50000000000000000000 (.west 25000000000000000000 (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 0), 100000000000000000000⟩) (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 0), 99987792968750000000⟩)) (.west 75000000000000000000 (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 0), 99951171875000000000⟩) (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 0), 99951171875000000000⟩)))
theorem k02a13x0_test : examine true (root (.main 2)) (root (.copy 0 5)) k02a13x0 = true := by rfl
theorem k02a13_ok (p : Plan) : Won p true (.main 2) (.copy 0 5) := win p k02a13x0_test
#print axioms k02a13_ok
def k02a17x0 : Proof := (.west 50000000000000000000 (.west 25000000000000000000 (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 2), 96875000000000000000⟩) (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 2), 96875000000000000000⟩)) (.west 75000000000000000000 (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 2), 96875000000000000000⟩) (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 4), 11⟩)))
theorem k02a17x0_test : examine true (root (.main 2)) (root (.copy 1 1)) k02a17x0 = true := by rfl
theorem k02a17_ok (p : Plan) : Won p true (.main 2) (.copy 1 1) := win p k02a17x0_test
#print axioms k02a17_ok
def k02a23x0 : Proof := (.west 50000000000000000000 (.west 25000000000000000000 (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 2), 87500000000000000000⟩)) (.west 75000000000000000000 (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 4), 4⟩) (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 0), 99902343750000000000⟩)))
theorem k02a23x0_test : examine true (root (.main 2)) (root (.copy 1 7)) k02a23x0 = true := by rfl
theorem k02a23_ok (p : Plan) : Won p true (.main 2) (.copy 1 7) := win p k02a23x0_test
#print axioms k02a23_ok
def k06a14x0 : Proof := (.west 4 .byGap (.west 9 .byGap (.west 14 .byGap (.byPair ⟨(.copy 1 0), 100000000000000000000⟩ ⟨(.copy 1 3), 0⟩))))
theorem k06a14x0_test : examine true (root (.main 6)) (root (.copy 0 6)) k06a14x0 = true := by rfl
theorem k06a14_ok (p : Plan) : Won p true (.main 6) (.copy 0 6) := win p k06a14x0_test
#print axioms k06a14_ok
def k06a30x0 : Proof := (.west 4 .byGap (.west 9 .byGap (.west 14 .byGap (.byPair ⟨(.copy 3 0), 34375000000000000000⟩ ⟨(.copy 3 3), 0⟩))))
theorem k06a30x0_test : examine true (root (.main 6)) (root (.copy 2 6)) k06a30x0 = true := by rfl
theorem k06a30_ok (p : Plan) : Won p true (.main 6) (.copy 2 6) := win p k06a30x0_test
#print axioms k06a30_ok
def k06a33x0 : Proof := (.west 4 .byGap (.west 9 .byGap (.west 14 .byGap (.byPair ⟨(.copy 3 0), 34375000000000000000⟩ ⟨(.copy 1 3), 0⟩))))
theorem k06a33x0_test : examine true (root (.main 6)) (root (.copy 3 1)) k06a33x0 = true := by rfl
theorem k06a33_ok (p : Plan) : Won p true (.main 6) (.copy 3 1) := win p k06a33x0_test
#print axioms k06a33_ok
def k06a34x0 : Proof := (.west 4 .byGap (.west 9 .byGap (.west 14 .byGap (.byPair ⟨(.copy 3 0), 37500000000000000000⟩ ⟨(.copy 1 3), 0⟩))))
theorem k06a34x0_test : examine true (root (.main 6)) (root (.copy 3 2)) k06a34x0 = true := by rfl
theorem k06a34_ok (p : Plan) : Won p true (.main 6) (.copy 3 2) := win p k06a34x0_test
#print axioms k06a34_ok
def k06a37x0 : Proof := (.west 4 .byGap (.west 9 .byGap (.west 14 .byGap (.byPair ⟨(.copy 3 0), 37500000000000000000⟩ ⟨(.copy 1 3), 0⟩))))
theorem k06a37x0_test : examine true (root (.main 6)) (root (.copy 3 5)) k06a37x0 = true := by rfl
theorem k06a37_ok (p : Plan) : Won p true (.main 6) (.copy 3 5) := win p k06a37x0_test
#print axioms k06a37_ok
def k09a24x0 : Proof := (.east 50000000000000000000 (.east 25000000000000000000 (.byPair ⟨(.copy 0 3), 1562500000000000000⟩ ⟨(.copy 0 2), 6250000000000000000⟩) (.byPair ⟨(.copy 0 3), 1562500000000000000⟩ ⟨(.copy 1 3), 0⟩)) (.east 75000000000000000000 (.byPair ⟨(.copy 0 3), 1562500000000000000⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 0 3), 1562500000000000000⟩ ⟨(.copy 0 2), 84375000000000000000⟩)))
theorem k09a24x0_test : examine false (root (.copy 0 1)) (root (.copy 2 0)) k09a24x0 = true := by rfl
theorem k09a24_ok (p : Plan) : Won p false (.copy 0 1) (.copy 2 0) := win p k09a24x0_test
#print axioms k09a24_ok
def k10a29x0 : Proof := (.west 50000000000000000000 (.west 25000000000000000000 (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 96875000000000000000⟩) (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 87500000000000000000⟩)) (.west 75000000000000000000 (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 2 0), 99951171875000000000⟩) (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 2 0), 99951171875000000000⟩)))
theorem k10a29x0_test : examine false (root (.copy 0 2)) (root (.copy 2 5)) k10a29x0 = true := by rfl
theorem k10a29_ok (p : Plan) : Won p false (.copy 0 2) (.copy 2 5) := win p k10a29x0_test
#print axioms k10a29_ok
def k10a35x0 : Proof := (.west 50000000000000000000 (.west 25000000000000000000 (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 96875000000000000000⟩) (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 87500000000000000000⟩)) (.west 75000000000000000000 (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 2 0), 99951171875000000000⟩) (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 2 0), 99951171875000000000⟩)))
theorem k10a35x0_test : examine false (root (.copy 0 2)) (root (.copy 3 3)) k10a35x0 = true := by rfl
theorem k10a35_ok (p : Plan) : Won p false (.copy 0 2) (.copy 3 3) := win p k10a35x0_test
#print axioms k10a35_ok
def k11a15x0 : Proof := (.west 50000000000000000000 (.east 2 (.byPair ⟨(.copy 1 0), 93750000000000000000⟩ ⟨(.copy 1 3), 78125000000000000000⟩) (.byPair ⟨(.copy 1 0), 84375000000000000000⟩ ⟨(.copy 0 2), 15625000000000000000⟩)) (.east 2 (.byPair ⟨(.copy 1 0), 93750000000000000000⟩ ⟨(.copy 2 0), 781250000000000000⟩) .byGap))
theorem k11a15x0_test : examine false (root (.copy 0 3)) (root (.copy 0 7)) k11a15x0 = true := by rfl
theorem k11a15_ok (p : Plan) : Won p false (.copy 0 3) (.copy 0 7) := win p k11a15x0_test
#print axioms k11a15_ok
def k12a24x0 : Proof := (.east 50000000000000000000 (.east 25000000000000000000 (.byPair ⟨(.copy 0 2), 65625000000000000000⟩ ⟨(.copy 0 7), 4⟩) (.byPair ⟨(.copy 0 5), 6⟩ ⟨(.copy 0 7), 4⟩)) (.east 75000000000000000000 (.byPair ⟨(.copy 0 5), 7⟩ ⟨(.copy 0 7), 4⟩) (.byPair ⟨(.copy 1 3), 12500000000000000000⟩ ⟨(.copy 0 7), 4⟩)))
theorem k12a24x0_test : examine false (root (.copy 0 4)) (root (.copy 2 0)) k12a24x0 = true := by rfl
theorem k12a24_ok (p : Plan) : Won p false (.copy 0 4) (.copy 2 0) := win p k12a24x0_test
#print axioms k12a24_ok
def k13a25x0 : Proof := (.west 4 (.byPair ⟨(.copy 1 3), 62500000000000000000⟩ ⟨(.copy 2 0), 3125000000000000000⟩) (.west 9 (.byPair ⟨(.copy 1 3), 28125000000000000000⟩ ⟨(.copy 1 3), 56250000000000000000⟩) (.west 14 (.byPair ⟨(.copy 1 3), 9375000000000000000⟩ ⟨(.copy 1 3), 25000000000000000000⟩) (.byPair ⟨(.copy 1 2), 98437500000000000000⟩ ⟨(.copy 1 3), 65625000000000000000⟩))))
theorem k13a25x0_test : examine false (root (.copy 0 5)) (root (.copy 2 1)) k13a25x0 = true := by rfl
theorem k13a25_ok (p : Plan) : Won p false (.copy 0 5) (.copy 2 1) := win p k13a25x0_test
#print axioms k13a25_ok
def k15a17x0 : Proof := (.west 2 (.byPair ⟨(.copy 0 5), 31⟩ ⟨(.copy 1 3), 781250000000000000⟩) (.west 4 (.west 3 .byGap .byGap) .byGap))
theorem k15a17x0_test : examine false (root (.copy 0 7)) (root (.copy 1 1)) k15a17x0 = true := by rfl
theorem k15a17_ok (p : Plan) : Won p false (.copy 0 7) (.copy 1 1) := win p k15a17x0_test
#print axioms k15a17_ok
def k15a18x0 : Proof := (.west 2 (.byPair ⟨(.copy 2 0), 46875000000000000000⟩ ⟨(.copy 1 7), 2⟩) (.west 4 (.west 3 .byGap (.byPair ⟨(.copy 2 0), 25000000000000000000⟩ ⟨(.copy 2 0), 28125000000000000000⟩)) .byGap))
theorem k15a18x0_test : examine false (root (.copy 0 7)) (root (.copy 1 2)) k15a18x0 = true := by rfl
theorem k15a18_ok (p : Plan) : Won p false (.copy 0 7) (.copy 1 2) := win p k15a18x0_test
#print axioms k15a18_ok
end DT.Tiles25
