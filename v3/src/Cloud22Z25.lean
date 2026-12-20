import Test25
open DT.Layer20
namespace DT.Tiles25
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000
def k15a21x0 : Proof := (.west 2 (.byPair ⟨(.copy 2 0), 50000000000000000000⟩ ⟨(.copy 1 7), 2⟩) (.west 4 (.west 3 .byGap (.byPair ⟨(.copy 2 0), 25000000000000000000⟩ ⟨(.copy 2 0), 28125000000000000000⟩)) .byGap))
theorem k15a21x0_test : examine false (root (.copy 0 7)) (root (.copy 1 5)) k15a21x0 = true := by rfl
theorem k15a21_ok (p : Plan) : Won p false (.copy 0 7) (.copy 1 5) := win p k15a21x0_test
#print axioms k15a21_ok
def k15a22x0 : Proof := (.west 2 (.byPair ⟨(.copy 2 0), 50000000000000000000⟩ ⟨(.copy 3 0), 28125000000000000000⟩) (.west 4 (.west 3 .byGap (.byPair ⟨(.copy 2 0), 25000000000000000000⟩ ⟨(.copy 2 0), 28125000000000000000⟩)) .byGap))
theorem k15a22x0_test : examine false (root (.copy 0 7)) (root (.copy 1 6)) k15a22x0 = true := by rfl
theorem k15a22_ok (p : Plan) : Won p false (.copy 0 7) (.copy 1 6) := win p k15a22x0_test
#print axioms k15a22_ok
def k15a27x0 : Proof := (.west 2 (.byPair ⟨(.copy 2 0), 50000000000000000000⟩ ⟨(.copy 1 7), 2⟩) (.west 4 (.west 3 .byGap (.byPair ⟨(.copy 2 0), 25000000000000000000⟩ ⟨(.copy 2 0), 28125000000000000000⟩)) .byGap))
theorem k15a27x0_test : examine false (root (.copy 0 7)) (root (.copy 2 3)) k15a27x0 = true := by rfl
theorem k15a27_ok (p : Plan) : Won p false (.copy 0 7) (.copy 2 3) := win p k15a27x0_test
#print axioms k15a27_ok
def k01a22x0 : Proof := (.west 50000000000000000000 (.byPair ⟨(.copy 1 0), 78125000000000000000⟩ ⟨(.copy 1 5), 24⟩) (.west 75000000000000000000 (.byPair ⟨(.copy 1 0), 99902343750000000000⟩ ⟨(.copy 1 2), 68750000000000000000⟩) (.byPair ⟨(.copy 1 0), 99902343750000000000⟩ ⟨(.copy 1 2), 78125000000000000000⟩)))
theorem k01a22x0_test : examine true (root (.main 1)) (root (.copy 1 6)) k01a22x0 = true := by rfl
theorem k01a22_ok (p : Plan) : Won p true (.main 1) (.copy 1 6) := win p k01a22x0_test
#print axioms k01a22_ok
def k01a38x0 : Proof := (.west 50000000000000000000 (.byPair ⟨(.copy 3 0), 78125000000000000000⟩ ⟨(.copy 3 5), 24⟩) (.west 75000000000000000000 (.byPair ⟨(.copy 1 7), 4⟩ ⟨(.copy 3 2), 68750000000000000000⟩) (.byPair ⟨(.copy 3 0), 28125000000000000000⟩ ⟨(.copy 3 2), 78125000000000000000⟩)))
theorem k01a38x0_test : examine true (root (.main 1)) (root (.copy 3 6)) k01a38x0 = true := by rfl
theorem k01a38_ok (p : Plan) : Won p true (.main 1) (.copy 3 6) := win p k01a38x0_test
#print axioms k01a38_ok
def k02a07x0 : Proof := (.west 50000000000000000000 (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 0), 100000000000000000000⟩) (.west 75000000000000000000 (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 0), 100000000000000000000⟩) (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 0), 100000000000000000000⟩)))
theorem k02a07x0_test : examine true (root (.main 2)) (root (.main 7)) k02a07x0 = true := by rfl
theorem k02a07_ok (p : Plan) : Won p true (.main 2) (.main 7) := win p k02a07x0_test
#print axioms k02a07_ok
def k02a18x0 : Proof := (.west 50000000000000000000 (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 1 3), 0⟩) (.west 75000000000000000000 (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 2), 781250000000000000⟩) (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 4), 0⟩)))
theorem k02a18x0_test : examine true (root (.main 2)) (root (.copy 1 2)) k02a18x0 = true := by rfl
theorem k02a18_ok (p : Plan) : Won p true (.main 2) (.copy 1 2) := win p k02a18x0_test
#print axioms k02a18_ok
def k02a20x0 : Proof := (.west 50000000000000000000 (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 1 3), 0⟩) (.west 75000000000000000000 (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 2), 21875000000000000000⟩) (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 2 0), 6250000000000000000⟩)))
theorem k02a20x0_test : examine true (root (.main 2)) (root (.copy 1 4)) k02a20x0 = true := by rfl
theorem k02a20_ok (p : Plan) : Won p true (.main 2) (.copy 1 4) := win p k02a20x0_test
#print axioms k02a20_ok
def k02a21x0 : Proof := (.west 50000000000000000000 (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 1 3), 0⟩) (.west 75000000000000000000 (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 2), 6250000000000000000⟩) (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 2 0), 6250000000000000000⟩)))
theorem k02a21x0_test : examine true (root (.main 2)) (root (.copy 1 5)) k02a21x0 = true := by rfl
theorem k02a21_ok (p : Plan) : Won p true (.main 2) (.copy 1 5) := win p k02a21x0_test
#print axioms k02a21_ok
def k02a25x0 : Proof := (.west 50000000000000000000 (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 1 3), 0⟩) (.west 75000000000000000000 (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 2), 12500000000000000000⟩) (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 2 0), 6250000000000000000⟩)))
theorem k02a25x0_test : examine true (root (.main 2)) (root (.copy 2 1)) k02a25x0 = true := by rfl
theorem k02a25_ok (p : Plan) : Won p true (.main 2) (.copy 2 1) := win p k02a25x0_test
#print axioms k02a25_ok
def k02a26x0 : Proof := (.west 50000000000000000000 (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 1 3), 0⟩) (.west 75000000000000000000 (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 4), 14⟩) (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 4), 0⟩)))
theorem k02a26x0_test : examine true (root (.main 2)) (root (.copy 2 2)) k02a26x0 = true := by rfl
theorem k02a26_ok (p : Plan) : Won p true (.main 2) (.copy 2 2) := win p k02a26x0_test
#print axioms k02a26_ok
def k02a27x0 : Proof := (.west 50000000000000000000 (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 1 3), 0⟩) (.west 75000000000000000000 (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 4), 37⟩) (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 4), 0⟩)))
theorem k02a27x0_test : examine true (root (.main 2)) (root (.copy 2 3)) k02a27x0 = true := by rfl
theorem k02a27_ok (p : Plan) : Won p true (.main 2) (.copy 2 3) := win p k02a27x0_test
#print axioms k02a27_ok
def k02a28x0 : Proof := (.west 50000000000000000000 (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 1 3), 0⟩) (.west 75000000000000000000 (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 4), 14⟩) (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 4), 0⟩)))
theorem k02a28x0_test : examine true (root (.main 2)) (root (.copy 2 4)) k02a28x0 = true := by rfl
theorem k02a28_ok (p : Plan) : Won p true (.main 2) (.copy 2 4) := win p k02a28x0_test
#print axioms k02a28_ok
def k02a29x0 : Proof := (.west 50000000000000000000 (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 1 3), 0⟩) (.west 75000000000000000000 (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 4), 14⟩) (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 4), 0⟩)))
theorem k02a29x0_test : examine true (root (.main 2)) (root (.copy 2 5)) k02a29x0 = true := by rfl
theorem k02a29_ok (p : Plan) : Won p true (.main 2) (.copy 2 5) := win p k02a29x0_test
#print axioms k02a29_ok
def k02a31x0 : Proof := (.west 50000000000000000000 (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 1 3), 0⟩) (.west 75000000000000000000 (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 4), 13⟩) (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 4), 0⟩)))
theorem k02a31x0_test : examine true (root (.main 2)) (root (.copy 2 7)) k02a31x0 = true := by rfl
theorem k02a31_ok (p : Plan) : Won p true (.main 2) (.copy 2 7) := win p k02a31x0_test
#print axioms k02a31_ok
def k02a32x0 : Proof := (.west 50000000000000000000 (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 1 3), 0⟩) (.west 75000000000000000000 (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 4), 12⟩) (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 2 0), 12500000000000000000⟩)))
theorem k02a32x0_test : examine true (root (.main 2)) (root (.copy 3 0)) k02a32x0 = true := by rfl
theorem k02a32_ok (p : Plan) : Won p true (.main 2) (.copy 3 0) := win p k02a32x0_test
#print axioms k02a32_ok
def k02a33x0 : Proof := (.west 50000000000000000000 (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 1 3), 0⟩) (.west 75000000000000000000 (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 4), 14⟩) (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 4), 0⟩)))
theorem k02a33x0_test : examine true (root (.main 2)) (root (.copy 3 1)) k02a33x0 = true := by rfl
theorem k02a33_ok (p : Plan) : Won p true (.main 2) (.copy 3 1) := win p k02a33x0_test
#print axioms k02a33_ok
def k02a34x0 : Proof := (.west 50000000000000000000 (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 0⟩) (.west 75000000000000000000 (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 0 4), 14⟩) (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 0 4), 0⟩)))
theorem k02a34x0_test : examine true (root (.main 2)) (root (.copy 3 2)) k02a34x0 = true := by rfl
theorem k02a34_ok (p : Plan) : Won p true (.main 2) (.copy 3 2) := win p k02a34x0_test
#print axioms k02a34_ok
def k02a35x0 : Proof := (.west 50000000000000000000 (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 1 3), 0⟩) (.west 75000000000000000000 (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 4), 14⟩) (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 4), 0⟩)))
theorem k02a35x0_test : examine true (root (.main 2)) (root (.copy 3 3)) k02a35x0 = true := by rfl
theorem k02a35_ok (p : Plan) : Won p true (.main 2) (.copy 3 3) := win p k02a35x0_test
#print axioms k02a35_ok
def k02a36x0 : Proof := (.west 50000000000000000000 (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 0⟩) (.west 75000000000000000000 (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 0 4), 14⟩) (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 0 4), 0⟩)))
theorem k02a36x0_test : examine true (root (.main 2)) (root (.copy 3 4)) k02a36x0 = true := by rfl
theorem k02a36_ok (p : Plan) : Won p true (.main 2) (.copy 3 4) := win p k02a36x0_test
#print axioms k02a36_ok
def k02a37x0 : Proof := (.west 50000000000000000000 (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 0⟩) (.west 75000000000000000000 (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 0 4), 14⟩) (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 0 4), 0⟩)))
theorem k02a37x0_test : examine true (root (.main 2)) (root (.copy 3 5)) k02a37x0 = true := by rfl
theorem k02a37_ok (p : Plan) : Won p true (.main 2) (.copy 3 5) := win p k02a37x0_test
#print axioms k02a37_ok
def k02a39x0 : Proof := (.west 50000000000000000000 (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 0⟩) (.west 75000000000000000000 (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 0 4), 14⟩) (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 0 4), 0⟩)))
theorem k02a39x0_test : examine true (root (.main 2)) (root (.copy 3 7)) k02a39x0 = true := by rfl
theorem k02a39_ok (p : Plan) : Won p true (.main 2) (.copy 3 7) := win p k02a39x0_test
#print axioms k02a39_ok
def k05a24x0 : Proof := (.west 4 (.byPair ⟨(.copy 0 0), 3125000000000000000⟩ ⟨(.copy 0 0), 6250000000000000000⟩) (.west 9 (.byPair ⟨(.copy 0 0), 781250000000000000⟩ ⟨(.copy 0 0), 3125000000000000000⟩) (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 0), 99804687500000000000⟩)))
theorem k05a24x0_test : examine true (root (.main 5)) (root (.copy 2 0)) k05a24x0 = true := by rfl
theorem k05a24_ok (p : Plan) : Won p true (.main 5) (.copy 2 0) := win p k05a24x0_test
#print axioms k05a24_ok
def k06a22x0 : Proof := (.west 4 .byGap (.west 9 .byGap (.byPair ⟨(.copy 1 7), 0⟩ ⟨(.copy 1 4), 15⟩)))
theorem k06a22x0_test : examine true (root (.main 6)) (root (.copy 1 6)) k06a22x0 = true := by rfl
theorem k06a22_ok (p : Plan) : Won p true (.main 6) (.copy 1 6) := win p k06a22x0_test
#print axioms k06a22_ok
def k07a08x0 : Proof := (.east 50000000000000000000 (.east 25000000000000000000 (.byPair ⟨(.copy 0 0), 100000000000000000000⟩ ⟨(.copy 0 3), 0⟩) .byGap) .byGap)
theorem k07a08x0_test : examine true (root (.main 7)) (root (.copy 0 0)) k07a08x0 = true := by rfl
theorem k07a08_ok (p : Plan) : Won p true (.main 7) (.copy 0 0) := win p k07a08x0_test
#print axioms k07a08_ok
def k09a13x0 : Proof := (.east 4 (.byPair ⟨(.copy 1 3), 34375000000000000000⟩ ⟨(.copy 0 2), 93750000000000000000⟩) (.east 9 (.byPair ⟨(.copy 0 3), 1562500000000000000⟩ ⟨(.copy 0 2), 96875000000000000000⟩) (.byPair ⟨(.copy 0 3), 1562500000000000000⟩ ⟨(.copy 0 2), 15625000000000000000⟩)))
theorem k09a13x0_test : examine false (root (.copy 0 1)) (root (.copy 0 5)) k09a13x0 = true := by rfl
theorem k09a13_ok (p : Plan) : Won p false (.copy 0 1) (.copy 0 5) := win p k09a13x0_test
#print axioms k09a13_ok
def k13a23x0 : Proof := (.west 4 (.byPair ⟨(.copy 1 3), 59375000000000000000⟩ ⟨(.copy 2 0), 12500000000000000000⟩) (.east 2 (.byPair ⟨(.copy 2 3), 93750000000000000000⟩ ⟨(.copy 2 0), 93750000000000000000⟩) (.byPair ⟨(.copy 1 2), 21875000000000000000⟩ ⟨(.copy 1 3), 100000000000000000000⟩)))
theorem k13a23x0_test : examine false (root (.copy 0 5)) (root (.copy 1 7)) k13a23x0 = true := by rfl
theorem k13a23_ok (p : Plan) : Won p false (.copy 0 5) (.copy 1 7) := win p k13a23x0_test
#print axioms k13a23_ok
def k13a26x0 : Proof := (.west 4 (.byPair ⟨(.copy 1 3), 65625000000000000000⟩ ⟨(.copy 2 0), 6250000000000000000⟩) (.west 9 (.byPair ⟨(.copy 1 3), 28125000000000000000⟩ ⟨(.copy 1 3), 59375000000000000000⟩) (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 100000000000000000000⟩)))
theorem k13a26x0_test : examine false (root (.copy 0 5)) (root (.copy 2 2)) k13a26x0 = true := by rfl
theorem k13a26_ok (p : Plan) : Won p false (.copy 0 5) (.copy 2 2) := win p k13a26x0_test
#print axioms k13a26_ok
def k13a31x0 : Proof := (.west 4 (.byPair ⟨(.copy 1 3), 65625000000000000000⟩ ⟨(.copy 2 0), 6250000000000000000⟩) (.west 9 (.byPair ⟨(.copy 1 3), 28125000000000000000⟩ ⟨(.copy 1 3), 59375000000000000000⟩) (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 100000000000000000000⟩)))
theorem k13a31x0_test : examine false (root (.copy 0 5)) (root (.copy 2 7)) k13a31x0 = true := by rfl
theorem k13a31_ok (p : Plan) : Won p false (.copy 0 5) (.copy 2 7) := win p k13a31x0_test
#print axioms k13a31_ok
def k14a16x0 : Proof := (.east 50000000000000000000 (.east 25000000000000000000 (.byPair ⟨(.copy 1 3), 0⟩ ⟨(.copy 1 0), 100000000000000000000⟩) .byGap) .byGap)
theorem k14a16x0_test : examine false (root (.copy 0 6)) (root (.copy 1 0)) k14a16x0 = true := by rfl
theorem k14a16_ok (p : Plan) : Won p false (.copy 0 6) (.copy 1 0) := win p k14a16x0_test
#print axioms k14a16_ok
def k15a25x0 : Proof := (.west 2 (.byPair ⟨(.copy 2 0), 50000000000000000000⟩ ⟨(.copy 3 0), 50000000000000000000⟩) (.west 4 (.byPair ⟨(.copy 2 0), 25000000000000000000⟩ ⟨(.copy 3 0), 37500000000000000000⟩) .byGap))
theorem k15a25x0_test : examine false (root (.copy 0 7)) (root (.copy 2 1)) k15a25x0 = true := by rfl
theorem k15a25_ok (p : Plan) : Won p false (.copy 0 7) (.copy 2 1) := win p k15a25x0_test
#print axioms k15a25_ok
def k15a26x0 : Proof := (.west 2 (.byPair ⟨(.copy 2 0), 53125000000000000000⟩ ⟨(.copy 2 7), 3⟩) (.west 4 (.byPair ⟨(.copy 2 0), 28125000000000000000⟩ ⟨(.copy 2 7), 3⟩) .byGap))
theorem k15a26x0_test : examine false (root (.copy 0 7)) (root (.copy 2 2)) k15a26x0 = true := by rfl
theorem k15a26_ok (p : Plan) : Won p false (.copy 0 7) (.copy 2 2) := win p k15a26x0_test
#print axioms k15a26_ok
def k15a28x0 : Proof := (.west 2 (.byPair ⟨(.copy 2 0), 53125000000000000000⟩ ⟨(.copy 2 7), 3⟩) (.west 4 (.byPair ⟨(.copy 2 0), 28125000000000000000⟩ ⟨(.copy 2 7), 3⟩) .byGap))
theorem k15a28x0_test : examine false (root (.copy 0 7)) (root (.copy 2 4)) k15a28x0 = true := by rfl
theorem k15a28_ok (p : Plan) : Won p false (.copy 0 7) (.copy 2 4) := win p k15a28x0_test
#print axioms k15a28_ok
def k15a34x0 : Proof := (.west 2 (.byPair ⟨(.copy 4 0), 43750000000000000000⟩ ⟨(.copy 2 7), 5⟩) (.west 4 (.byPair ⟨(.copy 4 0), 18750000000000000000⟩ ⟨(.copy 2 7), 5⟩) .byGap))
theorem k15a34x0_test : examine false (root (.copy 0 7)) (root (.copy 3 2)) k15a34x0 = true := by rfl
theorem k15a34_ok (p : Plan) : Won p false (.copy 0 7) (.copy 3 2) := win p k15a34x0_test
#print axioms k15a34_ok
def k15a37x0 : Proof := (.west 2 (.byPair ⟨(.copy 4 0), 46875000000000000000⟩ ⟨(.copy 2 7), 5⟩) (.west 4 (.byPair ⟨(.copy 4 0), 21875000000000000000⟩ ⟨(.copy 2 7), 5⟩) .byGap))
theorem k15a37x0_test : examine false (root (.copy 0 7)) (root (.copy 3 5)) k15a37x0 = true := by rfl
theorem k15a37_ok (p : Plan) : Won p false (.copy 0 7) (.copy 3 5) := win p k15a37x0_test
#print axioms k15a37_ok
def k15a38x0 : Proof := (.west 2 (.byPair ⟨(.copy 4 0), 50000000000000000000⟩ ⟨(.copy 2 7), 5⟩) (.west 4 (.byPair ⟨(.copy 4 0), 25000000000000000000⟩ ⟨(.copy 2 7), 5⟩) .byGap))
theorem k15a38x0_test : examine false (root (.copy 0 7)) (root (.copy 3 6)) k15a38x0 = true := by rfl
theorem k15a38_ok (p : Plan) : Won p false (.copy 0 7) (.copy 3 6) := win p k15a38x0_test
#print axioms k15a38_ok
def k15a39x0 : Proof := (.west 2 (.byPair ⟨(.copy 2 0), 99804687500000000000⟩ ⟨(.copy 2 7), 5⟩) (.west 4 (.byPair ⟨(.copy 2 0), 99902343750000000000⟩ ⟨(.copy 2 7), 5⟩) .byGap))
theorem k15a39x0_test : examine false (root (.copy 0 7)) (root (.copy 3 7)) k15a39x0 = true := by rfl
theorem k15a39_ok (p : Plan) : Won p false (.copy 0 7) (.copy 3 7) := win p k15a39x0_test
#print axioms k15a39_ok
def k15a40x0 : Proof := (.west 2 (.byPair ⟨(.copy 2 0), 53125000000000000000⟩ ⟨(.copy 2 7), 5⟩) (.west 4 (.byPair ⟨(.copy 2 0), 28125000000000000000⟩ ⟨(.copy 2 7), 5⟩) .byGap))
theorem k15a40x0_test : examine false (root (.copy 0 7)) (root (.copy 4 0)) k15a40x0 = true := by rfl
theorem k15a40_ok (p : Plan) : Won p false (.copy 0 7) (.copy 4 0) := win p k15a40x0_test
#print axioms k15a40_ok
def k15a42x0 : Proof := (.west 2 (.byPair ⟨(.copy 4 0), 53125000000000000000⟩ ⟨(.copy 2 7), 2⟩) (.west 4 (.byPair ⟨(.copy 4 0), 28125000000000000000⟩ ⟨(.copy 2 7), 5⟩) .byGap))
theorem k15a42x0_test : examine false (root (.copy 0 7)) (root (.copy 4 2)) k15a42x0 = true := by rfl
theorem k15a42_ok (p : Plan) : Won p false (.copy 0 7) (.copy 4 2) := win p k15a42x0_test
#print axioms k15a42_ok
def k15a43x0 : Proof := (.west 2 (.byPair ⟨(.copy 4 0), 46875000000000000000⟩ ⟨(.copy 2 7), 5⟩) (.west 4 (.byPair ⟨(.copy 4 0), 21875000000000000000⟩ ⟨(.copy 2 7), 5⟩) .byGap))
theorem k15a43x0_test : examine false (root (.copy 0 7)) (root (.copy 4 3)) k15a43x0 = true := by rfl
theorem k15a43_ok (p : Plan) : Won p false (.copy 0 7) (.copy 4 3) := win p k15a43x0_test
#print axioms k15a43_ok
def k15a47x0 : Proof := (.west 2 (.byPair ⟨(.copy 4 0), 53125000000000000000⟩ ⟨(.copy 2 7), 5⟩) (.west 4 (.byPair ⟨(.copy 4 0), 28125000000000000000⟩ ⟨(.copy 2 7), 5⟩) .byGap))
theorem k15a47x0_test : examine false (root (.copy 0 7)) (root (.copy 4 7)) k15a47x0 = true := by rfl
theorem k15a47_ok (p : Plan) : Won p false (.copy 0 7) (.copy 4 7) := win p k15a47x0_test
#print axioms k15a47_ok
def k02a14x0 : Proof := (.west 50000000000000000000 (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 4), 17⟩) (.byPair ⟨(.copy 0 2), 84375000000000000000⟩ ⟨(.copy 0 4), 0⟩))
theorem k02a14x0_test : examine true (root (.main 2)) (root (.copy 0 6)) k02a14x0 = true := by rfl
theorem k02a14_ok (p : Plan) : Won p true (.main 2) (.copy 0 6) := win p k02a14x0_test
#print axioms k02a14_ok
def k02a22x0 : Proof := (.west 50000000000000000000 (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 2 0), 15625000000000000000⟩))
theorem k02a22x0_test : examine true (root (.main 2)) (root (.copy 1 6)) k02a22x0 = true := by rfl
theorem k02a22_ok (p : Plan) : Won p true (.main 2) (.copy 1 6) := win p k02a22x0_test
#print axioms k02a22_ok
def k02a30x0 : Proof := (.west 50000000000000000000 (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 2 4), 17⟩) (.byPair ⟨(.copy 2 2), 84375000000000000000⟩ ⟨(.copy 2 0), 18750000000000000000⟩))
theorem k02a30x0_test : examine true (root (.main 2)) (root (.copy 2 6)) k02a30x0 = true := by rfl
theorem k02a30_ok (p : Plan) : Won p true (.main 2) (.copy 2 6) := win p k02a30x0_test
#print axioms k02a30_ok
def k02a38x0 : Proof := (.west 50000000000000000000 (.byPair ⟨(.copy 4 3), 0⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 4 3), 0⟩ ⟨(.copy 4 0), 15625000000000000000⟩))
theorem k02a38x0_test : examine true (root (.main 2)) (root (.copy 3 6)) k02a38x0 = true := by rfl
theorem k02a38_ok (p : Plan) : Won p true (.main 2) (.copy 3 6) := win p k02a38x0_test
#print axioms k02a38_ok
def k03a11x0 : Proof := (.west 4 (.byPair ⟨(.main 2), 6250000000000000000⟩ ⟨(.main 2), 15625000000000000000⟩) (.byPair ⟨(.main 1), 31250000000000000000⟩ ⟨(.main 2), 6250000000000000000⟩))
theorem k03a11x0_test : examine true (root (.main 3)) (root (.copy 0 3)) k03a11x0 = true := by rfl
theorem k03a11_ok (p : Plan) : Won p true (.main 3) (.copy 0 3) := win p k03a11x0_test
#print axioms k03a11_ok
def k06a36x0 : Proof := (.west 4 .byGap (.byPair ⟨(.copy 1 7), 5⟩ ⟨(.copy 1 5), 45⟩))
theorem k06a36x0_test : examine true (root (.main 6)) (root (.copy 3 4)) k06a36x0 = true := by rfl
theorem k06a36_ok (p : Plan) : Won p true (.main 6) (.copy 3 4) := win p k06a36x0_test
#print axioms k06a36_ok
def k06a38x0 : Proof := (.west 4 .byGap (.byPair ⟨(.copy 1 7), 5⟩ ⟨(.copy 1 5), 43⟩))
theorem k06a38x0_test : examine true (root (.main 6)) (root (.copy 3 6)) k06a38x0 = true := by rfl
theorem k06a38_ok (p : Plan) : Won p true (.main 6) (.copy 3 6) := win p k06a38x0_test
#print axioms k06a38_ok
def k06a39x0 : Proof := (.west 4 .byGap (.byPair ⟨(.copy 1 7), 5⟩ ⟨(.copy 1 5), 37⟩))
theorem k06a39x0_test : examine true (root (.main 6)) (root (.copy 3 7)) k06a39x0 = true := by rfl
theorem k06a39_ok (p : Plan) : Won p true (.main 6) (.copy 3 7) := win p k06a39x0_test
#print axioms k06a39_ok
def k09a15x0 : Proof := (.east 2 (.byPair ⟨(.copy 1 0), 96875000000000000000⟩ ⟨(.copy 1 3), 93750000000000000000⟩) (.byPair ⟨(.copy 0 3), 1562500000000000000⟩ ⟨(.copy 0 2), 21875000000000000000⟩))
theorem k09a15x0_test : examine false (root (.copy 0 1)) (root (.copy 0 7)) k09a15x0 = true := by rfl
theorem k09a15_ok (p : Plan) : Won p false (.copy 0 1) (.copy 0 7) := win p k09a15x0_test
#print axioms k09a15_ok
def k10a22x0 : Proof := (.west 50000000000000000000 (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 2 0), 9375000000000000000⟩) (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 2 0), 100000000000000000000⟩))
theorem k10a22x0_test : examine false (root (.copy 0 2)) (root (.copy 1 6)) k10a22x0 = true := by rfl
theorem k10a22_ok (p : Plan) : Won p false (.copy 0 2) (.copy 1 6) := win p k10a22x0_test
#print axioms k10a22_ok
def k10a33x0 : Proof := (.west 50000000000000000000 (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 2 4), 12⟩) (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 2 4), 16⟩))
theorem k10a33x0_test : examine false (root (.copy 0 2)) (root (.copy 3 1)) k10a33x0 = true := by rfl
theorem k10a33_ok (p : Plan) : Won p false (.copy 0 2) (.copy 3 1) := win p k10a33x0_test
#print axioms k10a33_ok
def k10a34x0 : Proof := (.west 50000000000000000000 (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 2 4), 0⟩) (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 2 4), 2⟩))
theorem k10a34x0_test : examine false (root (.copy 0 2)) (root (.copy 3 2)) k10a34x0 = true := by rfl
theorem k10a34_ok (p : Plan) : Won p false (.copy 0 2) (.copy 3 2) := win p k10a34x0_test
#print axioms k10a34_ok
def k10a36x0 : Proof := (.west 50000000000000000000 (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 2 0), 99951171875000000000⟩) (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 2 6), 5⟩))
theorem k10a36x0_test : examine false (root (.copy 0 2)) (root (.copy 3 4)) k10a36x0 = true := by rfl
theorem k10a36_ok (p : Plan) : Won p false (.copy 0 2) (.copy 3 4) := win p k10a36x0_test
#print axioms k10a36_ok
def k10a37x0 : Proof := (.west 50000000000000000000 (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 2 4), 1⟩) (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 2 4), 2⟩))
theorem k10a37x0_test : examine false (root (.copy 0 2)) (root (.copy 3 5)) k10a37x0 = true := by rfl
theorem k10a37_ok (p : Plan) : Won p false (.copy 0 2) (.copy 3 5) := win p k10a37x0_test
#print axioms k10a37_ok
def k10a39x0 : Proof := (.west 50000000000000000000 (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 2 0), 99902343750000000000⟩) (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 2 0), 99902343750000000000⟩))
theorem k10a39x0_test : examine false (root (.copy 0 2)) (root (.copy 3 7)) k10a39x0 = true := by rfl
theorem k10a39_ok (p : Plan) : Won p false (.copy 0 2) (.copy 3 7) := win p k10a39x0_test
#print axioms k10a39_ok
def k10a41x0 : Proof := (.west 50000000000000000000 (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 2 4), 1⟩) (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 2 6), 1⟩))
theorem k10a41x0_test : examine false (root (.copy 0 2)) (root (.copy 4 1)) k10a41x0 = true := by rfl
theorem k10a41_ok (p : Plan) : Won p false (.copy 0 2) (.copy 4 1) := win p k10a41x0_test
#print axioms k10a41_ok
def k10a42x0 : Proof := (.west 50000000000000000000 (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 4 0), 9375000000000000000⟩) (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 4 0), 6250000000000000000⟩))
theorem k10a42x0_test : examine false (root (.copy 0 2)) (root (.copy 4 2)) k10a42x0 = true := by rfl
theorem k10a42_ok (p : Plan) : Won p false (.copy 0 2) (.copy 4 2) := win p k10a42x0_test
#print axioms k10a42_ok
def k10a43x0 : Proof := (.west 50000000000000000000 (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 4 0), 6250000000000000000⟩) (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 2 5), 0⟩))
theorem k10a43x0_test : examine false (root (.copy 0 2)) (root (.copy 4 3)) k10a43x0 = true := by rfl
theorem k10a43_ok (p : Plan) : Won p false (.copy 0 2) (.copy 4 3) := win p k10a43x0_test
#print axioms k10a43_ok
def k10a44x0 : Proof := (.west 50000000000000000000 (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 4 0), 9375000000000000000⟩) (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 4 0), 6250000000000000000⟩))
theorem k10a44x0_test : examine false (root (.copy 0 2)) (root (.copy 4 4)) k10a44x0 = true := by rfl
theorem k10a44_ok (p : Plan) : Won p false (.copy 0 2) (.copy 4 4) := win p k10a44x0_test
#print axioms k10a44_ok
def k10a45x0 : Proof := (.west 50000000000000000000 (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 4 0), 9375000000000000000⟩) (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 4 0), 6250000000000000000⟩))
theorem k10a45x0_test : examine false (root (.copy 0 2)) (root (.copy 4 5)) k10a45x0 = true := by rfl
theorem k10a45_ok (p : Plan) : Won p false (.copy 0 2) (.copy 4 5) := win p k10a45x0_test
#print axioms k10a45_ok
def k10a47x0 : Proof := (.west 50000000000000000000 (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 2 4), 0⟩) (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 2 0), 99951171875000000000⟩))
theorem k10a47x0_test : examine false (root (.copy 0 2)) (root (.copy 4 7)) k10a47x0 = true := by rfl
theorem k10a47_ok (p : Plan) : Won p false (.copy 0 2) (.copy 4 7) := win p k10a47x0_test
#print axioms k10a47_ok
def k11a27x0 : Proof := (.west 50000000000000000000 (.byPair ⟨(.copy 1 0), 99951171875000000000⟩ ⟨(.copy 1 3), 0⟩) (.byPair ⟨(.copy 1 0), 99902343750000000000⟩ ⟨(.copy 1 3), 0⟩))
theorem k11a27x0_test : examine false (root (.copy 0 3)) (root (.copy 2 3)) k11a27x0 = true := by rfl
theorem k11a27_ok (p : Plan) : Won p false (.copy 0 3) (.copy 2 3) := win p k11a27x0_test
#print axioms k11a27_ok
def k13a28x0 : Proof := (.west 4 (.byPair ⟨(.copy 1 3), 65625000000000000000⟩ ⟨(.copy 2 0), 6250000000000000000⟩) (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 100000000000000000000⟩))
theorem k13a28x0_test : examine false (root (.copy 0 5)) (root (.copy 2 4)) k13a28x0 = true := by rfl
theorem k13a28_ok (p : Plan) : Won p false (.copy 0 5) (.copy 2 4) := win p k13a28x0_test
#print axioms k13a28_ok
def k13a40x0 : Proof := (.west 4 (.byPair ⟨(.copy 1 3), 65625000000000000000⟩ ⟨(.copy 2 0), 6250000000000000000⟩) (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 100000000000000000000⟩))
theorem k13a40x0_test : examine false (root (.copy 0 5)) (root (.copy 4 0)) k13a40x0 = true := by rfl
theorem k13a40_ok (p : Plan) : Won p false (.copy 0 5) (.copy 4 0) := win p k13a40x0_test
#print axioms k13a40_ok
def k15a20x0 : Proof := (.west 2 (.byPair ⟨(.copy 2 0), 46875000000000000000⟩ ⟨(.copy 1 7), 0⟩) (.byPair ⟨(.copy 2 0), 25000000000000000000⟩ ⟨(.copy 1 7), 2⟩))
theorem k15a20x0_test : examine false (root (.copy 0 7)) (root (.copy 1 4)) k15a20x0 = true := by rfl
theorem k15a20_ok (p : Plan) : Won p false (.copy 0 7) (.copy 1 4) := win p k15a20x0_test
#print axioms k15a20_ok
def k15a29x0 : Proof := (.west 2 (.byPair ⟨(.copy 2 0), 99902343750000000000⟩ ⟨(.copy 2 7), 3⟩) (.byPair ⟨(.copy 2 0), 28125000000000000000⟩ ⟨(.copy 2 7), 5⟩))
theorem k15a29x0_test : examine false (root (.copy 0 7)) (root (.copy 2 5)) k15a29x0 = true := by rfl
theorem k15a29_ok (p : Plan) : Won p false (.copy 0 7) (.copy 2 5) := win p k15a29x0_test
#print axioms k15a29_ok
def k15a35x0 : Proof := (.west 2 (.byPair ⟨(.copy 2 0), 53125000000000000000⟩ ⟨(.copy 2 7), 3⟩) (.byPair ⟨(.copy 2 0), 28125000000000000000⟩ ⟨(.copy 2 7), 5⟩))
theorem k15a35x0_test : examine false (root (.copy 0 7)) (root (.copy 3 3)) k15a35x0 = true := by rfl
theorem k15a35_ok (p : Plan) : Won p false (.copy 0 7) (.copy 3 3) := win p k15a35x0_test
#print axioms k15a35_ok
def k15a41x0 : Proof := (.west 2 (.byPair ⟨(.copy 4 0), 46875000000000000000⟩ ⟨(.copy 4 3), 100000000000000000000⟩) (.byPair ⟨(.copy 4 0), 25000000000000000000⟩ ⟨(.copy 3 7), 2⟩))
theorem k15a41x0_test : examine false (root (.copy 0 7)) (root (.copy 4 1)) k15a41x0 = true := by rfl
theorem k15a41_ok (p : Plan) : Won p false (.copy 0 7) (.copy 4 1) := win p k15a41x0_test
#print axioms k15a41_ok
def k00a05x0 : Proof := .byGap
theorem k00a05x0_test : examine true (root (.main 0)) (root (.main 5)) k00a05x0 = true := by rfl
theorem k00a05_ok (p : Plan) : Won p true (.main 0) (.main 5) := win p k00a05x0_test
#print axioms k00a05_ok
def k03a09x0 : Proof := (.byPair ⟨(.main 1), 99609375000000000000⟩ ⟨(.main 2), 15625000000000000000⟩)
theorem k03a09x0_test : examine true (root (.main 3)) (root (.copy 0 1)) k03a09x0 = true := by rfl
theorem k03a09_ok (p : Plan) : Won p true (.main 3) (.copy 0 1) := win p k03a09x0_test
#print axioms k03a09_ok
def k03a10x0 : Proof := (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.main 2), 15625000000000000000⟩)
theorem k03a10x0_test : examine true (root (.main 3)) (root (.copy 0 2)) k03a10x0 = true := by rfl
theorem k03a10_ok (p : Plan) : Won p true (.main 3) (.copy 0 2) := win p k03a10x0_test
#print axioms k03a10_ok
def k03a12x0 : Proof := (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.main 2), 15625000000000000000⟩)
theorem k03a12x0_test : examine true (root (.main 3)) (root (.copy 0 4)) k03a12x0 = true := by rfl
theorem k03a12_ok (p : Plan) : Won p true (.main 3) (.copy 0 4) := win p k03a12x0_test
#print axioms k03a12_ok
def k03a13x0 : Proof := (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 0), 100000000000000000000⟩)
theorem k03a13x0_test : examine true (root (.main 3)) (root (.copy 0 5)) k03a13x0 = true := by rfl
theorem k03a13_ok (p : Plan) : Won p true (.main 3) (.copy 0 5) := win p k03a13x0_test
#print axioms k03a13_ok
def k03a14x0 : Proof := (.byPair ⟨(.copy 0 5), 14⟩ ⟨(.copy 0 2), 75000000000000000000⟩)
theorem k03a14x0_test : examine true (root (.main 3)) (root (.copy 0 6)) k03a14x0 = true := by rfl
theorem k03a14_ok (p : Plan) : Won p true (.main 3) (.copy 0 6) := win p k03a14x0_test
#print axioms k03a14_ok
def k03a15x0 : Proof := (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.main 2), 15625000000000000000⟩)
theorem k03a15x0_test : examine true (root (.main 3)) (root (.copy 0 7)) k03a15x0 = true := by rfl
theorem k03a15_ok (p : Plan) : Won p true (.main 3) (.copy 0 7) := win p k03a15x0_test
#print axioms k03a15_ok
def k03a17x0 : Proof := (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 2), 96875000000000000000⟩)
theorem k03a17x0_test : examine true (root (.main 3)) (root (.copy 1 1)) k03a17x0 = true := by rfl
theorem k03a17_ok (p : Plan) : Won p true (.main 3) (.copy 1 1) := win p k03a17x0_test
#print axioms k03a17_ok
def k03a18x0 : Proof := (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 1 3), 0⟩)
theorem k03a18x0_test : examine true (root (.main 3)) (root (.copy 1 2)) k03a18x0 = true := by rfl
theorem k03a18_ok (p : Plan) : Won p true (.main 3) (.copy 1 2) := win p k03a18x0_test
#print axioms k03a18_ok
def k03a19x0 : Proof := (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 0), 100000000000000000000⟩)
theorem k03a19x0_test : examine true (root (.main 3)) (root (.copy 1 3)) k03a19x0 = true := by rfl
theorem k03a19_ok (p : Plan) : Won p true (.main 3) (.copy 1 3) := win p k03a19x0_test
#print axioms k03a19_ok
def k03a20x0 : Proof := (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 1 3), 0⟩)
theorem k03a20x0_test : examine true (root (.main 3)) (root (.copy 1 4)) k03a20x0 = true := by rfl
theorem k03a20_ok (p : Plan) : Won p true (.main 3) (.copy 1 4) := win p k03a20x0_test
#print axioms k03a20_ok
def k03a21x0 : Proof := (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 1 3), 0⟩)
theorem k03a21x0_test : examine true (root (.main 3)) (root (.copy 1 5)) k03a21x0 = true := by rfl
theorem k03a21_ok (p : Plan) : Won p true (.main 3) (.copy 1 5) := win p k03a21x0_test
#print axioms k03a21_ok
def k03a22x0 : Proof := (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 0⟩)
theorem k03a22x0_test : examine true (root (.main 3)) (root (.copy 1 6)) k03a22x0 = true := by rfl
theorem k03a22_ok (p : Plan) : Won p true (.main 3) (.copy 1 6) := win p k03a22x0_test
#print axioms k03a22_ok
def k03a23x0 : Proof := (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 1 3), 0⟩)
theorem k03a23x0_test : examine true (root (.main 3)) (root (.copy 1 7)) k03a23x0 = true := by rfl
theorem k03a23_ok (p : Plan) : Won p true (.main 3) (.copy 1 7) := win p k03a23x0_test
#print axioms k03a23_ok
def k03a24x0 : Proof := (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.main 2), 15625000000000000000⟩)
theorem k03a24x0_test : examine true (root (.main 3)) (root (.copy 2 0)) k03a24x0 = true := by rfl
theorem k03a24_ok (p : Plan) : Won p true (.main 3) (.copy 2 0) := win p k03a24x0_test
#print axioms k03a24_ok
def k03a25x0 : Proof := (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 1 3), 0⟩)
theorem k03a25x0_test : examine true (root (.main 3)) (root (.copy 2 1)) k03a25x0 = true := by rfl
theorem k03a25_ok (p : Plan) : Won p true (.main 3) (.copy 2 1) := win p k03a25x0_test
#print axioms k03a25_ok
end DT.Tiles25
