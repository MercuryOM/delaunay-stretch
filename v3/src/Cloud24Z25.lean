import Test25
open DT.Layer20
namespace DT.Tiles25
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000
def k07a34x0 : Proof := (.byPair ⟨(.copy 1 4), 3⟩ ⟨(.copy 1 4), 4⟩)
theorem k07a34x0_test : examine true (root (.main 7)) (root (.copy 3 2)) k07a34x0 = true := by rfl
theorem k07a34_ok (p : Plan) : Won p true (.main 7) (.copy 3 2) := win p k07a34x0_test
#print axioms k07a34_ok
def k07a35x0 : Proof := (.byPair ⟨(.copy 2 3), 93750000000000000000⟩ ⟨(.copy 1 4), 6⟩)
theorem k07a35x0_test : examine true (root (.main 7)) (root (.copy 3 3)) k07a35x0 = true := by rfl
theorem k07a35_ok (p : Plan) : Won p true (.main 7) (.copy 3 3) := win p k07a35x0_test
#print axioms k07a35_ok
def k07a36x0 : Proof := (.byPair ⟨(.copy 1 4), 3⟩ ⟨(.copy 2 3), 99804687500000000000⟩)
theorem k07a36x0_test : examine true (root (.main 7)) (root (.copy 3 4)) k07a36x0 = true := by rfl
theorem k07a36_ok (p : Plan) : Won p true (.main 7) (.copy 3 4) := win p k07a36x0_test
#print axioms k07a36_ok
def k07a37x0 : Proof := (.byPair ⟨(.copy 1 4), 3⟩ ⟨(.copy 2 3), 99804687500000000000⟩)
theorem k07a37x0_test : examine true (root (.main 7)) (root (.copy 3 5)) k07a37x0 = true := by rfl
theorem k07a37_ok (p : Plan) : Won p true (.main 7) (.copy 3 5) := win p k07a37x0_test
#print axioms k07a37_ok
def k07a38x0 : Proof := (.byPair ⟨(.copy 1 4), 3⟩ ⟨(.copy 2 3), 99998474121093750000⟩)
theorem k07a38x0_test : examine true (root (.main 7)) (root (.copy 3 6)) k07a38x0 = true := by rfl
theorem k07a38_ok (p : Plan) : Won p true (.main 7) (.copy 3 6) := win p k07a38x0_test
#print axioms k07a38_ok
def k07a39x0 : Proof := (.byPair ⟨(.copy 3 0), 3125000000000000000⟩ ⟨(.copy 1 4), 4⟩)
theorem k07a39x0_test : examine true (root (.main 7)) (root (.copy 3 7)) k07a39x0 = true := by rfl
theorem k07a39_ok (p : Plan) : Won p true (.main 7) (.copy 3 7) := win p k07a39x0_test
#print axioms k07a39_ok
def k09a14x0 : Proof := (.byPair ⟨(.copy 0 3), 1562500000000000000⟩ ⟨(.copy 1 3), 0⟩)
theorem k09a14x0_test : examine false (root (.copy 0 1)) (root (.copy 0 6)) k09a14x0 = true := by rfl
theorem k09a14_ok (p : Plan) : Won p false (.copy 0 1) (.copy 0 6) := win p k09a14x0_test
#print axioms k09a14_ok
def k09a17x0 : Proof := (.byPair ⟨(.copy 0 3), 1562500000000000000⟩ ⟨(.copy 0 2), 98437500000000000000⟩)
theorem k09a17x0_test : examine false (root (.copy 0 1)) (root (.copy 1 1)) k09a17x0 = true := by rfl
theorem k09a17_ok (p : Plan) : Won p false (.copy 0 1) (.copy 1 1) := win p k09a17x0_test
#print axioms k09a17_ok
def k09a18x0 : Proof := (.byPair ⟨(.copy 0 3), 1562500000000000000⟩ ⟨(.copy 1 3), 0⟩)
theorem k09a18x0_test : examine false (root (.copy 0 1)) (root (.copy 1 2)) k09a18x0 = true := by rfl
theorem k09a18_ok (p : Plan) : Won p false (.copy 0 1) (.copy 1 2) := win p k09a18x0_test
#print axioms k09a18_ok
def k09a20x0 : Proof := (.byPair ⟨(.copy 0 3), 1562500000000000000⟩ ⟨(.copy 1 3), 0⟩)
theorem k09a20x0_test : examine false (root (.copy 0 1)) (root (.copy 1 4)) k09a20x0 = true := by rfl
theorem k09a20_ok (p : Plan) : Won p false (.copy 0 1) (.copy 1 4) := win p k09a20x0_test
#print axioms k09a20_ok
def k09a21x0 : Proof := (.byPair ⟨(.copy 1 0), 99975585937500000000⟩ ⟨(.copy 1 3), 0⟩)
theorem k09a21x0_test : examine false (root (.copy 0 1)) (root (.copy 1 5)) k09a21x0 = true := by rfl
theorem k09a21_ok (p : Plan) : Won p false (.copy 0 1) (.copy 1 5) := win p k09a21x0_test
#print axioms k09a21_ok
def k09a22x0 : Proof := (.byPair ⟨(.copy 1 4), 12⟩ ⟨(.copy 1 4), 15⟩)
theorem k09a22x0_test : examine false (root (.copy 0 1)) (root (.copy 1 6)) k09a22x0 = true := by rfl
theorem k09a22_ok (p : Plan) : Won p false (.copy 0 1) (.copy 1 6) := win p k09a22x0_test
#print axioms k09a22_ok
def k09a23x0 : Proof := (.byPair ⟨(.copy 0 3), 1562500000000000000⟩ ⟨(.copy 1 3), 0⟩)
theorem k09a23x0_test : examine false (root (.copy 0 1)) (root (.copy 1 7)) k09a23x0 = true := by rfl
theorem k09a23_ok (p : Plan) : Won p false (.copy 0 1) (.copy 1 7) := win p k09a23x0_test
#print axioms k09a23_ok
def k09a25x0 : Proof := (.byPair ⟨(.copy 1 2), 96875000000000000000⟩ ⟨(.copy 1 3), 0⟩)
theorem k09a25x0_test : examine false (root (.copy 0 1)) (root (.copy 2 1)) k09a25x0 = true := by rfl
theorem k09a25_ok (p : Plan) : Won p false (.copy 0 1) (.copy 2 1) := win p k09a25x0_test
#print axioms k09a25_ok
def k09a26x0 : Proof := (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 0⟩)
theorem k09a26x0_test : examine false (root (.copy 0 1)) (root (.copy 2 2)) k09a26x0 = true := by rfl
theorem k09a26_ok (p : Plan) : Won p false (.copy 0 1) (.copy 2 2) := win p k09a26x0_test
#print axioms k09a26_ok
def k09a27x0 : Proof := (.byPair ⟨(.copy 1 0), 99975585937500000000⟩ ⟨(.copy 1 3), 0⟩)
theorem k09a27x0_test : examine false (root (.copy 0 1)) (root (.copy 2 3)) k09a27x0 = true := by rfl
theorem k09a27_ok (p : Plan) : Won p false (.copy 0 1) (.copy 2 3) := win p k09a27x0_test
#print axioms k09a27_ok
def k09a28x0 : Proof := (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 0⟩)
theorem k09a28x0_test : examine false (root (.copy 0 1)) (root (.copy 2 4)) k09a28x0 = true := by rfl
theorem k09a28_ok (p : Plan) : Won p false (.copy 0 1) (.copy 2 4) := win p k09a28x0_test
#print axioms k09a28_ok
def k09a29x0 : Proof := (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 0⟩)
theorem k09a29x0_test : examine false (root (.copy 0 1)) (root (.copy 2 5)) k09a29x0 = true := by rfl
theorem k09a29_ok (p : Plan) : Won p false (.copy 0 1) (.copy 2 5) := win p k09a29x0_test
#print axioms k09a29_ok
def k09a30x0 : Proof := (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 3 3), 0⟩)
theorem k09a30x0_test : examine false (root (.copy 0 1)) (root (.copy 2 6)) k09a30x0 = true := by rfl
theorem k09a30_ok (p : Plan) : Won p false (.copy 0 1) (.copy 2 6) := win p k09a30x0_test
#print axioms k09a30_ok
def k09a31x0 : Proof := (.byPair ⟨(.copy 1 2), 390625000000000000⟩ ⟨(.copy 1 3), 0⟩)
theorem k09a31x0_test : examine false (root (.copy 0 1)) (root (.copy 2 7)) k09a31x0 = true := by rfl
theorem k09a31_ok (p : Plan) : Won p false (.copy 0 1) (.copy 2 7) := win p k09a31x0_test
#print axioms k09a31_ok
def k09a32x0 : Proof := (.byPair ⟨(.copy 0 3), 1562500000000000000⟩ ⟨(.copy 1 3), 0⟩)
theorem k09a32x0_test : examine false (root (.copy 0 1)) (root (.copy 3 0)) k09a32x0 = true := by rfl
theorem k09a32_ok (p : Plan) : Won p false (.copy 0 1) (.copy 3 0) := win p k09a32x0_test
#print axioms k09a32_ok
def k09a33x0 : Proof := (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 0⟩)
theorem k09a33x0_test : examine false (root (.copy 0 1)) (root (.copy 3 1)) k09a33x0 = true := by rfl
theorem k09a33_ok (p : Plan) : Won p false (.copy 0 1) (.copy 3 1) := win p k09a33x0_test
#print axioms k09a33_ok
def k09a34x0 : Proof := (.byPair ⟨(.copy 1 5), 34⟩ ⟨(.copy 1 3), 0⟩)
theorem k09a34x0_test : examine false (root (.copy 0 1)) (root (.copy 3 2)) k09a34x0 = true := by rfl
theorem k09a34_ok (p : Plan) : Won p false (.copy 0 1) (.copy 3 2) := win p k09a34x0_test
#print axioms k09a34_ok
def k09a35x0 : Proof := (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 0⟩)
theorem k09a35x0_test : examine false (root (.copy 0 1)) (root (.copy 3 3)) k09a35x0 = true := by rfl
theorem k09a35_ok (p : Plan) : Won p false (.copy 0 1) (.copy 3 3) := win p k09a35x0_test
#print axioms k09a35_ok
def k09a36x0 : Proof := (.byPair ⟨(.copy 1 2), 99218750000000000000⟩ ⟨(.copy 1 5), 45⟩)
theorem k09a36x0_test : examine false (root (.copy 0 1)) (root (.copy 3 4)) k09a36x0 = true := by rfl
theorem k09a36_ok (p : Plan) : Won p false (.copy 0 1) (.copy 3 4) := win p k09a36x0_test
#print axioms k09a36_ok
def k09a37x0 : Proof := (.byPair ⟨(.copy 1 2), 99609375000000000000⟩ ⟨(.copy 1 3), 0⟩)
theorem k09a37x0_test : examine false (root (.copy 0 1)) (root (.copy 3 5)) k09a37x0 = true := by rfl
theorem k09a37_ok (p : Plan) : Won p false (.copy 0 1) (.copy 3 5) := win p k09a37x0_test
#print axioms k09a37_ok
def k09a38x0 : Proof := (.byPair ⟨(.copy 1 5), 40⟩ ⟨(.copy 1 5), 43⟩)
theorem k09a38x0_test : examine false (root (.copy 0 1)) (root (.copy 3 6)) k09a38x0 = true := by rfl
theorem k09a38_ok (p : Plan) : Won p false (.copy 0 1) (.copy 3 6) := win p k09a38x0_test
#print axioms k09a38_ok
def k09a39x0 : Proof := (.byPair ⟨(.copy 1 5), 21⟩ ⟨(.copy 1 5), 37⟩)
theorem k09a39x0_test : examine false (root (.copy 0 1)) (root (.copy 3 7)) k09a39x0 = true := by rfl
theorem k09a39_ok (p : Plan) : Won p false (.copy 0 1) (.copy 3 7) := win p k09a39x0_test
#print axioms k09a39_ok
def k09a40x0 : Proof := (.byPair ⟨(.copy 1 2), 81250000000000000000⟩ ⟨(.copy 1 3), 0⟩)
theorem k09a40x0_test : examine false (root (.copy 0 1)) (root (.copy 4 0)) k09a40x0 = true := by rfl
theorem k09a40_ok (p : Plan) : Won p false (.copy 0 1) (.copy 4 0) := win p k09a40x0_test
#print axioms k09a40_ok
def k09a41x0 : Proof := (.byPair ⟨(.copy 2 3), 3051757812500000⟩ ⟨(.copy 1 3), 0⟩)
theorem k09a41x0_test : examine false (root (.copy 0 1)) (root (.copy 4 1)) k09a41x0 = true := by rfl
theorem k09a41_ok (p : Plan) : Won p false (.copy 0 1) (.copy 4 1) := win p k09a41x0_test
#print axioms k09a41_ok
def k09a42x0 : Proof := (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 3 3), 0⟩)
theorem k09a42x0_test : examine false (root (.copy 0 1)) (root (.copy 4 2)) k09a42x0 = true := by rfl
theorem k09a42_ok (p : Plan) : Won p false (.copy 0 1) (.copy 4 2) := win p k09a42x0_test
#print axioms k09a42_ok
def k09a43x0 : Proof := (.byPair ⟨(.copy 1 5), 37⟩ ⟨(.copy 1 3), 0⟩)
theorem k09a43x0_test : examine false (root (.copy 0 1)) (root (.copy 4 3)) k09a43x0 = true := by rfl
theorem k09a43_ok (p : Plan) : Won p false (.copy 0 1) (.copy 4 3) := win p k09a43x0_test
#print axioms k09a43_ok
def k09a44x0 : Proof := (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 3 3), 0⟩)
theorem k09a44x0_test : examine false (root (.copy 0 1)) (root (.copy 4 4)) k09a44x0 = true := by rfl
theorem k09a44_ok (p : Plan) : Won p false (.copy 0 1) (.copy 4 4) := win p k09a44x0_test
#print axioms k09a44_ok
def k09a45x0 : Proof := (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 3 3), 0⟩)
theorem k09a45x0_test : examine false (root (.copy 0 1)) (root (.copy 4 5)) k09a45x0 = true := by rfl
theorem k09a45_ok (p : Plan) : Won p false (.copy 0 1) (.copy 4 5) := win p k09a45x0_test
#print axioms k09a45_ok
def k09a46x0 : Proof := (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 4 2), 100000000000000000000⟩)
theorem k09a46x0_test : examine false (root (.copy 0 1)) (root (.copy 4 6)) k09a46x0 = true := by rfl
theorem k09a46_ok (p : Plan) : Won p false (.copy 0 1) (.copy 4 6) := win p k09a46x0_test
#print axioms k09a46_ok
def k09a47x0 : Proof := (.byPair ⟨(.copy 1 2), 99804687500000000000⟩ ⟨(.copy 3 3), 0⟩)
theorem k09a47x0_test : examine false (root (.copy 0 1)) (root (.copy 4 7)) k09a47x0 = true := by rfl
theorem k09a47_ok (p : Plan) : Won p false (.copy 0 1) (.copy 4 7) := win p k09a47x0_test
#print axioms k09a47_ok
def k10a30x0 : Proof := (.byPair ⟨(.copy 2 2), 78125000000000000000⟩ ⟨(.copy 2 0), 99902343750000000000⟩)
theorem k10a30x0_test : examine false (root (.copy 0 2)) (root (.copy 2 6)) k10a30x0 = true := by rfl
theorem k10a30_ok (p : Plan) : Won p false (.copy 0 2) (.copy 2 6) := win p k10a30x0_test
#print axioms k10a30_ok
def k10a38x0 : Proof := (.byPair ⟨(.copy 4 3), 0⟩ ⟨(.copy 4 0), 25000000000000000000⟩)
theorem k10a38x0_test : examine false (root (.copy 0 2)) (root (.copy 3 6)) k10a38x0 = true := by rfl
theorem k10a38_ok (p : Plan) : Won p false (.copy 0 2) (.copy 3 6) := win p k10a38x0_test
#print axioms k10a38_ok
def k10a46x0 : Proof := (.byPair ⟨(.copy 4 2), 78125000000000000000⟩ ⟨(.copy 4 0), 28125000000000000000⟩)
theorem k10a46x0_test : examine false (root (.copy 0 2)) (root (.copy 4 6)) k10a46x0 = true := by rfl
theorem k10a46_ok (p : Plan) : Won p false (.copy 0 2) (.copy 4 6) := win p k10a46x0_test
#print axioms k10a46_ok
def k11a14x0 : Proof := (.byPair ⟨(.copy 1 0), 100000000000000000000⟩ ⟨(.copy 1 3), 0⟩)
theorem k11a14x0_test : examine false (root (.copy 0 3)) (root (.copy 0 6)) k11a14x0 = true := by rfl
theorem k11a14_ok (p : Plan) : Won p false (.copy 0 3) (.copy 0 6) := win p k11a14x0_test
#print axioms k11a14_ok
def k11a21x0 : Proof := (.byPair ⟨(.copy 1 0), 99951171875000000000⟩ ⟨(.copy 1 3), 0⟩)
theorem k11a21x0_test : examine false (root (.copy 0 3)) (root (.copy 1 5)) k11a21x0 = true := by rfl
theorem k11a21_ok (p : Plan) : Won p false (.copy 0 3) (.copy 1 5) := win p k11a21x0_test
#print axioms k11a21_ok
def k11a22x0 : Proof := (.byPair ⟨(.copy 1 0), 99951171875000000000⟩ ⟨(.copy 1 2), 34375000000000000000⟩)
theorem k11a22x0_test : examine false (root (.copy 0 3)) (root (.copy 1 6)) k11a22x0 = true := by rfl
theorem k11a22_ok (p : Plan) : Won p false (.copy 0 3) (.copy 1 6) := win p k11a22x0_test
#print axioms k11a22_ok
def k11a25x0 : Proof := (.byPair ⟨(.copy 1 4), 11⟩ ⟨(.copy 1 3), 0⟩)
theorem k11a25x0_test : examine false (root (.copy 0 3)) (root (.copy 2 1)) k11a25x0 = true := by rfl
theorem k11a25_ok (p : Plan) : Won p false (.copy 0 3) (.copy 2 1) := win p k11a25x0_test
#print axioms k11a25_ok
def k11a26x0 : Proof := (.byPair ⟨(.copy 1 4), 0⟩ ⟨(.copy 1 3), 0⟩)
theorem k11a26x0_test : examine false (root (.copy 0 3)) (root (.copy 2 2)) k11a26x0 = true := by rfl
theorem k11a26_ok (p : Plan) : Won p false (.copy 0 3) (.copy 2 2) := win p k11a26x0_test
#print axioms k11a26_ok
def k11a28x0 : Proof := (.byPair ⟨(.copy 3 0), 6250000000000000000⟩ ⟨(.copy 1 3), 0⟩)
theorem k11a28x0_test : examine false (root (.copy 0 3)) (root (.copy 2 4)) k11a28x0 = true := by rfl
theorem k11a28_ok (p : Plan) : Won p false (.copy 0 3) (.copy 2 4) := win p k11a28x0_test
#print axioms k11a28_ok
def k11a29x0 : Proof := (.byPair ⟨(.copy 3 0), 6250000000000000000⟩ ⟨(.copy 1 3), 0⟩)
theorem k11a29x0_test : examine false (root (.copy 0 3)) (root (.copy 2 5)) k11a29x0 = true := by rfl
theorem k11a29_ok (p : Plan) : Won p false (.copy 0 3) (.copy 2 5) := win p k11a29x0_test
#print axioms k11a29_ok
def k11a30x0 : Proof := (.byPair ⟨(.copy 1 4), 0⟩ ⟨(.copy 3 3), 0⟩)
theorem k11a30x0_test : examine false (root (.copy 0 3)) (root (.copy 2 6)) k11a30x0 = true := by rfl
theorem k11a30_ok (p : Plan) : Won p false (.copy 0 3) (.copy 2 6) := win p k11a30x0_test
#print axioms k11a30_ok
def k11a31x0 : Proof := (.byPair ⟨(.copy 1 0), 99902343750000000000⟩ ⟨(.copy 1 3), 0⟩)
theorem k11a31x0_test : examine false (root (.copy 0 3)) (root (.copy 2 7)) k11a31x0 = true := by rfl
theorem k11a31_ok (p : Plan) : Won p false (.copy 0 3) (.copy 2 7) := win p k11a31x0_test
#print axioms k11a31_ok
def k11a33x0 : Proof := (.byPair ⟨(.copy 3 0), 6250000000000000000⟩ ⟨(.copy 1 3), 0⟩)
theorem k11a33x0_test : examine false (root (.copy 0 3)) (root (.copy 3 1)) k11a33x0 = true := by rfl
theorem k11a33_ok (p : Plan) : Won p false (.copy 0 3) (.copy 3 1) := win p k11a33x0_test
#print axioms k11a33_ok
def k11a34x0 : Proof := (.byPair ⟨(.copy 1 4), 0⟩ ⟨(.copy 1 3), 0⟩)
theorem k11a34x0_test : examine false (root (.copy 0 3)) (root (.copy 3 2)) k11a34x0 = true := by rfl
theorem k11a34_ok (p : Plan) : Won p false (.copy 0 3) (.copy 3 2) := win p k11a34x0_test
#print axioms k11a34_ok
def k11a35x0 : Proof := (.byPair ⟨(.copy 1 4), 0⟩ ⟨(.copy 1 3), 0⟩)
theorem k11a35x0_test : examine false (root (.copy 0 3)) (root (.copy 3 3)) k11a35x0 = true := by rfl
theorem k11a35_ok (p : Plan) : Won p false (.copy 0 3) (.copy 3 3) := win p k11a35x0_test
#print axioms k11a35_ok
def k11a36x0 : Proof := (.byPair ⟨(.copy 1 4), 0⟩ ⟨(.copy 1 3), 0⟩)
theorem k11a36x0_test : examine false (root (.copy 0 3)) (root (.copy 3 4)) k11a36x0 = true := by rfl
theorem k11a36_ok (p : Plan) : Won p false (.copy 0 3) (.copy 3 4) := win p k11a36x0_test
#print axioms k11a36_ok
def k11a37x0 : Proof := (.byPair ⟨(.copy 1 4), 0⟩ ⟨(.copy 1 3), 0⟩)
theorem k11a37x0_test : examine false (root (.copy 0 3)) (root (.copy 3 5)) k11a37x0 = true := by rfl
theorem k11a37_ok (p : Plan) : Won p false (.copy 0 3) (.copy 3 5) := win p k11a37x0_test
#print axioms k11a37_ok
def k11a38x0 : Proof := (.byPair ⟨(.copy 1 4), 0⟩ ⟨(.copy 3 2), 34375000000000000000⟩)
theorem k11a38x0_test : examine false (root (.copy 0 3)) (root (.copy 3 6)) k11a38x0 = true := by rfl
theorem k11a38_ok (p : Plan) : Won p false (.copy 0 3) (.copy 3 6) := win p k11a38x0_test
#print axioms k11a38_ok
def k11a39x0 : Proof := (.byPair ⟨(.copy 3 0), 12500000000000000000⟩ ⟨(.copy 1 3), 0⟩)
theorem k11a39x0_test : examine false (root (.copy 0 3)) (root (.copy 3 7)) k11a39x0 = true := by rfl
theorem k11a39_ok (p : Plan) : Won p false (.copy 0 3) (.copy 3 7) := win p k11a39x0_test
#print axioms k11a39_ok
def k11a40x0 : Proof := (.byPair ⟨(.copy 3 0), 12500000000000000000⟩ ⟨(.copy 1 3), 0⟩)
theorem k11a40x0_test : examine false (root (.copy 0 3)) (root (.copy 4 0)) k11a40x0 = true := by rfl
theorem k11a40_ok (p : Plan) : Won p false (.copy 0 3) (.copy 4 0) := win p k11a40x0_test
#print axioms k11a40_ok
def k11a41x0 : Proof := (.byPair ⟨(.copy 1 4), 0⟩ ⟨(.copy 1 3), 0⟩)
theorem k11a41x0_test : examine false (root (.copy 0 3)) (root (.copy 4 1)) k11a41x0 = true := by rfl
theorem k11a41_ok (p : Plan) : Won p false (.copy 0 3) (.copy 4 1) := win p k11a41x0_test
#print axioms k11a41_ok
def k11a42x0 : Proof := (.byPair ⟨(.copy 1 4), 0⟩ ⟨(.copy 3 3), 0⟩)
theorem k11a42x0_test : examine false (root (.copy 0 3)) (root (.copy 4 2)) k11a42x0 = true := by rfl
theorem k11a42_ok (p : Plan) : Won p false (.copy 0 3) (.copy 4 2) := win p k11a42x0_test
#print axioms k11a42_ok
def k11a43x0 : Proof := (.byPair ⟨(.copy 1 4), 0⟩ ⟨(.copy 1 3), 0⟩)
theorem k11a43x0_test : examine false (root (.copy 0 3)) (root (.copy 4 3)) k11a43x0 = true := by rfl
theorem k11a43_ok (p : Plan) : Won p false (.copy 0 3) (.copy 4 3) := win p k11a43x0_test
#print axioms k11a43_ok
def k11a44x0 : Proof := (.byPair ⟨(.copy 1 4), 0⟩ ⟨(.copy 3 3), 0⟩)
theorem k11a44x0_test : examine false (root (.copy 0 3)) (root (.copy 4 4)) k11a44x0 = true := by rfl
theorem k11a44_ok (p : Plan) : Won p false (.copy 0 3) (.copy 4 4) := win p k11a44x0_test
#print axioms k11a44_ok
def k11a45x0 : Proof := (.byPair ⟨(.copy 1 4), 0⟩ ⟨(.copy 3 3), 0⟩)
theorem k11a45x0_test : examine false (root (.copy 0 3)) (root (.copy 4 5)) k11a45x0 = true := by rfl
theorem k11a45_ok (p : Plan) : Won p false (.copy 0 3) (.copy 4 5) := win p k11a45x0_test
#print axioms k11a45_ok
def k11a46x0 : Proof := (.byPair ⟨(.copy 1 4), 0⟩ ⟨(.copy 4 2), 100000000000000000000⟩)
theorem k11a46x0_test : examine false (root (.copy 0 3)) (root (.copy 4 6)) k11a46x0 = true := by rfl
theorem k11a46_ok (p : Plan) : Won p false (.copy 0 3) (.copy 4 6) := win p k11a46x0_test
#print axioms k11a46_ok
def k11a47x0 : Proof := (.byPair ⟨(.copy 1 4), 0⟩ ⟨(.copy 3 3), 0⟩)
theorem k11a47x0_test : examine false (root (.copy 0 3)) (root (.copy 4 7)) k11a47x0 = true := by rfl
theorem k11a47_ok (p : Plan) : Won p false (.copy 0 3) (.copy 4 7) := win p k11a47x0_test
#print axioms k11a47_ok
def k12a14x0 : Proof := (.byPair ⟨(.copy 0 5), 4⟩ ⟨(.copy 0 7), 4⟩)
theorem k12a14x0_test : examine false (root (.copy 0 4)) (root (.copy 0 6)) k12a14x0 = true := by rfl
theorem k12a14_ok (p : Plan) : Won p false (.copy 0 4) (.copy 0 6) := win p k12a14x0_test
#print axioms k12a14_ok
def k12a17x0 : Proof := (.byPair ⟨(.copy 0 2), 99609375000000000000⟩ ⟨(.copy 0 5), 31⟩)
theorem k12a17x0_test : examine false (root (.copy 0 4)) (root (.copy 1 1)) k12a17x0 = true := by rfl
theorem k12a17_ok (p : Plan) : Won p false (.copy 0 4) (.copy 1 1) := win p k12a17x0_test
#print axioms k12a17_ok
def k12a18x0 : Proof := (.byPair ⟨(.copy 1 3), 25000000000000000000⟩ ⟨(.copy 2 0), 9375000000000000000⟩)
theorem k12a18x0_test : examine false (root (.copy 0 4)) (root (.copy 1 2)) k12a18x0 = true := by rfl
theorem k12a18_ok (p : Plan) : Won p false (.copy 0 4) (.copy 1 2) := win p k12a18x0_test
#print axioms k12a18_ok
def k12a20x0 : Proof := (.byPair ⟨(.copy 1 3), 28125000000000000000⟩ ⟨(.copy 2 0), 9375000000000000000⟩)
theorem k12a20x0_test : examine false (root (.copy 0 4)) (root (.copy 1 4)) k12a20x0 = true := by rfl
theorem k12a20_ok (p : Plan) : Won p false (.copy 0 4) (.copy 1 4) := win p k12a20x0_test
#print axioms k12a20_ok
def k12a21x0 : Proof := (.byPair ⟨(.copy 1 3), 31250000000000000000⟩ ⟨(.copy 2 0), 9375000000000000000⟩)
theorem k12a21x0_test : examine false (root (.copy 0 4)) (root (.copy 1 5)) k12a21x0 = true := by rfl
theorem k12a21_ok (p : Plan) : Won p false (.copy 0 4) (.copy 1 5) := win p k12a21x0_test
#print axioms k12a21_ok
def k12a22x0 : Proof := (.byPair ⟨(.copy 1 3), 34375000000000000000⟩ ⟨(.copy 2 0), 9375000000000000000⟩)
theorem k12a22x0_test : examine false (root (.copy 0 4)) (root (.copy 1 6)) k12a22x0 = true := by rfl
theorem k12a22_ok (p : Plan) : Won p false (.copy 0 4) (.copy 1 6) := win p k12a22x0_test
#print axioms k12a22_ok
def k12a23x0 : Proof := (.byPair ⟨(.copy 1 3), 28125000000000000000⟩ ⟨(.copy 2 0), 25000000000000000000⟩)
theorem k12a23x0_test : examine false (root (.copy 0 4)) (root (.copy 1 7)) k12a23x0 = true := by rfl
theorem k12a23_ok (p : Plan) : Won p false (.copy 0 4) (.copy 1 7) := win p k12a23x0_test
#print axioms k12a23_ok
def k12a25x0 : Proof := (.byPair ⟨(.copy 1 3), 31250000000000000000⟩ ⟨(.copy 2 0), 9375000000000000000⟩)
theorem k12a25x0_test : examine false (root (.copy 0 4)) (root (.copy 2 1)) k12a25x0 = true := by rfl
theorem k12a25_ok (p : Plan) : Won p false (.copy 0 4) (.copy 2 1) := win p k12a25x0_test
#print axioms k12a25_ok
def k12a26x0 : Proof := (.byPair ⟨(.copy 1 3), 40625000000000000000⟩ ⟨(.copy 2 0), 12500000000000000000⟩)
theorem k12a26x0_test : examine false (root (.copy 0 4)) (root (.copy 2 2)) k12a26x0 = true := by rfl
theorem k12a26_ok (p : Plan) : Won p false (.copy 0 4) (.copy 2 2) := win p k12a26x0_test
#print axioms k12a26_ok
def k12a27x0 : Proof := (.byPair ⟨(.copy 1 3), 31250000000000000000⟩ ⟨(.copy 2 0), 9375000000000000000⟩)
theorem k12a27x0_test : examine false (root (.copy 0 4)) (root (.copy 2 3)) k12a27x0 = true := by rfl
theorem k12a27_ok (p : Plan) : Won p false (.copy 0 4) (.copy 2 3) := win p k12a27x0_test
#print axioms k12a27_ok
def k12a28x0 : Proof := (.byPair ⟨(.copy 1 3), 40625000000000000000⟩ ⟨(.copy 2 0), 12500000000000000000⟩)
theorem k12a28x0_test : examine false (root (.copy 0 4)) (root (.copy 2 4)) k12a28x0 = true := by rfl
theorem k12a28_ok (p : Plan) : Won p false (.copy 0 4) (.copy 2 4) := win p k12a28x0_test
#print axioms k12a28_ok
def k12a29x0 : Proof := (.byPair ⟨(.copy 1 3), 40625000000000000000⟩ ⟨(.copy 2 0), 12500000000000000000⟩)
theorem k12a29x0_test : examine false (root (.copy 0 4)) (root (.copy 2 5)) k12a29x0 = true := by rfl
theorem k12a29_ok (p : Plan) : Won p false (.copy 0 4) (.copy 2 5) := win p k12a29x0_test
#print axioms k12a29_ok
def k12a30x0 : Proof := (.byPair ⟨(.copy 2 4), 8⟩ ⟨(.copy 2 0), 99951171875000000000⟩)
theorem k12a30x0_test : examine false (root (.copy 0 4)) (root (.copy 2 6)) k12a30x0 = true := by rfl
theorem k12a30_ok (p : Plan) : Won p false (.copy 0 4) (.copy 2 6) := win p k12a30x0_test
#print axioms k12a30_ok
def k12a31x0 : Proof := (.byPair ⟨(.copy 1 3), 40625000000000000000⟩ ⟨(.copy 2 0), 12500000000000000000⟩)
theorem k12a31x0_test : examine false (root (.copy 0 4)) (root (.copy 2 7)) k12a31x0 = true := by rfl
theorem k12a31_ok (p : Plan) : Won p false (.copy 0 4) (.copy 2 7) := win p k12a31x0_test
#print axioms k12a31_ok
def k12a32x0 : Proof := (.byPair ⟨(.copy 1 3), 31250000000000000000⟩ ⟨(.copy 2 0), 12500000000000000000⟩)
theorem k12a32x0_test : examine false (root (.copy 0 4)) (root (.copy 3 0)) k12a32x0 = true := by rfl
theorem k12a32_ok (p : Plan) : Won p false (.copy 0 4) (.copy 3 0) := win p k12a32x0_test
#print axioms k12a32_ok
def k12a33x0 : Proof := (.byPair ⟨(.copy 1 3), 40625000000000000000⟩ ⟨(.copy 2 4), 11⟩)
theorem k12a33x0_test : examine false (root (.copy 0 4)) (root (.copy 3 1)) k12a33x0 = true := by rfl
theorem k12a33_ok (p : Plan) : Won p false (.copy 0 4) (.copy 3 1) := win p k12a33x0_test
#print axioms k12a33_ok
def k12a34x0 : Proof := (.byPair ⟨(.copy 2 2), 90625000000000000000⟩ ⟨(.copy 2 4), 0⟩)
theorem k12a34x0_test : examine false (root (.copy 0 4)) (root (.copy 3 2)) k12a34x0 = true := by rfl
theorem k12a34_ok (p : Plan) : Won p false (.copy 0 4) (.copy 3 2) := win p k12a34x0_test
#print axioms k12a34_ok
def k12a35x0 : Proof := (.byPair ⟨(.copy 1 3), 40625000000000000000⟩ ⟨(.copy 2 0), 12500000000000000000⟩)
theorem k12a35x0_test : examine false (root (.copy 0 4)) (root (.copy 3 3)) k12a35x0 = true := by rfl
theorem k12a35_ok (p : Plan) : Won p false (.copy 0 4) (.copy 3 3) := win p k12a35x0_test
#print axioms k12a35_ok
def k12a36x0 : Proof := (.byPair ⟨(.copy 2 2), 71875000000000000000⟩ ⟨(.copy 4 0), 6250000000000000000⟩)
theorem k12a36x0_test : examine false (root (.copy 0 4)) (root (.copy 3 4)) k12a36x0 = true := by rfl
theorem k12a36_ok (p : Plan) : Won p false (.copy 0 4) (.copy 3 4) := win p k12a36x0_test
#print axioms k12a36_ok
def k12a37x0 : Proof := (.byPair ⟨(.copy 2 2), 46875000000000000000⟩ ⟨(.copy 2 4), 0⟩)
theorem k12a37x0_test : examine false (root (.copy 0 4)) (root (.copy 3 5)) k12a37x0 = true := by rfl
theorem k12a37_ok (p : Plan) : Won p false (.copy 0 4) (.copy 3 5) := win p k12a37x0_test
#print axioms k12a37_ok
def k12a38x0 : Proof := (.byPair ⟨(.copy 2 2), 31250000000000000000⟩ ⟨(.copy 2 4), 0⟩)
theorem k12a38x0_test : examine false (root (.copy 0 4)) (root (.copy 3 6)) k12a38x0 = true := by rfl
theorem k12a38_ok (p : Plan) : Won p false (.copy 0 4) (.copy 3 6) := win p k12a38x0_test
#print axioms k12a38_ok
def k12a39x0 : Proof := (.byPair ⟨(.copy 2 2), 62500000000000000000⟩ ⟨(.copy 2 0), 99902343750000000000⟩)
theorem k12a39x0_test : examine false (root (.copy 0 4)) (root (.copy 3 7)) k12a39x0 = true := by rfl
theorem k12a39_ok (p : Plan) : Won p false (.copy 0 4) (.copy 3 7) := win p k12a39x0_test
#print axioms k12a39_ok
end DT.Tiles25
