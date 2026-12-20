import Test25
open DT.Layer20
namespace DT.Tiles25
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000
def k03a26x0 : Proof := (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 1 3), 0⟩)
theorem k03a26x0_test : examine true (root (.main 3)) (root (.copy 2 2)) k03a26x0 = true := by rfl
theorem k03a26_ok (p : Plan) : Won p true (.main 3) (.copy 2 2) := win p k03a26x0_test
#print axioms k03a26_ok
def k03a27x0 : Proof := (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 1 3), 0⟩)
theorem k03a27x0_test : examine true (root (.main 3)) (root (.copy 2 3)) k03a27x0 = true := by rfl
theorem k03a27_ok (p : Plan) : Won p true (.main 3) (.copy 2 3) := win p k03a27x0_test
#print axioms k03a27_ok
def k03a28x0 : Proof := (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 1 3), 0⟩)
theorem k03a28x0_test : examine true (root (.main 3)) (root (.copy 2 4)) k03a28x0 = true := by rfl
theorem k03a28_ok (p : Plan) : Won p true (.main 3) (.copy 2 4) := win p k03a28x0_test
#print axioms k03a28_ok
def k03a29x0 : Proof := (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 1 3), 0⟩)
theorem k03a29x0_test : examine true (root (.main 3)) (root (.copy 2 5)) k03a29x0 = true := by rfl
theorem k03a29_ok (p : Plan) : Won p true (.main 3) (.copy 2 5) := win p k03a29x0_test
#print axioms k03a29_ok
def k03a30x0 : Proof := (.byPair ⟨(.copy 2 5), 14⟩ ⟨(.copy 2 2), 75000000000000000000⟩)
theorem k03a30x0_test : examine true (root (.main 3)) (root (.copy 2 6)) k03a30x0 = true := by rfl
theorem k03a30_ok (p : Plan) : Won p true (.main 3) (.copy 2 6) := win p k03a30x0_test
#print axioms k03a30_ok
def k03a31x0 : Proof := (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 1 3), 0⟩)
theorem k03a31x0_test : examine true (root (.main 3)) (root (.copy 2 7)) k03a31x0 = true := by rfl
theorem k03a31_ok (p : Plan) : Won p true (.main 3) (.copy 2 7) := win p k03a31x0_test
#print axioms k03a31_ok
def k03a32x0 : Proof := (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 1 3), 0⟩)
theorem k03a32x0_test : examine true (root (.main 3)) (root (.copy 3 0)) k03a32x0 = true := by rfl
theorem k03a32_ok (p : Plan) : Won p true (.main 3) (.copy 3 0) := win p k03a32x0_test
#print axioms k03a32_ok
def k03a33x0 : Proof := (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 1 3), 0⟩)
theorem k03a33x0_test : examine true (root (.main 3)) (root (.copy 3 1)) k03a33x0 = true := by rfl
theorem k03a33_ok (p : Plan) : Won p true (.main 3) (.copy 3 1) := win p k03a33x0_test
#print axioms k03a33_ok
def k03a34x0 : Proof := (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 0⟩)
theorem k03a34x0_test : examine true (root (.main 3)) (root (.copy 3 2)) k03a34x0 = true := by rfl
theorem k03a34_ok (p : Plan) : Won p true (.main 3) (.copy 3 2) := win p k03a34x0_test
#print axioms k03a34_ok
def k03a35x0 : Proof := (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 1 3), 0⟩)
theorem k03a35x0_test : examine true (root (.main 3)) (root (.copy 3 3)) k03a35x0 = true := by rfl
theorem k03a35_ok (p : Plan) : Won p true (.main 3) (.copy 3 3) := win p k03a35x0_test
#print axioms k03a35_ok
def k03a36x0 : Proof := (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 0⟩)
theorem k03a36x0_test : examine true (root (.main 3)) (root (.copy 3 4)) k03a36x0 = true := by rfl
theorem k03a36_ok (p : Plan) : Won p true (.main 3) (.copy 3 4) := win p k03a36x0_test
#print axioms k03a36_ok
def k03a37x0 : Proof := (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 0⟩)
theorem k03a37x0_test : examine true (root (.main 3)) (root (.copy 3 5)) k03a37x0 = true := by rfl
theorem k03a37_ok (p : Plan) : Won p true (.main 3) (.copy 3 5) := win p k03a37x0_test
#print axioms k03a37_ok
def k03a38x0 : Proof := (.byPair ⟨(.copy 4 3), 0⟩ ⟨(.copy 1 3), 0⟩)
theorem k03a38x0_test : examine true (root (.main 3)) (root (.copy 3 6)) k03a38x0 = true := by rfl
theorem k03a38_ok (p : Plan) : Won p true (.main 3) (.copy 3 6) := win p k03a38x0_test
#print axioms k03a38_ok
def k03a39x0 : Proof := (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 1 3), 0⟩)
theorem k03a39x0_test : examine true (root (.main 3)) (root (.copy 3 7)) k03a39x0 = true := by rfl
theorem k03a39_ok (p : Plan) : Won p true (.main 3) (.copy 3 7) := win p k03a39x0_test
#print axioms k03a39_ok
def k04a05x0 : Proof := .byGap
theorem k04a05x0_test : examine true (root (.main 4)) (root (.main 5)) k04a05x0 = true := by rfl
theorem k04a05_ok (p : Plan) : Won p true (.main 4) (.main 5) := win p k04a05x0_test
#print axioms k04a05_ok
def k04a07x0 : Proof := (.byPair ⟨(.main 6), 19⟩ ⟨(.main 6), 23⟩)
theorem k04a07x0_test : examine true (root (.main 4)) (root (.main 7)) k04a07x0 = true := by rfl
theorem k04a07_ok (p : Plan) : Won p true (.main 4) (.main 7) := win p k04a07x0_test
#print axioms k04a07_ok
def k04a09x0 : Proof := (.byPair ⟨(.main 6), 45⟩ ⟨(.main 1), 99609375000000000000⟩)
theorem k04a09x0_test : examine true (root (.main 4)) (root (.copy 0 1)) k04a09x0 = true := by rfl
theorem k04a09_ok (p : Plan) : Won p true (.main 4) (.copy 0 1) := win p k04a09x0_test
#print axioms k04a09_ok
def k04a10x0 : Proof := (.byPair ⟨(.copy 1 0), 28125000000000000000⟩ ⟨(.copy 0 3), 59375000000000000000⟩)
theorem k04a10x0_test : examine true (root (.main 4)) (root (.copy 0 2)) k04a10x0 = true := by rfl
theorem k04a10_ok (p : Plan) : Won p true (.main 4) (.copy 0 2) := win p k04a10x0_test
#print axioms k04a10_ok
def k04a12x0 : Proof := (.byPair ⟨(.copy 1 0), 25000000000000000000⟩ ⟨(.copy 0 3), 65625000000000000000⟩)
theorem k04a12x0_test : examine true (root (.main 4)) (root (.copy 0 4)) k04a12x0 = true := by rfl
theorem k04a12_ok (p : Plan) : Won p true (.main 4) (.copy 0 4) := win p k04a12x0_test
#print axioms k04a12_ok
def k04a13x0 : Proof := (.byPair ⟨(.copy 1 0), 25000000000000000000⟩ ⟨(.copy 0 3), 71875000000000000000⟩)
theorem k04a13x0_test : examine true (root (.main 4)) (root (.copy 0 5)) k04a13x0 = true := by rfl
theorem k04a13_ok (p : Plan) : Won p true (.main 4) (.copy 0 5) := win p k04a13x0_test
#print axioms k04a13_ok
def k04a14x0 : Proof := (.byPair ⟨(.copy 1 0), 25000000000000000000⟩ ⟨(.copy 0 3), 81250000000000000000⟩)
theorem k04a14x0_test : examine true (root (.main 4)) (root (.copy 0 6)) k04a14x0 = true := by rfl
theorem k04a14_ok (p : Plan) : Won p true (.main 4) (.copy 0 6) := win p k04a14x0_test
#print axioms k04a14_ok
def k04a15x0 : Proof := (.byPair ⟨(.main 6), 14⟩ ⟨(.main 6), 24⟩)
theorem k04a15x0_test : examine true (root (.main 4)) (root (.copy 0 7)) k04a15x0 = true := by rfl
theorem k04a15_ok (p : Plan) : Won p true (.main 4) (.copy 0 7) := win p k04a15x0_test
#print axioms k04a15_ok
def k04a17x0 : Proof := (.byPair ⟨(.copy 1 0), 25000000000000000000⟩ ⟨(.copy 0 3), 75000000000000000000⟩)
theorem k04a17x0_test : examine true (root (.main 4)) (root (.copy 1 1)) k04a17x0 = true := by rfl
theorem k04a17_ok (p : Plan) : Won p true (.main 4) (.copy 1 1) := win p k04a17x0_test
#print axioms k04a17_ok
def k04a18x0 : Proof := (.byPair ⟨(.copy 1 0), 28125000000000000000⟩ ⟨(.copy 0 3), 93750000000000000000⟩)
theorem k04a18x0_test : examine true (root (.main 4)) (root (.copy 1 2)) k04a18x0 = true := by rfl
theorem k04a18_ok (p : Plan) : Won p true (.main 4) (.copy 1 2) := win p k04a18x0_test
#print axioms k04a18_ok
def k04a19x0 : Proof := (.byPair ⟨(.copy 1 0), 25000000000000000000⟩ ⟨(.copy 0 3), 75000000000000000000⟩)
theorem k04a19x0_test : examine true (root (.main 4)) (root (.copy 1 3)) k04a19x0 = true := by rfl
theorem k04a19_ok (p : Plan) : Won p true (.main 4) (.copy 1 3) := win p k04a19x0_test
#print axioms k04a19_ok
def k04a20x0 : Proof := (.byPair ⟨(.copy 1 0), 28125000000000000000⟩ ⟨(.copy 0 3), 93750000000000000000⟩)
theorem k04a20x0_test : examine true (root (.main 4)) (root (.copy 1 4)) k04a20x0 = true := by rfl
theorem k04a20_ok (p : Plan) : Won p true (.main 4) (.copy 1 4) := win p k04a20x0_test
#print axioms k04a20_ok
def k04a21x0 : Proof := (.byPair ⟨(.copy 1 0), 28125000000000000000⟩ ⟨(.copy 0 3), 93750000000000000000⟩)
theorem k04a21x0_test : examine true (root (.main 4)) (root (.copy 1 5)) k04a21x0 = true := by rfl
theorem k04a21_ok (p : Plan) : Won p true (.main 4) (.copy 1 5) := win p k04a21x0_test
#print axioms k04a21_ok
def k04a22x0 : Proof := (.byPair ⟨(.copy 1 0), 28125000000000000000⟩ ⟨(.copy 1 0), 99975585937500000000⟩)
theorem k04a22x0_test : examine true (root (.main 4)) (root (.copy 1 6)) k04a22x0 = true := by rfl
theorem k04a22_ok (p : Plan) : Won p true (.main 4) (.copy 1 6) := win p k04a22x0_test
#print axioms k04a22_ok
def k04a23x0 : Proof := (.byPair ⟨(.copy 1 0), 31250000000000000000⟩ ⟨(.copy 0 3), 93750000000000000000⟩)
theorem k04a23x0_test : examine true (root (.main 4)) (root (.copy 1 7)) k04a23x0 = true := by rfl
theorem k04a23_ok (p : Plan) : Won p true (.main 4) (.copy 1 7) := win p k04a23x0_test
#print axioms k04a23_ok
def k04a24x0 : Proof := (.byPair ⟨(.main 6), 16⟩ ⟨(.copy 0 3), 71875000000000000000⟩)
theorem k04a24x0_test : examine true (root (.main 4)) (root (.copy 2 0)) k04a24x0 = true := by rfl
theorem k04a24_ok (p : Plan) : Won p true (.main 4) (.copy 2 0) := win p k04a24x0_test
#print axioms k04a24_ok
def k04a25x0 : Proof := (.byPair ⟨(.copy 1 4), 4⟩ ⟨(.copy 0 3), 93750000000000000000⟩)
theorem k04a25x0_test : examine true (root (.main 4)) (root (.copy 2 1)) k04a25x0 = true := by rfl
theorem k04a25_ok (p : Plan) : Won p true (.main 4) (.copy 2 1) := win p k04a25x0_test
#print axioms k04a25_ok
def k04a26x0 : Proof := (.byPair ⟨(.copy 1 0), 28125000000000000000⟩ ⟨(.copy 1 4), 8⟩)
theorem k04a26x0_test : examine true (root (.main 4)) (root (.copy 2 2)) k04a26x0 = true := by rfl
theorem k04a26_ok (p : Plan) : Won p true (.main 4) (.copy 2 2) := win p k04a26x0_test
#print axioms k04a26_ok
def k04a27x0 : Proof := (.byPair ⟨(.copy 1 0), 28125000000000000000⟩ ⟨(.copy 0 3), 93750000000000000000⟩)
theorem k04a27x0_test : examine true (root (.main 4)) (root (.copy 2 3)) k04a27x0 = true := by rfl
theorem k04a27_ok (p : Plan) : Won p true (.main 4) (.copy 2 3) := win p k04a27x0_test
#print axioms k04a27_ok
def k04a28x0 : Proof := (.byPair ⟨(.copy 3 0), 25000000000000000000⟩ ⟨(.copy 1 4), 7⟩)
theorem k04a28x0_test : examine true (root (.main 4)) (root (.copy 2 4)) k04a28x0 = true := by rfl
theorem k04a28_ok (p : Plan) : Won p true (.main 4) (.copy 2 4) := win p k04a28x0_test
#print axioms k04a28_ok
def k04a29x0 : Proof := (.byPair ⟨(.copy 3 0), 25000000000000000000⟩ ⟨(.copy 2 3), 68750000000000000000⟩)
theorem k04a29x0_test : examine true (root (.main 4)) (root (.copy 2 5)) k04a29x0 = true := by rfl
theorem k04a29_ok (p : Plan) : Won p true (.main 4) (.copy 2 5) := win p k04a29x0_test
#print axioms k04a29_ok
def k04a30x0 : Proof := (.byPair ⟨(.copy 3 0), 25000000000000000000⟩ ⟨(.copy 2 3), 78125000000000000000⟩)
theorem k04a30x0_test : examine true (root (.main 4)) (root (.copy 2 6)) k04a30x0 = true := by rfl
theorem k04a30_ok (p : Plan) : Won p true (.main 4) (.copy 2 6) := win p k04a30x0_test
#print axioms k04a30_ok
def k04a31x0 : Proof := (.byPair ⟨(.copy 1 0), 28125000000000000000⟩ ⟨(.copy 0 3), 93750000000000000000⟩)
theorem k04a31x0_test : examine true (root (.main 4)) (root (.copy 2 7)) k04a31x0 = true := by rfl
theorem k04a31_ok (p : Plan) : Won p true (.main 4) (.copy 2 7) := win p k04a31x0_test
#print axioms k04a31_ok
def k04a32x0 : Proof := (.byPair ⟨(.copy 1 0), 28125000000000000000⟩ ⟨(.copy 0 3), 93750000000000000000⟩)
theorem k04a32x0_test : examine true (root (.main 4)) (root (.copy 3 0)) k04a32x0 = true := by rfl
theorem k04a32_ok (p : Plan) : Won p true (.main 4) (.copy 3 0) := win p k04a32x0_test
#print axioms k04a32_ok
def k04a33x0 : Proof := (.byPair ⟨(.copy 3 0), 25000000000000000000⟩ ⟨(.copy 1 4), 6⟩)
theorem k04a33x0_test : examine true (root (.main 4)) (root (.copy 3 1)) k04a33x0 = true := by rfl
theorem k04a33_ok (p : Plan) : Won p true (.main 4) (.copy 3 1) := win p k04a33x0_test
#print axioms k04a33_ok
def k04a34x0 : Proof := (.byPair ⟨(.copy 3 0), 28125000000000000000⟩ ⟨(.copy 2 3), 93750000000000000000⟩)
theorem k04a34x0_test : examine true (root (.main 4)) (root (.copy 3 2)) k04a34x0 = true := by rfl
theorem k04a34_ok (p : Plan) : Won p true (.main 4) (.copy 3 2) := win p k04a34x0_test
#print axioms k04a34_ok
def k04a35x0 : Proof := (.byPair ⟨(.copy 3 0), 25000000000000000000⟩ ⟨(.copy 1 4), 7⟩)
theorem k04a35x0_test : examine true (root (.main 4)) (root (.copy 3 3)) k04a35x0 = true := by rfl
theorem k04a35_ok (p : Plan) : Won p true (.main 4) (.copy 3 3) := win p k04a35x0_test
#print axioms k04a35_ok
def k04a36x0 : Proof := (.byPair ⟨(.copy 3 0), 28125000000000000000⟩ ⟨(.copy 2 3), 93750000000000000000⟩)
theorem k04a36x0_test : examine true (root (.main 4)) (root (.copy 3 4)) k04a36x0 = true := by rfl
theorem k04a36_ok (p : Plan) : Won p true (.main 4) (.copy 3 4) := win p k04a36x0_test
#print axioms k04a36_ok
def k04a37x0 : Proof := (.byPair ⟨(.copy 3 0), 28125000000000000000⟩ ⟨(.copy 2 3), 93750000000000000000⟩)
theorem k04a37x0_test : examine true (root (.main 4)) (root (.copy 3 5)) k04a37x0 = true := by rfl
theorem k04a37_ok (p : Plan) : Won p true (.main 4) (.copy 3 5) := win p k04a37x0_test
#print axioms k04a37_ok
def k04a38x0 : Proof := (.byPair ⟨(.copy 3 0), 28125000000000000000⟩ ⟨(.copy 2 3), 93750000000000000000⟩)
theorem k04a38x0_test : examine true (root (.main 4)) (root (.copy 3 6)) k04a38x0 = true := by rfl
theorem k04a38_ok (p : Plan) : Won p true (.main 4) (.copy 3 6) := win p k04a38x0_test
#print axioms k04a38_ok
def k04a39x0 : Proof := (.byPair ⟨(.copy 1 7), 4⟩ ⟨(.copy 1 0), 99975585937500000000⟩)
theorem k04a39x0_test : examine true (root (.main 4)) (root (.copy 3 7)) k04a39x0 = true := by rfl
theorem k04a39_ok (p : Plan) : Won p true (.main 4) (.copy 3 7) := win p k04a39x0_test
#print axioms k04a39_ok
def k05a07x0 : Proof := (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 0), 100000000000000000000⟩)
theorem k05a07x0_test : examine true (root (.main 5)) (root (.main 7)) k05a07x0 = true := by rfl
theorem k05a07_ok (p : Plan) : Won p true (.main 5) (.main 7) := win p k05a07x0_test
#print axioms k05a07_ok
def k05a13x0 : Proof := (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 0), 99951171875000000000⟩)
theorem k05a13x0_test : examine true (root (.main 5)) (root (.copy 0 5)) k05a13x0 = true := by rfl
theorem k05a13_ok (p : Plan) : Won p true (.main 5) (.copy 0 5) := win p k05a13x0_test
#print axioms k05a13_ok
def k05a14x0 : Proof := (.byPair ⟨(.copy 0 4), 4⟩ ⟨(.copy 0 4), 2⟩)
theorem k05a14x0_test : examine true (root (.main 5)) (root (.copy 0 6)) k05a14x0 = true := by rfl
theorem k05a14_ok (p : Plan) : Won p true (.main 5) (.copy 0 6) := win p k05a14x0_test
#print axioms k05a14_ok
def k05a17x0 : Proof := (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 4), 15⟩)
theorem k05a17x0_test : examine true (root (.main 5)) (root (.copy 1 1)) k05a17x0 = true := by rfl
theorem k05a17_ok (p : Plan) : Won p true (.main 5) (.copy 1 1) := win p k05a17x0_test
#print axioms k05a17_ok
def k05a18x0 : Proof := (.byPair ⟨(.copy 0 4), 7⟩ ⟨(.copy 0 0), 99951171875000000000⟩)
theorem k05a18x0_test : examine true (root (.main 5)) (root (.copy 1 2)) k05a18x0 = true := by rfl
theorem k05a18_ok (p : Plan) : Won p true (.main 5) (.copy 1 2) := win p k05a18x0_test
#print axioms k05a18_ok
def k05a19x0 : Proof := (.byPair ⟨(.copy 0 3), 0⟩ ⟨(.copy 0 0), 99902343750000000000⟩)
theorem k05a19x0_test : examine true (root (.main 5)) (root (.copy 1 3)) k05a19x0 = true := by rfl
theorem k05a19_ok (p : Plan) : Won p true (.main 5) (.copy 1 3) := win p k05a19x0_test
#print axioms k05a19_ok
def k05a20x0 : Proof := (.byPair ⟨(.copy 0 4), 7⟩ ⟨(.copy 0 4), 2⟩)
theorem k05a20x0_test : examine true (root (.main 5)) (root (.copy 1 4)) k05a20x0 = true := by rfl
theorem k05a20_ok (p : Plan) : Won p true (.main 5) (.copy 1 4) := win p k05a20x0_test
#print axioms k05a20_ok
def k05a21x0 : Proof := (.byPair ⟨(.copy 1 3), 75000000000000000000⟩ ⟨(.copy 0 5), 0⟩)
theorem k05a21x0_test : examine true (root (.main 5)) (root (.copy 1 5)) k05a21x0 = true := by rfl
theorem k05a21_ok (p : Plan) : Won p true (.main 5) (.copy 1 5) := win p k05a21x0_test
#print axioms k05a21_ok
def k05a22x0 : Proof := (.byPair ⟨(.copy 0 4), 5⟩ ⟨(.copy 0 5), 0⟩)
theorem k05a22x0_test : examine true (root (.main 5)) (root (.copy 1 6)) k05a22x0 = true := by rfl
theorem k05a22_ok (p : Plan) : Won p true (.main 5) (.copy 1 6) := win p k05a22x0_test
#print axioms k05a22_ok
def k05a23x0 : Proof := (.byPair ⟨(.copy 0 4), 6⟩ ⟨(.copy 0 0), 99902343750000000000⟩)
theorem k05a23x0_test : examine true (root (.main 5)) (root (.copy 1 7)) k05a23x0 = true := by rfl
theorem k05a23_ok (p : Plan) : Won p true (.main 5) (.copy 1 7) := win p k05a23x0_test
#print axioms k05a23_ok
def k05a25x0 : Proof := (.byPair ⟨(.copy 1 3), 75000000000000000000⟩ ⟨(.copy 0 4), 2⟩)
theorem k05a25x0_test : examine true (root (.main 5)) (root (.copy 2 1)) k05a25x0 = true := by rfl
theorem k05a25_ok (p : Plan) : Won p true (.main 5) (.copy 2 1) := win p k05a25x0_test
#print axioms k05a25_ok
def k05a26x0 : Proof := (.byPair ⟨(.copy 0 4), 4⟩ ⟨(.copy 2 0), 6250000000000000000⟩)
theorem k05a26x0_test : examine true (root (.main 5)) (root (.copy 2 2)) k05a26x0 = true := by rfl
theorem k05a26_ok (p : Plan) : Won p true (.main 5) (.copy 2 2) := win p k05a26x0_test
#print axioms k05a26_ok
def k05a27x0 : Proof := (.byPair ⟨(.copy 0 4), 6⟩ ⟨(.copy 0 5), 0⟩)
theorem k05a27x0_test : examine true (root (.main 5)) (root (.copy 2 3)) k05a27x0 = true := by rfl
theorem k05a27_ok (p : Plan) : Won p true (.main 5) (.copy 2 3) := win p k05a27x0_test
#print axioms k05a27_ok
def k05a28x0 : Proof := (.byPair ⟨(.copy 1 3), 99804687500000000000⟩ ⟨(.copy 2 0), 6250000000000000000⟩)
theorem k05a28x0_test : examine true (root (.main 5)) (root (.copy 2 4)) k05a28x0 = true := by rfl
theorem k05a28_ok (p : Plan) : Won p true (.main 5) (.copy 2 4) := win p k05a28x0_test
#print axioms k05a28_ok
def k05a29x0 : Proof := (.byPair ⟨(.copy 1 3), 99804687500000000000⟩ ⟨(.copy 2 0), 6250000000000000000⟩)
theorem k05a29x0_test : examine true (root (.main 5)) (root (.copy 2 5)) k05a29x0 = true := by rfl
theorem k05a29_ok (p : Plan) : Won p true (.main 5) (.copy 2 5) := win p k05a29x0_test
#print axioms k05a29_ok
def k05a30x0 : Proof := (.byPair ⟨(.copy 1 3), 99999237060546875000⟩ ⟨(.copy 2 0), 6250000000000000000⟩)
theorem k05a30x0_test : examine true (root (.main 5)) (root (.copy 2 6)) k05a30x0 = true := by rfl
theorem k05a30_ok (p : Plan) : Won p true (.main 5) (.copy 2 6) := win p k05a30x0_test
#print axioms k05a30_ok
def k05a31x0 : Proof := (.byPair ⟨(.copy 0 4), 4⟩ ⟨(.copy 0 0), 99951171875000000000⟩)
theorem k05a31x0_test : examine true (root (.main 5)) (root (.copy 2 7)) k05a31x0 = true := by rfl
theorem k05a31_ok (p : Plan) : Won p true (.main 5) (.copy 2 7) := win p k05a31x0_test
#print axioms k05a31_ok
def k05a32x0 : Proof := (.byPair ⟨(.copy 0 4), 6⟩ ⟨(.copy 0 4), 0⟩)
theorem k05a32x0_test : examine true (root (.main 5)) (root (.copy 3 0)) k05a32x0 = true := by rfl
theorem k05a32_ok (p : Plan) : Won p true (.main 5) (.copy 3 0) := win p k05a32x0_test
#print axioms k05a32_ok
def k05a33x0 : Proof := (.byPair ⟨(.copy 1 3), 99804687500000000000⟩ ⟨(.copy 2 0), 6250000000000000000⟩)
theorem k05a33x0_test : examine true (root (.main 5)) (root (.copy 3 1)) k05a33x0 = true := by rfl
theorem k05a33_ok (p : Plan) : Won p true (.main 5) (.copy 3 1) := win p k05a33x0_test
#print axioms k05a33_ok
def k05a34x0 : Proof := (.byPair ⟨(.copy 1 3), 99902343750000000000⟩ ⟨(.copy 2 0), 6250000000000000000⟩)
theorem k05a34x0_test : examine true (root (.main 5)) (root (.copy 3 2)) k05a34x0 = true := by rfl
theorem k05a34_ok (p : Plan) : Won p true (.main 5) (.copy 3 2) := win p k05a34x0_test
#print axioms k05a34_ok
def k05a35x0 : Proof := (.byPair ⟨(.copy 1 3), 99609375000000000000⟩ ⟨(.copy 2 0), 6250000000000000000⟩)
theorem k05a35x0_test : examine true (root (.main 5)) (root (.copy 3 3)) k05a35x0 = true := by rfl
theorem k05a35_ok (p : Plan) : Won p true (.main 5) (.copy 3 3) := win p k05a35x0_test
#print axioms k05a35_ok
def k05a36x0 : Proof := (.byPair ⟨(.copy 1 3), 99902343750000000000⟩ ⟨(.copy 2 0), 6250000000000000000⟩)
theorem k05a36x0_test : examine true (root (.main 5)) (root (.copy 3 4)) k05a36x0 = true := by rfl
theorem k05a36_ok (p : Plan) : Won p true (.main 5) (.copy 3 4) := win p k05a36x0_test
#print axioms k05a36_ok
def k05a37x0 : Proof := (.byPair ⟨(.copy 1 3), 99951171875000000000⟩ ⟨(.copy 2 0), 6250000000000000000⟩)
theorem k05a37x0_test : examine true (root (.main 5)) (root (.copy 3 5)) k05a37x0 = true := by rfl
theorem k05a37_ok (p : Plan) : Won p true (.main 5) (.copy 3 5) := win p k05a37x0_test
#print axioms k05a37_ok
def k05a38x0 : Proof := (.byPair ⟨(.copy 1 3), 99975585937500000000⟩ ⟨(.copy 2 0), 6250000000000000000⟩)
theorem k05a38x0_test : examine true (root (.main 5)) (root (.copy 3 6)) k05a38x0 = true := by rfl
theorem k05a38_ok (p : Plan) : Won p true (.main 5) (.copy 3 6) := win p k05a38x0_test
#print axioms k05a38_ok
def k05a39x0 : Proof := (.byPair ⟨(.copy 1 3), 99951171875000000000⟩ ⟨(.copy 2 0), 6250000000000000000⟩)
theorem k05a39x0_test : examine true (root (.main 5)) (root (.copy 3 7)) k05a39x0 = true := by rfl
theorem k05a39_ok (p : Plan) : Won p true (.main 5) (.copy 3 7) := win p k05a39x0_test
#print axioms k05a39_ok
def k07a09x0 : Proof := (.byPair ⟨(.copy 0 2), 43750000000000000000⟩ ⟨(.copy 0 3), 3125000000000000000⟩)
theorem k07a09x0_test : examine true (root (.main 7)) (root (.copy 0 1)) k07a09x0 = true := by rfl
theorem k07a09_ok (p : Plan) : Won p true (.main 7) (.copy 0 1) := win p k07a09x0_test
#print axioms k07a09_ok
def k07a12x0 : Proof := .byGap
theorem k07a12x0_test : examine true (root (.main 7)) (root (.copy 0 4)) k07a12x0 = true := by rfl
theorem k07a12_ok (p : Plan) : Won p true (.main 7) (.copy 0 4) := win p k07a12x0_test
#print axioms k07a12_ok
def k07a14x0 : Proof := (.byPair ⟨(.copy 1 0), 100000000000000000000⟩ ⟨(.copy 1 3), 0⟩)
theorem k07a14x0_test : examine true (root (.main 7)) (root (.copy 0 6)) k07a14x0 = true := by rfl
theorem k07a14_ok (p : Plan) : Won p true (.main 7) (.copy 0 6) := win p k07a14x0_test
#print axioms k07a14_ok
def k07a15x0 : Proof := .byGap
theorem k07a15x0_test : examine true (root (.main 7)) (root (.copy 0 7)) k07a15x0 = true := by rfl
theorem k07a15_ok (p : Plan) : Won p true (.main 7) (.copy 0 7) := win p k07a15x0_test
#print axioms k07a15_ok
def k07a21x0 : Proof := (.byPair ⟨(.copy 1 0), 99951171875000000000⟩ ⟨(.copy 1 3), 0⟩)
theorem k07a21x0_test : examine true (root (.main 7)) (root (.copy 1 5)) k07a21x0 = true := by rfl
theorem k07a21_ok (p : Plan) : Won p true (.main 7) (.copy 1 5) := win p k07a21x0_test
#print axioms k07a21_ok
def k07a22x0 : Proof := (.byPair ⟨(.copy 1 4), 3⟩ ⟨(.copy 1 4), 4⟩)
theorem k07a22x0_test : examine true (root (.main 7)) (root (.copy 1 6)) k07a22x0 = true := by rfl
theorem k07a22_ok (p : Plan) : Won p true (.main 7) (.copy 1 6) := win p k07a22x0_test
#print axioms k07a22_ok
def k07a25x0 : Proof := (.byPair ⟨(.copy 1 2), 18750000000000000000⟩ ⟨(.copy 1 3), 0⟩)
theorem k07a25x0_test : examine true (root (.main 7)) (root (.copy 2 1)) k07a25x0 = true := by rfl
theorem k07a25_ok (p : Plan) : Won p true (.main 7) (.copy 2 1) := win p k07a25x0_test
#print axioms k07a25_ok
def k07a26x0 : Proof := (.byPair ⟨(.copy 1 4), 3⟩ ⟨(.copy 1 4), 7⟩)
theorem k07a26x0_test : examine true (root (.main 7)) (root (.copy 2 2)) k07a26x0 = true := by rfl
theorem k07a26_ok (p : Plan) : Won p true (.main 7) (.copy 2 2) := win p k07a26x0_test
#print axioms k07a26_ok
def k07a27x0 : Proof := (.byPair ⟨(.copy 1 0), 99951171875000000000⟩ ⟨(.copy 1 3), 0⟩)
theorem k07a27x0_test : examine true (root (.main 7)) (root (.copy 2 3)) k07a27x0 = true := by rfl
theorem k07a27_ok (p : Plan) : Won p true (.main 7) (.copy 2 3) := win p k07a27x0_test
#print axioms k07a27_ok
def k07a28x0 : Proof := (.byPair ⟨(.copy 1 4), 4⟩ ⟨(.copy 1 4), 7⟩)
theorem k07a28x0_test : examine true (root (.main 7)) (root (.copy 2 4)) k07a28x0 = true := by rfl
theorem k07a28_ok (p : Plan) : Won p true (.main 7) (.copy 2 4) := win p k07a28x0_test
#print axioms k07a28_ok
def k07a29x0 : Proof := (.byPair ⟨(.copy 1 4), 4⟩ ⟨(.copy 2 3), 75000000000000000000⟩)
theorem k07a29x0_test : examine true (root (.main 7)) (root (.copy 2 5)) k07a29x0 = true := by rfl
theorem k07a29_ok (p : Plan) : Won p true (.main 7) (.copy 2 5) := win p k07a29x0_test
#print axioms k07a29_ok
def k07a30x0 : Proof := (.byPair ⟨(.copy 2 3), 93750000000000000000⟩ ⟨(.copy 1 4), 5⟩)
theorem k07a30x0_test : examine true (root (.main 7)) (root (.copy 2 6)) k07a30x0 = true := by rfl
theorem k07a30_ok (p : Plan) : Won p true (.main 7) (.copy 2 6) := win p k07a30x0_test
#print axioms k07a30_ok
def k07a31x0 : Proof := (.byPair ⟨(.copy 1 0), 99902343750000000000⟩ ⟨(.copy 1 4), 6⟩)
theorem k07a31x0_test : examine true (root (.main 7)) (root (.copy 2 7)) k07a31x0 = true := by rfl
theorem k07a31_ok (p : Plan) : Won p true (.main 7) (.copy 2 7) := win p k07a31x0_test
#print axioms k07a31_ok
def k07a32x0 : Proof := (.byPair ⟨(.copy 1 0), 99804687500000000000⟩ ⟨(.copy 1 3), 0⟩)
theorem k07a32x0_test : examine true (root (.main 7)) (root (.copy 3 0)) k07a32x0 = true := by rfl
theorem k07a32_ok (p : Plan) : Won p true (.main 7) (.copy 3 0) := win p k07a32x0_test
#print axioms k07a32_ok
def k07a33x0 : Proof := (.byPair ⟨(.copy 2 3), 87500000000000000000⟩ ⟨(.copy 2 3), 75000000000000000000⟩)
theorem k07a33x0_test : examine true (root (.main 7)) (root (.copy 3 1)) k07a33x0 = true := by rfl
theorem k07a33_ok (p : Plan) : Won p true (.main 7) (.copy 3 1) := win p k07a33x0_test
#print axioms k07a33_ok
end DT.Tiles25
