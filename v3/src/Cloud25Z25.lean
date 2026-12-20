import Test25
open DT.Layer20
namespace DT.Tiles25
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000
def k12a40x0 : Proof := (.byPair ⟨(.copy 1 3), 40625000000000000000⟩ ⟨(.copy 2 0), 12500000000000000000⟩)
theorem k12a40x0_test : examine false (root (.copy 0 4)) (root (.copy 4 0)) k12a40x0 = true := by rfl
theorem k12a40_ok (p : Plan) : Won p false (.copy 0 4) (.copy 4 0) := win p k12a40x0_test
#print axioms k12a40_ok
def k12a41x0 : Proof := (.byPair ⟨(.copy 2 2), 43750000000000000000⟩ ⟨(.copy 4 0), 6250000000000000000⟩)
theorem k12a41x0_test : examine false (root (.copy 0 4)) (root (.copy 4 1)) k12a41x0 = true := by rfl
theorem k12a41_ok (p : Plan) : Won p false (.copy 0 4) (.copy 4 1) := win p k12a41x0_test
#print axioms k12a41_ok
def k12a42x0 : Proof := (.byPair ⟨(.copy 2 2), 1562500000000000000⟩ ⟨(.copy 4 0), 12500000000000000000⟩)
theorem k12a42x0_test : examine false (root (.copy 0 4)) (root (.copy 4 2)) k12a42x0 = true := by rfl
theorem k12a42_ok (p : Plan) : Won p false (.copy 0 4) (.copy 4 2) := win p k12a42x0_test
#print axioms k12a42_ok
def k12a43x0 : Proof := (.byPair ⟨(.copy 2 2), 46875000000000000000⟩ ⟨(.copy 2 4), 0⟩)
theorem k12a43x0_test : examine false (root (.copy 0 4)) (root (.copy 4 3)) k12a43x0 = true := by rfl
theorem k12a43_ok (p : Plan) : Won p false (.copy 0 4) (.copy 4 3) := win p k12a43x0_test
#print axioms k12a43_ok
def k12a44x0 : Proof := (.byPair ⟨(.copy 2 2), 6103515625000000⟩ ⟨(.copy 4 0), 12500000000000000000⟩)
theorem k12a44x0_test : examine false (root (.copy 0 4)) (root (.copy 4 4)) k12a44x0 = true := by rfl
theorem k12a44_ok (p : Plan) : Won p false (.copy 0 4) (.copy 4 4) := win p k12a44x0_test
#print axioms k12a44_ok
def k12a45x0 : Proof := (.byPair ⟨(.copy 2 2), 195312500000000000⟩ ⟨(.copy 2 4), 0⟩)
theorem k12a45x0_test : examine false (root (.copy 0 4)) (root (.copy 4 5)) k12a45x0 = true := by rfl
theorem k12a45_ok (p : Plan) : Won p false (.copy 0 4) (.copy 4 5) := win p k12a45x0_test
#print axioms k12a45_ok
def k12a46x0 : Proof := (.byPair ⟨(.copy 2 0), 100000000000000000000⟩ ⟨(.copy 2 4), 0⟩)
theorem k12a46x0_test : examine false (root (.copy 0 4)) (root (.copy 4 6)) k12a46x0 = true := by rfl
theorem k12a46_ok (p : Plan) : Won p false (.copy 0 4) (.copy 4 6) := win p k12a46x0_test
#print axioms k12a46_ok
def k12a47x0 : Proof := (.byPair ⟨(.copy 2 4), 40⟩ ⟨(.copy 4 0), 12500000000000000000⟩)
theorem k12a47x0_test : examine false (root (.copy 0 4)) (root (.copy 4 7)) k12a47x0 = true := by rfl
theorem k12a47_ok (p : Plan) : Won p false (.copy 0 4) (.copy 4 7) := win p k12a47x0_test
#print axioms k12a47_ok
def k13a22x0 : Proof := (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 2 0), 100000000000000000000⟩)
theorem k13a22x0_test : examine false (root (.copy 0 5)) (root (.copy 1 6)) k13a22x0 = true := by rfl
theorem k13a22_ok (p : Plan) : Won p false (.copy 0 5) (.copy 1 6) := win p k13a22x0_test
#print axioms k13a22_ok
def k13a29x0 : Proof := (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 2 0), 99951171875000000000⟩)
theorem k13a29x0_test : examine false (root (.copy 0 5)) (root (.copy 2 5)) k13a29x0 = true := by rfl
theorem k13a29_ok (p : Plan) : Won p false (.copy 0 5) (.copy 2 5) := win p k13a29x0_test
#print axioms k13a29_ok
def k13a30x0 : Proof := (.byPair ⟨(.copy 2 4), 15⟩ ⟨(.copy 2 4), 2⟩)
theorem k13a30x0_test : examine false (root (.copy 0 5)) (root (.copy 2 6)) k13a30x0 = true := by rfl
theorem k13a30_ok (p : Plan) : Won p false (.copy 0 5) (.copy 2 6) := win p k13a30x0_test
#print axioms k13a30_ok
def k13a33x0 : Proof := (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 2 4), 19⟩)
theorem k13a33x0_test : examine false (root (.copy 0 5)) (root (.copy 3 1)) k13a33x0 = true := by rfl
theorem k13a33_ok (p : Plan) : Won p false (.copy 0 5) (.copy 3 1) := win p k13a33x0_test
#print axioms k13a33_ok
def k13a34x0 : Proof := (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 2 4), 2⟩)
theorem k13a34x0_test : examine false (root (.copy 0 5)) (root (.copy 3 2)) k13a34x0 = true := by rfl
theorem k13a34_ok (p : Plan) : Won p false (.copy 0 5) (.copy 3 2) := win p k13a34x0_test
#print axioms k13a34_ok
def k13a35x0 : Proof := (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 2 0), 99902343750000000000⟩)
theorem k13a35x0_test : examine false (root (.copy 0 5)) (root (.copy 3 3)) k13a35x0 = true := by rfl
theorem k13a35_ok (p : Plan) : Won p false (.copy 0 5) (.copy 3 3) := win p k13a35x0_test
#print axioms k13a35_ok
def k13a36x0 : Proof := (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 2 4), 3⟩)
theorem k13a36x0_test : examine false (root (.copy 0 5)) (root (.copy 3 4)) k13a36x0 = true := by rfl
theorem k13a36_ok (p : Plan) : Won p false (.copy 0 5) (.copy 3 4) := win p k13a36x0_test
#print axioms k13a36_ok
def k13a37x0 : Proof := (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 2 6), 5⟩)
theorem k13a37x0_test : examine false (root (.copy 0 5)) (root (.copy 3 5)) k13a37x0 = true := by rfl
theorem k13a37_ok (p : Plan) : Won p false (.copy 0 5) (.copy 3 5) := win p k13a37x0_test
#print axioms k13a37_ok
def k13a38x0 : Proof := (.byPair ⟨(.copy 4 3), 0⟩ ⟨(.copy 2 6), 1⟩)
theorem k13a38x0_test : examine false (root (.copy 0 5)) (root (.copy 3 6)) k13a38x0 = true := by rfl
theorem k13a38_ok (p : Plan) : Won p false (.copy 0 5) (.copy 3 6) := win p k13a38x0_test
#print axioms k13a38_ok
def k13a39x0 : Proof := (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 2 0), 99902343750000000000⟩)
theorem k13a39x0_test : examine false (root (.copy 0 5)) (root (.copy 3 7)) k13a39x0 = true := by rfl
theorem k13a39_ok (p : Plan) : Won p false (.copy 0 5) (.copy 3 7) := win p k13a39x0_test
#print axioms k13a39_ok
def k13a41x0 : Proof := (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 3 3), 99804687500000000000⟩)
theorem k13a41x0_test : examine false (root (.copy 0 5)) (root (.copy 4 1)) k13a41x0 = true := by rfl
theorem k13a41_ok (p : Plan) : Won p false (.copy 0 5) (.copy 4 1) := win p k13a41x0_test
#print axioms k13a41_ok
def k13a42x0 : Proof := (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 4 0), 6250000000000000000⟩)
theorem k13a42x0_test : examine false (root (.copy 0 5)) (root (.copy 4 2)) k13a42x0 = true := by rfl
theorem k13a42_ok (p : Plan) : Won p false (.copy 0 5) (.copy 4 2) := win p k13a42x0_test
#print axioms k13a42_ok
def k13a43x0 : Proof := (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 2 6), 1⟩)
theorem k13a43x0_test : examine false (root (.copy 0 5)) (root (.copy 4 3)) k13a43x0 = true := by rfl
theorem k13a43_ok (p : Plan) : Won p false (.copy 0 5) (.copy 4 3) := win p k13a43x0_test
#print axioms k13a43_ok
def k13a44x0 : Proof := (.byPair ⟨(.copy 2 5), 45⟩ ⟨(.copy 4 0), 6250000000000000000⟩)
theorem k13a44x0_test : examine false (root (.copy 0 5)) (root (.copy 4 4)) k13a44x0 = true := by rfl
theorem k13a44_ok (p : Plan) : Won p false (.copy 0 5) (.copy 4 4) := win p k13a44x0_test
#print axioms k13a44_ok
def k13a45x0 : Proof := (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 4 0), 6250000000000000000⟩)
theorem k13a45x0_test : examine false (root (.copy 0 5)) (root (.copy 4 5)) k13a45x0 = true := by rfl
theorem k13a45_ok (p : Plan) : Won p false (.copy 0 5) (.copy 4 5) := win p k13a45x0_test
#print axioms k13a45_ok
def k13a46x0 : Proof := (.byPair ⟨(.copy 2 5), 43⟩ ⟨(.copy 2 5), 0⟩)
theorem k13a46x0_test : examine false (root (.copy 0 5)) (root (.copy 4 6)) k13a46x0 = true := by rfl
theorem k13a46_ok (p : Plan) : Won p false (.copy 0 5) (.copy 4 6) := win p k13a46x0_test
#print axioms k13a46_ok
def k13a47x0 : Proof := (.byPair ⟨(.copy 2 5), 37⟩ ⟨(.copy 4 0), 6250000000000000000⟩)
theorem k13a47x0_test : examine false (root (.copy 0 5)) (root (.copy 4 7)) k13a47x0 = true := by rfl
theorem k13a47_ok (p : Plan) : Won p false (.copy 0 5) (.copy 4 7) := win p k13a47x0_test
#print axioms k13a47_ok
def k14a17x0 : Proof := (.byPair ⟨(.copy 1 3), 6250000000000000000⟩ ⟨(.copy 1 2), 43750000000000000000⟩)
theorem k14a17x0_test : examine false (root (.copy 0 6)) (root (.copy 1 1)) k14a17x0 = true := by rfl
theorem k14a17_ok (p : Plan) : Won p false (.copy 0 6) (.copy 1 1) := win p k14a17x0_test
#print axioms k14a17_ok
def k14a20x0 : Proof := .byGap
theorem k14a20x0_test : examine false (root (.copy 0 6)) (root (.copy 1 4)) k14a20x0 = true := by rfl
theorem k14a20_ok (p : Plan) : Won p false (.copy 0 6) (.copy 1 4) := win p k14a20x0_test
#print axioms k14a20_ok
def k14a22x0 : Proof := (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 2 0), 100000000000000000000⟩)
theorem k14a22x0_test : examine false (root (.copy 0 6)) (root (.copy 1 6)) k14a22x0 = true := by rfl
theorem k14a22_ok (p : Plan) : Won p false (.copy 0 6) (.copy 1 6) := win p k14a22x0_test
#print axioms k14a22_ok
def k14a23x0 : Proof := .byGap
theorem k14a23x0_test : examine false (root (.copy 0 6)) (root (.copy 1 7)) k14a23x0 = true := by rfl
theorem k14a23_ok (p : Plan) : Won p false (.copy 0 6) (.copy 1 7) := win p k14a23x0_test
#print axioms k14a23_ok
def k14a29x0 : Proof := (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 2 0), 99951171875000000000⟩)
theorem k14a29x0_test : examine false (root (.copy 0 6)) (root (.copy 2 5)) k14a29x0 = true := by rfl
theorem k14a29_ok (p : Plan) : Won p false (.copy 0 6) (.copy 2 5) := win p k14a29x0_test
#print axioms k14a29_ok
def k14a30x0 : Proof := (.byPair ⟨(.copy 2 4), 4⟩ ⟨(.copy 2 4), 3⟩)
theorem k14a30x0_test : examine false (root (.copy 0 6)) (root (.copy 2 6)) k14a30x0 = true := by rfl
theorem k14a30_ok (p : Plan) : Won p false (.copy 0 6) (.copy 2 6) := win p k14a30x0_test
#print axioms k14a30_ok
def k14a33x0 : Proof := (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 2 2), 18750000000000000000⟩)
theorem k14a33x0_test : examine false (root (.copy 0 6)) (root (.copy 3 1)) k14a33x0 = true := by rfl
theorem k14a33_ok (p : Plan) : Won p false (.copy 0 6) (.copy 3 1) := win p k14a33x0_test
#print axioms k14a33_ok
def k14a34x0 : Proof := (.byPair ⟨(.copy 2 4), 7⟩ ⟨(.copy 2 4), 3⟩)
theorem k14a34x0_test : examine false (root (.copy 0 6)) (root (.copy 3 2)) k14a34x0 = true := by rfl
theorem k14a34_ok (p : Plan) : Won p false (.copy 0 6) (.copy 3 2) := win p k14a34x0_test
#print axioms k14a34_ok
def k14a35x0 : Proof := (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 2 0), 99951171875000000000⟩)
theorem k14a35x0_test : examine false (root (.copy 0 6)) (root (.copy 3 3)) k14a35x0 = true := by rfl
theorem k14a35_ok (p : Plan) : Won p false (.copy 0 6) (.copy 3 3) := win p k14a35x0_test
#print axioms k14a35_ok
def k14a36x0 : Proof := (.byPair ⟨(.copy 2 4), 7⟩ ⟨(.copy 2 4), 4⟩)
theorem k14a36x0_test : examine false (root (.copy 0 6)) (root (.copy 3 4)) k14a36x0 = true := by rfl
theorem k14a36_ok (p : Plan) : Won p false (.copy 0 6) (.copy 3 4) := win p k14a36x0_test
#print axioms k14a36_ok
def k14a37x0 : Proof := (.byPair ⟨(.copy 3 3), 75000000000000000000⟩ ⟨(.copy 2 4), 4⟩)
theorem k14a37x0_test : examine false (root (.copy 0 6)) (root (.copy 3 5)) k14a37x0 = true := by rfl
theorem k14a37_ok (p : Plan) : Won p false (.copy 0 6) (.copy 3 5) := win p k14a37x0_test
#print axioms k14a37_ok
def k14a38x0 : Proof := (.byPair ⟨(.copy 2 4), 5⟩ ⟨(.copy 3 3), 93750000000000000000⟩)
theorem k14a38x0_test : examine false (root (.copy 0 6)) (root (.copy 3 6)) k14a38x0 = true := by rfl
theorem k14a38_ok (p : Plan) : Won p false (.copy 0 6) (.copy 3 6) := win p k14a38x0_test
#print axioms k14a38_ok
def k14a39x0 : Proof := (.byPair ⟨(.copy 2 4), 6⟩ ⟨(.copy 2 0), 99902343750000000000⟩)
theorem k14a39x0_test : examine false (root (.copy 0 6)) (root (.copy 3 7)) k14a39x0 = true := by rfl
theorem k14a39_ok (p : Plan) : Won p false (.copy 0 6) (.copy 3 7) := win p k14a39x0_test
#print axioms k14a39_ok
def k14a40x0 : Proof := (.byPair ⟨(.copy 2 3), 0⟩ ⟨(.copy 2 0), 99804687500000000000⟩)
theorem k14a40x0_test : examine false (root (.copy 0 6)) (root (.copy 4 0)) k14a40x0 = true := by rfl
theorem k14a40_ok (p : Plan) : Won p false (.copy 0 6) (.copy 4 0) := win p k14a40x0_test
#print axioms k14a40_ok
def k14a41x0 : Proof := (.byPair ⟨(.copy 3 3), 75000000000000000000⟩ ⟨(.copy 3 3), 87500000000000000000⟩)
theorem k14a41x0_test : examine false (root (.copy 0 6)) (root (.copy 4 1)) k14a41x0 = true := by rfl
theorem k14a41_ok (p : Plan) : Won p false (.copy 0 6) (.copy 4 1) := win p k14a41x0_test
#print axioms k14a41_ok
def k14a42x0 : Proof := (.byPair ⟨(.copy 2 4), 4⟩ ⟨(.copy 2 4), 3⟩)
theorem k14a42x0_test : examine false (root (.copy 0 6)) (root (.copy 4 2)) k14a42x0 = true := by rfl
theorem k14a42_ok (p : Plan) : Won p false (.copy 0 6) (.copy 4 2) := win p k14a42x0_test
#print axioms k14a42_ok
def k14a43x0 : Proof := (.byPair ⟨(.copy 2 4), 6⟩ ⟨(.copy 3 3), 93750000000000000000⟩)
theorem k14a43x0_test : examine false (root (.copy 0 6)) (root (.copy 4 3)) k14a43x0 = true := by rfl
theorem k14a43_ok (p : Plan) : Won p false (.copy 0 6) (.copy 4 3) := win p k14a43x0_test
#print axioms k14a43_ok
def k14a44x0 : Proof := (.byPair ⟨(.copy 3 3), 99804687500000000000⟩ ⟨(.copy 2 4), 3⟩)
theorem k14a44x0_test : examine false (root (.copy 0 6)) (root (.copy 4 4)) k14a44x0 = true := by rfl
theorem k14a44_ok (p : Plan) : Won p false (.copy 0 6) (.copy 4 4) := win p k14a44x0_test
#print axioms k14a44_ok
def k14a45x0 : Proof := (.byPair ⟨(.copy 3 3), 99804687500000000000⟩ ⟨(.copy 2 4), 3⟩)
theorem k14a45x0_test : examine false (root (.copy 0 6)) (root (.copy 4 5)) k14a45x0 = true := by rfl
theorem k14a45_ok (p : Plan) : Won p false (.copy 0 6) (.copy 4 5) := win p k14a45x0_test
#print axioms k14a45_ok
def k14a46x0 : Proof := (.byPair ⟨(.copy 3 3), 99998474121093750000⟩ ⟨(.copy 2 4), 3⟩)
theorem k14a46x0_test : examine false (root (.copy 0 6)) (root (.copy 4 6)) k14a46x0 = true := by rfl
theorem k14a46_ok (p : Plan) : Won p false (.copy 0 6) (.copy 4 6) := win p k14a46x0_test
#print axioms k14a46_ok
def k14a47x0 : Proof := (.byPair ⟨(.copy 2 4), 4⟩ ⟨(.copy 4 0), 3125000000000000000⟩)
theorem k14a47x0_test : examine false (root (.copy 0 6)) (root (.copy 4 7)) k14a47x0 = true := by rfl
theorem k14a47_ok (p : Plan) : Won p false (.copy 0 6) (.copy 4 7) := win p k14a47x0_test
#print axioms k14a47_ok
def k15a30x0 : Proof := (.byPair ⟨(.copy 2 4), 0⟩ ⟨(.copy 2 7), 2⟩)
theorem k15a30x0_test : examine false (root (.copy 0 7)) (root (.copy 2 6)) k15a30x0 = true := by rfl
theorem k15a30_ok (p : Plan) : Won p false (.copy 0 7) (.copy 2 6) := win p k15a30x0_test
#print axioms k15a30_ok
def k15a33x0 : Proof := (.byPair ⟨(.copy 2 4), 6⟩ ⟨(.copy 2 7), 5⟩)
theorem k15a33x0_test : examine false (root (.copy 0 7)) (root (.copy 3 1)) k15a33x0 = true := by rfl
theorem k15a33_ok (p : Plan) : Won p false (.copy 0 7) (.copy 3 1) := win p k15a33x0_test
#print axioms k15a33_ok
def k15a36x0 : Proof := (.byPair ⟨(.copy 4 0), 18750000000000000000⟩ ⟨(.copy 3 7), 5⟩)
theorem k15a36x0_test : examine false (root (.copy 0 7)) (root (.copy 3 4)) k15a36x0 = true := by rfl
theorem k15a36_ok (p : Plan) : Won p false (.copy 0 7) (.copy 3 4) := win p k15a36x0_test
#print axioms k15a36_ok
def k15a44x0 : Proof := (.byPair ⟨(.copy 4 0), 25000000000000000000⟩ ⟨(.copy 4 7), 1⟩)
theorem k15a44x0_test : examine false (root (.copy 0 7)) (root (.copy 4 4)) k15a44x0 = true := by rfl
theorem k15a44_ok (p : Plan) : Won p false (.copy 0 7) (.copy 4 4) := win p k15a44x0_test
#print axioms k15a44_ok
def k15a45x0 : Proof := (.byPair ⟨(.copy 4 0), 25000000000000000000⟩ ⟨(.copy 4 7), 5⟩)
theorem k15a45x0_test : examine false (root (.copy 0 7)) (root (.copy 4 5)) k15a45x0 = true := by rfl
theorem k15a45_ok (p : Plan) : Won p false (.copy 0 7) (.copy 4 5) := win p k15a45x0_test
#print axioms k15a45_ok
def k15a46x0 : Proof := (.byPair ⟨(.copy 4 0), 25000000000000000000⟩ ⟨(.copy 4 7), 5⟩)
theorem k15a46x0_test : examine false (root (.copy 0 7)) (root (.copy 4 6)) k15a46x0 = true := by rfl
theorem k15a46_ok (p : Plan) : Won p false (.copy 0 7) (.copy 4 6) := win p k15a46x0_test
#print axioms k15a46_ok
end DT.Tiles25
