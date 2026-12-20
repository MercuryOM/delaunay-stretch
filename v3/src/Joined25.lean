import Row00F25
import Row01F25
import Row02F25
import Row03F25
import Row04F25
import Row05F25
import Row06F25
import Row07F25
import Row08F25
import Row09F25
import Row10F25
import Row11F25
import Row12F25
import Row13F25
import Row14F25
import Row15F25
open DT DT.Layer20 DT.Lean24M
namespace DT.Tiles25
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192

lemma set0z0 (p : Plan) (a b : Fin 8) : a ≤ b → Won p true (.main a) (.main b) := by
  fin_cases a
  · exact row0z0 p b
  · exact row1z0 p b
  · exact row2z0 p b
  · exact row3z0 p b
  · exact row4z0 p b
  · exact row5z0 p b
  · exact row6z0 p b
  · exact row7z0 p b

lemma set0z1 (p : Plan) (a b : Fin 8) : Won p true (.main a) (.copy 0 b) := by
  fin_cases a
  · exact row0z1 p b
  · exact row1z1 p b
  · exact row2z1 p b
  · exact row3z1 p b
  · exact row4z1 p b
  · exact row5z1 p b
  · exact row6z1 p b
  · exact row7z1 p b

lemma set0z2 (p : Plan) (a b : Fin 8) : Won p true (.main a) (.copy 1 b) := by
  fin_cases a
  · exact row0z2 p b
  · exact row1z2 p b
  · exact row2z2 p b
  · exact row3z2 p b
  · exact row4z2 p b
  · exact row5z2 p b
  · exact row6z2 p b
  · exact row7z2 p b

lemma set0z3 (p : Plan) (a b : Fin 8) : Won p true (.main a) (.copy 2 b) := by
  fin_cases a
  · exact row0z3 p b
  · exact row1z3 p b
  · exact row2z3 p b
  · exact row3z3 p b
  · exact row4z3 p b
  · exact row5z3 p b
  · exact row6z3 p b
  · exact row7z3 p b

lemma set0z4 (p : Plan) (a b : Fin 8) : Won p true (.main a) (.copy 3 b) := by
  fin_cases a
  · exact row0z4 p b
  · exact row1z4 p b
  · exact row2z4 p b
  · exact row3z4 p b
  · exact row4z4 p b
  · exact row5z4 p b
  · exact row6z4 p b
  · exact row7z4 p b

lemma set1z0 (p : Plan) (a b : Fin 8) : a ≤ b → Duet p a b 0 := by
  fin_cases a
  · exact row8z0 p b
  · exact row9z0 p b
  · exact row10z0 p b
  · exact row11z0 p b
  · exact row12z0 p b
  · exact row13z0 p b
  · exact row14z0 p b
  · exact row15z0 p b

lemma set1z1 (p : Plan) (a b : Fin 8) : Duet p a b 1 := by
  fin_cases a
  · exact row8z1 p b
  · exact row9z1 p b
  · exact row10z1 p b
  · exact row11z1 p b
  · exact row12z1 p b
  · exact row13z1 p b
  · exact row14z1 p b
  · exact row15z1 p b

lemma set1z2 (p : Plan) (a b : Fin 8) : Duet p a b 2 := by
  fin_cases a
  · exact row8z2 p b
  · exact row9z2 p b
  · exact row10z2 p b
  · exact row11z2 p b
  · exact row12z2 p b
  · exact row13z2 p b
  · exact row14z2 p b
  · exact row15z2 p b

lemma set1z3 (p : Plan) (a b : Fin 8) : Duet p a b 3 := by
  fin_cases a
  · exact row8z3 p b
  · exact row9z3 p b
  · exact row10z3 p b
  · exact row11z3 p b
  · exact row12z3 p b
  · exact row13z3 p b
  · exact row14z3 p b
  · exact row15z3 p b

lemma set1z4 (p : Plan) (a b : Fin 8) : Duet p a b 4 := by
  fin_cases a
  · exact row8z4 p b
  · exact row9z4 p b
  · exact row10z4 p b
  · exact row11z4 p b
  · exact row12z4 p b
  · exact row13z4 p b
  · exact row14z4 p b
  · exact row15z4 p b

lemma leaders (p : Plan) {i : ℕ} (k : i < 4) (a b : Fin 8) :
    Won p true (.main a) (.copy i b) := by
  interval_cases i
  · exact set0z1 p a b
  · exact set0z2 p a b
  · exact set0z3 p a b
  · exact set0z4 p a b

lemma march (p : Plan) {d : ℕ} (l : 1 ≤ d) (k : d < 5) (a b : Fin 8) :
    Duet p a b d := by
  interval_cases d
  · exact set1z1 p a b
  · exact set1z2 p a b
  · exact set1z3 p a b
  · exact set1z4 p a b

theorem complete (p : Plan) : SplitCompare1 p where
  base := set0z0 p
  start := fun i k => leaders p k
  earlySelf := by
    intro a b h
    have j := (set1z0 p a b h).1
    rw [Won,loc0,loc0] at j
    exact j
  earlyShift := by
    intro d l k a b
    have j := (march p l k a b).1
    rw [Won,loc0] at j
    exact j
  periodicSelf := fun a b h => (set1z0 p a b h).2
  periodicShift := fun _ l k a b => (march p l k a b).2

theorem all_pairs (p : Plan) : p.Compare 1 := (complete p).toCompareOne
theorem lower (p : Plan) : Witnesses p.U := (complete p).lower_of.1
theorem least (p : Plan) : ∀ u : ℝ, Universal u → p.U ≤ u := (complete p).lower_of.2

#print axioms complete
#print axioms all_pairs
#print axioms lower
#print axioms least
#check all_pairs
#check lower
#check least

end DT.Tiles25
