import Cloud16Z25
import Cloud20Z25
import Cloud22Z25
import Cloud23Z25
import Family25
import Flying25
import Hinge25
import Merge25
import Saturate25
import Slots25
open DT DT.Layer20 DT.Lean24M
namespace DT.Tiles25
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192

lemma row5z0 (p : Plan) (b : Fin 8) : (5:Fin 8) ≤ b → Won p true (.main 5) (.main b) := by
  fin_cases b
  · intro h; exact False.elim ((by decide : ¬(5:Fin 8) ≤ 0) h)
  · intro h; exact False.elim ((by decide : ¬(5:Fin 8) ≤ 1) h)
  · intro h; exact False.elim ((by decide : ¬(5:Fin 8) ≤ 2) h)
  · intro h; exact False.elim ((by decide : ¬(5:Fin 8) ≤ 3) h)
  · intro h; exact False.elim ((by decide : ¬(5:Fin 8) ≤ 4) h)
  · exact fun _ => k05a05_ok p
  · exact fun _ => k05a06_ok p
  · exact fun _ => k05a07_ok p
#print axioms row5z0

lemma row5z1 (p : Plan) (b : Fin 8) : Won p true (.main 5) (.copy 0 b) := by
  fin_cases b
  · exact k05a08_ok p
  · exact k05a09_ok p
  · exact k05a10_ok p
  · exact k05a11_ok p
  · exact k05a12_ok p
  · exact k05a13_ok p
  · exact k05a14_ok p
  · exact k05a15_ok p
#print axioms row5z1

lemma row5z2 (p : Plan) (b : Fin 8) : Won p true (.main 5) (.copy 1 b) := by
  fin_cases b
  · exact k05a16_ok p
  · exact k05a17_ok p
  · exact k05a18_ok p
  · exact k05a19_ok p
  · exact k05a20_ok p
  · exact k05a21_ok p
  · exact k05a22_ok p
  · exact k05a23_ok p
#print axioms row5z2

lemma row5z3 (p : Plan) (b : Fin 8) : Won p true (.main 5) (.copy 2 b) := by
  fin_cases b
  · exact k05a24_ok p
  · exact k05a25_ok p
  · exact k05a26_ok p
  · exact k05a27_ok p
  · exact k05a28_ok p
  · exact k05a29_ok p
  · exact k05a30_ok p
  · exact k05a31_ok p
#print axioms row5z3

lemma row5z4 (p : Plan) (b : Fin 8) : Won p true (.main 5) (.copy 3 b) := by
  fin_cases b
  · exact k05a32_ok p
  · exact k05a33_ok p
  · exact k05a34_ok p
  · exact k05a35_ok p
  · exact k05a36_ok p
  · exact k05a37_ok p
  · exact k05a38_ok p
  · exact k05a39_ok p
#print axioms row5z4

end DT.Tiles25
