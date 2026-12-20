import Cloud05Z25
import Cloud14Z25
import Cloud15Z25
import Cloud19Z25
import Cloud20Z25
import Cloud21Z25
import Cloud22Z25
import Edge11R6M25
import Family25
import Hinge25
import Merge25
import Saturate25
open DT DT.Layer20 DT.Lean24M
namespace DT.Tiles25
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192

lemma row6z0 (p : Plan) (b : Fin 8) : (6:Fin 8) ≤ b → Won p true (.main 6) (.main b) := by
  fin_cases b
  · intro h; exact False.elim ((by decide : ¬(6:Fin 8) ≤ 0) h)
  · intro h; exact False.elim ((by decide : ¬(6:Fin 8) ≤ 1) h)
  · intro h; exact False.elim ((by decide : ¬(6:Fin 8) ≤ 2) h)
  · intro h; exact False.elim ((by decide : ¬(6:Fin 8) ≤ 3) h)
  · intro h; exact False.elim ((by decide : ¬(6:Fin 8) ≤ 4) h)
  · intro h; exact False.elim ((by decide : ¬(6:Fin 8) ≤ 5) h)
  · exact fun _ => k06a06_ok p
  · exact fun _ => k06a07_ok p
#print axioms row6z0

lemma row6z1 (p : Plan) (b : Fin 8) : Won p true (.main 6) (.copy 0 b) := by
  fin_cases b
  · exact k06a08_ok p
  · exact k06a09_ok p
  · exact k06a10_ok p
  · exact k06a11_ok p
  · exact k06a12_ok p
  · exact k06a13_ok p
  · exact k06a14_ok p
  · exact k06a15_ok p
#print axioms row6z1

lemma row6z2 (p : Plan) (b : Fin 8) : Won p true (.main 6) (.copy 1 b) := by
  fin_cases b
  · exact k06a16_ok p
  · exact k06a17_ok p
  · exact k06a18_ok p
  · exact k06a19_ok p
  · exact k06a20_ok p
  · exact k06a21_ok p
  · exact k06a22_ok p
  · exact k06a23_ok p
#print axioms row6z2

lemma row6z3 (p : Plan) (b : Fin 8) : Won p true (.main 6) (.copy 2 b) := by
  fin_cases b
  · exact k06a24_ok p
  · exact k06a25_ok p
  · exact k06a26_ok p
  · exact k06a27_ok p
  · exact k06a28_ok p
  · exact k06a29_ok p
  · exact k06a30_ok p
  · exact k06a31_ok p
#print axioms row6z3

lemma row6z4 (p : Plan) (b : Fin 8) : Won p true (.main 6) (.copy 3 b) := by
  fin_cases b
  · exact k06a32_ok p
  · exact k06a33_ok p
  · exact k06a34_ok p
  · exact k06a35_ok p
  · exact k06a36_ok p
  · exact k06a37_ok p
  · exact k06a38_ok p
  · exact k06a39_ok p
#print axioms row6z4

end DT.Tiles25
