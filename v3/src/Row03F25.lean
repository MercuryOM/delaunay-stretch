import Cloud12Z25
import Cloud21Z25
import Cloud22Z25
import Cloud23Z25
import Family25
import Hinge25
open DT DT.Layer20 DT.Lean24M
namespace DT.Tiles25
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192

lemma row3z0 (p : Plan) (b : Fin 8) : (3:Fin 8) ≤ b → Won p true (.main 3) (.main b) := by
  fin_cases b
  · intro h; exact False.elim ((by decide : ¬(3:Fin 8) ≤ 0) h)
  · intro h; exact False.elim ((by decide : ¬(3:Fin 8) ≤ 1) h)
  · intro h; exact False.elim ((by decide : ¬(3:Fin 8) ≤ 2) h)
  · exact fun _ => k03a03_ok p
  · exact fun _ => k03a04_ok p
  · exact fun _ => k03a05_ok p
  · exact fun _ => k03a06_ok p
  · exact fun _ => k03a07_ok p
#print axioms row3z0

lemma row3z1 (p : Plan) (b : Fin 8) : Won p true (.main 3) (.copy 0 b) := by
  fin_cases b
  · exact k03a08_ok p
  · exact k03a09_ok p
  · exact k03a10_ok p
  · exact k03a11_ok p
  · exact k03a12_ok p
  · exact k03a13_ok p
  · exact k03a14_ok p
  · exact k03a15_ok p
#print axioms row3z1

lemma row3z2 (p : Plan) (b : Fin 8) : Won p true (.main 3) (.copy 1 b) := by
  fin_cases b
  · exact k03a16_ok p
  · exact k03a17_ok p
  · exact k03a18_ok p
  · exact k03a19_ok p
  · exact k03a20_ok p
  · exact k03a21_ok p
  · exact k03a22_ok p
  · exact k03a23_ok p
#print axioms row3z2

lemma row3z3 (p : Plan) (b : Fin 8) : Won p true (.main 3) (.copy 2 b) := by
  fin_cases b
  · exact k03a24_ok p
  · exact k03a25_ok p
  · exact k03a26_ok p
  · exact k03a27_ok p
  · exact k03a28_ok p
  · exact k03a29_ok p
  · exact k03a30_ok p
  · exact k03a31_ok p
#print axioms row3z3

lemma row3z4 (p : Plan) (b : Fin 8) : Won p true (.main 3) (.copy 3 b) := by
  fin_cases b
  · exact k03a32_ok p
  · exact k03a33_ok p
  · exact k03a34_ok p
  · exact k03a35_ok p
  · exact k03a36_ok p
  · exact k03a37_ok p
  · exact k03a38_ok p
  · exact k03a39_ok p
#print axioms row3z4

end DT.Tiles25
