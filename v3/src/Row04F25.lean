import Cloud13Z25
import Cloud18Z25
import Cloud19Z25
import Cloud20Z25
import Cloud23Z25
import Family25
import Hinge25
open DT DT.Layer20 DT.Lean24M
namespace DT.Tiles25
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192

lemma row4z0 (p : Plan) (b : Fin 8) : (4:Fin 8) ≤ b → Won p true (.main 4) (.main b) := by
  fin_cases b
  · intro h; exact False.elim ((by decide : ¬(4:Fin 8) ≤ 0) h)
  · intro h; exact False.elim ((by decide : ¬(4:Fin 8) ≤ 1) h)
  · intro h; exact False.elim ((by decide : ¬(4:Fin 8) ≤ 2) h)
  · intro h; exact False.elim ((by decide : ¬(4:Fin 8) ≤ 3) h)
  · exact fun _ => k04a04_ok p
  · exact fun _ => k04a05_ok p
  · exact fun _ => k04a06_ok p
  · exact fun _ => k04a07_ok p
#print axioms row4z0

lemma row4z1 (p : Plan) (b : Fin 8) : Won p true (.main 4) (.copy 0 b) := by
  fin_cases b
  · exact k04a08_ok p
  · exact k04a09_ok p
  · exact k04a10_ok p
  · exact k04a11_ok p
  · exact k04a12_ok p
  · exact k04a13_ok p
  · exact k04a14_ok p
  · exact k04a15_ok p
#print axioms row4z1

lemma row4z2 (p : Plan) (b : Fin 8) : Won p true (.main 4) (.copy 1 b) := by
  fin_cases b
  · exact k04a16_ok p
  · exact k04a17_ok p
  · exact k04a18_ok p
  · exact k04a19_ok p
  · exact k04a20_ok p
  · exact k04a21_ok p
  · exact k04a22_ok p
  · exact k04a23_ok p
#print axioms row4z2

lemma row4z3 (p : Plan) (b : Fin 8) : Won p true (.main 4) (.copy 2 b) := by
  fin_cases b
  · exact k04a24_ok p
  · exact k04a25_ok p
  · exact k04a26_ok p
  · exact k04a27_ok p
  · exact k04a28_ok p
  · exact k04a29_ok p
  · exact k04a30_ok p
  · exact k04a31_ok p
#print axioms row4z3

lemma row4z4 (p : Plan) (b : Fin 8) : Won p true (.main 4) (.copy 3 b) := by
  fin_cases b
  · exact k04a32_ok p
  · exact k04a33_ok p
  · exact k04a34_ok p
  · exact k04a35_ok p
  · exact k04a36_ok p
  · exact k04a37_ok p
  · exact k04a38_ok p
  · exact k04a39_ok p
#print axioms row4z4

end DT.Tiles25
