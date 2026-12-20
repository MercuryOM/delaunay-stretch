import Cloud18Z25
import Cloud20Z25
import Cloud22Z25
import Cloud23Z25
import Cloud24Z25
import Family25
import Flying25
import Fold25
import Hinge25
import Merge25
import Saturate25
import Slots25
open DT DT.Layer20 DT.Lean24M
namespace DT.Tiles25
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192

lemma row7z0 (p : Plan) (b : Fin 8) : (7:Fin 8) ≤ b → Won p true (.main 7) (.main b) := by
  fin_cases b
  · intro h; exact False.elim ((by decide : ¬(7:Fin 8) ≤ 0) h)
  · intro h; exact False.elim ((by decide : ¬(7:Fin 8) ≤ 1) h)
  · intro h; exact False.elim ((by decide : ¬(7:Fin 8) ≤ 2) h)
  · intro h; exact False.elim ((by decide : ¬(7:Fin 8) ≤ 3) h)
  · intro h; exact False.elim ((by decide : ¬(7:Fin 8) ≤ 4) h)
  · intro h; exact False.elim ((by decide : ¬(7:Fin 8) ≤ 5) h)
  · intro h; exact False.elim ((by decide : ¬(7:Fin 8) ≤ 6) h)
  · exact fun _ => k07a07_ok p
#print axioms row7z0

lemma row7z1 (p : Plan) (b : Fin 8) : Won p true (.main 7) (.copy 0 b) := by
  fin_cases b
  · exact k07a08_ok p
  · exact k07a09_ok p
  · exact k07a10_ok p
  · exact k07a11_ok p
  · exact k07a12_ok p
  · exact k07a13_ok p
  · exact k07a14_ok p
  · exact k07a15_ok p
#print axioms row7z1

lemma row7z2 (p : Plan) (b : Fin 8) : Won p true (.main 7) (.copy 1 b) := by
  fin_cases b
  · exact k07a16_ok p
  · exact k07a17_ok p
  · exact k07a18_ok p
  · exact k07a19_ok p
  · exact k07a20_ok p
  · exact k07a21_ok p
  · exact k07a22_ok p
  · exact k07a23_ok p
#print axioms row7z2

lemma row7z3 (p : Plan) (b : Fin 8) : Won p true (.main 7) (.copy 2 b) := by
  fin_cases b
  · exact k07a24_ok p
  · exact k07a25_ok p
  · exact k07a26_ok p
  · exact k07a27_ok p
  · exact k07a28_ok p
  · exact k07a29_ok p
  · exact k07a30_ok p
  · exact k07a31_ok p
#print axioms row7z3

lemma row7z4 (p : Plan) (b : Fin 8) : Won p true (.main 7) (.copy 3 b) := by
  fin_cases b
  · exact k07a32_ok p
  · exact k07a33_ok p
  · exact k07a34_ok p
  · exact k07a35_ok p
  · exact k07a36_ok p
  · exact k07a37_ok p
  · exact k07a38_ok p
  · exact k07a39_ok p
#print axioms row7z4

end DT.Tiles25
