import Cloud01Z25
import Cloud09Z25
import Cloud12Z25
import Cloud20Z25
import Cloud21Z25
import Cloud22Z25
import Edge2R3M25
import Family25
import Flying25
import Hinge25
import Merge25
import RailGate25
import Zoom2R5M25
open DT DT.Layer20 DT.Lean24M
namespace DT.Tiles25
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192

lemma row2z0 (p : Plan) (b : Fin 8) : (2:Fin 8) ≤ b → Won p true (.main 2) (.main b) := by
  fin_cases b
  · intro h; exact False.elim ((by decide : ¬(2:Fin 8) ≤ 0) h)
  · intro h; exact False.elim ((by decide : ¬(2:Fin 8) ≤ 1) h)
  · exact fun _ => k02a02_ok p
  · exact fun _ => k02a03_ok p
  · exact fun _ => k02a04_ok p
  · exact fun _ => k02a05_ok p
  · exact fun _ => k02a06_ok p
  · exact fun _ => k02a07_ok p
#print axioms row2z0

lemma row2z1 (p : Plan) (b : Fin 8) : Won p true (.main 2) (.copy 0 b) := by
  fin_cases b
  · exact k02a08_ok p
  · exact k02a09_ok p
  · exact k02a10_ok p
  · exact k02a11_ok p
  · exact k02a12_ok p
  · exact k02a13_ok p
  · exact k02a14_ok p
  · exact k02a15_ok p
#print axioms row2z1

lemma row2z2 (p : Plan) (b : Fin 8) : Won p true (.main 2) (.copy 1 b) := by
  fin_cases b
  · exact k02a16_ok p
  · exact k02a17_ok p
  · exact k02a18_ok p
  · exact k02a19_ok p
  · exact k02a20_ok p
  · exact k02a21_ok p
  · exact k02a22_ok p
  · exact k02a23_ok p
#print axioms row2z2

lemma row2z3 (p : Plan) (b : Fin 8) : Won p true (.main 2) (.copy 2 b) := by
  fin_cases b
  · exact k02a24_ok p
  · exact k02a25_ok p
  · exact k02a26_ok p
  · exact k02a27_ok p
  · exact k02a28_ok p
  · exact k02a29_ok p
  · exact k02a30_ok p
  · exact k02a31_ok p
#print axioms row2z3

lemma row2z4 (p : Plan) (b : Fin 8) : Won p true (.main 2) (.copy 3 b) := by
  fin_cases b
  · exact k02a32_ok p
  · exact k02a33_ok p
  · exact k02a34_ok p
  · exact k02a35_ok p
  · exact k02a36_ok p
  · exact k02a37_ok p
  · exact k02a38_ok p
  · exact k02a39_ok p
#print axioms row2z4

end DT.Tiles25
