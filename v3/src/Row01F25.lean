import Cloud02Z25
import Cloud11Z25
import Cloud12Z25
import Cloud13Z25
import Cloud14Z25
import Cloud16Z25
import Cloud18Z25
import Cloud20Z25
import Cloud21Z25
import Cloud22Z25
import Edge1R4M25
import Family25
import Hinge25
import Merge25
import RailGate25
import Saturate25
import Slots25
import Zoom1R6M25
open DT DT.Layer20 DT.Lean24M
namespace DT.Tiles25
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192

lemma row1z0 (p : Plan) (b : Fin 8) : (1:Fin 8) ≤ b → Won p true (.main 1) (.main b) := by
  fin_cases b
  · intro h; exact False.elim ((by decide : ¬(1:Fin 8) ≤ 0) h)
  · exact fun _ => k01a01_ok p
  · exact fun _ => k01a02_ok p
  · exact fun _ => k01a03_ok p
  · exact fun _ => k01a04_ok p
  · exact fun _ => k01a05_ok p
  · exact fun _ => k01a06_ok p
  · exact fun _ => k01a07_ok p
#print axioms row1z0

lemma row1z1 (p : Plan) (b : Fin 8) : Won p true (.main 1) (.copy 0 b) := by
  fin_cases b
  · exact k01a08_ok p
  · exact k01a09_ok p
  · exact k01a10_ok p
  · exact k01a11_ok p
  · exact k01a12_ok p
  · exact k01a13_ok p
  · exact k01a14_ok p
  · exact k01a15_ok p
#print axioms row1z1

lemma row1z2 (p : Plan) (b : Fin 8) : Won p true (.main 1) (.copy 1 b) := by
  fin_cases b
  · exact k01a16_ok p
  · exact k01a17_ok p
  · exact k01a18_ok p
  · exact k01a19_ok p
  · exact k01a20_ok p
  · exact k01a21_ok p
  · exact k01a22_ok p
  · exact k01a23_ok p
#print axioms row1z2

lemma row1z3 (p : Plan) (b : Fin 8) : Won p true (.main 1) (.copy 2 b) := by
  fin_cases b
  · exact k01a24_ok p
  · exact k01a25_ok p
  · exact k01a26_ok p
  · exact k01a27_ok p
  · exact k01a28_ok p
  · exact k01a29_ok p
  · exact k01a30_ok p
  · exact k01a31_ok p
#print axioms row1z3

lemma row1z4 (p : Plan) (b : Fin 8) : Won p true (.main 1) (.copy 3 b) := by
  fin_cases b
  · exact k01a32_ok p
  · exact k01a33_ok p
  · exact k01a34_ok p
  · exact k01a35_ok p
  · exact k01a36_ok p
  · exact k01a37_ok p
  · exact k01a38_ok p
  · exact k01a39_ok p
#print axioms row1z4

end DT.Tiles25
