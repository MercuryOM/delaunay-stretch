import Cloud07Z25
import Cloud08Z25
import Cloud10Z25
import Cloud11Z25
import Cloud13Z25
import Cloud14Z25
import Cloud15Z25
import Cloud16Z25
import Cloud17Z25
import Cloud18Z25
import Cloud19Z25
import Cloud21Z25
import Cloud22Z25
import Family25
import Hinge25
open DT DT.Layer20 DT.Lean24M
namespace DT.Tiles25
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192

lemma row0z0 (p : Plan) (b : Fin 8) : (0:Fin 8) ≤ b → Won p true (.main 0) (.main b) := by
  fin_cases b
  · exact fun _ => k00a00_ok p
  · exact fun _ => k00a01_ok p
  · exact fun _ => k00a02_ok p
  · exact fun _ => k00a03_ok p
  · exact fun _ => k00a04_ok p
  · exact fun _ => k00a05_ok p
  · exact fun _ => k00a06_ok p
  · exact fun _ => k00a07_ok p
#print axioms row0z0

lemma row0z1 (p : Plan) (b : Fin 8) : Won p true (.main 0) (.copy 0 b) := by
  fin_cases b
  · exact k00a08_ok p
  · exact k00a09_ok p
  · exact k00a10_ok p
  · exact k00a11_ok p
  · exact k00a12_ok p
  · exact k00a13_ok p
  · exact k00a14_ok p
  · exact k00a15_ok p
#print axioms row0z1

lemma row0z2 (p : Plan) (b : Fin 8) : Won p true (.main 0) (.copy 1 b) := by
  fin_cases b
  · exact k00a16_ok p
  · exact k00a17_ok p
  · exact k00a18_ok p
  · exact k00a19_ok p
  · exact k00a20_ok p
  · exact k00a21_ok p
  · exact k00a22_ok p
  · exact k00a23_ok p
#print axioms row0z2

lemma row0z3 (p : Plan) (b : Fin 8) : Won p true (.main 0) (.copy 2 b) := by
  fin_cases b
  · exact k00a24_ok p
  · exact k00a25_ok p
  · exact k00a26_ok p
  · exact k00a27_ok p
  · exact k00a28_ok p
  · exact k00a29_ok p
  · exact k00a30_ok p
  · exact k00a31_ok p
#print axioms row0z3

lemma row0z4 (p : Plan) (b : Fin 8) : Won p true (.main 0) (.copy 3 b) := by
  fin_cases b
  · exact k00a32_ok p
  · exact k00a33_ok p
  · exact k00a34_ok p
  · exact k00a35_ok p
  · exact k00a36_ok p
  · exact k00a37_ok p
  · exact k00a38_ok p
  · exact k00a39_ok p
#print axioms row0z4

end DT.Tiles25
