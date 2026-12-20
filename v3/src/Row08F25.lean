import Branch25
import Cloud00Z25
import Cloud09Z25
import Cloud13Z25
import Cloud14Z25
import Cloud15Z25
import Cloud16Z25
import Cloud17Z25
import Cloud18Z25
import Cloud19Z25
import Family25
import Fold25
import Hinge25
import Merge25
import Slots25
open DT DT.Layer20 DT.Lean24M
namespace DT.Tiles25
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192

lemma row8z0 (p : Plan) (b : Fin 8) : (0:Fin 8) ≤ b → Duet p 0 b 0 := by
  fin_cases b
  · exact fun _ => duet (k08a08_ok p)
  · exact fun _ => duet (k08a09_ok p)
  · exact fun _ => duet (k08a10_ok p)
  · exact fun _ => duet (k08a11_ok p)
  · exact fun _ => duet (k08a12_ok p)
  · exact fun _ => duet (k08a13_ok p)
  · exact fun _ => duet (k08a14_ok p)
  · exact fun _ => nodeD p
#print axioms row8z0

lemma row8z1 (p : Plan) (b : Fin 8) : Duet p 0 b 1 := by
  fin_cases b
  · exact duet (k08a16_ok p)
  · exact duet (k08a17_ok p)
  · exact duet (k08a18_ok p)
  · exact duet (k08a19_ok p)
  · exact duet (k08a20_ok p)
  · exact duet (k08a21_ok p)
  · exact duet (k08a22_ok p)
  · exact duet (k08a23_ok p)
#print axioms row8z1

lemma row8z2 (p : Plan) (b : Fin 8) : Duet p 0 b 2 := by
  fin_cases b
  · exact duet (k08a24_ok p)
  · exact duet (k08a25_ok p)
  · exact duet (k08a26_ok p)
  · exact duet (k08a27_ok p)
  · exact duet (k08a28_ok p)
  · exact duet (k08a29_ok p)
  · exact duet (k08a30_ok p)
  · exact duet (k08a31_ok p)
#print axioms row8z2

lemma row8z3 (p : Plan) (b : Fin 8) : Duet p 0 b 3 := by
  fin_cases b
  · exact duet (k08a32_ok p)
  · exact duet (k08a33_ok p)
  · exact duet (k08a34_ok p)
  · exact duet (k08a35_ok p)
  · exact duet (k08a36_ok p)
  · exact duet (k08a37_ok p)
  · exact duet (k08a38_ok p)
  · exact duet (k08a39_ok p)
#print axioms row8z3

lemma row8z4 (p : Plan) (b : Fin 8) : Duet p 0 b 4 := by
  fin_cases b
  · exact duet (k08a40_ok p)
  · exact duet (k08a41_ok p)
  · exact duet (k08a42_ok p)
  · exact duet (k08a43_ok p)
  · exact duet (k08a44_ok p)
  · exact duet (k08a45_ok p)
  · exact duet (k08a46_ok p)
  · exact duet (k08a47_ok p)
#print axioms row8z4

end DT.Tiles25
