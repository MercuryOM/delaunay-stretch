import Cloud06Z25
import Cloud10Z25
import Cloud14Z25
import Cloud21Z25
import Cloud22Z25
import Cloud24Z25
import Family25
import Flying25
import Fold25
import Hinge25
import Merge25
import RailGate25
open DT DT.Layer20 DT.Lean24M
namespace DT.Tiles25
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192

lemma row11z0 (p : Plan) (b : Fin 8) : (3:Fin 8) ≤ b → Duet p 3 b 0 := by
  fin_cases b
  · intro h; exact False.elim ((by decide : ¬(3:Fin 8) ≤ 0) h)
  · intro h; exact False.elim ((by decide : ¬(3:Fin 8) ≤ 1) h)
  · intro h; exact False.elim ((by decide : ¬(3:Fin 8) ≤ 2) h)
  · exact fun _ => duet (k11a11_ok p)
  · exact fun _ => duet (k11a12_ok p)
  · exact fun _ => duet (k11a13_ok p)
  · exact fun _ => duet (k11a14_ok p)
  · exact fun _ => duet (k11a15_ok p)
#print axioms row11z0

lemma row11z1 (p : Plan) (b : Fin 8) : Duet p 3 b 1 := by
  fin_cases b
  · exact nodeL p
  · exact duet (k11a17_ok p)
  · exact duet (k11a18_ok p)
  · exact duet (k11a19_ok p)
  · exact duet (k11a20_ok p)
  · exact duet (k11a21_ok p)
  · exact duet (k11a22_ok p)
  · exact duet (k11a23_ok p)
#print axioms row11z1

lemma row11z2 (p : Plan) (b : Fin 8) : Duet p 3 b 2 := by
  fin_cases b
  · exact duet (k11a24_ok p)
  · exact duet (k11a25_ok p)
  · exact duet (k11a26_ok p)
  · exact duet (k11a27_ok p)
  · exact duet (k11a28_ok p)
  · exact duet (k11a29_ok p)
  · exact duet (k11a30_ok p)
  · exact duet (k11a31_ok p)
#print axioms row11z2

lemma row11z3 (p : Plan) (b : Fin 8) : Duet p 3 b 3 := by
  fin_cases b
  · exact duet (k11a32_ok p)
  · exact duet (k11a33_ok p)
  · exact duet (k11a34_ok p)
  · exact duet (k11a35_ok p)
  · exact duet (k11a36_ok p)
  · exact duet (k11a37_ok p)
  · exact duet (k11a38_ok p)
  · exact duet (k11a39_ok p)
#print axioms row11z3

lemma row11z4 (p : Plan) (b : Fin 8) : Duet p 3 b 4 := by
  fin_cases b
  · exact duet (k11a40_ok p)
  · exact duet (k11a41_ok p)
  · exact duet (k11a42_ok p)
  · exact duet (k11a43_ok p)
  · exact duet (k11a44_ok p)
  · exact duet (k11a45_ok p)
  · exact duet (k11a46_ok p)
  · exact duet (k11a47_ok p)
#print axioms row11z4

end DT.Tiles25
