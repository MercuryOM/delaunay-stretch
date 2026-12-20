import Cloud03Z25
import Cloud12Z25
import Cloud13Z25
import Cloud14Z25
import Cloud16Z25
import Cloud18Z25
import Cloud20Z25
import Cloud21Z25
import Cloud22Z25
import Cloud24Z25
import Family25
import Hinge25
import Merge25
import Slots25
import Tight25
open DT DT.Layer20 DT.Lean24M
namespace DT.Tiles25
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192

lemma row10z0 (p : Plan) (b : Fin 8) : (2:Fin 8) ≤ b → Duet p 2 b 0 := by
  fin_cases b
  · intro h; exact False.elim ((by decide : ¬(2:Fin 8) ≤ 0) h)
  · intro h; exact False.elim ((by decide : ¬(2:Fin 8) ≤ 1) h)
  · exact fun _ => duet (k10a10_ok p)
  · exact fun _ => duet (k10a11_ok p)
  · exact fun _ => duet (k10a12_ok p)
  · exact fun _ => duet (k10a13_ok p)
  · exact fun _ => duet (k10a14_ok p)
  · exact fun _ => duet (k10a15_ok p)
#print axioms row10z0

lemma row10z1 (p : Plan) (b : Fin 8) : Duet p 2 b 1 := by
  fin_cases b
  · exact duet (k10a16_ok p)
  · exact duet (k10a17_ok p)
  · exact duet (k10a18_ok p)
  · exact duet (k10a19_ok p)
  · exact duet (k10a20_ok p)
  · exact duet (k10a21_ok p)
  · exact duet (k10a22_ok p)
  · exact duet (k10a23_ok p)
#print axioms row10z1

lemma row10z2 (p : Plan) (b : Fin 8) : Duet p 2 b 2 := by
  fin_cases b
  · exact duet (k10a24_ok p)
  · exact duet (k10a25_ok p)
  · exact duet (k10a26_ok p)
  · exact duet (k10a27_ok p)
  · exact duet (k10a28_ok p)
  · exact duet (k10a29_ok p)
  · exact duet (k10a30_ok p)
  · exact duet (k10a31_ok p)
#print axioms row10z2

lemma row10z3 (p : Plan) (b : Fin 8) : Duet p 2 b 3 := by
  fin_cases b
  · exact duet (k10a32_ok p)
  · exact duet (k10a33_ok p)
  · exact duet (k10a34_ok p)
  · exact duet (k10a35_ok p)
  · exact duet (k10a36_ok p)
  · exact duet (k10a37_ok p)
  · exact duet (k10a38_ok p)
  · exact duet (k10a39_ok p)
#print axioms row10z3

lemma row10z4 (p : Plan) (b : Fin 8) : Duet p 2 b 4 := by
  fin_cases b
  · exact duet (k10a40_ok p)
  · exact duet (k10a41_ok p)
  · exact duet (k10a42_ok p)
  · exact duet (k10a43_ok p)
  · exact duet (k10a44_ok p)
  · exact duet (k10a45_ok p)
  · exact duet (k10a46_ok p)
  · exact duet (k10a47_ok p)
#print axioms row10z4

end DT.Tiles25
