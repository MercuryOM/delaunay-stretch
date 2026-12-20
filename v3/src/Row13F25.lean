import Cloud04Z25
import Cloud14Z25
import Cloud18Z25
import Cloud21Z25
import Cloud22Z25
import Cloud25Z25
import Edge19R13M25
import Family25
import Hinge25
import Merge25
import Saturate25
open DT DT.Layer20 DT.Lean24M
namespace DT.Tiles25
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192

lemma row13z0 (p : Plan) (b : Fin 8) : (5:Fin 8) ≤ b → Duet p 5 b 0 := by
  fin_cases b
  · intro h; exact False.elim ((by decide : ¬(5:Fin 8) ≤ 0) h)
  · intro h; exact False.elim ((by decide : ¬(5:Fin 8) ≤ 1) h)
  · intro h; exact False.elim ((by decide : ¬(5:Fin 8) ≤ 2) h)
  · intro h; exact False.elim ((by decide : ¬(5:Fin 8) ≤ 3) h)
  · intro h; exact False.elim ((by decide : ¬(5:Fin 8) ≤ 4) h)
  · exact fun _ => duet (k13a13_ok p)
  · exact fun _ => duet (k13a14_ok p)
  · exact fun _ => duet (k13a15_ok p)
#print axioms row13z0

lemma row13z1 (p : Plan) (b : Fin 8) : Duet p 5 b 1 := by
  fin_cases b
  · exact duet (k13a16_ok p)
  · exact duet (k13a17_ok p)
  · exact duet (k13a18_ok p)
  · exact duet (k13a19_ok p)
  · exact duet (k13a20_ok p)
  · exact duet (k13a21_ok p)
  · exact duet (k13a22_ok p)
  · exact duet (k13a23_ok p)
#print axioms row13z1

lemma row13z2 (p : Plan) (b : Fin 8) : Duet p 5 b 2 := by
  fin_cases b
  · exact duet (k13a24_ok p)
  · exact duet (k13a25_ok p)
  · exact duet (k13a26_ok p)
  · exact duet (k13a27_ok p)
  · exact duet (k13a28_ok p)
  · exact duet (k13a29_ok p)
  · exact duet (k13a30_ok p)
  · exact duet (k13a31_ok p)
#print axioms row13z2

lemma row13z3 (p : Plan) (b : Fin 8) : Duet p 5 b 3 := by
  fin_cases b
  · exact duet (k13a32_ok p)
  · exact duet (k13a33_ok p)
  · exact duet (k13a34_ok p)
  · exact duet (k13a35_ok p)
  · exact duet (k13a36_ok p)
  · exact duet (k13a37_ok p)
  · exact duet (k13a38_ok p)
  · exact duet (k13a39_ok p)
#print axioms row13z3

lemma row13z4 (p : Plan) (b : Fin 8) : Duet p 5 b 4 := by
  fin_cases b
  · exact duet (k13a40_ok p)
  · exact duet (k13a41_ok p)
  · exact duet (k13a42_ok p)
  · exact duet (k13a43_ok p)
  · exact duet (k13a44_ok p)
  · exact duet (k13a45_ok p)
  · exact duet (k13a46_ok p)
  · exact duet (k13a47_ok p)
#print axioms row13z4

end DT.Tiles25
