import Cloud14Z25
import Cloud17Z25
import Cloud20Z25
import Cloud21Z25
import Cloud22Z25
import Cloud25Z25
import Family25
import Hinge25
open DT DT.Layer20 DT.Lean24M
namespace DT.Tiles25
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192

lemma row15z0 (p : Plan) (b : Fin 8) : (7:Fin 8) ≤ b → Duet p 7 b 0 := by
  fin_cases b
  · intro h; exact False.elim ((by decide : ¬(7:Fin 8) ≤ 0) h)
  · intro h; exact False.elim ((by decide : ¬(7:Fin 8) ≤ 1) h)
  · intro h; exact False.elim ((by decide : ¬(7:Fin 8) ≤ 2) h)
  · intro h; exact False.elim ((by decide : ¬(7:Fin 8) ≤ 3) h)
  · intro h; exact False.elim ((by decide : ¬(7:Fin 8) ≤ 4) h)
  · intro h; exact False.elim ((by decide : ¬(7:Fin 8) ≤ 5) h)
  · intro h; exact False.elim ((by decide : ¬(7:Fin 8) ≤ 6) h)
  · exact fun _ => duet (k15a15_ok p)
#print axioms row15z0

lemma row15z1 (p : Plan) (b : Fin 8) : Duet p 7 b 1 := by
  fin_cases b
  · exact duet (k15a16_ok p)
  · exact duet (k15a17_ok p)
  · exact duet (k15a18_ok p)
  · exact duet (k15a19_ok p)
  · exact duet (k15a20_ok p)
  · exact duet (k15a21_ok p)
  · exact duet (k15a22_ok p)
  · exact duet (k15a23_ok p)
#print axioms row15z1

lemma row15z2 (p : Plan) (b : Fin 8) : Duet p 7 b 2 := by
  fin_cases b
  · exact duet (k15a24_ok p)
  · exact duet (k15a25_ok p)
  · exact duet (k15a26_ok p)
  · exact duet (k15a27_ok p)
  · exact duet (k15a28_ok p)
  · exact duet (k15a29_ok p)
  · exact duet (k15a30_ok p)
  · exact duet (k15a31_ok p)
#print axioms row15z2

lemma row15z3 (p : Plan) (b : Fin 8) : Duet p 7 b 3 := by
  fin_cases b
  · exact duet (k15a32_ok p)
  · exact duet (k15a33_ok p)
  · exact duet (k15a34_ok p)
  · exact duet (k15a35_ok p)
  · exact duet (k15a36_ok p)
  · exact duet (k15a37_ok p)
  · exact duet (k15a38_ok p)
  · exact duet (k15a39_ok p)
#print axioms row15z3

lemma row15z4 (p : Plan) (b : Fin 8) : Duet p 7 b 4 := by
  fin_cases b
  · exact duet (k15a40_ok p)
  · exact duet (k15a41_ok p)
  · exact duet (k15a42_ok p)
  · exact duet (k15a43_ok p)
  · exact duet (k15a44_ok p)
  · exact duet (k15a45_ok p)
  · exact duet (k15a46_ok p)
  · exact duet (k15a47_ok p)
#print axioms row15z4

end DT.Tiles25
