import Cloud20Z25
import Cloud21Z25
import Cloud24Z25
import Cloud25Z25
import Family25
import Hinge25
open DT DT.Layer20 DT.Lean24M
namespace DT.Tiles25
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192

lemma row12z0 (p : Plan) (b : Fin 8) : (4:Fin 8) ≤ b → Duet p 4 b 0 := by
  fin_cases b
  · intro h; exact False.elim ((by decide : ¬(4:Fin 8) ≤ 0) h)
  · intro h; exact False.elim ((by decide : ¬(4:Fin 8) ≤ 1) h)
  · intro h; exact False.elim ((by decide : ¬(4:Fin 8) ≤ 2) h)
  · intro h; exact False.elim ((by decide : ¬(4:Fin 8) ≤ 3) h)
  · exact fun _ => duet (k12a12_ok p)
  · exact fun _ => duet (k12a13_ok p)
  · exact fun _ => duet (k12a14_ok p)
  · exact fun _ => duet (k12a15_ok p)
#print axioms row12z0

lemma row12z1 (p : Plan) (b : Fin 8) : Duet p 4 b 1 := by
  fin_cases b
  · exact duet (k12a16_ok p)
  · exact duet (k12a17_ok p)
  · exact duet (k12a18_ok p)
  · exact duet (k12a19_ok p)
  · exact duet (k12a20_ok p)
  · exact duet (k12a21_ok p)
  · exact duet (k12a22_ok p)
  · exact duet (k12a23_ok p)
#print axioms row12z1

lemma row12z2 (p : Plan) (b : Fin 8) : Duet p 4 b 2 := by
  fin_cases b
  · exact duet (k12a24_ok p)
  · exact duet (k12a25_ok p)
  · exact duet (k12a26_ok p)
  · exact duet (k12a27_ok p)
  · exact duet (k12a28_ok p)
  · exact duet (k12a29_ok p)
  · exact duet (k12a30_ok p)
  · exact duet (k12a31_ok p)
#print axioms row12z2

lemma row12z3 (p : Plan) (b : Fin 8) : Duet p 4 b 3 := by
  fin_cases b
  · exact duet (k12a32_ok p)
  · exact duet (k12a33_ok p)
  · exact duet (k12a34_ok p)
  · exact duet (k12a35_ok p)
  · exact duet (k12a36_ok p)
  · exact duet (k12a37_ok p)
  · exact duet (k12a38_ok p)
  · exact duet (k12a39_ok p)
#print axioms row12z3

lemma row12z4 (p : Plan) (b : Fin 8) : Duet p 4 b 4 := by
  fin_cases b
  · exact duet (k12a40_ok p)
  · exact duet (k12a41_ok p)
  · exact duet (k12a42_ok p)
  · exact duet (k12a43_ok p)
  · exact duet (k12a44_ok p)
  · exact duet (k12a45_ok p)
  · exact duet (k12a46_ok p)
  · exact duet (k12a47_ok p)
#print axioms row12z4

end DT.Tiles25
