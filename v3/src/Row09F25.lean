import Cloud11Z25
import Cloud21Z25
import Cloud22Z25
import Cloud24Z25
import Family25
import Hinge25
import Saturate25
open DT DT.Layer20 DT.Lean24M
namespace DT.Tiles25
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192

lemma row9z0 (p : Plan) (b : Fin 8) : (1:Fin 8) ≤ b → Duet p 1 b 0 := by
  fin_cases b
  · intro h; exact False.elim ((by decide : ¬(1:Fin 8) ≤ 0) h)
  · exact fun _ => duet (k09a09_ok p)
  · exact fun _ => duet (k09a10_ok p)
  · exact fun _ => duet (k09a11_ok p)
  · exact fun _ => duet (k09a12_ok p)
  · exact fun _ => duet (k09a13_ok p)
  · exact fun _ => duet (k09a14_ok p)
  · exact fun _ => duet (k09a15_ok p)
#print axioms row9z0

lemma row9z1 (p : Plan) (b : Fin 8) : Duet p 1 b 1 := by
  fin_cases b
  · exact duet (k09a16_ok p)
  · exact duet (k09a17_ok p)
  · exact duet (k09a18_ok p)
  · exact duet (k09a19_ok p)
  · exact duet (k09a20_ok p)
  · exact duet (k09a21_ok p)
  · exact duet (k09a22_ok p)
  · exact duet (k09a23_ok p)
#print axioms row9z1

lemma row9z2 (p : Plan) (b : Fin 8) : Duet p 1 b 2 := by
  fin_cases b
  · exact duet (k09a24_ok p)
  · exact duet (k09a25_ok p)
  · exact duet (k09a26_ok p)
  · exact duet (k09a27_ok p)
  · exact duet (k09a28_ok p)
  · exact duet (k09a29_ok p)
  · exact duet (k09a30_ok p)
  · exact duet (k09a31_ok p)
#print axioms row9z2

lemma row9z3 (p : Plan) (b : Fin 8) : Duet p 1 b 3 := by
  fin_cases b
  · exact duet (k09a32_ok p)
  · exact duet (k09a33_ok p)
  · exact duet (k09a34_ok p)
  · exact duet (k09a35_ok p)
  · exact duet (k09a36_ok p)
  · exact duet (k09a37_ok p)
  · exact duet (k09a38_ok p)
  · exact duet (k09a39_ok p)
#print axioms row9z3

lemma row9z4 (p : Plan) (b : Fin 8) : Duet p 1 b 4 := by
  fin_cases b
  · exact duet (k09a40_ok p)
  · exact duet (k09a41_ok p)
  · exact duet (k09a42_ok p)
  · exact duet (k09a43_ok p)
  · exact duet (k09a44_ok p)
  · exact duet (k09a45_ok p)
  · exact duet (k09a46_ok p)
  · exact duet (k09a47_ok p)
#print axioms row9z4

end DT.Tiles25
