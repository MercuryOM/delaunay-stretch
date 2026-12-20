import Cloud18Z25
import Cloud21Z25
import Cloud22Z25
import Cloud25Z25
import Family25
import Flying25
import Fold25
import Hinge25
import Merge25
import Saturate25
import Slots25
open DT DT.Layer20 DT.Lean24M
namespace DT.Tiles25
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192

lemma row14z0 (p : Plan) (b : Fin 8) : (6:Fin 8) ≤ b → Duet p 6 b 0 := by
  fin_cases b
  · intro h; exact False.elim ((by decide : ¬(6:Fin 8) ≤ 0) h)
  · intro h; exact False.elim ((by decide : ¬(6:Fin 8) ≤ 1) h)
  · intro h; exact False.elim ((by decide : ¬(6:Fin 8) ≤ 2) h)
  · intro h; exact False.elim ((by decide : ¬(6:Fin 8) ≤ 3) h)
  · intro h; exact False.elim ((by decide : ¬(6:Fin 8) ≤ 4) h)
  · intro h; exact False.elim ((by decide : ¬(6:Fin 8) ≤ 5) h)
  · exact fun _ => duet (k14a14_ok p)
  · exact fun _ => duet (k14a15_ok p)
#print axioms row14z0

lemma row14z1 (p : Plan) (b : Fin 8) : Duet p 6 b 1 := by
  fin_cases b
  · exact duet (k14a16_ok p)
  · exact duet (k14a17_ok p)
  · exact duet (k14a18_ok p)
  · exact duet (k14a19_ok p)
  · exact duet (k14a20_ok p)
  · exact duet (k14a21_ok p)
  · exact duet (k14a22_ok p)
  · exact duet (k14a23_ok p)
#print axioms row14z1

lemma row14z2 (p : Plan) (b : Fin 8) : Duet p 6 b 2 := by
  fin_cases b
  · exact duet (k14a24_ok p)
  · exact duet (k14a25_ok p)
  · exact duet (k14a26_ok p)
  · exact duet (k14a27_ok p)
  · exact duet (k14a28_ok p)
  · exact duet (k14a29_ok p)
  · exact duet (k14a30_ok p)
  · exact duet (k14a31_ok p)
#print axioms row14z2

lemma row14z3 (p : Plan) (b : Fin 8) : Duet p 6 b 3 := by
  fin_cases b
  · exact duet (k14a32_ok p)
  · exact duet (k14a33_ok p)
  · exact duet (k14a34_ok p)
  · exact duet (k14a35_ok p)
  · exact duet (k14a36_ok p)
  · exact duet (k14a37_ok p)
  · exact duet (k14a38_ok p)
  · exact duet (k14a39_ok p)
#print axioms row14z3

lemma row14z4 (p : Plan) (b : Fin 8) : Duet p 6 b 4 := by
  fin_cases b
  · exact duet (k14a40_ok p)
  · exact duet (k14a41_ok p)
  · exact duet (k14a42_ok p)
  · exact duet (k14a43_ok p)
  · exact duet (k14a44_ok p)
  · exact duet (k14a45_ok p)
  · exact duet (k14a46_ok p)
  · exact duet (k14a47_ok p)
#print axioms row14z4

end DT.Tiles25
