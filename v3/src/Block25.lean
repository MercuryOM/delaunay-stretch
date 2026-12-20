import Lean23N
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

def dotBox (a b c : PBox) : ZIv :=
  let dx := (ZIv.ofIv a.1).sub (ZIv.ofIv c.1)
  let dy := (ZIv.ofIv a.2).sub (ZIv.ofIv c.2)
  let ux := (ZIv.ofIv b.1).sub (ZIv.ofIv c.1)
  let uy := (ZIv.ofIv b.2).sub (ZIv.ofIv c.2)
  (dx.mul ux).add (dy.mul uy)
def corner (a b c : PBox) : ZIv := turnZ c a b
def clash (a b c d : PBox) :=
  let l := corner a b c
  let r := corner a b d
  l.pos && r.negB && ((l.mul (dotBox a b d)).sub (r.mul (dotBox a b c))).negB

noncomputable def cp (x y z : P) := (x 0-z 0)*(y 0-z 0)+(x 1-z 1)*(y 1-z 1)
lemma turn_rotate (x y z : P) : turn z x y = turn x y z := by
  unfold turn;ring
lemma inc_by_dot (x y z w : P) :
    inc x y z w = turn x y z * cp x y w - turn x y w * cp x y z := by
  rw [inc_eq_incRel]
  unfold incRel turn cp
  ring

variable {a b c d : PBox} {x y z w : P}
lemma dotBox_ok (h : a.mem x) (i : b.mem y) (j : c.mem z) :
    (dotBox a b c).mem (SR^2 * cp x y z) := by
  have v := (((ZIv.mem_ofIv h.1).sub (ZIv.mem_ofIv j.1)).mul
       ((ZIv.mem_ofIv i.1).sub (ZIv.mem_ofIv j.1))).add
     (((ZIv.mem_ofIv h.2).sub (ZIv.mem_ofIv j.2)).mul
       ((ZIv.mem_ofIv i.2).sub (ZIv.mem_ofIv j.2)))
  convert v using 1
  · rfl
  · unfold cp;ring

lemma corner_ok (h : a.mem x) (i : b.mem y) (j : c.mem z) :
    (corner a b c).mem (SR^2 * turn x y z) := by
  rw [← turn_rotate x y z]
  exact turnZ_mem j h i

lemma clash_ok {K : Set P} (v : clash a b c d = true) (h : a.mem x) (i : b.mem y)
    (j : c.mem z) (k : d.mem w) (p : z ∈ K) (q : w ∈ K) : Four K x y := by
  simp only [clash,Bool.and_eq_true] at v
  have l := corner_ok h i j
  have r := corner_ok h i k
  have det := (l.mul (dotBox_ok h i k)).sub (r.mul (dotBox_ok h i j))
  refine ⟨z,p,w,q,?_,?_,?_⟩
  · exact pos_of_mul_pos_right (l.pos v.1.1) (sq_nonneg _)
  · exact neg_of_mul_neg_right (r.negB v.1.2) (sq_nonneg _)
  · have a := det.negB v.2
    apply neg_of_mul_neg_right _ (show (0:ℝ) ≤ SR^4 by positivity)
    rw [inc_by_dot]
    linarith only [a]

#print axioms clash_ok

end DT.Tiles25

