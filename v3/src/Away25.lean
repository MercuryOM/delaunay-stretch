import Local25
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

open DT.Lean23M DT.Lean24H
set_option maxHeartbeats 1800000
set_option linter.constructorNameAsVariable false

def relRoad (x : Cell) (s t : Bool) :=
  pack (repeatB x.s.shift (pathDif s t x.l)) (repeatB x.s.shift (pathDif s t x.h))
def relLine (y : Cell) (b : Beam) :=
  boundN (fun n => repeatB y.s.shift (rayDif b n)) y.l y.h
variable {x y : Cell} {s t : Bool} {b : Beam} {p : Plan} {z : Site}
lemma relRoad_ok (e : x.s.key = .path (railPath s t)) (k : x.ok = true) (v : z ∈ x.set p) :
    (relRoad x s t).mem (relative (x.s.pole p false) z) := by
  rw [Cell.set,e] at v
  obtain ⟨_,⟨u,w,rfl⟩,rfl⟩ := v
  rw [Source.pole,e,baseSite]
  simp only [Cell.ok,e,PartID.limits,PartID.edge,Bool.and_eq_true,decide_eq_true_eq] at k
  have a := k.1.1.trans k.1.2
  have i : inPanel (trackArg s x.l) = true := by
    cases s <;> cases t <;> exact k.2.1
  have j : inPanel (trackArg s x.h) = true := by
    cases s <;> cases t <;> exact k.2.2
  have f := Road.limits k.1.1 k.1.2 w
  exact pack_ok (relative_rep p x.s.shift (pathDif_ok p s t a i))
    (relative_rep p x.s.shift (pathDif_ok p s t k.1.2 j))
    (step_relative _ (step_rep p _ (Road.ordered p _ _ (tau_unit a) _ f w.1)))
    (step_relative _ (step_rep p _ (Road.ordered p _ _ f _ (tau_unit k.1.2) w.2)))
lemma relLine_ok (e : y.s.key = .line b) (v : z ∈ y.set p) :
    (relLine y b).mem (relative (y.s.pole p true) z) := by
  rw [Cell.set,e] at v
  obtain ⟨w,h,rfl⟩ := v
  rw [Source.pole,e,baseSite]
  rcases h with ⟨rfl,u,j⟩|⟨i,u,j,rfl⟩
  · have g : (rayDif b 46).mem (relative (Beam.origin p b) (Beam.origin p b)) := by
      simpa only [relative,sub_self] using! rayDif0 p b
    exact stow_ok (cases_ok (f:=fun i => repeatB y.s.shift (rayDif b i)) u j
      (relative_rep p _ g))
  · exact stow_ok (cases_ok (f:=fun i => repeatB y.s.shift (rayDif b i)) u j
      (relative_rep p _ (rayDif_ok p b i)))

structure Anchor where
  short : Bool
  top : Bool
  ray : Beam
  deriving Repr
namespace Anchor
variable {a : Anchor}
def valid (a : Anchor) (p : Plan) (i j : Source) :=
  i.key = .path (railPath a.short a.top) ∧ j.key = .line a.ray ∧ i.pole p false = j.pole p true
def L (a : Anchor) (x : Cell) := relRoad x a.short a.top
def R (a : Anchor) (y : Cell) := relLine y a.ray
lemma both {z w : Site} (i : a.valid p x.s y.s)
    (k : x.ok = true) (v : z ∈ x.set p) (h : w ∈ y.set p) :
    (a.L x).mem (relative (y.s.pole p true) z) ∧
    (a.R y).mem (relative (y.s.pole p true) w) := by
  exact ⟨i.2.2 ▸ relRoad_ok i.1 k v,relLine_ok i.2.1 h⟩

def score (a : Anchor) (x y : Cell) : Sign → PairZ
 | .left m => driveZ (a.L x).body.xy (a.R y).body.xy (breeze x m) true
 | .right m => driveZ (a.L x).body.xy (a.R y).body.xy (breeze y m) false
 | .fixed z => Sign.value x y (.fixed z)

lemma accept {u : Bool} {d : Sign} {m n : Skip} {v : P} {s : ℝ} {l r : Site}
    (i : a.valid p x.s y.s) (f : x.ok = true) (g : y.ok = true) (k : d.ok u x y m n = true)
    (h : l ∈ x.port p m) (j : r ∈ y.port p n) (w : Support (available p u) l.1 r.1 s v) :
    Accept l.1 r.1 s v (a.score x y d) := by
  obtain ⟨t,b⟩ := both i f h.1 j.1
  cases d with
  | fixed z => exact Sign.accept (d:=.fixed z) f g k h j w
  | left z =>
    obtain ⟨d,r',hd,e⟩ := breeze_ok (u:=u) (back:=z) f h k
    have q := driveZ_ok true t.1.xy b.1.xy hd
    simp only [ite_true,relative,sub_sub_sub_cancel_right] at q
    exact ⟨_,_,q,e.left w⟩
  | right z =>
    obtain ⟨d,r',hd,e⟩ := breeze_ok (u:=u) (back:=z) g j k
    have q := driveZ_ok false t.1.xy b.1.xy hd
    simp only [Bool.false_eq_true,ite_false,relative,sub_sub_sub_cancel_right] at q
    exact ⟨_,_,q,e.right w⟩

lemma rel_gap {u : Bool} {m n : Skip} (i : a.valid p x.s y.s) (e : x.ok = true)
    (k : gap (a.L x) (a.R y) = true) : Partial p u x y m n := by
  intro l h r j
  obtain ⟨v,w⟩ := both i e h.1 j.1
  have k' := gap_ok k v w
  simp only [relative,dist_sub_right,sub_sub_sub_cancel_right] at k'
  exact agrees_of_dist_ge k'
end Anchor
#print axioms Anchor.accept
#print axioms Anchor.rel_gap

end DT.Tiles25

