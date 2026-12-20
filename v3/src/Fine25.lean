import Precise25
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

namespace Sharp25

set_option maxHeartbeats 2500000
set_option linter.constructorNameAsVariable false
def fineDif (s t : Bool) (i : ℕ) :=
  if 99000000000000000000 ≤ i then precisePath s t i else pathDif s t i
lemma fineDif_ok (p : Plan) (s t : Bool) {i : ℕ} (n : i ≤ cap)
    (h : inPanel (trackArg s i) = true) :
    (fineDif s t i).mem (relative
      (Road.atRaw p (railPath s t) (Road.hi p (railPath s t))) (Road.atN p (railPath s t) (tau i))) := by
  unfold fineDif
  split
  · exact precisePath_ok p s t n h
  · exact pathDif_ok p s t n h
def relRoad (x : Cell) (s t : Bool) :=
  pack (repeatB x.s.shift (fineDif s t x.l)) (repeatB x.s.shift (fineDif s t x.h))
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
  exact pack_ok (relative_rep p x.s.shift (fineDif_ok p s t a i))
    (relative_rep p x.s.shift (fineDif_ok p s t k.1.2 j))
    (step_relative _ (step_rep p _ (Road.ordered p _ _ (tau_unit a) _ f w.1)))
    (step_relative _ (step_rep p _ (Road.ordered p _ _ f _ (tau_unit k.1.2) w.2)))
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
variable {p : Plan} {x y : Cell} {a b : Skip} {u : Bool} {v : Anchor}
lemma pair_local (h₀ : v.valid p x.s y.s) (l r : Sign) (i : x.ok = true) (j : y.ok = true)
    (k : l.ok u x y a b = true) (m : r.ok u x y a b = true)
    (t : blockSign (v.score x y l) (v.score x y r) = true) : Partial p u x y a b := by
  intro z e w f s vr h _
  obtain ⟨l₁,l₂,⟨L,H⟩,o⟩ := Anchor.accept h₀ i j k e f h
  obtain ⟨r₁,r₂,⟨R,G⟩,q⟩ := Anchor.accept h₀ i j m e f h
  simp only [blockSign,Bool.and_eq_true] at t
  exact False.elim (Admit.excludes h o q (pos_of_mul_pos_right (L.pos t.1.1) (sq_nonneg _))
    (neg_of_mul_neg_right (R.negB t.1.2) (sq_nonneg _)) (strength_ok t.2 ⟨L,H⟩ ⟨R,G⟩))

lemma triple_local (h₀ : v.valid p x.s y.s) (l r m : Sign)
    (i : x.ok = true) (j : y.ok = true)
    (k : l.ok u x y a b = true) (n : r.ok u x y a b = true) (w : m.ok u x y a b = true)
    (t : check3 (v.score x y l) (v.score x y r) (v.score x y m) = true) : Partial p u x y a b := by
  intro z hz q hq s vr h _
  obtain ⟨_,_,L,p₁⟩ := Anchor.accept h₀ i j k hz hq h
  obtain ⟨_,_,R,p₂⟩ := Anchor.accept h₀ i j n hz hq h
  obtain ⟨_,_,M,p₃⟩ := Anchor.accept h₀ i j w hz hq h
  simp only [check3,Bool.and_eq_true] at t
  exact False.elim (Admit.middle h p₁ p₂ p₃
    (pos_of_mul_pos_right (L.1.pos t.1.1.1) (sq_nonneg _))
    (neg_of_mul_neg_right (R.1.negB t.1.1.2) (sq_nonneg _))
    (strength_ok t.1.2 L M) (strength_ok t.2 M R))

inductive Zoom
 | far (t : Wide)
 | short
 | two (l r : Sign)
 | three (l r m : Sign)
 | west (n : ℕ) (l h : Zoom)
 | east (n : ℕ) (l h : Zoom)
 deriving Repr
def zoomTest (v : Anchor) (u : Bool) (a b : Skip) (x y : Cell) : Zoom → Bool
 | .far t => breezeTest u a b x y t
 | .short => x.ok && gap (v.L x) (v.R y)
 | .two l r => x.ok && y.ok && l.ok u x y a b && r.ok u x y a b &&
     blockSign (v.score x y l) (v.score x y r)
 | .three l r m => x.ok && y.ok && l.ok u x y a b && r.ok u x y a b && m.ok u x y a b &&
     check3 (v.score x y l) (v.score x y r) (v.score x y m)
 | .west n l h => zoomTest v u a b (x.low n) y l && zoomTest v u a b (x.high n) y h
 | .east n l h => zoomTest v u a b x (y.low n) l && zoomTest v u a b x (y.high n) h

lemma zoom {t : Zoom} (m : v.valid p x.s y.s) (k : zoomTest v u a b x y t = true) :
    Partial p u x y a b := by
  induction t generalizing x y with
  | far t => exact glide (t:=t) p k
  | short =>
    simp only [zoomTest,Bool.and_eq_true] at k
    exact Anchor.rel_gap m k.1 k.2
  | two l r =>
    simp only [zoomTest,Bool.and_eq_true] at k
    exact pair_local m l r k.1.1.1.1 k.1.1.1.2 k.1.1.2 k.1.2 k.2
  | three l r z =>
    simp only [zoomTest,Bool.and_eq_true] at k
    exact triple_local m l r z k.1.1.1.1.1 k.1.1.1.1.2 k.1.1.1.2 k.1.1.2 k.1.2 k.2
  | west n l h il ih =>
    simp only [zoomTest,Bool.and_eq_true] at k
    exact Partial.west n (il m k.1) (ih m k.2)
  | east n l h il ih =>
    simp only [zoomTest,Bool.and_eq_true] at k
    exact Partial.east n (il m k.1) (ih m k.2)
#print axioms zoom

end Sharp25
end DT.Tiles25
