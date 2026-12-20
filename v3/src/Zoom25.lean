import Away25
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

set_option maxHeartbeats 2200000
set_option linter.constructorNameAsVariable false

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

end DT.Tiles25

