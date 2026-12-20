import Sail25
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

set_option maxHeartbeats 1600000

namespace Admit
variable {K : Set P} {x y v : P} {s f c g e r t : ℝ}
lemma middle (h : Support K x y s v) (l : Admit x y s v f c) (u : Admit x y s v g e)
    (m : Admit x y s v r t) (a : 0 < f) (b : g < 0)
    (i : f*t-r*c < 0) (j : r*e-g*t < 0) : False := by
  rcases lt_trichotomy r 0 with n|n|n
  · exact Admit.excludes h l m a n i
  · subst r
    have nt : t < 0 := neg_of_mul_neg_right (by simpa using i : f*t < 0) a.le
    have neq : y-x ≠ 0 := sub_ne_zero.mpr (fun z => a.ne' (l.1 z.symm))
    have hs : s = 0 := by
      by_contra z
      have p := mul_neg_of_pos_of_neg (mul_pos (h.1.lt_of_ne (Ne.symm z))
        (sq_pos_of_pos (norm_pos_iff.mpr neq))) nt
      have q := m.2
      rw [mul_zero,add_zero] at q
      exact p.not_ge q
    subst s
    have l' : Admit x y 0 v f (-1) := ⟨l.1,by simpa only [zero_mul,zero_add] using l.2⟩
    have u' : Admit x y 0 v g (-1) := ⟨u.1,by simpa only [zero_mul,zero_add] using u.2⟩
    exact Admit.excludes h l' u' a b (by linarith only [a,b])
  · exact Admit.excludes h m u n b j
end Admit

def strength (l r : PairZ) := ((l.1.mul r.2).sub (r.1.mul l.2)).negB
def check3 (l r m : PairZ) :=
  l.1.pos && r.1.negB && strength l m && strength m r
lemma strength_ok {l r : PairZ} {f c g e : ℝ} (k : strength l r = true)
    (h : l.holds f c) (w : r.holds g e) : f*e-g*c < 0 := by
  have t := ((h.1.mul w.2).sub (w.1.mul h.2)).negB k
  apply neg_of_mul_neg_right _ (show (0:ℝ) ≤ SR^4 by positivity)
  linarith only [t]

variable {p : Plan} {x y : Cell} {a b : Skip} {u : Bool}
lemma gust3 (l r m : Sign) (i : x.ok = true) (j : y.ok = true)
    (k : l.ok u x y a b = true) (n : r.ok u x y a b = true) (w : m.ok u x y a b = true)
    (t : check3 (l.value x y) (r.value x y) (m.value x y) = true) : Partial p u x y a b := by
  intro z hz q hq s v h _
  obtain ⟨_,_,L,p₁⟩ := Sign.accept i j k hz hq h
  obtain ⟨_,_,R,p₂⟩ := Sign.accept i j n hz hq h
  obtain ⟨_,_,M,p₃⟩ := Sign.accept i j w hz hq h
  simp only [check3,Bool.and_eq_true] at t
  exact False.elim (Admit.middle h p₁ p₂ p₃
    (pos_of_mul_pos_right (L.1.pos t.1.1.1) (sq_nonneg _))
    (neg_of_mul_neg_right (R.1.negB t.1.1.2) (sq_nonneg _))
    (strength_ok t.1.2 L M) (strength_ok t.2 M R))

inductive Wide
 | small (t : Sail)
 | triple (l r m : Sign)
 | west (n : ℕ) (l h : Wide)
 | east (n : ℕ) (l h : Wide)
 deriving Repr
def breezeTest (u : Bool) (a b : Skip) (x y : Cell) : Wide → Bool
 | .small t => blow u a b x y t
 | .triple l r m => x.ok && y.ok && l.ok u x y a b && r.ok u x y a b && m.ok u x y a b &&
     check3 (l.value x y) (r.value x y) (m.value x y)
 | .west n l h => breezeTest u a b (x.low n) y l && breezeTest u a b (x.high n) y h
 | .east n l h => breezeTest u a b x (y.low n) l && breezeTest u a b x (y.high n) h

lemma glide (p : Plan) {t : Wide} (k : breezeTest u a b x y t = true) :
    Partial p u x y a b := by
  induction t generalizing x y with
  | small t => exact sail (t:=t) p k
  | triple l r m =>
    simp only [breezeTest,Bool.and_eq_true] at k
    exact gust3 l r m k.1.1.1.1.1 k.1.1.1.1.2 k.1.1.1.2 k.1.1.2 k.1.2 k.2
  | west n l h il ih =>
    simp only [breezeTest,Bool.and_eq_true] at k
    exact Partial.west n (il k.1) (ih k.2)
  | east n l h il ih =>
    simp only [breezeTest,Bool.and_eq_true] at k
    exact Partial.east n (il k.1) (ih k.2)
lemma land {s t : Source} (p : Plan) {v : Wide}
    (k : breezeTest u a b (root s) (root t) v = true) :
    Retained p u s t a b := partial_iff.mp (glide p k)
#print axioms glide

end DT.Tiles25

