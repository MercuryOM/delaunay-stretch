import Test25
import Lean23F
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

set_option maxHeartbeats 1400000
variable {p : Plan} {u : Bool} {x y : Cell}

def Joined (p : Plan) (u : Bool) (x y : Cell) :=
  Tiles p.built (available p u) (x.set p) (y.set p)
lemma start {i j : Source} (m : Joined p u (root i) (root j)) : Won p u i j := by
  rw [Joined,root_set,root_set] at m;exact m
lemma west (n : ℕ) (a : Joined p u (x.low n) y) (b : Joined p u (x.high n) y) : Joined p u x y := by
  intro t ht
  exact (children p x n ht).elim (a t) (b t)
lemma east (n : ℕ) (a : Joined p u x (y.low n)) (b : Joined p u x (y.high n)) : Joined p u x y := by
  intro t ht z hz
  exact (children p y n hz).elim (a t ht z) (b t ht z)
lemma pivot (n : ℕ) (lo : 0 < n) (hi : n < cap) (p : Plan) (j : ℕ) :
    (p.rep j (Road.atN p .arc (tau n))).1 ∈
    (p.built.F (.right j)).atAngle '' Ioo (p.built.l (.right j)) (p.built.r (.right j)) := by
  rw [realConfig_arc_Ioo_right]
  let θ := blend p.low p.high (tau n)
  have a : 0 < tau n := div_pos (by exact_mod_cast lo) SR_pos
  have b : tau n < 1 := by
    rw [← tau1]
    exact div_lt_div_of_pos_right (by exact_mod_cast hi) SR_pos
  have c := sub_pos.mpr p.corners.1
  have k : θ ∈ Ioo p.low p.high := by
    unfold θ blend
    constructor
    · exact lt_add_of_pos_right _ (mul_pos c a)
    linarith only [mul_lt_mul_of_pos_left b c]
  exact ⟨switchArcPt p.O p.R θ,⟨θ,k,DT.Lean15G.switchCircleChart_atAngle p.O p.rpos θ⟩,rfl⟩

def swings (a b c d : PBox) : Bool := ((corner a b c).mul (corner a b d)).negB
lemma swings_ok {a b c d : PBox} {l m z w : P}
    (k : swings a b c d = true) (e : a.mem l) (f : b.mem m) (g : c.mem z) (h : d.mem w) :
    turn l m z * turn l m w < 0 := by
  have q := ((corner_ok e f g).mul (corner_ok e f h)).negB k
  apply neg_of_mul_neg_right _ (show (0:ℝ) ≤ SR^4 by positivity)
  linarith only [q]

def meet (a b c d : PBox) : Bool := swings a b c d && swings c d a b
lemma meet_ok {a b c d : PBox} {l m z w : P} (r : P)
    (k : meet a b c d = true) (e : a.mem (l-r)) (f : b.mem (m-r))
    (g : c.mem (z-r)) (h : d.mem (w-r)) : Crosses l m z w := by
  have u := Bool.and_eq_true_iff.mp k
  simpa only [Crosses,turn_offset] using And.intro (swings_ok u.1 e f g h) (swings_ok u.2 g h e f)

lemma fan (j n : ℕ) (k : 0 < n) (h : n < cap)
    (v : x.ok = true) (w : y.ok = true)
    (test : meet x.span.body.xy y.span.body.xy (repeatB j topCB).xy
        (repeatB j (arcB (ivAt n))).xy = true) : Joined p u x y := by
  intro l hl m hm s t _ _
  have g := meet_ok p.E test (Cell.inside p v hl).1.xy (Cell.inside p w hm).1.xy
    (repeat_ok j (top_ok p)).xy (repeat_ok j (arc_ok p (tau_mem n))).xy
  obtain ⟨θ,e,a⟩ := pivot n k h p j
  refine ⟨?_,Or.inr (Or.inr (Or.inr ⟨j,θ,e,?_⟩))⟩
  · intro z
    have y := g.1
    simp [z,turn] at y
  · rw [← Lean23F.rep_topSite_eq_built_apex p j,a];exact g
#print axioms fan

end DT.Tiles25

