import Slopes20
import Lean20M
import Lean20A
import Lean20C
open Real Set Filter Topology DT DT.Lean13K DT.Lean16H DT.CoverageLedger
open scoped RealInnerProductSpace Classical
namespace DT.Layer20
noncomputable section
open DT.Lean13E DT.Path19 DT.Anchored19
open DT.Lean20M

def graphPart {α : Type} (I : Set α) (f : α → P) (g : α → ℝ) : Part :=
  (fun t => (f t,g t)) '' I
def guard (q : Site) (θ w : ℝ) (σ : ℕ → ℝ) (i : ℕ) : Site :=
  (guardRayPt q.1 θ w 1.18 i,q.2+w*((1.18:ℝ)^i)⁻¹*σ i)
def ray (q : Site) (θ w : ℝ) (σ : ℕ → ℝ) : Part := insert q (range (guard q θ w σ))

def extraZ (i : Fin 6) : P :=
  ([vec2 1.125559 0.475346,vec2 1.962016 (-0.124644),vec2 2.59174 0.751475,
    vec2 3.333759 (-1.292054),vec2 0.751379 0.321784,vec2 6 0.12] : List P).getD i.val 0

structure Plan where
  U : ℝ
  X : ℝ
  G : ℝ
  B : ℝ
  s : StripData
  ideal : Ideal U X G B s

namespace Plan
variable (p : Plan)
def H := hOf p.G p.B
def α := switchA p.B
def k := DT.Path19.scale p.s p.G p.B
def E := point p.s p.G p.B
def L := valStar p.s p.X p.G p.B
def R := swR p.s p.G p.B
def O := swO p.s p.G p.B
def W := swW p.s p.G p.B
def T := p.s.rail 1 p.G
def bot := p.s.rail (-1) p.G
def low := p.G-p.B
def high := -p.H-p.α
def tip := p.G+p.B
def Y := simStep p.E p.k p.T
def m := dist p.Y p.W
def u := labelTop p.X (p.s.arcLen 1 (-p.X))
def v := labelBot (p.s.arcLen (-1) (-p.X))
def hw := switchExitLabel (p.v p.G) p.R p.B p.α
def rep (j : ℕ) (a : Site) : Site := (simIter p.E p.k j a.1,labelIter p.L p.k j a.2)
def topSite : Site := (p.T,p.u p.G)
def botSite : Site := (p.bot,p.v p.G)
def exitSite : Site := (p.W,p.hw)
def central := graphPart (Icc (0:ℝ) 1) (centralArcPt p.X) (centralArcLabel p.X)
def upper (a : ℝ) := graphPart (Icc a p.G) (p.s.rail 1) p.u
def lower (a : ℝ) := graphPart (Icc a p.G) (p.s.rail (-1)) p.v
def turn := graphPart (Icc p.low p.high) (switchArcPt p.O p.R)
  (switchArcLabel (p.v p.G) p.R p.G p.B)
def primary := p.central ∪ p.upper (-p.X) ∪ p.lower (-p.X)
def second := p.rep 1 '' (p.upper p.H ∪ p.lower p.H)
def rz := ray (centralZ,0) (-(π/2)) 0.18 (fun _ => 0)
def rc := ray (centralC p.X,2*p.X) 0.21 0.04 coeffC
def rb := ray p.botSite (-0.938) 0.04 coeffB
def rt := ray p.topSite 0.688 0.18 coeffT
def ru := ray (p.rep 1 p.botSite) 0.938 (0.02*p.m/p.k) coeffU
def rw0 := ray p.exitSite (-0.054) (0.381308*p.m) coeffW0
def rp0 := ray (p.rep 1 p.topSite) (-0.971) (0.329266*p.m) coeffP0
def rr0 := ray (p.rep 2 p.botSite) (-0.938) (0.02*p.m) coeffR0
def extra (i : Fin 6) : Site := (p.W + p.m • extraZ i,p.hw + p.m*extraSlope i)
def outer := rz ∪ p.rc ∪ p.rb ∪ p.rt ∪ p.ru
def inner := p.rw0 ∪ p.rp0 ∪ p.rr0 ∪ range p.extra
def head := p.primary ∪ p.outer
def unit := p.turn ∪ {p.topSite} ∪ p.second ∪ p.inner
def Core := ground p.head
def T0 := ground p.unit
lemma pars : IdealParams p.U p.X p.G p.B p.s := ideal_extract_params p.ideal
lemma width : 0.036 < p.k ∧ p.k < 0.038 := Lean20C.scale_bounds_of_ideal p.ideal
lemma rpos : 0 < p.R :=
  div_pos (mul_pos (p.s.hr_pos _ p.pars.hG_mem) (p.s.x_pos p.pars.hG_mem)) p.pars.hsinB_pos
def face := DT.Lean15G.switchCircleChart p.O p.R p.rpos
def hub := DT.Lean15G.centralCircleChart
lemma corners : p.low < p.high ∧ p.high < p.tip ∧ p.tip < p.low+2*π := by
  unfold low high tip H α
  have w := p.pars
  exact ⟨by linarith [w.hH_eq,w.hα_lt_B],by linarith [w.hH_eq,w.hα_pos],by linarith [w.hB_lt_pi2,pi_pos]⟩
end Plan
end
end DT.Layer20
