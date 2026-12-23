import Plan20
import Lean20D
import Lean20N
import Lean20O
open Real Set Filter Topology DT DT.Lean13K DT.Lean16H DT.CoverageLedger
open scoped RealInnerProductSpace Classical
namespace DT.Layer20
noncomputable section
open DT.Lean13E DT.Path19 DT.Anchored19
open DT.Lean20M

open DT.Lean20D
namespace Plan
variable (p : Plan)
def pt (j : ℕ) := simIter p.E p.k j
def pool : Set P := (⋃ j, p.pt j '' p.T0) ∪ {p.E}
def arc := arcTarget p.face p.low p.high p.tip
def ends := arcCorners p.face p.low p.high p.tip
def fan (j : ℕ) := p.pt j '' p.arc
def apexes (j : ℕ) := p.pt j '' p.ends
def clear (j : ℕ) (K : Set P) := ∀ z ∈ K, p.k ^ j * p.R < dist (p.pt j p.O) z
def touch (j : ℕ) (K : Set P) :=
  CircleEmptyWithBoundary (p.pt j p.O) (p.k^j*p.R) (p.apexes j) K
def coreBand (K : Set P) :=
  ∀ z ∈ K, 33.4 * p.m ≤ dist p.E z ∧ 0 ≤ z 0 ∧
    (z 0 ≠ 0 → -1.18 < z 1 ∧ z 1 < 1 ∧ -1-z 1 < z 0)
def poolBand (K : Set P) :=
  ∀ z ∈ K, 1.35 * p.m ≤ dist p.E z ∧ dist p.E z ≤ 987*p.m ∧ 0 < z 0 ∧ 1 < dist (0:P) z
def primaryBand := p.coreBand (ground p.primary)
def circleBand := p.poolBand p.arc
def secondBand := p.poolBand (ground p.second)
structure Data : Prop where
  rg : rGBox.mem (p.s.r p.G)
  rh : rHBox.mem (p.s.r p.H)
  gx : OG0Box.mem (p.s.O p.G 0)
  gy : OG1Box.mem (p.s.O p.G 1)
  hx : OH0Box.mem (p.s.O p.H 0)
  hy : OH1Box.mem (p.s.O p.H 1)
structure Bounds : Prop where
  tx : T0Box.mem (p.T 0)
  ty : T1Box.mem (p.T 1)
  ex : E0Box.mem (p.E 0)
  ey : E1Box.mem (p.E 1)
  mm : mBox.mem p.m
  rr : rStarBox.mem p.R
  ox : OStar0Box.mem (p.O 0)
  oy : OStar1Box.mem (p.O 1)
  wx : W0Box.mem (p.W 0)
  wy : W1Box.mem (p.W 1)
  ml : 0.000758 < p.m
  mh : p.m < 0.000759
  east : 1.06 < p.E 0
  far : 1.066 < ‖p.E‖
  diff : 1.80 * p.m < dist p.E p.O - p.R
  tot : dist p.E p.O + p.R < 1562 * p.m
  mir : 0.99 < dist p.O (mirrorX p.E) - p.R
  op : 0 < p.O 0
theorem bounds (a : p.Data) : p.Bounds := by
  have h := (scale_box_from_ideal_and_r p.ideal a.rg a.rh).2
  obtain ⟨tx,ty,_,_,_,_,ex,ey,_,mm,rr,ox,oy,wx,wy,_,_,_,_,_,ml,mh,u,v,d,t,r,o⟩ :=
    geom_bounds_from_ideal_and_rO_k p.ideal a.rg a.rh a.gx a.gy a.hx a.hy h
  exact ⟨tx,ty,ex,ey,mm,rr,ox,oy,wx,wy,ml,mh,u,v,d,t,r,o⟩
#print axioms bounds
end Plan
end
end DT.Layer20
