import Increasing
open Real
namespace DT.Ladder
noncomputable section

theorem arc_inj {x r a t u : ℝ} {i : Bool} (hr : 0 < r)
    (ht : |t| ≤ π) (hu : |u| ≤ π)
    (hgt : xyArc x r a i t 1 ≠ 0) (bound : |t| ≤ radian a i) (width : radian a i ≤ π)
    (eq : xyArc x r a i t = xyArc x r a i u) : t=u := by
  have cosEq : cos t=cos u := by
    have Y := congrArg (fun z : P => z 1) eq
    simp only [xyArc,xy1] at Y
    have h := mul_left_cancel₀
      (show (if i then (1:ℝ) else -1)*r ≠ 0 from mul_ne_zero (by split <;> norm_num) hr.ne') Y
    linarith
  have sinEq : sin t=sin u := by
    have X := congrArg (fun z : P => z 0) eq
    simp only [xyArc,xy0] at X
    exact mul_left_cancel₀ hr.ne' (add_left_cancel X)
  have angle : |t|=|u| := injOn_cos ⟨abs_nonneg _,ht⟩ ⟨abs_nonneg _,hu⟩
    (by rw [cos_abs,cos_abs,cosEq])
  rcases abs_eq_abs.mp angle with yes|neg
  · exact yes
  have ts : sin t = 0 := by have tu := congrArg sin neg;rw [sin_neg] at tu;linarith
  have strict : |t| < π := by
    by_contra! ge
    have atEnd := le_antisymm bound (width.trans ge)
    have same : cos t=cos (radian a i) := by rw [← cos_abs t,atEnd]
    simp [xyArc,same] at hgt
  by_cases z : t=0
  · linarith
  have zero : sin |t|=0 := by
    rcases le_total 0 t with pos|non
    · rwa [abs_of_nonneg pos]
    · rw [abs_of_nonpos non,sin_neg,ts,neg_zero]
  exact ((sin_pos_of_pos_of_lt_pi (abs_pos.mpr z) strict).ne' zero).elim

namespace DiskData
variable {p q z : Sites} (d : DiskData p q) (f : DiskData q z)
def ctr := xy d.x (-d.r*cos d.a)
theorem center_stop (i : Bool) : dist d.ctr (q i) = d.r := by
  have H := circ d.x d.r d.a (d.v i) i
  rw [d.stop,dist_comm]
  exact (sq_eq_sq₀ dist_nonneg d.hr).mp H
theorem center_start (i : Bool) : dist d.ctr (p i) = d.r := by
  have H := circ d.x d.r d.a (d.u i) i
  rw [d.start,dist_comm]
  exact (sq_eq_sq₀ dist_nonneg d.hr).mp H

theorem match_gate (hq : SplitGate q) (tie : d.x=f.x) :
    d.r=f.r ∧ d.a=f.a ∧ d.v=f.u := by
  have pos : 0 < d.r := by
    rcases d.hr.eq_or_lt with zero|lt
    · have := hq.1
      rw [d.stop] at this
      simp [xyArc,← zero] at this
    · exact lt
  have cc : d.ctr=f.ctr := equal_centers hq.1 hq.2 tie
    ((d.center_stop true).trans (d.center_stop false).symm)
    ((f.center_start true).trans (f.center_start false).symm)
  have rad := (d.center_stop true).symm.trans ((congrArg (fun c => dist c (q true)) cc).trans
    (f.center_start true))
  have Y := congrArg (fun c : P => c 1) cc
  simp only [ctr,xy1,← rad] at Y
  have ang := injOn_cos ⟨d.ha,d.bound⟩ ⟨f.ha,f.bound⟩
    (mul_left_cancel₀ (neg_ne_zero.mpr pos.ne') Y)
  refine ⟨rad,ang,?_⟩
  funext i
  have bd := abs_le.mpr (And.intro ((d.lo i).trans (d.order i)) (d.hi i))
  have bd' := abs_le.mpr (And.intro (f.lo i) ((f.order i).trans (f.hi i)))
  have nz : q i 1 ≠ 0 := by cases i; exact hq.2.ne;exact hq.1.ne'
  rw [d.stop] at nz
  apply arc_inj pos (bd.trans (d.width i)) (bd'.trans (f.width i)) nz bd (d.width i)
  rw [← d.stop,tie,rad,ang,← f.start]

theorem fuse (hq : SplitGate q) (tie : d.x=f.x) :
    ∃ g : DiskData p z, g.x=d.x ∧ g.cost=merge d.cost f.cost := by
  obtain ⟨rad,ang,t⟩ := d.match_gate f hq tie
  let g : DiskData p z := {
    x:=d.x,r:=d.r,a:=d.a,hr:=d.hr,ha:=d.ha,bound:=d.bound,
    u:=d.u,v:=f.v,lo:=d.lo,order:=fun i => (d.order i).trans (by rw [t]; exact f.order i),
    hi:=fun i => by rw [ang];exact f.hi i,
    start:=d.start,stop:=fun i => by rw [tie,rad,ang];exact f.stop i }
  refine ⟨g,rfl,?_⟩
  simp only [g,cost,merge,t,rad]
  congr 1
  funext i
  ring
end DiskData
#print axioms DiskData.fuse
end
end DT.Ladder
