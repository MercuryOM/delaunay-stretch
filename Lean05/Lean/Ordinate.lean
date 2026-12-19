import CutTheorem
open Real
namespace DT.Ladder
noncomputable section
variable {p q : Sites}
def SplitGate (p : Sites) := 0 < p true 1 ∧ p false 1 < 0

def atX (p : Sites) := (p true 1*p false 0-p false 1*p true 0)/(p true 1-p false 1)
theorem turn_axis (hp : SplitGate p) (x : ℝ) :
    turn (p true) (p false) (xy x 0) = (p true 1-p false 1)*(x-atX p) := by
  have pos := sub_pos.mpr (hp.2.trans hp.1)
  unfold turn atX
  rw [xy0,xy1,mul_sub (p true 1-p false 1),mul_div_cancel₀ _ pos.ne']
  ring

theorem inside_axis (hp : SplitGate p) : Inside (p true) (xy (atX p) 0) (p false) := by
  have pos := sub_pos.mpr (hp.2.trans hp.1)
  let t := p true 1 / (p true 1-p false 1)
  have ht : 0 < t := div_pos hp.1 pos
  have lt : t < 1 := (div_lt_one pos).mpr (by linarith [hp.2])
  have ne : p true ≠ p false := by
    intro e
    have h := hp.1
    rw [e] at h
    exact h.not_ge hp.2.le
  have eq : along (p true) (p false) t = xy (atX p) 0 := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [along,PiLp.add_apply,PiLp.smul_apply,t,atX] <;>
      field_simp <;> ring
  rw [← eq]
  exact inside_at ne ht lt

namespace DiskData
variable (d : DiskData p q)
def chart (pos : 0 < d.r) : CircleChart where
  center := xy d.x (-d.r*cos d.a)
  r := d.r
  pos := pos
  atAngle := fun t => xy (d.x+d.r*cos t) (-d.r*cos d.a + d.r*sin t)
  x := fun _ => rfl
  y := fun _ => rfl

theorem chart_top (pos : 0 < d.r) (t : ℝ) :
    xyArc d.x d.r d.a true t = (d.chart pos).atAngle (π/2-t) := by
  simp [xyArc,chart,radian,cos_pi_div_two_sub,sin_pi_div_two_sub]
  ring_nf

theorem chart_low (pos : 0 < d.r) (t : ℝ) :
    xyArc d.x d.r d.a false t = (d.chart pos).atAngle (π+(π/2+t)) := by
  simp [xyArc,chart,radian,cos_pi_sub,cos_add,sin_add]
  ring_nf

include d in
theorem ordered_axis (hp : SplitGate p) (hq : SplitGate q) :
    atX p ≤ atX q ∧ (atX p = atX q → ∀ i, d.u i = d.v i) := by
  have pos : 0 < d.r := by
    have h := hq.1
    rw [d.stop] at h
    rcases d.hr.eq_or_lt with z|yes
    · simp [xyArc,← z] at h
    · exact yes
  let F := d.chart pos
  let a := π/2-d.v true
  let b := π/2-d.u true
  let c := π+(π/2+d.u false)
  let e := π+(π/2+d.v false)
  have A : q true = F.atAngle a := (d.stop true).trans (d.chart_top pos _)
  have B : p true = F.atAngle b := (d.start true).trans (d.chart_top pos _)
  have C : p false = F.atAngle c := (d.start false).trans (d.chart_low pos _)
  have E : q false = F.atAngle e := (d.stop false).trans (d.chart_low pos _)
  have ab : a ≤ b := by unfold a b; linarith [d.order true]
  have ce : c ≤ e := by unfold c e; linarith [d.order false]
  have bc : b < c := by
    have u := d.lo true
    have v := d.lo false
    simp [radian] at u v
    rcases (show b ≤ c by unfold b c;linarith).eq_or_lt with eq|lt
    · rw [eq,← C] at B
      have h := hp.1
      rw [B] at h
      linarith [hp.2]
    · exact lt
  have ea : e < a+2*π := by
    have u := d.hi true
    have v := d.hi false
    simp [radian] at u v
    rcases (show e ≤ a+2*π by unfold e a;linarith).eq_or_lt with eq|lt
    · have same : q false = q true := by
        rw [E,A,eq]
        simp [F,chart,cos_add_two_pi,sin_add_two_pi]
      have h := hq.2
      rw [same] at h
      linarith [hq.1]
    · exact lt
  have sign (z : ℝ) (lo : a ≤ z) (hi : z ≤ e) :
      turn (q true) (q false) (F.atAngle z) ≤ 0 := by
    rw [A,E]
    rcases lo.eq_or_lt with rfl|lt
    · simp [turn]
    rcases hi.eq_or_lt with rfl|lt'
    · simp [turn,mul_comm]
    have H := order_turn F lt lt' ea
    unfold turn at H ⊢;linarith
  constructor
  · have u := sign b ab (bc.le.trans ce)
    have v := sign c (ab.trans bc.le) ce
    rw [← B] at u
    rw [← C] at v
    obtain ⟨t,lo,hi,line⟩ := param (inside_axis hp)
    have H := turn_axis hq (atX p)
    rw [line,turn_linear] at H
    by_contra! gt
    linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hi.le) u,
      mul_nonpos_of_nonneg_of_nonpos lo.le v,
      mul_pos (sub_pos.mpr (hq.2.trans hq.1)) (sub_pos.mpr gt)]
  · intro eq
    have r := inside_axis hp
    have l := inside_axis hq
    rw [eq,B,C] at r
    rw [A,E] at l
    obtain ⟨t1,t2⟩ := identical_gates F ab bc ce ea l r
    unfold a b at t1
    unfold c e at t2
    intro i
    cases i <;> linarith
end DiskData
#print axioms DiskData.ordered_axis
end
end DT.Ladder
