import Sweep
import Lean18F
import Lean18G
import Lean18I
open DelaunayLean.Section6 DT.UpperRedTeam DT.Lean15K DT.Lean16E Real Filter Topology DT.Ladder DT.Lean17E DT.Penalty
namespace DT.Turn
noncomputable section


def anchor (A : V) (r u : ℝ) : V := (A.1-r*sin u,A.2-r*cos u)

theorem anchor_top (A : V) (r u : ℝ) : A = point (anchor A r u) r true u := by
  simp [point,anchor]

theorem anchor_bot {A B : V} {h r u v : ℝ}
    (hh : r*cos ((u+v)/2) = h)
    (hx : B.1 - A.1 = 2*h*sin ((v-u)/2))
    (hy : B.2 - A.2 = -2*h*cos ((v-u)/2)) :
    B = point (anchor A r u) r false v := by
  rw [← hh] at hx hy
  have hs := Real.sin_sub_sin v u
  have hc := Real.cos_add_cos v u
  rw [add_comm v u] at hs hc
  apply Prod.ext <;> simp [point,anchor]
  · linear_combination hx - r*hs
  · linear_combination hy + r*hc

variable {p q : Sites} (d : DiskData p q)
def midAng := (d.v false - d.u false)/2
def radiusAt (t : ℝ) := rGeom (toll p/2) (toll q/2) (midAng d - t)
def shiftAt (t : ℝ) :=
  π/2 - (d.u true + d.v false)/2 - aGeom (toll p/2) (toll q/2) (midAng d-t) + t
def uAt (t : ℝ) : Pair := fun i => d.u i + shiftAt d t
def vAt (t : ℝ) : Pair := fun i => d.v i + shiftAt d t - if i then 0 else 2*t
def oAt (t : ℝ) := anchor (ofP (p true)) (radiusAt d t) (uAt d t true)
def dropAt (t : ℝ) :=
  2*midAng d*rGeom (toll p/2) (toll q/2) (midAng d) - 2*(midAng d-t)*radiusAt d t
def hingeTop (p : Sites) : Hinge := ⟨ofP (p true),fun t => -t,neg_zero,continuousAt_id.neg⟩

structure Touch : Prop where
  g : Good d
  hp : SplitGate p
  hq : SplitGate q
  ht : d.cost.rail true = 0
  hb : 0 < d.cost.rail false

variable {d}
namespace Touch
theorem angles (h : Touch d) : midAng d ∈ Set.Ioo 0 π :=
  upper_contact_halfAngle_mem d h.g h.hb

theorem rad0 (h : Touch d) : radiusAt d 0 = d.r := by
  unfold radiusAt midAng
  rw [sub_zero,← upper_contact_r_eq_rGeom d h.hp h.hq h.g h.ht h.hb]
theorem sh0 (h : Touch d) : shiftAt d 0 = 0 := by
  unfold shiftAt midAng
  rw [sub_zero,upper_contact_aGeom_eq d h.hp h.hq h.g h.ht h.hb]; ring
theorem uu (h : Touch d) : uAt d 0 = d.u := by funext i;simp [uAt,h.sh0]
theorem vv (h : Touch d) : vAt d 0 = d.v := by funext i;simp [vAt,h.sh0]
theorem oo (h : Touch d) : oAt d 0 = center d := by
  unfold oAt
  rw [h.uu,h.rad0,(good_raw d h.g).src true]
  simp [anchor,point]
theorem rcont (h : Touch d) : ContinuousAt (radiusAt d) 0 := by
  exact continuousAt_rGeom (h:=toll p/2) (k:=fun _ => toll q/2) (u:=fun t => midAng d-t)
    (by simpa using h.angles.1) (by simpa using h.angles.2)
    continuousAt_const (continuousAt_const.sub continuousAt_id)
theorem scont (h : Touch d) : ContinuousAt (shiftAt d) 0 := by
  exact (continuousAt_const.sub (continuousAt_aGeom (k:=fun _ => toll q/2) (u:=fun t => midAng d-t)
    (half_toll_pos_of_splitGate h.hp) (half_toll_pos_of_splitGate h.hq)
    (by simpa using h.angles.1) (by simpa using h.angles.2)
    continuousAt_const (continuousAt_const.sub continuousAt_id))).add continuousAt_id
theorem uc (h : Touch d) (i : Bool) : ContinuousAt (fun t => uAt d t i) 0 := continuousAt_const.add h.scont
theorem vc (h : Touch d) (i : Bool) : ContinuousAt (fun t => vAt d t i) 0 :=
  (continuousAt_const.add h.scont).sub (by cases i <;> simp <;> fun_prop)
theorem oc (h : Touch d) : ContinuousAt (oAt d) 0 := by
  have a := h.uc true
  have b := h.rcont
  unfold oAt anchor
  fun_prop

theorem botL (h : Touch d) {t : ℝ} (hm : midAng d - t ∈ Set.Ioo 0 π) :
    ofP (p false) = point (oAt d t) (radiusAt d t) false (uAt d t false) := by
  obtain ⟨⟨x,y⟩,_⟩ := upper_contact_vecs_after_turn d h.hp h.hq h.g h.ht t
  apply anchor_bot (h:=toll p/2)
  · have eq : (uAt d t true + uAt d t false)/2 =
        π/2 - (aGeom (toll p/2) (toll q/2) (midAng d-t) + (midAng d-t)) := by
      unfold uAt shiftAt midAng; ring
    rw [eq,cos_pi_div_two_sub]
    exact rGeom_mul_sin_au (half_toll_pos_of_splitGate h.hp) (half_toll_pos_of_splitGate h.hq) hm.1 hm.2
  · simp only [uAt,add_sub_add_right_eq_sub];exact x
  · simp only [uAt,add_sub_add_right_eq_sub];exact y

theorem botR (h : Touch d) {t : ℝ} (hm : midAng d - t ∈ Set.Ioo 0 π) :
    ofP (spin (ofP (p true)) (-t) q false) = point (oAt d t) (radiusAt d t) false (vAt d t false) := by
  obtain ⟨_,x,y⟩ := upper_contact_vecs_after_turn d h.hp h.hq h.g h.ht t
  have dv : (vAt d t false - uAt d t true)/2 = (d.v false-d.u true)/2 - t := by
    simp [vAt,uAt];ring
  apply anchor_bot (h:=toll q/2)
  · have eq : (uAt d t true + vAt d t false)/2 =
        π/2 - aGeom (toll p/2) (toll q/2) (midAng d-t) := by
      simp [uAt,vAt,shiftAt];ring
    rw [eq,cos_pi_div_two_sub]
    exact rGeom_mul_sin_a (half_toll_pos_of_splitGate h.hp) (half_toll_pos_of_splitGate h.hq) hm.1 hm.2
  · rw [dv];exact x
  · rw [dv];exact y

end Touch

end
end DT.Turn

