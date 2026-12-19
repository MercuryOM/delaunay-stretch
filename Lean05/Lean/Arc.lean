import Partition
import Axis
open Real
namespace DT.Ladder
noncomputable section
def xy (x y : ℝ) : P := WithLp.toLp 2 (fun i : Fin 2 => if i=0 then x else y)
@[simp] theorem xy0 (x y : ℝ) : xy x y 0 = x := rfl
@[simp] theorem xy1 (x y : ℝ) : xy x y 1 = y := rfl
def radian (a : ℝ) (i : Bool) := if i then a else π-a
def xyArc (x r a : ℝ) (i : Bool) (t : ℝ) : P :=
  xy (x+r*sin t) ((if i then 1 else -1)*r*(cos t - cos (radian a i)))

theorem circ (x r a t : ℝ) (i : Bool) :
    dist (xyArc x r a i t) (xy x (-r*cos a)) ^ 2 = r^2 := by
  rw [dist_eq_norm,norm2]
  cases i <;> simp [xyArc,radian,PiLp.sub_apply,cos_pi_sub] <;>
    linarith [congrArg (fun z : ℝ => r^2*z) (sin_sq_add_cos_sq t)]

theorem chord_sq (x r a t u : ℝ) (i : Bool) :
    dist (xyArc x r a i t) (xyArc x r a i u)^2 =
      (2*r*sin ((u-t)/2))^2 := by
  have trig : cos u*cos t + sin u*sin t = 1-2*sin ((u-t)/2)^2 := by
    rw [← cos_sub]
    have h := cos_two_mul' ((u-t)/2)
    rw [show 2*((u-t)/2)=u-t by ring] at h
    linarith [sin_sq_add_cos_sq ((u-t)/2)]
  rw [dist_eq_norm,norm2]
  cases i <;> simp only [PiLp.sub_apply,xyArc,xy0,xy1] <;>
    simp [radian] <;>
    linarith [congrArg (fun z : ℝ => r^2*z) (sin_sq_add_cos_sq t),
      congrArg (fun z : ℝ => r^2*z) (sin_sq_add_cos_sq u),
      congrArg (fun z : ℝ => r^2*z) trig]

theorem chord_bound (x r a t u : ℝ) (i : Bool) (hr : 0 ≤ r)
    (tu : t ≤ u) (width : u-t ≤ 2*π) :
    dist (xyArc x r a i t) (xyArc x r a i u) ≤ r*(u-t) := by
  have nn : 0 ≤ (u-t)/2 := by linarith
  have sn := sin_nonneg_of_nonneg_of_le_pi nn (by linarith)
  have pos : 0 ≤ 2*r*sin ((u-t)/2) := mul_nonneg (by linarith) sn
  have sm := mul_le_mul_of_nonneg_left (sin_le nn) hr
  apply le_trans _ (show 2*r*sin ((u-t)/2) ≤ r*(u-t) by linarith)
  exact (sq_le_sq₀ dist_nonneg pos).mp (chord_sq x r a t u i).le

theorem arc_start (x r a : ℝ) (i : Bool) :
    xyArc x r a i (-radian a i) = xy (x-r*sin a) 0 := by
  simp only [xyArc,sin_neg,cos_neg,sub_self,mul_zero,mul_neg]
  cases i <;> simp [radian] <;> rw [sub_eq_add_neg x]

theorem arc_finish (x r a : ℝ) (i : Bool) :
    xyArc x r a i (radian a i) = xy (x+r*sin a) 0 := by
  cases i <;> simp [xyArc,radian,sin_pi_sub]

theorem contact_end (x r a t : ℝ) (i : Bool)
    (lo : -radian a i ≤ t) (hi : t ≤ radian a i)
    (bd : radian a i ≤ π) (zero : xyArc x r a i t 1 = 0) :
    r=0 ∨ t = radian a i ∨ t = -radian a i := by
  by_cases hr : r=0
  · exact .inl hr
  right
  have h : cos t = cos (radian a i) := by
    simp only [xyArc,xy1] at zero
    have non : (if i then (1:ℝ) else -1)*r ≠ 0 := mul_ne_zero (by split <;> norm_num) hr
    exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left non)
  have z : 0 ≤ radian a i := by linarith
  apply (abs_eq z).mp
  apply strictAntiOn_cos.injOn (show |t| ∈ Set.Icc 0 π from
    ⟨abs_nonneg _,abs_le.mpr ⟨by linarith,by linarith⟩⟩) (show radian a i ∈ Set.Icc 0 π from ⟨z,bd⟩)
  rwa [cos_abs]
#print axioms circ
#print axioms contact_end
#print axioms chord_bound
end
end DT.Ladder
