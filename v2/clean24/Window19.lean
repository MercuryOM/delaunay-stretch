import Main19
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
namespace DT.Path19
noncomputable section

variable {X b α g h y v U : ℝ}
lemma sinX (hx : 0<X) (hx' : X<1) (eq : cos X = X) :
    673/1000 < sin X ∧ sin X < 675/1000 := by
  obtain ⟨l,r⟩ := DT.Lean17J.dottie_X_bounds hx hx' eq
  have p := sin_pos_of_pos_of_lt_pi hx (lt_trans hx' (by linarith [pi_gt_three]))
  have id := sin_sq_add_cos_sq X
  rw [eq] at id
  constructor <;> nlinarith

lemma window_arc (hx : 0<X) (hx' : X<1) (eq : cos X = X)
    (t : Touching b α g h y v) (ub : b ≤ π/2+X) (dhi : windowD X b ≤ 37/1000) :
    let d := windowD X b
    2*X-3/100*d ≤ b-α ∧ b-α ≤ 2*X ∧
    X ≤ sin b ∧ sin b ≤ X + 675/1000*d ∧
    X-69/100*d ≤ sin α ∧ sin α ≤ X := by
  intro d
  have dl : 0 ≤ d := by unfold d windowD;linarith
  have dh : d ≤ 37/1000 := dhi
  obtain ⟨xl,xh⟩ := DT.Lean17J.dottie_X_bounds hx hx' eq
  obtain ⟨sl,sh⟩ := sinX hx hx' eq
  have cd : 1-d^2/2 ≤ cos d := by
    have l := Real.abs_sin_le_abs (x:=d/2)
    rw [abs_of_nonneg (by positivity : 0 ≤ d/2)] at l
    have z := cos_two_mul' (d/2)
    rw [show 2*(d/2)=d by ring] at z
    nlinarith [sq_le_sq.mpr (show |sin (d/2)| ≤ |d/2| from Real.abs_sin_le_abs),sin_sq_add_cos_sq (d/2)]
  have sd : 0 ≤ sin d := sin_nonneg_of_nonneg_of_le_pi dl (by linarith [pi_gt_three])
  have sdu := sin_le dl
  have sdX : sin X * sin d ≤ 675/1000*d :=
    mul_le_mul sh.le sdu sd (by norm_num)
  have pr : X-15/1000*d ≤ X*cos d := by
    have a := mul_le_mul_of_nonneg_left cd hx.le
    have b' : X*d ≤ 3/100 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right b' dl]
  have pr' : X*cos d ≤ X := mul_le_of_le_one_right hx.le (cos_le_one d)
  have wb : sin b = X*cos d + sin X*sin d := by
    have u : b = π/2-(d-X) := by unfold d windowD;ring
    rw [u,sin_pi_div_two_sub,cos_sub,eq];ring
  have wbL : X ≤ sin b := by
    have t' := cos_le_cos_of_nonneg_of_le_pi (x:=X-d) (y:=X) (by linarith)
      (by linarith [pi_gt_three]) (by linarith)
    rw [cos_sub,eq] at t'
    linarith
  let m := π/2-X-d
  have am : sin m = X*cos d - sin X*sin d := by
    rw [show m=π/2-(X+d) by unfold m;ring,sin_pi_div_two_sub,cos_add,eq]
  have mm : m ∈ Icc (0:ℝ) π := by unfold m; constructor <;> linarith [pi_gt_three]
  have e : m+sin m ≤ α+sin α := by
    have b' : b = π/2+X-d := by unfold d windowD;ring
    have me : m = π/2-X-d := rfl
    linarith [t.root]
  have ma : m ≤ α := by
    by_contra! u
    exact (not_lt_of_ge e) (add_sin_strictMonoOn ⟨t.right.1.le,t.right.2.1.le⟩ mm u)
  have ma' := alpha_le_A_of_touching t hx hx' eq ub
  have s1 := strictMonoOn_sin.monotoneOn (a:=m) (b:=α)
    ⟨by linarith [mm.1,pi_pos],by linarith⟩ ⟨by linarith [t.right.1,pi_pos],by linarith⟩ ma
  have s2 := strictMonoOn_sin.monotoneOn (a:=α) (b:=π/2-X)
    ⟨by linarith [t.right.1,pi_pos],by linarith⟩ ⟨by linarith [pi_gt_three],by linarith⟩ ma'
  rw [sin_pi_div_two_sub,eq] at s2
  have e' : b-m=2*X := by unfold m d windowD; ring
  refine ⟨?_,by linarith,wbL,by linarith,by linarith,s2⟩
  linarith [t.root]
#print axioms window_arc

end
end DT.Path19

