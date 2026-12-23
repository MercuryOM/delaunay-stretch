import TurnCurvature
open DelaunayLean.Section6 DT.UpperRedTeam DT.Lean15K DT.Lean16E Real Filter Topology DT.Ladder DT.Lean17E DT.Penalty
namespace DT.Turn
noncomputable section

lemma norm_add_bound {x y a b A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : A^2 = x^2+y^2) (hb : B^2 = a^2+b^2) :
    (x+a)^2+(y+b)^2 ≤ (A+B)^2 := by
  have h : (x*a+y*b)^2 ≤ (A*B)^2 := by
    rw [mul_pow,ha,hb]
    nlinarith [sq_nonneg (x*b-y*a)]
  have abs := le_of_sq_le_sq h (mul_nonneg hA hB)
  linarith

def lenAt (h k x : ℝ) := 2*x*rGeom h k x
def v₁ (h k x : ℝ) := 2*|h-k| *(x/sin x)
def v₂ (h k x : ℝ) := 2*√(h*k)*(x/cos (x/2))

lemma decomp {h k x : ℝ} (hh : 0<h) (hk : 0<k) (hx : x ∈ Set.Ioo (0:ℝ) π) :
    (lenAt h k x)^2 = (v₁ h k x)^2+(v₂ h k x)^2 := by
  have nn : 0 ≤ (h-k)^2*(x/sin x)^2 + h*k*(x/cos (x/2))^2 := by positivity
  unfold lenAt v₁ v₂
  rw [two_mul_m_mul_rGeom_eq h k hx,mul_pow,Real.sq_sqrt nn,
    mul_pow,mul_pow,sq_abs,mul_pow,mul_pow,Real.sq_sqrt (mul_pos hh hk).le]
  ring

theorem bend {h k x : ℝ} (hh : 0<h) (hk : 0<k) (hx : x ∈ Set.Ioo (0:ℝ) π) :
    ∀ᶠ t in 𝓝 (0:ℝ), t ≠ 0 →
      2*lenAt h k x < lenAt h k (x+t) + lenAt h k (x-t) := by
  have pos : ∀ᶠ t in 𝓝 (0:ℝ), x+t ∈ Set.Ioo 0 π :=
    (show ContinuousAt (fun t : ℝ => x+t) 0 by fun_prop).eventually (isOpen_Ioo.mem_nhds (by simpa using hx))
  have neg : ∀ᶠ t in 𝓝 (0:ℝ), x-t ∈ Set.Ioo 0 π :=
    (show ContinuousAt (fun t : ℝ => x-t) 0 by fun_prop).eventually (isOpen_Ioo.mem_nhds (by simpa using hx))
  filter_upwards [pos,neg,bend_sin hx,bend_cos hx] with t p n s c
  intro ne
  have a : 2*v₁ h k x ≤ v₁ h k (x+t)+v₁ h k (x-t) := by
    unfold v₁
    linarith [mul_le_mul_of_nonneg_left (s ne).le (abs_nonneg (h-k))]
  have b : 2*v₂ h k x < v₂ h k (x+t)+v₂ h k (x-t) := by
    unfold v₂
    linarith [mul_lt_mul_of_pos_left (c ne) (Real.sqrt_pos.mpr (mul_pos hh hk))]
  have ha : 0 ≤ 2*v₁ h k x := by
    have sx := sin_pos_of_pos_of_lt_pi hx.1 hx.2
    have xp := hx.1
    unfold v₁;positivity
  have hb : 0 < 2*v₂ h k x := by
    have cx := cos_pos_of_mem_Ioo (x:=x/2) ⟨by linarith [hx.1,pi_pos],by linarith [hx.2]⟩
    have xp := hx.1
    unfold v₂;positivity
  have pa : 0 < lenAt h k (x+t) := arcLen_pos hh hk p
  have pb : 0 < lenAt h k (x-t) := arcLen_pos hh hk n
  have u := norm_add_bound pa.le pb.le (decomp hh hk p) (decomp hh hk n)
  have pos : 0 < lenAt h k x := arcLen_pos hh hk hx
  apply (sq_lt_sq₀ (mul_pos (by norm_num : (0:ℝ)<2) pos).le (add_pos pa pb).le).mp
  rw [mul_pow,decomp hh hk hx]
  linarith [pow_le_pow_left₀ ha a 2,pow_lt_pow_left₀ b hb.le (by decide : (2:ℕ) ≠ 0)]
#print axioms bend

end
end DT.Turn

