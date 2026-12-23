import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# 平面欧氏 Delaunay 最坏伸长因子的精确上界：分段势函数核心定理

本文件将《精确上界证明.md》第 2、4、5、6 节中的核心解析与三角推理形式化为 Lean 4 定理，
补足无 Mathlib 标准库审查脚本中的实分析与微积分环节：
1. 换圆望远镜恒等式（第 2 节）；
2. 反射反对称性式 (5) 与 `F_{D_q}` 精确展开式 (6)（第 4 节）；
3. 同盘同号滑动第三项 `(x - U c C)(1 - cos q)` 的导数公式与严格非减性（第 4 节）；
4. 急角换号双启用区的式 (10) 恒等式、余项非负性与完整换号定理（第 5 节）；
5. 钝角中央小窗的线性正弦相消、余项非负性与完整精确取等定理（第 6 节）。
-/

namespace DelaunayLean.ExactUpper

open Real

/-- 第 2 节势函数 `F_K(a, g, y) = -a - U * cos a * cos g + sin a * K(a, g, y)` -/
noncomputable def F_K (U : ℝ) (K : ℝ → ℝ → ℝ → ℝ) (a g y : ℝ) : ℝ :=
  -a - U * cos a * cos g + sin a * K a g y

/-- 第 3 节精确曲线势函数 `F_0(a, z) = -a - U * cos a * cos z + sin a * K_0(z)` -/
noncomputable def F_0 (U : ℝ) (K0 : ℝ → ℝ) (a z : ℝ) : ℝ :=
  -a - U * cos a * cos z + sin a * K0 z

/-- 第 3 节带左侧正部修正的曲线 `\bar K(z) = K_0(z) + 3.8 * (-0.763 - z)_+` -/
noncomputable def Kbar (K0 : ℝ → ℝ) (z : ℝ) : ℝ :=
  K0 z + (38 / 10 : ℝ) * max 0 (-763 / 1000 - z)

/-- 第 4 节式 (3)：带移位参数 `q` 的曲线势函数 `D_q(g, y)` -/
noncomputable def D_q (U : ℝ) (K0 : ℝ → ℝ) (q g y : ℝ) : ℝ :=
  Kbar K0 (g - q) + U * cos g * y * sin q + (1 - cos q)

/-- 局部高度不变量 `Z(a, g, y) = cos a * sin g + sin a * cos g * y` -/
noncomputable def Z_inv (a g y : ℝ) : ℝ :=
  cos a * sin g + sin a * cos g * y

/-! ### 第 2 节：换圆望远镜恒等式 -/

/-- 同门换圆时的精确计费恒等式（《精确上界证明.md》第 2 节） -/
theorem disk_switch_identity {U r R a b g y ℓ : ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    (h1 : r * sin a = ℓ) (h2 : R * sin b = ℓ) :
    r * F_K U K a g y - R * F_K U K b g y =
      R * b - r * a - U * (r * cos a - R * cos b) * cos g +
        ℓ * (K a g y - K b g y) := by
  unfold F_K
  linear_combination K a g y * h1 - K b g y * h2

/-! ### 第 4 节：反射反对称性式 (5) 与 `F_{D_q}` 展开式 (6) -/

/-- 式 (5)：若 `K(π - a, g, -y) = -K(a, g, y)`，则 `F_K(π - a, g, -y) = -π - F_K(a, g, y)` -/
theorem F_K_reflect {U a g y : ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    (hanti : K (π - a) g (-y) = -K a g y) :
    F_K U K (π - a) g (-y) = -π - F_K U K a g y := by
  unfold F_K
  rw [cos_pi_sub, sin_pi_sub, hanti]
  ring

/-- 式 (6)：将 `D_q` 代入 `F_K` 的精确展开恒等式 -/
theorem F_Dq_eq (U : ℝ) (K0 : ℝ → ℝ) (q a g y : ℝ) :
    F_K U (fun _ g' y' => D_q U K0 q g' y') a g y =
      F_0 U K0 a (g - q) + U * Z_inv a g y * sin q +
        (sin a - U * cos a * cos g) * (1 - cos q) +
        (38 / 10 : ℝ) * sin a * max 0 (-763 / 1000 - (g - q)) := by
  unfold F_K F_0 D_q Kbar Z_inv
  rw [cos_sub]
  ring

/-! ### 第 4 节：同盘同号滑动第三项的导数与单调性 -/

/-- 固定相位 `θ = g + sin a` 时，`a ↦ sin a - U * cos a * cos(θ - sin a)` 的精确导数 -/
theorem hasDerivAt_same_sign_drift (U θ a : ℝ) :
    HasDerivAt (fun t => sin t - U * cos t * cos (θ - sin t))
      (cos a + U * sin a * cos (θ - sin a) - U * cos a ^ 2 * sin (θ - sin a)) a := by
  have dg : HasDerivAt (fun t => θ - sin t) (-cos a) a :=
    ((hasDerivAt_const a θ).sub (hasDerivAt_sin a)).congr_deriv (by ring)
  have dcosg : HasDerivAt (fun t => cos (θ - sin t)) (-sin (θ - sin a) * -cos a) a :=
    dg.cos
  have dUcos : HasDerivAt (fun t => U * cos t) (U * -sin a) a :=
    (hasDerivAt_cos a).const_mul U
  have dprod : HasDerivAt (fun t => (U * cos t) * cos (θ - sin t))
      ((U * -sin a) * cos (θ - sin a) + (U * cos a) * (-sin (θ - sin a) * -cos a)) a :=
    dUcos.mul dcosg
  exact ((hasDerivAt_sin a).sub dprod).congr_deriv (by ring)

/-- 在 `0 ≤ a ≤ π/2`, `g ∈ [-π/2, 0.55]`, `0 ≤ U ≤ 1.6` 时，同号滑动第三项的导数非负 -/
theorem same_sign_drift_deriv_nonneg {U a g : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ π / 2)
    (hg0 : -(π / 2) ≤ g) (hg1 : g ≤ 55 / 100)
    (hU0 : 0 ≤ U) (hU1 : U ≤ 16 / 10) :
    0 ≤ cos a + U * sin a * cos g - U * cos a ^ 2 * sin g := by
  have hsin_a : 0 ≤ sin a := sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith [pi_pos])
  have hcos_a : 0 ≤ cos a := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], ha1⟩
  have hcos_a_le1 : cos a ≤ 1 := cos_le_one a
  have hcos_g : 0 ≤ cos g := cos_nonneg_of_mem_Icc ⟨hg0, by linarith [Real.pi_gt_three]⟩
  have hsin_g_le : sin g ≤ 55 / 100 := by
    by_cases hgp : 0 ≤ g
    · have h1 : sin g ≤ g := by
        rcases eq_or_lt_of_le hgp with rfl | hpos
        · simp
        · exact (Real.sin_lt hpos).le
      linarith
    · push Not at hgp
      have hsin_neg : sin g ≤ 0 := by
        have h1 : 0 ≤ sin (-g) :=
          sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
        rw [sin_neg] at h1
        linarith
      linarith
  have hUsin : U * sin g ≤ 88 / 100 := by
    have h1 : U * sin g ≤ U * (55 / 100) := mul_le_mul_of_nonneg_left hsin_g_le hU0
    nlinarith
  have hcos_sq : cos a ^ 2 ≤ cos a := by nlinarith
  have hterm1 : 0 ≤ U * sin a * cos g := by positivity
  have hterm2 : U * cos a ^ 2 * sin g ≤ (88 / 100) * cos a := by
    by_cases hsgn : 0 ≤ sin g
    · have h1 : U * cos a ^ 2 * sin g = (U * sin g) * cos a ^ 2 := by ring
      rw [h1]
      have h2 : (U * sin g) * cos a ^ 2 ≤ (88 / 100) * cos a ^ 2 :=
        mul_le_mul_of_nonneg_right hUsin (sq_nonneg _)
      nlinarith
    · push Not at hsgn
      have hneg : U * cos a ^ 2 * sin g ≤ 0 := by
        have : 0 ≤ U * cos a ^ 2 := by positivity
        nlinarith
      linarith
  linarith

/-- 同盘同号滑动时，`(sin a - U cos a cos(θ - sin a)) * (1 - cos q)` 随 `a` 非减 -/
theorem same_sign_drift_mono {U θ q a₁ a₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂ : a₂ ≤ π / 2)
    (hθ_lo : -(π / 2) ≤ θ - sin a₂) (hθ_hi : θ - sin a₁ ≤ 55 / 100)
    (hU0 : 0 ≤ U) (hU1 : U ≤ 16 / 10) :
    (sin a₁ - U * cos a₁ * cos (θ - sin a₁)) * (1 - cos q) ≤
      (sin a₂ - U * cos a₂ * cos (θ - sin a₂)) * (1 - cos q) := by
  have h1cos : 0 ≤ 1 - cos q := by linarith [cos_le_one q]
  apply mul_le_mul_of_nonneg_right _ h1cos
  let φ : ℝ → ℝ := fun t => sin t - U * cos t * cos (θ - sin t)
  have hmono : MonotoneOn φ (Set.Icc a₁ a₂) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a₁ a₂)
    · exact fun x _ => (hasDerivAt_same_sign_drift U θ x).continuousAt.continuousWithinAt
    · exact fun x _ => (hasDerivAt_same_sign_drift U θ x).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Icc a₁ a₂ := interior_subset hx
      rw [(hasDerivAt_same_sign_drift U θ x).deriv]
      have hsin_mono1 : sin a₁ ≤ sin x :=
        sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [hx'.2]) hx'.1
      have hsin_mono2 : sin x ≤ sin a₂ :=
        sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos, hx'.1]) ha₂ hx'.2
      exact same_sign_drift_deriv_nonneg (by linarith [hx'.1]) (by linarith [hx'.2])
        (by linarith) (by linarith) hU0 hU1
  exact hmono ⟨le_rfl, ha₁₂⟩ ⟨ha₁₂, le_rfl⟩ ha₁₂

/-! ### 第 5 节：急角换号双启用区的式 (10) 与完整换号定理 -/

/-- 式 (10) 的精确三角恒等式：`h = -g - (b - α)` 时 `cos α * cos h - cos b * cos g = -(sin b * sin g + sin α * sin h)` -/
theorem switch_cos_diff_identity {b α g h : ℝ} (hh : h = -g - (b - α)) :
    cos α * cos h - cos b * cos g = -(sin b * sin g + sin α * sin h) := by
  have heq : h - α = -(g + b) := by linarith
  have hcos : cos (h - α) = cos (g + b) := by rw [heq, cos_neg]
  rw [cos_sub, cos_add] at hcos
  linarith

/-- 式 (10) 余项非负性：急角双启用区 `w ≥ x` 且 `h ≤ -g`、`g ≤ 0.55` -/
theorem acute_switch_remainder_nonneg {U b α g h q : ℝ}
    (hh : h = -g - (b - α))
    (hα0 : 0 ≤ α) (hαb : α ≤ b) (hb : b ≤ π / 2)
    (hg0 : -(π / 2) ≤ g) (hg1 : g ≤ 55 / 100)
    (hh0 : -(π / 2) ≤ h) (hh1 : h ≤ -g)
    (hU0 : 0 ≤ U) (hU1 : U ≤ 16 / 10) :
    0 ≤ (sin b - sin α + U * (cos α * cos h - cos b * cos g)) * (1 - cos q) := by
  have h1cos : 0 ≤ 1 - cos q := by linarith [cos_le_one q]
  apply mul_nonneg _ h1cos
  rw [switch_cos_diff_identity hh]
  have hsin_h_le : sin h ≤ -sin g := by
    have h1 : sin h ≤ sin (-g) :=
      sin_le_sin_of_le_of_le_pi_div_two hh0 (by linarith) hh1
    rwa [sin_neg] at h1
  have hsin_α_nn : 0 ≤ sin α := sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith [pi_pos])
  have hsin_wx : sin α ≤ sin b :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hb hαb
  have hwx_nn : 0 ≤ sin b - sin α := by linarith
  have hsin_g_le : sin g ≤ 55 / 100 := by
    by_cases hgp : 0 ≤ g
    · rcases eq_or_lt_of_le hgp with rfl | hpos
      · simp; norm_num
      · linarith [Real.sin_lt hpos]
    · push Not at hgp
      have h1 : 0 ≤ sin (-g) :=
        sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
      rw [sin_neg] at h1
      linarith
  have hUsin : U * sin g ≤ 88 / 100 := by
    have := mul_le_mul_of_nonneg_left hsin_g_le hU0
    nlinarith
  have hcomb : sin b * sin g + sin α * sin h ≤ (sin b - sin α) * sin g := by
    have := mul_le_mul_of_nonneg_left hsin_h_le hsin_α_nn
    linarith
  have hUcomb : U * (sin b * sin g + sin α * sin h) ≤ (sin b - sin α) * (U * sin g) := by
    have := mul_le_mul_of_nonneg_left hcomb hU0
    linarith
  nlinarith

/-- 第 5 节完整急角双启用换号定理：由性质二 `(1)`、两侧 `Z` 相反及出门正部为零推出 `F_{D_q}(b,g,y) ≥ F_{D_{-q}}(α,h,v)` -/
theorem acute_switch_both_curves {U b α g h y v q : ℝ} {K0 : ℝ → ℝ}
    (hh : h = -g - (b - α))
    (hα0 : 0 ≤ α) (hαb : α ≤ b) (hb : b ≤ π / 2)
    (hg0 : -(π / 2) ≤ g) (hg1 : g ≤ 55 / 100)
    (hh0 : -(π / 2) ≤ h) (hh1 : h ≤ -g)
    (hU0 : 0 ≤ U) (hU1 : U ≤ 16 / 10)
    (hZ : Z_inv b g y + Z_inv α h v = 0)
    (hpos_out : -763 / 1000 - (h + q) ≤ 0)
    (hprop2 : F_0 U K0 b (g - q) + (38 / 10 : ℝ) * sin b * max 0 (-763 / 1000 - (g - q)) ≥
      F_0 U K0 α (h + q)) :
    F_K U (fun _ g' y' => D_q U K0 q g' y') b g y ≥
      F_K U (fun _ g' y' => D_q U K0 (-q) g' y') α h v := by
  rw [F_Dq_eq, F_Dq_eq]
  have hmax_out : max (0 : ℝ) (-763 / 1000 - (h - -q)) = 0 := by
    have : -763 / 1000 - (h - -q) = -763 / 1000 - (h + q) := by ring
    rw [this]
    exact max_eq_left hpos_out
  rw [hmax_out, mul_zero, add_zero]
  have hrem := acute_switch_remainder_nonneg (q := q) hh hα0 hαb hb hg0 hg1 hh0 hh1 hU0 hU1
  have hsin_neg : sin (-q) = -sin q := sin_neg q
  have hcos_neg : cos (-q) = cos q := cos_neg q
  have hhq : h - -q = h + q := by ring
  rw [hsin_neg, hcos_neg, hhq]
  have hZcancel : U * Z_inv b g y * sin q - U * Z_inv α h v * (-sin q) = 0 := by
    linear_combination U * sin q * hZ
  linarith

/-! ### 第 6 节：钝角中央小窗精确取等定理 -/

/-- 第 6 节钝角小窗余项恒等式：`a = π - b`, `h = -g - (b - α)` 时的精确化简 -/
theorem obtuse_window_remainder_identity {U a b α g h q : ℝ}
    (ha : a = π - b) (hh : h = -g - (b - α)) :
    (-sin a - sin α + U * (cos α * cos h + cos a * cos g)) * (1 - cos q) =
      (-sin b * (1 + U * sin g) - sin α * (1 + U * sin h)) * (1 - cos q) := by
  rw [ha, sin_pi_sub, cos_pi_sub]
  have hcid := switch_cos_diff_identity hh
  linear_combination (1 - cos q) * U * hcid

/-- 第 6 节完整钝角中央小窗定理：由性质三 `(2)`、反射后两门 `Z` 相等及 `-U sin g > 1, -U sin h > 1` 推出 `-π - F_{D_q}(a,g,-y) ≥ F_{D_{-q}}(α,h,v)` -/
theorem obtuse_central_window {U a b α g h y v q : ℝ} {K0 : ℝ → ℝ}
    (ha : a = π - b) (hh : h = -g - (b - α))
    (hb0 : 0 ≤ b) (hb1 : b ≤ π) (hα0 : 0 ≤ α) (hα1 : α ≤ π)
    (hZ_eq : Z_inv a g (-y) = Z_inv α h v)
    (hpos_in : -763 / 1000 - (g - q) ≤ 0)
    (hpos_out : -763 / 1000 - (h + q) ≤ 0)
    (hg_steep : 1 < -(U * sin g))
    (hh_steep : 1 < -(U * sin h))
    (hprop3 : π + F_0 U K0 a (g - q) + F_0 U K0 α (h + q) ≤ 0) :
    -π - F_K U (fun _ g' y' => D_q U K0 q g' y') a g (-y) ≥
      F_K U (fun _ g' y' => D_q U K0 (-q) g' y') α h v := by
  rw [F_Dq_eq, F_Dq_eq]
  have hmax_in : max (0 : ℝ) (-763 / 1000 - (g - q)) = 0 := max_eq_left hpos_in
  have hmax_out : max (0 : ℝ) (-763 / 1000 - (h - -q)) = 0 := by
    have : -763 / 1000 - (h - -q) = -763 / 1000 - (h + q) := by ring
    rw [this]; exact max_eq_left hpos_out
  rw [hmax_in, hmax_out, mul_zero, mul_zero, add_zero, add_zero]
  have hhq : h - -q = h + q := by ring
  rw [sin_neg, cos_neg, hhq]
  have hsin_b : 0 ≤ sin b := sin_nonneg_of_nonneg_of_le_pi hb0 hb1
  have hsin_α : 0 ≤ sin α := sin_nonneg_of_nonneg_of_le_pi hα0 hα1
  have h1cos : 0 ≤ 1 - cos q := by linarith [cos_le_one q]
  have hrem_nn : 0 ≤ (-sin b * (1 + U * sin g) - sin α * (1 + U * sin h)) * (1 - cos q) := by
    apply mul_nonneg _ h1cos
    have h1 : 0 ≤ -sin b * (1 + U * sin g) := by nlinarith
    have h2 : 0 ≤ -sin α * (1 + U * sin h) := by nlinarith
    linarith
  have hrem_id := obtuse_window_remainder_identity (U := U) (q := q) ha hh
  have hdiff : (-π - (F_0 U K0 a (g - q) + U * Z_inv a g (-y) * sin q +
        (sin a - U * cos a * cos g) * (1 - cos q))) -
      (F_0 U K0 α (h + q) + U * Z_inv α h v * (-sin q) +
        (sin α - U * cos α * cos h) * (1 - cos q)) =
      -(π + F_0 U K0 a (g - q) + F_0 U K0 α (h + q)) +
        (-sin a - sin α + U * (cos α * cos h + cos a * cos g)) * (1 - cos q) -
        U * (Z_inv a g (-y) - Z_inv α h v) * sin q := by ring
  rw [hZ_eq, sub_self, mul_zero, zero_mul, sub_zero, hrem_id] at hdiff
  rw [hZ_eq]
  linarith

end DelaunayLean.ExactUpper
