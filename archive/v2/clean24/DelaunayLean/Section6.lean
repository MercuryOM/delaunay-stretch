import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# 结构定理修订稿第 6 节：替代区间检验的解析不等式

本文件将《结构定理修订稿.md》第 6 节的全部核心解析不等式形式化为 Lean 4 定理，
包括：
- 引理 `(6.1)`: `3 * m * B m ≤ tan m` 与 `1 - 3 * A m * B m ≥ m ^ 2 / 4`
- 定理 `(P)`（正号侧相反接触排除）: `K * (1 - 0.64 * s * max 1 (c / 0.77)) > f`
- 定理 `(N)`（负号侧相反接触排除）: `0.83 * H * C * g * (1 / K + 0.637 / (s * Q)) < 1`
-/

namespace DelaunayLean.Section6

open Real

/-- `A(m) = m * cot(m)` -/
noncomputable def A_fn (m : ℝ) : ℝ := m * (cos m / sin m)

/-- `B(m) = (1 - A(m)) / m^2` -/
noncomputable def B_fn (m : ℝ) : ℝ := (1 - A_fn m) / m ^ 2

/-- 辅助函数 `G(m) = m * (1 + 2 * cos^2 m) - 3 * sin m * cos m` -/
noncomputable def G_fn (m : ℝ) : ℝ := m * (1 + 2 * cos m ^ 2) - 3 * sin m * cos m

/-- 第 5/6 节中的 `f(a, m) = m * cos(a + m) / sin m` -/
noncomputable def f_fn (a m : ℝ) : ℝ := m * cos (a + m) / sin m

/-- 第 5/6 节中的 `K(a, m)` -/
noncomputable def K_fn (a m : ℝ) : ℝ :=
  m / sin a + cos a * f_fn a m * (sin (a + m) / sin m - 2 * (1 - A_fn m) / (m * sin a))

/-! ### 基础三角单调性引理 -/

lemma sin_sub_mul_cos_nonneg {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ π / 2) :
    0 ≤ sin m - m * cos m := by
  let h : ℝ → ℝ := fun x => sin x - x * cos x
  have hderiv : ∀ x : ℝ, HasDerivAt h (x * sin x) x := by
    intro x
    have h1 : HasDerivAt sin (cos x) x := hasDerivAt_sin x
    have h2 : HasDerivAt (fun t => t * cos t) (1 * cos x + x * (-sin x)) x :=
      (hasDerivAt_id x).mul (hasDerivAt_cos x)
    convert h1.sub h2 using 1
    ring
  have hmono : MonotoneOn h (Set.Icc 0 (π / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (π / 2))
    · exact fun x _ => (hderiv x).continuousAt.continuousWithinAt
    · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Icc 0 (π / 2) := interior_subset hx
      rw [(hderiv x).deriv]
      have hsin : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx'.1 (by linarith [pi_pos, hx'.2])
      exact mul_nonneg hx'.1 hsin
  have h0 : h 0 = 0 := by simp [h]
  rw [← h0]
  exact hmono ⟨le_rfl, by linarith [pi_pos]⟩ ⟨hm0, hm1⟩ hm0

lemma sin_sub_mul_cos_ge_cube {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ π / 2) :
    m ^ 2 * sin m / 3 ≤ sin m - m * cos m := by
  let h : ℝ → ℝ := fun x => 3 * (sin x - x * cos x) - x ^ 2 * sin x
  have hderiv : ∀ x : ℝ, HasDerivAt h (x * (sin x - x * cos x)) x := by
    intro x
    have d0 : HasDerivAt (fun t => t * cos t) (1 * cos x + x * (-sin x)) x :=
      (hasDerivAt_id x).mul (hasDerivAt_cos x)
    have h1 : HasDerivAt (fun t => sin t - t * cos t) (x * sin x) x := by
      convert (hasDerivAt_sin x).sub d0 using 1
      ring
    have h2 : HasDerivAt (fun t => t ^ 2 * sin t) (2 * x * sin x + x ^ 2 * cos x) x := by
      have d1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        convert hasDerivAt_pow 2 x using 1
        simp
      exact d1.mul (hasDerivAt_sin x)
    convert (h1.const_mul 3).sub h2 using 1
    ring
  have hmono : MonotoneOn h (Set.Icc 0 (π / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (π / 2))
    · exact fun x _ => (hderiv x).continuousAt.continuousWithinAt
    · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Icc 0 (π / 2) := interior_subset hx
      rw [(hderiv x).deriv]
      exact mul_nonneg hx'.1 (sin_sub_mul_cos_nonneg hx'.1 hx'.2)
  have h0 : h 0 = 0 := by simp [h]
  have hle : h 0 ≤ h m := hmono ⟨le_rfl, by linarith [pi_pos]⟩ ⟨hm0, hm1⟩ hm0
  rw [h0] at hle
  simp only [h] at hle
  linarith

lemma hasDerivAt_G_fn (x : ℝ) :
    HasDerivAt G_fn (4 * sin x * (sin x - x * cos x)) x := by
  unfold G_fn
  have dcos2 : HasDerivAt (fun t => cos t ^ 2) (2 * cos x * (-sin x)) x := by
    convert (hasDerivAt_cos x).pow 2 using 1
    ring
  have d1 : HasDerivAt (fun t => t * (1 + 2 * cos t ^ 2))
      (1 * (1 + 2 * cos x ^ 2) + x * (0 + 2 * (2 * cos x * (-sin x)))) x := by
    exact (hasDerivAt_id x).mul ((hasDerivAt_const x 1).add (dcos2.const_mul 2))
  have d2 : HasDerivAt (fun t => 3 * sin t * cos t)
      ((3 * cos x) * cos x + (3 * sin x) * (-sin x)) x :=
    ((hasDerivAt_sin x).const_mul 3).mul (hasDerivAt_cos x)
  convert d1.sub d2 using 1
  have hsc : sin x ^ 2 + cos x ^ 2 = 1 := sin_sq_add_cos_sq x
  nlinarith

lemma G_fn_nonneg {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ π / 2) : 0 ≤ G_fn m := by
  have hmono : MonotoneOn G_fn (Set.Icc 0 (π / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (π / 2))
    · exact fun x _ => (hasDerivAt_G_fn x).continuousAt.continuousWithinAt
    · exact fun x _ => (hasDerivAt_G_fn x).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Icc 0 (π / 2) := interior_subset hx
      rw [(hasDerivAt_G_fn x).deriv]
      have hsin : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx'.1 (by linarith [pi_pos, hx'.2])
      exact mul_nonneg (by linarith) (sin_sub_mul_cos_nonneg hx'.1 hx'.2)
  have h0 : G_fn 0 = 0 := by simp [G_fn]
  rw [← h0]
  exact hmono ⟨le_rfl, by linarith [pi_pos]⟩ ⟨hm0, hm1⟩ hm0

lemma G_fn_ge_quartic {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ π / 2) :
    m ^ 3 * sin m ^ 2 / 4 ≤ G_fn m := by
  let h : ℝ → ℝ := fun x => G_fn x - x ^ 3 * sin x ^ 2 / 4
  have hderiv : ∀ x : ℝ, HasDerivAt h
      (4 * sin x * (sin x - x * cos x) -
        (3 / 4 * x ^ 2 * sin x ^ 2 + 1 / 2 * x ^ 3 * sin x * cos x)) x := by
    intro x
    have d1 := hasDerivAt_G_fn x
    have dpow3 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
      convert hasDerivAt_pow 3 x using 1
    have dsin2 : HasDerivAt (fun t : ℝ => sin t ^ 2) (2 * sin x * cos x) x := by
      convert (hasDerivAt_sin x).pow 2 using 1
      ring
    have d2 : HasDerivAt (fun t : ℝ => t ^ 3 * sin t ^ 2 / 4)
        ((3 * x ^ 2 * sin x ^ 2 + x ^ 3 * (2 * sin x * cos x)) / 4) x :=
      (dpow3.mul dsin2).div_const 4
    convert d1.sub d2 using 1
    ring
  have hmono : MonotoneOn h (Set.Icc 0 (π / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (π / 2))
    · exact fun x _ => (hderiv x).continuousAt.continuousWithinAt
    · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Icc 0 (π / 2) := interior_subset hx
      rw [(hderiv x).deriv]
      have hsin : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx'.1 (by linarith [pi_pos, hx'.2])
      have h1 : x ^ 2 * sin x / 3 ≤ sin x - x * cos x := sin_sub_mul_cos_ge_cube hx'.1 hx'.2
      have h2 : x * cos x ≤ sin x := by linarith [sin_sub_mul_cos_nonneg hx'.1 hx'.2]
      have h3 : 4 * sin x * (x ^ 2 * sin x / 3) ≤ 4 * sin x * (sin x - x * cos x) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      have h4 : x ^ 3 * sin x * cos x ≤ x ^ 2 * sin x ^ 2 := by
        have hx2s : 0 ≤ x ^ 2 * sin x := mul_nonneg (sq_nonneg x) hsin
        nlinarith
      nlinarith [sq_nonneg x, sq_nonneg (sin x)]
  have h0 : h 0 = 0 := by simp [h, G_fn]
  have hle : h 0 ≤ h m := hmono ⟨le_rfl, by linarith [pi_pos]⟩ ⟨hm0, hm1⟩ hm0
  rw [h0] at hle
  simp only [h] at hle
  linarith

/-! ### 引理 (6.1) -/

/-- 式 (6.1) 第一部分：`3 * m * B(m) ≤ tan(m)` -/
theorem lemma_6_1_first {m : ℝ} (hm0 : 0 < m) (hm1 : m < π / 2) :
    3 * m * B_fn m ≤ tan m := by
  have hsin : 0 < sin m := sin_pos_of_pos_of_lt_pi hm0 (by linarith [pi_pos])
  have hcos : 0 < cos m := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hm1⟩
  have hG : 0 ≤ G_fn m := G_fn_nonneg hm0.le hm1.le
  have hsc : sin m ^ 2 + cos m ^ 2 = 1 := sin_sq_add_cos_sq m
  have hdiff : tan m - 3 * m * B_fn m = G_fn m / (m * sin m * cos m) := by
    unfold B_fn A_fn G_fn
    rw [tan_eq_sin_div_cos]
    field_simp [hm0.ne', hsin.ne', hcos.ne']
    nlinarith
  have hden : 0 < m * sin m * cos m := by positivity
  linarith [div_nonneg hG hden.le]

/-- 式 (6.1) 第二部分：`1 - 3 * A(m) * B(m) ≥ m^2 / 4` -/
theorem lemma_6_1_second {m : ℝ} (hm0 : 0 < m) (hm1 : m < π / 2) :
    m ^ 2 / 4 ≤ 1 - 3 * A_fn m * B_fn m := by
  have hsin : 0 < sin m := sin_pos_of_pos_of_lt_pi hm0 (by linarith [pi_pos])
  have hG : m ^ 3 * sin m ^ 2 / 4 ≤ G_fn m := G_fn_ge_quartic hm0.le hm1.le
  have hsc : sin m ^ 2 + cos m ^ 2 = 1 := sin_sq_add_cos_sq m
  have hdiff : (1 - 3 * A_fn m * B_fn m) - m ^ 2 / 4 =
      (G_fn m - m ^ 3 * sin m ^ 2 / 4) / (m * sin m ^ 2) := by
    unfold B_fn A_fn G_fn
    field_simp [hm0.ne', hsin.ne']
    nlinarith
  have hden : 0 < m * sin m ^ 2 := by positivity
  linarith [div_nonneg (sub_nonneg.mpr hG) hden.le]

/-! ### 定理 (P)：正号侧解析不等式 -/

theorem theorem_P {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (ham : a + m < π / 2) :
    K_fn a m * (1 - (64 / 100 : ℝ) * sin a * max 1 (cos a / (77 / 100))) > f_fn a m := by
  have ha_lt : a < π / 2 := by linarith
  have hm_lt : m < π / 2 := by linarith
  have hs : 0 < sin a := sin_pos_of_pos_of_lt_pi ha (by linarith [pi_pos])
  have hc : 0 < cos a := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], ha_lt⟩
  have hsm : 0 < sin m := sin_pos_of_pos_of_lt_pi hm (by linarith [pi_pos])
  have hcm : 0 < cos m := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hm_lt⟩
  have hcam : 0 < cos (a + m) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], ham⟩
  have hf_pos : 0 < f_fn a m := by
    unfold f_fn
    positivity
  set s := sin a
  set c := cos a
  set w := s ^ 2
  set v := tan a * tan m
  have hsc : s ^ 2 + c ^ 2 = 1 := sin_sq_add_cos_sq a
  have hw_pos : 0 < w := by positivity
  have hv_pos : 0 < v := by
    have hta : 0 < tan a := by rw [tan_eq_sin_div_cos]; positivity
    have htm : 0 < tan m := by rw [tan_eq_sin_div_cos]; positivity
    positivity
  have h1v_eq : 1 - v = cos (a + m) / (c * cos m) := by
    have hc' : cos a ≠ 0 := hc.ne'
    simp only [v, tan_eq_sin_div_cos, cos_add, c]
    field_simp [hc', hcm.ne']
  have h1v_pos : 0 < 1 - v := by rw [h1v_eq]; positivity
  have hB : 3 * m * B_fn m ≤ tan m := lemma_6_1_first hm hm_lt
  have hKf_id : K_fn a m / f_fn a m =
      tan m / (s * c * (1 - v)) - 2 * c * m * B_fn m / s + c ^ 2 + s * c / tan m := by
    have hs' : sin a ≠ 0 := hs.ne'
    have hc' : cos a ≠ 0 := hc.ne'
    unfold K_fn f_fn B_fn
    rw [h1v_eq, tan_eq_sin_div_cos, sin_add]
    simp only [s, c]
    field_simp [hs', hc', hsm.ne', hcm.ne', hcam.ne', hm.ne']
    ring
  have hKf_step1 : K_fn a m / f_fn a m ≥
      v / (w * (1 - v)) - 2 * (1 - w) * v / (3 * w) + (1 - w) + w / v := by
    rw [hKf_id]
    have ht1 : tan m / (s * c * (1 - v)) = v / (w * (1 - v)) := by
      simp only [v, w, tan_eq_sin_div_cos, s, c]
      field_simp [hs.ne', hc.ne', hcm.ne', h1v_pos.ne']
    have ht2 : s * c / tan m = w / v := by
      simp only [v, w, tan_eq_sin_div_cos, s, c]
      field_simp [hs.ne', hc.ne', hsm.ne', hcm.ne']
    have ht3 : c ^ 2 = 1 - w := by simp only [w]; linarith
    have ht4 : 2 * c * m * B_fn m / s ≤ 2 * (1 - w) * v / (3 * w) := by
      have h1 : 2 * (1 - w) * v / (3 * w) = 2 * c * tan m / (3 * s) := by
        have hcw : 1 - w = c ^ 2 := by simp only [w]; linarith
        rw [hcw]
        simp only [v, w, tan_eq_sin_div_cos, s, c]
        field_simp [hs.ne', hc.ne', hcm.ne']
      rw [h1]
      have hmul : 2 * c * (3 * m * B_fn m) ≤ 2 * c * tan m :=
        mul_le_mul_of_nonneg_left hB (by positivity)
      have hdiv := div_le_div_of_nonneg_right hmul (show (0 : ℝ) ≤ 3 * s by positivity)
      have hl : 2 * c * (3 * m * B_fn m) / (3 * s) = 2 * c * m * B_fn m / s := by
        field_simp [hs.ne']
      linarith
    rw [ht1, ht2, ht3]
    linarith
  have hKf_step2 : K_fn a m / f_fn a m ≥
      1 + w * (1 - v) / v + (1 + 2 * w) * v / (3 * w * (1 - v)) := by
    have hsub : (v / (w * (1 - v)) - 2 * (1 - w) * v / (3 * w) + (1 - w) + w / v) -
        (1 + w * (1 - v) / v + (1 + 2 * w) * v / (3 * w * (1 - v))) =
        2 * (1 - w) * v ^ 2 / (3 * w * (1 - v)) := by
      field_simp [hw_pos.ne', hv_pos.ne', h1v_pos.ne']
      ring
    have hpos : 0 ≤ 2 * (1 - w) * v ^ 2 / (3 * w * (1 - v)) := by
      have h1w : 0 ≤ 1 - w := by simp only [w]; nlinarith
      positivity
    linarith
  have hKf_amgm : K_fn a m / f_fn a m ≥ 1 + 2 * Real.sqrt ((1 + 2 * w) / 3) := by
    set X := w * (1 - v) / v
    set Y := (1 + 2 * w) * v / (3 * w * (1 - v))
    have hX : 0 ≤ X := by positivity
    have hY : 0 ≤ Y := by positivity
    have hXY : X * Y = (1 + 2 * w) / 3 := by
      simp only [X, Y]
      field_simp [hw_pos.ne', hv_pos.ne', h1v_pos.ne']
    have ham : 2 * Real.sqrt (X * Y) ≤ X + Y := by
      have hsq : 0 ≤ (Real.sqrt X - Real.sqrt Y) ^ 2 := sq_nonneg _
      have hx : Real.sqrt X ^ 2 = X := Real.sq_sqrt hX
      have hy : Real.sqrt Y ^ 2 = Y := Real.sq_sqrt hY
      rw [Real.sqrt_mul hX]
      nlinarith
    rw [hXY] at ham
    linarith
  suffices hmain : (K_fn a m / f_fn a m) *
      (1 - (64 / 100 : ℝ) * s * max 1 (c / (77 / 100))) > 1 by
    have hmul := mul_lt_mul_of_pos_right hmain hf_pos
    have hlhs : K_fn a m / f_fn a m * (1 - 64 / 100 * s * max 1 (c / (77 / 100))) * f_fn a m =
        K_fn a m * (1 - 64 / 100 * s * max 1 (c / (77 / 100))) := by
      field_simp [hf_pos.ne']
    linarith
  by_cases hs83 : s ≤ 83 / 100
  · have hsc_half : s * c ≤ 1 / 2 := by nlinarith [sq_nonneg (s - c)]
    have hmax_le : s * max 1 (c / (77 / 100)) ≤ 83 / 100 := by
      rw [mul_max_of_nonneg _ _ hs.le]
      apply max_le
      · linarith
      · nlinarith
    have hfac : 1 - 64 / 100 * (83 / 100 : ℝ) ≤
        1 - (64 / 100 : ℝ) * s * max 1 (c / (77 / 100)) := by nlinarith
    have hsqrt_gt : Real.sqrt (1 / 3) < Real.sqrt ((1 + 2 * w) / 3) :=
      Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hKf_gt : 1 + 2 * Real.sqrt (1 / 3) < K_fn a m / f_fn a m := by linarith
    have hnum : (1 : ℝ) < (1 + 2 * Real.sqrt (1 / 3)) * (1 - 64 / 100 * (83 / 100 : ℝ)) := by
      have hsq : ((1 / (1 - 64 / 100 * (83 / 100 : ℝ)) - 1) / 2) ^ 2 < (1 / 3 : ℝ) := by norm_num
      have hrt : (1 / (1 - 64 / 100 * (83 / 100 : ℝ)) - 1) / 2 < Real.sqrt (1 / 3) := by
        have hpos_r : 0 ≤ (1 / (1 - 64 / 100 * (83 / 100 : ℝ)) - 1) / 2 := by norm_num
        rw [← Real.sqrt_sq hpos_r]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
      linarith
    have hpos1 : (0 : ℝ) < 1 - 64 / 100 * (83 / 100) := by norm_num
    have hpos_Kf : 0 < K_fn a m / f_fn a m := by
      have : 0 ≤ Real.sqrt (1 / 3) := Real.sqrt_nonneg _
      linarith
    calc (1 : ℝ) < (1 + 2 * Real.sqrt (1 / 3)) * (1 - 64 / 100 * (83 / 100 : ℝ)) := hnum
      _ < (K_fn a m / f_fn a m) * (1 - 64 / 100 * (83 / 100 : ℝ)) :=
        mul_lt_mul_of_pos_right hKf_gt hpos1
      _ ≤ (K_fn a m / f_fn a m) * (1 - (64 / 100 : ℝ) * s * max 1 (c / (77 / 100))) :=
        mul_le_mul_of_nonneg_left hfac hpos_Kf.le
  · push Not at hs83
    have hc_lt : c < 77 / 100 := by nlinarith
    have hmax_eq : max 1 (c / (77 / 100)) = 1 := max_eq_left (by linarith)
    rw [hmax_eq, mul_one]
    have hs_lt1 : s < 1 := by nlinarith
    have hfac : 1 - (64 / 100 : ℝ) < 1 - (64 / 100 : ℝ) * s := by linarith
    have hw_ge : (83 / 100 : ℝ) ^ 2 ≤ w := by simp only [w]; nlinarith
    have hsqrt_ge : Real.sqrt ((1 + 2 * (83 / 100 : ℝ) ^ 2) / 3) ≤
        Real.sqrt ((1 + 2 * w) / 3) :=
      Real.sqrt_le_sqrt (by linarith)
    have hKf_ge : 1 + 2 * Real.sqrt ((1 + 2 * (83 / 100 : ℝ) ^ 2) / 3) ≤ K_fn a m / f_fn a m := by
      linarith
    have hnum : (1 : ℝ) < (1 + 2 * Real.sqrt ((1 + 2 * (83 / 100 : ℝ) ^ 2) / 3)) * (1 - 64 / 100 : ℝ) := by
      have hsq : ((1 / (1 - 64 / 100 : ℝ) - 1) / 2) ^ 2 < (1 + 2 * (83 / 100 : ℝ) ^ 2) / 3 := by
        norm_num
      have hrt : (1 / (1 - 64 / 100 : ℝ) - 1) / 2 <
          Real.sqrt ((1 + 2 * (83 / 100 : ℝ) ^ 2) / 3) := by
        have hpos_r : 0 ≤ (1 / (1 - 64 / 100 : ℝ) - 1) / 2 := by norm_num
        rw [← Real.sqrt_sq hpos_r]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
      linarith
    have hpos1 : (0 : ℝ) < 1 - 64 / 100 := by norm_num
    have hpos_Kf : 0 < K_fn a m / f_fn a m := by
      have : 0 ≤ Real.sqrt ((1 + 2 * (83 / 100 : ℝ) ^ 2) / 3) := Real.sqrt_nonneg _
      linarith
    calc (1 : ℝ) < (1 + 2 * Real.sqrt ((1 + 2 * (83 / 100 : ℝ) ^ 2) / 3)) * (1 - 64 / 100 : ℝ) := hnum
      _ ≤ (K_fn a m / f_fn a m) * (1 - 64 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_right hKf_ge hpos1.le
      _ < (K_fn a m / f_fn a m) * (1 - (64 / 100 : ℝ) * s) :=
        mul_lt_mul_of_pos_left hfac hpos_Kf

/-! ### 定理 (N)：负号侧解析不等式 -/

lemma tan_ge_add_cube_div_three {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < π / 2) :
    x + x ^ 3 / 3 ≤ tan x := by
  let h : ℝ → ℝ := fun t => tan t - (t + t ^ 3 / 3)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt h (tan t ^ 2 - t ^ 2) t := by
    intro t ht
    have hcos_ne : cos t ≠ 0 :=
      (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, ht.1], by linarith [ht.2]⟩).ne'
    have dtan : HasDerivAt tan (1 / cos t ^ 2) t := by
      have ddiv := (hasDerivAt_sin t).div (hasDerivAt_cos t) hcos_ne
      have hfun : sin / cos = tan := by
        ext u; exact (tan_eq_sin_div_cos u).symm
      rw [hfun] at ddiv
      convert ddiv using 1
      have hsc := sin_sq_add_cos_sq t
      field_simp [hcos_ne]
      nlinarith
    have d2 : HasDerivAt (fun u : ℝ => u + u ^ 3 / 3) (1 + t ^ 2) t := by
      have dp : HasDerivAt (fun u : ℝ => u ^ 3 / 3) (t ^ 2) t := by
        convert (hasDerivAt_pow 3 t).div_const 3 using 1
        ring
      exact (hasDerivAt_id t).add dp
    convert dtan.sub d2 using 1
    rw [tan_eq_sin_div_cos]
    have hsc := sin_sq_add_cos_sq t
    field_simp [hcos_ne]
    nlinarith
  have hmono : MonotoneOn h (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Icc 0 x := interior_subset ht
      rw [(hderiv t ht').deriv]
      have hcos_pos : 0 < cos t :=
        cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, ht'.1], by linarith [ht'.2]⟩
      have htan_ge : t ≤ tan t := by
        rw [tan_eq_sin_div_cos, le_div_iff₀ hcos_pos]
        linarith [sin_sub_mul_cos_nonneg ht'.1 (by linarith [ht'.2])]
      nlinarith [ht'.1]
  have h0 : h 0 = 0 := by simp [h]
  have hle := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  rw [h0] at hle
  simp only [h] at hle
  linarith

private lemma Q_ge_sqrt_one_sub {s C q : ℝ} (hs : 0 < s) (hC : 0 < C)
    (hsc : s ^ 2 + C ^ 2 = 1) (hq0 : 0 < q) (hq1 : q < 1) :
    Real.sqrt (1 - q) ≤ Real.sqrt (1 - q ^ 2 * s ^ 4) - q * s * C := by
  have h1q : 0 ≤ 1 - q := by linarith
  have hqsC : 0 ≤ q * s * C := by positivity
  rw [le_sub_iff_add_le]
  have hsq1 : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt h1q
  have hdiff : (1 - q ^ 2 * s ^ 4) - (Real.sqrt (1 - q) + q * s * C) ^ 2 =
      q * (C - Real.sqrt (1 - q) * s) ^ 2 := by
    linear_combination -(1 + q * s ^ 2) * hsq1 - q * (1 + q * s ^ 2) * hsc
  have hsq : (Real.sqrt (1 - q) + q * s * C) ^ 2 ≤ 1 - q ^ 2 * s ^ 4 := by
    have : 0 ≤ q * (C - Real.sqrt (1 - q) * s) ^ 2 := by positivity
    linarith
  have hpos_lhs : 0 ≤ Real.sqrt (1 - q) + q * s * C := by positivity
  rw [← Real.sqrt_sq hpos_lhs]
  exact Real.sqrt_le_sqrt hsq

private lemma m_div_one_add_m4_lt {m : ℝ} (hm : 0 < m) :
    m / (1 + m ^ 4) < 57 / 100 := by
  have h1m4 : 0 < 1 + m ^ 4 := by positivity
  rw [div_lt_iff₀ h1m4]
  have hpoly : (256 / 27 : ℝ) * m ^ 4 ≤ (1 + m ^ 4) ^ 4 := by
    have hid : (1 + m ^ 4) ^ 4 - (256 / 27 : ℝ) * m ^ 4 =
        (3 * m ^ 4 - 1) ^ 2 * (3 * m ^ 8 + 14 * m ^ 4 + 27) / 27 := by ring
    have hnn : 0 ≤ (3 * m ^ 4 - 1) ^ 2 * (3 * m ^ 8 + 14 * m ^ 4 + 27) / 27 := by positivity
    linarith
  have hpow4 : (100 * m) ^ 4 < (57 * (1 + m ^ 4)) ^ 4 := by
    have hcoeff : (100 : ℝ) ^ 4 < 57 ^ 4 * (256 / 27) := by norm_num
    have hm4 : 0 < m ^ 4 := by positivity
    calc (100 * m) ^ 4 = 100 ^ 4 * m ^ 4 := by ring
      _ < (57 ^ 4 * (256 / 27)) * m ^ 4 := mul_lt_mul_of_pos_right hcoeff hm4
      _ = 57 ^ 4 * ((256 / 27) * m ^ 4) := by ring
      _ ≤ 57 ^ 4 * (1 + m ^ 4) ^ 4 := mul_le_mul_of_nonneg_left hpoly (by norm_num)
      _ = (57 * (1 + m ^ 4)) ^ 4 := by ring
  have h2 : (100 * m) ^ 2 < (57 * (1 + m ^ 4)) ^ 2 := by
    nlinarith [sq_nonneg ((100 * m) ^ 2), sq_nonneg ((57 * (1 + m ^ 4)) ^ 2)]
  nlinarith

private lemma neg_msK_identity {m z : ℝ} (hm : 0 < m) (hs : sin z ≠ 0) (hsm : sin m ≠ 0) :
    let g := m * cos (z - m) / sin m
    let p := cos z * g
    m * sin z * K_fn (π - z) m = p * (1 - p) + m ^ 2 * (1 - 3 * p * B_fn m) := by
  intro g p
  simp only [K_fn, f_fn, B_fn, A_fn, p, g]
  have hsin_pi : sin (π - z) = sin z := sin_pi_sub z
  have hcos_pi : cos (π - z) = -cos z := cos_pi_sub z
  have hsin_am : sin (π - z + m) = sin (z - m) := by
    have : π - z + m = π - (z - m) := by ring
    rw [this, sin_pi_sub]
  have hcos_am : cos (π - z + m) = -cos (z - m) := by
    have : π - z + m = π - (z - m) := by ring
    rw [this, cos_pi_sub]
  rw [hsin_pi, hcos_pi, hsin_am, hcos_am]
  have hsc : sin z ^ 2 + cos z ^ 2 = 1 := sin_sq_add_cos_sq z
  have hsin_sub : sin (z - m) = sin z * cos m - cos z * sin m := sin_sub z m
  have hcos_sub : cos (z - m) = cos z * cos m + sin z * sin m := cos_sub z m
  field_simp [hs, hsm, hm.ne']
  rw [hsin_sub, hcos_sub]
  linear_combination m * cos z * (cos z * cos m + sin z * sin m) * cos m * hsc

theorem theorem_N {m z : ℝ} (hm : 0 < m) (hmz : m < z) (hz : z < π / 2) :
    (83 / 100 : ℝ) * ((1 - cos z * (-f_fn (π - z) m)) / sin z) * cos z * (-f_fn (π - z) m) *
      (1 / K_fn (π - z) m + (637 / 1000 : ℝ) /
        (sin z * (Real.sqrt (1 - (637 / 1000 : ℝ) ^ 2 * sin z ^ 4) -
          (637 / 1000 : ℝ) * sin z * cos z))) < 1 := by
  have hz0 : 0 < z := by linarith
  have hm_lt : m < π / 2 := by linarith
  set s := sin z
  set C := cos z
  set q : ℝ := 637 / 1000
  set g := -f_fn (π - z) m
  set H := (1 - C * g) / s
  set K := K_fn (π - z) m
  set Q := Real.sqrt (1 - q ^ 2 * s ^ 4) - q * s * C
  have hs : 0 < s := sin_pos_of_pos_of_lt_pi hz0 (by linarith [pi_pos])
  have hC : 0 < C := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hz⟩
  have hsm : 0 < sin m := sin_pos_of_pos_of_lt_pi hm (by linarith [pi_pos])
  have hcm : 0 < cos m := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hm_lt⟩
  have hsc : s ^ 2 + C ^ 2 = 1 := sin_sq_add_cos_sq z
  have hzm0 : 0 < z - m := by linarith
  have hzm_lt : z - m < π / 2 := by linarith
  have hczm : 0 < cos (z - m) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hzm_lt⟩
  have hszm : 0 < sin (z - m) := sin_pos_of_pos_of_lt_pi hzm0 (by linarith [pi_pos])
  have hg_eq : g = m * cos (z - m) / sin m := by
    simp only [g, f_fn]
    have : π - z + m = π - (z - m) := by ring
    rw [this, cos_pi_sub]
    ring
  have hg_pos : 0 < g := by rw [hg_eq]; positivity
  set p := C * g
  have hp_pos : 0 < p := by positivity
  have hcos_lt : C * cos (z - m) < cos m := by
    have h1 : cos (z - m) = C * cos m + s * sin m := cos_sub z m
    have h2 : cos m - C * cos (z - m) = s * sin (z - m) := by
      rw [h1, sin_sub]; nlinarith [hsc]
    nlinarith
  have hp_lt_A : p < A_fn m := by
    have hmul : m * (C * cos (z - m)) / sin m < m * cos m / sin m :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hcos_lt hm) hsm
    have hpeq : p = m * (C * cos (z - m)) / sin m := by simp only [p, hg_eq]; ring
    have hAeq : A_fn m = m * cos m / sin m := by unfold A_fn; ring
    linarith
  have hA_le1 : A_fn m ≤ 1 := by
    unfold A_fn
    rw [mul_div_assoc', div_le_one hsm]
    linarith [sin_sub_mul_cos_nonneg hm.le hm_lt.le]
  have hp_lt1 : p < 1 := lt_of_lt_of_le hp_lt_A hA_le1
  have hp_ge_Csq : C ^ 2 ≤ p := by
    have hm_ge_sin : sin m ≤ m := (Real.sin_lt hm).le
    have hczm_ge_C : C ≤ cos (z - m) :=
      cos_le_cos_of_nonneg_of_le_pi hzm0.le (by linarith [pi_pos]) (by linarith)
    have hg_ge_C : C ≤ g := by
      rw [hg_eq, le_div_iff₀ hsm]
      nlinarith
    have : C * C ≤ C * g := mul_le_mul_of_nonneg_left hg_ge_C hC.le
    nlinarith
  set J := (1 - p) / s ^ 2
  have hJ_pos : 0 < J := by
    have : 0 < 1 - p := by linarith
    positivity
  have hJ_le1 : J ≤ 1 := by
    simp only [J]
    rw [div_le_one (by positivity)]
    nlinarith [hsc, hp_ge_Csq]
  have hQ_ge : Real.sqrt (1 - q) ≤ Q := Q_ge_sqrt_one_sub hs hC hsc (by norm_num [q]) (by norm_num [q])
  have hQ_pos : 0 < Q := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num [q])) hQ_ge
  have hqQ : q / Q < 106 / 100 := by
    rw [div_lt_iff₀ hQ_pos]
    have hsq : q ^ 2 < ((106 / 100 : ℝ) * Real.sqrt (1 - q)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num [q])]
      norm_num [q]
    have hlt : q < (106 / 100 : ℝ) * Real.sqrt (1 - q) := by
      have hpos_r : 0 ≤ (106 / 100 : ℝ) * Real.sqrt (1 - q) := by positivity
      nlinarith [sq_nonneg (q - (106 / 100 : ℝ) * Real.sqrt (1 - q))]
    have hle : (106 / 100 : ℝ) * Real.sqrt (1 - q) ≤ (106 / 100 : ℝ) * Q :=
      mul_le_mul_of_nonneg_left hQ_ge (by norm_num)
    linarith
  have hmsK : m * s * K = p * (1 - p) + m ^ 2 * (1 - 3 * p * B_fn m) := by
    have hid := neg_msK_identity hm hs.ne' hsm.ne'
    simpa only [p, hg_eq, s, C, K] using hid
  have hB_nonneg : 0 ≤ B_fn m := div_nonneg (by linarith) (sq_nonneg m)
  have h13pB : m ^ 2 / 4 ≤ 1 - 3 * p * B_fn m := by
    have h2 := lemma_6_1_second hm hm_lt
    have h3 : 3 * p * B_fn m ≤ 3 * A_fn m * B_fn m := by
      have := mul_le_mul_of_nonneg_right hp_lt_A.le hB_nonneg
      linarith
    linarith
  have hK_pos : 0 < K := by
    have hpos : 0 < m * s * K := by
      rw [hmsK]
      have h1 : 0 < p * (1 - p) := mul_pos hp_pos (by linarith)
      have h2 : 0 ≤ m ^ 2 * (1 - 3 * p * B_fn m) := mul_nonneg (sq_nonneg m) (by linarith [sq_nonneg m])
      linarith
    have hms : 0 < m * s := mul_pos hm hs
    nlinarith
  set T := H * p / K
  have hT_le_m4 : T ≤ m / (1 + m ^ 4) := by
    have hT_eq : T = m * p * (1 - p) / (p * (1 - p) + m ^ 2 * (1 - 3 * p * B_fn m)) := by
      simp only [T, H]
      rw [← hmsK]
      field_simp [hs.ne', hm.ne', hK_pos.ne']
      simp only [p]
    rw [hT_eq]
    have hden_pos : 0 < p * (1 - p) + m ^ 2 * (1 - 3 * p * B_fn m) := by
      rw [← hmsK]; positivity
    have h1m4 : 0 < 1 + m ^ 4 := by positivity
    rw [div_le_div_iff₀ hden_pos h1m4]
    have hp1p : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    have hstep1 : p * (1 - p) * m ^ 4 ≤ (1 / 4) * m ^ 4 :=
      mul_le_mul_of_nonneg_right hp1p (by positivity)
    have hstep2 : (1 / 4) * m ^ 4 ≤ m ^ 2 * (1 - 3 * p * B_fn m) := by
      have := mul_le_mul_of_nonneg_left h13pB (sq_nonneg m)
      linarith
    have hstep3 : m * (p * (1 - p) * m ^ 4) ≤ m * (m ^ 2 * (1 - 3 * p * B_fn m)) :=
      mul_le_mul_of_nonneg_left (le_trans hstep1 hstep2) hm.le
    linarith
  have hT_lt : T < 57 / 100 := lt_of_le_of_lt hT_le_m4 (m_div_one_add_m4_lt hm)
  have hlhs_eq : (83 / 100 : ℝ) * H * C * g * (1 / K + q / (s * Q)) =
      (83 / 100 : ℝ) * (T + (q / Q) * J * p) := by
    simp only [T, H, J, p]
    field_simp [hs.ne', hK_pos.ne', hQ_pos.ne']
  change (83 / 100 : ℝ) * H * C * g * (1 / K + q / (s * Q)) < 1
  rw [hlhs_eq]
  have hJp_pos : 0 < J * p := mul_pos hJ_pos hp_pos
  have hbound0 : T + (q / Q) * J * p < T + (106 / 100 : ℝ) * J * p := by
    have := mul_lt_mul_of_pos_right hqQ hJp_pos
    linarith
  suffices hmain : T + (106 / 100 : ℝ) * J * p < 100 / 83 by linarith
  have hJ_bound : J ≤ 1 - (2 / 3 : ℝ) * m * (C / s) := by
    have hAB : A_fn m * B_fn m ≤ 1 / 3 := by
      have h2 := lemma_6_1_second hm hm_lt
      have : 0 ≤ m ^ 2 := sq_nonneg m
      linarith
    have hcot_le : C / s ≤ cos m / sin m := by
      rw [div_le_div_iff₀ hs hsm]
      have hsub : sin m * C - cos m * s = -sin (z - m) := by rw [sin_sub]; ring
      linarith
    have hmBcot : m * B_fn m * (C / s) ≤ 1 / 3 := by
      have h1 : m * B_fn m * (C / s) ≤ m * B_fn m * (cos m / sin m) :=
        mul_le_mul_of_nonneg_left hcot_le (mul_nonneg hm.le hB_nonneg)
      have h2 : m * B_fn m * (cos m / sin m) = A_fn m * B_fn m := by unfold A_fn; ring
      linarith
    have hp_exp : p = C ^ 2 * A_fn m + m * s * C := by
      simp only [p, hg_eq, A_fn]
      rw [cos_sub]
      field_simp [hsm.ne']
      ring
    have hJ_id : J = 1 - m * (C / s) * (1 - m * B_fn m * (C / s)) := by
      have hs' : sin z ≠ 0 := hs.ne'
      have hsc' : sin z ^ 2 + cos z ^ 2 = 1 := hsc
      simp only [J]
      rw [hp_exp]
      unfold B_fn
      simp only [s, C]
      field_simp [hs', hm.ne']
      linear_combination -hsc'
    rw [hJ_id]
    have hmc : 0 < m * (C / s) := mul_pos hm (div_pos hC hs)
    have : m * (C / s) * (2 / 3 : ℝ) ≤ m * (C / s) * (1 - m * B_fn m * (C / s)) :=
      mul_le_mul_of_nonneg_left (by linarith) hmc.le
    linarith
  by_cases hcot : (23 / 20 : ℝ) ≤ C / s
  · have htan_le : tan z ≤ 20 / 23 := by
      rw [tan_eq_sin_div_cos, div_le_iff₀ hC]
      rw [le_div_iff₀ hs] at hcot
      linarith
    have hz_lt : z < 3 / 4 := by
      by_contra hge
      push Not at hge
      have h1 : z + z ^ 3 / 3 ≤ tan z := tan_ge_add_cube_div_three hz0.le hz
      have h2 : (3 / 4 : ℝ) ^ 3 ≤ z ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3
      linarith
    have hm_lt34 : m < 3 / 4 := lt_trans hmz hz_lt
    have hT_le_m' : T ≤ m := by
      have h1 : m / (1 + m ^ 4) ≤ m := by
        rw [div_le_iff₀ (by positivity)]
        have : 0 ≤ m ^ 5 := by positivity
        linarith
      exact le_trans hT_le_m4 h1
    have hJ_le' : J ≤ 1 - (2 / 3 : ℝ) * m * (23 / 20) := by
      have : (2 / 3 : ℝ) * m * (23 / 20) ≤ (2 / 3 : ℝ) * m * (C / s) :=
        mul_le_mul_of_nonneg_left hcot (by positivity)
      linarith
    have hJp_le : J * p ≤ J := mul_le_of_le_one_right hJ_pos.le hp_lt1.le
    linarith
  · push Not at hcot
    have hs_inv : 1 / s ^ 2 < 1 + (23 / 20 : ℝ) ^ 2 := by
      have h1 : 1 / s ^ 2 = 1 + (C / s) ^ 2 := by
        field_simp [hs.ne']; linarith [hsc]
      rw [h1]
      have hcs0 : 0 < C / s := div_pos hC hs
      have hsq : (C / s) ^ 2 < (23 / 20 : ℝ) ^ 2 := by
        have := mul_lt_mul'' hcot hcot hcs0.le hcs0.le
        linarith
      linarith
    have hJp_lt : J * p < (1 + (23 / 20 : ℝ) ^ 2) / 4 := by
      have hp1p : p * (1 - p) ≤ 1 / 4 := by
        have : 0 ≤ (p - 1 / 2) ^ 2 := sq_nonneg _
        linarith
      have h1 : J * p = p * (1 - p) * (1 / s ^ 2) := by simp only [J]; ring
      rw [h1]
      have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos (by linarith)
      have h2 : p * (1 - p) * (1 / s ^ 2) < p * (1 - p) * (1 + (23 / 20 : ℝ) ^ 2) :=
        mul_lt_mul_of_pos_left hs_inv hp1p_pos
      have h3 : p * (1 - p) * (1 + (23 / 20 : ℝ) ^ 2) ≤ (1 / 4) * (1 + (23 / 20 : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hp1p (by norm_num)
      linarith
    linarith

end DelaunayLean.Section6
