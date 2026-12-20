import Lean23D
import Lean23B

open DT.Lean17J DT.Path19 DT.Lean23B DT.Lean23D Real Set

/-!
# Lean24C：小角度极限比较定理 `tiny_switch`

在 `Touching b α g h y v` 且 `0 < b ≤ (25 / 10000) * (π / 2)` 的条件下，
记 `d = b - α`。假设两个确切的多项式/数值下界：
1. `-(1 / 10) ≤ P_prof b g y`；
2. `0 ≤ cos (g + d) * (2 * P_prof d g 1 - 1) - cos g * (1 + (1 - v) * P_prof 0 (-g - d) v) + UOut * d - 24 * d ^ 2`。

本模块严格推出 `0 ≤ DT.Lean23D.switchM UOut b α g h y v`。

主要步骤：
1. 导出基础三角不等式 `x - x^3/6 ≤ sin x`（`0 ≤ x`）和 `|cos x - cos y| ≤ |x - y|`；
2. 由 `α + sin α = b - sin b ≤ b^3/6` 导出 `α ≤ (18/100) * d^3`、`sin α / sin b ≤ (15/100) * d^2` 及 `(99/100) * d ≤ sin d`；
3. 结合 `DT.Path19.hasFDerivAt_P_prof`、`DT.Lean23B.P_prof_bounds` 与中值定理，导出 `P_prof` 关于 `a`、`y` 的 Lipschitz 界（常数分别为 `4`、`15`）；
4. 按 `H ≤ 2 * C`、`2 * C < H ≤ 32 * C`、`32 * C < H`（其中 `C = cos g`、`H = cos h = cos (g + d)`）三分法闭合 `tiny_switch`。

零 `sorry`、零 `admit`、零 `native_decide`、零自定义公理。
-/

namespace DT.Lean24C
noncomputable section

/-! ## 1. 基础三角界 -/

/-- 对任意 `0 ≤ x`，有 `1 - x^2 / 2 ≤ cos x`。 -/
theorem one_sub_sq_div_two_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ cos x := by
  have hmono : MonotoneOn (fun t : ℝ => cos t - (1 - t ^ 2 / 2)) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_cos.sub (continuous_const.sub ((continuous_pow 2).div_const 2))).continuousOn
    · exact (differentiable_cos.sub (differentiable_const _ |>.sub
        ((differentiable_pow 2).div_const 2))).differentiableOn
    · intro t ht
      have ht0 : 0 ≤ t := le_of_lt (by simpa only [interior_Ici, mem_Ioi] using ht)
      have hd : HasDerivAt (fun s : ℝ => cos s - (1 - s ^ 2 / 2)) (-sin t + t) t := by
        have h1 := Real.hasDerivAt_cos t
        have h2 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2) (-t) t := by
          have hp := ((hasDerivAt_pow 2 t).div_const 2)
          have hsub := (hasDerivAt_const t (1 : ℝ)).sub hp
          exact hsub.congr_deriv (by ring)
        exact (h1.sub h2).congr_deriv (by ring)
      rw [hd.deriv]
      linarith [Real.sin_le ht0]
  have h0 := hmono (by simp : (0 : ℝ) ∈ Ici 0) hx hx
  simp only [cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_zero] at h0
  linarith

/-- 对任意 `0 ≤ x`，有 `x - x^3 / 6 ≤ sin x`。 -/
theorem sub_cube_div_six_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ sin x := by
  have hmono : MonotoneOn (fun t : ℝ => sin t - (t - t ^ 3 / 6)) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_sin.sub (continuous_id.sub ((continuous_pow 3).div_const 6))).continuousOn
    · exact (differentiable_sin.sub (differentiable_id.sub
        ((differentiable_pow 3).div_const 6))).differentiableOn
    · intro t ht
      have ht0 : 0 ≤ t := le_of_lt (by simpa only [interior_Ici, mem_Ioi] using ht)
      have hd : HasDerivAt (fun s : ℝ => sin s - (s - s ^ 3 / 6))
          (cos t - (1 - t ^ 2 / 2)) t := by
        have h1 := Real.hasDerivAt_sin t
        have h2 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6) (1 - t ^ 2 / 2) t := by
          have hp := ((hasDerivAt_pow 3 t).div_const 6)
          exact ((hasDerivAt_id t).sub hp).congr_deriv (by ring)
        exact h1.sub h2
      rw [hd.deriv]
      linarith [one_sub_sq_div_two_le_cos ht0]
  have h0 := hmono (by simp : (0 : ℝ) ∈ Ici 0) hx hx
  simp only [sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_zero] at h0
  linarith

/-- 余弦的 1-Lipschitz 界：`|cos x - cos y| ≤ |x - y|`。 -/
theorem abs_cos_sub_cos_le (x y : ℝ) : |cos x - cos y| ≤ |x - y| := by
  rw [cos_sub_cos]
  have h := mul_le_mul (abs_sin_le_one ((x + y) / 2))
    (abs_sin_le_abs (x := (x - y) / 2)) (abs_nonneg _) (by norm_num)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-! ## 2. 小角度参数 `α`、`d = b - α`、`r = sin α / sin b` 的精确界 -/

/-- 在 `Touching b α g h y v` 且 `b ≤ (25 / 10000) * (π / 2)` 下，
`d = b - α`、`r = sin α / sin b` 满足 `d < 4/1000`、`α ≤ (18/100) * d^3`、
`r ≤ (15/100) * d^2` 以及 `(99/100) * d ≤ sin d`。 -/
theorem tiny_alpha_r_bounds {b α g h y v : ℝ}
    (ht : Touching b α g h y v)
    (hb_hi : b ≤ (25 / 10000 : ℝ) * (π / 2)) :
    let d := b - α
    let r := sin α / sin b
    0 < d ∧ d < 4 / 1000 ∧
      α ≤ (18 / 100 : ℝ) * d ^ 3 ∧
      r ≤ (15 / 100 : ℝ) * d ^ 2 ∧
      (99 / 100 : ℝ) * d ≤ sin d := by
  dsimp only
  have hb0 : 0 < b := ht.left.1
  have hα0 : 0 < α := ht.right.1
  have hαb : α < b := ht.lt
  have hd0 : 0 < b - α := sub_pos.mpr hαb
  have hpi_hi : π < (3.1416 : ℝ) := Real.pi_lt_d4
  have hb_lt : b < 4 / 1000 := by linarith
  have hd_lt : b - α < 4 / 1000 := by linarith
  have hsinb_lo : b - b ^ 3 / 6 ≤ sin b := sub_cube_div_six_le_sin hb0.le
  have hsinα_lo : α - α ^ 3 / 6 ≤ sin α := sub_cube_div_six_le_sin hα0.le
  have hsinα_hi : sin α ≤ α := Real.sin_le hα0.le
  have hα_root : α + sin α ≤ b ^ 3 / 6 := by linarith [ht.root, hsinb_lo]
  have hα_lhs : (19 / 10 : ℝ) * α ≤ α + sin α := by
    have hsq : α ^ 2 ≤ (4 / 1000 : ℝ) ^ 2 := by nlinarith
    have : (1 / 10 : ℝ) * α ≥ α ^ 3 / 6 := by nlinarith
    linarith
  have hα_b3 : α ≤ b ^ 3 / (114 / 10 : ℝ) := by linarith
  have hα_small : α ≤ (1 / 100 : ℝ) * b := by
    have hb2 : b ^ 2 ≤ (4 / 1000 : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hb_le_d : b ≤ (102 / 100 : ℝ) * (b - α) := by linarith
  have hb3_le_d3 : b ^ 3 ≤ (107 / 100 : ℝ) * (b - α) ^ 3 := by
    have hpow : b ^ 3 ≤ ((102 / 100 : ℝ) * (b - α)) ^ 3 :=
      pow_le_pow_left₀ hb0.le hb_le_d 3
    have hcoef : ((102 / 100 : ℝ) ^ 3) ≤ 107 / 100 := by norm_num
    nlinarith [pow_nonneg hd0.le 3]
  have hα_d3 : α ≤ (18 / 100 : ℝ) * (b - α) ^ 3 := by
    nlinarith [pow_nonneg hd0.le 3]
  have hsinb_ge : (99 / 100 : ℝ) * (b - α) ≤ sin b := by
    have hb2 : b ^ 2 ≤ (4 / 1000 : ℝ) ^ 2 := by nlinarith
    have : (99 / 100 : ℝ) * b ≤ sin b := by nlinarith
    nlinarith
  have hr_le : sin α / sin b ≤ (15 / 100 : ℝ) * (b - α) ^ 2 := by
    rw [div_le_iff₀ ht.sin_left_pos]
    have h1 : sin α ≤ (10 / 100 : ℝ) * (b - α) ^ 3 := by
      nlinarith [pow_nonneg hd0.le 3]
    have h2 : (15 / 100 : ℝ) * (b - α) ^ 2 * ((99 / 100 : ℝ) * (b - α)) ≤
        (15 / 100 : ℝ) * (b - α) ^ 2 * sin b :=
      mul_le_mul_of_nonneg_left hsinb_ge (by positivity)
    nlinarith [pow_nonneg hd0.le 3]
  have hsind_ge : (99 / 100 : ℝ) * (b - α) ≤ sin (b - α) := by
    have hs := sub_cube_div_six_le_sin hd0.le
    have hsq : (b - α) ^ 2 ≤ (4 / 1000 : ℝ) ^ 2 := by nlinarith
    nlinarith
  exact ⟨hd0, hd_lt, hα_d3, hr_le, hsind_ge⟩

/-! ## 3. `P_prof` 沿 `a` 与 `y` 方向的中值定理 Lipschitz 界 -/

private lemma hasDerivAt_P_prof_comp
    (f : ℝ → ℝ × ℝ × ℝ) (x da dg dy : ℝ)
    (hf : HasDerivAt f (da, dg, dy) x) :
    HasDerivAt (fun r => P_prof (f r).1 (f r).2.1 (f r).2.2)
      (P_prof_a (f x).1 (f x).2.1 (f x).2.2 * da +
       P_prof_g (f x).1 (f x).2.1 (f x).2.2 * dg +
       P_prof_y (f x).1 (f x).2.1 (f x).2.2 * dy) x := by
  have h := (hasFDerivAt_P_prof (f x).1 (f x).2.1 (f x).2.2).comp_hasDerivAt x hf
  simpa only [Function.comp_def, gradL_apply] using h

private lemma hasDerivAt_P_prof_left (a g y : ℝ) :
    HasDerivAt (fun u : ℝ => P_prof u g y) (P_prof_a a g y) a := by
  have hf : HasDerivAt (fun u : ℝ => (u, g, y)) (1, 0, 0) a :=
    (hasDerivAt_id' a).prodMk ((hasDerivAt_const a g).prodMk (hasDerivAt_const a y))
  exact (hasDerivAt_P_prof_comp (fun u => (u, g, y)) a 1 0 0 hf).congr_deriv (by ring)

private lemma hasDerivAt_P_prof_right (a g y : ℝ) :
    HasDerivAt (fun t : ℝ => P_prof a g t) (P_prof_y a g y) y := by
  have hf : HasDerivAt (fun t : ℝ => (a, g, t)) (0, 0, 1) y :=
    (hasDerivAt_const y a).prodMk ((hasDerivAt_const y g).prodMk (hasDerivAt_id' y))
  exact (hasDerivAt_P_prof_comp (fun t => (a, g, t)) y 0 0 1 hf).congr_deriv (by ring)

/-- `P_prof` 沿第一个自变量 `a ∈ [0, π/2]` 满足 4-Lipschitz 界。 -/
theorem abs_P_prof_sub_a_le {a1 a2 g y : ℝ}
    (ha1 : a1 ∈ Icc (0 : ℝ) (π / 2)) (ha2 : a2 ∈ Icc (0 : ℝ) (π / 2))
    (hle : a1 ≤ a2)
    (hg : g ∈ Icc (-(π / 2)) (π / 2)) (hy : y ∈ Icc (-1 : ℝ) 1) :
    |P_prof a2 g y - P_prof a1 g y| ≤ 4 * (a2 - a1) := by
  rcases hle.eq_or_lt with rfl | hlt
  · simp
  · have hcont : ContinuousOn (fun u => P_prof u g y) (Icc a1 a2) :=
      fun u _ => (hasDerivAt_P_prof_left u g y).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ (fun u => P_prof u g y) (Ioo a1 a2) :=
      fun u _ => (hasDerivAt_P_prof_left u g y).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun u => P_prof u g y) hlt hcont hdiff
    have hc_mem : c ∈ Icc (0 : ℝ) (π / 2) := ⟨ha1.1.trans hc.1.le, hc.2.le.trans ha2.2⟩
    have hderiv : deriv (fun u => P_prof u g y) c = P_prof_a c g y :=
      (hasDerivAt_P_prof_left c g y).deriv
    rw [hderiv] at hslope
    have hsub_pos : 0 < a2 - a1 := sub_pos.mpr hlt
    have heq : P_prof a2 g y - P_prof a1 g y = P_prof_a c g y * (a2 - a1) := by
      have := (eq_div_iff hsub_pos.ne').mp hslope
      linarith
    rw [heq, abs_mul, abs_of_pos hsub_pos]
    exact mul_le_mul_of_nonneg_right (abs_P_prof_a_le_four hc_mem hg hy) hsub_pos.le

/-- `P_prof` 沿第三个自变量 `y ∈ [-1, 1]` 满足 15-Lipschitz 界。 -/
theorem abs_P_prof_sub_y_le {a g y1 y2 : ℝ}
    (ha : a ∈ Icc (0 : ℝ) (π / 2)) (hg : g ∈ Icc (-(π / 2)) (π / 2))
    (hy1 : y1 ∈ Icc (-1 : ℝ) 1) (hy2 : y2 ∈ Icc (-1 : ℝ) 1)
    (hle : y1 ≤ y2) :
    |P_prof a g y2 - P_prof a g y1| ≤ 15 * (y2 - y1) := by
  rcases hle.eq_or_lt with rfl | hlt
  · simp
  · have hcont : ContinuousOn (fun t => P_prof a g t) (Icc y1 y2) :=
      fun t _ => (hasDerivAt_P_prof_right a g t).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ (fun t => P_prof a g t) (Ioo y1 y2) :=
      fun t _ => (hasDerivAt_P_prof_right a g t).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun t => P_prof a g t) hlt hcont hdiff
    have hc_mem : c ∈ Icc (-1 : ℝ) 1 := ⟨hy1.1.trans hc.1.le, hc.2.le.trans hy2.2⟩
    have hderiv : deriv (fun t => P_prof a g t) c = P_prof_y a g c :=
      (hasDerivAt_P_prof_right a g c).deriv
    rw [hderiv] at hslope
    have hsub_pos : 0 < y2 - y1 := sub_pos.mpr hlt
    have heq : P_prof a g y2 - P_prof a g y1 = P_prof_y a g c * (y2 - y1) := by
      have := (eq_div_iff hsub_pos.ne').mp hslope
      linarith
    rw [heq, abs_mul, abs_of_pos hsub_pos]
    exact mul_le_mul_of_nonneg_right (abs_P_prof_y_le_fifteen ha hg hc_mem) hsub_pos.le

/-! ## 4. 小角度极限比较主定理 `tiny_switch` -/

/-- 小角度极限比较定理：由 `Touching`、`b ≤ (25/10000) * (π/2)` 及两个确切下界假设
严格推出 `0 ≤ DT.Lean23D.switchM UOut b α g h y v`。 -/
theorem tiny_switch {b α g h y v : ℝ}
    (ht : Touching b α g h y v)
    (hb_hi : b ≤ (25 / 10000 : ℝ) * (π / 2))
    (hP_lo : -(1 / 10 : ℝ) ≤ P_prof b g y)
    (hM0 : 0 ≤ cos (g + (b - α)) * (2 * P_prof (b - α) g 1 - 1) -
      cos g * (1 + (1 - v) * P_prof 0 (-g - (b - α)) v) +
      UOut * (b - α) - 24 * (b - α) ^ 2) :
    0 ≤ switchM UOut b α g h y v := by
  set d := b - α
  set r := sin α / sin b
  set C := cos g
  set H := cos h
  have hh_eq : h = -g - d := ht.angle
  have hH_eq : H = cos (g + d) := by
    change cos h = cos (g + d)
    rw [hh_eq, show -g - d = -(g + d) by ring, cos_neg]
  have hC_pos : 0 < C := ht.cos_left_pos
  have hH_pos : 0 < H := ht.cos_right_pos
  have hC_le_one : C ≤ 1 := Real.cos_le_one g
  have hH_le_one : H ≤ 1 := Real.cos_le_one h
  have hr_pos : 0 < r := ht.ratio_pos
  have hheight : C * (1 - y) = r * H * (1 + v) :=
    touching_height_ratio ht (div_mul_cancel₀ (sin α) ht.sin_left_pos.ne') rfl rfl
  have hy_abs : |y| < 1 := ht.left.2.2.2.2
  have hv_abs : |v| < 1 := ht.right.2.2.2.2
  have hy_lo : -1 < y := (abs_lt.mp hy_abs).1
  have hy_hi : y < 1 := (abs_lt.mp hy_abs).2
  have hv_lo : -1 < v := (abs_lt.mp hv_abs).1
  have hv_hi : v < 1 := (abs_lt.mp hv_abs).2
  have h1y_pos : 0 < 1 - y := by linarith
  have h1py_pos : 0 < 1 + y := by linarith
  have h1py_lt : 1 + y < 2 := by linarith
  have h1v_pos : 0 < 1 - v := by linarith
  have h1v_lt : 1 - v < 2 := by linarith
  have h1pv_pos : 0 < 1 + v := by linarith
  have h1pv_lt : 1 + v < 2 := by linarith
  have hpi_hi : π < (3.1416 : ℝ) := Real.pi_lt_d4
  have hb_le_halfPi : b ≤ π / 2 := by linarith [Real.pi_pos]
  have hα_mem : α ∈ Icc (0 : ℝ) (π / 2) := ⟨ht.right.1.le, ht.lt.le.trans hb_le_halfPi⟩
  have hb_mem : b ∈ Icc (0 : ℝ) (π / 2) := ⟨ht.left.1.le, hb_le_halfPi⟩
  have hd_mem : d ∈ Icc (0 : ℝ) (π / 2) := ⟨by linarith [ht.lt], by linarith [ht.right.1, hb_le_halfPi]⟩
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) (π / 2) := ⟨le_rfl, by linarith [Real.pi_pos]⟩
  have hg_mem : g ∈ Icc (-(π / 2)) (π / 2) := ⟨ht.left.2.2.1.le, ht.left.2.2.2.1.le⟩
  have hh_mem : h ∈ Icc (-(π / 2)) (π / 2) := ⟨ht.right.2.2.1.le, ht.right.2.2.2.1.le⟩
  have hy_mem : y ∈ Icc (-1 : ℝ) 1 := ⟨hy_lo.le, hy_hi.le⟩
  have hv_mem : v ∈ Icc (-1 : ℝ) 1 := ⟨hv_lo.le, hv_hi.le⟩
  have h1_mem : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  obtain ⟨hd0, hd_lt, hα_d3, hr_le, hsind_ge⟩ := tiny_alpha_r_bounds ht hb_hi
  have hH_sub_C : H - C ≤ d := by
    rw [hH_eq]
    have h := (abs_le.mp (abs_cos_sub_cos_le (g + d) g)).2
    rw [show g + d - g = d by ring, abs_of_pos hd0] at h
    exact h
  have hU_lo : (159 / 100 : ℝ) ≤ UOut := by unfold UOut; norm_num
  have hU_hi : UOut ≤ 2 := by unfold UOut; norm_num
  have hU_nn : 0 ≤ UOut := by linarith only [hU_lo]
  unfold switchM
  change 0 ≤ H * ((1 + y) * P_prof b g y - 1) - C * ((1 - v) * P_prof α h v + 1) + UOut * sin d
  by_cases hH32 : 32 * C < H
  · -- 情形 3：H > 32 * C，直接由 (i) 与 |P_prof α h v| ≤ 2 闭合
    have hPα_le : P_prof α h v ≤ 2 := (abs_le.mp (abs_P_prof_le_two hα_mem hh_mem hv_mem)).2
    have hprod1 : -(2 / 10 : ℝ) ≤ (1 + y) * P_prof b g y := by
      calc
        -(2 / 10 : ℝ) = 2 * (-(1 / 10 : ℝ)) := by norm_num
        _ ≤ (1 + y) * (-(1 / 10 : ℝ)) := by linarith only [h1py_lt]
        _ ≤ (1 + y) * P_prof b g y := mul_le_mul_of_nonneg_left hP_lo h1py_pos.le
    have ht1 : -(12 / 10 : ℝ) * H ≤ H * ((1 + y) * P_prof b g y - 1) := by
      have := mul_le_mul_of_nonneg_left (show -(12 / 10 : ℝ) ≤ (1 + y) * P_prof b g y - 1 by
        linarith only [hprod1]) hH_pos.le
      linarith only [this]
    have hprod2 : (1 - v) * P_prof α h v ≤ 4 := by
      calc
        (1 - v) * P_prof α h v ≤ (1 - v) * 2 := mul_le_mul_of_nonneg_left hPα_le h1v_pos.le
        _ ≤ 4 := by linarith only [h1v_lt]
    have ht2 : -(5 : ℝ) * C ≤ -C * ((1 - v) * P_prof α h v + 1) := by
      have := mul_le_mul_of_nonneg_left (show (1 - v) * P_prof α h v + 1 ≤ 5 by
        linarith only [hprod2]) hC_pos.le
      linarith only [this]
    have ht3 : (159 / 100 : ℝ) * ((99 / 100 : ℝ) * d) ≤ UOut * sin d :=
      mul_le_mul hU_lo hsind_ge (by linarith only [hd0]) hU_nn
    have hHC : (12 / 10 : ℝ) * H + 5 * C ≤ (14 / 10 : ℝ) * d := by
      linarith only [hH32, hH_sub_C]
    linarith only [ht1, ht2, ht3, hHC, hd0]
  · -- 情形 1 与 情形 2：H ≤ 32 * C，通过 M0 与 Lipschitz 误差闭合
    push Not at hH32
    have hM0' : 0 ≤ H * (2 * P_prof d g 1 - 1) - C * ((1 - v) * P_prof 0 h v + 1) +
        UOut * d - 24 * d ^ 2 := by
      rw [hH_eq, hh_eq]
      linarith only [hM0]
    -- 右侧 P_prof α h v → P_prof 0 h v 误差 ≤ 8 * α
    have herr_right : C * (1 - v) * (P_prof α h v - P_prof 0 h v) ≤ 8 * α := by
      have hlip := (abs_le.mp (abs_P_prof_sub_a_le h0_mem hα_mem ht.right.1.le hh_mem hv_mem)).2
      rw [sub_zero] at hlip
      have hC1v : C * (1 - v) ≤ 2 := by
        have := mul_le_mul_of_nonneg_right hC_le_one h1v_pos.le
        linarith only [this, h1v_lt]
      have hC1v_nn : 0 ≤ C * (1 - v) := mul_nonneg hC_pos.le h1v_pos.le
      calc
        C * (1 - v) * (P_prof α h v - P_prof 0 h v)
            ≤ C * (1 - v) * (4 * α) := mul_le_mul_of_nonneg_left hlip hC1v_nn
        _ ≤ 2 * (4 * α) := mul_le_mul_of_nonneg_right hC1v (by linarith only [ht.right.1])
        _ = 8 * α := by ring
    -- 左侧 P_prof b g y → P_prof d g y 误差 ≤ 8 * α
    have herr_left_a : -(8 * α) ≤ H * (1 + y) * (P_prof b g y - P_prof d g y) := by
      have hlip := (abs_le.mp (abs_P_prof_sub_a_le hd_mem hb_mem (by linarith only [ht.right.1])
        hg_mem hy_mem)).1
      rw [show b - d = α by dsimp only [d]; ring] at hlip
      have hH1y : H * (1 + y) ≤ 2 := by
        have := mul_le_mul_of_nonneg_right hH_le_one h1py_pos.le
        linarith only [this, h1py_lt]
      have hH1y_nn : 0 ≤ H * (1 + y) := mul_nonneg hH_pos.le h1py_pos.le
      have h1 : H * (1 + y) * (-(4 * α)) ≤ H * (1 + y) * (P_prof b g y - P_prof d g y) :=
        mul_le_mul_of_nonneg_left hlip hH1y_nn
      have h2 : -(8 * α) ≤ H * (1 + y) * (-(4 * α)) := by
        have := mul_le_mul_of_nonneg_right hH1y (show 0 ≤ 4 * α by linarith only [ht.right.1])
        linarith only [this]
      linarith only [h1, h2]
    -- 左侧 (1+y) P_prof d g y → 2 P_prof d g 1 误差 ≤ 32 * H * (1 - y)
    have herr_left_y : -(32 * H * (1 - y)) ≤
        H * ((1 + y) * P_prof d g y - 2 * P_prof d g 1) := by
      have hlip := (abs_le.mp (abs_P_prof_sub_y_le hd_mem hg_mem hy_mem h1_mem hy_hi.le)).2
      have hPd1 := (abs_le.mp (abs_P_prof_le_two hd_mem hg_mem h1_mem)).2
      have h1 : -(30 * (1 - y)) ≤ (1 + y) * (P_prof d g y - P_prof d g 1) := by
        have ha : (1 + y) * (-(15 * (1 - y))) ≤ (1 + y) * (P_prof d g y - P_prof d g 1) :=
          mul_le_mul_of_nonneg_left (by linarith only [hlip]) h1py_pos.le
        have hb : -(30 * (1 - y)) ≤ (1 + y) * (-(15 * (1 - y))) := by
          have := mul_le_mul_of_nonneg_right h1py_lt.le (show 0 ≤ 15 * (1 - y) by linarith only [h1y_pos])
          linarith only [this]
        linarith only [ha, hb]
      have h2 : (1 - y) * P_prof d g 1 ≤ 2 * (1 - y) := by
        have := mul_le_mul_of_nonneg_left hPd1 h1y_pos.le
        linarith only [this]
      have hcomb : -(32 * (1 - y)) ≤ (1 + y) * P_prof d g y - 2 * P_prof d g 1 := by
        linarith only [h1, h2]
      have := mul_le_mul_of_nonneg_left hcomb hH_pos.le
      linarith only [this]
    -- UOut * (d - sin d) ≤ d^3 / 3
    have herr_sin : UOut * (d - sin d) ≤ d ^ 3 / 3 := by
      have hds : d - sin d ≤ d ^ 3 / 6 := by linarith only [sub_cube_div_six_le_sin hd0.le]
      have hds_nn : 0 ≤ d - sin d := sub_nonneg.mpr (Real.sin_le hd0.le)
      calc
        UOut * (d - sin d) ≤ 2 * (d - sin d) := mul_le_mul_of_nonneg_right hU_hi hds_nn
        _ ≤ 2 * (d ^ 3 / 6) := by linarith only [hds]
        _ = d ^ 3 / 3 := by ring
    -- 统一界 32 * H * (1 - y) ≤ 128 * r
    have h32_le : 32 * H * (1 - y) ≤ 128 * r := by
      have hkey : C * (32 * H * (1 - y)) = 32 * r * H ^ 2 * (1 + v) := by
        calc
          C * (32 * H * (1 - y)) = 32 * H * (C * (1 - y)) := by ring
          _ = 32 * H * (r * H * (1 + v)) := by rw [hheight]
          _ = 32 * r * H ^ 2 * (1 + v) := by ring
      have hH2_le : H ^ 2 ≤ 2 * C := by
        by_cases hH2 : H ≤ 2 * C
        · -- 情形 1：H ≤ 2 * C
          have := mul_le_mul hH2 hH_le_one hH_pos.le (by linarith only [hC_pos])
          linarith only [this]
        · -- 情形 2：2 * C < H ≤ 32 * C，此时 H ≤ 2 * d < 0.008
          push Not at hH2
          have hH_2d : H ≤ 2 * d := by linarith only [hH2, hH_sub_C]
          have hH_small : H ≤ 8 / 1000 := by linarith only [hH_2d, hd_lt]
          have := mul_le_mul hH32 hH_small hH_pos.le (by linarith only [hC_pos])
          linarith only [this, hC_pos]
      have hmul : C * (32 * H * (1 - y)) ≤ C * (128 * r) := by
        rw [hkey]
        have h1 : 32 * r * H ^ 2 * (1 + v) ≤ 32 * r * (2 * C) * (1 + v) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hH2_le (by linarith only [hr_pos]))
            h1pv_pos.le
        have h2 : 32 * r * (2 * C) * (1 + v) ≤ 32 * r * (2 * C) * 2 :=
          mul_le_mul_of_nonneg_left h1pv_lt.le (mul_nonneg (by linarith only [hr_pos]) (by linarith only [hC_pos]))
        linarith only [h1, h2]
      exact le_of_mul_le_mul_left hmul hC_pos
    have h128r : 128 * r ≤ (192 / 10 : ℝ) * d ^ 2 := by linarith only [hr_le]
    have hd3_le_d2 : d ^ 3 ≤ d ^ 2 := by
      have := mul_le_mul_of_nonneg_right (show d ≤ 1 by linarith only [hd_lt]) (sq_nonneg d)
      linarith only [this]
    have htiny : 16 * α + d ^ 3 / 3 ≤ (48 / 10 : ℝ) * d ^ 2 := by
      linarith only [hα_d3, hd3_le_d2, sq_nonneg d]
    have hdiff_id :
        (H * ((1 + y) * P_prof b g y - 1) - C * ((1 - v) * P_prof α h v + 1) + UOut * sin d) -
          (H * (2 * P_prof d g 1 - 1) - C * ((1 - v) * P_prof 0 h v + 1) + UOut * d - 24 * d ^ 2) =
        H * (1 + y) * (P_prof b g y - P_prof d g y) +
          H * ((1 + y) * P_prof d g y - 2 * P_prof d g 1) -
          C * (1 - v) * (P_prof α h v - P_prof 0 h v) -
          UOut * (d - sin d) + 24 * d ^ 2 := by ring
    linarith only [hM0', herr_right, herr_left_a, herr_left_y, herr_sin, h32_le, h128r, htiny, hdiff_id]

#print axioms one_sub_sq_div_two_le_cos
#print axioms sub_cube_div_six_le_sin
#print axioms abs_cos_sub_cos_le
#print axioms tiny_alpha_r_bounds
#print axioms abs_P_prof_sub_a_le
#print axioms abs_P_prof_sub_y_le
#print axioms tiny_switch

end
end DT.Lean24C
