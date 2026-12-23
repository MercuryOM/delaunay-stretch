import DelaunayLean.Section6
import DelaunayLean.ExactUpper
import Curvature

/-!
# Lean13J 上界独立红队形式化补证与反例模块 (`DT.UpperRedTeam`)

本模块针对 `Delaunay-v1/paper/Delaunay.tex`（第 3–5 节与第 10 节）及现有 Lean 代码
（`Lean05/Lean/*`, `analytic/DelaunayLean/*`, `Audit03/Curvature.lean`）的上界证明链，
在独立命名空间 `DT.UpperRedTeam` 下完成四项红队核验与形式化补证：

1. **明确反例（戳破两处论文论证缺陷/缺前提）**：
   - `counterexample_paper_L185_axial_claim`：反驳 `Delaunay.tex` L185 的理由
     *"The other signed distance is positive by the axial crossing and $d < 0$"*——
     仅由门严格穿轴且 $d = X_1 + X_2 - D < 0$ 推不出 $X_1 < 0 \implies X_2 \ge 0$；
   - `counterexample_radius_bound_without_center_box`：反驳脱离全局链坐标盒假设的
     半径界，证明零轨接触盘当 $h \ne k, m \to 0^+$ 时 $M$ 与 $H_0$ 均一致有界而 $r \to \infty$。

2. **第 4.2 节异号接触排除的完整端到端闭环（修复 L185 并打通 `Section6` → `Audit.both`）**：
   - `m_lt_pi_div_two_of_balance`：由接触盘平衡标签界 $m \le \sin a + \sin(a + m)$ 证 $m < \pi/2$ 与 $|f| < \pi/2$；
   - `msK_identity_all`：全域精确恒等式 $m \sin a \cdot K(a, m) = p(1 - p) + m^2(1 - 3p B(m))$；
   - `H_fn_pos_all` 与 `K_fn_pos_all`：在全范围 $0 < a, 0 < m < \pi/2, a + m < \pi$ 证 $H > 0, K > 0$
     （重点补齐此前 `Section6.lean` 完全遗漏的 $a \le \pi/2 \le a + m$ 区间！）；
   - `opposite_contact_not_both_neg_X`：借由 $X_i < 0 \implies W_i > 1/\rho$ 与 $W_1 + W_2 = 2/\rho$ 严格修复 L185；
   - `opposite_contacts_second_variation_neg`：从第 4.2 节几何/驻点前提端到端导出 `Audit.both` 全部假设，证毕 $D'' < 0$。

3. **第 3.2 节紧致性命脉——半径先验界与轴向截面单调性**：
   - `radius_bound_peak` / `radius_bound_any`：显式列出全部几何前提并证毕 $2p \le 2D + 4H_0 + M_0$ 与 $2r \le 4D + 6H_0 + M_0$；
   - `axial_sections_monotone`：由相邻圆幂差在轴上的斜率符号证毕 $L_1 < L_2$ 与 $R_1 < R_2$。

4. **第 5 节势函数主引理与缺失分析补块**：
   - `same_sign_interpolation_domain`：填补论文 L227 省略，证毕沿固定相位 $\theta$ 与固定 $Z$ 插值时
     全程保持 $|g(t)| < \pi/2$（分母 $\cos g > 0$ 永不爆破）与 $|y(t)| < 1$；
   - `potential_telescope_upper_bound`：形式化第 5 节 L229–238 望远镜主引理 $\sum M_i \le U D$；
   - `small_angle_switch_contact_pos`：形式化 L488–492 绕开数值盒搜索的 $0 < b \le 0.02$ 小角换号解析界。
-/

namespace DT.UpperRedTeam

open Real
open DelaunayLean.Section6
open DelaunayLean.ExactUpper

/-! ## 第一部分：明确反例（论文 L185 错误理由 & L110 缺全局前提） -/

/-- 反例 1（反驳 `Delaunay.tex` 第 4.2 节 L185 的理由）：
    存在满足 `D > 0`、`X₁ + X₂ = D + d`、`d < 0`、门严格跨轴（`α₁ > 0, α₂ > 0`）
    且穿轴交点 `Cₓ = (α₁(D - X₂) + α₂ X₁)/(α₁ + α₂)` 严格落在 `(0, D)` 内的构型，
    其 `X₁ < 0` **同时** `X₂ < 0`。
    因此“穿轴交点在 `(0, D)` 内且 `d < 0`”**不能**推出另一侧符号距离非负。 -/
theorem counterexample_paper_L185_axial_claim :
    ∃ (D X₁ X₂ α₁ α₂ d : ℝ),
      0 < D ∧ 0 < α₁ ∧ 0 < α₂ ∧
      X₁ + X₂ = D + d ∧ d < 0 ∧
      0 < (α₁ * (D - X₂) + α₂ * X₁) / (α₁ + α₂) ∧
      (α₁ * (D - X₂) + α₂ * X₁) / (α₁ + α₂) < D ∧
      X₁ < 0 ∧ X₂ < 0 := by
  refine ⟨1, -1, -1, 1, 1, -3, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- 反例 2（反驳脱离全局链圆心盒假设的半径界 `Delaunay.tex` L110）：
    对零上轨接触盘 `h = 2, k = 1`（半门长一致有界 `H₀ = 2`），
    任意给定上界 `R > 0`，存在合法张角 `m ∈ (0, π/2)` 使得平均轨长
    `M = (m / sin m) * √((h - k)² + 4hk sin²(m/2)) ≤ 6` 一致有界，
    但圆盘半径 `r = √((h - k)² + 4hk sin²(m/2)) / sin m > R`。 -/
theorem counterexample_radius_bound_without_center_box (R : ℝ) (hR : 0 < R) :
    ∃ m : ℝ, 0 < m ∧ m < π / 2 ∧
      let h : ℝ := 2
      let k : ℝ := 1
      let chord := Real.sqrt ((h - k) ^ 2 + 4 * h * k * sin (m / 2) ^ 2)
      let r := chord / sin m
      let M := m * r
      M ≤ 6 ∧ R < r := by
  let m : ℝ := min (1 / (2 * R)) 1
  have hm_pos : 0 < m := lt_min (by positivity) (by norm_num)
  have hm_le1 : m ≤ 1 := min_le_right _ _
  have hm_lt_pi2 : m < π / 2 := by linarith [Real.pi_gt_three]
  have hsin_pos : 0 < sin m := sin_pos_of_pos_of_lt_pi hm_pos (by linarith [Real.pi_pos])
  have hsin_lt_m : sin m < m := Real.sin_lt hm_pos
  have hsin_ge : 2 / π * m ≤ sin m := Real.mul_le_sin hm_pos.le hm_lt_pi2.le
  refine ⟨m, hm_pos, hm_lt_pi2, ?_, ?_⟩
  · -- 证明 M ≤ 6
    have hsin_half_le1 : sin (m / 2) ^ 2 ≤ 1 := by
      have := Real.sin_sq_add_cos_sq (m / 2)
      nlinarith [sq_nonneg (cos (m / 2))]
    have hrad_le : (2 - 1 : ℝ) ^ 2 + 4 * 2 * 1 * sin (m / 2) ^ 2 ≤ 9 := by nlinarith
    have hch_le : Real.sqrt ((2 - 1 : ℝ) ^ 2 + 4 * 2 * 1 * sin (m / 2) ^ 2) ≤ 3 := by
      calc Real.sqrt ((2 - 1 : ℝ) ^ 2 + 4 * 2 * 1 * sin (m / 2) ^ 2)
          ≤ Real.sqrt (3 ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = 3 := Real.sqrt_sq (by norm_num)
    have hm_div_sin : m / sin m ≤ π / 2 := by
      rw [div_le_iff₀ hsin_pos]
      have hpi : 0 < π := Real.pi_pos
      have h1 : 2 * m ≤ π * sin m := by
        have := mul_le_mul_of_nonneg_left hsin_ge hpi.le
        have heq : π * (2 / π * m) = 2 * m := by field_simp [hpi.ne']
        linarith
      linarith
    have hch_nn : 0 ≤ Real.sqrt ((2 - 1 : ℝ) ^ 2 + 4 * 2 * 1 * sin (m / 2) ^ 2) :=
      Real.sqrt_nonneg _
    have hpi_le4 : π / 2 ≤ 2 := by linarith [Real.pi_lt_four]
    have h1 : m * (Real.sqrt ((2 - 1 : ℝ) ^ 2 + 4 * 2 * 1 * sin (m / 2) ^ 2) / sin m) =
        (m / sin m) * Real.sqrt ((2 - 1 : ℝ) ^ 2 + 4 * 2 * 1 * sin (m / 2) ^ 2) := by ring
    rw [h1]
    nlinarith
  · -- 证明 R < r
    have hch_ge1 : 1 ≤ Real.sqrt ((2 - 1 : ℝ) ^ 2 + 4 * 2 * 1 * sin (m / 2) ^ 2) := by
      have : (1 : ℝ) ^ 2 ≤ (2 - 1 : ℝ) ^ 2 + 4 * 2 * 1 * sin (m / 2) ^ 2 := by
        nlinarith [sq_nonneg (sin (m / 2))]
      calc (1 : ℝ) = Real.sqrt (1 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt ((2 - 1 : ℝ) ^ 2 + 4 * 2 * 1 * sin (m / 2) ^ 2) :=
          Real.sqrt_le_sqrt this
    have hm_le_inv : m ≤ 1 / (2 * R) := min_le_left _ _
    have hRm : R * sin m < 1 := by
      have h1 : R * sin m < R * m := mul_lt_mul_of_pos_left hsin_lt_m hR
      have h2 : R * m ≤ R * (1 / (2 * R)) := mul_le_mul_of_nonneg_left hm_le_inv hR.le
      have h3 : R * (1 / (2 * R)) = 1 / 2 := by field_simp [hR.ne']
      linarith
    rw [lt_div_iff₀ hsin_pos]
    linarith

/-! ## 第二部分：第 4.2 节完整端到端补证（全域 `H > 0, K > 0` + 修复 L185 + 接入 `Audit.both`） -/

/-- 第 4.2 节中归一化的 `H(a, m) = (1 - cos a * f(a, m)) / sin a` -/
noncomputable def H_fn (a m : ℝ) : ℝ := (1 - cos a * f_fn a m) / sin a

/-- 接触盘平衡标签界 `m ≤ sin a + sin (a + m)` 迫使 `m < π / 2` -/
theorem m_lt_pi_div_two_of_balance {a m : ℝ} (ha : 0 < a)
    (ham : a + m < π) (hbal : m ≤ sin a + sin (a + m)) : m < π / 2 := by
  by_contra hge
  push Not at hge
  have hsum : sin a + sin (a + m) = 2 * sin (a + m / 2) * cos (m / 2) := by
    have h1 : sin a = sin ((a + m / 2) - m / 2) := by congr 1; ring
    have h2 : sin (a + m) = sin ((a + m / 2) + m / 2) := by congr 1; ring
    calc sin a + sin (a + m)
        = sin ((a + m / 2) - m / 2) + sin ((a + m / 2) + m / 2) := congrArg₂ (· + ·) h1 h2
      _ = 2 * sin (a + m / 2) * cos (m / 2) := by
          rw [sin_sub (a + m / 2) (m / 2), sin_add (a + m / 2) (m / 2)]; ring
  have hcos_pos : 0 ≤ cos (m / 2) :=
    cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
  have hsin_le1 : sin (a + m / 2) ≤ 1 := sin_le_one _
  have hle_2cos : sin a + sin (a + m) ≤ 2 * cos (m / 2) := by
    rw [hsum]; nlinarith
  have hcos_mono : cos (m / 2) ≤ cos (π / 4) :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) (by linarith) (by linarith)
  have hcos_pi4 : cos (π / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hsqrt2 : Real.sqrt 2 < 3 / 2 := by
    have hsq : (2 : ℝ) < (3 / 2 : ℝ) ^ 2 := by norm_num
    calc Real.sqrt 2 < Real.sqrt ((3 / 2 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) hsq
      _ = 3 / 2 := Real.sqrt_sq (by norm_num)
  have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
  linarith

/-- 对 `0 < m < π / 2`，有 `|f_fn a m| < π / 2` -/
theorem abs_f_fn_lt_pi_div_two (a : ℝ) {m : ℝ} (hm : 0 < m) (hm2 : m < π / 2) :
    |f_fn a m| < π / 2 := by
  unfold f_fn
  have hsm : 0 < sin m := sin_pos_of_pos_of_lt_pi hm (by linarith [pi_pos])
  have hge : 2 / π * m ≤ sin m := Real.mul_le_sin hm.le hm2.le
  have hmsin : m / sin m ≤ π / 2 := by
    rw [div_le_iff₀ hsm]
    have hpi := Real.pi_pos
    have h1 := mul_le_mul_of_nonneg_left hge hpi.le
    have h2 : π * (2 / π * m) = 2 * m := by field_simp [hpi.ne']
    linarith
  have hmsin_strict : m / sin m < π / 2 := by
    -- 由 `sin_sub_mul_cos_nonneg` 知 `t ↦ t / sin t` 在 `(0, π/2)` 上严格递增
    have hmono : StrictMonoOn (fun x => x / sin x) (Set.Ioo 0 (π / 2)) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioo 0 (π / 2))
      · intro x hx
        have hsx : sin x ≠ 0 := (sin_pos_of_pos_of_lt_pi hx.1 (by linarith [pi_pos, hx.2])).ne'
        exact (continuousAt_id.div Real.continuous_sin.continuousAt hsx).continuousWithinAt
      · intro x hx
        rw [interior_Ioo] at hx
        have hsx : 0 < sin x := sin_pos_of_pos_of_lt_pi hx.1 (by linarith [pi_pos, hx.2])
        have hd : HasDerivAt (fun t => t / sin t) ((1 * sin x - x * cos x) / sin x ^ 2) x :=
          (hasDerivAt_id x).div (hasDerivAt_sin x) hsx.ne'
        rw [hd.deriv]
        have hpos : 0 < 1 * sin x - x * cos x := by
          have hc := sin_sub_mul_cos_ge_cube hx.1.le hx.2.le
          have h3 : 0 < x ^ 2 * sin x / 3 := div_pos (mul_pos (sq_pos_of_pos hx.1) hsx) (by norm_num)
          linarith
        exact div_pos hpos (sq_pos_of_pos hsx)
    -- 取中点 `m' = (m + π/2) / 2 ∈ (m, π/2)`，得 `m / sin m < m' / sin m' ≤ π / 2`
    set m' := (m + π / 2) / 2
    have hm'0 : 0 < m' := by simp only [m']; linarith
    have hm'2 : m' < π / 2 := by simp only [m']; linarith
    have hmm' : m < m' := by simp only [m']; linarith
    have hlt := hmono ⟨hm, hm2⟩ ⟨hm'0, hm'2⟩ hmm'
    have hsm' : 0 < sin m' := sin_pos_of_pos_of_lt_pi hm'0 (by linarith [pi_pos])
    have hge' : 2 / π * m' ≤ sin m' := Real.mul_le_sin hm'0.le hm'2.le
    have hle' : m' / sin m' ≤ π / 2 := by
      rw [div_le_iff₀ hsm']
      have hpi := Real.pi_pos
      have h1 := mul_le_mul_of_nonneg_left hge' hpi.le
      have h2 : π * (2 / π * m') = 2 * m' := by field_simp [hpi.ne']
      linarith
    exact lt_of_lt_of_le hlt hle'
  rw [abs_div, abs_mul, abs_of_pos hm, abs_of_pos hsm]
  have hc : |cos (a + m)| ≤ 1 := abs_cos_le_one (a + m)
  have h1 : m * |cos (a + m)| / sin m ≤ m / sin m := by
    rw [div_le_div_iff_of_pos_right hsm]
    nlinarith
  linarith

/-- 全域精确恒等式：对任意 `a, m`（`m > 0, sin a ≠ 0, sin m ≠ 0`），
    令 `p = cos a * f(a, m)`，恒有 `m * sin a * K(a, m) = p(1 - p) + m²(1 - 3p B(m))`。 -/
theorem msK_identity_all {a m : ℝ} (hm : 0 < m) (hsa : sin a ≠ 0) (hsm : sin m ≠ 0) :
    let p := cos a * f_fn a m
    m * sin a * K_fn a m = p * (1 - p) + m ^ 2 * (1 - 3 * p * B_fn m) := by
  intro p
  simp only [K_fn, f_fn, B_fn, A_fn, p]
  have hsc : sin a ^ 2 + cos a ^ 2 = 1 := sin_sq_add_cos_sq a
  have hsin_add : sin (a + m) = sin a * cos m + cos a * sin m := sin_add a m
  have hcos_add : cos (a + m) = cos a * cos m - sin a * sin m := cos_add a m
  field_simp [hsa, hsm, hm.ne']
  rw [hsin_add, hcos_add]
  linear_combination m * cos a * (cos a * cos m - sin a * sin m) * cos m * hsc

/-- 对 `0 < a, 0 < m, a + m < π / 2`，有 `0 < f(a, m) < cos a` -/
theorem f_fn_lt_cos_of_acute {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (ham : a + m < π / 2) :
    f_fn a m < cos a := by
  unfold f_fn
  have hsm : 0 < sin m := sin_pos_of_pos_of_lt_pi hm (by linarith [pi_pos])
  have hsa : 0 < sin a := sin_pos_of_pos_of_lt_pi ha (by linarith [pi_pos])
  have hca : 0 < cos a := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  rw [div_lt_iff₀ hsm, cos_add]
  have h1 : 0 < sin m - m * cos m := by
    have := sin_sub_mul_cos_ge_cube hm.le (by linarith)
    have : 0 < m ^ 2 * sin m / 3 := by positivity
    linarith
  have h2 : 0 < m * sin a * sin m := by positivity
  nlinarith

/-- 对 `0 ≤ x ≤ π / 4`，有 `tan x ≤ (4 / π) * x`（由 `tan` 在 `[0, π/4]` 上凸） -/
lemma tan_le_four_div_pi_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ π / 4) :
    tan x ≤ (4 / π) * x := by
  let h : ℝ → ℝ := fun t => tan t - (4 / π) * t
  have hcos_pos : ∀ t ∈ Set.Icc (0 : ℝ) (π / 4), 0 < cos t := fun t ht =>
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, ht.1], by linarith [pi_pos, ht.2]⟩
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) (π / 4), HasDerivAt h (1 / cos t ^ 2 - 4 / π) t := by
    intro t ht
    have hcn : cos t ≠ 0 := (hcos_pos t ht).ne'
    have dtan : HasDerivAt tan (1 / cos t ^ 2) t := by
      have ddiv := (hasDerivAt_sin t).div (hasDerivAt_cos t) hcn
      have hfun : sin / cos = tan := by ext u; exact (tan_eq_sin_div_cos u).symm
      rw [hfun] at ddiv
      convert ddiv using 1
      have hsc := sin_sq_add_cos_sq t
      field_simp [hcn]; nlinarith
    have dlin : HasDerivAt (fun u : ℝ => (4 / π) * u) (4 / π) t := by
      simpa using (hasDerivAt_id t).const_mul (4 / π)
    exact dtan.sub dlin
  have h0 : h 0 = 0 := by simp [h]
  have hpi4 : h (π / 4) = 0 := by
    simp only [h, tan_pi_div_four]
    have hpi : π ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
    ring
  rcases le_total (π / 4) (cos x ^ 2) with hge | hle
  · -- 若 `cos² x ≥ π / 4`，则对 `t ∈ [0, x]` 有 `h'(t) ≤ 0`，故 `h x ≤ h 0 = 0`
    have hanti : AntitoneOn h (Set.Icc 0 x) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
      · exact fun t ht => (hderiv t ⟨ht.1, ht.2.trans hx1⟩).continuousAt.continuousWithinAt
      · exact fun t ht => (hderiv t ⟨(interior_subset ht).1, (interior_subset ht).2.trans hx1⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' := interior_subset ht
        rw [(hderiv t ⟨ht'.1, ht'.2.trans hx1⟩).deriv]
        have hcx : 0 < cos x := hcos_pos x ⟨hx0, hx1⟩
        have hct : cos x ≤ cos t :=
          cos_le_cos_of_nonneg_of_le_pi ht'.1 (by linarith [pi_pos, hx1]) ht'.2
        have hsq : π / 4 ≤ cos t ^ 2 := by nlinarith
        have hinv : 1 / cos t ^ 2 ≤ 4 / π := by
          rw [div_le_div_iff₀ (by nlinarith) Real.pi_pos]
          linarith
        linarith
    have hle0 := hanti ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    rw [h0] at hle0
    simp only [h] at hle0
    linarith
  · -- 若 `cos² x ≤ π / 4`，则对 `t ∈ [x, π/4]` 有 `h'(t) ≥ 0`，故 `h x ≤ h (π/4) = 0`
    have hmono : MonotoneOn h (Set.Icc x (π / 4)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc x (π / 4))
      · exact fun t ht => (hderiv t ⟨hx0.trans ht.1, ht.2⟩).continuousAt.continuousWithinAt
      · exact fun t ht => (hderiv t ⟨hx0.trans (interior_subset ht).1, (interior_subset ht).2⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' := interior_subset ht
        rw [(hderiv t ⟨hx0.trans ht'.1, ht'.2⟩).deriv]
        have hct_pos : 0 < cos t := hcos_pos t ⟨hx0.trans ht'.1, ht'.2⟩
        have hct : cos t ≤ cos x :=
          cos_le_cos_of_nonneg_of_le_pi hx0 (by linarith [pi_pos, ht'.2]) ht'.1
        have hsq : cos t ^ 2 ≤ π / 4 := by nlinarith
        have hinv : 4 / π ≤ 1 / cos t ^ 2 := by
          rw [div_le_div_iff₀ Real.pi_pos (sq_pos_of_pos hct_pos)]
          linarith
        linarith
    have hle1 := hmono ⟨le_rfl, hx1⟩ ⟨hx1, le_rfl⟩ hx1
    rw [hpi4] at hle1
    simp only [h] at hle1
    linarith

/-- 全域 `H_fn a m > 0`（对全部 `0 < a, 0 < m < π/2, a + m < π`） -/
theorem H_fn_pos_all {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (hm2 : m < π / 2) (ham : a + m < π) :
    0 < H_fn a m := by
  unfold H_fn
  have hsa : 0 < sin a := sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hsm : 0 < sin m := sin_pos_of_pos_of_lt_pi hm (by linarith [pi_pos])
  apply div_pos _ hsa
  by_cases ham2 : a + m < π / 2
  · have hca_pos : 0 < cos a := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
    have hf_lt : f_fn a m < cos a := f_fn_lt_cos_of_acute ha hm ham2
    have hca_le1 : cos a ≤ 1 := cos_le_one a
    have hsq : cos a ^ 2 < 1 := by
      have hsc := sin_sq_add_cos_sq a
      nlinarith [sq_pos_of_pos hsa]
    nlinarith
  · push Not at ham2
    by_cases ha2 : a ≤ π / 2
    · have hca_nn : 0 ≤ cos a := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], ha2⟩
      have hcam_np : cos (a + m) ≤ 0 :=
        cos_nonpos_of_pi_div_two_le_of_le ham2 (by linarith [pi_pos])
      have hf_np : f_fn a m ≤ 0 := by
        unfold f_fn
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hm.le hcam_np) hsm.le
      nlinarith
    · push Not at ha2
      -- `a > π / 2`: 记 `z = π - a ∈ (m, π / 2)`
      set z := π - a
      have hzm : m < z := by simp only [z]; linarith
      have hz2 : z < π / 2 := by simp only [z]; linarith
      have hsz : 0 < sin z := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
      have hcz : 0 < cos z := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hz2⟩
      have hszm : 0 < sin (z - m) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
      have hcos_lt : cos z * cos (z - m) < cos m := by
        have h1 : cos (z - m) = cos z * cos m + sin z * sin m := cos_sub z m
        have h1s : sin (z - m) = sin z * cos m - cos z * sin m := sin_sub z m
        have h2 : cos m - cos z * cos (z - m) = sin z * sin (z - m) := by
          rw [h1, h1s]; linear_combination -cos m * sin_sq_add_cos_sq z
        have hprod : 0 < sin z * sin (z - m) := mul_pos hsz hszm
        linarith
      have hp_eq : cos a * f_fn a m = m * (cos z * cos (z - m)) / sin m := by
        have ha_eq : a = π - z := by simp only [z]; ring
        have ham_eq : a + m = π - (z - m) := by simp only [z]; ring
        unfold f_fn
        rw [ham_eq, cos_pi_sub, ha_eq, cos_pi_sub]
        ring
      have hA_le1 : m * cos m / sin m ≤ 1 := by
        rw [div_le_one hsm]
        linarith [sin_sub_mul_cos_nonneg hm.le hm2.le]
      have hp_lt_A : m * (cos z * cos (z - m)) / sin m < m * cos m / sin m :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hcos_lt hm) hsm
      linarith

/-- 全域 `K_fn a m > 0`（补齐此前 `Section6.lean` 遗漏的 `a ≤ π/2 ≤ a + m` 中间区间！） -/
theorem K_fn_pos_all {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (hm2 : m < π / 2) (ham : a + m < π) :
    0 < K_fn a m := by
  have hsa : 0 < sin a := sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hsm : 0 < sin m := sin_pos_of_pos_of_lt_pi hm (by linarith [pi_pos])
  by_cases ham2 : a + m < π / 2
  · have hP := theorem_P ha hm ham2
    have hcam : 0 < cos (a + m) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], ham2⟩
    have hf_pos : 0 < f_fn a m := by unfold f_fn; positivity
    have hca : 0 < cos a := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
    have hsc_half : sin a * cos a ≤ 1 / 2 := by
      nlinarith [sin_sq_add_cos_sq a, sq_nonneg (sin a - cos a)]
    have hmax_le1 : sin a * max 1 (cos a / (77 / 100)) ≤ 1 := by
      rw [mul_max_of_nonneg _ _ hsa.le]
      apply max_le (by simpa using sin_le_one a)
      have : sin a * (cos a / (77 / 100)) = (sin a * cos a) / (77 / 100) := by ring
      rw [this]; linarith
    have hfac_pos : 0 < 1 - (64 / 100 : ℝ) * sin a * max 1 (cos a / (77 / 100)) := by nlinarith
    nlinarith
  · push Not at ham2
    have hmsK := msK_identity_all hm hsa.ne' hsm.ne'
    dsimp only at hmsK
    set p := cos a * f_fn a m
    have hms : 0 < m * sin a := mul_pos hm hsa
    suffices hpos : 0 < p * (1 - p) + m ^ 2 * (1 - 3 * p * B_fn m) by
      nlinarith
    have hB_nn : 0 ≤ B_fn m := by
      unfold B_fn A_fn
      apply div_nonneg _ (sq_nonneg m)
      have h1 : m * (cos m / sin m) ≤ 1 := by
        rw [mul_div_assoc', div_le_one hsm]
        linarith [sin_sub_mul_cos_nonneg hm.le hm2.le]
      linarith
    by_cases ha2 : a ≤ π / 2
    · -- 核心补证区间：`0 < a ≤ π/2 ≤ a + m < π`，此时 `p ≤ 0`，令 `q = -p ≤ m² / π`
      have hca_nn : 0 ≤ cos a := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], ha2⟩
      have hcam_np : cos (a + m) ≤ 0 :=
        cos_nonpos_of_pi_div_two_le_of_le ham2 (by linarith [pi_pos])
      have hp_np : p ≤ 0 := by
        simp only [p, f_fn]
        exact mul_nonpos_of_nonneg_of_nonpos hca_nn
          (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hm.le hcam_np) hsm.le)
      set q := -p
      have hq_nn : 0 ≤ q := by simp only [q]; linarith
      -- 利用 `cos a * (-cos(a+m)) = sin t * sin(m-t) ≤ sin²(m/2)` 其中 `t = π/2 - a`
      have hprod_le : -(cos a * cos (a + m)) ≤ sin (m / 2) ^ 2 := by
        have hid : cos (m - 2 * (π / 2 - a)) - cos m = 2 * sin (π / 2 - a) * sin (m - (π / 2 - a)) := by
          have h1 : m - 2 * (π / 2 - a) = (m - (π / 2 - a)) - (π / 2 - a) := by ring
          have h2 : m = (m - (π / 2 - a)) + (π / 2 - a) := by ring
          conv_lhs => rw [h1, h2, cos_sub, cos_add]
          ring
        have hs1 : sin (π / 2 - a) = cos a := sin_pi_div_two_sub a
        have hs2 : sin (m - (π / 2 - a)) = -cos (a + m) := by
          have : m - (π / 2 - a) = (a + m) - π / 2 := by ring
          rw [this, sin_sub_pi_div_two]
        have hcos_m : 1 - cos m = 2 * sin (m / 2) ^ 2 := by
          have := cos_two_mul' (m / 2)
          have hsc := sin_sq_add_cos_sq (m / 2)
          have h2m : 2 * (m / 2) = m := by ring
          rw [h2m] at this
          linarith
        have hle1 : cos (m - 2 * (π / 2 - a)) ≤ 1 := cos_le_one _
        rw [hs1, hs2] at hid
        linarith
      have hsin_m_eq : sin m = 2 * sin (m / 2) * cos (m / 2) := by
        have := sin_two_mul (m / 2)
        have h2m : 2 * (m / 2) = m := by ring
        rwa [h2m] at this
      have hsh : 0 < sin (m / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
      have hch : 0 < cos (m / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
      have hq_le_tan : q ≤ (m / 2) * tan (m / 2) := by
        have hq_eq : q = m * (-(cos a * cos (a + m))) / sin m := by
          simp only [q, p, f_fn]; ring
        rw [hq_eq, tan_eq_sin_div_cos]
        have h1 : m * (-(cos a * cos (a + m))) / sin m ≤ m * sin (m / 2) ^ 2 / sin m :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_le hm.le) hsm.le
        have h2 : m * sin (m / 2) ^ 2 / sin m = (m / 2) * (sin (m / 2) / cos (m / 2)) := by
          rw [hsin_m_eq]; field_simp [hsh.ne', hch.ne']
        linarith
      have htan_le : tan (m / 2) ≤ (4 / π) * (m / 2) :=
        tan_le_four_div_pi_mul (by linarith) (by linarith)
      have hq_le_m2 : q ≤ m ^ 2 / π := by
        have h1 : (m / 2) * tan (m / 2) ≤ (m / 2) * ((4 / π) * (m / 2)) :=
          mul_le_mul_of_nonneg_left htan_le (by linarith)
        have h2 : (m / 2) * ((4 / π) * (m / 2)) = m ^ 2 / π := by ring
        linarith
      have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
      have hq_le_third : q ≤ m ^ 2 / 3 := by
        have : m ^ 2 / π ≤ m ^ 2 / 3 :=
          div_le_div_of_nonneg_left (sq_nonneg m) (by norm_num) hpi3.le
        linarith
      have hq_le_m2_div_pi_sq : q ^ 2 ≤ m ^ 2 / 4 := by
        have hm_div_pi : m / π ≤ 1 / 2 := by
          rw [div_le_div_iff₀ Real.pi_pos (by norm_num)]; linarith
        have hq_le_half_m : q ≤ m / 2 := by
          have : m ^ 2 / π = m * (m / π) := by ring
          nlinarith
        nlinarith [sq_nonneg (m / 2 - q)]
      have hBterm : 0 ≤ -3 * p * B_fn m := by nlinarith
      have hp_eq : p * (1 - p) = -q - q ^ 2 := by simp only [q]; ring
      rw [hp_eq]
      nlinarith [sq_pos_of_pos hm]
    · -- `a > π / 2`：同 `Section6.theorem_N` 中正性段
      push Not at ha2
      set z := π - a
      have hzm : m < z := by simp only [z]; linarith
      have hz2 : z < π / 2 := by simp only [z]; linarith
      have hsz : 0 < sin z := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
      have hcz : 0 < cos z := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hz2⟩
      have hczm : 0 < cos (z - m) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
      have hszm : 0 < sin (z - m) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
      have hp_eq : p = m * (cos z * cos (z - m)) / sin m := by
        have ha_eq : a = π - z := by simp only [z]; ring
        have ham_eq : a + m = π - (z - m) := by simp only [z]; ring
        simp only [p, f_fn]
        rw [ham_eq, cos_pi_sub, ha_eq, cos_pi_sub]
        ring
      have hp_pos : 0 < p := by rw [hp_eq]; positivity
      have hcos_lt : cos z * cos (z - m) < cos m := by
        have h1 : cos (z - m) = cos z * cos m + sin z * sin m := cos_sub z m
        have h1s : sin (z - m) = sin z * cos m - cos z * sin m := sin_sub z m
        have h2 : cos m - cos z * cos (z - m) = sin z * sin (z - m) := by
          rw [h1, h1s]; linear_combination -cos m * sin_sq_add_cos_sq z
        have hprod : 0 < sin z * sin (z - m) := mul_pos hsz hszm
        linarith
      have hp_lt_A : p < A_fn m := by
        rw [hp_eq]; unfold A_fn
        have := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hcos_lt hm) hsm
        linarith [show m * (cos m / sin m) = m * cos m / sin m by ring]
      have hA_le1 : A_fn m ≤ 1 := by
        unfold A_fn; rw [mul_div_assoc', div_le_one hsm]
        linarith [sin_sub_mul_cos_nonneg hm.le hm2.le]
      have hp_lt1 : p < 1 := lt_of_lt_of_le hp_lt_A hA_le1
      have h13pB : m ^ 2 / 4 ≤ 1 - 3 * p * B_fn m := by
        have h2 := lemma_6_1_second hm hm2
        have h3 : 3 * p * B_fn m ≤ 3 * A_fn m * B_fn m := by
          have := mul_le_mul_of_nonneg_right hp_lt_A.le hB_nn
          linarith
        linarith
      have ht1 : 0 < p * (1 - p) := mul_pos hp_pos (by linarith)
      have ht2 : 0 ≤ m ^ 2 * (1 - 3 * p * B_fn m) :=
        mul_nonneg (sq_nonneg m) (by linarith [sq_nonneg m])
      linarith

/-- 第 4.2 节单侧接触的几何与驻点条件数据包 -/
structure ContactSide (φ ρ : ℝ) where
  a : ℝ
  m : ℝ
  X : ℝ
  Y : ℝ
  α : ℝ
  ha : 0 < a
  hm : 0 < m
  ham : a + m < π
  hbal : m ≤ sin a + sin (a + m)
  hα : 0 < α
  hY_abs : |Y| < 1
  hα_eq : α * sin a = Y + sin (φ + a)
  hX_ge : (cos (φ + a) + Real.sqrt (1 - Y ^ 2)) / sin a ≤ X
  hopen : α / H_fn a m - Y ≥ 1 / ρ

namespace ContactSide

variable {φ ρ : ℝ} (S : ContactSide φ ρ)

noncomputable def s : ℝ := sin S.a
noncomputable def c : ℝ := cos S.a
noncomputable def f : ℝ := f_fn S.a S.m
noncomputable def H : ℝ := H_fn S.a S.m
noncomputable def K : ℝ := K_fn S.a S.m
noncomputable def W : ℝ := S.α / S.H
noncomputable def p : ℝ := 1 / S.H

lemma m_lt_half_pi : S.m < π / 2 :=
  m_lt_pi_div_two_of_balance S.ha S.ham S.hbal

lemma s_pos : 0 < S.s := sin_pos_of_pos_of_lt_pi S.ha (by linarith [S.hm, S.ham])

lemma H_pos : 0 < S.H := H_fn_pos_all S.ha S.hm S.m_lt_half_pi S.ham

lemma K_pos : 0 < S.K := K_fn_pos_all S.ha S.hm S.m_lt_half_pi S.ham

lemma W_pos : 0 < S.W := div_pos S.hα S.H_pos

lemma p_pos : 0 < S.p := one_div_pos.mpr S.H_pos

lemma abs_f_lt_half_pi : |S.f| < π / 2 :=
  abs_f_fn_lt_pi_div_two S.a S.hm S.m_lt_half_pi

lemma W_sub_Y : 1 / ρ ≤ S.W - S.Y := S.hopen

lemma alpha_eq_WH : S.α = S.W * S.H := by
  unfold W; field_simp [S.H_pos.ne']

lemma W_mul_one_sub_cf : S.W * (1 - S.c * S.f) = S.Y + sin (φ + S.a) := by
  have h1 : S.H * S.s = 1 - S.c * S.f := by
    unfold H H_fn s c f
    exact div_mul_cancel₀ _ S.s_pos.ne'
  calc S.W * (1 - S.c * S.f) = S.W * (S.H * S.s) := by rw [h1]
    _ = (S.W * S.H) * S.s := by ring
    _ = S.α * sin S.a := by rw [← S.alpha_eq_WH]; rfl
    _ = S.Y + sin (φ + S.a) := S.hα_eq

/-- 关键核心引理（修复论文 L185 的基础）：若 `X < 0`，则必有
    `cos(φ+a) < 0`、`Y > |sin(φ+a)| ≥ 0`、`W > 1 / ρ`，以及若 `W < 2 / ρ` 则 `0 < Y - sin(φ+a) < W * c * f`。 -/
theorem neg_X_implies_Y_and_W (hX : S.X < 0) :
    cos (φ + S.a) < 0 ∧ |sin (φ + S.a)| < S.Y ∧ 1 / ρ < S.W := by
  have hlt : cos (φ + S.a) + Real.sqrt (1 - S.Y ^ 2) < 0 := by
    have hge : (cos (φ + S.a) + Real.sqrt (1 - S.Y ^ 2)) / S.s ≤ S.X := S.hX_ge
    rw [div_le_iff₀ S.s_pos] at hge
    nlinarith [S.s_pos]
  have h1Y2 : 0 ≤ 1 - S.Y ^ 2 := by
    have := abs_lt.mp S.hY_abs; nlinarith
  have hrt_nn : 0 ≤ Real.sqrt (1 - S.Y ^ 2) := Real.sqrt_nonneg _
  have hcos_neg : cos (φ + S.a) < 0 := by linarith
  have hsq : 1 - S.Y ^ 2 < cos (φ + S.a) ^ 2 := by
    have hlt' : Real.sqrt (1 - S.Y ^ 2) < -cos (φ + S.a) := by linarith
    have h1 : Real.sqrt (1 - S.Y ^ 2) ^ 2 < (-cos (φ + S.a)) ^ 2 := by nlinarith
    rw [Real.sq_sqrt h1Y2] at h1
    linarith
  have hsin_lt_absY : |sin (φ + S.a)| < |S.Y| := by
    have hsc := sin_sq_add_cos_sq (φ + S.a)
    have hsq2 : sin (φ + S.a) ^ 2 < S.Y ^ 2 := by linarith
    exact sq_lt_sq.mp hsq2
  have hY_pos : 0 < S.Y := by
    by_contra hnp; push Not at hnp
    have habsY : |S.Y| = -S.Y := abs_of_nonpos hnp
    have h1 : sin (φ + S.a) ≤ |sin (φ + S.a)| := le_abs_self _
    have h2 : S.Y + sin (φ + S.a) < 0 := by linarith
    have h3 : 0 < S.α * sin S.a := mul_pos S.hα S.s_pos
    linarith [S.hα_eq]
  have hsin_lt_Y : |sin (φ + S.a)| < S.Y := by rwa [abs_of_pos hY_pos] at hsin_lt_absY
  have hW_gt : 1 / ρ < S.W := by linarith [S.W_sub_Y]
  exact ⟨hcos_neg, hsin_lt_Y, hW_gt⟩

end ContactSide

/-- 修复 `Delaunay.tex` L185 的正确定理：
    在双侧异号接触驻点条件 `W₁ + W₂ = 2 / ρ` 下，不可能两侧同时满足 `X < 0`。
    因而若一侧 `X < 0`，必有另一侧 `X ≥ 0`。 -/
theorem opposite_contact_not_both_neg_X {φ ρ : ℝ}
    (S₁ S₂ : ContactSide φ ρ) (hWsum : S₁.W + S₂.W = 2 / ρ) :
    ¬ (S₁.X < 0 ∧ S₂.X < 0) := by
  rintro ⟨h1, h2⟩
  have hw1 := (S₁.neg_X_implies_Y_and_W h1).2.2
  have hw2 := (S₂.neg_X_implies_Y_and_W h2).2.2
  have h2ρ : 2 / ρ = 2 * (1 / ρ) := by ring
  linarith

/-- 辅助引理：在 `X₁ < 0` 下排除 `c₁ ≥ 0`（利用 `2 sin φ > 2 * 0.77 > 1 > L / ρ` 矛盾） -/
private lemma opposite_contact_neg_X_c_neg {φ ρ d : ℝ}
    (hρ : π / 2 < ρ) (hφ_lo : -(π / 2) < φ) (hφ_hi : φ < π / 2)
    (hd_eq : d = -2 * sin φ)
    (S₁ S₂ : ContactSide φ ρ)
    (hWsum : S₁.W + S₂.W = 2 / ρ)
    (hdbal : d = S₁.W * S₁.f + S₂.W * S₂.f)
    (hX₁ : S₁.X < 0) :
    S₁.c < 0 ∧ S₁.f < 0 := by
  have hρ_pos : 0 < ρ := lt_trans (by linarith [Real.pi_pos]) hρ
  have hinv_ρ : 1 / ρ < 637 / 1000 := by
    rw [div_lt_iff₀ hρ_pos]
    have hpi : (314 / 100 : ℝ) < π := by linarith [Real.pi_gt_d2]
    nlinarith
  obtain ⟨hcos_neg, hsin_lt_Y, hW₁_gt⟩ := S₁.neg_X_implies_Y_and_W hX₁
  have h2ρ : 2 / ρ = 2 * (1 / ρ) := by ring
  have hW₂_lt : S₂.W < 1 / ρ := by linarith
  have hW₁_lt : S₁.W < 2 / ρ := by linarith [S₂.W_pos]
  have hY₁_lt : S₁.Y < 1 / ρ := by linarith [S₁.W_sub_Y]
  have hY₁_637 : S₁.Y < 637 / 1000 := lt_trans hY₁_lt hinv_ρ
  have h2Y_lt_W : 2 * S₁.Y < S₁.W := by linarith [S₁.W_sub_Y]
  have hY_sub_sin_pos : 0 < S₁.Y - sin (φ + S₁.a) := by
    have := (abs_lt.mp hsin_lt_Y).2; linarith
  have hY_sub_sin_lt : S₁.Y - sin (φ + S₁.a) < S₁.W * S₁.c * S₁.f := by
    have hEq := S₁.W_mul_one_sub_cf; linarith
  have hcf_pos : 0 < S₁.c * S₁.f := by nlinarith only [hY_sub_sin_pos, hY_sub_sin_lt, S₁.W_pos]
  have hc_neg : S₁.c < 0 := by
    by_contra hge; push Not at hge
    have hc_pos : 0 < S₁.c := lt_of_le_of_ne hge (by
      intro h0; rw [← h0, zero_mul] at hcf_pos; linarith)
    have hf_pos : 0 < S₁.f := by nlinarith only [hc_pos, hcf_pos]
    have ha_lt_pi2 : S₁.a < π / 2 := by
      by_contra ha_ge; push Not at ha_ge
      have := cos_nonpos_of_pi_div_two_le_of_le ha_ge (by linarith [S₁.hm, S₁.ham])
      change S₁.c ≤ 0 at this; linarith
    have hθ_gt : π / 2 < φ + S₁.a := by
      by_contra hle; push Not at hle
      have := cos_nonneg_of_mem_Icc ⟨by linarith [S₁.ha, hφ_lo], hle⟩
      linarith
    have hθ_lt_pi : φ + S₁.a < π := by linarith
    have hφ_gt : φ + S₁.a - π / 2 < φ := by linarith
    have hsin_θ_lt : sin (φ + S₁.a) < 637 / 1000 :=
      lt_trans (lt_of_le_of_lt (le_abs_self _) hsin_lt_Y) hY₁_637
    have hsin_θ_nn : 0 ≤ sin (φ + S₁.a) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith [pi_pos]) hθ_lt_pi.le
    have hcos_θ_lt : cos (φ + S₁.a) < -(77 / 100) := by
      have hsc := sin_sq_add_cos_sq (φ + S₁.a)
      have hsq : (77 / 100 : ℝ) ^ 2 < cos (φ + S₁.a) ^ 2 := by
        nlinarith only [hsc, hsin_θ_nn, hsin_θ_lt]
      nlinarith only [hcos_neg, hsq]
    have hsin_φ_gt : 77 / 100 < sin φ := by
      have h1 : sin (φ + S₁.a - π / 2) = -cos (φ + S₁.a) := sin_sub_pi_div_two _
      have h2 : sin (φ + S₁.a - π / 2) < sin φ :=
        sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) hφ_hi.le hφ_gt
      linarith
    have hf2_bd : -S₂.f < π / 2 := by linarith [(abs_lt.mp S₂.abs_f_lt_half_pi).1]
    have h2sin_lt : 2 * sin φ < 1 := by
      have h1 : 2 * sin φ = -(S₁.W * S₁.f) + S₂.W * (-S₂.f) := by linarith
      have h2 : S₁.W * S₁.f > 0 := mul_pos S₁.W_pos hf_pos
      have h3 : S₂.W * (-S₂.f) < (1 / ρ) * (π / 2) := by
        by_cases hfn : 0 < -S₂.f
        · calc S₂.W * (-S₂.f) < (1 / ρ) * (-S₂.f) := mul_lt_mul_of_pos_right hW₂_lt hfn
            _ ≤ (1 / ρ) * (π / 2) := mul_le_mul_of_nonneg_left hf2_bd.le (one_div_nonneg.mpr hρ_pos.le)
        · push Not at hfn
          have hle0 : S₂.W * (-S₂.f) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos S₂.W_pos.le hfn
          have hpos : (0 : ℝ) < (1 / ρ) * (π / 2) := mul_pos (one_div_pos.mpr hρ_pos) (half_pos Real.pi_pos)
          linarith only [hle0, hpos]
      have h4 : (1 / ρ) * (π / 2) < 1 := by
        rw [one_div_mul_eq_div, div_lt_one hρ_pos]; exact hρ
      linarith only [h1, h2, h3, h4]
    linarith only [hsin_φ_gt, h2sin_lt]
  exact ⟨hc_neg, by nlinarith only [hc_neg, hcf_pos]⟩

/-- 若 `1 / ρ < 637 / 1000` 且 `S₁.W + S₂.W = 2 / ρ`、`d = -2 sin φ = W₁ f₁ + W₂ f₂`、
    `φ ∈ (-π/2, π/2)`、`ρ > π/2`，则 `S₁.X < 0` 推出 `S₂.X ≥ 0`、`d < 0` 且
    `(-S₁.X) * (1 / (S₁.W * S₁.K) + 1 / (-d)) < 1`。 -/
theorem opposite_contact_neg_X_branch {φ ρ d : ℝ}
    (hρ : π / 2 < ρ) (hφ_lo : -(π / 2) < φ) (hφ_hi : φ < π / 2)
    (hd_eq : d = -2 * sin φ)
    (S₁ S₂ : ContactSide φ ρ)
    (hWsum : S₁.W + S₂.W = 2 / ρ)
    (hdbal : d = S₁.W * S₁.f + S₂.W * S₂.f)
    (hX₁ : S₁.X < 0) :
    0 ≤ S₂.X ∧ d < 0 ∧ (-S₁.X) * (1 / (S₁.W * S₁.K) + 1 / (-d)) < 1 := by
  have hρ_pos : 0 < ρ := lt_trans (by linarith [Real.pi_pos]) hρ
  have hinv_ρ : 1 / ρ < 637 / 1000 := by
    rw [div_lt_iff₀ hρ_pos]
    have hpi : (314 / 100 : ℝ) < π := by linarith [Real.pi_gt_d2]
    nlinarith
  have hX₂_nn : 0 ≤ S₂.X := by
    by_contra hlt; push Not at hlt
    exact opposite_contact_not_both_neg_X S₁ S₂ hWsum ⟨hX₁, hlt⟩
  obtain ⟨hcos_neg, hsin_lt_Y, _⟩ := S₁.neg_X_implies_Y_and_W hX₁
  have h2ρ : 2 / ρ = 2 * (1 / ρ) := by ring
  have hW₁_lt : S₁.W < 2 / ρ := by linarith [S₂.W_pos]
  have hY₁_lt : S₁.Y < 1 / ρ := by linarith [S₁.W_sub_Y]
  have hY₁_637 : S₁.Y < 637 / 1000 := lt_trans hY₁_lt hinv_ρ
  have hW₁_1274 : S₁.W < 1274 / 1000 := by linarith only [hW₁_lt, h2ρ, hinv_ρ]
  have h2Y_lt_W : 2 * S₁.Y < S₁.W := by linarith only [hY₁_lt, S₁.W_sub_Y]
  have hY_sub_sin_pos : 0 < S₁.Y - sin (φ + S₁.a) := by
    have := (abs_lt.mp hsin_lt_Y).2; linarith only [this]
  have hY_sub_sin_lt : S₁.Y - sin (φ + S₁.a) < S₁.W * S₁.c * S₁.f := by
    have hEq := S₁.W_mul_one_sub_cf; linarith only [hEq, h2Y_lt_W]
  obtain ⟨hc_neg, hf_neg⟩ := opposite_contact_neg_X_c_neg hρ hφ_lo hφ_hi hd_eq S₁ S₂ hWsum hdbal hX₁
  -- 现必有 `c < 0, f < 0`，记 `z = π - a`，满足 `0 < m < z < π / 2`
  set z := π - S₁.a
  have ha_eq : S₁.a = π - z := by simp only [z]; ring
  have hzm : S₁.m < z := by simp only [z]; linarith [S₁.ham]
  have hz_lt : z < π / 2 := by
    by_contra hge; push Not at hge
    have ha_le : S₁.a ≤ π / 2 := by simp only [z] at hge; linarith
    have := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, S₁.ha], ha_le⟩
    change 0 ≤ S₁.c at this; linarith
  have hz0 : 0 < z := lt_trans S₁.hm hzm
  set s := sin z
  set C := cos z
  set g := -S₁.f
  have hs_eq : S₁.s = s := by unfold ContactSide.s; rw [ha_eq, sin_pi_sub]
  have hC_eq : C = -S₁.c := by simp only [C, ContactSide.c, ha_eq, cos_pi_sub]; ring
  have hs_pos : 0 < s := by rw [← hs_eq]; exact S₁.s_pos
  have hC_pos : 0 < C := by linarith
  have hg_pos : 0 < g := by simp only [g]; linarith
  have hsc : s ^ 2 + C ^ 2 = 1 := sin_sq_add_cos_sq z
  -- 证明 `g ≥ C` 与 `1 - C g ≤ s²`
  have hczm_ge_C : C ≤ cos (z - S₁.m) :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) (by linarith [S₁.hm])
  have hg_eq : g = S₁.m * cos (z - S₁.m) / sin S₁.m := by
    simp only [g, ContactSide.f, f_fn]
    have : S₁.a + S₁.m = π - (z - S₁.m) := by simp only [z]; ring
    rw [this, cos_pi_sub]; ring
  have hsm_pos : 0 < sin S₁.m :=
    sin_pos_of_pos_of_lt_pi S₁.hm (by linarith [S₁.m_lt_half_pi, pi_pos])
  have hg_ge_C : C ≤ g := by
    rw [hg_eq, le_div_iff₀ hsm_pos]
    have hm_ge : sin S₁.m ≤ S₁.m := (Real.sin_lt S₁.hm).le
    nlinarith
  have h1Cg_le : 1 - C * g ≤ s ^ 2 := by nlinarith
  -- `θ = π - (z - φ)`，故 `sin(z - φ) = sin θ` 且 `cos(z - φ) = -cos θ > 0`，从而 `|z - φ| < π / 2`
  have hθ_eq : φ + S₁.a = π - (z - φ) := by simp only [z]; ring
  have hsin_zφ : sin (z - φ) = sin (φ + S₁.a) := by rw [hθ_eq, sin_pi_sub]
  have hcos_zφ : 0 < cos (z - φ) := by rw [hθ_eq, cos_pi_sub] at hcos_neg; linarith
  have hzφ_lt : z - φ < π / 2 := by
    by_contra hge; push Not at hge
    have hle_pi : z - φ ≤ π + π / 2 := by linarith [Real.pi_pos]
    have := cos_nonpos_of_pi_div_two_le_of_le hge hle_pi
    linarith
  have hzφ_gt : -(π / 2) < z - φ := by linarith
  have h2sin_lt : 2 * sin (z - φ) < S₁.W * (1 - C * g) := by
    have h1 : S₁.W * (1 - C * g) = S₁.Y + sin (φ + S₁.a) := by
      have hEq := S₁.W_mul_one_sub_cf
      have hcf : S₁.c * S₁.f = C * g := by rw [hC_eq]; simp only [g]; ring
      rwa [hcf] at hEq
    linarith [hsin_zφ, hY_sub_sin_pos]
  have hsin_zφ_lt : sin (z - φ) < (637 / 1000 : ℝ) * s ^ 2 := by
    have h1 : S₁.W * (1 - C * g) ≤ S₁.W * s ^ 2 :=
      mul_le_mul_of_nonneg_left h1Cg_le S₁.W_pos.le
    have h2 : S₁.W * s ^ 2 < (1274 / 1000) * s ^ 2 :=
      mul_lt_mul_of_pos_right hW₁_1274 (sq_pos_of_pos hs_pos)
    linarith
  -- 设 `q = 637 / 1000`，`Q = √(1 - q² s⁴) - q s C`，证 `sin φ > s Q > 0`
  set q : ℝ := 637 / 1000
  set Q : ℝ := Real.sqrt (1 - q ^ 2 * s ^ 4) - q * s * C
  have hs2_le1 : s ^ 2 ≤ 1 := by linarith only [hsc, sq_nonneg C]
  have hqs2_lt1 : q * s ^ 2 < 1 := by
    calc q * s ^ 2 ≤ q * 1 := mul_le_mul_of_nonneg_left hs2_le1 (by norm_num [q])
      _ < 1 := by norm_num [q]
  have hqs2_pos : 0 < q * s ^ 2 := mul_pos (by norm_num [q]) (sq_pos_of_pos hs_pos)
  set δ := Real.arcsin (q * s ^ 2)
  have hδ_pos : 0 < δ := Real.arcsin_pos.mpr hqs2_pos
  have hδ_lt : δ < π / 2 := Real.arcsin_lt_pi_div_two.mpr hqs2_lt1
  have hsin_δ : sin δ = q * s ^ 2 := Real.sin_arcsin (by linarith) (by linarith)
  have hcos_δ : cos δ = Real.sqrt (1 - q ^ 2 * s ^ 4) := by
    rw [Real.cos_arcsin]
    congr 1; ring
  have hzφ_lt_δ : z - φ < δ := by
    by_contra hge; push Not at hge
    have := sin_le_sin_of_le_of_le_pi_div_two (by linarith) hzφ_lt.le hge
    linarith
  have hφ_gt_zδ : z - δ < φ := by linarith
  have hsin_φ_gt : s * Q < sin φ := by
    have h1 : sin (z - δ) < sin φ :=
      sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hφ_hi.le hφ_gt_zδ
    rw [sin_sub, hcos_δ, hsin_δ] at h1
    have h2 : s * Real.sqrt (1 - q ^ 2 * s ^ 4) - C * (q * s ^ 2) = s * Q := by
      simp only [Q, s, C]; ring
    linarith
  -- 证 `Q > 0`，从而 `sin φ > 0, d < 0`
  have hQ_pos : 0 < Q := by
    have h1 : q * s * C < Real.sqrt (1 - q ^ 2 * s ^ 4) := by
      have hsq : (q * s * C) ^ 2 < 1 - q ^ 2 * s ^ 4 := by
        have h1 : (q * s * C) ^ 2 + q ^ 2 * s ^ 4 = q ^ 2 * s ^ 2 := by
          linear_combination q ^ 2 * s ^ 2 * hsc
        have hq2 : q ^ 2 < 1 := by norm_num [q]
        have h2 : q ^ 2 * s ^ 2 ≤ q ^ 2 * 1 := mul_le_mul_of_nonneg_left hs2_le1 (sq_nonneg q)
        linarith only [h1, hq2, h2]
      have hqsC_nn : 0 ≤ q * s * C := mul_nonneg (mul_nonneg (by norm_num [q]) hs_pos.le) hC_pos.le
      calc q * s * C = Real.sqrt ((q * s * C) ^ 2) := (Real.sqrt_sq hqsC_nn).symm
        _ < Real.sqrt (1 - q ^ 2 * s ^ 4) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    simp only [Q]; linarith only [h1]
  have hsin_φ_pos : 0 < sin φ := lt_trans (mul_pos hs_pos hQ_pos) hsin_φ_gt
  have hd_neg : d < 0 := by linarith only [hd_eq, hsin_φ_pos]
  -- 证 `-X₁ < 0.83 * W₁ * H₁ * C * g`
  have hnegX_lt : -S₁.X < (83 / 100 : ℝ) * S₁.W * S₁.H * C * g := by
    have h1 : -S₁.X ≤ (-cos (φ + S₁.a) - Real.sqrt (1 - S₁.Y ^ 2)) / s := by
      have hge : (cos (φ + S₁.a) + Real.sqrt (1 - S₁.Y ^ 2)) / S₁.s ≤ S₁.X := S₁.hX_ge
      rw [hs_eq] at hge
      have : -((cos (φ + S₁.a) + Real.sqrt (1 - S₁.Y ^ 2)) / s) =
          (-cos (φ + S₁.a) - Real.sqrt (1 - S₁.Y ^ 2)) / s := by ring
      linarith only [hge, this]
    have hcos_eq : -cos (φ + S₁.a) = Real.sqrt (1 - sin (φ + S₁.a) ^ 2) := by
      have hscθ := sin_sq_add_cos_sq (φ + S₁.a)
      have h2 : 1 - sin (φ + S₁.a) ^ 2 = (-cos (φ + S₁.a)) ^ 2 := by linear_combination -hscθ
      rw [h2, Real.sqrt_sq (by linarith only [hcos_neg])]
    have hY_637_num : S₁.Y < 637 / 1000 := hY₁_637
    have hrt1_gt : (77 / 100 : ℝ) < Real.sqrt (1 - sin (φ + S₁.a) ^ 2) := by
      have hsin_lt_637 : |sin (φ + S₁.a)| < 637 / 1000 := lt_trans hsin_lt_Y hY_637_num
      have hsq : (77 / 100 : ℝ) ^ 2 < 1 - sin (φ + S₁.a) ^ 2 := by
        have hab := abs_lt.mp hsin_lt_637
        nlinarith only [hab.1, hab.2]
      calc (77 / 100 : ℝ) = Real.sqrt ((77 / 100 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt (1 - sin (φ + S₁.a) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) hsq
    have hrt2_gt : (77 / 100 : ℝ) < Real.sqrt (1 - S₁.Y ^ 2) := by
      have hY_nn : 0 ≤ S₁.Y := le_trans (abs_nonneg _) hsin_lt_Y.le
      have hsq : (77 / 100 : ℝ) ^ 2 < 1 - S₁.Y ^ 2 := by nlinarith only [hY_nn, hY_637_num]
      calc (77 / 100 : ℝ) = Real.sqrt ((77 / 100 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt (1 - S₁.Y ^ 2) := Real.sqrt_lt_sqrt (by norm_num) hsq
    have hden_gt : (154 / 100 : ℝ) < Real.sqrt (1 - sin (φ + S₁.a) ^ 2) + Real.sqrt (1 - S₁.Y ^ 2) := by
      linarith only [hrt1_gt, hrt2_gt]
    have hden_pos : 0 < Real.sqrt (1 - sin (φ + S₁.a) ^ 2) + Real.sqrt (1 - S₁.Y ^ 2) := by
      linarith only [hden_gt]
    have hrat : (Real.sqrt (1 - sin (φ + S₁.a) ^ 2) - Real.sqrt (1 - S₁.Y ^ 2)) / s =
        (S₁.Y - sin (φ + S₁.a)) * (S₁.W * S₁.H) /
          (Real.sqrt (1 - sin (φ + S₁.a) ^ 2) + Real.sqrt (1 - S₁.Y ^ 2)) := by
      have hsq1 : Real.sqrt (1 - sin (φ + S₁.a) ^ 2) ^ 2 = 1 - sin (φ + S₁.a) ^ 2 :=
        Real.sq_sqrt (by linarith only [sin_sq_add_cos_sq (φ + S₁.a), sq_nonneg (cos (φ + S₁.a))])
      have hsq2 : Real.sqrt (1 - S₁.Y ^ 2) ^ 2 = 1 - S₁.Y ^ 2 :=
        Real.sq_sqrt (by have hab := abs_lt.mp S₁.hY_abs; nlinarith only [hab.1, hab.2])
      have hnum_eq : (S₁.Y - sin (φ + S₁.a)) * (S₁.W * S₁.H * s) =
          (1 - sin (φ + S₁.a) ^ 2) - (1 - S₁.Y ^ 2) := by
        have hWHs : S₁.W * S₁.H * s = S₁.Y + sin (φ + S₁.a) := by
          rw [← S₁.alpha_eq_WH, ← hs_eq]; exact S₁.hα_eq
        rw [hWHs]; ring
      rw [div_eq_div_iff hs_pos.ne' hden_pos.ne']
      linear_combination hsq1 - hsq2 - hnum_eq
    rw [hcos_eq, hrat] at h1
    have hcf_eq : S₁.c * S₁.f = C * g := by rw [hC_eq]; simp only [g]; ring
    have hnum_lt : (S₁.Y - sin (φ + S₁.a)) * (S₁.W * S₁.H) < (S₁.W * C * g) * (S₁.W * S₁.H) := by
      apply mul_lt_mul_of_pos_right _ (mul_pos S₁.W_pos S₁.H_pos)
      rw [show S₁.W * C * g = S₁.W * (C * g) by ring, ← hcf_eq, ← mul_assoc]
      exact hY_sub_sin_lt
    have hWHCg_pos : 0 < S₁.W * S₁.H * C * g :=
      mul_pos (mul_pos (mul_pos S₁.W_pos S₁.H_pos) hC_pos) hg_pos
    have hdiv_lt : (S₁.Y - sin (φ + S₁.a)) * (S₁.W * S₁.H) /
        (Real.sqrt (1 - sin (φ + S₁.a) ^ 2) + Real.sqrt (1 - S₁.Y ^ 2)) <
        (S₁.W * C * g) * (S₁.W * S₁.H) / (154 / 100) := by
      have hnum_pos : 0 < (S₁.W * C * g) * (S₁.W * S₁.H) :=
        mul_pos (mul_pos (mul_pos S₁.W_pos hC_pos) hg_pos) (mul_pos S₁.W_pos S₁.H_pos)
      calc (S₁.Y - sin (φ + S₁.a)) * (S₁.W * S₁.H) /
              (Real.sqrt (1 - sin (φ + S₁.a) ^ 2) + Real.sqrt (1 - S₁.Y ^ 2))
          < (S₁.W * C * g) * (S₁.W * S₁.H) /
              (Real.sqrt (1 - sin (φ + S₁.a) ^ 2) + Real.sqrt (1 - S₁.Y ^ 2)) :=
            div_lt_div_of_pos_right hnum_lt hden_pos
        _ < (S₁.W * C * g) * (S₁.W * S₁.H) / (154 / 100) :=
            div_lt_div_of_pos_left hnum_pos (by norm_num) hden_gt
    have hW_ratio : S₁.W / (154 / 100) < 83 / 100 := by linarith only [hW₁_1274]
    have h2 : (S₁.W * C * g) * (S₁.W * S₁.H) / (154 / 100) =
        (S₁.W / (154 / 100)) * (S₁.W * S₁.H * C * g) := by ring
    have h3 : (S₁.W / (154 / 100)) * (S₁.W * S₁.H * C * g) <
        (83 / 100) * (S₁.W * S₁.H * C * g) := mul_lt_mul_of_pos_right hW_ratio hWHCg_pos
    linarith only [h1, hdiv_lt, h2, h3]
  -- 对接 `Section6.theorem_N` 完成最终界 `(-X₁) * (1 / (W₁ K₁) + 1 / (-d)) < 1`
  have hN := theorem_N S₁.hm hzm hz_lt
  have hH_eq : S₁.H = (1 - C * (-f_fn (π - z) S₁.m)) / s := by
    unfold ContactSide.H H_fn
    rw [ha_eq, sin_pi_sub, cos_pi_sub]; ring
  have hK_eq : S₁.K = K_fn (π - z) S₁.m := by unfold ContactSide.K; rw [ha_eq]
  have hg_f : g = -f_fn (π - z) S₁.m := by simp only [g, ContactSide.f, ha_eq]
  have hW_div_d : S₁.W / (-d) < q / (s * Q) := by
    have hd_pos : 0 < -d := by linarith only [hd_neg]
    have hsQ_pos : 0 < s * Q := mul_pos hs_pos hQ_pos
    rw [div_lt_div_iff₀ hd_pos hsQ_pos]
    have h1 : -d = 2 * sin φ := by linarith only [hd_eq]
    rw [h1]
    have h2 : S₁.W < 2 * q := by simp only [q]; linarith only [hW₁_1274]
    calc S₁.W * (s * Q) < (2 * q) * (s * Q) := mul_lt_mul_of_pos_right h2 hsQ_pos
      _ = q * (2 * (s * Q)) := by ring
      _ < q * (2 * sin φ) := mul_lt_mul_of_pos_left (by linarith only [hsin_φ_gt]) (by norm_num [q])
  have hcomb : (-S₁.X) * (1 / (S₁.W * S₁.K) + 1 / (-d)) <
      (83 / 100 : ℝ) * S₁.H * C * g * (1 / S₁.K + q / (s * Q)) := by
    have hd_pos : 0 < -d := by linarith only [hd_neg]
    have hWK_pos : 0 < S₁.W * S₁.K := mul_pos S₁.W_pos S₁.K_pos
    have hbracket_pos : 0 < 1 / (S₁.W * S₁.K) + 1 / (-d) :=
      add_pos (one_div_pos.mpr hWK_pos) (one_div_pos.mpr hd_pos)
    have h1 : (-S₁.X) * (1 / (S₁.W * S₁.K) + 1 / (-d)) <
        ((83 / 100 : ℝ) * S₁.W * S₁.H * C * g) * (1 / (S₁.W * S₁.K) + 1 / (-d)) :=
      mul_lt_mul_of_pos_right hnegX_lt hbracket_pos
    have h2 : ((83 / 100 : ℝ) * S₁.W * S₁.H * C * g) * (1 / (S₁.W * S₁.K) + 1 / (-d)) =
        ((83 / 100 : ℝ) * S₁.H * C * g) * (1 / S₁.K + S₁.W / (-d)) := by
      field_simp [S₁.W_pos.ne', S₁.K_pos.ne', hd_pos.ne']
    have h3 : ((83 / 100 : ℝ) * S₁.H * C * g) * (1 / S₁.K + S₁.W / (-d)) <
        ((83 / 100 : ℝ) * S₁.H * C * g) * (1 / S₁.K + q / (s * Q)) := by
      apply mul_lt_mul_of_pos_left _ (mul_pos (mul_pos (mul_pos (by norm_num) S₁.H_pos) hC_pos) hg_pos)
      linarith only [hW_div_d]
    linarith only [h1, h2, h3]
  rw [← hH_eq, ← hK_eq, ← hg_f] at hN
  exact ⟨hX₂_nn, hd_neg, lt_trans hcomb hN⟩

/-- 当 `d > 0` 且 `S₁.f > 0` 时，对接 `Section6.theorem_P`，证毕 `0 < S₁.X` 与 `W₁ f₁ / X₁ + f₁ / K₁ < 1` -/
theorem opposite_contact_pos_d_branch {φ ρ d : ℝ}
    (hρ : π / 2 < ρ) (hφ_lo : -(π / 2) < φ) (hφ_hi : φ < π / 2)
    (hd_eq : d = -2 * sin φ) (hd_pos : 0 < d)
    (S₁ S₂ : ContactSide φ ρ)
    (hWsum : S₁.W + S₂.W = 2 / ρ)
    (hdbal : d = S₁.W * S₁.f + S₂.W * S₂.f)
    (hf₁ : 0 < S₁.f) :
    0 < S₁.X ∧ S₁.W * S₁.f / S₁.X + S₁.f / S₁.K < 1 := by
  have hρ_pos : 0 < ρ := lt_trans (by linarith [Real.pi_pos]) hρ
  have hinv_ρ : 1 / ρ < 637 / 1000 := by
    rw [div_lt_iff₀ hρ_pos]
    have hpi : (314 / 100 : ℝ) < π := by linarith [Real.pi_gt_d2]
    nlinarith
  have h2ρ : 2 / ρ = 2 * (1 / ρ) := by ring
  have hW₁_lt : S₁.W < 1274 / 1000 := by linarith [S₂.W_pos]
  have hY₁_lt : S₁.Y < 637 / 1000 := by linarith [S₁.W_sub_Y, S₂.W_pos]
  -- 由 `f₁ > 0` 得 `a₁ + m₁ < π / 2` 且 `f₁ < cos a₁`
  have ham₁ : S₁.a + S₁.m < π / 2 := by
    by_contra hge; push Not at hge
    have hsm : 0 < sin S₁.m := sin_pos_of_pos_of_lt_pi S₁.hm (by linarith [S₁.m_lt_half_pi, pi_pos])
    have hcam : cos (S₁.a + S₁.m) ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [S₁.ham, pi_pos])
    have : S₁.f ≤ 0 := by
      unfold ContactSide.f f_fn
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos S₁.hm.le hcam) hsm.le
    linarith
  have ha₁_lt : S₁.a < π / 2 := by linarith [S₁.hm]
  have hc₁_pos : 0 < S₁.c := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, S₁.ha], ha₁_lt⟩
  have hf₁_lt_c : S₁.f < S₁.c := f_fn_lt_cos_of_acute S₁.ha S₁.hm ham₁
  -- 两侧只要 `f > 0` 就有 `f < cos a ≤ 1`，因此 `d = W₁ f₁ + W₂ f₂ < (W₁ + W₂) = 2/ρ < 1.274`
  have hf_le1 (S : ContactSide φ ρ) : S.f ≤ 1 := by
    by_cases hfp : 0 < S.f
    · have ham : S.a + S.m < π / 2 := by
        by_contra hge; push Not at hge
        have hsm : 0 < sin S.m := sin_pos_of_pos_of_lt_pi S.hm (by linarith [S.m_lt_half_pi, pi_pos])
        have hcam : cos (S.a + S.m) ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [S.ham, pi_pos])
        have : S.f ≤ 0 := by
          unfold ContactSide.f f_fn
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos S.hm.le hcam) hsm.le
        linarith
      exact (f_fn_lt_cos_of_acute S.ha S.hm ham).le.trans (cos_le_one _)
    · linarith
  have hd_lt : d < 1274 / 1000 := by
    have h1 : S₁.W * S₁.f ≤ S₁.W * 1 := mul_le_mul_of_nonneg_left (hf_le1 S₁) S₁.W_pos.le
    have h2 : S₂.W * S₂.f ≤ S₂.W * 1 := mul_le_mul_of_nonneg_left (hf_le1 S₂) S₂.W_pos.le
    linarith
  have hsin_φ_neg : sin φ < 0 := by linarith
  have hsin_φ_gt : -(637 / 1000) < sin φ := by linarith
  have hφ_neg : φ < 0 := by
    by_contra hge; push Not at hge
    have := sin_nonneg_of_nonneg_of_le_pi hge (by linarith [pi_pos])
    linarith
  have hcos_φ_gt : (77 / 100 : ℝ) < cos φ := by
    have hsc := sin_sq_add_cos_sq φ
    have hcos_pos : 0 < cos φ := cos_pos_of_mem_Ioo ⟨hφ_lo, hφ_hi⟩
    have hsq : (77 / 100 : ℝ) ^ 2 < cos φ ^ 2 := by nlinarith
    nlinarith
  -- `θ = φ + a ∈ (φ, a) ⊂ (-π/2, π/2)`，故 `cos θ ≥ min(c, 0.77)`
  have hcos_θ_ge : min S₁.c (77 / 100) ≤ cos (φ + S₁.a) := by
    by_cases hθ0 : 0 ≤ φ + S₁.a
    · have : cos S₁.a ≤ cos (φ + S₁.a) :=
        cos_le_cos_of_nonneg_of_le_pi hθ0 (by linarith [pi_pos]) (by linarith)
      exact (min_le_left _ _).trans this
    · push Not at hθ0
      have h1 : cos (-(φ + S₁.a)) ≥ cos (-φ) :=
        cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) (by linarith [S₁.ha])
      rw [cos_neg, cos_neg] at h1
      exact (min_le_right _ _).trans (le_trans hcos_φ_gt.le h1)
  have hmin_pos : 0 < min S₁.c (77 / 100) := lt_min hc₁_pos (by norm_num)
  -- 证 `√(1 - Y²) ≥ min(c, 0.77)`（分 `Y < 0` 与 `Y ≥ 0`）
  have hrt_ge : min S₁.c (77 / 100) ≤ Real.sqrt (1 - S₁.Y ^ 2) := by
    by_cases hYn : S₁.Y < 0
    · have hsin_gt : -S₁.Y < sin (φ + S₁.a) := by
        have : 0 < S₁.α * sin S₁.a := mul_pos S₁.hα S₁.s_pos
        linarith [S₁.hα_eq]
      have hsq : cos (φ + S₁.a) ^ 2 < 1 - S₁.Y ^ 2 := by
        have hsc := sin_sq_add_cos_sq (φ + S₁.a)
        nlinarith
      have hcos_nn : 0 ≤ cos (φ + S₁.a) := le_trans hmin_pos.le hcos_θ_ge
      have hrt : cos (φ + S₁.a) ≤ Real.sqrt (1 - S₁.Y ^ 2) := by
        calc cos (φ + S₁.a) = Real.sqrt (cos (φ + S₁.a) ^ 2) := (Real.sqrt_sq hcos_nn).symm
          _ ≤ Real.sqrt (1 - S₁.Y ^ 2) := Real.sqrt_le_sqrt hsq.le
      exact le_trans hcos_θ_ge hrt
    · push Not at hYn
      have hsq : (77 / 100 : ℝ) ^ 2 < 1 - S₁.Y ^ 2 := by nlinarith
      have hrt : (77 / 100 : ℝ) ≤ Real.sqrt (1 - S₁.Y ^ 2) := by
        calc (77 / 100 : ℝ) = Real.sqrt ((77 / 100 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ Real.sqrt (1 - S₁.Y ^ 2) := Real.sqrt_le_sqrt hsq.le
      exact (min_le_right _ _).trans hrt
  have hX_ge2 : 2 * min S₁.c (77 / 100) / S₁.s ≤ S₁.X := by
    have h1 : 2 * min S₁.c (77 / 100) / S₁.s ≤ (cos (φ + S₁.a) + Real.sqrt (1 - S₁.Y ^ 2)) / S₁.s :=
      div_le_div_of_nonneg_right (by linarith) S₁.s_pos.le
    exact le_trans h1 S₁.hX_ge
  have hX_pos : 0 < S₁.X := lt_of_lt_of_le (div_pos (by linarith) S₁.s_pos) hX_ge2
  -- 证 `W₁ * f₁ / X₁ ≤ 0.64 * s * max(1, c / 0.77)` 并对接 `Section6.theorem_P`
  have hWfX : S₁.W * S₁.f / S₁.X ≤ (64 / 100 : ℝ) * S₁.s * max 1 (S₁.c / (77 / 100)) := by
    have h1 : S₁.W * S₁.f / S₁.X ≤ S₁.W * S₁.f / (2 * min S₁.c (77 / 100) / S₁.s) :=
      div_le_div_of_nonneg_left (mul_pos S₁.W_pos hf₁).le (div_pos (by linarith) S₁.s_pos) hX_ge2
    have hratio : S₁.c / min S₁.c (77 / 100) = max 1 (S₁.c / (77 / 100)) := by
      rcases le_total S₁.c (77 / 100) with hle | hge
      · rw [min_eq_left hle, div_self hc₁_pos.ne', max_eq_left (by linarith)]
      · rw [min_eq_right hge, max_eq_right (by linarith)]
    have h2 : S₁.W * S₁.f / (2 * min S₁.c (77 / 100) / S₁.s) =
        (S₁.W / 2) * S₁.s * (S₁.f / min S₁.c (77 / 100)) := by
      field_simp [S₁.s_pos.ne', hmin_pos.ne']
    have h3 : S₁.f / min S₁.c (77 / 100) ≤ S₁.c / min S₁.c (77 / 100) :=
      div_le_div_of_nonneg_right hf₁_lt_c.le hmin_pos.le
    have hmax_pos : 0 < max 1 (S₁.c / (77 / 100)) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    rw [h2] at h1
    rw [hratio] at h3
    have h4 : (S₁.W / 2) * S₁.s ≤ (64 / 100 : ℝ) * S₁.s :=
      mul_le_mul_of_nonneg_right (by linarith) S₁.s_pos.le
    have h5 : (S₁.W / 2) * S₁.s * (S₁.f / min S₁.c (77 / 100)) ≤
        (64 / 100 : ℝ) * S₁.s * max 1 (S₁.c / (77 / 100)) :=
      mul_le_mul h4 h3 (div_nonneg hf₁.le hmin_pos.le) (mul_nonneg (by norm_num) S₁.s_pos.le)
    linarith
  have hP : S₁.K * (1 - (64 / 100 : ℝ) * S₁.s * max 1 (S₁.c / (77 / 100))) > S₁.f :=
    theorem_P S₁.ha S₁.hm ham₁
  have hfK : S₁.f / S₁.K < 1 - (64 / 100 : ℝ) * S₁.s * max 1 (S₁.c / (77 / 100)) := by
    rw [div_lt_iff₀ S₁.K_pos]
    linarith
  exact ⟨hX_pos, by linarith⟩

/-- 第 4.2 节端到端主定理：在双侧异号接触驻点条件下，严格推出 `D'' < 0`（排除任意松弛门）！ -/
theorem opposite_contacts_second_variation_neg {D φ ρ d : ℝ}
    (hD : 0 < D) (hρ : π / 2 < ρ)
    (hφ_lo : -(π / 2) < φ) (hφ_hi : φ < π / 2)
    (hd_eq : d = -2 * sin φ)
    (S₁ S₂ : ContactSide φ ρ)
    (hXsum : S₁.X + S₂.X = D + d)
    (hWsum : S₁.W + S₂.W = 2 / ρ)
    (hdbal : d = S₁.W * S₁.f + S₂.W * S₂.f) :
    (S₁.X * S₁.p + S₂.X * S₂.p) ^ 2 / D -
      ((S₁.X + S₁.W * S₁.K) * S₁.p ^ 2 + (S₂.X + S₂.W * S₂.K) * S₂.p ^ 2) < 0 := by
  refine Audit.both hD hXsum hdbal S₁.W_pos S₂.W_pos S₁.K_pos S₂.K_pos S₁.p_pos S₂.p_pos ?_ ?_
  · constructor
    · intro hX₁
      exact opposite_contact_neg_X_branch hρ hφ_lo hφ_hi hd_eq S₁ S₂ hWsum hdbal hX₁
    · intro hX₂
      exact opposite_contact_neg_X_branch hρ hφ_lo hφ_hi hd_eq S₂ S₁
        (by linarith) (by linarith) hX₂
  · intro hd_pos _ _
    constructor
    · intro hf₁
      exact opposite_contact_pos_d_branch hρ hφ_lo hφ_hi hd_eq hd_pos S₁ S₂ hWsum hdbal hf₁
    · intro hf₂
      exact opposite_contact_pos_d_branch hρ hφ_lo hφ_hi hd_eq hd_pos S₂ S₁
        (by linarith) (by linarith) hf₂

/-! ## 第三部分：第 3.2 节紧致性命脉——半径先验界引理与轴向截面单调性 -/

/-- 第 3.2 节 L110 峰值半径界：显式写明全部几何前提并证毕 `2p ≤ 2D + 4H₀ + M₀` -/
theorem radius_bound_peak {D H₀ M₀ p w₁ w₂ h₁ h₂ x₁ y₁ x₂ y₂ m_pk : ℝ}
    (hp : 0 ≤ p) (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂) (hh₁_le : h₁ ≤ H₀) (hh₂_le : h₂ ≤ H₀)
    (hx₁ : 0 ≤ x₁) (hy₁ : 0 ≤ y₁) (hx₂ : 0 ≤ x₂) (hy₂ : 0 ≤ y₂)
    (hu₁ : x₁ ^ 2 + y₁ ^ 2 = 1) (hu₂ : x₂ ^ 2 + y₂ ^ 2 = 1)
    (hp₁ : p ^ 2 = w₁ ^ 2 + h₁ ^ 2) (hp₂ : p ^ 2 = w₂ ^ 2 + h₂ ^ 2)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hproj₁ : w₁ * x₁ ≤ D + h₁) (hproj₂ : w₂ * x₂ ≤ D + h₂)
    (hpeak : y₁ + y₂ ≤ m_pk) (hM : p * m_pk ≤ M₀) :
    2 * p ≤ 2 * D + 4 * H₀ + M₀ := by
  have hx₁_le1 : x₁ ≤ 1 := by nlinarith
  have hx₂_le1 : x₂ ≤ 1 := by nlinarith
  have h1_le1 : 1 ≤ x₁ + y₁ := by nlinarith
  have h1_le2 : 1 ≤ x₂ + y₂ := by nlinarith
  have hp_le_wh1 : p ≤ w₁ + h₁ := by nlinarith
  have hp_le_wh2 : p ≤ w₂ + h₂ := by nlinarith
  have hpx₁ : p * x₁ ≤ D + 2 * H₀ := by nlinarith
  have hpx₂ : p * x₂ ≤ D + 2 * H₀ := by nlinarith
  have hp_bd1 : p ≤ p * x₁ + p * y₁ := by nlinarith
  have hp_bd2 : p ≤ p * x₂ + p * y₂ := by nlinarith
  have hpy_sum : p * (y₁ + y₂) ≤ M₀ := le_trans (mul_le_mul_of_nonneg_left hpeak hp) hM
  linarith

/-- 第 3.2 节 L110 任意盘半径界：由峰值半径界 `2p ≤ 2D + 4H₀ + M₀` 与穿轴圆幂恒等式证毕
    `2r ≤ 4D + 6H₀ + M₀` -/
theorem radius_bound_any {D H₀ M₀ p r d_x v a b : ℝ}
    (hD : 0 ≤ D) (hH : 0 ≤ H₀) (hp : 0 ≤ p)
    (hpeak : 2 * p ≤ 2 * D + 4 * H₀ + M₀)
    (hdx_nn : 0 ≤ d_x) (hdx_le : d_x ≤ D)
    (hv_nn : 0 ≤ v) (hv_le : v ≤ p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 2 * H₀)
    (hpow : r ^ 2 = d_x ^ 2 + v ^ 2 + a * b) :
    2 * r ≤ 4 * D + 6 * H₀ + M₀ := by
  have hab_le : a * b ≤ H₀ ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hr_le : r ≤ D + p + H₀ := by
    have hsq : r ^ 2 ≤ (D + p + H₀) ^ 2 := by
      have : d_x ^ 2 ≤ D ^ 2 := by nlinarith
      have : v ^ 2 ≤ p ^ 2 := by nlinarith
      nlinarith
    nlinarith
  linarith

/-- 第 3.2 节 L107 轴向截面单调性：若相邻圆盘中心横坐标 `X₁ < X₂`，
    轴上圆幂差 `(x - L₁)(x - R₁) - (x - L₂)(x - R₂) = 2(X₂ - X₁)(x - Cₓ)`，
    且穿轴交点 `Cₓ` 位于两圆严格内部（`Lᵢ < Cₓ < Rᵢ`），则必有 `L₁ < L₂` 且 `R₁ < R₂`。 -/
theorem axial_sections_monotone {X₁ X₂ L₁ R₁ L₂ R₂ Cₓ : ℝ}
    (hX : X₁ < X₂)
    (hL₁ : L₁ < Cₓ) (hR₂ : Cₓ < R₂)
    (hdiff : ∀ x : ℝ, (x - L₁) * (x - R₁) - (x - L₂) * (x - R₂) = 2 * (X₂ - X₁) * (x - Cₓ)) :
    L₁ < L₂ ∧ R₁ < R₂ := by
  constructor
  · have h1 := hdiff L₁
    have hneg : 2 * (X₂ - X₁) * (L₁ - Cₓ) < 0 := by nlinarith
    have hprod_pos : 0 < (L₁ - L₂) * (L₁ - R₂) := by linarith [show (L₁ - L₁) * (L₁ - R₁) = 0 by ring]
    have hL₁_lt_R₂ : L₁ - R₂ < 0 := by linarith
    nlinarith
  · have h2 := hdiff R₂
    have hpos : 0 < 2 * (X₂ - X₁) * (R₂ - Cₓ) := by nlinarith
    have hprod_pos : 0 < (R₂ - L₁) * (R₂ - R₁) := by linarith [show (R₂ - L₂) * (R₂ - R₂) = 0 by ring]
    have hR₂_gt_L₁ : 0 < R₂ - L₁ := by linarith
    nlinarith

/-! ## 第四部分：第 5 节势函数三大断裂环节（同号插值域不变性 + 望远镜主引理 + 小角解析界） -/

/-- 第 5 节 L227 缺失引理（同号插值域不变性）：
    在圆心高度 `Y₀ = sin β`（`|β| < π/2`）与固定相位 `θ` 下，令
    `g(t) = θ - sin t`，上端点角 `ψ₊(t) = g(t) + t`，下端点角 `ψ₋(t) = g(t) - t`。
    若进/出门 `a ≤ b ∈ (0, π)` 均满足上端点严格在上弧 `(-β, π + β)`、
    下端点严格在下弧 `(-π + β, -β)`，则对**全部**插值参数 `t ∈ [a, b]`：
    1. `-π / 2 < g(t) < π / 2`（从而 `cos(g(t)) > 0`，`y(t)` 分母永不爆破）；
    2. 归一化高度 `y(t) = (-sin β - cos t * sin(g(t))) / (sin t * cos(g(t)))` 严格满足 `|y(t)| < 1`。 -/
theorem same_sign_interpolation_domain {θ β a b t : ℝ}
    (hβ_lo : -(π / 2) < β) (hβ_hi : β < π / 2)
    (ha0 : 0 < a) (hb_pi : b < π)
    (ht_lo : a ≤ t) (ht_hi : t ≤ b)
    (hup_a : -β < θ - sin a + a) (hup_b : θ - sin b + b < π + β)
    (hlo_b : -π + β < θ - sin b - b) (hlo_a : θ - sin a - a < -β) :
    -(π / 2) < θ - sin t ∧ θ - sin t < π / 2 ∧
      |(-sin β - cos t * sin (θ - sin t)) / (sin t * cos (θ - sin t))| < 1 := by
  set g := θ - sin t
  -- 1. `u ↦ u - sin u` 与 `u ↦ u + sin u` 在 `ℝ` 上单调非减
  have hsub_mono : Monotone (fun u : ℝ => u - sin u) := by
    apply monotone_of_deriv_nonneg (fun u => ((hasDerivAt_id u).sub (hasDerivAt_sin u)).differentiableAt)
    intro u
    have hd : HasDerivAt (id - sin) (1 - cos u) u :=
      (hasDerivAt_id u).sub (hasDerivAt_sin u)
    rw [hd.deriv]; linarith [cos_le_one u]
  have hadd_mono : Monotone (fun u : ℝ => u + sin u) := by
    apply monotone_of_deriv_nonneg (fun u => ((hasDerivAt_id u).add (hasDerivAt_sin u)).differentiableAt)
    intro u
    have hd : HasDerivAt (id + sin) (1 + cos u) u :=
      (hasDerivAt_id u).add (hasDerivAt_sin u)
    rw [hd.deriv]; linarith [neg_one_le_cos u]
  -- 由单调性立即得 `t` 处上下端点仍严格留在上下圆弧内
  have hup_lo : -β < g + t := by
    have h1 : a - sin a ≤ t - sin t := hsub_mono ht_lo
    simp only [g]; linarith
  have hup_hi : g + t < π + β := by
    have h1 : t - sin t ≤ b - sin b := hsub_mono ht_hi
    simp only [g]; linarith
  have hlo_lo : -π + β < g - t := by
    have h1 : t + sin t ≤ b + sin b := hadd_mono ht_hi
    simp only [g]; linarith
  have hlo_hi : g - t < -β := by
    have h1 : a + sin a ≤ t + sin t := hadd_mono ht_lo
    simp only [g]; linarith
  -- 两式相加即消去 `β`，得 `-π/2 < g < π/2`
  have hg_lo : -(π / 2) < g := by linarith
  have hg_hi : g < π / 2 := by linarith
  have hst : 0 < sin t := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcg : 0 < cos g := cos_pos_of_mem_Ioo ⟨hg_lo, hg_hi⟩
  have hden : 0 < sin t * cos g := mul_pos hst hcg
  -- 证 `sin(g - t) < -sin β < sin(g + t)`，即等价于 `|y(t)| < 1`
  have hsin_gt : -sin β < sin (g + t) := by
    have hneg : sin (-β) = -sin β := sin_neg β
    rw [← hneg]
    by_cases hle : g + t ≤ π / 2
    · exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hle hup_lo
    · push Not at hle
      have h1 : sin (π - (g + t)) = sin (g + t) := sin_pi_sub _
      rw [← h1]
      exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hsin_lt : sin (g - t) < -sin β := by
    have hneg : sin (-β) = -sin β := sin_neg β
    rw [← hneg]
    by_cases hge : -(π / 2) ≤ g - t
    · exact sin_lt_sin_of_lt_of_le_pi_div_two hge (by linarith) hlo_hi
    · push Not at hge
      have h1 : sin (-π - (g - t)) = sin (g - t) := by
        have : -π - (g - t) = -((g - t) + π) := by ring
        rw [this, sin_neg, sin_add_pi]; ring
      rw [← h1]
      exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hsin_add_eq : sin (g + t) = sin g * cos t + cos g * sin t := sin_add g t
  have hsin_sub_eq : sin (g - t) = sin g * cos t - cos g * sin t := sin_sub g t
  refine ⟨hg_lo, hg_hi, ?_⟩
  rw [abs_div, abs_of_pos hden, div_lt_one hden, abs_lt]
  constructor <;> linarith

/-- 第 5 节 L229–238 平衡饱和链数据项（每盘包含半径、入出半角、入出相位与归一化高度） -/
structure SatDisk where
  r : ℝ
  b : ℝ
  a : ℝ
  g_in : ℝ
  g_out : ℝ
  y_in : ℝ
  y_out : ℝ
  hr : 0 < r

/-- 第 5 节 L229–238 望远镜主引理的完整 Lean 形式化：
    给定任意 `N ≥ 1` 盘平衡饱和链，若势函数 `K` 满足：
    - (i) 盘间固定门处换盘不增：`K(b_{i+1}, g, y) ≤ K(a_i, g, y)`；
    - (ii)/(iii) 盘内势不减：`F_K(a_i, g_out, y_out) ≤ F_K(b_i, g_in, y_in)`；
    - 首尾虚拟门极限：首盘入口 `b_1 = π`、末盘出口 `a_N = 0`；
    则链平均轨长总和满足 `∑ r_i (b_i - a_i) ≤ U * D`。 -/
theorem potential_telescope_upper_bound {U : ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    (ds : List SatDisk) (hne : ds ≠ [])
    -- 盘内条件 (ii)/(iii)
    (hdisk : ∀ d ∈ ds, F_K U K d.a d.g_out d.y_out ≤ F_K U K d.b d.g_in d.y_in)
    -- 盘间门接缝与条件 (i)
    (hgate : ∀ i (hi : i + 1 < ds.length),
      let d₁ := ds[i]'(Nat.lt_of_succ_lt hi)
      let d₂ := ds[i + 1]'hi
      d₁.r * sin d₁.a = d₂.r * sin d₂.b ∧
      d₁.g_out = d₂.g_in ∧ d₁.y_out = d₂.y_in ∧
      0 ≤ d₁.r * sin d₁.a ∧
      K d₂.b d₂.g_in d₂.y_in ≤ K d₁.a d₁.g_out d₁.y_out)
    -- 首尾虚拟门半角（首入 `π`，末出 `0`）
    (hstart : (ds.head hne).b = π)
    (hend : (ds.getLast hne).a = 0) :
    let cost := (ds.map (fun d => d.r * (d.b - d.a))).sum
    let dx_start := (ds.head hne).r * cos (ds.head hne).g_in
    let dx_end := (ds.getLast hne).r * cos (ds.getLast hne).g_out
    let dx_mid := ((List.range (ds.length - 1)).map (fun i =>
      if hi : i + 1 < ds.length then
        let d₁ := ds[i]'(Nat.lt_of_succ_lt hi)
        let d₂ := ds[i + 1]'hi
        (d₁.r * cos d₁.a - d₂.r * cos d₂.b) * cos d₁.g_out
      else 0)).sum
    cost ≤ U * (dx_start + dx_mid + dx_end) := by
  -- 用列表归纳证明一般区间望远镜界：`cost ≤ Q_in(head) - Q_out(last) + U * dx_mid`
  have hgen : ∀ (l : List SatDisk) (hl : l ≠ []),
      (∀ d ∈ l, F_K U K d.a d.g_out d.y_out ≤ F_K U K d.b d.g_in d.y_in) →
      (∀ i (hi : i + 1 < l.length),
        let d₁ := l[i]'(Nat.lt_of_succ_lt hi)
        let d₂ := l[i + 1]'hi
        d₁.r * sin d₁.a = d₂.r * sin d₂.b ∧
        d₁.g_out = d₂.g_in ∧ d₁.y_out = d₂.y_in ∧
        0 ≤ d₁.r * sin d₁.a ∧
        K d₂.b d₂.g_in d₂.y_in ≤ K d₁.a d₁.g_out d₁.y_out) →
      (l.map (fun d => d.r * (d.b - d.a))).sum ≤
        (l.head hl).r * ((l.head hl).b + F_K U K (l.head hl).b (l.head hl).g_in (l.head hl).y_in) -
        (l.getLast hl).r * ((l.getLast hl).a + F_K U K (l.getLast hl).a (l.getLast hl).g_out (l.getLast hl).y_out) +
        U * ((List.range (l.length - 1)).map (fun i =>
          if hi : i + 1 < l.length then
            let d₁ := l[i]'(Nat.lt_of_succ_lt hi)
            let d₂ := l[i + 1]'hi
            (d₁.r * cos d₁.a - d₂.r * cos d₂.b) * cos d₁.g_out
          else 0)).sum := by
    intro l
    induction l with
    | nil => intro hl; exact (hl rfl).elim
    | cons d rest ih =>
      intro _ hd hg
      cases rest with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          List.head_cons, List.getLast_singleton, List.length_singleton, Nat.sub_self,
          List.range_zero, mul_zero]
        have h1 := hd d (by simp)
        nlinarith [d.hr]
      | cons d₂ tail =>
        have htail_ne : d₂ :: tail ≠ [] := by simp
        have hd_d : F_K U K d.a d.g_out d.y_out ≤ F_K U K d.b d.g_in d.y_in := hd d (by simp)
        have hd_rest : ∀ x ∈ d₂ :: tail, F_K U K x.a x.g_out x.y_out ≤ F_K U K x.b x.g_in x.y_in :=
          fun x hx => hd x (List.mem_cons_of_mem _ hx)
        have hg_rest : ∀ i (hi : i + 1 < (d₂ :: tail).length),
            let x₁ := (d₂ :: tail)[i]'(Nat.lt_of_succ_lt hi)
            let x₂ := (d₂ :: tail)[i + 1]'hi
            x₁.r * sin x₁.a = x₂.r * sin x₂.b ∧
            x₁.g_out = x₂.g_in ∧ x₁.y_out = x₂.y_in ∧
            0 ≤ x₁.r * sin x₁.a ∧
            K x₂.b x₂.g_in x₂.y_in ≤ K x₁.a x₁.g_out x₁.y_out := by
          intro i hi
          exact hg (i + 1) (by simpa using Nat.succ_lt_succ hi)
        have hih := ih htail_ne hd_rest hg_rest
        have hg0 := hg 0 (by simp)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hg0
        obtain ⟨hsin_eq, hg_eq, hy_eq, hℓ_nn, hK_le⟩ := hg0
        -- 盘 `d` 内部计费
        have hstep_d : d.r * (d.b - d.a) ≤
            d.r * (d.b + F_K U K d.b d.g_in d.y_in) -
            d.r * (d.a + F_K U K d.a d.g_out d.y_out) := by
          nlinarith [d.hr]
        -- 门 `0` 处换盘跃迁（直接调用 `ExactUpper.disk_switch_identity`！）
        have hsw := disk_switch_identity (U := U) (K := K) (ℓ := d.r * sin d.a)
          (r := d.r) (R := d₂.r) (a := d.a) (b := d₂.b) (g := d.g_out) (y := d.y_out)
          rfl hsin_eq.symm
        have hjump : d₂.r * (d₂.b + F_K U K d₂.b d₂.g_in d₂.y_in) -
            d.r * (d.a + F_K U K d.a d.g_out d.y_out) ≤
            U * ((d.r * cos d.a - d₂.r * cos d₂.b) * cos d.g_out) := by
          rw [← hg_eq, ← hy_eq] at hK_le ⊢
          have hK_term : d.r * sin d.a * (K d₂.b d.g_out d.y_out - K d.a d.g_out d.y_out) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hℓ_nn (sub_nonpos.mpr hK_le)
          linarith
        -- 把 `range ((d :: d₂ :: tail).length - 1)` 拆为 `0` 与平移后的 `range ((d₂ :: tail).length - 1)`
        have hrange : ((List.range ((d :: d₂ :: tail).length - 1)).map (fun i =>
            if hi : i + 1 < (d :: d₂ :: tail).length then
              let x₁ := (d :: d₂ :: tail)[i]'(Nat.lt_of_succ_lt hi)
              let x₂ := (d :: d₂ :: tail)[i + 1]'hi
              (x₁.r * cos x₁.a - x₂.r * cos x₂.b) * cos x₁.g_out
            else 0)).sum =
            (d.r * cos d.a - d₂.r * cos d₂.b) * cos d.g_out +
            ((List.range ((d₂ :: tail).length - 1)).map (fun i =>
              if hi : i + 1 < (d₂ :: tail).length then
                let x₁ := (d₂ :: tail)[i]'(Nat.lt_of_succ_lt hi)
                let x₂ := (d₂ :: tail)[i + 1]'hi
                (x₁.r * cos x₁.a - x₂.r * cos x₂.b) * cos x₁.g_out
              else 0)).sum := by
          have hlen : (d :: d₂ :: tail).length - 1 = ((d₂ :: tail).length - 1) + 1 := by simp
          rw [hlen, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
          have h0 : (if hi : 0 + 1 < (d :: d₂ :: tail).length then
              let x₁ := (d :: d₂ :: tail)[0]'(Nat.lt_of_succ_lt hi)
              let x₂ := (d :: d₂ :: tail)[0 + 1]'hi
              (x₁.r * cos x₁.a - x₂.r * cos x₂.b) * cos x₁.g_out
            else 0) = (d.r * cos d.a - d₂.r * cos d₂.b) * cos d.g_out := by simp
          rw [h0]
          congr 1
          congr 1
          apply List.map_congr_left
          intro i _
          simp only [Function.comp_apply]
          by_cases hi : i + 1 < (d₂ :: tail).length
          · have hi' : i + 1 + 1 < (d :: d₂ :: tail).length := by simpa using Nat.succ_lt_succ hi
            simp only [dite_eq_left hi, dite_eq_left hi', List.getElem_cons_succ]
          · have hi' : ¬ (i + 1 + 1 < (d :: d₂ :: tail).length) := by simpa using hi
            simp only [dite_eq_right hi, dite_eq_right hi']
        rw [hrange]
        simp only [List.map_cons, List.sum_cons, List.head_cons,
          List.getLast_cons htail_ne] at hih ⊢
        linarith
  have hmain := hgen ds hne hdisk hgate
  have hQ_start : (ds.head hne).r *
      ((ds.head hne).b + F_K U K (ds.head hne).b (ds.head hne).g_in (ds.head hne).y_in) =
      U * ((ds.head hne).r * cos (ds.head hne).g_in) := by
    unfold F_K; rw [hstart, cos_pi, sin_pi]; ring
  have hQ_end : (ds.getLast hne).r *
      ((ds.getLast hne).a + F_K U K (ds.getLast hne).a (ds.getLast hne).g_out (ds.getLast hne).y_out) =
      -(U * ((ds.getLast hne).r * cos (ds.getLast hne).g_out)) := by
    unfold F_K; rw [hend, cos_zero, sin_zero]; ring
  dsimp only
  linarith

/-- 第 10 节 L488–492 小角换号解析补证（`0 < b ≤ 0.02`，绕开 `asym.py` / `cert.py` 的盒搜索区间 `[0.02, L]`）：
    在 `α + sin α = b - sin b`、`z' = -z - (b - α)` 及证书包络
    `K₀(z) - 1 - U sin z > 0.004`、`K₀(z') < 3`、`0 ≤ U ≤ 1.6` 下，
    无任何数值细分，直接解析证毕 `F₀(b, z) - F₀(α, z') > 0`。 -/
theorem small_angle_switch_contact_pos {U b α z z' : ℝ} {K0 : ℝ → ℝ}
    (hb0 : 0 < b) (hb1 : b ≤ 2 / 100)
    (hα0 : 0 ≤ α) (hα_eq : α + sin α = b - sin b)
    (hz' : z' = -z - (b - α))
    (hU0 : 0 ≤ U) (hU1 : U ≤ 16 / 10)
    (hK_lo : 4 / 1000 < K0 z - 1 - U * sin z)
    (hK_hi : K0 z' < 3) :
    0 < F_0 U K0 b z - F_0 U K0 α z' := by
  -- 1. 精确恒等式：`F₀(b, z) - F₀(α, z') = sin b * (K₀ z - 1 - U sin z) - sin α * (K₀ z' + 1 + U sin z')`
  have hid : F_0 U K0 b z - F_0 U K0 α z' =
      sin b * (K0 z - 1 - U * sin z) - sin α * (K0 z' + 1 + U * sin z') := by
    unfold F_0
    have hcid := switch_cos_diff_identity hz'
    have hba : b - α = sin b + sin α := by linarith
    linear_combination U * hcid - hba
  rw [hid]
  -- 2. 由 `sin b ≥ b - b³ / 6` 得 `sin b ≥ 0.99 * b` 且 `b - sin b ≤ b³ / 6`
  have hsin_b_ge : b - b ^ 3 / 6 ≤ sin b := (Real.sin_gt_sub_cube hb0).le
  have hb2 : b ^ 2 ≤ (2 / 100 : ℝ) ^ 2 := by nlinarith
  have hsin_b_099 : (99 / 100 : ℝ) * b ≤ sin b := by
    have : b ^ 3 / 6 ≤ (1 / 100) * b := by
      have h1 : b ^ 3 = b * b ^ 2 := by ring
      nlinarith
    linarith
  -- 3. 由 `sin α ≤ α` 与 `α + sin α = b - sin b ≤ b³ / 6` 得 `sin α ≤ b³ / 12`
  have hsin_α_le_α : sin α ≤ α := Real.sin_le hα0
  have hsin_α_le : sin α ≤ b ^ 3 / 12 := by linarith
  have hsin_α_nn : 0 ≤ sin α := by
    have hα_le_b : α ≤ b := by
      have : 0 ≤ sin b := sin_nonneg_of_nonneg_of_le_pi hb0.le (by linarith [Real.pi_gt_three])
      have : 0 ≤ sin α := by
        by_contra hneg; push Not at hneg
        have : π < α := by
          by_contra hle; push Not at hle
          exact hneg.not_ge (sin_nonneg_of_nonneg_of_le_pi hα0 hle)
        have h1 : α + sin α ≥ π - 1 := by linarith [neg_one_le_sin α]
        have h2 : b - sin b ≤ b := by linarith
        linarith [Real.pi_gt_three]
      linarith
    exact sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith [Real.pi_gt_three])
  -- 4. 合并上下界
  have hterm1 : (99 / 100 : ℝ) * (4 / 1000) * b < sin b * (K0 z - 1 - U * sin z) := by
    have h1 : (99 / 100 : ℝ) * (4 / 1000) * b < ((99 / 100 : ℝ) * b) * (K0 z - 1 - U * sin z) := by
      have : 0 < (99 / 100 : ℝ) * b := by positivity
      nlinarith
    have h2 : ((99 / 100 : ℝ) * b) * (K0 z - 1 - U * sin z) ≤ sin b * (K0 z - 1 - U * sin z) :=
      mul_le_mul_of_nonneg_right hsin_b_099 (by linarith)
    linarith
  have hK_hi_bound : K0 z' + 1 + U * sin z' ≤ 6 := by
    have : sin z' ≤ 1 := sin_le_one z'
    nlinarith
  have hterm2 : sin α * (K0 z' + 1 + U * sin z') ≤ b ^ 3 / 2 := by
    calc sin α * (K0 z' + 1 + U * sin z')
        ≤ sin α * 6 := mul_le_mul_of_nonneg_left hK_hi_bound hsin_α_nn
      _ ≤ (b ^ 3 / 12) * 6 := by linarith
      _ = b ^ 3 / 2 := by ring
  have hb3_lt : b ^ 3 / 2 < (99 / 100 : ℝ) * (4 / 1000) * b := by
    have h1 : b ^ 3 = b * b ^ 2 := by ring
    nlinarith
  linarith

/-! ## 公理核验（全部仅允许标准公理 `[propext, Classical.choice, Quot.sound]`） -/

#print axioms counterexample_paper_L185_axial_claim
#print axioms counterexample_radius_bound_without_center_box
#print axioms m_lt_pi_div_two_of_balance
#print axioms abs_f_fn_lt_pi_div_two
#print axioms msK_identity_all
#print axioms H_fn_pos_all
#print axioms K_fn_pos_all
#print axioms opposite_contact_not_both_neg_X
#print axioms opposite_contact_neg_X_branch
#print axioms opposite_contact_pos_d_branch
#print axioms opposite_contacts_second_variation_neg
#print axioms radius_bound_peak
#print axioms radius_bound_any
#print axioms axial_sections_monotone
#print axioms same_sign_interpolation_domain
#print axioms potential_telescope_upper_bound
#print axioms small_angle_switch_contact_pos

end DT.UpperRedTeam
