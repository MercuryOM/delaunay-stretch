import PathBase

/-!
# Lean19G：精确曲线性质一的凹凸切线支配证明

本模块严格对应《精确上界证明.md》§3 性质一的凹凸切线论证，在命名空间 `DT.Path19` 下
完全形式化（零 `sorry`、零 `admit`、零 `native_decide`、零自定义公理）：

1. **精确函数 `b0` 及其一、二阶导数与 `StripODE` 对接**：
   - 定义 `b0 U z x`、`b0Deriv U z x`、`b0Deriv2 U z x`；
   - 直接证明 `hasDerivAt_b0` 与 `hasDerivAt_b0Deriv`（无需把二阶导公式作为假设）；
   - 证明切线截距恒等式 `b0_tangent_intercept_eq_odeK0`：
     `b0 U z x - x * b0Deriv U z x = DT.odeK0 U z x`；
   - 证明 `b0_zero`：`b0 U z 0 = 1 + U * sin z`。
2. **二阶导分子二次式 `DT.odeDen U z` 的凸性与自适应拐点切分**：
   - 证明 `odeDen_quad_eq`、`odeDen_leading_pos`、`odeDen_at_one` 与 `convexOn_odeDen`；
   - 证明论文参数下 `U * cos z > 1` 从而 `DT.odeDen U z 1 < 0`
     （覆盖 `z ∈ [-0.891, 0.891]` 与 `z ∈ [-0.891, X]`）；
   - **不预先假设凹凸分段已选好**：由 `DT.odeDen U z ξ < 0` 与 `DT.odeDen U z 1 < 0`
     加上凸性与介值定理，自动证出存在 `r ∈ [0, ξ]`，使 `DT.odeDen ≥ 0` 于 `[0, r)`
     且 `DT.odeDen ≤ 0` 于 `[r, 1]`（当 `DT.odeDen U z 0 > 0` 时进一步有 `r ∈ (0, ξ)`、
     `DT.odeDen U z r = 0` 且 `DT.odeDen ≥ 0` 于 `[0, r]`）。
3. **一般凸/凹切线支配微积分引理**：
   - `nonneg_of_convex_tangent_on_Ico`（凹段切线位于曲线上方）；
   - `nonneg_of_concave_on_Icc`（凸段两端非负推出整段非负，使用中值定理）。
4. **全区间切线支配主定理（直接衔接 H 组输入）**：
   - `b0_tangent_dom_of_local`（一般局部事实版）；
   - `b0_tangent_dom_of_odeK0`（直接代入 `DT.odeK0` 与 `-b0Deriv`）；
   - `b0_tangent_dom_paper`（论文 §3 明确参数与 `0.004` 正余量版）；
   - `b0_tangent_dom_paper_dottie`（用 `dottie_X_bounds` 衔接 `[-0.891, X]`）。
-/

open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper

namespace DT.Path19
noncomputable section

/-! ## 1. `b0` 及其一、二阶导数与 `DT.odeK0` / `DT.odeDen` 的精确关系 -/

/-- 论文 §3 性质一中的函数 `b_0(x, z) = (1 - U x cos z) / √(1 - x²) + U √(1 - x²) sin z`。 -/
def b0 (U z x : ℝ) : ℝ :=
  (1 - U * x * cos z) / sqrt (1 - x ^ 2) + U * sqrt (1 - x ^ 2) * sin z

/-- `b0 U z` 对 `x` 的一阶导数。 -/
def b0Deriv (U z x : ℝ) : ℝ :=
  (x - U * cos z - U * x * (1 - x ^ 2) * sin z) / (sqrt (1 - x ^ 2)) ^ 3

/-- `b0 U z` 对 `x` 的二阶导数，分子精确等于 `StripODE.lean` 的 `DT.odeDen U z x`。 -/
def b0Deriv2 (U z x : ℝ) : ℝ :=
  DT.odeDen U z x / (sqrt (1 - x ^ 2)) ^ 5

@[simp]
theorem b0_zero (U z : ℝ) : b0 U z 0 = 1 + U * sin z := by
  unfold b0
  norm_num

/-- `x ∈ (-1, 1)` 上 `√(1 - x²)` 的导数。 -/
private theorem hasDerivAt_sqrt_one_sub_sq {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t : ℝ => sqrt (1 - t ^ 2)) (-x / sqrt (1 - x ^ 2)) x := by
  have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hs : 0 < sqrt (1 - x ^ 2) := sqrt_pos.mpr hpos
  have hd_in : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * x) x := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x)
    exact ((hasDerivAt_const x (1 : ℝ)).sub h1).congr_deriv (by ring)
  exact (hd_in.sqrt hpos.ne').congr_deriv (by field_simp [hs.ne'])

/-- 证明 `b0 U z` 在 `(-1, 1)` 上的精确一阶导数公式。 -/
theorem hasDerivAt_b0 (U z : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (b0 U z) (b0Deriv U z x) x := by
  have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hs : 0 < sqrt (1 - x ^ 2) := sqrt_pos.mpr hpos
  have hsq : sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := sq_sqrt hpos.le
  have hd_sqrt := hasDerivAt_sqrt_one_sub_sq hx
  have hd_num : HasDerivAt (fun t : ℝ => 1 - U * t * cos z) (-U * cos z) x := by
    have hlin : HasDerivAt (fun t : ℝ => U * t * cos z) (U * 1 * cos z) x :=
      ((hasDerivAt_id' x).const_mul U).mul_const (cos z)
    exact ((hasDerivAt_const x (1 : ℝ)).sub hlin).congr_deriv (by ring)
  have hd1 := hd_num.div hd_sqrt hs.ne'
  have hd2 := (hd_sqrt.const_mul U).mul_const (sin z)
  have hd := hd1.add hd2
  refine hd.congr_deriv ?_
  unfold b0Deriv
  have hcube : sqrt (1 - x ^ 2) ^ 3 = (1 - x ^ 2) * sqrt (1 - x ^ 2) := by
    calc sqrt (1 - x ^ 2) ^ 3 = sqrt (1 - x ^ 2) ^ 2 * sqrt (1 - x ^ 2) := by ring
      _ = (1 - x ^ 2) * sqrt (1 - x ^ 2) := by rw [hsq]
  rw [hcube]
  field_simp [hs.ne', hpos.ne']
  rw [hsq]
  ring

/-- 证明 `b0 U z` 在 `(-1, 1)` 上的精确二阶导数公式：`b0'' = odeDen / (1 - x²)^(5/2)`。 -/
theorem hasDerivAt_b0Deriv (U z : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (b0Deriv U z) (b0Deriv2 U z x) x := by
  have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hs : 0 < sqrt (1 - x ^ 2) := sqrt_pos.mpr hpos
  have hsq : sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := sq_sqrt hpos.le
  have hd_sqrt := hasDerivAt_sqrt_one_sub_sq hx
  have hd_poly : HasDerivAt (fun t : ℝ => U * t * (1 - t ^ 2) * sin z)
      (U * (1 - 3 * x ^ 2) * sin z) x := by
    have h1 : HasDerivAt (fun t : ℝ => U * t) U x := by
      simpa using (hasDerivAt_id' x).const_mul U
    have h2 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * x) x := by
      have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x)
      exact ((hasDerivAt_const x (1 : ℝ)).sub hp).congr_deriv (by ring)
    exact ((h1.mul h2).mul_const (sin z)).congr_deriv (by ring)
  have hd_num : HasDerivAt (fun t : ℝ => t - U * cos z - U * t * (1 - t ^ 2) * sin z)
      (1 - U * (1 - 3 * x ^ 2) * sin z) x := by
    have hlin : HasDerivAt (fun t : ℝ => t - U * cos z) 1 x :=
      ((hasDerivAt_id' x).sub (hasDerivAt_const x (U * cos z))).congr_deriv (by ring)
    exact (hlin.sub hd_poly).congr_deriv (by ring)
  have hd_den : HasDerivAt (fun t : ℝ => (sqrt (1 - t ^ 2)) ^ 3)
      (3 * (sqrt (1 - x ^ 2)) ^ 2 * (-x / sqrt (1 - x ^ 2))) x := by
    simpa using hd_sqrt.fun_pow 3
  have hd := hd_num.div hd_den (pow_ne_zero 3 hs.ne')
  refine hd.congr_deriv ?_
  unfold b0Deriv2 DT.odeDen
  have hcube : sqrt (1 - x ^ 2) ^ 3 = (1 - x ^ 2) * sqrt (1 - x ^ 2) := by
    calc sqrt (1 - x ^ 2) ^ 3 = sqrt (1 - x ^ 2) ^ 2 * sqrt (1 - x ^ 2) := by ring
      _ = (1 - x ^ 2) * sqrt (1 - x ^ 2) := by rw [hsq]
  have hfifth : sqrt (1 - x ^ 2) ^ 5 = (1 - x ^ 2) ^ 2 * sqrt (1 - x ^ 2) := by
    calc sqrt (1 - x ^ 2) ^ 5 = (sqrt (1 - x ^ 2) ^ 2) ^ 2 * sqrt (1 - x ^ 2) := by ring
      _ = (1 - x ^ 2) ^ 2 * sqrt (1 - x ^ 2) := by rw [hsq]
  have hsixth : sqrt (1 - x ^ 2) ^ 6 = (1 - x ^ 2) ^ 3 := by
    calc sqrt (1 - x ^ 2) ^ 6 = (sqrt (1 - x ^ 2) ^ 2) ^ 3 := by ring
      _ = (1 - x ^ 2) ^ 3 := by rw [hsq]
  rw [show ((sqrt (1 - x ^ 2)) ^ 3) ^ 2 = (sqrt (1 - x ^ 2)) ^ 6 by ring,
      hsixth, hfifth, hcube, hsq]
  field_simp [hs.ne', hpos.ne']
  rw [hsq]
  ring

/-- 切线在 `x = 0` 的截距恒等于 `StripODE.lean` 中的 `DT.odeK0 U z x`。 -/
theorem b0_tangent_intercept_eq_odeK0 (U z : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    b0 U z x - x * b0Deriv U z x = DT.odeK0 U z x := by
  have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hs : 0 < sqrt (1 - x ^ 2) := sqrt_pos.mpr hpos
  have hsq : sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := sq_sqrt hpos.le
  unfold b0 b0Deriv DT.odeK0
  have hcube : sqrt (1 - x ^ 2) ^ 3 = (1 - x ^ 2) * sqrt (1 - x ^ 2) := by
    calc sqrt (1 - x ^ 2) ^ 3 = sqrt (1 - x ^ 2) ^ 2 * sqrt (1 - x ^ 2) := by ring
      _ = (1 - x ^ 2) * sqrt (1 - x ^ 2) := by rw [hsq]
  rw [hcube]
  field_simp [hs.ne', hpos.ne']
  rw [hsq]
  ring

/-! ## 2. 二次分子 `DT.odeDen U z` 的凸性、端点负性与自动拐点切分 -/

/-- `DT.odeDen U z x` 的标准二次式展开。 -/
theorem odeDen_quad_eq (U z x : ℝ) :
    DT.odeDen U z x = (2 + U * sin z) * x ^ 2 - 3 * U * cos z * x + (1 - U * sin z) := by
  unfold DT.odeDen
  ring

/-- 当 `0 ≤ U < 2` 时，二次式首项系数 `2 + U * sin z` 严格为正。 -/
theorem odeDen_leading_pos {U z : ℝ} (hU0 : 0 ≤ U) (hU2 : U < 2) :
    0 < 2 + U * sin z := by
  have hs : -1 ≤ sin z := neg_one_le_sin z
  nlinarith

/-- 在 `x = 1` 处的二次式取值：`3 * (1 - U * cos z)`。 -/
theorem odeDen_at_one (U z : ℝ) :
    DT.odeDen U z 1 = 3 * (1 - U * cos z) := by
  unfold DT.odeDen
  ring

/-- 只要 `1 < U * cos z`，二次式在 `x = 1` 处严格为负。 -/
theorem odeDen_at_one_neg_of_cos {U z : ℝ} (h : 1 < U * cos z) :
    DT.odeDen U z 1 < 0 := by
  rw [odeDen_at_one]
  linarith

/-- 论文 §3 数值界：`cos(0.891) > 0.6286`（直接复用 `Lean17J.cosLo10_le_cos`）。 -/
theorem cos_891_gt : (6286 / 10000 : ℝ) < cos (891 / 1000 : ℝ) := by
  have h := cosLo10_le_cos (891 / 1000 : ℝ)
  have hnum : (6286 / 10000 : ℝ) < cosLo10 (891 / 1000 : ℝ) := by
    unfold cosLo10 cosHi8 cosLo6
    norm_num
  linarith

/-- 对 `U ≥ UWideLo`、`z ∈ [-0.891, 0.891]`，严格有 `1 < U * cos z`。 -/
theorem one_lt_U_mul_cos_of_paper {U z : ℝ}
    (hU : UWideLo ≤ U) (hz : z ∈ Icc (-891 / 1000 : ℝ) (891 / 1000)) :
    1 < U * cos z := by
  have hcos_ge : cos (891 / 1000 : ℝ) ≤ cos z := by
    have habs : |z| ≤ 891 / 1000 := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have h1 : cos (891 / 1000 : ℝ) ≤ cos |z| :=
      cos_le_cos_of_nonneg_of_le_pi (abs_nonneg z) (by linarith [Real.pi_gt_three]) habs
    simpa [cos_abs] using h1
  have hcos_gt : (6286 / 10000 : ℝ) < cos z := lt_of_lt_of_le cos_891_gt hcos_ge
  have hU_gt : (15934 / 10000 : ℝ) < U := by
    have : (15934 / 10000 : ℝ) < UWideLo := by unfold UWideLo; norm_num
    linarith
  nlinarith

/-- 论文参数下二阶导分子在 `x = 1` 处严格为负。 -/
theorem odeDen_at_one_neg_paper {U z : ℝ}
    (hU : UWideLo ≤ U) (hz : z ∈ Icc (-891 / 1000 : ℝ) (891 / 1000)) :
    DT.odeDen U z 1 < 0 :=
  odeDen_at_one_neg_of_cos (one_lt_U_mul_cos_of_paper hU hz)

/-- 当首项系数 `2 + U * sin z ≥ 0` 时，`DT.odeDen U z` 在整个 `ℝ` 上是凸函数。 -/
theorem convexOn_odeDen {U z : ℝ} (hlead : 0 ≤ 2 + U * sin z) :
    ConvexOn ℝ univ (DT.odeDen U z) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul, odeDen_quad_eq]
  have hdiff :
      a * ((2 + U * sin z) * x ^ 2 - 3 * U * cos z * x + (1 - U * sin z)) +
        b * ((2 + U * sin z) * y ^ 2 - 3 * U * cos z * y + (1 - U * sin z)) -
        ((2 + U * sin z) * (a * x + b * y) ^ 2 -
          3 * U * cos z * (a * x + b * y) + (1 - U * sin z)) =
        (2 + U * sin z) * a * b * (x - y) ^ 2 := by
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq]
    ring
  have hnn : 0 ≤ (2 + U * sin z) * a * b * (x - y) ^ 2 := by positivity
  linarith

/-- `DT.odeDen U z` 是关于 `x` 的连续函数。 -/
theorem continuous_odeDen (U z : ℝ) : Continuous (DT.odeDen U z) := by
  unfold DT.odeDen
  fun_prop

/-- 凸函数在两点均 `≤ 0`（或均 `< 0`）时，在闭区间上保持 `≤ 0`（或 `< 0`）。 -/
private theorem convexOn_nonpos_on_Icc {q : ℝ → ℝ} (hconv : ConvexOn ℝ univ q)
    {a b : ℝ} (ha : q a ≤ 0) (hb : q b ≤ 0) :
    ∀ x ∈ Icc a b, q x ≤ 0 := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hgt
  · exact ha
  · rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · exact hb
    · have hlen : 0 < b - a := by linarith
      set t : ℝ := (x - a) / (b - a)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) hlen.le
      have ht1 : 0 ≤ 1 - t := by
        dsimp only [t]; rw [sub_nonneg, div_le_one hlen]; linarith
      have hcomb : (1 - t) * a + t * b = x := by
        dsimp only [t]; field_simp [hlen.ne']; ring
      have hineq := hconv.2 (mem_univ a) (mem_univ b) ht1 ht0 (by ring)
      simp only [smul_eq_mul, hcomb] at hineq
      nlinarith

/-- 若凸二次式在 `ξ` 和 `1` 处均严格为负，则在整段 `[ξ, 1]` 上严格为负。 -/
theorem odeDen_neg_on_Icc {U z ξ : ℝ}
    (hlead : 0 ≤ 2 + U * sin z)
    (hneg_xi : DT.odeDen U z ξ < 0) (hneg_one : DT.odeDen U z 1 < 0) :
    ∀ x ∈ Icc ξ 1, DT.odeDen U z x < 0 := by
  have hconv := convexOn_odeDen hlead
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hgt
  · exact hneg_xi
  · rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · exact hneg_one
    · have hlen : 0 < 1 - ξ := by linarith
      set t : ℝ := (x - ξ) / (1 - ξ)
      have ht_pos : 0 < t := div_pos (by linarith) hlen
      have ht1 : 0 ≤ 1 - t := by
        dsimp only [t]; rw [sub_nonneg, div_le_one hlen]; linarith
      have hcomb : (1 - t) * ξ + t * 1 = x := by
        dsimp only [t]; field_simp [hlen.ne']; ring
      have hineq := hconv.2 (mem_univ ξ) (mem_univ (1 : ℝ)) ht1 ht_pos.le (by ring)
      simp only [smul_eq_mul, hcomb] at hineq
      nlinarith

/-- 若凸二次式在 `ξ` 和 `1` 处严格负，则在 `[ξ, 1)` 上 `b0Deriv2` 严格负。 -/
theorem b0Deriv2_neg_on_tail {U z ξ : ℝ}
    (hlead : 0 ≤ 2 + U * sin z)
    (hξ : ξ ∈ Ico (0 : ℝ) 1)
    (hneg_xi : DT.odeDen U z ξ < 0) (hneg_one : DT.odeDen U z 1 < 0) :
    ∀ x ∈ Ico ξ 1, b0Deriv2 U z x < 0 := by
  intro x hx
  unfold b0Deriv2
  have hden_neg : DT.odeDen U z x < 0 :=
    odeDen_neg_on_Icc hlead hneg_xi hneg_one x ⟨hx.1, hx.2.le⟩
  have hpos : 0 < 1 - x ^ 2 := by nlinarith [hξ.1, hx.1, hx.2]
  have hs_pos : 0 < (sqrt (1 - x ^ 2)) ^ 5 := pow_pos (sqrt_pos.mpr hpos) 5
  exact div_neg_of_neg_of_pos hden_neg hs_pos

/-- **自动拐点切分定理**（不假设凹凸分段已选好）：
    由凸二次式在 `ξ` 和 `1` 处严格负，自动证出存在 `r ∈ [0, ξ]` 使
    （要么 `r = 0`，要么 `[0, r]` 上 `odeDen ≥ 0`），且 `[r, 1]` 上 `odeDen ≤ 0`。
    当 `odeDen 0 > 0` 时，进一步有 `r ∈ (0, ξ)` 且 `odeDen r = 0`。 -/
theorem exists_inflection_split {U z ξ : ℝ}
    (hlead : 0 ≤ 2 + U * sin z)
    (hξ : ξ ∈ Ico (0 : ℝ) 1)
    (hneg_xi : DT.odeDen U z ξ < 0) (hneg_one : DT.odeDen U z 1 < 0) :
    ∃ r ∈ Icc (0 : ℝ) ξ,
      (r = 0 ∨ ∀ x ∈ Icc (0 : ℝ) r, 0 ≤ DT.odeDen U z x) ∧
      (∀ x ∈ Icc r 1, DT.odeDen U z x ≤ 0) := by
  have hconv := convexOn_odeDen hlead
  by_cases h0 : DT.odeDen U z 0 ≤ 0
  · refine ⟨0, ⟨le_rfl, hξ.1⟩, Or.inl rfl, ?_⟩
    intro x hx
    by_cases hle : x ≤ ξ
    · exact convexOn_nonpos_on_Icc hconv h0 hneg_xi.le x ⟨hx.1, hle⟩
    · exact (odeDen_neg_on_Icc hlead hneg_xi hneg_one x ⟨by linarith, hx.2⟩).le
  · push Not at h0
    have hmem : (0 : ℝ) ∈ Icc (DT.odeDen U z ξ) (DT.odeDen U z 0) :=
      ⟨hneg_xi.le, h0.le⟩
    obtain ⟨r, hr, hqr⟩ :=
      intermediate_value_Icc' hξ.1 (continuous_odeDen U z).continuousOn hmem
    have hr_lt_xi : r < ξ := by
      rcases eq_or_lt_of_le hr.2 with rfl | hlt
      · linarith
      · exact hlt
    refine ⟨r, hr, Or.inr ?_, ?_⟩
    · intro x hx
      rcases eq_or_lt_of_le hx.2 with rfl | hlt
      · exact hqr.ge
      · have hlen : 0 < ξ - x := by linarith
        set t : ℝ := (r - x) / (ξ - x)
        have ht0 : 0 ≤ t := div_nonneg (by linarith) hlen.le
        have ht1_pos : 0 < 1 - t := by
          dsimp only [t]
          rw [sub_pos, div_lt_one hlen]
          linarith
        have hcomb : (1 - t) * x + t * ξ = r := by
          dsimp only [t]; field_simp [hlen.ne']; ring
        have hineq := hconv.2 (mem_univ x) (mem_univ ξ) ht1_pos.le ht0 (by ring)
        simp only [smul_eq_mul, hcomb, hqr] at hineq
        nlinarith
    · intro x hx
      by_cases hle : x ≤ ξ
      · exact convexOn_nonpos_on_Icc hconv hqr.le hneg_xi.le x ⟨hx.1, hle⟩
      · exact (odeDen_neg_on_Icc hlead hneg_xi hneg_one x ⟨by linarith, hx.2⟩).le

/-! ## 3. 一般凹凸切线支配微积分引理 -/

/-- 在凹段 `[r, 1)` 上（即 `g = L - f` 满足 `g'' ≥ 0`），切点 `ξ ∈ [r, 1)` 处
    `g ξ = 0`、`g' ξ = 0` 推出整段 `[r, 1)` 上 `g ≥ 0`。 -/
theorem nonneg_of_convex_tangent_on_Ico {g g' g'' : ℝ → ℝ} {r ξ : ℝ}
    (hrξ : r ≤ ξ) (hξ1 : ξ < 1)
    (hg : ∀ x ∈ Ico r 1, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Ico r 1, HasDerivAt g' (g'' x) x)
    (hg''_nn : ∀ x ∈ Ico r 1, 0 ≤ g'' x)
    (h0 : g ξ = 0) (h0' : g' ξ = 0) :
    ∀ x ∈ Ico r 1, 0 ≤ g x := by
  have hg'_mono : MonotoneOn g' (Ico r 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico r 1)
    · exact fun x hx => (hg' x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hg' x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hg' x hx').deriv]
      exact hg''_nn x hx'
  intro x hx
  rcases le_total x ξ with hle | hge
  · have hanti : AntitoneOn g (Icc x ξ) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc x ξ)
      · exact fun t ht => (hg t ⟨le_trans hx.1 ht.1, lt_of_le_of_lt ht.2 hξ1⟩).continuousAt.continuousWithinAt
      · exact fun t ht =>
          (hg t (by
            have ht' := interior_subset ht
            exact ⟨le_trans hx.1 ht'.1, lt_of_le_of_lt ht'.2 hξ1⟩)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' := interior_subset ht
        have htm : t ∈ Ico r 1 := ⟨le_trans hx.1 ht'.1, lt_of_le_of_lt ht'.2 hξ1⟩
        rw [(hg t htm).deriv]
        have := hg'_mono htm ⟨hrξ, hξ1⟩ ht'.2
        linarith
    have := hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    linarith
  · have hmono : MonotoneOn g (Icc ξ x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc ξ x)
      · exact fun t ht => (hg t ⟨le_trans hrξ ht.1, lt_of_le_of_lt ht.2 hx.2⟩).continuousAt.continuousWithinAt
      · exact fun t ht =>
          (hg t (by
            have ht' := interior_subset ht
            exact ⟨le_trans hrξ ht'.1, lt_of_le_of_lt ht'.2 hx.2⟩)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' := interior_subset ht
        have htm : t ∈ Ico r 1 := ⟨le_trans hrξ ht'.1, lt_of_le_of_lt ht'.2 hx.2⟩
        rw [(hg t htm).deriv]
        have := hg'_mono ⟨hrξ, hξ1⟩ htm ht'.1
        linarith
    have := hmono ⟨le_rfl, hge⟩ ⟨hge, le_rfl⟩ hge
    linarith

/-- 在凸段 `[0, r]` 上（即 `g = L - f` 满足 `g'' ≤ 0`），两端 `g 0 ≥ 0` 与 `g r ≥ 0`
    推出整段 `[0, r]` 上 `g ≥ 0`（使用中值定理，简洁无依赖）。 -/
theorem nonneg_of_concave_on_Icc {g g' g'' : ℝ → ℝ} {r : ℝ}
    (hr : 0 ≤ r)
    (hg : ∀ x ∈ Icc (0 : ℝ) r, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Icc (0 : ℝ) r, HasDerivAt g' (g'' x) x)
    (hg''_np : ∀ x ∈ Icc (0 : ℝ) r, g'' x ≤ 0)
    (hg0 : 0 ≤ g 0) (hgr : 0 ≤ g r) :
    ∀ x ∈ Icc (0 : ℝ) r, 0 ≤ g x := by
  have hg'_anti : AntitoneOn g' (Icc (0 : ℝ) r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 r)
    · exact fun x hx => (hg' x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hg' x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hg' x hx').deriv]
      exact hg''_np x hx'
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hgt
  · exact hg0
  · rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · exact hgr
    · obtain ⟨c1, hc1, hs1⟩ :=
        exists_hasDerivAt_eq_slope g g' hgt
          (fun t ht => (hg t ⟨ht.1, le_trans ht.2 hx.2⟩).continuousAt.continuousWithinAt)
          (fun t ht => hg t ⟨ht.1.le, le_trans ht.2.le hx.2⟩)
      obtain ⟨c2, hc2, hs2⟩ :=
        exists_hasDerivAt_eq_slope g g' hlt
          (fun t ht => (hg t ⟨le_trans hx.1 ht.1, ht.2⟩).continuousAt.continuousWithinAt)
          (fun t ht => hg t ⟨le_trans hx.1 ht.1.le, ht.2.le⟩)
      have hc1_mem : c1 ∈ Icc (0 : ℝ) r := ⟨hc1.1.le, le_trans hc1.2.le hx.2⟩
      have hc2_mem : c2 ∈ Icc (0 : ℝ) r := ⟨le_trans hx.1 hc2.1.le, hc2.2.le⟩
      have hslope_le : (g r - g x) / (r - x) ≤ (g x - g 0) / (x - 0) := by
        rw [← hs1, ← hs2]
        exact hg'_anti hc1_mem hc2_mem (le_trans hc1.2.le hc2.1.le)
      have hx_pos : 0 < x := hgt
      have hrx_pos : 0 < r - x := by linarith
      have hmul : x * (g r - g x) ≤ (r - x) * (g x - g 0) := by
        rw [sub_zero, div_le_div_iff₀ hrx_pos hx_pos] at hslope_le
        linarith
      nlinarith

/-! ## 4. 全区间切线支配主定理 -/

/-- **一般局部事实 → 全区间切线支配定理**：
    由二阶导二次分子的首项非负、在 `ξ` 与 `1` 处严格负、切线值/斜率等式与截距非负余量，
    自动存在凹凸拐点切分并证得 `∀ x ∈ [0, 1), b0 U z x ≤ K0v - x * K0'v`。
    本定理**不预先假设凹凸分段已选好**。 -/
theorem b0_tangent_dom_of_local {U z ξ K0v K0'v : ℝ}
    (hlead : 0 ≤ 2 + U * sin z)
    (hξ : ξ ∈ Ico (0 : ℝ) 1)
    (hval : K0v - ξ * K0'v = b0 U z ξ)
    (hslope : -K0'v = b0Deriv U z ξ)
    (hneg_xi : DT.odeDen U z ξ < 0)
    (hneg_one : DT.odeDen U z 1 < 0)
    (hintercept : b0 U z 0 ≤ K0v) :
    ∀ x ∈ Ico (0 : ℝ) 1, b0 U z x ≤ K0v - x * K0'v := by
  obtain ⟨r, hr, hleft, hright⟩ := exists_inflection_split hlead hξ hneg_xi hneg_one
  let g : ℝ → ℝ := fun x => (K0v - x * K0'v) - b0 U z x
  let g' : ℝ → ℝ := fun x => -K0'v - b0Deriv U z x
  let g'' : ℝ → ℝ := fun x => -b0Deriv2 U z x
  have hg_deriv : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivAt g (g' x) x := by
    intro x hx
    have hlin : HasDerivAt (fun t : ℝ => K0v - t * K0'v) (-K0'v) x :=
      ((hasDerivAt_const x K0v).sub ((hasDerivAt_id' x).mul_const K0'v)).congr_deriv (by ring)
    exact (hlin.sub (hasDerivAt_b0 U z ⟨by linarith [hx.1], hx.2⟩)).congr_deriv (by rfl)
  have hg'_deriv : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivAt g' (g'' x) x := by
    intro x hx
    exact ((hasDerivAt_const x (-K0'v)).sub
      (hasDerivAt_b0Deriv U z ⟨by linarith [hx.1], hx.2⟩)).congr_deriv (by simp [g''])
  have htail_nn : ∀ x ∈ Ico r 1, 0 ≤ g x := by
    refine nonneg_of_convex_tangent_on_Ico hr.2 hξ.2
      (fun x hx => hg_deriv x ⟨le_trans hr.1 hx.1, hx.2⟩)
      (fun x hx => hg'_deriv x ⟨le_trans hr.1 hx.1, hx.2⟩)
      (fun x hx => ?_)
      (by dsimp only [g]; linarith)
      (by dsimp only [g']; linarith)
    dsimp only [g'', b0Deriv2]
    have hpos : 0 < 1 - x ^ 2 := by nlinarith [hr.1, hx.1, hx.2]
    have hs_pos : 0 < (sqrt (1 - x ^ 2)) ^ 5 := pow_pos (sqrt_pos.mpr hpos) 5
    have hden_np : DT.odeDen U z x ≤ 0 := hright x ⟨hx.1, hx.2.le⟩
    have : 0 ≤ -DT.odeDen U z x / (sqrt (1 - x ^ 2)) ^ 5 :=
      div_nonneg (by linarith) hs_pos.le
    simpa [neg_div] using this
  have hgr_nn : 0 ≤ g r := htail_nn r ⟨le_rfl, lt_of_le_of_lt hr.2 hξ.2⟩
  have hg0_nn : 0 ≤ g 0 := by dsimp only [g]; linarith
  intro x hx
  have hgx_nn : 0 ≤ g x := by
    by_cases hxr : r ≤ x
    · exact htail_nn x ⟨hxr, hx.2⟩
    · push Not at hxr
      rcases hleft with rfl | hleft_cc
      · linarith [hx.1]
      · refine nonneg_of_concave_on_Icc hr.1
          (fun t ht => hg_deriv t ⟨ht.1, lt_of_le_of_lt ht.2 (lt_of_le_of_lt hr.2 hξ.2)⟩)
          (fun t ht => hg'_deriv t ⟨ht.1, lt_of_le_of_lt ht.2 (lt_of_le_of_lt hr.2 hξ.2)⟩)
          (fun t ht => ?_)
          hg0_nn hgr_nn x ⟨hx.1, hxr.le⟩
        dsimp only [g'', b0Deriv2]
        have hpos : 0 < 1 - t ^ 2 := by
          nlinarith [ht.1, ht.2, hr.2, hξ.2]
        have hs_pos : 0 < (sqrt (1 - t ^ 2)) ^ 5 := pow_pos (sqrt_pos.mpr hpos) 5
        have : 0 ≤ DT.odeDen U z t / (sqrt (1 - t ^ 2)) ^ 5 :=
          div_nonneg (hleft_cc t ht) hs_pos.le
        linarith
  dsimp only [g] at hgx_nn
  linarith

/-- 若直接使用 `K0v = DT.odeK0 U z ξ` 与 `K0'v = -b0Deriv U z ξ`，切线等式自动满足。 -/
theorem b0_tangent_dom_of_odeK0 {U z ξ : ℝ}
    (hlead : 0 ≤ 2 + U * sin z)
    (hξ : ξ ∈ Ico (0 : ℝ) 1)
    (hneg_xi : DT.odeDen U z ξ < 0)
    (hneg_one : DT.odeDen U z 1 < 0)
    (hintercept : 1 + U * sin z ≤ DT.odeK0 U z ξ) :
    ∀ x ∈ Ico (0 : ℝ) 1, b0 U z x ≤ DT.odeK0 U z ξ - x * (-b0Deriv U z ξ) := by
  have hint := b0_tangent_intercept_eq_odeK0 U z ⟨by linarith [hξ.1], hξ.2⟩
  exact b0_tangent_dom_of_local hlead hξ (by linarith) (by ring) hneg_xi hneg_one
    (by simpa [b0_zero] using hintercept)

/-- **论文 §3 性质一的完整凹凸切线支配定理**：
    输入 `U ∈ [UWideLo, UWideHi]`、`z ∈ [-0.891, 0.891]`、`ξ ∈ (0, 1)`、切线等式、
    `DT.odeDen U z ξ < 0` 与正余量 `1 + U * sin z + 0.004 < K0v`，
    输出全区间切线支配 `∀ x ∈ [0, 1), b0 U z x ≤ K0v - x * K0'v`（可直接喂入 H 组）。 -/
theorem b0_tangent_dom_paper {U z ξ K0v K0'v : ℝ}
    (hU : U ∈ Icc UWideLo UWideHi)
    (hz : z ∈ Icc (-891 / 1000 : ℝ) (891 / 1000))
    (hξ : ξ ∈ Ioo (0 : ℝ) 1)
    (hval : K0v - ξ * K0'v = b0 U z ξ)
    (hslope : -K0'v = b0Deriv U z ξ)
    (hneg_xi : DT.odeDen U z ξ < 0)
    (hmargin : 1 + U * sin z + 4 / 1000 < K0v) :
    ∀ x ∈ Ico (0 : ℝ) 1, b0 U z x ≤ K0v - x * K0'v := by
  have hU0 : 0 ≤ U := by
    have : (0 : ℝ) ≤ UWideLo := by unfold UWideLo; norm_num
    linarith [hU.1]
  have hU2 : U < 2 := by
    have : UWideHi < (2 : ℝ) := by unfold UWideHi; norm_num
    linarith [hU.2]
  have hlead : 0 ≤ 2 + U * sin z := (odeDen_leading_pos hU0 hU2).le
  have hneg_one : DT.odeDen U z 1 < 0 := odeDen_at_one_neg_paper hU.1 hz
  have hintercept : b0 U z 0 ≤ K0v := by rw [b0_zero]; linarith
  exact b0_tangent_dom_of_local hlead ⟨hξ.1.le, hξ.2⟩ hval hslope hneg_xi hneg_one hintercept

/-- 论文 §3 中 `z ∈ [-0.891, X]`（`X` 为 Dottie 根 `cos X = X`, `X ∈ (0, 1)`）版本。 -/
theorem b0_tangent_dom_paper_dottie {U z ξ X K0v K0'v : ℝ}
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hU : U ∈ Icc UWideLo UWideHi)
    (hz : z ∈ Icc (-891 / 1000 : ℝ) X)
    (hξ : ξ ∈ Ioo (0 : ℝ) 1)
    (hval : K0v - ξ * K0'v = b0 U z ξ)
    (hslope : -K0'v = b0Deriv U z ξ)
    (hneg_xi : DT.odeDen U z ξ < 0)
    (hmargin : 1 + U * sin z + 4 / 1000 < K0v) :
    ∀ x ∈ Ico (0 : ℝ) 1, b0 U z x ≤ K0v - x * K0'v := by
  have ⟨_, hX_lt⟩ := DT.Lean17J.dottie_X_bounds hX0 hX1 hdot
  exact b0_tangent_dom_paper hU ⟨hz.1, by linarith [hz.2]⟩ hξ hval hslope hneg_xi hmargin

end
end DT.Path19

#print axioms DT.Path19.hasDerivAt_b0
#print axioms DT.Path19.hasDerivAt_b0Deriv
#print axioms DT.Path19.b0_tangent_intercept_eq_odeK0
#print axioms DT.Path19.exists_inflection_split
#print axioms DT.Path19.b0_tangent_dom_of_local
#print axioms DT.Path19.b0_tangent_dom_of_odeK0
#print axioms DT.Path19.b0_tangent_dom_paper
#print axioms DT.Path19.b0_tangent_dom_paper_dottie
