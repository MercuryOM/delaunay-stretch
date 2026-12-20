import PathBase

/-!
# Lean19H：曲线性质一的微积分（切线支配 ⇒ `F_0` 沿 `z + sin a` 非减 + `b0` 一/二阶导数）

对照《精确上界证明.md》§3 性质一及 `Round19.md` H 组要求，在 `DT.CurveH` 命名空间下完成：

1. 定义 `b0`、`b0Deriv1`、`b0Deriv2`，并与上游 `DT.odeDen`、`DT.odeK0` 建立精确恒等对接；
2. 证明 `b0` 关于 `x` 在开区间 `(-1, 1)` 上的一阶与二阶精确导数公式（含 `deriv` 与 `deriv (deriv _)`）
   以及 `b0` 在切点 `ξ` 处的切线等式；
3. 证明沿固定相位 `z = phase θ a = θ - sin a` 的 `F_0` 精确导数公式
   `cos a * (K0 z - sin a * K0' z - b0 U (sin a) z)`；
4. 证明 `F_0` 沿 `phase θ` 在 `[a, b]` 上的连续性及直角端点 `t → (π/2)⁻` 的单侧极限；
5. 由切线支配假设 `∀ x ∈ [0, 1), b0 U x z ≤ K0 z - x * K0' z` 推出性质一主定理：
   `F_0` 沿 `z + sin a` 固定非减，涵盖直角端点 `b = π/2`、闭区间端点仅需连续性的强版本，
   以及论文区间 `I = [-0.891, X]` 上的特化推论。

零 `sorry`、零 `admit`、零 `native_decide`、零自定义公理。
-/

open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper

namespace DT.CurveH
open DT.Path19
noncomputable section

/-! ## 1. `b0` 及其一/二阶导数表达式定义与上游对接 -/

/-- 论文 §3：`b0(U, x, z) = (1 - U x cos z) / √(1 - x²) + U √(1 - x²) sin z`。 -/
def b0 (U x z : ℝ) : ℝ :=
  (1 - U * x * cos z) / sqrt (1 - x ^ 2) + U * sqrt (1 - x ^ 2) * sin z

/-- `b0` 关于 `x` 的一阶偏导表达式。 -/
def b0Deriv1 (U x z : ℝ) : ℝ :=
  (x - U * cos z) / (sqrt (1 - x ^ 2)) ^ 3 - U * x * sin z / sqrt (1 - x ^ 2)

/-- `b0` 关于 `x` 的二阶偏导表达式，分子与 `DT.odeDen` 恒等。 -/
def b0Deriv2 (U x z : ℝ) : ℝ :=
  (1 + 2 * x ^ 2 - U * (3 * x * cos z + (1 - x ^ 2) * sin z)) / (sqrt (1 - x ^ 2)) ^ 5

/-- `x = 0` 处截距为 `1 + U sin z`。 -/
theorem b0_zero (U z : ℝ) : b0 U 0 z = 1 + U * sin z := by
  unfold b0
  simp

/-- 当 `0 < cos t` 时，`√(1 - sin² t) = cos t`。 -/
theorem sqrt_one_sub_sin_sq {t : ℝ} (hcos : 0 < cos t) :
    sqrt (1 - sin t ^ 2) = cos t := by
  rw [show 1 - sin t ^ 2 = cos t ^ 2 by linarith [sin_sq_add_cos_sq t]]
  exact sqrt_sq hcos.le

/-- 当 `0 < cos t` 时，`cos t * b0 U (sin t) z = 1 - U sin t cos z + U cos² t sin z`。 -/
theorem cos_mul_b0_eq (U z : ℝ) {t : ℝ} (hcos : 0 < cos t) :
    cos t * b0 U (sin t) z = 1 - U * sin t * cos z + U * cos t ^ 2 * sin z := by
  unfold b0
  rw [sqrt_one_sub_sin_sq hcos]
  have hne : cos t ≠ 0 := hcos.ne'
  field_simp [hne]

/-- `b0Deriv2` 的分子与 `StripODE` 中的 `DT.odeDen` 完全一致。 -/
theorem b0Deriv2_eq_odeDen_div (U x z : ℝ) :
    b0Deriv2 U x z = DT.odeDen U z x / (sqrt (1 - x ^ 2)) ^ 5 := by
  unfold b0Deriv2 DT.odeDen
  rfl

/-- `b0` 在 `x` 处的切线截距 `b0 - x * ∂_x b0` 与 `StripODE` 中的 `DT.odeK0` 完全一致。 -/
theorem b0_sub_mul_b0Deriv1_eq_odeK0 (U z : ℝ) {x : ℝ} (hx : |x| < 1) :
    b0 U x z - x * b0Deriv1 U x z = DT.odeK0 U z x := by
  have hpos : 0 < 1 - x ^ 2 := by
    have := abs_lt.mp hx
    nlinarith
  have hsq : sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := sq_sqrt hpos.le
  have hr_ne : sqrt (1 - x ^ 2) ≠ 0 := (sqrt_pos.mpr hpos).ne'
  unfold b0 b0Deriv1 DT.odeK0
  field_simp [hr_ne]
  rw [hsq]
  ring

/-- 切线等式：若 `K0 z - ξ * K0' z = b0 U ξ z` 且 `-K0' z = b0Deriv1 U ξ z`，
    则 `K0 z - x * K0' z` 恰好是 `b0` 在 `ξ` 处的切线。 -/
theorem tangent_eq_b0_line {U z ξ x K0z K0'z : ℝ}
    (hval : K0z - ξ * K0'z = b0 U ξ z) (hslp : -K0'z = b0Deriv1 U ξ z) :
    K0z - x * K0'z = b0 U ξ z + b0Deriv1 U ξ z * (x - ξ) := by
  linarith [hval, show b0Deriv1 U ξ z * (x - ξ) = -K0'z * (x - ξ) by rw [hslp]]

/-! ## 2. `b0` 关于 `x` 的一阶与二阶导数（`x ∈ (-1, 1)`） -/

private theorem one_sub_sq_pos_of_abs_lt_one {x : ℝ} (hx : |x| < 1) : 0 < 1 - x ^ 2 := by
  have := abs_lt.mp hx
  nlinarith

/-- `|x| < 1` 时，`x ↦ √(1 - x²)` 的导数为 `-x / √(1 - x²)`。 -/
theorem hasDerivAt_sqrt_one_sub_sq {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (fun t : ℝ => sqrt (1 - t ^ 2)) (-x / sqrt (1 - x ^ 2)) x := by
  have hpos : 0 < 1 - x ^ 2 := one_sub_sq_pos_of_abs_lt_one hx
  have hd_inner : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * x) x := by
    have h1 := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)
    exact h1.congr_deriv (by ring)
  exact (hd_inner.sqrt hpos.ne').congr_deriv (by ring)

/-- `|x| < 1` 时，`b0` 关于 `x` 的一阶导数。 -/
theorem hasDerivAt_b0_x (U z : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (fun t : ℝ => b0 U t z) (b0Deriv1 U x z) x := by
  have hpos : 0 < 1 - x ^ 2 := one_sub_sq_pos_of_abs_lt_one hx
  have hsq : sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := sq_sqrt hpos.le
  have hr_ne : sqrt (1 - x ^ 2) ≠ 0 := (sqrt_pos.mpr hpos).ne'
  have hdr := hasDerivAt_sqrt_one_sub_sq hx
  have hd_num : HasDerivAt (fun t : ℝ => 1 - U * t * cos z) (-(U * cos z)) x := by
    have h1 := (hasDerivAt_const x (1 : ℝ)).sub
      (((hasDerivAt_id x).const_mul U).mul_const (cos z))
    exact h1.congr_deriv (by ring)
  have hd1 := hd_num.div hdr hr_ne
  have hd2 := (hdr.const_mul U).mul_const (sin z)
  refine (hd1.add hd2).congr_deriv ?_
  unfold b0Deriv1
  field_simp [hr_ne]
  rw [hsq]
  ring

/-- `|x| < 1` 时，`b0Deriv1` 关于 `x` 的导数为 `b0Deriv2`（即 `b0` 的二阶导数公式）。 -/
theorem hasDerivAt_b0Deriv1_x (U z : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (fun t : ℝ => b0Deriv1 U t z) (b0Deriv2 U x z) x := by
  have hpos : 0 < 1 - x ^ 2 := one_sub_sq_pos_of_abs_lt_one hx
  have hsq : sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := sq_sqrt hpos.le
  have hr_ne : sqrt (1 - x ^ 2) ≠ 0 := (sqrt_pos.mpr hpos).ne'
  have hdr := hasDerivAt_sqrt_one_sub_sq hx
  have hdr3 : HasDerivAt (fun t : ℝ => (sqrt (1 - t ^ 2)) ^ 3)
      (3 * (sqrt (1 - x ^ 2)) ^ 2 * (-x / sqrt (1 - x ^ 2))) x := by
    exact (hdr.pow 3).congr_deriv (by ring)
  have hd_n1 : HasDerivAt (fun t : ℝ => t - U * cos z) 1 x :=
    ((hasDerivAt_id x).sub_const (U * cos z)).congr_deriv (by ring)
  have hd_t1 := hd_n1.div hdr3 (pow_ne_zero 3 hr_ne)
  have hd_n2 : HasDerivAt (fun t : ℝ => U * t * sin z) (U * sin z) x :=
    (((hasDerivAt_id x).const_mul U).mul_const (sin z)).congr_deriv (by ring)
  have hd_t2 := hd_n2.div hdr hr_ne
  refine (hd_t1.sub hd_t2).congr_deriv ?_
  unfold b0Deriv2
  field_simp [hr_ne]
  rw [hsq]
  ring

/-- `deriv` 形式的一阶导数公式。 -/
theorem deriv_b0_x (U z : ℝ) {x : ℝ} (hx : |x| < 1) :
    deriv (fun t : ℝ => b0 U t z) x = b0Deriv1 U x z :=
  (hasDerivAt_b0_x U z hx).deriv

/-- `|x| < 1` 时，`b0` 关于 `x` 的二阶 `HasDerivAt` 结论。 -/
theorem hasDerivAt_deriv_b0_x (U z : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (deriv (fun t : ℝ => b0 U t z)) (b0Deriv2 U x z) x := by
  have hev : deriv (fun t : ℝ => b0 U t z) =ᶠ[𝓝 x] (fun t : ℝ => b0Deriv1 U t z) := by
    have hmem : Ioo (-1 : ℝ) 1 ∈ 𝓝 x := isOpen_Ioo.mem_nhds (abs_lt.mp hx)
    exact Filter.eventually_of_mem hmem fun t ht => deriv_b0_x U z (abs_lt.mpr ht)
  exact (hasDerivAt_b0Deriv1_x U z hx).congr_of_eventuallyEq hev

/-- `deriv (deriv _)` 形式的二阶导数公式。 -/
theorem deriv2_b0_x (U z : ℝ) {x : ℝ} (hx : |x| < 1) :
    deriv (deriv (fun t : ℝ => b0 U t z)) x = b0Deriv2 U x z :=
  (hasDerivAt_deriv_b0_x U z hx).deriv

/-! ## 3. 沿 `z = phase θ a = θ - sin a` 的导数公式 -/

/-- `phase θ t = θ - sin t` 的导数为 `-cos t`。 -/
theorem hasDerivAt_phase (θ t : ℝ) : HasDerivAt (phase θ) (-cos t) t := by
  unfold phase
  exact ((hasDerivAt_const t θ).sub (hasDerivAt_sin t)).congr_deriv (by ring)

/-- 沿固定相位 `z(s) = phase θ s` 的 `F_0` 导数（展开形，对任意 `t` 成立）。 -/
theorem hasDerivAt_F_0_phase_raw {U θ t : ℝ} {K0 K0' : ℝ → ℝ}
    (hK0 : HasDerivAt K0 (K0' (phase θ t)) (phase θ t)) :
    HasDerivAt (fun s => F_0 U K0 s (phase θ s))
      (-1 + U * sin t * cos (phase θ t) - U * cos t ^ 2 * sin (phase θ t) +
        cos t * (K0 (phase θ t) - sin t * K0' (phase θ t))) t := by
  have hd_ph := hasDerivAt_phase θ t
  have hd_neg_s : HasDerivAt (fun s : ℝ => -s) (-1) t :=
    (hasDerivAt_id t).neg
  have hd_Ucos : HasDerivAt (fun s : ℝ => U * cos s) (U * -sin t) t :=
    (hasDerivAt_cos t).const_mul U
  have hd_cosph : HasDerivAt (fun s : ℝ => cos (phase θ s))
      (-sin (phase θ t) * -cos t) t := hd_ph.cos
  have hd_mid := hd_Ucos.mul hd_cosph
  have hd_K0ph : HasDerivAt (fun s : ℝ => K0 (phase θ s))
      (K0' (phase θ t) * -cos t) t := hK0.comp t hd_ph
  have hd_last := (hasDerivAt_sin t).mul hd_K0ph
  have hraw : HasDerivAt (fun s => -s - U * cos s * cos (phase θ s) + sin s * K0 (phase θ s))
      (-1 - (U * -sin t * cos (phase θ t) + U * cos t * (-sin (phase θ t) * -cos t)) +
        (cos t * K0 (phase θ t) + sin t * (K0' (phase θ t) * -cos t))) t :=
    (hd_neg_s.sub hd_mid).add hd_last
  exact hraw.congr_deriv (by ring)

/-- 沿固定相位 `z(s) = phase θ s`（即 `z + sin s = θ`）在 `cos t > 0` 处的导数：
    `cos t * (K0 z - sin t * K0' z - b0 U (sin t) z)`。 -/
theorem hasDerivAt_F_0_phase {U θ t : ℝ} {K0 K0' : ℝ → ℝ}
    (hcos : 0 < cos t)
    (hK0 : HasDerivAt K0 (K0' (phase θ t)) (phase θ t)) :
    HasDerivAt (fun s => F_0 U K0 s (phase θ s))
      (cos t * (K0 (phase θ t) - sin t * K0' (phase θ t) - b0 U (sin t) (phase θ t))) t := by
  refine (hasDerivAt_F_0_phase_raw (U := U) hK0).congr_deriv ?_
  have hb := cos_mul_b0_eq U (phase θ t) hcos
  linarith

/-- 在 `t ∈ [0, π/2)` 处，由切线支配推出 `F_0` 沿 `phase θ` 的导数非负。 -/
theorem deriv_F_0_phase_nonneg {U θ t : ℝ} {K0 K0' : ℝ → ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < π / 2)
    (hK0 : HasDerivAt K0 (K0' (phase θ t)) (phase θ t))
    (hb0 : ∀ x ∈ Ico (0 : ℝ) 1, b0 U x (phase θ t) ≤ K0 (phase θ t) - x * K0' (phase θ t)) :
    0 ≤ deriv (fun s => F_0 U K0 s (phase θ s)) t := by
  have hcos : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], ht1⟩
  have hsin_mem : sin t ∈ Ico (0 : ℝ) 1 := by
    refine ⟨sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith [pi_pos]), ?_⟩
    exact (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) le_rfl ht1).trans_eq
      sin_pi_div_two
  rw [(hasDerivAt_F_0_phase (U := U) hcos hK0).deriv]
  exact mul_nonneg hcos.le (sub_nonneg.mpr (hb0 (sin t) hsin_mem))

/-! ## 4. 连续性与直角端点单侧极限 -/

/-- `0 ≤ a ≤ b ≤ π/2` 时，`phase θ` 将 `[a, b]` 映入 `[phase θ b, phase θ a]`。 -/
theorem phase_mapsTo_Icc {θ a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π / 2) :
    MapsTo (phase θ) (Icc a b) (Icc (phase θ b) (phase θ a)) := by
  intro t ht
  have h1 : sin a ≤ sin t :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (ht.2.trans hb) ht.1
  have h2 : sin t ≤ sin b :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos, ht.1]) hb ht.2
  unfold phase
  exact ⟨by linarith, by linarith⟩

/-- `0 ≤ a ≤ b ≤ π/2` 时，`phase θ` 将 `(a, b)` 映入 `(phase θ b, phase θ a)`。 -/
theorem phase_mapsTo_Ioo {θ a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ π / 2) :
    MapsTo (phase θ) (Ioo a b) (Ioo (phase θ b) (phase θ a)) := by
  intro t ht
  have h1 : sin a < sin t :=
    sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (ht.2.le.trans hb) ht.1
  have h2 : sin t < sin b :=
    sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos, ht.1]) hb ht.2
  unfold phase
  exact ⟨by linarith, by linarith⟩

/-- 连续性：`K0` 在 `[phase θ b, phase θ a]` 上连续时，`t ↦ F_0 U K0 t (phase θ t)` 在 `[a, b]` 连续
    （含直角端点 `b = π/2`）。 -/
theorem continuousOn_F_0_phase {U θ a b : ℝ} {K0 : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π / 2)
    (hK0_cts : ContinuousOn K0 (Icc (phase θ b) (phase θ a))) :
    ContinuousOn (fun t => F_0 U K0 t (phase θ t)) (Icc a b) := by
  have hph_cts : Continuous (phase θ) := continuous_const.sub continuous_sin
  have hK0_comp : ContinuousOn (fun t => K0 (phase θ t)) (Icc a b) :=
    hK0_cts.comp hph_cts.continuousOn (phase_mapsTo_Icc ha hab hb)
  unfold F_0
  have h1 : ContinuousOn (fun t : ℝ => -t - U * cos t * cos (phase θ t)) (Icc a b) :=
    (continuous_neg.sub ((continuous_const.mul continuous_cos).mul
      (continuous_cos.comp hph_cts))).continuousOn
  exact h1.add (continuous_sin.continuousOn.mul hK0_comp)

/-- 直角端点 `t → (π/2)⁻` 的单侧极限（仅需 `K0` 在 `θ - 1` 处从右侧连续，
    适配 `θ - 1` 恰为定义域 `I = [-0.891, X]` 左端点的情形）。 -/
theorem tendsto_F_0_phase_pi_div_two {U θ : ℝ} {K0 : ℝ → ℝ}
    (hK0 : ContinuousWithinAt K0 (Ici (θ - 1)) (θ - 1)) :
    Tendsto (fun t => F_0 U K0 t (phase θ t)) (𝓝[<] (π / 2))
      (𝓝 (F_0 U K0 (π / 2) (θ - 1))) := by
  have hph_eq : phase θ (π / 2) = θ - 1 := by unfold phase; simp [sin_pi_div_two]
  have hph_cts : Continuous (phase θ) := continuous_const.sub continuous_sin
  have hph_ge : ∀ t : ℝ, θ - 1 ≤ phase θ t := by
    intro t; unfold phase; linarith [sin_le_one t]
  have hph_tendsto : Tendsto (phase θ) (𝓝[<] (π / 2)) (𝓝[Ici (θ - 1)] (θ - 1)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · rw [← hph_eq]
      exact hph_cts.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · exact Eventually.of_forall hph_ge
  have hK0_tendsto : Tendsto (fun t => K0 (phase θ t)) (𝓝[<] (π / 2)) (𝓝 (K0 (θ - 1))) :=
    hK0.tendsto.comp hph_tendsto
  have h_base : Tendsto (fun t : ℝ => -t - U * cos t * cos (phase θ t)) (𝓝[<] (π / 2))
      (𝓝 (-(π / 2) - U * cos (π / 2) * cos (θ - 1))) := by
    have hc : Continuous (fun t : ℝ => -t - U * cos t * cos (phase θ t)) :=
      continuous_neg.sub ((continuous_const.mul continuous_cos).mul (continuous_cos.comp hph_cts))
    rw [← hph_eq]
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h_sin : Tendsto sin (𝓝[<] (π / 2)) (𝓝 (sin (π / 2))) :=
    continuous_sin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  unfold F_0
  exact h_base.add (h_sin.mul hK0_tendsto)

/-! ## 5. 性质一主定理：`F_0` 沿 `z + sin a` 固定非减（含直角端点） -/

/-- **核心定理**：沿固定 `θ = z + sin a`，若 `0 ≤ a ≤ b ≤ π/2`，
    `K0` 在 `[phase θ b, phase θ a]` 上连续、在开区间 `(phase θ b, phase θ a)` 上可微
    且满足 `b0` 切线支配 `∀ x ∈ [0, 1), b0 U x z ≤ K0 z - x * K0' z`，
    则 `F_0 U K0 a (phase θ a) ≤ F_0 U K0 b (phase θ b)`（含 `b = π/2` 直角端点）。 -/
theorem F_0_mono_along_phase {U θ a b : ℝ} {K0 K0' : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π / 2)
    (hK0_cts : ContinuousOn K0 (Icc (phase θ b) (phase θ a)))
    (hK0_diff : ∀ z ∈ Ioo (phase θ b) (phase θ a), HasDerivAt K0 (K0' z) z)
    (hb0 : ∀ z ∈ Ioo (phase θ b) (phase θ a), ∀ x ∈ Ico (0 : ℝ) 1,
      b0 U x z ≤ K0 z - x * K0' z) :
    F_0 U K0 a (phase θ a) ≤ F_0 U K0 b (phase θ b) := by
  let f : ℝ → ℝ := fun t => F_0 U K0 t (phase θ t)
  have hmono : MonotoneOn f (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (continuousOn_F_0_phase ha hab hb hK0_cts) ?_ ?_
    · rw [interior_Icc]
      intro t ht
      have ht_ph : phase θ t ∈ Ioo (phase θ b) (phase θ a) := phase_mapsTo_Ioo ha hb ht
      have hcos : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, ht.1], ht.2.trans_le hb⟩
      exact (hasDerivAt_F_0_phase (U := U) hcos (hK0_diff _ ht_ph)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have ht_ph : phase θ t ∈ Ioo (phase θ b) (phase θ a) := phase_mapsTo_Ioo ha hb ht
      exact deriv_F_0_phase_nonneg (ha.trans ht.1.le) (ht.2.trans_le hb)
        (hK0_diff _ ht_ph) (hb0 _ ht_ph)
  exact hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- 由 `[a, π/2)` 上全部不等式经单侧极限 `t → (π/2)⁻` 直接推出直角端点 `b = π/2` 的不等式。 -/
theorem F_0_le_right_angle_of_lt {U θ a : ℝ} {K0 : ℝ → ℝ}
    (ha : a < π / 2)
    (hK0 : ContinuousWithinAt K0 (Ici (θ - 1)) (θ - 1))
    (hlt : ∀ t ∈ Ico a (π / 2), F_0 U K0 a (phase θ a) ≤ F_0 U K0 t (phase θ t)) :
    F_0 U K0 a (phase θ a) ≤ F_0 U K0 (π / 2) (θ - 1) := by
  have hev : ∀ᶠ t in 𝓝[<] (π / 2), F_0 U K0 a (phase θ a) ≤ F_0 U K0 t (phase θ t) := by
    filter_upwards [Ioo_mem_nhdsLT ha] with t ht
    exact hlt t ⟨ht.1.le, ht.2⟩
  exact ge_of_tendsto (tendsto_F_0_phase_pi_div_two (U := U) hK0) hev

/-- **性质一（一般区间版，仅需闭区间连续、内部可微与切线支配）**：
    固定 `z₁ + sin a = z₂ + sin b`，`0 ≤ a ≤ b ≤ π/2` 且 `[z₂, z₁] ⊆ I`。 -/
theorem prop1_F_0_mono_on_I {U a b z₁ z₂ : ℝ} {I : Set ℝ} {K0 K0' : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π / 2)
    (hinv : z₁ + sin a = z₂ + sin b)
    (hsub : Icc z₂ z₁ ⊆ I)
    (hK0_cts : ContinuousOn K0 I)
    (hK0_diff : ∀ z ∈ interior I, HasDerivAt K0 (K0' z) z)
    (hb0 : ∀ z ∈ interior I, ∀ x ∈ Ico (0 : ℝ) 1, b0 U x z ≤ K0 z - x * K0' z) :
    F_0 U K0 a z₁ ≤ F_0 U K0 b z₂ := by
  let θ := z₁ + sin a
  have hz₁ : phase θ a = z₁ := by unfold phase; dsimp only [θ]; ring
  have hz₂ : phase θ b = z₂ := by unfold phase; dsimp only [θ]; linarith
  have hIoo_sub : Ioo z₂ z₁ ⊆ interior I := by
    intro z hz
    exact interior_maximal (Ioo_subset_Icc_self.trans hsub) isOpen_Ioo hz
  have hres := F_0_mono_along_phase (U := U) (θ := θ) ha hab hb
    (by rw [hz₁, hz₂]; exact hK0_cts.mono hsub)
    (by rw [hz₁, hz₂]; exact fun z hz => hK0_diff z (hIoo_sub hz))
    (by rw [hz₁, hz₂]; exact fun z hz => hb0 z (hIoo_sub hz))
  rwa [hz₁, hz₂] at hres

/-- **性质一（凸集便捷版）**：若 `I` 为凸集、`z₁, z₂ ∈ I`，则自动得到 `[z₂, z₁] ⊆ I`。 -/
theorem prop1_F_0_mono_convex {U a b z₁ z₂ : ℝ} {I : Set ℝ} {K0 K0' : ℝ → ℝ}
    (hI : Convex ℝ I)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π / 2)
    (hinv : z₁ + sin a = z₂ + sin b)
    (hz₁ : z₁ ∈ I) (hz₂ : z₂ ∈ I)
    (hK0_cts : ContinuousOn K0 I)
    (hK0_diff : ∀ z ∈ interior I, HasDerivAt K0 (K0' z) z)
    (hb0 : ∀ z ∈ interior I, ∀ x ∈ Ico (0 : ℝ) 1, b0 U x z ≤ K0 z - x * K0' z) :
    F_0 U K0 a z₁ ≤ F_0 U K0 b z₂ :=
  prop1_F_0_mono_on_I ha hab hb hinv (hI.ordConnected.out hz₂ hz₁) hK0_cts hK0_diff hb0

/-- **性质一（全区间 `HasDerivAt` 便捷版）**：若 `∀ z ∈ I, HasDerivAt K0 (K0' z) z`，
    自动推出 `ContinuousOn K0 I`。 -/
theorem prop1_F_0_mono_of_diff {U a b z₁ z₂ : ℝ} {I : Set ℝ} {K0 K0' : ℝ → ℝ}
    (hI : Convex ℝ I)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π / 2)
    (hinv : z₁ + sin a = z₂ + sin b)
    (hz₁ : z₁ ∈ I) (hz₂ : z₂ ∈ I)
    (hK0_diff : ∀ z ∈ I, HasDerivAt K0 (K0' z) z)
    (hb0 : ∀ z ∈ I, ∀ x ∈ Ico (0 : ℝ) 1, b0 U x z ≤ K0 z - x * K0' z) :
    F_0 U K0 a z₁ ≤ F_0 U K0 b z₂ :=
  prop1_F_0_mono_convex hI ha hab hb hinv hz₁ hz₂
    (fun z hz => (hK0_diff z hz).continuousAt.continuousWithinAt)
    (fun z hz => hK0_diff z (interior_subset hz))
    (fun z hz => hb0 z (interior_subset hz))

/-- **性质一（论文区间 `I = [-0.891, X]` 特化版，含直角端点 `b = π/2`）**。 -/
theorem prop1_F_0_mono_Icc {U X a b z₁ z₂ : ℝ} {K0 K0' : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π / 2)
    (hinv : z₁ + sin a = z₂ + sin b)
    (hz₁ : z₁ ∈ Icc (-891 / 1000 : ℝ) X)
    (hz₂ : z₂ ∈ Icc (-891 / 1000 : ℝ) X)
    (hK0_cts : ContinuousOn K0 (Icc (-891 / 1000 : ℝ) X))
    (hK0_diff : ∀ z ∈ Ioo (-891 / 1000 : ℝ) X, HasDerivAt K0 (K0' z) z)
    (hb0 : ∀ z ∈ Ioo (-891 / 1000 : ℝ) X, ∀ x ∈ Ico (0 : ℝ) 1,
      b0 U x z ≤ K0 z - x * K0' z) :
    F_0 U K0 a z₁ ≤ F_0 U K0 b z₂ := by
  refine prop1_F_0_mono_convex (K0' := K0') (convex_Icc _ _) ha hab hb hinv hz₁ hz₂ hK0_cts ?_ ?_
  · simpa [interior_Icc] using hK0_diff
  · simpa [interior_Icc] using hb0

/-- **性质一（直角端点 `b = π/2` 特化版）**：`z₂ = z₁ + sin a - 1`。 -/
theorem prop1_F_0_mono_right_angle {U X a z₁ : ℝ} {K0 K0' : ℝ → ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ π / 2)
    (hz₁ : z₁ ∈ Icc (-891 / 1000 : ℝ) X)
    (hz₂ : z₁ + sin a - 1 ∈ Icc (-891 / 1000 : ℝ) X)
    (hK0_cts : ContinuousOn K0 (Icc (-891 / 1000 : ℝ) X))
    (hK0_diff : ∀ z ∈ Ioo (-891 / 1000 : ℝ) X, HasDerivAt K0 (K0' z) z)
    (hb0 : ∀ z ∈ Ioo (-891 / 1000 : ℝ) X, ∀ x ∈ Ico (0 : ℝ) 1,
      b0 U x z ≤ K0 z - x * K0' z) :
    F_0 U K0 a z₁ ≤ F_0 U K0 (π / 2) (z₁ + sin a - 1) :=
  prop1_F_0_mono_Icc ha ha1 le_rfl (by rw [sin_pi_div_two]; ring)
    hz₁ hz₂ hK0_cts hK0_diff hb0

/-! ## 6. 公理核查 -/

#print axioms b0_sub_mul_b0Deriv1_eq_odeK0
#print axioms hasDerivAt_b0_x
#print axioms hasDerivAt_b0Deriv1_x
#print axioms deriv2_b0_x
#print axioms hasDerivAt_F_0_phase
#print axioms deriv_F_0_phase_nonneg
#print axioms continuousOn_F_0_phase
#print axioms tendsto_F_0_phase_pi_div_two
#print axioms F_0_mono_along_phase
#print axioms F_0_le_right_angle_of_lt
#print axioms prop1_F_0_mono_on_I
#print axioms prop1_F_0_mono_convex
#print axioms prop1_F_0_mono_of_diff
#print axioms prop1_F_0_mono_Icc
#print axioms prop1_F_0_mono_right_angle

end
end DT.CurveH
