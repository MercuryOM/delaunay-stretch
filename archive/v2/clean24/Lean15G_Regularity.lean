import R13D
import Lean13E_ActualKh

/-!
# Lean15G：对接 `R13D` 与 `Lean13E_ActualKh` 的实际弧段局部斜率、正则性与剩余分离条件

本模块位于独立命名空间 `DT.Lean15G`，严格只读引用已编译的 `R13D` 与 `Lean13E_ActualKh`：
- **禁止直接假设 `Regular`**：对中央圆弧（右半弧与对称全弧）、换向圆弧、条带上下轨、
  保护射线（对接 `DT.GeoRay`）以及相似复制 `simIter E k j` 与镜像 `mirrorX` 分别证明
  显式导数、连续非零速度与逐点单位斜率条件 `|l'(t)| ≤ ‖γ'(t)‖`（实际全部取等号），
  并直接通过 `R13D.local_near_unit_of_nonzero_speed` / `R13D.regular_*` 导出局部 `1 + ε` 与 `DT.Regular`。
- **完整暴露剩余分离条件**：通过 `actualTemplateSpec`、`ActualCoreSpec` 与
  `fullConfig_regular_from_actual_pieces` 组装双臂自相似构型的 `DT.Regular`，
  不假设 `hreg_T0`、`hreg_core_symm` 或 `Regular`，仅将分片两两交集分离、
  4 组近邻层交集分离、严格右半平面/环界与 ODE 实例存在性作为显式未决前提保留。
-/

open Filter Topology Metric Set Real
open scoped RealInnerProductSpace Classical

namespace DT
namespace Lean15G
noncomputable section

open DT.Lean13D DT.Lean13E

/-! ## 第一部分：中央圆弧（`centralArcPt` 与全对称 `centralArcFull`）局部斜率与 `DT.Regular` -/

/-- 单位圆心 `0`、半径 `1` 的中央圆图表（直接对接 `R13D.regular_central_arc_full`）。 -/
def centralCircleChart : CircleChart where
  atAngle := unitVec
  center := 0
  r := 1
  pos := zero_lt_one
  x := fun t => by simp [unitVec]
  y := fun t => by simp [unitVec]

theorem centralCircleChart_atAngle (t : ℝ) :
    centralCircleChart.atAngle t = unitVec t := rfl

theorem centralArcPt_eq_chart (X u : ℝ) :
    centralArcPt X u = centralCircleChart.atAngle (Real.pi / 2 - 2 * X * u) := by
  rw [centralCircleChart_atAngle]
  rfl

theorem mirrorX_centralArcPt (X u : ℝ) :
    mirrorX (centralArcPt X u) = centralCircleChart.atAngle (Real.pi / 2 + 2 * X * u) := by
  rw [centralCircleChart_atAngle]
  apply PiLp.ext
  intro i
  fin_cases i
  · change -(Real.cos (Real.pi / 2 - 2 * X * u)) = Real.cos (Real.pi / 2 + 2 * X * u)
    rw [Real.cos_pi_div_two_sub, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  · change Real.sin (Real.pi / 2 - 2 * X * u) = Real.sin (Real.pi / 2 + 2 * X * u)
    rw [Real.sin_pi_div_two_sub, Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]
    ring

/-- 对称完整中央圆弧（跨越纵轴中点 `i = (0, 1)`）。 -/
def centralArcFull (X : ℝ) : Set P :=
  (centralArcPt X '' Icc 0 1) ∪ (mirrorX '' (centralArcPt X '' Icc 0 1))

theorem centralArcFull_eq_chart_image {X : ℝ} (hX0 : 0 < X) :
    centralArcFull X =
      centralCircleChart.atAngle '' Icc (Real.pi / 2 - 2 * X) (Real.pi / 2 + 2 * X) := by
  ext z
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨_, ⟨u, hu, rfl⟩, rfl⟩)
    · refine ⟨Real.pi / 2 - 2 * X * u, ⟨by nlinarith [hu.2], by nlinarith [hu.1]⟩, ?_⟩
      exact (centralArcPt_eq_chart X u).symm
    · refine ⟨Real.pi / 2 + 2 * X * u, ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩, ?_⟩
      exact (mirrorX_centralArcPt X u).symm
  · rintro ⟨t, ht, rfl⟩
    by_cases hle : t ≤ Real.pi / 2
    · let u := (Real.pi / 2 - t) / (2 * X)
      have hu : u ∈ Icc (0 : ℝ) 1 := by
        constructor
        · exact div_nonneg (by linarith) (by linarith)
        · exact (div_le_one (by linarith)).mpr (by linarith [ht.1])
      have harg : Real.pi / 2 - 2 * X * u = t := by
        dsimp [u]; field_simp [hX0.ne']; ring
      exact Or.inl ⟨u, hu, by rw [centralArcPt_eq_chart, harg]⟩
    · let u := (t - Real.pi / 2) / (2 * X)
      have hu : u ∈ Icc (0 : ℝ) 1 := by
        constructor
        · exact div_nonneg (by linarith) (by linarith)
        · exact (div_le_one (by linarith)).mpr (by linarith [ht.2])
      have harg : Real.pi / 2 + 2 * X * u = t := by
        dsimp [u]; field_simp [hX0.ne']; ring
      exact Or.inr ⟨centralArcPt X u, ⟨u, hu, rfl⟩, by rw [mirrorX_centralArcPt, harg]⟩

/-- 中央右半弧参数化 `centralArcPt X` 的精确导数公式。 -/
theorem hasDerivAt_centralArcPt (X u : ℝ) :
    HasDerivAt (centralArcPt X) (-(2 * X) • normalVec (Real.pi / 2 - 2 * X * u)) u := by
  have heq : centralArcPt X = fun s => centralCircleChart.atAngle (Real.pi / 2 - 2 * X * s) :=
    funext (centralArcPt_eq_chart X)
  rw [heq]
  have hinner : HasDerivAt (fun s : ℝ => Real.pi / 2 - 2 * X * s) (-(2 * X)) u := by
    have h1 : HasDerivAt (fun s : ℝ => Real.pi / 2 - 2 * X * s) (0 - 2 * X * 1) u :=
      (hasDerivAt_const u (Real.pi / 2)).sub ((hasDerivAt_id' u).const_mul (2 * X))
    simpa only [zero_sub, mul_one] using h1
  have houter : HasDerivAt centralCircleChart.atAngle
      (normalVec (Real.pi / 2 - 2 * X * u)) (Real.pi / 2 - 2 * X * u) := by
    simpa [centralCircleChart] using
      hasDerivAt_circleChart_atAngle centralCircleChart (Real.pi / 2 - 2 * X * u)
  exact houter.scomp u hinner

/-- 中央右半弧速度向量范数恒等于 `2 * X > 0`。 -/
theorem norm_centralArcPt_deriv {X : ℝ} (hX0 : 0 < X) (u : ℝ) :
    ‖-(2 * X) • normalVec (Real.pi / 2 - 2 * X * u)‖ = 2 * X := by
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith : 0 < 2 * X),
    norm_normalVec, mul_one]

/-- 中央右半弧速度向量全局连续。 -/
theorem continuous_centralArcPt_deriv (X : ℝ) :
    Continuous (fun u => -(2 * X) • normalVec (Real.pi / 2 - 2 * X * u)) := by
  have h1 : Continuous (fun t => centralCircleChart.r • normalVec t) :=
    continuous_circleChart_deriv centralCircleChart
  have hnorm : Continuous normalVec := by simpa [centralCircleChart] using h1
  exact (hnorm.comp (continuous_const.sub (continuous_const.mul continuous_id))).const_smul (-(2 * X))

/-- 中央右半弧标签 `centralArcLabel X` 的精确导数公式。 -/
theorem hasDerivAt_centralArcLabel (X u : ℝ) :
    HasDerivAt (centralArcLabel X) (2 * X) u := by
  unfold centralArcLabel
  have h := (hasDerivAt_id' u).const_mul (2 * X)
  simpa only [mul_one] using h

/-- **中央圆右半弧局部斜率条件**：
    对任意 `u ∈ [0, 1]`，速度非零且连续，弧长标签导数绝对值精确等于速度范数 `2 * X`。 -/
theorem centralArc_local_slope {X : ℝ} (hX0 : 0 < X) (u : ℝ) :
    let v := fun s => -(2 * X) • normalVec (Real.pi / 2 - 2 * X * s)
    HasDerivAt (centralArcPt X) (v u) u ∧
    ContinuousAt v u ∧
    v u ≠ 0 ∧
    0 < ‖v u‖ ∧
    HasDerivAt (centralArcLabel X) (2 * X) u ∧
    |2 * X| = ‖v u‖ ∧
    |2 * X| ≤ ‖v u‖ := by
  intro v
  have hnorm : ‖v u‖ = 2 * X := norm_centralArcPt_deriv hX0 u
  have hpos : 0 < ‖v u‖ := by linarith
  have hne : v u ≠ 0 := fun hz => by rw [hz, norm_zero] at hpos; linarith
  have habs : |2 * X| = ‖v u‖ := by rw [hnorm, abs_of_pos (by linarith : 0 < 2 * X)]
  exact ⟨hasDerivAt_centralArcPt X u,
    (continuous_centralArcPt_deriv X).continuousAt,
    hne, hpos, hasDerivAt_centralArcLabel X u, habs, habs.le⟩

/-- 中央圆右半弧开弧内点直接调用 `R13D.local_near_unit_of_nonzero_speed` 导出局部 `1 + ε` 界。 -/
theorem centralArc_local_near_unit {X u₀ : ℝ} (hX0 : 0 < X) (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1)
    {h : P → ℝ}
    (hval : ∀ u ∈ Icc (0 : ℝ) 1, h (centralArcPt X u) = centralArcLabel X u)
    {e : ℝ} (he : 0 < e) :
    ∃ δ > 0, δ ≤ min u₀ (1 - u₀) ∧
      ∀ u₁ ∈ Ioo (u₀ - δ) (u₀ + δ), ∀ u₂ ∈ Ioo (u₀ - δ) (u₀ + δ),
        |h (centralArcPt X u₂) - h (centralArcPt X u₁)| ≤
          (1 + e) * dist (centralArcPt X u₂) (centralArcPt X u₁) := by
  let r := min u₀ (1 - u₀)
  have hr : 0 < r := lt_min hu₀.1 (by linarith [hu₀.2])
  have hsub : ∀ u ∈ Ioo (u₀ - r) (u₀ + r), u ∈ Icc (0 : ℝ) 1 := fun u hu => by
    have hr1 : r ≤ u₀ := min_le_left _ _
    have hr2 : r ≤ 1 - u₀ := min_le_right _ _
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  exact local_near_unit_of_nonzero_speed (t₀ := u₀) (r := r) hr
    (v := fun s => -(2 * X) • normalVec (Real.pi / 2 - 2 * X * s))
    (ld := fun _ => 2 * X)
    (fun u _ => (centralArc_local_slope hX0 u).1)
    (centralArc_local_slope hX0 u₀).2.1
    (centralArc_local_slope hX0 u₀).2.2.1
    (fun u hu => by
      have heq : (h ∘ centralArcPt X) =ᶠ[𝓝 u] centralArcLabel X := by
        have hopen : Ioo (u₀ - r) (u₀ + r) ∈ 𝓝 u := isOpen_Ioo.mem_nhds hu
        filter_upwards [hopen] with s hs
        exact hval s (hsub s hs)
      exact (hasDerivAt_centralArcLabel X u).congr_of_eventuallyEq heq)
    (fun u _ => (centralArc_local_slope hX0 u).2.2.2.2.2.2)
    e he

/-- 中央圆右半弧的 `DT.Regular`（零 `Regular` 假设，例外集为两端 `{i, C}`）。 -/
theorem regular_centralArc_right {X : ℝ} (hX0 : 0 < X) (hXpi : 2 * X < Real.pi)
    {h : P → ℝ}
    (hval : ∀ u ∈ Icc (0 : ℝ) 1, h (centralArcPt X u) = centralArcLabel X u) :
    Regular (centralArcPt X '' Icc 0 1) ({vec2 0 1, centralC X} : Set P) h := by
  have hreg := regular_smooth_arc
    (γ := centralArcPt X)
    (v := fun s => -(2 * X) • normalVec (Real.pi / 2 - 2 * X * s))
    (ld := fun _ => 2 * X)
    (centralArcPt_continuous X).continuousOn
    (centralArcPt_injOn hX0 hXpi)
    (fun u _ => (centralArc_local_slope hX0 u).1)
    (continuous_centralArcPt_deriv X).continuousOn
    (fun u _ => (centralArc_local_slope hX0 u).2.2.1)
    (fun u hu => by
      have heq : (h ∘ centralArcPt X) =ᶠ[𝓝 u] centralArcLabel X := by
        filter_upwards [isOpen_Ioo.mem_nhds hu] with s hs
        exact hval s (Ioo_subset_Icc_self hs)
      exact (hasDerivAt_centralArcLabel X u).congr_of_eventuallyEq heq)
    (fun u _ => (centralArc_local_slope hX0 u).2.2.2.2.2.2)
  rwa [centralArcPt_zero X, centralArcPt_one X] at hreg

/-- 对 `Lean13E.centralArc_piece_props` 构造的 `hArcC` 直接给出右半弧 `DT.Regular`。 -/
theorem regular_centralArc_right_self {X : ℝ} (hX0 : 0 < X) (hXpi : 2 * X < Real.pi) :
    let hArcC := paramPieceLabel (Icc 0 1) (centralArcPt X) (centralArcLabel X)
    Regular (centralArcPt X '' Icc 0 1) ({vec2 0 1, centralC X} : Set P) hArcC := by
  intro hArcC
  exact regular_centralArc_right hX0 hXpi
    (fun u hu => paramPieceLabel_apply (centralArcPt_injOn hX0 hXpi) hu)

/-- 对称完整中央圆弧局部斜率条件（在角参数 `t ∈ [π/2 - 2X, π/2 + 2X]` 上光滑穿过 `(0, 1)`）。 -/
theorem centralArcFull_local_slope (t : ℝ) :
    HasDerivAt centralCircleChart.atAngle (normalVec t) t ∧
    ContinuousAt normalVec t ∧
    normalVec t ≠ 0 ∧
    ‖normalVec t‖ = 1 ∧
    HasDerivAt (fun s : ℝ => Real.pi / 2 - s) (-1) t ∧
    |(-1 : ℝ)| = ‖normalVec t‖ := by
  have hd : HasDerivAt centralCircleChart.atAngle (normalVec t) t := by
    simpa [centralCircleChart] using hasDerivAt_circleChart_atAngle centralCircleChart t
  have hc : ContinuousAt normalVec t := by
    have h1 := continuous_circleChart_deriv centralCircleChart
    exact (by simpa [centralCircleChart] using h1 : Continuous normalVec).continuousAt
  have hn : ‖normalVec t‖ = 1 := norm_normalVec t
  have hne : normalVec t ≠ 0 := fun hz => by rw [hz, norm_zero] at hn; norm_num at hn
  have hl : HasDerivAt (fun s : ℝ => Real.pi / 2 - s) (-1) t := by
    simpa only [zero_sub] using (hasDerivAt_id' t).const_sub (Real.pi / 2)
  exact ⟨hd, hc, hne, hn, hl, by simp [hn]⟩

/-- **对称完整中央圆弧正则性（直接对接 `R13D.regular_central_arc_full`）**：
    只要 `h` 在右半弧 `centralArcPt X '' [0, 1]` 上等于 `centralArcLabel X` 且反对称
    `h (mirrorX z) = -h z`，即可**消除纵轴中点 `(0, 1)` 的例外**，
    仅保留两端 `{centralC X, mirrorX (centralC X)}`。 -/
theorem regular_centralArcFull {X : ℝ} (hX0 : 0 < X) (hXpi : 2 * X < Real.pi)
    {h : P → ℝ}
    (hval_right : ∀ u ∈ Icc (0 : ℝ) 1, h (centralArcPt X u) = centralArcLabel X u)
    (hanti : ∀ z ∈ centralArcPt X '' Icc 0 1, h (mirrorX z) = -h z) :
    Regular (centralArcFull X) ({centralC X, mirrorX (centralC X)} : Set P) h := by
  rw [centralArcFull_eq_chart_image hX0]
  have hval_full : ∀ t ∈ Icc (Real.pi / 2 - 2 * X) (Real.pi / 2 + 2 * X),
      h (centralCircleChart.atAngle t) = Real.pi / 2 - t := by
    intro t ht
    by_cases hle : t ≤ Real.pi / 2
    · let u := (Real.pi / 2 - t) / (2 * X)
      have hu : u ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith [ht.1])⟩
      have harg : Real.pi / 2 - 2 * X * u = t := by dsimp [u]; field_simp [hX0.ne']; ring
      rw [← harg, ← centralArcPt_eq_chart, hval_right u hu]
      unfold centralArcLabel; ring
    · let u := (t - Real.pi / 2) / (2 * X)
      have hu : u ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith [ht.2])⟩
      have harg : Real.pi / 2 + 2 * X * u = t := by dsimp [u]; field_simp [hX0.ne']; ring
      rw [← harg, ← mirrorX_centralArcPt, hanti _ ⟨u, hu, rfl⟩, hval_right u hu]
      unfold centralArcLabel; ring
  have hreg := regular_central_arc_full centralCircleChart rfl hXpi hval_full
  have hleft_pt : centralCircleChart.atAngle (Real.pi / 2 - 2 * X) = centralC X := by
    simpa [centralArcPt_one] using (centralArcPt_eq_chart X 1).symm
  have hright_pt : centralCircleChart.atAngle (Real.pi / 2 + 2 * X) = mirrorX (centralC X) := by
    simpa [centralArcPt_one] using (mirrorX_centralArcPt X 1).symm
  rwa [hleft_pt, hright_pt] at hreg

/-! ## 第二部分：换向圆弧（`switchArcPt` / `switchArcLabel`）局部斜率与 `DT.Regular` -/

/-- 由圆心 `O_star` 与正半径 `r_star` 构造的换向圆图表（对接 `R13D.regular_switch_arc`）。 -/
def switchCircleChart (O_star : P) (r_star : ℝ) (hr : 0 < r_star) : CircleChart where
  atAngle := switchArcPt O_star r_star
  center := O_star
  r := r_star
  pos := hr
  x := fun θ => by simp [switchArcPt, unitVec]
  y := fun θ => by simp [switchArcPt, unitVec]

theorem switchCircleChart_atAngle (O_star : P) {r_star : ℝ} (hr : 0 < r_star) (θ : ℝ) :
    (switchCircleChart O_star r_star hr).atAngle θ = switchArcPt O_star r_star θ := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact (switchCircleChart O_star r_star hr).x θ
  · exact (switchCircleChart O_star r_star hr).y θ

/-- 换向圆弧参数化 `switchArcPt` 的精确导数公式。 -/
theorem hasDerivAt_switchArcPt (O_star : P) {r_star : ℝ} (hr : 0 < r_star) (θ : ℝ) :
    HasDerivAt (switchArcPt O_star r_star) (r_star • normalVec θ) θ := by
  have heq : switchArcPt O_star r_star = (switchCircleChart O_star r_star hr).atAngle :=
    funext fun t => (switchCircleChart_atAngle O_star hr t).symm
  rw [heq]
  exact hasDerivAt_circleChart_atAngle (switchCircleChart O_star r_star hr) θ

/-- 换向圆弧速度范数恒等于 `r_star > 0`。 -/
theorem norm_switchArcPt_deriv {r_star : ℝ} (hr : 0 < r_star) (θ : ℝ) :
    ‖r_star • normalVec θ‖ = r_star := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_normalVec, mul_one]

/-- 换向圆弧标签 `switchArcLabel` 的精确导数公式。 -/
theorem hasDerivAt_switchArcLabel (hB r_star G D θ : ℝ) :
    HasDerivAt (switchArcLabel hB r_star G D) r_star θ := by
  unfold switchArcLabel
  have h1 : HasDerivAt (fun s : ℝ => hB + r_star * (s - (G - D))) (0 + r_star * (1 - 0)) θ :=
    (hasDerivAt_const θ hB).add (((hasDerivAt_id' θ).sub (hasDerivAt_const θ (G - D))).const_mul r_star)
  simpa only [zero_add, sub_zero, mul_one] using h1

/-- **换向圆弧局部斜率条件**：速度连续非零且标签导数绝对值精确等于速度范数 `r_star`。 -/
theorem switchArc_local_slope (O_star : P) {r_star : ℝ} (hr : 0 < r_star) (hB G D θ : ℝ) :
    let v := fun t => r_star • normalVec t
    HasDerivAt (switchArcPt O_star r_star) (v θ) θ ∧
    ContinuousAt v θ ∧
    v θ ≠ 0 ∧
    0 < ‖v θ‖ ∧
    HasDerivAt (switchArcLabel hB r_star G D) r_star θ ∧
    |r_star| = ‖v θ‖ ∧
    |r_star| ≤ ‖v θ‖ := by
  intro v
  have hnorm : ‖v θ‖ = r_star := norm_switchArcPt_deriv hr θ
  have hpos : 0 < ‖v θ‖ := by linarith
  have hne : v θ ≠ 0 := fun hz => by rw [hz, norm_zero] at hpos; linarith
  have habs : |r_star| = ‖v θ‖ := by rw [hnorm, abs_of_pos hr]
  exact ⟨hasDerivAt_switchArcPt O_star hr θ,
    (continuous_circleChart_deriv (switchCircleChart O_star r_star hr)).continuousAt,
    hne, hpos, hasDerivAt_switchArcLabel hB r_star G D θ, habs, habs.le⟩

/-- 换向圆弧开弧内点直接调用 `R13D.local_near_unit_of_nonzero_speed` 导出局部 `1 + ε` 界。 -/
theorem switchArc_local_near_unit (O_star : P) {r_star hB G D a b θ₀ : ℝ}
    (hr : 0 < r_star) (hθ₀ : θ₀ ∈ Ioo a b) {h : P → ℝ}
    (hval : ∀ θ ∈ Icc a b, h (switchArcPt O_star r_star θ) = switchArcLabel hB r_star G D θ)
    {e : ℝ} (he : 0 < e) :
    ∃ δ > 0, δ ≤ min (θ₀ - a) (b - θ₀) ∧
      ∀ θ₁ ∈ Ioo (θ₀ - δ) (θ₀ + δ), ∀ θ₂ ∈ Ioo (θ₀ - δ) (θ₀ + δ),
        |h (switchArcPt O_star r_star θ₂) - h (switchArcPt O_star r_star θ₁)| ≤
          (1 + e) * dist (switchArcPt O_star r_star θ₂) (switchArcPt O_star r_star θ₁) := by
  let r := min (θ₀ - a) (b - θ₀)
  have hr_pos : 0 < r := lt_min (by linarith [hθ₀.1]) (by linarith [hθ₀.2])
  have hsub : ∀ θ ∈ Ioo (θ₀ - r) (θ₀ + r), θ ∈ Icc a b := fun θ hθ => by
    have hr1 : r ≤ θ₀ - a := min_le_left _ _
    have hr2 : r ≤ b - θ₀ := min_le_right _ _
    exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  exact local_near_unit_of_nonzero_speed (t₀ := θ₀) (r := r) hr_pos
    (v := fun t => r_star • normalVec t)
    (ld := fun _ => r_star)
    (fun θ _ => (switchArc_local_slope O_star hr hB G D θ).1)
    (switchArc_local_slope O_star hr hB G D θ₀).2.1
    (switchArc_local_slope O_star hr hB G D θ₀).2.2.1
    (fun θ hθ => by
      have heq : (h ∘ switchArcPt O_star r_star) =ᶠ[𝓝 θ] switchArcLabel hB r_star G D := by
        filter_upwards [isOpen_Ioo.mem_nhds hθ] with s hs
        exact hval s (hsub s hs)
      exact (hasDerivAt_switchArcLabel hB r_star G D θ).congr_of_eventuallyEq heq)
    (fun θ _ => (switchArc_local_slope O_star hr hB G D θ).2.2.2.2.2.2)
    e he

/-- **实际换向圆弧 `DT.Regular` 定理（直接对接 `R13D.regular_switch_arc` 与 `Lean13E.switchArc_piece_props`）**。 -/
theorem regular_switchArc_actual {O : ℝ → P} {r ξ : ℝ → ℝ} {G D α H hB : ℝ} {h : P → ℝ}
    (hH : H = -G - D + α)
    (hD_pos : 0 < D) (hD_lt : D < Real.pi / 2)
    (hα_pos : 0 < α)
    (hξG : ξ G ∈ Icc (-1 : ℝ) 1)
    (hrG_pos : 0 < r G) (hξG_pos : 0 < ξ G)
    (hval : ∀ θ ∈ Icc (G - D) (-H - α),
      let T := stripTop O r ξ G
      let r_star := switchRadius (r G) (ξ G) D
      let O_star := switchCenter T r_star G D
      h (switchArcPt O_star r_star θ) = switchArcLabel hB r_star G D θ) :
    let T := stripTop O r ξ G
    let B := stripBot O r ξ G
    let r_star := switchRadius (r G) (ξ G) D
    let O_star := switchCenter T r_star G D
    let W := switchExit O_star r_star H α
    Regular (switchArcPt O_star r_star '' Icc (G - D) (-H - α)) ({B, W} : Set P) h := by
  intro T B r_star O_star W
  have hsinD : 0 < Real.sin D := Real.sin_pos_of_pos_of_lt_pi hD_pos (by linarith [Real.pi_pos])
  have hr_star_pos : 0 < r_star := div_pos (mul_pos hrG_pos hξG_pos) hsinD
  let F₀ := switchCircleChart O_star r_star hr_star_pos
  have hend : -H - α = G + D - 2 * α := by linarith
  have himg : switchArcPt O_star r_star '' Icc (G - D) (-H - α) =
      F₀.atAngle '' Icc (G - D) (G + D - 2 * α) := by
    rw [hend]
    rfl
  have hB_eq : F₀.atAngle (G - D) = B := by
    rw [switchCircleChart_atAngle O_star hr_star_pos (G - D)]
    exact switch_entry_B_eq hsinD.ne' hξG
  have hW_eq : F₀.atAngle (G + D - 2 * α) = W := by
    rw [← hend, switchCircleChart_atAngle O_star hr_star_pos (-H - α)]
    rfl
  have hval' : ∀ t ∈ Icc (G - D) (G + D - 2 * α),
      h (F₀.atAngle t) = hB + F₀.r * (t - (G - D)) := by
    intro t ht
    rw [switchCircleChart_atAngle O_star hr_star_pos t]
    exact hval t (by rwa [hend])
  have hreg := regular_switch_arc F₀ hα_pos hD_lt hval'
  rwa [← himg, hB_eq, hW_eq] at hreg

/-- 对 `Lean13E.switchArc_piece_props` 构造的 `hSwitch` 直接给出换向圆弧 `DT.Regular`。 -/
theorem regular_switchArc_self {O : ℝ → P} {r ξ : ℝ → ℝ} {G D α H hB : ℝ}
    (hH : H = -G - D + α)
    (hD_pos : 0 < D) (hD_lt : D < Real.pi / 2)
    (hα_pos : 0 < α) (hα_lt : α < D)
    (hξG : ξ G ∈ Icc (-1 : ℝ) 1)
    (hrG_pos : 0 < r G) (hξG_pos : 0 < ξ G) :
    let T := stripTop O r ξ G
    let B := stripBot O r ξ G
    let r_star := switchRadius (r G) (ξ G) D
    let O_star := switchCenter T r_star G D
    let W := switchExit O_star r_star H α
    let I := Icc (G - D) (-H - α)
    let hSwitch := paramPieceLabel I (switchArcPt O_star r_star) (switchArcLabel hB r_star G D)
    Regular (switchArcPt O_star r_star '' I) ({B, W} : Set P) hSwitch := by
  intro T B r_star O_star W I hSwitch
  have hsinD : 0 < Real.sin D := Real.sin_pos_of_pos_of_lt_pi hD_pos (by linarith [Real.pi_pos])
  have hr_star_pos : 0 < r_star := div_pos (mul_pos hrG_pos hξG_pos) hsinD
  have hwidth : (-H - α) - (G - D) < 2 * Real.pi := by linarith [Real.pi_pos]
  have hinj := switchArcPt_injOn (O_star := O_star) hr_star_pos hwidth
  exact regular_switchArc_actual hH hD_pos hD_lt hα_pos hξG hrG_pos hξG_pos
    (fun θ hθ => paramPieceLabel_apply hinj hθ)

/-! ## 第三部分：条带上下轨（`S.rail 1` / `S.rail (-1)`）局部斜率与 `DT.Regular` -/

/-- **条带上轨局部斜率条件**：直接从 `S : StripData` 与 `S.arcLen 1 (-X)` 导出非零连续速度与精确单位斜率。 -/
theorem strip_rail_top_local_slope (S : StripData) {X g : ℝ}
    (hX_mem : -X ∈ Icc S.lo S.hi) (hg : g ∈ Ioo S.lo S.hi) :
    let u := S.arcLen 1 (-X)
    let v := fun s => S.speed 1 s • S.tangent 1 s
    HasDerivAt (S.rail 1) (v g) g ∧
    ContinuousAt v g ∧
    v g ≠ 0 ∧
    0 < ‖v g‖ ∧
    HasDerivAt (labelTop X u) (S.speed 1 g) g ∧
    |S.speed 1 g| = ‖v g‖ ∧
    |S.speed 1 g| ≤ ‖v g‖ := by
  intro u v
  have hσ : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hgI : g ∈ Icc S.lo S.hi := Ioo_subset_Icc_self hg
  have hnorm : ‖v g‖ = S.speed 1 g := StripData.norm_rail_deriv S hσ hgI
  have hsp : 0 < S.speed 1 g := S.speed_pos hσ hgI
  have hpos : 0 < ‖v g‖ := by linarith
  have hne : v g ≠ 0 := fun hz => by rw [hz, norm_zero] at hpos; linarith
  have hcont : ContinuousAt v g :=
    (StripData.continuousOn_rail_deriv S (σ := 1)).continuousAt (Icc_mem_nhds hg.1 hg.2)
  have hdu : HasDerivAt (labelTop X u) (S.speed 1 g) g :=
    (S.hasDerivAt_arcLen hX_mem hg).const_add (2 * X)
  have habs : |S.speed 1 g| = ‖v g‖ := by rw [hnorm, abs_of_pos hsp]
  exact ⟨S.hasDerivAt_rail hσ hgI, hcont, hne, hpos, hdu, habs, habs.le⟩

/-- **条带下轨局部斜率条件**：直接从 `S : StripData` 与 `S.arcLen (-1) (-X)` 导出非零连续速度与精确单位斜率。 -/
theorem strip_rail_bot_local_slope (S : StripData) {X g : ℝ}
    (hX_mem : -X ∈ Icc S.lo S.hi) (hg : g ∈ Ioo S.lo S.hi) :
    let w := S.arcLen (-1) (-X)
    let v := fun s => S.speed (-1) s • S.tangent (-1) s
    HasDerivAt (S.rail (-1)) (v g) g ∧
    ContinuousAt v g ∧
    v g ≠ 0 ∧
    0 < ‖v g‖ ∧
    HasDerivAt (labelBot w) (S.speed (-1) g) g ∧
    |S.speed (-1) g| = ‖v g‖ ∧
    |S.speed (-1) g| ≤ ‖v g‖ := by
  intro w v
  have hσ : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have hgI : g ∈ Icc S.lo S.hi := Ioo_subset_Icc_self hg
  have hnorm : ‖v g‖ = S.speed (-1) g := StripData.norm_rail_deriv S hσ hgI
  have hsp : 0 < S.speed (-1) g := S.speed_pos hσ hgI
  have hpos : 0 < ‖v g‖ := by linarith
  have hne : v g ≠ 0 := fun hz => by rw [hz, norm_zero] at hpos; linarith
  have hcont : ContinuousAt v g :=
    (StripData.continuousOn_rail_deriv S (σ := -1)).continuousAt (Icc_mem_nhds hg.1 hg.2)
  have hdw : HasDerivAt (labelBot w) (S.speed (-1) g) g :=
    S.hasDerivAt_arcLen hX_mem hg
  have habs : |S.speed (-1) g| = ‖v g‖ := by rw [hnorm, abs_of_pos hsp]
  exact ⟨S.hasDerivAt_rail hσ hgI, hcont, hne, hpos, hdw, habs, habs.le⟩

/-- 条带上轨开区间内点直接导出局部 `1 + ε` 界。 -/
theorem strip_rail_top_local_near_unit (S : StripData) {X a b g₀ : ℝ}
    (hlo : S.lo < a) (hhi : b < S.hi) (hX_mem : -X ∈ Icc S.lo S.hi)
    (hg₀ : g₀ ∈ Ioo a b) {h : P → ℝ}
    (hval : ∀ g ∈ Icc a b, h (S.rail 1 g) = labelTop X (S.arcLen 1 (-X)) g)
    {e : ℝ} (he : 0 < e) :
    ∃ δ > 0, δ ≤ min (g₀ - a) (b - g₀) ∧
      ∀ g₁ ∈ Ioo (g₀ - δ) (g₀ + δ), ∀ g₂ ∈ Ioo (g₀ - δ) (g₀ + δ),
        |h (S.rail 1 g₂) - h (S.rail 1 g₁)| ≤
          (1 + e) * dist (S.rail 1 g₂) (S.rail 1 g₁) := by
  let r := min (g₀ - a) (b - g₀)
  have hr : 0 < r := lt_min (by linarith [hg₀.1]) (by linarith [hg₀.2])
  have hsub : ∀ g ∈ Ioo (g₀ - r) (g₀ + r), g ∈ Icc a b := fun g hg =>
    ⟨by linarith [hg.1, min_le_left (g₀ - a) (b - g₀)],
     by linarith [hg.2, min_le_right (g₀ - a) (b - g₀)]⟩
  have hsub_oo : ∀ g ∈ Ioo (g₀ - r) (g₀ + r), g ∈ Ioo S.lo S.hi := fun g hg =>
    ⟨lt_of_lt_of_le hlo (hsub g hg).1, lt_of_le_of_lt (hsub g hg).2 hhi⟩
  exact local_near_unit_of_nonzero_speed (t₀ := g₀) (r := r) hr
    (v := fun s => S.speed 1 s • S.tangent 1 s)
    (ld := S.speed 1)
    (fun g hg => (strip_rail_top_local_slope S hX_mem (hsub_oo g hg)).1)
    (strip_rail_top_local_slope S hX_mem (hsub_oo g₀ ⟨by linarith, by linarith⟩)).2.1
    (strip_rail_top_local_slope S hX_mem (hsub_oo g₀ ⟨by linarith, by linarith⟩)).2.2.1
    (fun g hg => by
      have heq : (h ∘ S.rail 1) =ᶠ[𝓝 g] labelTop X (S.arcLen 1 (-X)) := by
        filter_upwards [isOpen_Ioo.mem_nhds hg] with s hs
        exact hval s (hsub s hs)
      exact (strip_rail_top_local_slope S hX_mem (hsub_oo g hg)).2.2.2.2.1.congr_of_eventuallyEq heq)
    (fun g hg => (strip_rail_top_local_slope S hX_mem (hsub_oo g hg)).2.2.2.2.2.2)
    e he

/-- 条带下轨开区间内点直接导出局部 `1 + ε` 界。 -/
theorem strip_rail_bot_local_near_unit (S : StripData) {X a b g₀ : ℝ}
    (hlo : S.lo < a) (hhi : b < S.hi) (hX_mem : -X ∈ Icc S.lo S.hi)
    (hg₀ : g₀ ∈ Ioo a b) {h : P → ℝ}
    (hval : ∀ g ∈ Icc a b, h (S.rail (-1) g) = labelBot (S.arcLen (-1) (-X)) g)
    {e : ℝ} (he : 0 < e) :
    ∃ δ > 0, δ ≤ min (g₀ - a) (b - g₀) ∧
      ∀ g₁ ∈ Ioo (g₀ - δ) (g₀ + δ), ∀ g₂ ∈ Ioo (g₀ - δ) (g₀ + δ),
        |h (S.rail (-1) g₂) - h (S.rail (-1) g₁)| ≤
          (1 + e) * dist (S.rail (-1) g₂) (S.rail (-1) g₁) := by
  let r := min (g₀ - a) (b - g₀)
  have hr : 0 < r := lt_min (by linarith [hg₀.1]) (by linarith [hg₀.2])
  have hsub : ∀ g ∈ Ioo (g₀ - r) (g₀ + r), g ∈ Icc a b := fun g hg =>
    ⟨by linarith [hg.1, min_le_left (g₀ - a) (b - g₀)],
     by linarith [hg.2, min_le_right (g₀ - a) (b - g₀)]⟩
  have hsub_oo : ∀ g ∈ Ioo (g₀ - r) (g₀ + r), g ∈ Ioo S.lo S.hi := fun g hg =>
    ⟨lt_of_lt_of_le hlo (hsub g hg).1, lt_of_le_of_lt (hsub g hg).2 hhi⟩
  exact local_near_unit_of_nonzero_speed (t₀ := g₀) (r := r) hr
    (v := fun s => S.speed (-1) s • S.tangent (-1) s)
    (ld := S.speed (-1))
    (fun g hg => (strip_rail_bot_local_slope S hX_mem (hsub_oo g hg)).1)
    (strip_rail_bot_local_slope S hX_mem (hsub_oo g₀ ⟨by linarith, by linarith⟩)).2.1
    (strip_rail_bot_local_slope S hX_mem (hsub_oo g₀ ⟨by linarith, by linarith⟩)).2.2.1
    (fun g hg => by
      have heq : (h ∘ S.rail (-1)) =ᶠ[𝓝 g] labelBot (S.arcLen (-1) (-X)) := by
        filter_upwards [isOpen_Ioo.mem_nhds hg] with s hs
        exact hval s (hsub s hs)
      exact (strip_rail_bot_local_slope S hX_mem (hsub_oo g hg)).2.2.2.2.1.congr_of_eventuallyEq heq)
    (fun g hg => (strip_rail_bot_local_slope S hX_mem (hsub_oo g hg)).2.2.2.2.2.2)
    e he

/-- 对接 `R13D.StripData.regular_rail_top` 与 `Lean13E.strip_rail_piece_props`（上轨）。 -/
theorem regular_strip_top_actual (S : StripData) {X a b : ℝ}
    (hlo : S.lo < a) (hhi : b < S.hi) (hX_mem : -X ∈ Icc S.lo S.hi) {h : P → ℝ}
    (hval : ∀ g ∈ Icc a b, h (S.rail 1 g) = labelTop X (S.arcLen 1 (-X)) g) :
    Regular (S.rail 1 '' Icc a b) ({S.rail 1 a, S.rail 1 b} : Set P) h := by
  have hsub : Icc a b ⊆ Icc S.lo S.hi := fun g hg => ⟨hlo.le.trans hg.1, hg.2.trans hhi.le⟩
  have hsub_oo : Icc a b ⊆ Ioo S.lo S.hi := fun g hg =>
    ⟨lt_of_lt_of_le hlo hg.1, lt_of_le_of_lt hg.2 hhi⟩
  exact StripData.regular_rail_top S hsub hval
    (fun g hg => S.hasDerivAt_arcLen hX_mem (hsub_oo (Ioo_subset_Icc_self hg)))

/-- 对接 `R13D.StripData.regular_rail_bot` 与 `Lean13E.strip_rail_piece_props`（下轨）。 -/
theorem regular_strip_bot_actual (S : StripData) {X a b : ℝ}
    (hlo : S.lo < a) (hhi : b < S.hi) (hX_mem : -X ∈ Icc S.lo S.hi) {h : P → ℝ}
    (hval : ∀ g ∈ Icc a b, h (S.rail (-1) g) = labelBot (S.arcLen (-1) (-X)) g) :
    Regular (S.rail (-1) '' Icc a b) ({S.rail (-1) a, S.rail (-1) b} : Set P) h := by
  have hsub : Icc a b ⊆ Icc S.lo S.hi := fun g hg => ⟨hlo.le.trans hg.1, hg.2.trans hhi.le⟩
  have hsub_oo : Icc a b ⊆ Ioo S.lo S.hi := fun g hg =>
    ⟨lt_of_lt_of_le hlo hg.1, lt_of_le_of_lt hg.2 hhi⟩
  exact StripData.regular_rail_bot S hsub hval
    (fun g hg => S.hasDerivAt_arcLen hX_mem (hsub_oo (Ioo_subset_Icc_self hg)))

/-- `Lean13E.strip_rail_piece_props` 构造的 `hTop`/`hBot` 直接满足 `DT.Regular`。 -/
theorem regular_strip_rails_self (S : StripData) {X a b : ℝ}
    (hlo : S.lo < a) (hhi : b < S.hi) (hX_mem : -X ∈ Icc S.lo S.hi) :
    let u := S.arcLen 1 (-X)
    let v := S.arcLen (-1) (-X)
    let hTop := paramPieceLabel (Icc a b) (S.rail 1) (labelTop X u)
    let hBot := paramPieceLabel (Icc a b) (S.rail (-1)) (labelBot v)
    Regular (S.rail 1 '' Icc a b) ({S.rail 1 a, S.rail 1 b} : Set P) hTop ∧
    Regular (S.rail (-1) '' Icc a b) ({S.rail (-1) a, S.rail (-1) b} : Set P) hBot := by
  intro u v hTop hBot
  have hprops := strip_rail_piece_props S hlo hhi hX_mem
  exact ⟨regular_strip_top_actual S hlo hhi hX_mem hprops.2.2.1,
    regular_strip_bot_actual S hlo hhi hX_mem hprops.2.2.2.2.2⟩

/-! ## 第四部分：保护射线 `guardRaySet` 对接 `DT.GeoRay` 与轴向列 `Z` -/

/-- 将 `Lean13E.guardRaySet` 的参数 `(q, θ, w, ρ)` 精确转化为 `DT.GeoRay`。 -/
def guardRayToGeoRay (q : P) (θ : ℝ) {w ρ : ℝ} (hw : 0 < w) (hρ : 1 < ρ) : GeoRay where
  base := q
  dir := unitVec θ
  rad := w
  ratio := ρ⁻¹
  rad_nonneg := hw.le
  ratio_nonneg := inv_nonneg.mpr (by linarith)
  ratio_lt_one := inv_lt_one_of_one_lt₀ hρ

theorem guardRayToGeoRay_pt (q : P) (θ : ℝ) {w ρ : ℝ} (hw : 0 < w) (hρ : 1 < ρ) (l : ℕ) :
    (guardRayToGeoRay q θ hw hρ).pt l = guardRayPt q θ w ρ l := by
  simp [guardRayToGeoRay, GeoRay.pt, guardRayPt, inv_pow]

theorem guardRayToGeoRay_limitSet (q : P) (θ : ℝ) {w ρ : ℝ} (hw : 0 < w) (hρ : 1 < ρ) :
    (guardRayToGeoRay q θ hw hρ).limitSet = guardRaySet q θ w ρ := by
  ext z
  simp only [GeoRay.limitSet, guardRaySet, mem_insert_iff, mem_union, mem_singleton_iff, mem_range]
  exact or_congr_right (exists_congr fun l => by rw [guardRayToGeoRay_pt q θ hw hρ l])

/-- 任意 `Lean13E.guardRaySet` 对任意 `h`（含 `guardRayLabel`）在 `{q}` 外满足 `DT.Regular`。 -/
theorem regular_guardRaySet (q : P) (θ : ℝ) {w ρ : ℝ} (hw : 0 < w) (hρ : 1 < ρ) (h : P → ℝ) :
    Regular (guardRaySet q θ w ρ) ({q} : Set P) h := by
  rw [← guardRayToGeoRay_limitSet q θ hw hρ]
  exact regular_geoRay (guardRayToGeoRay q θ hw hρ) h

/-- 轴向保护列 `Z` 整列位于虚轴，因此在 `mirrorX` 下精确不变。 -/
theorem mirrorX_axial_Z_ray_eq {w ρ : ℝ} (hw : 0 < w) (hρ : 1 < ρ) :
    mirrorX '' guardRaySet centralZ (-(Real.pi / 2)) w ρ =
      guardRaySet centralZ (-(Real.pi / 2)) w ρ := by
  have hfix : ∀ z ∈ guardRaySet centralZ (-(Real.pi / 2)) w ρ, mirrorX z = z := by
    intro z hz
    have hz0 : z 0 = 0 := (axial_Z_ray_props hw hρ).2.1 z hz
    apply PiLp.ext
    intro i
    fin_cases i
    · simp [mirrorX_apply_zero, hz0]
    · simp [mirrorX]
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩; rwa [hfix u hu]
  · intro hz; exact ⟨z, hz, hfix z hz⟩

theorem regular_axial_Z_ray {w ρ : ℝ} (hw : 0 < w) (hρ : 1 < ρ) (h : P → ℝ) :
    Regular (guardRaySet centralZ (-(Real.pi / 2)) w ρ) ({centralZ} : Set P) h :=
  regular_guardRaySet centralZ (-(Real.pi / 2)) hw hρ h

/-! ## 第五部分：相似复制 `simIter E k j` 与镜像 `mirrorX` 的局部斜率条件与 `DT.Regular` 保持 -/

/-- `conjY` 的连续线性等距映射封装（用于证明 `simIter` 的精确导数穿透）。 -/
def conjYCLM : P →L[ℝ] P :=
  LinearMap.toContinuousLinearMap
    { toFun := conjY
      map_add' := fun x y => by
        apply PiLp.ext; intro i; fin_cases i
        · simp [conjY]
        · simp [conjY]; ring
      map_smul' := fun c x => by
        apply PiLp.ext; intro i; fin_cases i <;> simp [conjY] }

/-- `mirrorX` 的连续线性等距映射封装（用于证明镜像弧的精确导数穿透）。 -/
def mirrorXCLM : P →L[ℝ] P :=
  LinearMap.toContinuousLinearMap
    { toFun := mirrorX
      map_add' := fun x y => by
        apply PiLp.ext; intro i; fin_cases i
        · simp [mirrorX]; ring
        · simp [mirrorX]
      map_smul' := fun c x => by
        apply PiLp.ext; intro i; fin_cases i <;> simp [mirrorX] }

theorem norm_conjY (z : P) : ‖conjY z‖ = ‖z‖ := by
  have hsq : ‖conjY z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [norm2, norm2]; simp [conjY]
  nlinarith [norm_nonneg (conjY z), norm_nonneg z]

theorem norm_mirrorX (z : P) : ‖mirrorX z‖ = ‖z‖ := by
  have hsq : ‖mirrorX z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [norm2, norm2]; simp [mirrorX]
  nlinarith [norm_nonneg (mirrorX z), norm_nonneg z]

/-- 第 `j` 步相似变换的切向线性等距部分。 -/
def simIterDir (j : ℕ) (w : P) : P :=
  if j % 2 = 0 then w else conjY w

theorem norm_simIterDir (j : ℕ) (w : P) : ‖simIterDir j w‖ = ‖w‖ := by
  unfold simIterDir
  split_ifs
  · rfl
  · exact norm_conjY w

/-- 任意可微曲线经 `simIter E k j` 相似复制后的精确导数公式。 -/
theorem hasDerivAt_simIter_comp (E : P) (k : ℝ) (j : ℕ)
    {γ : ℝ → P} {v : P} {t : ℝ} (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s => simIter E k j (γ s)) (k ^ j • simIterDir j v) t := by
  have hform : (fun s => simIter E k j (γ s)) =
      fun s => E + k ^ j • (if j % 2 = 0 then γ s - E else conjY (γ s - E)) :=
    funext fun s => simIter_formula E k j (γ s)
  rw [hform]
  have hsub : HasDerivAt (fun s => γ s - E) v t := hγ.sub_const E
  by_cases hj : j % 2 = 0
  · simp only [hj, ↓reduceIte, simIterDir]
    exact (hsub.const_smul (k ^ j)).const_add E
  · simp only [hj, ↓reduceIte, simIterDir]
    have hconj : HasDerivAt (fun s => conjY (γ s - E)) (conjY v) t :=
      conjYCLM.hasFDerivAt.comp_hasDerivAt t hsub
    exact (hconj.const_smul (k ^ j)).const_add E

/-- 相似复制曲线的速度范数精确缩放 `k ^ j` 倍。 -/
theorem norm_simIter_deriv {k : ℝ} (hk : 0 < k) (j : ℕ) (v : P) :
    ‖k ^ j • simIterDir j v‖ = k ^ j * ‖v‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hk j), norm_simIterDir]

/-- 标签函数经 `labelIter P_star k j` 相似复制后的精确导数公式。 -/
theorem hasDerivAt_labelIter_comp (P_star k : ℝ) (j : ℕ)
    {l : ℝ → ℝ} {ld t : ℝ} (hl : HasDerivAt l ld t) :
    HasDerivAt (fun s => labelIter P_star k j (l s)) (k ^ j * ld) t := by
  unfold labelIter
  have h1 : HasDerivAt (fun s => P_star + k ^ j * (l s - P_star)) (0 + k ^ j * (ld - 0)) t :=
    (hasDerivAt_const t P_star).add ((hl.sub (hasDerivAt_const t P_star)).const_mul (k ^ j))
  simpa only [zero_add, sub_zero] using h1

/-- **相似复制通用局部斜率保持定理**：
    只要原曲线满足 `v ≠ 0` 与 `|ld| ≤ ‖v‖`（或取等），经任意第 `j` 层 `simIter E k j`
    与 `labelIter P_star k j` 复制后严格保持速度连续非零及完全相同的斜率界（与等号）！ -/
theorem simIter_local_slope (E : P) (P_star : ℝ) {k : ℝ} (hk : 0 < k) (j : ℕ)
    {γ v : ℝ → P} {l ld : ℝ → ℝ} {t : ℝ}
    (hγ : HasDerivAt γ (v t) t) (hv_cont : ContinuousAt v t) (hv_ne : v t ≠ 0)
    (hl : HasDerivAt l (ld t) t) (hbound : |ld t| ≤ ‖v t‖) :
    let vj := fun s => k ^ j • simIterDir j (v s)
    let lj := fun s => labelIter P_star k j (l s)
    let ldj := fun s => k ^ j * ld s
    HasDerivAt (fun s => simIter E k j (γ s)) (vj t) t ∧
    ContinuousAt vj t ∧
    vj t ≠ 0 ∧
    ‖vj t‖ = k ^ j * ‖v t‖ ∧
    HasDerivAt lj (ldj t) t ∧
    |ldj t| ≤ ‖vj t‖ ∧
    (|ld t| = ‖v t‖ → |ldj t| = ‖vj t‖) := by
  intro vj lj ldj
  have hkj_pos : 0 < k ^ j := pow_pos hk j
  have hnorm : ‖vj t‖ = k ^ j * ‖v t‖ := norm_simIter_deriv hk j (v t)
  have hne : vj t ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hnorm
    have hvn : 0 < ‖v t‖ := norm_pos_iff.mpr hv_ne
    nlinarith
  have hcont_dir : Continuous (simIterDir j) := by
    unfold simIterDir
    split_ifs
    · exact continuous_id
    · exact conjYCLM.continuous
  have hcont : ContinuousAt vj t :=
    (hcont_dir.continuousAt.comp hv_cont).const_smul (k ^ j)
  have habs_le : |ldj t| ≤ ‖vj t‖ := by
    dsimp [ldj]
    rw [abs_mul, abs_of_pos hkj_pos, hnorm]
    exact mul_le_mul_of_nonneg_left hbound hkj_pos.le
  have habs_eq : |ld t| = ‖v t‖ → |ldj t| = ‖vj t‖ := by
    intro heq
    dsimp [ldj]
    rw [abs_mul, abs_of_pos hkj_pos, hnorm, heq]
  exact ⟨hasDerivAt_simIter_comp E k j hγ, hcont, hne, hnorm,
    hasDerivAt_labelIter_comp P_star k j hl, habs_le, habs_eq⟩

/-- **相似复制通用局部 `1 + ε` 定理**（直接调用 `R13D.local_near_unit_of_nonzero_speed`）。 -/
theorem simIter_local_near_unit (E : P) (P_star : ℝ) {k : ℝ} (hk : 0 < k) (j : ℕ)
    {γ v : ℝ → P} {l ld : ℝ → ℝ} {t₀ r : ℝ} (hr : 0 < r)
    (hγ : ∀ t ∈ Ioo (t₀ - r) (t₀ + r), HasDerivAt γ (v t) t)
    (hv_cont : ContinuousAt v t₀) (hv_ne : v t₀ ≠ 0)
    (hl : ∀ t ∈ Ioo (t₀ - r) (t₀ + r), HasDerivAt l (ld t) t)
    (hbound : ∀ t ∈ Ioo (t₀ - r) (t₀ + r), |ld t| ≤ ‖v t‖)
    {e : ℝ} (he : 0 < e) :
    ∃ δ > 0, δ ≤ r ∧
      ∀ t₁ ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ t₂ ∈ Ioo (t₀ - δ) (t₀ + δ),
        |labelIter P_star k j (l t₂) - labelIter P_star k j (l t₁)| ≤
          (1 + e) * dist (simIter E k j (γ t₂)) (simIter E k j (γ t₁)) := by
  have ht₀ : t₀ ∈ Ioo (t₀ - r) (t₀ + r) := ⟨by linarith, by linarith⟩
  have h0 := simIter_local_slope E P_star hk j (hγ t₀ ht₀) hv_cont hv_ne (hl t₀ ht₀) (hbound t₀ ht₀)
  exact local_near_unit_of_nonzero_speed hr
    (v := fun s => k ^ j • simIterDir j (v s))
    (ld := fun s => k ^ j * ld s)
    (fun t ht => hasDerivAt_simIter_comp E k j (hγ t ht))
    h0.2.1 h0.2.2.1
    (fun t ht => hasDerivAt_labelIter_comp P_star k j (hl t ht))
    (fun t ht => by
      rw [abs_mul, abs_of_pos (pow_pos hk j), norm_simIter_deriv hk j (v t)]
      exact mul_le_mul_of_nonneg_left (hbound t ht) (pow_pos hk j).le)
    e he

/-- 特化：第 `j` 层相似复制**换向圆弧**精确单位斜率条件。 -/
theorem switchArc_simIter_local_slope (E O_star : P) (P_star : ℝ) {k r_star : ℝ}
    (hk : 0 < k) (hr : 0 < r_star) (j : ℕ) (hB G D θ : ℝ) :
    let vj := fun t => k ^ j • simIterDir j (r_star • normalVec t)
    HasDerivAt (fun t => simIter E k j (switchArcPt O_star r_star t)) (vj θ) θ ∧
    ContinuousAt vj θ ∧
    vj θ ≠ 0 ∧
    ‖vj θ‖ = k ^ j * r_star ∧
    HasDerivAt (fun t => labelIter P_star k j (switchArcLabel hB r_star G D t)) (k ^ j * r_star) θ ∧
    |k ^ j * r_star| = ‖vj θ‖ := by
  intro vj
  have hs := switchArc_local_slope O_star hr hB G D θ
  have hsi := simIter_local_slope E P_star hk j
    (γ := switchArcPt O_star r_star) (v := fun t => r_star • normalVec t)
    (l := switchArcLabel hB r_star G D) (ld := fun _ => r_star)
    hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.2
  refine ⟨hsi.1, hsi.2.1, hsi.2.2.1, ?_, hsi.2.2.2.2.1, hsi.2.2.2.2.2.2 hs.2.2.2.2.2.1⟩
  rw [hsi.2.2.2.1, norm_switchArcPt_deriv hr θ]

/-- 特化：第 `j` 层相似复制**条带上轨**精确单位斜率条件。 -/
theorem strip_top_simIter_local_slope (S : StripData) (E : P) (P_star : ℝ) {k X g : ℝ}
    (hk : 0 < k) (j : ℕ) (hX_mem : -X ∈ Icc S.lo S.hi) (hg : g ∈ Ioo S.lo S.hi) :
    let vj := fun s => k ^ j • simIterDir j (S.speed 1 s • S.tangent 1 s)
    HasDerivAt (fun s => simIter E k j (S.rail 1 s)) (vj g) g ∧
    ContinuousAt vj g ∧
    vj g ≠ 0 ∧
    ‖vj g‖ = k ^ j * S.speed 1 g ∧
    HasDerivAt (fun s => labelIter P_star k j (labelTop X (S.arcLen 1 (-X)) s)) (k ^ j * S.speed 1 g) g ∧
    |k ^ j * S.speed 1 g| = ‖vj g‖ := by
  intro vj
  have hs := strip_rail_top_local_slope S hX_mem hg
  have hsi := simIter_local_slope E P_star hk j
    (γ := S.rail 1) (v := fun s => S.speed 1 s • S.tangent 1 s)
    (l := labelTop X (S.arcLen 1 (-X))) (ld := S.speed 1)
    hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.2
  refine ⟨hsi.1, hsi.2.1, hsi.2.2.1, ?_, hsi.2.2.2.2.1, hsi.2.2.2.2.2.2 hs.2.2.2.2.2.1⟩
  rw [hsi.2.2.2.1, StripData.norm_rail_deriv S (by norm_num) (Ioo_subset_Icc_self hg)]

/-- 特化：第 `j` 层相似复制**条带下轨**精确单位斜率条件。 -/
theorem strip_bot_simIter_local_slope (S : StripData) (E : P) (P_star : ℝ) {k X g : ℝ}
    (hk : 0 < k) (j : ℕ) (hX_mem : -X ∈ Icc S.lo S.hi) (hg : g ∈ Ioo S.lo S.hi) :
    let vj := fun s => k ^ j • simIterDir j (S.speed (-1) s • S.tangent (-1) s)
    HasDerivAt (fun s => simIter E k j (S.rail (-1) s)) (vj g) g ∧
    ContinuousAt vj g ∧
    vj g ≠ 0 ∧
    ‖vj g‖ = k ^ j * S.speed (-1) g ∧
    HasDerivAt (fun s => labelIter P_star k j (labelBot (S.arcLen (-1) (-X)) s)) (k ^ j * S.speed (-1) g) g ∧
    |k ^ j * S.speed (-1) g| = ‖vj g‖ := by
  intro vj
  have hs := strip_rail_bot_local_slope S hX_mem hg
  have hsi := simIter_local_slope E P_star hk j
    (γ := S.rail (-1)) (v := fun s => S.speed (-1) s • S.tangent (-1) s)
    (l := labelBot (S.arcLen (-1) (-X))) (ld := S.speed (-1))
    hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.2
  refine ⟨hsi.1, hsi.2.1, hsi.2.2.1, ?_, hsi.2.2.2.2.1, hsi.2.2.2.2.2.2 hs.2.2.2.2.2.1⟩
  rw [hsi.2.2.2.1, StripData.norm_rail_deriv S (by norm_num) (Ioo_subset_Icc_self hg)]

/-- **镜像 `mirrorX` 通用局部斜率保持定理**（左臂与中央左半弧通用）。 -/
theorem mirrorX_local_slope {γ v : ℝ → P} {l ld : ℝ → ℝ} {t : ℝ}
    (hγ : HasDerivAt γ (v t) t) (hv_cont : ContinuousAt v t) (hv_ne : v t ≠ 0)
    (hl : HasDerivAt l (ld t) t) (hbound : |ld t| ≤ ‖v t‖) :
    HasDerivAt (fun s => mirrorX (γ s)) (mirrorX (v t)) t ∧
    ContinuousAt (fun s => mirrorX (v s)) t ∧
    mirrorX (v t) ≠ 0 ∧
    ‖mirrorX (v t)‖ = ‖v t‖ ∧
    HasDerivAt (fun s => -l s) (-ld t) t ∧
    |-ld t| ≤ ‖mirrorX (v t)‖ := by
  have hd : HasDerivAt (fun s => mirrorX (γ s)) (mirrorX (v t)) t :=
    mirrorXCLM.hasFDerivAt.comp_hasDerivAt t hγ
  have hcont : ContinuousAt (fun s => mirrorX (v s)) t :=
    mirrorXCLM.continuous.continuousAt.comp hv_cont
  have hnorm : ‖mirrorX (v t)‖ = ‖v t‖ := norm_mirrorX (v t)
  have hne : mirrorX (v t) ≠ 0 := by
    intro hz; rw [hz, norm_zero] at hnorm; exact hv_ne (norm_eq_zero.mp hnorm.symm)
  exact ⟨hd, hcont, hne, hnorm, hl.neg, by rwa [abs_neg, hnorm]⟩

/-- 从 `Lean13E.SelfSimLabelSpec` 自动导出 `R13D.fullConfig_regular_bundle` 所需的 `hlabel_iter`。 -/
theorem label_iter_scale_of_spec (L : SelfSimLabelSpec) (j : ℕ) :
    ∀ x ∈ L.T0, ∀ y ∈ L.T0,
      |L.hF (simIter L.E L.k j y) - L.hF (simIter L.E L.k j x)| =
        L.k ^ j * |L.hF y - L.hF x| := by
  intro x hx y hy
  rw [L.hF_on_layer j hy, L.hF_on_layer j hx,
    show L.hF y = L.hT0 y by simpa [simIter_zero] using L.hF_on_layer 0 hy,
    show L.hF x = L.hT0 x by simpa [simIter_zero] using L.hF_on_layer 0 hx]
  unfold labelIter
  have hsub : L.P_star + L.k ^ j * (L.hT0 y - L.P_star) -
      (L.P_star + L.k ^ j * (L.hT0 x - L.P_star)) = L.k ^ j * (L.hT0 y - L.hT0 x) := by ring
  rw [hsub, abs_mul, abs_of_pos (pow_pos L.hk0 j)]

/-- 从 `Lean13E.SelfSimLabelSpec` 自动导出 `R13D.fullConfig_regular_bundle` 所需的 `hlabel_mirror`。 -/
theorem label_mirror_scale_of_spec (L : SelfSimLabelSpec) (j : ℕ) :
    ∀ x ∈ simIter L.E L.k j '' L.T0, ∀ y ∈ simIter L.E L.k j '' L.T0,
      |L.hF (mirrorX y) - L.hF (mirrorX x)| = |L.hF y - L.hF x| := by
  intro x hx y hy
  have hxK : x ∈ L.KSet := Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hx⟩)))
  have hyK : y ∈ L.KSet := Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hy⟩)))
  rw [L.hF_antisymm hyK, L.hF_antisymm hxK]
  have : -L.hF y - -L.hF x = -(L.hF y - L.hF x) := by ring
  rw [this, abs_neg]

/-- 不假设 `Regular`：由实际换向圆弧 + 自相似标签伸缩直接导出第 `j` 层换向圆弧 `DT.Regular`。 -/
theorem regular_simIter_of_actual_switch (L : SelfSimLabelSpec) (j : ℕ)
    {O : ℝ → P} {r ξ : ℝ → ℝ} {G D α H hB : ℝ}
    (hH : H = -G - D + α)
    (hD_pos : 0 < D) (hD_lt : D < Real.pi / 2)
    (hα_pos : 0 < α)
    (hξG : ξ G ∈ Icc (-1 : ℝ) 1)
    (hrG_pos : 0 < r G) (hξG_pos : 0 < ξ G)
    (hsub_T0 : switchArcPt (switchCenter (stripTop O r ξ G) (switchRadius (r G) (ξ G) D) G D)
      (switchRadius (r G) (ξ G) D) '' Icc (G - D) (-H - α) ⊆ L.T0)
    (hval : ∀ θ ∈ Icc (G - D) (-H - α),
      let r_star := switchRadius (r G) (ξ G) D
      let O_star := switchCenter (stripTop O r ξ G) r_star G D
      L.hF (switchArcPt O_star r_star θ) = switchArcLabel hB r_star G D θ) :
    let B := stripBot O r ξ G
    let r_star := switchRadius (r G) (ξ G) D
    let O_star := switchCenter (stripTop O r ξ G) r_star G D
    let W := switchExit O_star r_star H α
    Regular (simIter L.E L.k j '' (switchArcPt O_star r_star '' Icc (G - D) (-H - α)))
      (simIter L.E L.k j '' ({B, W} : Set P)) L.hF := by
  intro B r_star O_star W
  refine regular_simIter L.E L.hk0 j
    (fun x hx y hy => label_iter_scale_of_spec L j x (hsub_T0 hx) y (hsub_T0 hy)) ?_
  exact regular_switchArc_actual hH hD_pos hD_lt hα_pos hξG hrG_pos hξG_pos hval

/-- 不假设 `Regular`：由实际条带上轨 + 自相似标签伸缩直接导出第 `j` 层上轨 `DT.Regular`。 -/
theorem regular_simIter_of_actual_rail_top (L : SelfSimLabelSpec) (j : ℕ)
    (S : StripData) {X a b : ℝ}
    (hlo : S.lo < a) (hhi : b < S.hi) (hX_mem : -X ∈ Icc S.lo S.hi)
    (hsub_T0 : S.rail 1 '' Icc a b ⊆ L.T0)
    (hval : ∀ g ∈ Icc a b, L.hF (S.rail 1 g) = labelTop X (S.arcLen 1 (-X)) g) :
    Regular (simIter L.E L.k j '' (S.rail 1 '' Icc a b))
      (simIter L.E L.k j '' ({S.rail 1 a, S.rail 1 b} : Set P)) L.hF := by
  refine regular_simIter L.E L.hk0 j
    (fun x hx y hy => label_iter_scale_of_spec L j x (hsub_T0 hx) y (hsub_T0 hy)) ?_
  exact regular_strip_top_actual S hlo hhi hX_mem hval

/-- 不假设 `Regular`：由实际条带下轨 + 自相似标签伸缩直接导出第 `j` 层下轨 `DT.Regular`。 -/
theorem regular_simIter_of_actual_rail_bot (L : SelfSimLabelSpec) (j : ℕ)
    (S : StripData) {X a b : ℝ}
    (hlo : S.lo < a) (hhi : b < S.hi) (hX_mem : -X ∈ Icc S.lo S.hi)
    (hsub_T0 : S.rail (-1) '' Icc a b ⊆ L.T0)
    (hval : ∀ g ∈ Icc a b, L.hF (S.rail (-1) g) = labelBot (S.arcLen (-1) (-X)) g) :
    Regular (simIter L.E L.k j '' (S.rail (-1) '' Icc a b))
      (simIter L.E L.k j '' ({S.rail (-1) a, S.rail (-1) b} : Set P)) L.hF := by
  refine regular_simIter L.E L.hk0 j
    (fun x hx y hy => label_iter_scale_of_spec L j x (hsub_T0 hx) y (hsub_T0 hy)) ?_
  exact regular_strip_bot_actual S hlo hhi hX_mem hval

/-! ## 第六部分：对接 `actual_geometric_pieces_joint_agreement`、无 `Regular` 假设组装与剩余分离条件 -/

/-- **五大实际片段联合斜率、正则性与衔接定理（零 `Regular` 假设）**：
    在 `Lean13E.actual_geometric_pieces_joint_agreement` 完全相同的参数下，一次性证明：
    1. 五大实际片段的紧性、各自标签连续性及全部衔接点（`i, C, Z, B, T, W, p_b(H), p_t(H)`）标签精确重合；
    2. 中央右半弧、条带上轨 `[-X, G]`、条带下轨 `[-X, G]`、换向圆弧 `[G - D, -H - α]`
       逐点满足连续非零速度与精确单位斜率等式 `|ld| = ‖v‖`；
    3. 五大实际片段**全部各自满足 `DT.Regular`**（且不假设任何 `Regular` 前提）。 -/
theorem actual_pieces_slope_and_regular_joint (S : StripData)
    {X G D α H wZ ρ : ℝ}
    (hlo : S.lo < -X) (hhi : G < S.hi)
    (hX0 : 0 < X) (hXpi : 2 * X < Real.pi) (hcosX : Real.cos X = X)
    (hXH : -X ≤ H) (hHG : H ≤ G) (hH : H = -G - D + α)
    (hD0 : 0 < D) (hDlt : D < Real.pi / 2)
    (hα0 : 0 < α) (hαlt : α < D)
    (hswitch : α + Real.sin α = D - Real.sin D)
    (hr0 : S.r (-X) = X / S.x (-X))
    (hO0 : S.O (-X) = (Real.cos (Real.pi / 2 - X) - S.r (-X) * S.c (-X)) • eVec (-X))
    (hwZ : 0 < wZ) (hρ : 1 < ρ) :
    let u := S.arcLen 1 (-X)
    let v := S.arcLen (-1) (-X)
    let T := S.rail 1 G
    let B := S.rail (-1) G
    let r_star := switchRadius (S.r G) (S.x G) D
    let O_star := switchCenter T r_star G D
    let W := switchExit O_star r_star H α
    let k := glueScale r_star α (S.r H) (S.x H)
    let hArcC := paramPieceLabel (Icc 0 1) (centralArcPt X) (centralArcLabel X)
    let hRayZ := guardRayLabel centralZ 0 (-(Real.pi / 2)) wZ ρ (fun _ => 0)
    let hTop := paramPieceLabel (Icc (-X) G) (S.rail 1) (labelTop X u)
    let hBot := paramPieceLabel (Icc (-X) G) (S.rail (-1)) (labelBot v)
    let hSwitch := paramPieceLabel (Icc (G - D) (-H - α)) (switchArcPt O_star r_star)
      (switchArcLabel (labelBot v G) r_star G D)
    let V := glueLabel (labelTop X u G) (labelBot v H) k
    ∃ (hk : 0 < k),
      let S_glue := glueSimilar T (S.rail (-1) H) k hk
      -- 1. 局部单位斜率条件（逐点取等号）
      (∀ s ∈ Ioo (0 : ℝ) 1, |2 * X| = ‖-(2 * X) • normalVec (Real.pi / 2 - 2 * X * s)‖) ∧
      (∀ g ∈ Ioo (-X) G, |S.speed 1 g| = ‖S.speed 1 g • S.tangent 1 g‖) ∧
      (∀ g ∈ Ioo (-X) G, |S.speed (-1) g| = ‖S.speed (-1) g • S.tangent (-1) g‖) ∧
      (∀ θ ∈ Ioo (G - D) (-H - α), |r_star| = ‖r_star • normalVec θ‖) ∧
      -- 2. 五大实际片段各自的 DT.Regular（零 Regular 假设）
      Regular (centralArcPt X '' Icc 0 1) ({vec2 0 1, centralC X} : Set P) hArcC ∧
      Regular (guardRaySet centralZ (-(Real.pi / 2)) wZ ρ) ({centralZ} : Set P) hRayZ ∧
      Regular (S.rail 1 '' Icc (-X) G) ({S.rail 1 (-X), T} : Set P) hTop ∧
      Regular (S.rail (-1) '' Icc (-X) G) ({S.rail (-1) (-X), B} : Set P) hBot ∧
      Regular (switchArcPt O_star r_star '' Icc (G - D) (-H - α)) ({B, W} : Set P) hSwitch ∧
      -- 3. 全部几何衔接点标签一致（来自 Lean13E）
      (hArcC (vec2 0 1) = 0 ∧
       S.rail 1 (-X) = centralC X ∧
       hArcC (centralC X) = hTop (S.rail 1 (-X)) ∧
       S.rail (-1) (-X) = centralZ ∧
       hRayZ centralZ = hBot (S.rail (-1) (-X)) ∧
       switchArcPt O_star r_star (G - D) = B ∧
       hBot B = hSwitch B ∧
       S_glue.f (S.rail (-1) H) = T ∧
       S_glue.f (S.rail 1 H) = W ∧
       V (hBot (S.rail (-1) H)) = hTop T ∧
       V (hTop (S.rail 1 H)) = hSwitch W) := by
  intro u v T B r_star O_star W k hArcC hRayZ hTop hBot hSwitch V
  have hXG : -X ≤ G := hXH.trans hHG
  have hX_mem : -X ∈ Icc S.lo S.hi := ⟨hlo.le, hXG.trans hhi.le⟩
  have hG_mem : G ∈ Icc S.lo S.hi := ⟨hlo.le.trans hXG, hhi.le⟩
  have hjoint := actual_geometric_pieces_joint_agreement S hlo hhi hX0 hXpi hcosX
    hXH hHG hH hD0 hDlt hα0 hαlt hswitch hr0 hO0 hwZ hρ
  obtain ⟨hk, _, _, _, _, _, hagree⟩ := hjoint
  have hsinD : 0 < Real.sin D := Real.sin_pos_of_pos_of_lt_pi hD0 (by linarith [Real.pi_pos])
  have hr_star_pos : 0 < r_star := div_pos (mul_pos (S.hr_pos G hG_mem) (S.x_pos hG_mem)) hsinD
  have hξG : S.x G ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [S.hx_lo G hG_mem], by linarith [S.hx_hi G hG_mem]⟩
  have hrails_reg := regular_strip_rails_self S hlo hhi hX_mem
  have hsw_reg := regular_switchArc_self (O := S.O) (r := S.r) (ξ := S.x) (hB := labelBot v G)
    hH hD0 hDlt hα0 hαlt hξG (S.hr_pos G hG_mem) (S.x_pos hG_mem)
  have hT_eq : stripTop S.O S.r S.x G = T := (S.rail_top_eq_stripTop G).symm
  have hB_eq : stripBot S.O S.r S.x G = B := (S.rail_bot_eq_stripBot G).symm
  rw [hT_eq, hB_eq] at hsw_reg
  refine ⟨hk,
    fun s _ => (centralArc_local_slope hX0 s).2.2.2.2.2.1,
    fun g hg => (strip_rail_top_local_slope S hX_mem ⟨lt_trans hlo hg.1, lt_trans hg.2 hhi⟩).2.2.2.2.2.1,
    fun g hg => (strip_rail_bot_local_slope S hX_mem ⟨lt_trans hlo hg.1, lt_trans hg.2 hhi⟩).2.2.2.2.2.1,
    fun θ _ => (switchArc_local_slope O_star hr_star_pos (labelBot v G) G D θ).2.2.2.2.2.1,
    regular_centralArc_right_self hX0 hXpi,
    regular_axial_Z_ray hwZ hρ hRayZ,
    hrails_reg.1,
    hrails_reg.2,
    hsw_reg,
    hagree⟩

/-- **由实际 `Lean13E_ActualKh` 弧段构造 `R13D.TemplateSpec`（无 `Regular` 假设）**。 -/
def actualTemplateSpec {h : P → ℝ} (S : StripData)
    {X a b G D α H hB : ℝ}
    (hlo : S.lo < a) (hhi : b < S.hi) (hab : a ≤ b) (hX_mem : -X ∈ Icc S.lo S.hi)
    (hval_top : ∀ g ∈ Icc a b, h (S.rail 1 g) = labelTop X (S.arcLen 1 (-X)) g)
    (hval_bot : ∀ g ∈ Icc a b, h (S.rail (-1) g) = labelBot (S.arcLen (-1) (-X)) g)
    (hH : H = -G - D + α)
    (hD_pos : 0 < D) (hD_lt : D < Real.pi / 2)
    (hα_pos : 0 < α) (hα_lt : α < D)
    (_hξG : S.x G ∈ Icc (-1 : ℝ) 1)
    (hG_mem : G ∈ Icc S.lo S.hi)
    (hval_sw : ∀ θ ∈ Icc (G - D) (-H - α),
      let r_star := switchRadius (S.r G) (S.x G) D
      let O_star := switchCenter (S.rail 1 G) r_star G D
      h (switchArcPt O_star r_star θ) = switchArcLabel hB r_star G D θ)
    (numRays : ℕ) (rays : Fin numRays → GeoRay) (extra : Finset P) :
    TemplateSpec h :=
  let hsinD : 0 < Real.sin D := Real.sin_pos_of_pos_of_lt_pi hD_pos (by linarith [Real.pi_pos])
  let r_star := switchRadius (S.r G) (S.x G) D
  let hr_star_pos : 0 < r_star := by
    dsimp [r_star, switchRadius]
    have h1 := S.hr_pos G hG_mem
    have h2 := S.x_pos hG_mem
    positivity
  let O_star := switchCenter (S.rail 1 G) r_star G D
  let F₀ := switchCircleChart O_star r_star hr_star_pos
  { strip := S
    a := a
    b := b
    hab := hab
    hsub_strip := fun g hg => ⟨hlo.le.trans hg.1, hg.2.trans hhi.le⟩
    u := S.arcLen 1 (-X)
    v := S.arcLen (-1) (-X)
    X := X
    hval_top := hval_top
    hval_bot := hval_bot
    hu := fun g hg => S.hasDerivAt_arcLen hX_mem ⟨lt_of_lt_of_le hlo hg.1.le, lt_of_le_of_lt hg.2.le hhi⟩
    hv := fun g hg => S.hasDerivAt_arcLen hX_mem ⟨lt_of_lt_of_le hlo hg.1.le, lt_of_le_of_lt hg.2.le hhi⟩
    sw := F₀
    l₀ := G - D
    r₀ := -H - α
    hlr₀ := by linarith
    hspan₀ := by linarith [Real.pi_pos]
    sw_ld := fun _ => r_star
    hsw_l := fun θ hθ => by
      have heq : (h ∘ F₀.atAngle) =ᶠ[𝓝 θ] switchArcLabel hB r_star G D := by
        filter_upwards [isOpen_Ioo.mem_nhds hθ] with s hs
        show h (F₀.atAngle s) = switchArcLabel hB r_star G D s
        change h (switchArcPt O_star r_star s) = switchArcLabel hB r_star G D s
        exact hval_sw s (Ioo_subset_Icc_self hs)
      exact (hasDerivAt_switchArcLabel hB r_star G D θ).congr_of_eventuallyEq heq
    hsw_bound := fun θ _ => by
      change |r_star| ≤ r_star
      rw [abs_of_pos hr_star_pos]
    numRays := numRays
    rays := rays
    extra := extra }

/-- **模板层剩余分离条件打包（显式列出 8 组有限内部交集分离，无 `Regular` 假设）**。 -/
structure TemplateSepConds {h : P → ℝ} (M : TemplateSpec h) : Prop where
  h_tb : M.topArc ∩ M.botArc ⊆ M.excSet
  h_ts : M.topArc ∩ M.swArc ⊆ M.excSet
  h_bs : M.botArc ∩ M.swArc ⊆ M.excSet
  h_tr : M.topArc ∩ M.rayUnion ⊆ M.excSet
  h_br : M.botArc ∩ M.rayUnion ⊆ M.excSet
  h_sr : M.swArc ∩ M.rayUnion ⊆ M.excSet
  h_rr : ∀ i j : Fin M.numRays, i ≠ j → (M.rays i).limitSet ∩ (M.rays j).limitSet ⊆ M.excSet
  h_extra : (M.topArc ∪ M.botArc ∪ M.swArc ∪ M.rayUnion) ∩ (M.extra : Set P) ⊆ M.excSet

/-- 从模板内 8 组分离条件导出 `T0` 的紧性、可数有限例外集与 `DT.Regular`（零 `Regular` 假设）。 -/
theorem regular_actualTemplate_of_separations {h : P → ℝ} (M : TemplateSpec h)
    (sep : TemplateSepConds M) :
    IsCompact M.carrier ∧
    IsCompact M.excSet ∧
    M.excSet.Countable ∧
    M.excSet ⊆ M.carrier ∧
    Regular M.carrier M.excSet h :=
  ⟨M.isCompact_carrier,
   M.excSet_finite.isCompact,
   M.excSet_finite.countable,
   M.excSet_subset_carrier,
   M.regular_carrier sep.h_tb sep.h_ts sep.h_bs sep.h_tr sep.h_br sep.h_sr sep.h_rr sep.h_extra⟩

/-- **实际核心片段规范（用于构建对称核心 `Core ∪ mirrorX '' Core`，不假设 `Regular`）**：
    包含中央右半弧、轴向保护列 `Z`、核心条带上下轨、若干额外保护射线 `GeoRay` 及有限附加点集；
    在对称并集中自动合并左右中央半弧为 `centralArcFull X`，**将纵轴中点 `(0, 1)` 移出例外集**！ -/
structure ActualCoreSpec (h : P → ℝ) where
  X : ℝ
  hX0 : 0 < X
  hXpi : 2 * X < Real.pi
  hval_central : ∀ u ∈ Icc (0 : ℝ) 1, h (centralArcPt X u) = centralArcLabel X u
  hanti_central : ∀ z ∈ centralArcPt X '' Icc 0 1, h (mirrorX z) = -h z
  wZ : ℝ
  ρZ : ℝ
  hwZ : 0 < wZ
  hρZ : 1 < ρZ
  strip : StripData
  a : ℝ
  b : ℝ
  hab : a ≤ b
  hlo : strip.lo < a
  hhi : b < strip.hi
  hX_mem : -X ∈ Icc strip.lo strip.hi
  hval_top : ∀ g ∈ Icc a b, h (strip.rail 1 g) = labelTop X (strip.arcLen 1 (-X)) g
  hval_bot : ∀ g ∈ Icc a b, h (strip.rail (-1) g) = labelBot (strip.arcLen (-1) (-X)) g
  hanti_top : ∀ z ∈ strip.rail 1 '' Icc a b, h (mirrorX z) = -h z
  hanti_bot : ∀ z ∈ strip.rail (-1) '' Icc a b, h (mirrorX z) = -h z
  numRays : ℕ
  rays : Fin numRays → GeoRay
  extra : Finset P

namespace ActualCoreSpec

def cArcRight {h : P → ℝ} (C : ActualCoreSpec h) : Set P := centralArcPt C.X '' Icc 0 1
def zRay {h : P → ℝ} (C : ActualCoreSpec h) : Set P := guardRaySet centralZ (-(Real.pi / 2)) C.wZ C.ρZ
def topArc {h : P → ℝ} (C : ActualCoreSpec h) : Set P := C.strip.rail 1 '' Icc C.a C.b
def botArc {h : P → ℝ} (C : ActualCoreSpec h) : Set P := C.strip.rail (-1) '' Icc C.a C.b
def rayUnion {h : P → ℝ} (C : ActualCoreSpec h) : Set P := ⋃ i : Fin C.numRays, (C.rays i).limitSet

/-- 右侧核心点集 `Core`。 -/
def carrier {h : P → ℝ} (C : ActualCoreSpec h) : Set P :=
  C.cArcRight ∪ C.zRay ∪ C.topArc ∪ C.botArc ∪ C.rayUnion ∪ (C.extra : Set P)

/-- 右侧核心有限例外集 `A_core`（注意：包含 `i = (0, 1)` 与否不影响对称核心去除 `i`！）。 -/
def excRight {h : P → ℝ} (C : ActualCoreSpec h) : Set P :=
  {centralC C.X, centralZ,
   C.strip.rail 1 C.a, C.strip.rail 1 C.b,
   C.strip.rail (-1) C.a, C.strip.rail (-1) C.b} ∪
  (⋃ i : Fin C.numRays, {(C.rays i).base})

/-- 对称核心有限例外集 `A_core ∪ mirrorX '' A_core`（**不含纵轴中点 `(0, 1)`**！）。 -/
def excSymm {h : P → ℝ} (C : ActualCoreSpec h) : Set P :=
  C.excRight ∪ mirrorX '' C.excRight

/-- 对称核心 `Core ∪ mirrorX '' Core`。 -/
def carrierSymm {h : P → ℝ} (C : ActualCoreSpec h) : Set P :=
  C.carrier ∪ mirrorX '' C.carrier

theorem excRight_finite {h : P → ℝ} (C : ActualCoreSpec h) : C.excRight.Finite := by
  unfold excRight
  exact (Set.toFinite _).union (Set.finite_iUnion fun _ => Set.finite_singleton _)

theorem excRight_subset_carrier {h : P → ℝ} (C : ActualCoreSpec h) : C.excRight ⊆ C.carrier := by
  intro z hz
  rcases hz with h1 | h2
  · simp only [mem_insert_iff, mem_singleton_iff] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, centralArcPt_one C.X⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨C.a, ⟨le_rfl, C.hab⟩, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨C.b, ⟨C.hab, le_rfl⟩, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨C.a, ⟨le_rfl, C.hab⟩, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨C.b, ⟨C.hab, le_rfl⟩, rfl⟩))
  · obtain ⟨i, hi⟩ := mem_iUnion.mp h2
    rw [mem_singleton_iff] at hi; subst hi
    exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i, (C.rays i).base_mem_limitSet⟩))

theorem isCompact_carrier {h : P → ℝ} (C : ActualCoreSpec h) : IsCompact C.carrier := by
  have hc : IsCompact C.cArcRight := (centralArc_piece_props C.hX0 C.hXpi).2.1
  have hz : IsCompact C.zRay := (axial_Z_ray_props C.hwZ C.hρZ).1
  have hsub : Icc C.a C.b ⊆ Icc C.strip.lo C.strip.hi :=
    fun g hg => ⟨C.hlo.le.trans hg.1, hg.2.trans C.hhi.le⟩
  have ht : IsCompact C.topArc :=
    isCompact_Icc.image_of_continuousOn
      (fun g hg => (C.strip.hasDerivAt_rail (by norm_num) (hsub hg)).continuousAt.continuousWithinAt)
  have hb : IsCompact C.botArc :=
    isCompact_Icc.image_of_continuousOn
      (fun g hg => (C.strip.hasDerivAt_rail (by norm_num) (hsub hg)).continuousAt.continuousWithinAt)
  have hr : IsCompact C.rayUnion :=
    isCompact_iUnion fun i => (C.rays i).isCompact_limitSet
  exact (((((hc.union hz).union ht).union hb).union hr).union C.extra.finite_toSet.isCompact)

/-- 对称核心内部有限分片分离条件（**全部不含 `Regular` 假设**）。 -/
structure SepConds {h : P → ℝ} (C : ActualCoreSpec h) : Prop where
  h_ct : centralArcFull C.X ∩ (C.topArc ∪ mirrorX '' C.topArc) ⊆ C.excSymm
  h_cb : centralArcFull C.X ∩ (C.botArc ∪ mirrorX '' C.botArc) ⊆ C.excSymm
  h_cz : centralArcFull C.X ∩ C.zRay ⊆ C.excSymm
  h_cr : centralArcFull C.X ∩ (C.rayUnion ∪ mirrorX '' C.rayUnion) ⊆ C.excSymm
  h_zt : C.zRay ∩ (C.topArc ∪ mirrorX '' C.topArc) ⊆ C.excSymm
  h_zb : C.zRay ∩ (C.botArc ∪ mirrorX '' C.botArc) ⊆ C.excSymm
  h_zr : C.zRay ∩ (C.rayUnion ∪ mirrorX '' C.rayUnion) ⊆ C.excSymm
  h_tb : (C.topArc ∪ mirrorX '' C.topArc) ∩ (C.botArc ∪ mirrorX '' C.botArc) ⊆ C.excSymm
  h_tt : C.topArc ∩ mirrorX '' C.topArc ⊆ C.excSymm
  h_bb : C.botArc ∩ mirrorX '' C.botArc ⊆ C.excSymm
  h_tr : (C.topArc ∪ mirrorX '' C.topArc) ∩ (C.rayUnion ∪ mirrorX '' C.rayUnion) ⊆ C.excSymm
  h_br : (C.botArc ∪ mirrorX '' C.botArc) ∩ (C.rayUnion ∪ mirrorX '' C.rayUnion) ⊆ C.excSymm
  h_rr : ∀ i j : Fin C.numRays, i ≠ j → (C.rays i).limitSet ∩ (C.rays j).limitSet ⊆ C.excRight
  h_rr_m : C.rayUnion ∩ mirrorX '' C.rayUnion ⊆ C.excSymm
  h_extra : (centralArcFull C.X ∪ C.zRay ∪ (C.topArc ∪ mirrorX '' C.topArc) ∪
    (C.botArc ∪ mirrorX '' C.botArc) ∪ (C.rayUnion ∪ mirrorX '' C.rayUnion)) ∩
    ((C.extra : Set P) ∪ mirrorX '' (C.extra : Set P)) ⊆ C.excSymm

/-- **对称核心 `DT.Regular` 组装定理（零 `Regular` 假设，且不把 `(0, 1)` 塞入例外集！）**。 -/
theorem regular_carrierSymm {h : P → ℝ} (C : ActualCoreSpec h) (sep : C.SepConds) :
    Regular C.carrierSymm C.excSymm h := by
  have hA_fin : C.excSymm.Finite := C.excRight_finite.union (C.excRight_finite.image mirrorX)
  have hA_cl : IsClosed C.excSymm := hA_fin.isClosed
  have hsub : Icc C.a C.b ⊆ Icc C.strip.lo C.strip.hi :=
    fun g hg => ⟨C.hlo.le.trans hg.1, hg.2.trans C.hhi.le⟩
  -- 重排对称核心为 6 块闭集
  let P_c := centralArcFull C.X
  let P_z := C.zRay
  let P_t := C.topArc ∪ mirrorX '' C.topArc
  let P_b := C.botArc ∪ mirrorX '' C.botArc
  let P_r := C.rayUnion ∪ mirrorX '' C.rayUnion
  let P_e := (C.extra : Set P) ∪ mirrorX '' (C.extra : Set P)
  have hP_eq : C.carrierSymm = P_c ∪ P_z ∪ P_t ∪ P_b ∪ P_r ∪ P_e := by
    have hmz : mirrorX '' C.zRay = C.zRay := mirrorX_axial_Z_ray_eq C.hwZ C.hρZ
    dsimp only [carrierSymm, carrier, cArcRight, P_c, P_z, P_t, P_b, P_r, P_e, centralArcFull]
    simp only [image_union, hmz]
    ac_rfl
  rw [hP_eq]
  -- 闭性
  have hc_cl : IsClosed P_c := by
    have h1 := (centralArc_piece_props C.hX0 C.hXpi).2.1
    exact (h1.union (h1.image continuous_mirrorX)).isClosed
  have hz_cl : IsClosed P_z := (axial_Z_ray_props C.hwZ C.hρZ).1.isClosed
  have ht0_cl : IsCompact C.topArc :=
    isCompact_Icc.image_of_continuousOn
      (fun g hg => (C.strip.hasDerivAt_rail (by norm_num) (hsub hg)).continuousAt.continuousWithinAt)
  have hb0_cl : IsCompact C.botArc :=
    isCompact_Icc.image_of_continuousOn
      (fun g hg => (C.strip.hasDerivAt_rail (by norm_num) (hsub hg)).continuousAt.continuousWithinAt)
  have ht_cl : IsClosed P_t := (ht0_cl.union (ht0_cl.image continuous_mirrorX)).isClosed
  have hb_cl : IsClosed P_b := (hb0_cl.union (hb0_cl.image continuous_mirrorX)).isClosed
  have hr0_comp : IsCompact C.rayUnion := isCompact_iUnion fun i => (C.rays i).isCompact_limitSet
  have hr_cl : IsClosed P_r := (hr0_comp.union (hr0_comp.image continuous_mirrorX)).isClosed
  -- 每块由实际弧段斜率/GeoRay 直接导出 DT.Regular（零 Regular 假设！）
  have hreg_c : Regular P_c C.excSymm h := by
    refine regular_mono_exc ?_ (regular_centralArcFull C.hX0 C.hXpi C.hval_central C.hanti_central)
    rintro z (rfl | rfl)
    · exact Or.inl (Or.inl (by simp))
    · exact Or.inr ⟨centralC C.X, Or.inl (by simp), rfl⟩
  have hreg_z : Regular P_z C.excSymm h := by
    refine regular_mono_exc ?_ (regular_axial_Z_ray C.hwZ C.hρZ h)
    rintro z rfl
    exact Or.inl (Or.inl (by simp))
  have hreg_t0 : Regular C.topArc C.excRight h :=
    regular_mono_exc (fun z hz => by rcases hz with rfl | rfl <;> exact Or.inl (by simp))
      (regular_strip_top_actual C.strip C.hlo C.hhi C.hX_mem C.hval_top)
  have hreg_t : Regular P_t C.excSymm h := by
    refine regular_union_closed hA_cl ht0_cl.isClosed (ht0_cl.image continuous_mirrorX).isClosed
      sep.h_tt ?_ ?_
    · exact regular_mono_exc (fun z hz => Or.inl hz) hreg_t0
    · exact regular_mono_exc (fun z hz => Or.inr hz)
        (regular_mirrorX_neg C.hanti_top hreg_t0)
  have hreg_b0 : Regular C.botArc C.excRight h :=
    regular_mono_exc (fun z hz => by rcases hz with rfl | rfl <;> exact Or.inl (by simp))
      (regular_strip_bot_actual C.strip C.hlo C.hhi C.hX_mem C.hval_bot)
  have hreg_b : Regular P_b C.excSymm h := by
    refine regular_union_closed hA_cl hb0_cl.isClosed (hb0_cl.image continuous_mirrorX).isClosed
      sep.h_bb ?_ ?_
    · exact regular_mono_exc (fun z hz => Or.inl hz) hreg_b0
    · exact regular_mono_exc (fun z hz => Or.inr hz)
        (regular_mirrorX_neg C.hanti_bot hreg_b0)
  have hreg_r0 : Regular C.rayUnion C.excRight h :=
    regular_rayFamily C.rays h C.excRight_finite.isClosed
      (fun i => Or.inr (mem_iUnion.mpr ⟨i, rfl⟩)) sep.h_rr
  have hreg_r : Regular P_r C.excSymm h := by
    refine regular_union_closed hA_cl hr0_comp.isClosed (hr0_comp.image continuous_mirrorX).isClosed
      sep.h_rr_m ?_ ?_
    · exact regular_mono_exc (fun z hz => Or.inl hz) hreg_r0
    · refine regular_mono_exc (fun z hz => Or.inr hz) ?_
      have hreg_each : ∀ i : Fin C.numRays,
          Regular (mirrorX '' (C.rays i).limitSet) (mirrorX '' C.excRight) h := by
        intro i
        have hray_m : mirrorX '' (C.rays i).limitSet =
            (GeoRay.mk (mirrorX (C.rays i).base) (mirrorX (C.rays i).dir)
              (C.rays i).rad (C.rays i).ratio (C.rays i).rad_nonneg
              (C.rays i).ratio_nonneg (C.rays i).ratio_lt_one).limitSet := by
          ext z
          constructor
          · rintro ⟨u, hu, rfl⟩
            rcases hu with rfl | ⟨l, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨l, by
                show mirrorX (C.rays i).base + ((C.rays i).rad * (C.rays i).ratio ^ l) • mirrorX (C.rays i).dir =
                  mirrorX ((C.rays i).base + ((C.rays i).rad * (C.rays i).ratio ^ l) • (C.rays i).dir)
                change mirrorXCLM _ + _ • mirrorXCLM _ = mirrorXCLM _
                rw [map_add, map_smul]⟩
          · intro hz
            rcases hz with rfl | ⟨l, rfl⟩
            · exact ⟨(C.rays i).base, Or.inl rfl, rfl⟩
            · exact ⟨(C.rays i).pt l, Or.inr ⟨l, rfl⟩, by
                show mirrorX ((C.rays i).base + ((C.rays i).rad * (C.rays i).ratio ^ l) • (C.rays i).dir) =
                  mirrorX (C.rays i).base + ((C.rays i).rad * (C.rays i).ratio ^ l) • mirrorX (C.rays i).dir
                change mirrorXCLM _ = mirrorXCLM _ + _ • mirrorXCLM _
                rw [map_add, map_smul]⟩
        rw [hray_m]
        refine regular_mono_exc ?_ (regular_geoRay _ h)
        rintro z rfl
        exact ⟨(C.rays i).base, Or.inr (mem_iUnion.mpr ⟨i, rfl⟩), rfl⟩
      rw [show mirrorX '' C.rayUnion = ⋃ i : Fin C.numRays, mirrorX '' (C.rays i).limitSet by
        simp [rayUnion, image_iUnion]]
      refine regular_finite_iUnion (C.excRight_finite.image mirrorX).isClosed
        (fun i => ((C.rays i).isCompact_limitSet.image continuous_mirrorX).isClosed)
        (fun i j hij z ⟨⟨u, hu, hzu⟩, ⟨v, hv, hzv⟩⟩ => ?_) hreg_each
      have huv : u = v := by
        have := congrArg mirrorX (hzu.trans hzv.symm)
        rwa [mirrorX_involutive, mirrorX_involutive] at this
      subst huv
      exact ⟨u, sep.h_rr i j hij ⟨hu, hv⟩, hzu⟩
  -- 逐次拼接 5 块闭集 + 有限孤立点集
  have h1 : Regular (P_c ∪ P_z) C.excSymm h :=
    regular_union_closed hA_cl hc_cl hz_cl sep.h_cz hreg_c hreg_z
  have h2 : Regular (P_c ∪ P_z ∪ P_t) C.excSymm h :=
    regular_union_closed hA_cl (hc_cl.union hz_cl) ht_cl
      (fun z ⟨hz1, hz2⟩ => hz1.elim (fun h => sep.h_ct ⟨h, hz2⟩) (fun h => sep.h_zt ⟨h, hz2⟩))
      h1 hreg_t
  have h3 : Regular (P_c ∪ P_z ∪ P_t ∪ P_b) C.excSymm h :=
    regular_union_closed hA_cl ((hc_cl.union hz_cl).union ht_cl) hb_cl
      (fun z ⟨hz1, hz2⟩ => hz1.elim (fun h12 => h12.elim (fun h => sep.h_cb ⟨h, hz2⟩)
        (fun h => sep.h_zb ⟨h, hz2⟩)) (fun h => sep.h_tb ⟨h, hz2⟩))
      h2 hreg_b
  have h4 : Regular (P_c ∪ P_z ∪ P_t ∪ P_b ∪ P_r) C.excSymm h :=
    regular_union_closed hA_cl (((hc_cl.union hz_cl).union ht_cl).union hb_cl) hr_cl
      (fun z ⟨hz1, hz2⟩ => hz1.elim (fun h123 => h123.elim (fun h12 => h12.elim
        (fun h => sep.h_cr ⟨h, hz2⟩) (fun h => sep.h_zr ⟨h, hz2⟩))
        (fun h => sep.h_tr ⟨h, hz2⟩)) (fun h => sep.h_br ⟨h, hz2⟩))
      h3 hreg_r
  have he_fin : P_e.Finite := C.extra.finite_toSet.union (C.extra.finite_toSet.image mirrorX)
  exact regular_union_finite_isolated hA_cl
    ((((hc_cl.union hz_cl).union ht_cl).union hb_cl).union hr_cl)
    he_fin sep.h_extra h4

end ActualCoreSpec

/-- **端到端双臂构型 `DT.Regular` 总装（全程零 `Regular` 假设）**：
    将 `ActualCoreSpec`、`TemplateSpec`（由 `actualTemplateSpec` 从 `Lean13E` 弧段构造）、
    `SelfSimLabelSpec` 与 `R13D.fullConfig_regular_bundle_concrete` 无缝拼接。
    **全部剩余未证前提均为显式参数**：
    1. 核心内部有限分离 `coreSep` 与模板内部有限分离 `tplSep`；
    2. 4 组近邻层有限交集分离：`T0 ∩ S(T0)`、`T0 ∩ S²(T0)`、`Core ∩ T0`、`Core ∩ S(T0)`；
    3. 严格右半平面 `∀ z ∈ T0, 0 < z 0` 及具体数值环界 `k, m, E 0, Rmin, Rmax, Rcore`
       （注：`SelfSimLabelSpec` 仅提供弱不等式 `0 ≤ z 0` 与未拆出 `m` 的 `rMin, rMax, rCore`）。 -/
theorem fullConfig_regular_from_actual_pieces
    (L : SelfSimLabelSpec)
    (C : ActualCoreSpec L.hF)
    (M : TemplateSpec L.hF)
    {m : ℝ}
    (hCore_eq : L.Core = C.carrier)
    (hT0_eq : L.T0 = M.carrier)
    (coreSep : C.SepConds)
    (tplSep : TemplateSepConds M)
    (hk_lo : 0.036 < L.k) (hk_hi : L.k < 0.038)
    (hm_lo : 0.000758 < m) (hm_hi : m < 0.000759)
    (hEx : 1.06 < L.E 0)
    (hT0_min : ∀ z ∈ L.T0, (1.35 : ℝ) * m ≤ dist L.E z)
    (hT0_max : ∀ z ∈ L.T0, dist L.E z ≤ (987 : ℝ) * m)
    (hCore_min : ∀ z ∈ L.Core, (33.4 : ℝ) * m ≤ dist L.E z)
    (hT0_x_pos : ∀ z ∈ L.T0, 0 < z 0)
    (hinter_T1 : L.T0 ∩ (simIter L.E L.k 1 '' L.T0) ⊆ M.excSet)
    (hinter_T2 : L.T0 ∩ (simIter L.E L.k 2 '' L.T0) ⊆ M.excSet)
    (hinter_C0 : L.Core ∩ L.T0 ⊆ rightArmExc C.excRight M.excSet L.E L.k)
    (hinter_C1 : L.Core ∩ (simIter L.E L.k 1 '' L.T0) ⊆ rightArmExc C.excRight M.excSet L.E L.k) :
    IsCompact L.KSet ∧
    IsCompact (fullConfigExc C.excRight M.excSet L.E L.k) ∧
    (fullConfigExc C.excRight M.excSet L.E L.k).Countable ∧
    fullConfigExc C.excRight M.excSet L.E L.k ⊆ L.KSet ∧
    Regular L.KSet (fullConfigExc C.excRight M.excSet L.E L.k) L.hF := by
  have hreg_core : Regular (L.Core ∪ mirrorX '' L.Core) (C.excRight ∪ mirrorX '' C.excRight) L.hF := by
    rw [hCore_eq]; exact C.regular_carrierSymm coreSep
  have hreg_T0 : Regular L.T0 M.excSet L.hF := by
    rw [hT0_eq]; exact (regular_actualTemplate_of_separations M tplSep).2.2.2.2
  exact fullConfig_regular_bundle_concrete
    L.hCore_compact L.hT0_compact
    C.excRight_finite.isCompact M.excSet_finite.isCompact
    C.excRight_finite.countable M.excSet_finite.countable
    (by rw [hCore_eq]; exact C.excRight_subset_carrier)
    (by rw [hT0_eq]; exact M.excSet_subset_carrier)
    hk_lo hk_hi hm_lo hm_hi hEx
    hT0_min hT0_max hCore_min L.hCore_x hT0_x_pos
    (label_iter_scale_of_spec L)
    (label_mirror_scale_of_spec L)
    hreg_core hreg_T0
    hinter_T1 hinter_T2 hinter_C0 hinter_C1

/-! ## 公理审计 -/

#print axioms centralCircleChart_atAngle
#print axioms centralArcPt_eq_chart
#print axioms mirrorX_centralArcPt
#print axioms centralArcFull_eq_chart_image
#print axioms hasDerivAt_centralArcPt
#print axioms norm_centralArcPt_deriv
#print axioms centralArc_local_slope
#print axioms centralArc_local_near_unit
#print axioms regular_centralArc_right
#print axioms regular_centralArc_right_self
#print axioms centralArcFull_local_slope
#print axioms regular_centralArcFull
#print axioms switchCircleChart_atAngle
#print axioms hasDerivAt_switchArcPt
#print axioms norm_switchArcPt_deriv
#print axioms hasDerivAt_switchArcLabel
#print axioms switchArc_local_slope
#print axioms switchArc_local_near_unit
#print axioms regular_switchArc_actual
#print axioms regular_switchArc_self
#print axioms strip_rail_top_local_slope
#print axioms strip_rail_bot_local_slope
#print axioms strip_rail_top_local_near_unit
#print axioms strip_rail_bot_local_near_unit
#print axioms regular_strip_top_actual
#print axioms regular_strip_bot_actual
#print axioms regular_strip_rails_self
#print axioms guardRayToGeoRay_pt
#print axioms guardRayToGeoRay_limitSet
#print axioms regular_guardRaySet
#print axioms mirrorX_axial_Z_ray_eq
#print axioms regular_axial_Z_ray
#print axioms norm_conjY
#print axioms norm_mirrorX
#print axioms hasDerivAt_simIter_comp
#print axioms norm_simIter_deriv
#print axioms hasDerivAt_labelIter_comp
#print axioms simIter_local_slope
#print axioms simIter_local_near_unit
#print axioms switchArc_simIter_local_slope
#print axioms strip_top_simIter_local_slope
#print axioms strip_bot_simIter_local_slope
#print axioms mirrorX_local_slope
#print axioms label_iter_scale_of_spec
#print axioms label_mirror_scale_of_spec
#print axioms regular_simIter_of_actual_switch
#print axioms regular_simIter_of_actual_rail_top
#print axioms regular_simIter_of_actual_rail_bot
#print axioms actual_pieces_slope_and_regular_joint
#print axioms regular_actualTemplate_of_separations
#print axioms ActualCoreSpec.excRight_finite
#print axioms ActualCoreSpec.excRight_subset_carrier
#print axioms ActualCoreSpec.isCompact_carrier
#print axioms ActualCoreSpec.regular_carrierSymm
#print axioms fullConfig_regular_from_actual_pieces

end
end Lean15G
end DT
