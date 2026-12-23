import SameStrip
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lean10H: `SameStrip.lean` 上轨 `hcos` / `hcurv` 条件的独立审计与充分条件形式化

本模块独立审计 `SameStrip.lean` 中同上轨定理（`strip_arcData_upper`、`strip_bracket_upper_rail`、
`strip_stop_upper_rail`）依赖的两个未放电前提：
- `hcos  : ∀ g ∈ Ioo S.lo S.hi, 0.8 < Real.cos (S.normalAngle 1 g - S.normalAngle 1 g_p)`
- `hcurv : ∀ g ∈ Ioo S.lo S.hi, S.curvature 1 g < 2`

核心内容：
1. **初等三角泰勒多项式界**：纯微积分导出 `cos`（2/4/6 阶）与 `sin`（3/5/7 阶）全局不等式，
   从而把 `0.8 < cos u` 与 `arcsin x` 的局部上下界完全化为纯有理多项式检验。
2. **假设不足的形式化反例**：在 `StripData` 类型上构造显式满足全部 8 条字段的解析实例，证明：
   - 仅由 `StripData`（甚至额外加上 `x' ≤ 0`、`1 < r` 以及全域 `hcos`）仍**推不出** `hcurv`；
   - 任意 `StripData` 经正缩放 `S.scale lam hlam` 保持结构与 `normalAngle`，但 `curvature` 缩为 `1/lam`；
   - 仅由 `StripData`（允许 `x` 递增）**推不出** `hcos`。
3. **可检查充分条件（分段局部区间界 + 单调性补充 + 曲率纯多项式判据）**：
   - 无条件证明 `StripData` 中 `r` 严格递减（局部/全局 `r` 下界只需右端点检查）；
   - 优先建立不依赖单调性的分段局部区间框架 `UpperRailSeg`，由各段 `(a, b, xLo, xHi, xpHi, rLo)`
     推导全域相对法线角余弦 `> 0.8` 与曲率 `< 2`，直接接入 `SameStrip` 上轨定理；
   - 额外证明极简单调补充条件 `∀ g ∈ Icc S.lo S.hi, S.x' g ≤ 0` 可免分段直接推出全域 `hcos`（`> 0.859 > 0.8`）
     及下轨 `curvature (-1) g < 0`。
4. **对照 `Lean06/strip.py` 的真实条带 16 段有理证书**：在 Lean 内核内全自动验证覆盖 `[-X, G]` 的
   16 段 Arb 严格局部盒，直接放电 `hcos` 与 `hcurv`。

本模块不重复 E 组的端点延拓工作。
-/

open Set Filter Topology Real
open scoped RealInnerProductSpace

namespace DT
noncomputable section

/-! ## 1. 初等三角泰勒多项式界与纯代数核验引理 -/

/-- 对所有实数 `u`，`1 - u^2 / 2 ≤ cos u`。 -/
theorem one_sub_sq_div_two_le_cos (u : ℝ) : 1 - u ^ 2 / 2 ≤ Real.cos u := by
  suffices h : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t by
    rcases le_total 0 u with hu | hu
    · exact h u hu
    · have := h (-u) (by linarith)
      simpa [Real.cos_neg] using this
  intro t ht
  let f : ℝ → ℝ := fun s => Real.cos s - (1 - s ^ 2 / 2)
  have hdf : ∀ s : ℝ, HasDerivAt f (-Real.sin s + s) s := by
    intro s
    have h1 := Real.hasDerivAt_cos s
    have h2 : HasDerivAt (fun z : ℝ => 1 - z ^ 2 / 2) (0 - (2 * s ^ (2 - 1)) / 2) s :=
      (hasDerivAt_const s (1 : ℝ)).sub (((hasDerivAt_pow 2 s).div_const 2))
    convert h1.sub h2 using 1
    ring
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ => (hdf s).continuousAt.continuousWithinAt)
      (fun s _ => (hdf s).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [(hdf s).deriv]
    have hs0 : 0 ≤ s := interior_subset hs
    linarith [Real.sin_le hs0]
  have h0 : f 0 ≤ f t := hmono (by simp) ht ht
  simp only [f, Real.cos_zero] at h0
  linarith

/-- 对所有 `u ≥ 0`，`u - u^3 / 6 ≤ sin u`。 -/
theorem taylor3_le_sin {u : ℝ} (hu : 0 ≤ u) : u - u ^ 3 / 6 ≤ Real.sin u := by
  let f : ℝ → ℝ := fun s => Real.sin s - (s - s ^ 3 / 6)
  have hdf : ∀ s : ℝ, HasDerivAt f (Real.cos s - (1 - s ^ 2 / 2)) s := by
    intro s
    have h1 := Real.hasDerivAt_sin s
    have h2 : HasDerivAt (fun z : ℝ => z - z ^ 3 / 6) (1 - (3 * s ^ (3 - 1)) / 6) s :=
      (hasDerivAt_id' s).sub ((hasDerivAt_pow 3 s).div_const 6)
    convert h1.sub h2 using 1
    ring
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ => (hdf s).continuousAt.continuousWithinAt)
      (fun s _ => (hdf s).differentiableAt.differentiableWithinAt) ?_
    intro s _
    rw [(hdf s).deriv]
    linarith [one_sub_sq_div_two_le_cos s]
  have h0 : f 0 ≤ f u := hmono (by simp) hu hu
  simp only [f, Real.sin_zero] at h0
  linarith

/-- 对所有实数 `u`，`cos u ≤ 1 - u^2 / 2 + u^4 / 24`。 -/
theorem cos_le_taylor4 (u : ℝ) : Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
  suffices h : ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 by
    rcases le_total 0 u with hu | hu
    · exact h u hu
    · have hneg := h (-u) (by linarith)
      rw [Real.cos_neg] at hneg
      have h2 : (-u) ^ 2 = u ^ 2 := by ring
      have h4 : (-u) ^ 4 = u ^ 4 := by ring
      rw [h2, h4] at hneg
      exact hneg
  intro t ht
  let f : ℝ → ℝ := fun s => (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s
  have hdf : ∀ s : ℝ, HasDerivAt f (Real.sin s - (s - s ^ 3 / 6)) s := by
    intro s
    have h1 : HasDerivAt (fun z : ℝ => 1 - z ^ 2 / 2 + z ^ 4 / 24)
        ((0 - (2 * s ^ (2 - 1)) / 2) + (4 * s ^ (4 - 1)) / 24) s :=
      ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
        ((hasDerivAt_pow 4 s).div_const 24)
    convert h1.sub (Real.hasDerivAt_cos s) using 1
    ring
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ => (hdf s).continuousAt.continuousWithinAt)
      (fun s _ => (hdf s).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [(hdf s).deriv]
    have hs0 : 0 ≤ s := interior_subset hs
    linarith [taylor3_le_sin hs0]
  have h0 : f 0 ≤ f t := hmono (by simp) ht ht
  simp only [f, Real.cos_zero] at h0
  linarith

/-- 对所有 `u ≥ 0`，`sin u ≤ u - u^3 / 6 + u^5 / 120`。 -/
theorem sin_le_taylor5 {u : ℝ} (hu : 0 ≤ u) : Real.sin u ≤ u - u ^ 3 / 6 + u ^ 5 / 120 := by
  let f : ℝ → ℝ := fun s => (s - s ^ 3 / 6 + s ^ 5 / 120) - Real.sin s
  have hdf : ∀ s : ℝ, HasDerivAt f ((1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s) s := by
    intro s
    have h1 : HasDerivAt (fun z : ℝ => z - z ^ 3 / 6 + z ^ 5 / 120)
        ((1 - (3 * s ^ (3 - 1)) / 6) + (5 * s ^ (5 - 1)) / 120) s :=
      ((hasDerivAt_id' s).sub ((hasDerivAt_pow 3 s).div_const 6)).add
        ((hasDerivAt_pow 5 s).div_const 120)
    convert h1.sub (Real.hasDerivAt_sin s) using 1
    ring
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ => (hdf s).continuousAt.continuousWithinAt)
      (fun s _ => (hdf s).differentiableAt.differentiableWithinAt) ?_
    intro s _
    rw [(hdf s).deriv]
    linarith [cos_le_taylor4 s]
  have h0 : f 0 ≤ f u := hmono (by simp) hu hu
  simp only [f, Real.sin_zero] at h0
  linarith

/-- 对所有实数 `u`，`1 - u^2 / 2 + u^4 / 24 - u^6 / 720 ≤ cos u`。 -/
theorem taylor6_le_cos (u : ℝ) : 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 ≤ Real.cos u := by
  suffices h : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t by
    rcases le_total 0 u with hu | hu
    · exact h u hu
    · have hneg := h (-u) (by linarith)
      rw [Real.cos_neg] at hneg
      have h2 : (-u) ^ 2 = u ^ 2 := by ring
      have h4 : (-u) ^ 4 = u ^ 4 := by ring
      have h6 : (-u) ^ 6 = u ^ 6 := by ring
      rw [h2, h4, h6] at hneg
      exact hneg
  intro t ht
  let f : ℝ → ℝ := fun s => Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)
  have hdf : ∀ s : ℝ, HasDerivAt f ((s - s ^ 3 / 6 + s ^ 5 / 120) - Real.sin s) s := by
    intro s
    have h1 : HasDerivAt (fun z : ℝ => 1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720)
        (((0 - (2 * s ^ (2 - 1)) / 2) + (4 * s ^ (4 - 1)) / 24) - (6 * s ^ (6 - 1)) / 720) s :=
      (((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
        ((hasDerivAt_pow 4 s).div_const 24)).sub ((hasDerivAt_pow 6 s).div_const 720)
    convert (Real.hasDerivAt_cos s).sub h1 using 1
    ring
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ => (hdf s).continuousAt.continuousWithinAt)
      (fun s _ => (hdf s).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [(hdf s).deriv]
    have hs0 : 0 ≤ s := interior_subset hs
    linarith [sin_le_taylor5 hs0]
  have h0 : f 0 ≤ f t := hmono (by simp) ht ht
  simp only [f, Real.cos_zero] at h0
  linarith

/-- 对所有 `u ≥ 0`，`u - u^3 / 6 + u^5 / 120 - u^7 / 5040 ≤ sin u`。 -/
theorem taylor7_le_sin {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 ≤ Real.sin u := by
  let f : ℝ → ℝ := fun s => Real.sin s - (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040)
  have hdf : ∀ s : ℝ, HasDerivAt f
      (Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)) s := by
    intro s
    have h1 : HasDerivAt (fun z : ℝ => z - z ^ 3 / 6 + z ^ 5 / 120 - z ^ 7 / 5040)
        (((1 - (3 * s ^ (3 - 1)) / 6) + (5 * s ^ (5 - 1)) / 120) - (7 * s ^ (7 - 1)) / 5040) s :=
      (((hasDerivAt_id' s).sub ((hasDerivAt_pow 3 s).div_const 6)).add
        ((hasDerivAt_pow 5 s).div_const 120)).sub ((hasDerivAt_pow 7 s).div_const 5040)
    convert (Real.hasDerivAt_sin s).sub h1 using 1
    ring
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ => (hdf s).continuousAt.continuousWithinAt)
      (fun s _ => (hdf s).differentiableAt.differentiableWithinAt) ?_
    intro s _
    rw [(hdf s).deriv]
    linarith [taylor6_le_cos s]
  have h0 : f 0 ≤ f u := hmono (by simp) hu hu
  simp only [f, Real.sin_zero] at h0
  linarith

/-- 简单 2 阶余弦判定：若 `u^2 < 0.4`（即 `|u| < √0.4 ≈ 0.6324`），则 `0.8 < cos u`。 -/
theorem cos_gt_point_eight_of_sq_lt {u : ℝ} (hu : u ^ 2 < 0.4) : 0.8 < Real.cos u := by
  have h := one_sub_sq_div_two_le_cos u
  linarith

/-- 紧 6 阶余弦判定：若 `|u| ≤ 0.643`（紧贴 `arccos 0.8 ≈ 0.64350`），则 `0.8 < cos u`。 -/
theorem cos_gt_point_eight_of_abs_le {u : ℝ} (hu : |u| ≤ 0.643) : 0.8 < Real.cos u := by
  have h := taylor6_le_cos u
  have hsq : u ^ 2 ≤ 0.643 ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg u]
  have h0 : 0 ≤ u ^ 2 := sq_nonneg u
  -- 设 `t = u^2 ∈ [0, 0.643^2]`，多项式 `p(t) = 1 - t/2 + t^2/24 - t^3/720` 在 `[0, 1]` 上递减
  -- `p(t) - p(0.643^2) = (0.643^2 - t) * (1/2 - (t + 0.643^2)/24 + (t^2 + t*0.643^2 + 0.643^4)/720) ≥ 0`
  have hpoly :
      1 - (0.643 : ℝ) ^ 2 / 2 + (0.643 : ℝ) ^ 4 / 24 - (0.643 : ℝ) ^ 6 / 720 ≤
      1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 := by
    have hfac :
        (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720) -
          (1 - (0.643 : ℝ) ^ 2 / 2 + (0.643 : ℝ) ^ 4 / 24 - (0.643 : ℝ) ^ 6 / 720) =
        ((0.643 : ℝ) ^ 2 - u ^ 2) *
          (1 / 2 - (u ^ 2 + (0.643 : ℝ) ^ 2) / 24 +
            (u ^ 4 + u ^ 2 * (0.643 : ℝ) ^ 2 + (0.643 : ℝ) ^ 4) / 720) := by ring
    have hpos1 : 0 ≤ (0.643 : ℝ) ^ 2 - u ^ 2 := by linarith
    have hpos2 :
        0 ≤ 1 / 2 - (u ^ 2 + (0.643 : ℝ) ^ 2) / 24 +
          (u ^ 4 + u ^ 2 * (0.643 : ℝ) ^ 2 + (0.643 : ℝ) ^ 4) / 720 := by
      have h4 : 0 ≤ u ^ 4 + u ^ 2 * (0.643 : ℝ) ^ 2 + (0.643 : ℝ) ^ 4 := by positivity
      linarith
    have hmul : 0 ≤ ((0.643 : ℝ) ^ 2 - u ^ 2) *
          (1 / 2 - (u ^ 2 + (0.643 : ℝ) ^ 2) / 24 +
            (u ^ 4 + u ^ 2 * (0.643 : ℝ) ^ 2 + (0.643 : ℝ) ^ 4) / 720) :=
      mul_nonneg hpos1 hpos2
    linarith
  have hnum : (0.8 : ℝ) < 1 - (0.643 : ℝ) ^ 2 / 2 + (0.643 : ℝ) ^ 4 / 24 - (0.643 : ℝ) ^ 6 / 720 := by
    norm_num
  linarith

/-- 由 6 阶余弦下界立得 `3 < π`（即 `1.5 < π / 2`），不依赖额外外部数值表。 -/
theorem three_lt_pi : (3 : ℝ) < π := by
  by_contra hle
  push Not at hle
  have hpi2 : (2 : ℝ) ≤ π := Real.two_le_pi
  have hmem1 : π / 2 ∈ Icc (0 : ℝ) π := ⟨by linarith, by linarith⟩
  have hmem2 : (1.5 : ℝ) ∈ Icc (0 : ℝ) π := ⟨by norm_num, by linarith⟩
  have hcos_le : Real.cos 1.5 ≤ Real.cos (π / 2) :=
    Real.strictAntiOn_cos.antitoneOn hmem1 hmem2 (by linarith)
  rw [Real.cos_pi_div_two] at hcos_le
  have hlb := taylor6_le_cos 1.5
  have hpos : (0 : ℝ) < 1 - (1.5 : ℝ) ^ 2 / 2 + (1.5 : ℝ) ^ 4 / 24 - (1.5 : ℝ) ^ 6 / 720 := by
    norm_num
  linarith

/-- 纯多项式 `arcsin` 下界：若 `0 ≤ α ≤ 1.5`、`α - α^3/6 + α^5/120 ≤ x`，则 `α ≤ arcsin x`。 -/
theorem le_arcsin_of_taylor5 {α x : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1.5) (_hx1 : x ≤ 1)
    (hpoly : α - α ^ 3 / 6 + α ^ 5 / 120 ≤ x) : α ≤ Real.arcsin x := by
  have hpi : (3 : ℝ) < π := three_lt_pi
  have hsin : Real.sin α ≤ x := (sin_le_taylor5 hα0).trans hpoly
  have hmem : α ∈ Icc (-(π / 2)) (π / 2) := ⟨by linarith, by linarith⟩
  have hmono := Real.arcsin_le_arcsin hsin
  simpa [Real.arcsin_sin hmem.1 hmem.2] using hmono

/-- 纯多项式 `arcsin` 严格下界。 -/
theorem lt_arcsin_of_taylor5 {α x : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1.5) (hx1 : x ≤ 1)
    (hpoly : α - α ^ 3 / 6 + α ^ 5 / 120 < x) : α < Real.arcsin x := by
  have hpi : (3 : ℝ) < π := three_lt_pi
  have hsin : Real.sin α < x := lt_of_le_of_lt (sin_le_taylor5 hα0) hpoly
  have hmem : α ∈ Icc (-(π / 2)) (π / 2) := ⟨by linarith, by linarith⟩
  have hle : α ≤ Real.arcsin x := le_arcsin_of_taylor5 hα0 hα1 hx1 hpoly.le
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hx0 : -1 ≤ x := by
    have : 0 ≤ α - α ^ 3 / 6 + α ^ 5 / 120 := by
      have : α - α ^ 3 / 6 + α ^ 5 / 120 = α * (1 - α ^ 2 / 6 + α ^ 4 / 120) := by ring
      rw [this]
      refine mul_nonneg hα0 ?_
      have hsq : α ^ 2 ≤ 2.25 := by nlinarith
      have h4 : 0 ≤ α ^ 4 := by positivity
      linarith
    linarith
  have hsin_eq : Real.sin (Real.arcsin x) = x := Real.sin_arcsin hx0 hx1
  rw [← heq] at hsin_eq
  linarith

/-- 纯多项式 `arcsin` 上界：若 `0 ≤ α ≤ 1.5`、`-1 ≤ x ≤ α - α^3/6 + α^5/120 - α^7/5040`，则 `arcsin x ≤ α`。 -/
theorem arcsin_le_of_taylor7 {α x : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1.5)
    (hpoly : x ≤ α - α ^ 3 / 6 + α ^ 5 / 120 - α ^ 7 / 5040) : Real.arcsin x ≤ α := by
  have hpi : (3 : ℝ) < π := three_lt_pi
  have hsin : x ≤ Real.sin α := hpoly.trans (taylor7_le_sin hα0)
  have hmem : α ∈ Icc (-(π / 2)) (π / 2) := ⟨by linarith, by linarith⟩
  have hmono := Real.arcsin_le_arcsin hsin
  simpa [Real.arcsin_sin hmem.1 hmem.2] using hmono

/-- 纯多项式 `arcsin` 严格上界（3 阶足够时可用）。 -/
theorem arcsin_lt_of_taylor3 {α x : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1.5) (hx0 : -1 ≤ x)
    (hpoly : x < α - α ^ 3 / 6) : Real.arcsin x < α := by
  have hpi : (3 : ℝ) < π := three_lt_pi
  have hsin : x < Real.sin α := lt_of_lt_of_le hpoly (taylor3_le_sin hα0)
  have hmem : α ∈ Icc (-(π / 2)) (π / 2) := ⟨by linarith, by linarith⟩
  have hle : Real.arcsin x ≤ α := by
    have hmono := Real.arcsin_le_arcsin hsin.le
    simpa [Real.arcsin_sin hmem.1 hmem.2] using hmono
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hx1 : x ≤ 1 := hsin.le.trans (Real.sin_le_one α)
  have hsin_eq : Real.sin (Real.arcsin x) = x := Real.sin_arcsin hx0 hx1
  rw [heq] at hsin_eq
  linarith

/-! ## 2. 独立审计：`StripData` 当前假设不足的形式化反例 -/

/-- 正尺度缩放：`StripData` 对 `(O, r) ↦ (λ O, λ r)` 完全封闭，保持 `x` 与 `normalAngle`，
    但将 `curvature` 缩放为 `1 / λ`。 -/
def StripData.scale (S : StripData) (lam : ℝ) (hlam : 0 < lam) : StripData where
  lo := S.lo
  hi := S.hi
  O := fun g => lam • S.O g
  r := fun g => lam * S.r g
  x := S.x
  x' := S.x'
  width_lt := S.width_lt
  hx_lo := S.hx_lo
  hx_hi := S.hx_hi
  hr_pos := fun g hg => mul_pos hlam (S.hr_pos g hg)
  hxp_pos := S.hxp_pos
  hd_x := S.hd_x
  hd_r := fun g hg => by
    have h := (S.hd_r g hg).const_mul lam
    convert h using 1
    ring
  hd_O := fun g hg => by
    have h := (S.hd_O g hg).const_smul lam
    convert h using 1
    rw [smul_smul]
    congr 1
    ring

theorem StripData.scale_normalAngle (S : StripData) (lam : ℝ) (hlam : 0 < lam) (σ g : ℝ) :
    (S.scale lam hlam).normalAngle σ g = S.normalAngle σ g := rfl

theorem StripData.scale_curvature (S : StripData) (lam : ℝ) (hlam : 0 < lam) (σ g : ℝ) :
    (S.scale lam hlam).curvature σ g = S.curvature σ g / lam := by
  unfold StripData.curvature StripData.scale StripData.c
  dsimp only
  have hne : lam ≠ 0 := hlam.ne'
  field_simp [hne]

/-- 尺度不变性直接否决 `StripData ⊢ hcurv`：对任意 `StripData`，只要存在某点 `g₀` 满足
    `0 < c(g₀) + x'(g₀)`，就存在正缩放因子 `lam > 0` 使 `curvature 1 g₀ > 2`。 -/
theorem counterexample_scale_breaks_hcurv (S : StripData) {g₀ : ℝ} (hg₀ : g₀ ∈ Icc S.lo S.hi)
    (hpos : 0 < S.c g₀ + S.x' g₀) :
    ∃ (lam : ℝ) (hlam : 0 < lam), 2 < (S.scale lam hlam).curvature 1 g₀ := by
  have hk_pos : 0 < S.curvature 1 g₀ := by
    unfold StripData.curvature
    have hr := S.hr_pos g₀ hg₀
    have hc1 := S.c_lt_one hg₀
    have hden : 0 < S.r g₀ * (1 - 1 * S.c g₀) := mul_pos hr (by linarith)
    simpa [one_mul] using div_pos hpos hden
  refine ⟨S.curvature 1 g₀ / 3, by linarith, ?_⟩
  rw [S.scale_curvature]
  have hne : S.curvature 1 g₀ ≠ 0 := hk_pos.ne'
  field_simp [hne]
  norm_num

/-- 显式解析 `StripData` 实例 1（常值 `x ≡ 3/5`，故 `c ≡ 4/5`）：
    在 `[0, 0.4]` 上取 `r(g) = r₀ * exp(-5/3 * g)`，圆心轨迹 `O(g)` 为初等闭式解。 -/
def constXStrip (r₀ : ℝ) (hr₀ : 0 < r₀) : StripData where
  lo := 0
  hi := 0.4
  O := fun g =>
    let coeff : ℝ := r₀ * (25 / 12) * (9 / 34)
    linVec2 (coeff * Real.exp (-(5 / 3 : ℝ) * g) * (-(5 / 3 : ℝ) * Real.cos g + Real.sin g))
         (coeff * Real.exp (-(5 / 3 : ℝ) * g) * (-(5 / 3 : ℝ) * Real.sin g - Real.cos g))
  r := fun g => r₀ * Real.exp (-(5 / 3 : ℝ) * g)
  x := fun _ => 3 / 5
  x' := fun _ => 0
  width_lt := by norm_num
  hx_lo := fun _ _ => by norm_num
  hx_hi := fun _ _ => by norm_num
  hr_pos := fun g _ => mul_pos hr₀ (Real.exp_pos _)
  hxp_pos := fun _ _ => by norm_num
  hd_x := fun g _ => hasDerivAt_const g (3 / 5 : ℝ)
  hd_r := fun g _ => by
    have hlin : HasDerivAt (fun t : ℝ => -(5 / 3 : ℝ) * t) (-(5 / 3 : ℝ)) g := by
      simpa using (hasDerivAt_id' g).const_mul (-(5 / 3 : ℝ))
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-(5 / 3 : ℝ) * t))
        (Real.exp (-(5 / 3 : ℝ) * g) * (-(5 / 3 : ℝ))) g :=
      (Real.hasDerivAt_exp _).comp g hlin
    convert hexp.const_mul r₀ using 1
    ring
  hd_O := fun g _ => by
    have hsqrt : Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
      have hsq : (1 - (3 / 5 : ℝ) ^ 2) = (4 / 5 : ℝ) ^ 2 := by norm_num
      rw [hsq, Real.sqrt_sq (by norm_num)]
    have hlin : HasDerivAt (fun t : ℝ => -(5 / 3 : ℝ) * t) (-(5 / 3 : ℝ)) g := by
      simpa using (hasDerivAt_id' g).const_mul (-(5 / 3 : ℝ))
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-(5 / 3 : ℝ) * t))
        (Real.exp (-(5 / 3 : ℝ) * g) * (-(5 / 3 : ℝ))) g :=
      (Real.hasDerivAt_exp _).comp g hlin
    have htrig1 : HasDerivAt (fun t : ℝ => -(5 / 3 : ℝ) * Real.cos t + Real.sin t)
        (-(5 / 3 : ℝ) * (-Real.sin g) + Real.cos g) g :=
      ((Real.hasDerivAt_cos g).const_mul (-(5 / 3 : ℝ))).add (Real.hasDerivAt_sin g)
    have htrig2 : HasDerivAt (fun t : ℝ => -(5 / 3 : ℝ) * Real.sin t - Real.cos t)
        (-(5 / 3 : ℝ) * Real.cos g - (-Real.sin g)) g :=
      ((Real.hasDerivAt_sin g).const_mul (-(5 / 3 : ℝ))).sub (Real.hasDerivAt_cos g)
    let coeff : ℝ := r₀ * (25 / 12) * (9 / 34)
    have hd1 : HasDerivAt
        (fun t : ℝ => coeff * Real.exp (-(5 / 3 : ℝ) * t) * (-(5 / 3 : ℝ) * Real.cos t + Real.sin t))
        (r₀ * Real.exp (-(5 / 3 : ℝ) * g) * (25 / 12) * Real.cos g) g := by
      convert ((hexp.const_mul coeff).mul htrig1) using 1
      dsimp only [coeff]; ring
    have hd2 : HasDerivAt
        (fun t : ℝ => coeff * Real.exp (-(5 / 3 : ℝ) * t) * (-(5 / 3 : ℝ) * Real.sin t - Real.cos t))
        (r₀ * Real.exp (-(5 / 3 : ℝ) * g) * (25 / 12) * Real.sin g) g := by
      convert ((hexp.const_mul coeff).mul htrig2) using 1
      dsimp only [coeff]; ring
    have hvec : HasDerivAt
        (fun t : ℝ =>
          (coeff * Real.exp (-(5 / 3 : ℝ) * t) * (-(5 / 3 : ℝ) * Real.cos t + Real.sin t)) • e0 +
          (coeff * Real.exp (-(5 / 3 : ℝ) * t) * (-(5 / 3 : ℝ) * Real.sin t - Real.cos t)) • e1)
        ((r₀ * Real.exp (-(5 / 3 : ℝ) * g) * (25 / 12) * Real.cos g) • e0 +
          (r₀ * Real.exp (-(5 / 3 : ℝ) * g) * (25 / 12) * Real.sin g) • e1) g :=
      (hd1.smul_const e0).add (hd2.smul_const e1)
    have hder_eq :
        (r₀ * Real.exp (-(5 / 3 : ℝ) * g) * (25 / 12) * Real.cos g) • e0 +
          (r₀ * Real.exp (-(5 / 3 : ℝ) * g) * (25 / 12) * Real.sin g) • e1 =
        (r₀ * Real.exp (-(5 / 3 : ℝ) * g) * (1 + 0) /
          (3 / 5 * Real.sqrt (1 - (3 / 5 : ℝ) ^ 2))) • eVec g := by
      rw [hsqrt]
      unfold eVec linVec2
      rw [smul_add, smul_smul, smul_smul]
      congr 1 <;> (congr 1; ring)
    rw [hder_eq] at hvec
    exact hvec

/-- **强反例 1（否决 `StripData ⊢ hcurv`）**：
    `S = constXStrip 2` 满足 `StripData` 全部字段，且同时满足 `x' ≤ 0`、全域 `r > 1`、
    全域 `cos(θ₁(g₁) - θ₁(g₂)) > 0.8`，但在整个开区间 `(lo, hi)` 上处处 `curvature 1 g > 2`！ -/
theorem counterexample_stripData_not_hcurv :
    ∃ S : StripData,
      (∀ g ∈ Icc S.lo S.hi, S.x' g ≤ 0) ∧
      (∀ g ∈ Icc S.lo S.hi, 1 < S.r g) ∧
      (∀ g₁ ∈ Icc S.lo S.hi, ∀ g₂ ∈ Icc S.lo S.hi,
        0.8 < Real.cos (S.normalAngle 1 g₁ - S.normalAngle 1 g₂)) ∧
      (∀ g ∈ Ioo S.lo S.hi, 2 < S.curvature 1 g) := by
  let S := constXStrip 2 (by norm_num)
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · intro g _; simp [S, constXStrip]
  · intro g hg
    have hg_hi : g ≤ 0.4 := hg.2
    have hexp_step : Real.exp (1 / 15 : ℝ) ≤ 15 / 14 := by
      have h1 : 1 - (1 / 15 : ℝ) ≤ Real.exp (-(1 / 15 : ℝ)) := by
        have := Real.add_one_le_exp (-(1 / 15 : ℝ))
        linarith
      have hmul : Real.exp (-(1 / 15 : ℝ)) * Real.exp (1 / 15 : ℝ) = 1 := by
        rw [← Real.exp_add]; simp
      have hpos : 0 < Real.exp (1 / 15 : ℝ) := Real.exp_pos _
      nlinarith
    have hexp_two_thirds : Real.exp (2 / 3 : ℝ) < 2 := by
      have heq : Real.exp (2 / 3 : ℝ) = (Real.exp (1 / 15 : ℝ)) ^ 10 := by
        rw [← Real.exp_natCast_mul]; congr 1; norm_num
      rw [heq]
      have hle : (Real.exp (1 / 15 : ℝ)) ^ 10 ≤ (15 / 14 : ℝ) ^ 10 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hexp_step 10
      have hnum : (15 / 14 : ℝ) ^ 10 < 2 := by norm_num
      linarith
    have hle_exp : Real.exp (-(2 / 3 : ℝ)) ≤ Real.exp (-(5 / 3 : ℝ) * g) :=
      Real.exp_le_exp.mpr (by linarith)
    have hinv : (1 / 2 : ℝ) < Real.exp (-(2 / 3 : ℝ)) := by
      rw [Real.exp_neg]
      have hpos : 0 < Real.exp (2 / 3 : ℝ) := Real.exp_pos _
      rw [one_div, inv_lt_inv₀ (by norm_num) hpos]
      exact hexp_two_thirds
    change 1 < 2 * Real.exp (-(5 / 3 : ℝ) * g)
    linarith
  · intro g₁ hg₁ g₂ hg₂
    have hdiff : S.normalAngle 1 g₁ - S.normalAngle 1 g₂ = g₁ - g₂ := by
      simp [S, constXStrip, StripData.normalAngle, StripData.angle]
    rw [hdiff]
    refine cos_gt_point_eight_of_sq_lt ?_
    have hlo1 : (0 : ℝ) ≤ g₁ := hg₁.1
    have hhi1 : g₁ ≤ 0.4 := hg₁.2
    have hlo2 : (0 : ℝ) ≤ g₂ := hg₂.1
    have hhi2 : g₂ ≤ 0.4 := hg₂.2
    have hlo : -0.4 ≤ g₁ - g₂ := by linarith
    have hhi : g₁ - g₂ ≤ 0.4 := by linarith
    nlinarith
  · intro g hg
    have hg_pos : 0 < g := hg.1
    have hc : S.c g = 4 / 5 := by
      change Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) = 4 / 5
      have hsq : (1 - (3 / 5 : ℝ) ^ 2) = (4 / 5 : ℝ) ^ 2 := by norm_num
      rw [hsq, Real.sqrt_sq (by norm_num)]
    have hcurv : S.curvature 1 g = 2 * Real.exp ((5 / 3 : ℝ) * g) := by
      unfold StripData.curvature
      rw [hc]
      change 1 * (4 / 5 + 1 * 0) / (2 * Real.exp (-(5 / 3 : ℝ) * g) * (1 - 1 * (4 / 5))) =
        2 * Real.exp ((5 / 3 : ℝ) * g)
      have hexp_ne : Real.exp (-(5 / 3 : ℝ) * g) ≠ 0 := (Real.exp_pos _).ne'
      have hneg : Real.exp (-(5 / 3 : ℝ) * g) = (Real.exp ((5 / 3 : ℝ) * g))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [hneg]
      have hexp2 : Real.exp ((5 / 3 : ℝ) * g) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hexp2]
      ring
    rw [hcurv]
    have hgt1 : 1 < Real.exp ((5 / 3 : ℝ) * g) := Real.one_lt_exp_iff.mpr (by linarith)
    linarith

/-- 显式解析 `StripData` 实例 2（线性递增 `x(g) = 0.56 + 0.7 g`）：
    满足 `StripData` 全部字段，用于证明仅由 `StripData` 推不出 `hcos`。 -/
private def linX (g : ℝ) : ℝ := 0.56 + 0.7 * g
private def linR (g : ℝ) : ℝ := Real.exp (-(17 / 7 : ℝ) * Real.log (linX g))
private def linOCoeff (g : ℝ) : ℝ :=
  linR g * (1 + 0.7) / (linX g * Real.sqrt (1 - linX g ^ 2))
private def linO (g : ℝ) : P :=
  linVec2 (∫ t in (0 : ℝ)..g, linOCoeff t * Real.cos t)
       (∫ t in (0 : ℝ)..g, linOCoeff t * Real.sin t)

private theorem linX_mem {g : ℝ} (hg : g ∈ Ioo (-0.01 : ℝ) 0.46) :
    0.55 < linX g ∧ linX g < 0.89 := by
  unfold linX
  exact ⟨by linarith [hg.1], by linarith [hg.2]⟩

private theorem linOCoeff_continuousOn : ContinuousOn linOCoeff (Ioo (-0.01 : ℝ) 0.46) := by
  intro g hg
  have hx := linX_mem hg
  have hx_pos : 0 < linX g := by linarith [hx.1]
  have h1x_pos : 0 < 1 - linX g ^ 2 := by nlinarith [hx.1, hx.2]
  have hlinX_cont : ContinuousAt linX g := by unfold linX; fun_prop
  have hlinR_cont : ContinuousAt linR g := by
    unfold linR
    exact Real.continuous_exp.continuousAt.comp
      ((continuousAt_const.mul ((Real.continuousAt_log hx_pos.ne').comp hlinX_cont)))
  have hnum : ContinuousAt (fun t => linR t * (1 + 0.7)) g := hlinR_cont.mul continuousAt_const
  have hsq : ContinuousAt (fun t => Real.sqrt (1 - linX t ^ 2)) g :=
    Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (hlinX_cont.pow 2))
  have hden : ContinuousAt (fun t => linX t * Real.sqrt (1 - linX t ^ 2)) g :=
    hlinX_cont.mul hsq
  have hden_ne : linX g * Real.sqrt (1 - linX g ^ 2) ≠ 0 :=
    mul_ne_zero hx_pos.ne' (Real.sqrt_pos.mpr h1x_pos).ne'
  exact (hnum.div hden hden_ne).continuousWithinAt

def linearIncStrip : StripData where
  lo := 0
  hi := 0.45
  O := linO
  r := linR
  x := linX
  x' := fun _ => 0.7
  width_lt := by norm_num
  hx_lo := fun g hg => by unfold linX; linarith [hg.1]
  hx_hi := fun g hg => by unfold linX; linarith [hg.2]
  hr_pos := fun g _ => Real.exp_pos _
  hxp_pos := fun _ _ => by norm_num
  hd_x := fun g _ => by
    have h : HasDerivAt (fun t : ℝ => (0.56 : ℝ) + 0.7 * t) (0 + 0.7 * 1) g :=
      (hasDerivAt_const g (0.56 : ℝ)).add ((hasDerivAt_id' g).const_mul 0.7)
    have hval : (0 : ℝ) + 0.7 * 1 = 0.7 := by norm_num
    rw [hval] at h
    exact h
  hd_r := fun g hg => by
    have hx_pos : 0 < linX g := by unfold linX; linarith [hg.1]
    have hdx : HasDerivAt linX 0.7 g := by
      have h : HasDerivAt (fun t : ℝ => (0.56 : ℝ) + 0.7 * t) (0 + 0.7 * 1) g :=
        (hasDerivAt_const g (0.56 : ℝ)).add ((hasDerivAt_id' g).const_mul 0.7)
      have hval : (0 : ℝ) + 0.7 * 1 = 0.7 := by norm_num
      rw [hval] at h
      exact h
    have hdlog : HasDerivAt (fun t => Real.log (linX t)) (0.7 / linX g) g :=
      hdx.log hx_pos.ne'
    have hdmul : HasDerivAt (fun t => -(17 / 7 : ℝ) * Real.log (linX t))
        (-(17 / 7 : ℝ) * (0.7 / linX g)) g := hdlog.const_mul (-(17 / 7 : ℝ))
    have hdexp := hdmul.exp
    have hval : Real.exp (-(17 / 7 : ℝ) * Real.log (linX g)) * (-(17 / 7 : ℝ) * (0.7 / linX g)) =
        -(linR g * (1 + 0.7) / linX g) := by
      unfold linR
      have hx_ne : linX g ≠ 0 := hx_pos.ne'
      field_simp [hx_ne]
      ring
    rw [hval] at hdexp
    exact hdexp
  hd_O := fun g hg => by
    have hsub : uIcc (0 : ℝ) g ⊆ Ioo (-0.01 : ℝ) 0.46 := by
      intro t ht
      rw [uIcc_of_le hg.1] at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2, hg.2]⟩
    have hmem : g ∈ Ioo (-0.01 : ℝ) 0.46 := ⟨by linarith [hg.1], by linarith [hg.2]⟩
    have hc1 : ContinuousOn (fun t => linOCoeff t * Real.cos t) (Ioo (-0.01 : ℝ) 0.46) :=
      linOCoeff_continuousOn.mul Real.continuous_cos.continuousOn
    have hc2 : ContinuousOn (fun t => linOCoeff t * Real.sin t) (Ioo (-0.01 : ℝ) 0.46) :=
      linOCoeff_continuousOn.mul Real.continuous_sin.continuousOn
    have hint1 : IntervalIntegrable (fun t => linOCoeff t * Real.cos t) MeasureTheory.volume 0 g :=
      (hc1.mono hsub).intervalIntegrable
    have hint2 : IntervalIntegrable (fun t => linOCoeff t * Real.sin t) MeasureTheory.volume 0 g :=
      (hc2.mono hsub).intervalIntegrable
    have hca1 : ContinuousAt (fun t => linOCoeff t * Real.cos t) g :=
      hc1.continuousAt (isOpen_Ioo.mem_nhds hmem)
    have hca2 : ContinuousAt (fun t => linOCoeff t * Real.sin t) g :=
      hc2.continuousAt (isOpen_Ioo.mem_nhds hmem)
    have hd1 := intervalIntegral.integral_hasDerivAt_right hint1
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hc1 g hmem) hca1
    have hd2 := intervalIntegral.integral_hasDerivAt_right hint2
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hc2 g hmem) hca2
    have hvec : HasDerivAt
        (fun u => (∫ t in (0 : ℝ)..u, linOCoeff t * Real.cos t) • e0 +
                  (∫ t in (0 : ℝ)..u, linOCoeff t * Real.sin t) • e1)
        ((linOCoeff g * Real.cos g) • e0 + (linOCoeff g * Real.sin g) • e1) g :=
      (hd1.smul_const e0).add (hd2.smul_const e1)
    have hder_eq :
        (linOCoeff g * Real.cos g) • e0 + (linOCoeff g * Real.sin g) • e1 =
        (linR g * (1 + 0.7) / (linX g * Real.sqrt (1 - linX g ^ 2))) • eVec g := by
      unfold linOCoeff eVec linVec2
      rw [smul_add, smul_smul, smul_smul]
    rw [hder_eq] at hvec
    exact hvec

/-- **强反例 2（否决 `StripData ⊢ hcos`）**：
    `linearIncStrip` 满足 `StripData` 全部字段，但存在内点 `g₁, g₂ ∈ (lo, hi)`
    使得 `cos(θ₁(g₂) - θ₁(g₁)) < 0.8`（实际上 `< 0.66`）。 -/
theorem counterexample_stripData_not_hcos :
    ∃ (S : StripData) (g₁ g₂ : ℝ),
      g₁ ∈ Ioo S.lo S.hi ∧ g₂ ∈ Ioo S.lo S.hi ∧
      Real.cos (S.normalAngle 1 g₂ - S.normalAngle 1 g₁) < 0.8 := by
  refine ⟨linearIncStrip, 0.01, 0.44,
    ⟨by change (0 : ℝ) < 0.01; norm_num, by change (0.01 : ℝ) < 0.45; norm_num⟩,
    ⟨by change (0 : ℝ) < 0.44; norm_num, by change (0.44 : ℝ) < 0.45; norm_num⟩, ?_⟩
  have h1 : linearIncStrip.x 0.01 = 0.567 := by unfold linearIncStrip linX; norm_num
  have h2 : linearIncStrip.x 0.44 = 0.868 := by unfold linearIncStrip linX; norm_num
  have ha1 : Real.arcsin 0.567 < 0.61 :=
    arcsin_lt_of_taylor3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ha2 : 1.04 < Real.arcsin 0.868 :=
    lt_arcsin_of_taylor5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hΔ_lo : (0.86 : ℝ) < linearIncStrip.normalAngle 1 0.44 - linearIncStrip.normalAngle 1 0.01 := by
    unfold StripData.normalAngle StripData.angle
    rw [h1, h2]
    linarith
  have hΔ_hi : linearIncStrip.normalAngle 1 0.44 - linearIncStrip.normalAngle 1 0.01 < π / 2 := by
    have habs := abs_normal_angle_sub_lt_pi_div_two
      (x₁ := linearIncStrip.x 0.44) (x₂ := linearIncStrip.x 0.01)
      (g₁ := 0.44) (g₂ := 0.01) (σ := 1)
      (by rw [h2]; norm_num) (by rw [h2]; norm_num)
      (by rw [h1]; norm_num) (by rw [h1]; norm_num)
      (by norm_num) (by norm_num)
    exact (abs_lt.mp habs).2
  have hpi : (3 : ℝ) < π := three_lt_pi
  have hcos_lt : Real.cos (linearIncStrip.normalAngle 1 0.44 - linearIncStrip.normalAngle 1 0.01) <
      Real.cos 0.86 :=
    Real.strictAntiOn_cos ⟨by norm_num, by linarith⟩ ⟨by linarith, by linarith⟩ hΔ_lo
  have hcos_ub : Real.cos 0.86 ≤ 1 - (0.86 : ℝ) ^ 2 / 2 + (0.86 : ℝ) ^ 4 / 24 :=
    cos_le_taylor4 0.86
  have hnum : 1 - (0.86 : ℝ) ^ 2 / 2 + (0.86 : ℝ) ^ 4 / 24 < 0.8 := by norm_num
  linarith

/-! ## 3. ODE 内禀单调性、单调补充条件与纯多项式局部曲率判据 -/

namespace StripData

variable (S : StripData)

/-- ODE 内禀性质（无需额外假设）：对任意 `StripData`，半径 `r` 在 `[lo, hi]` 上严格递减。 -/
theorem r_strictAntiOn : StrictAntiOn S.r (Icc S.lo S.hi) := by
  have hcont : ContinuousOn S.r (Icc S.lo S.hi) :=
    fun g hg => (S.hd_r g hg).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Icc S.lo S.hi) hcont ?_
  rw [interior_Icc]
  intro g hg
  have hg' := Ioo_subset_Icc_self hg
  rw [(S.hd_r g hg').deriv]
  have hpos : 0 < S.r g * (1 + S.x' g) / S.x g :=
    div_pos (mul_pos (S.hr_pos g hg') (S.hxp_pos g hg')) (S.x_pos hg')
  linarith

/-- 由 `r` 严格递减，任意子区间 `[a, b] ⊆ [lo, hi]` 上的半径下界仅需在右端点 `b` 处检查。 -/
theorem r_ge_of_right_endpoint {a b rLo g : ℝ}
    (ha : a ∈ Icc S.lo S.hi) (hb : b ∈ Icc S.lo S.hi)
    (hg : g ∈ Icc a b) (hrb : rLo ≤ S.r b) : rLo ≤ S.r g := by
  have hg_mem : g ∈ Icc S.lo S.hi := ⟨ha.1.trans hg.1, hg.2.trans hb.2⟩
  exact hrb.trans (S.r_strictAntiOn.antitoneOn hg_mem hb hg.2)

/-- **极简补充条件 1（免分段直接得全域 `hcos`）**：
    仅在 `StripData` 上补充 `∀ g ∈ Icc lo hi, x' g ≤ 0`（`x` 单调非增），
    因 `g` 递增（跨度 `< 0.46`）与 `arcsin(x(g))` 非增（跨度 `< 1.11 - 0.58 = 0.53`）异号抵消，
    直接推出全域 `0.8 < cos(θ₁(g₁) - θ₁(g₂))`（实际上 `> 0.859`）。 -/
theorem cos_normalAngle_upper_gt_of_x'_nonpos
    (hxp_nonpos : ∀ g ∈ Icc S.lo S.hi, S.x' g ≤ 0)
    {g₁ g₂ : ℝ} (hg₁ : g₁ ∈ Icc S.lo S.hi) (hg₂ : g₂ ∈ Icc S.lo S.hi) :
    0.8 < Real.cos (S.normalAngle 1 g₁ - S.normalAngle 1 g₂) := by
  have hx_anti : AntitoneOn S.x (Icc S.lo S.hi) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc S.lo S.hi)
      (fun g hg => (S.hd_x g hg).continuousAt.continuousWithinAt)
      (fun g hg => (S.hd_x g (Ioo_subset_Icc_self (by rwa [interior_Icc] at hg))).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Icc]
    intro g hg
    have hg' := Ioo_subset_Icc_self hg
    rw [(S.hd_x g hg').deriv]
    exact hxp_nonpos g hg'
  have ha_lo : ∀ g ∈ Icc S.lo S.hi, (0.58 : ℝ) < S.angle g := fun g hg =>
    lt_arcsin_of_taylor5 (by norm_num) (by norm_num) (by linarith [S.hx_hi g hg])
      (by linarith [S.hx_lo g hg, show (0.58 : ℝ) - 0.58 ^ 3 / 6 + 0.58 ^ 5 / 120 < 0.55 by norm_num])
  have ha_hi : ∀ g ∈ Icc S.lo S.hi, S.angle g ≤ 1.11 := fun g hg =>
    arcsin_le_of_taylor7 (by norm_num) (by norm_num)
      (by linarith [S.hx_hi g hg, show (0.89 : ℝ) ≤ 1.11 - 1.11 ^ 3 / 6 + 1.11 ^ 5 / 120 - 1.11 ^ 7 / 5040 by norm_num])
  -- 由对称性归约到 `g₁ ≤ g₂`
  suffices hord : ∀ u v, u ∈ Icc S.lo S.hi → v ∈ Icc S.lo S.hi → u ≤ v →
      |S.normalAngle 1 v - S.normalAngle 1 u| < 0.53 by
    have habs : |S.normalAngle 1 g₁ - S.normalAngle 1 g₂| < 0.53 := by
      rcases le_total g₁ g₂ with hle | hle
      · rw [← abs_neg, neg_sub]
        exact hord g₁ g₂ hg₁ hg₂ hle
      · exact hord g₂ g₁ hg₂ hg₁ hle
    refine cos_gt_point_eight_of_sq_lt ?_
    rw [← sq_abs]
    nlinarith [abs_nonneg (S.normalAngle 1 g₁ - S.normalAngle 1 g₂)]
  intro u v hu hv huv
  have hxv_le : S.x v ≤ S.x u := hx_anti hu hv huv
  have hav_le : S.angle v ≤ S.angle u := Real.arcsin_le_arcsin hxv_le
  have hvu_lt : v - u < 0.46 := by linarith [hu.1, hv.2, S.width_lt]
  have hdiff_eq : S.normalAngle 1 v - S.normalAngle 1 u = (v - u) + (S.angle v - S.angle u) := by
    unfold normalAngle; ring
  rw [hdiff_eq]
  have hu_lo := ha_lo u hu
  have hu_hi := ha_hi u hu
  have hv_lo := ha_lo v hv
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- 附注：下轨负曲率 `curvature (-1) g < 0` 的充要条件是 `x' g < c g`（特别地 `x' g ≤ 0` 即充分）。 -/
theorem curvature_lower_neg_of_x'_lt_c {g : ℝ} (hg : g ∈ Icc S.lo S.hi) (h : S.x' g < S.c g) :
    S.curvature (-1) g < 0 := by
  unfold curvature
  have hden : 0 < S.r g * (1 - (-1) * S.c g) :=
    mul_pos (S.hr_pos g hg) (by linarith [S.c_pos hg])
  have hnum : (-1 : ℝ) * (S.c g + (-1) * S.x' g) < 0 := by linarith
  exact div_neg_of_neg_of_pos hnum hden

theorem curvature_lower_neg_of_x'_nonpos {g : ℝ} (hg : g ∈ Icc S.lo S.hi) (h : S.x' g ≤ 0) :
    S.curvature (-1) g < 0 :=
  S.curvature_lower_neg_of_x'_lt_c hg (lt_of_le_of_lt h (S.c_pos hg))

/-- 局部曲率界（带显式 `cHi` 有理见证，通吃正负曲率）：
    若 `c(g) ≤ cHi < 1`、`x'(g) ≤ xpHi`、`0 < rLo ≤ r(g)` 且 `cHi + xpHi < 2 * rLo * (1 - cHi)`，
    则 `S.curvature 1 g < 2`。 -/
theorem curvature_upper_lt_two_of_c_bound {g xLo cHi xpHi rLo : ℝ}
    (hg : g ∈ Icc S.lo S.hi)
    (hxLo_pos : 0 < xLo) (hx_ge : xLo ≤ S.x g)
    (hcHi_pos : 0 ≤ cHi) (hcHi_lt : cHi < 1) (hc_sq : 1 - xLo ^ 2 ≤ cHi ^ 2)
    (hxp_le : S.x' g ≤ xpHi) (_hrLo_pos : 0 < rLo) (hr_ge : rLo ≤ S.r g)
    (hineq : cHi + xpHi < 2 * rLo * (1 - cHi)) :
    S.curvature 1 g < 2 := by
  have hc_le : S.c g ≤ cHi := by
    have h1 : 1 - S.x g ^ 2 ≤ cHi ^ 2 := by nlinarith
    have h2 : S.c g ^ 2 ≤ cHi ^ 2 := by rw [S.c_sq hg]; exact h1
    nlinarith [S.c_pos hg]
  have hden_pos : 0 < S.r g * (1 - 1 * S.c g) :=
    mul_pos (S.hr_pos g hg) (by linarith [S.c_lt_one hg])
  unfold curvature
  rw [div_lt_iff₀ hden_pos]
  have h1c_le : 1 - cHi ≤ 1 - S.c g := by linarith
  have hmul : 2 * rLo * (1 - cHi) ≤ 2 * S.r g * (1 - S.c g) := by
    have h1 : 2 * rLo * (1 - cHi) ≤ 2 * S.r g * (1 - cHi) := by nlinarith
    have h2 : 2 * S.r g * (1 - cHi) ≤ 2 * S.r g * (1 - S.c g) := by nlinarith [S.hr_pos g hg]
    linarith
  linarith

/-- **无辅助变量纯多项式局部曲率判据**：
    对满足局部盒界 `xLo ≤ x(g)`、`x'(g) ≤ xpHi`、`rLo ≤ r(g)` 的点，
    只需纯多项式不等式 `xpHi < 2 * rLo ∧ (1 + 2 * rLo)^2 * (1 - xLo^2) < (2 * rLo - xpHi)^2`
    （完全不含 `sqrt`），即可推出 `S.curvature 1 g < 2`！ -/
theorem curvature_upper_lt_two_of_local_box {g xLo xpHi rLo : ℝ}
    (hg : g ∈ Icc S.lo S.hi)
    (hxLo_pos : 0 < xLo) (hx_ge : xLo ≤ S.x g)
    (hxp_le : S.x' g ≤ xpHi) (_hrLo_pos : 0 < rLo) (hr_ge : rLo ≤ S.r g)
    (hgap : xpHi < 2 * rLo)
    (hpoly : (1 + 2 * rLo) ^ 2 * (1 - xLo ^ 2) < (2 * rLo - xpHi) ^ 2) :
    S.curvature 1 g < 2 := by
  have hc_sq_le : S.c g ^ 2 ≤ 1 - xLo ^ 2 := by
    rw [S.c_sq hg]; nlinarith
  have hprod_sq : ((1 + 2 * rLo) * S.c g) ^ 2 < (2 * rLo - xpHi) ^ 2 := by
    have h1 : ((1 + 2 * rLo) * S.c g) ^ 2 = (1 + 2 * rLo) ^ 2 * S.c g ^ 2 := by ring
    rw [h1]
    have h2 : (1 + 2 * rLo) ^ 2 * S.c g ^ 2 ≤ (1 + 2 * rLo) ^ 2 * (1 - xLo ^ 2) :=
      mul_le_mul_of_nonneg_left hc_sq_le (sq_nonneg _)
    linarith
  have hlin : (1 + 2 * rLo) * S.c g < 2 * rLo - xpHi := by
    nlinarith [S.c_pos hg]
  have hden_pos : 0 < S.r g * (1 - 1 * S.c g) :=
    mul_pos (S.hr_pos g hg) (by linarith [S.c_lt_one hg])
  unfold curvature
  rw [div_lt_iff₀ hden_pos]
  have h1c_pos : 0 < 1 - S.c g := by linarith [S.c_lt_one hg]
  have hr_step : 2 * rLo * (1 - S.c g) ≤ 2 * S.r g * (1 - S.c g) := by nlinarith
  linarith

/-- 全局单盒 + 右端点 `r` 下界 + 单调 `x' ≤ 0` 一步放电 `hcos` 与 `hcurv`，直接接入 `strip_stop_upper_rail`。 -/
theorem strip_stop_upper_rail_of_monotone_box
    {K : Set P} {g_p g_q s : ℝ} {v : P} {L : ℝ → ℝ}
    {xLo xpHi rLo : ℝ}
    (hp : g_p ∈ Ioo S.lo S.hi) (hq : g_q ∈ Ioo S.lo S.hi) (hne : g_p ≠ g_q)
    (hmem : ∀ᶠ g in 𝓝 g_p, S.rail 1 g ∈ K)
    (hmate : S.rail (-1) g_p ∈ K)
    (hL : ∀ g ∈ Ioo S.lo S.hi, HasDerivAt L (S.speed 1 g) g)
    (hxLo_pos : 0 < xLo) (hx_ge : ∀ g ∈ Icc S.lo S.hi, xLo ≤ S.x g)
    (hxp_le : ∀ g ∈ Icc S.lo S.hi, S.x' g ≤ xpHi) (hxpHi_nonpos : xpHi ≤ 0)
    (hrLo_pos : 0 < rLo) (hr_hi : rLo ≤ S.r S.hi)
    (hpoly : (1 + 2 * rLo) ^ 2 * (1 - xLo ^ 2) < (2 * rLo - xpHi) ^ 2)
    (hguard : ∃ b ∈ K, 2 * ‖b - S.rail 1 g_p‖ ^ 2 < ⟪S.normal 1 g_p, b - S.rail 1 g_p⟫)
    (hsupp : Support K (S.rail 1 g_p) (S.rail 1 g_q) s v) : False := by
  have hlo_le_hi : S.lo ≤ S.hi := le_of_lt (lt_trans hp.1 hp.2)
  have hcurv : ∀ g ∈ Ioo S.lo S.hi, S.curvature 1 g < 2 := by
    intro g hg
    have hg' := Ioo_subset_Icc_self hg
    have hrg : rLo ≤ S.r g :=
      S.r_ge_of_right_endpoint ⟨le_rfl, hlo_le_hi⟩ ⟨hlo_le_hi, le_rfl⟩ hg' hr_hi
    exact S.curvature_upper_lt_two_of_local_box hg' hxLo_pos (hx_ge g hg')
      (hxp_le g hg') hrLo_pos hrg (by linarith) hpoly
  have hcos : ∀ g ∈ Ioo S.lo S.hi, 0.8 < Real.cos (S.normalAngle 1 g - S.normalAngle 1 g_p) := by
    intro g hg
    exact S.cos_normalAngle_upper_gt_of_x'_nonpos
      (fun t ht => (hxp_le t ht).trans hxpHi_nonpos)
      (Ioo_subset_Icc_self hg) (Ioo_subset_Icc_self hp)
  exact S.strip_stop_upper_rail hp (Ioo_subset_Icc_self hq) hne hmem hmate hcurv hcos hguard hsupp

end StripData

/-! ## 4. 分段局部区间证书框架 `UpperRailSeg`（不依赖单调性，优先分段推全域 `hcos` 与 `hcurv`） -/

/-- 上轨单个局部区间证书盒：记录子区间 `[a, b]` 上 `(x, x', r)` 的局部界与 `arcsin` 的多项式角界。 -/
structure UpperRailSeg where
  a : ℝ
  b : ℝ
  xLo : ℝ
  xHi : ℝ
  xpHi : ℝ
  rLo : ℝ
  αLo : ℝ
  αHi : ℝ

/-- 纯有理代数可检查的局部盒合法性谓词（不含任何 `sqrt` / `arcsin` / `cos`）：
    1. 用 5/7 阶泰勒多项式核验 `αLo ≤ arcsin(xLo)` 与 `arcsin(xHi) ≤ αHi`；
    2. 核验本段法线角盒 `[a + αLo, b + αHi]` 落入全局角包络 `[ΘLo, ΘHi]`；
    3. 用纯多项式不等式核验本段曲率 `< 2`。 -/
def UpperRailSeg.Valid (ΘLo ΘHi : ℝ) (seg : UpperRailSeg) : Prop :=
  0 < seg.xLo ∧ seg.xHi ≤ 1 ∧ 0 < seg.rLo ∧
  0 ≤ seg.αLo ∧ seg.αLo ≤ 1.5 ∧
  seg.αLo - seg.αLo ^ 3 / 6 + seg.αLo ^ 5 / 120 ≤ seg.xLo ∧
  0 ≤ seg.αHi ∧ seg.αHi ≤ 1.5 ∧
  seg.xHi ≤ seg.αHi - seg.αHi ^ 3 / 6 + seg.αHi ^ 5 / 120 - seg.αHi ^ 7 / 5040 ∧
  ΘLo ≤ seg.a + seg.αLo ∧ seg.b + seg.αHi ≤ ΘHi ∧
  seg.xpHi < 2 * seg.rLo ∧
  (1 + 2 * seg.rLo) ^ 2 * (1 - seg.xLo ^ 2) < (2 * seg.rLo - seg.xpHi) ^ 2

/-- 单个合法盒在其覆盖点 `g` 上同时给出全局角包络包含与上轨曲率 `< 2`。 -/
theorem StripData.upperRailSeg_point {S : StripData} {ΘLo ΘHi g : ℝ} {seg : UpperRailSeg}
    (hg : g ∈ Icc S.lo S.hi)
    (hvalid : seg.Valid ΘLo ΘHi)
    (hg_ab : g ∈ Icc seg.a seg.b)
    (hx_lo : seg.xLo ≤ S.x g) (hx_hi : S.x g ≤ seg.xHi)
    (hxp_hi : S.x' g ≤ seg.xpHi) (hr_lo : seg.rLo ≤ S.r g) :
    S.normalAngle 1 g ∈ Icc ΘLo ΘHi ∧ S.curvature 1 g < 2 := by
  rcases hvalid with ⟨hxLo_pos, hxHi_le, hrLo_pos, hαLo0, hαLo1, hpolyLo,
    hαHi0, hαHi1, hpolyHi, hΘLo, hΘHi, hgap, hcurvPoly⟩
  constructor
  · have hα_le : seg.αLo ≤ S.angle g := by
      have h1 : seg.αLo ≤ Real.arcsin seg.xLo :=
        le_arcsin_of_taylor5 hαLo0 hαLo1 (hx_lo.trans (hx_hi.trans hxHi_le)) hpolyLo
      exact h1.trans (Real.arcsin_le_arcsin hx_lo)
    have hα_ge : S.angle g ≤ seg.αHi := by
      have h1 : Real.arcsin seg.xHi ≤ seg.αHi :=
        arcsin_le_of_taylor7 hαHi0 hαHi1 hpolyHi
      exact (Real.arcsin_le_arcsin hx_hi).trans h1
    unfold StripData.normalAngle
    exact ⟨by linarith [hg_ab.1], by linarith [hg_ab.2]⟩
  · exact S.curvature_upper_lt_two_of_local_box hg hxLo_pos hx_lo hxp_hi hrLo_pos hr_lo hgap hcurvPoly

/-- 辅助谓词：条带 `S` 在 `[lo, hi]` 上被有限分段盒 `segs` 覆盖，且每点在所属盒上满足 `(x, x', r)` 局部界。 -/
def StripData.CoveredBySegs (S : StripData) (segs : List UpperRailSeg) : Prop :=
  ∀ g ∈ Icc S.lo S.hi,
    ∃ seg ∈ segs,
      g ∈ Icc seg.a seg.b ∧
      seg.xLo ≤ S.x g ∧ S.x g ≤ seg.xHi ∧
      S.x' g ≤ seg.xpHi ∧ seg.rLo ≤ S.r g

/-- 无缝拼接区间链覆盖引理：若链表相邻段首尾相接（`s₁.b = s₂.a`），则任意落在总起止端点间的点
    必落入链表中某一段 `[seg.a, seg.b]`。 -/
def SegChain : List UpperRailSeg → ℝ → ℝ → Prop
  | [], _, _ => False
  | [s], lo, hi => s.a ≤ lo ∧ hi ≤ s.b
  | s :: t :: rest, lo, hi => s.a ≤ lo ∧ s.b = t.a ∧ SegChain (t :: rest) s.b hi

theorem mem_of_segChain : ∀ {segs : List UpperRailSeg} {lo hi g : ℝ},
    SegChain segs lo hi → lo ≤ g → g ≤ hi → ∃ seg ∈ segs, g ∈ Icc seg.a seg.b
  | [], _, _, _, hch, _, _ => False.elim hch
  | [s], _, _, _, ⟨h1, h2⟩, hlo, hhi =>
    ⟨s, by simp, ⟨h1.trans hlo, hhi.trans h2⟩⟩
  | s :: t :: rest, _, _, g, ⟨h1, _hjoin, hrest⟩, hlo, hhi => by
    by_cases hgb : g ≤ s.b
    · exact ⟨s, by simp, ⟨h1.trans hlo, hgb⟩⟩
    · have hgt : s.b ≤ g := le_of_not_ge hgb
      obtain ⟨seg, hmem, hgab⟩ := mem_of_segChain hrest hgt hhi
      exact ⟨seg, List.mem_cons_of_mem s hmem, hgab⟩

/-- 由分段盒覆盖 + 逐盒合法性，直接推出全域法线角包络与全域上轨曲率 `< 2`。 -/
theorem StripData.normalAngle_and_curvature_of_segs {S : StripData} {ΘLo ΘHi : ℝ}
    {segs : List UpperRailSeg}
    (hvalid : ∀ seg ∈ segs, seg.Valid ΘLo ΘHi)
    (hcov : S.CoveredBySegs segs) :
    (∀ g ∈ Icc S.lo S.hi, S.normalAngle 1 g ∈ Icc ΘLo ΘHi) ∧
    (∀ g ∈ Icc S.lo S.hi, S.curvature 1 g < 2) := by
  constructor
  · intro g hg
    obtain ⟨seg, hmem, hgab, hxlo, hxhi, hxphi, hrlo⟩ := hcov g hg
    exact (S.upperRailSeg_point hg (hvalid seg hmem) hgab hxlo hxhi hxphi hrlo).1
  · intro g hg
    obtain ⟨seg, hmem, hgab, hxlo, hxhi, hxphi, hrlo⟩ := hcov g hg
    exact (S.upperRailSeg_point hg (hvalid seg hmem) hgab hxlo hxhi hxphi hrlo).2

/-- **分段全域余弦界定理（2 阶版）**：若所有分段盒合法且总角跨度 `(ΘHi - ΘLo)^2 < 0.4`，
    则全域任意两点满足 `0.8 < cos(θ₁(g₁) - θ₁(g₂))`（无需 `x` 单调！）。 -/
theorem StripData.cos_normalAngle_upper_gt_of_segs {S : StripData} {ΘLo ΘHi : ℝ}
    {segs : List UpperRailSeg}
    (hvalid : ∀ seg ∈ segs, seg.Valid ΘLo ΘHi)
    (hcov : S.CoveredBySegs segs)
    (hspan : (ΘHi - ΘLo) ^ 2 < 0.4)
    {g₁ g₂ : ℝ} (hg₁ : g₁ ∈ Icc S.lo S.hi) (hg₂ : g₂ ∈ Icc S.lo S.hi) :
    0.8 < Real.cos (S.normalAngle 1 g₁ - S.normalAngle 1 g₂) := by
  have hθ := (S.normalAngle_and_curvature_of_segs hvalid hcov).1
  have h1 := hθ g₁ hg₁
  have h2 := hθ g₂ hg₂
  refine cos_gt_point_eight_of_sq_lt ?_
  have hlo : -(ΘHi - ΘLo) ≤ S.normalAngle 1 g₁ - S.normalAngle 1 g₂ := by linarith [h1.1, h2.2]
  have hhi : S.normalAngle 1 g₁ - S.normalAngle 1 g₂ ≤ ΘHi - ΘLo := by linarith [h1.2, h2.1]
  have hsq : (S.normalAngle 1 g₁ - S.normalAngle 1 g₂) ^ 2 ≤ (ΘHi - ΘLo) ^ 2 := by nlinarith
  linarith

/-- **分段全域余弦界定理（紧 6 阶版）**：只要总角跨度 `ΘHi - ΘLo ≤ 0.643`，即得全域 `0.8 < cos`。 -/
theorem StripData.cos_normalAngle_upper_gt_of_segs_tight {S : StripData} {ΘLo ΘHi : ℝ}
    {segs : List UpperRailSeg}
    (hvalid : ∀ seg ∈ segs, seg.Valid ΘLo ΘHi)
    (hcov : S.CoveredBySegs segs)
    (hspan : ΘHi - ΘLo ≤ 0.643)
    {g₁ g₂ : ℝ} (hg₁ : g₁ ∈ Icc S.lo S.hi) (hg₂ : g₂ ∈ Icc S.lo S.hi) :
    0.8 < Real.cos (S.normalAngle 1 g₁ - S.normalAngle 1 g₂) := by
  have hθ := (S.normalAngle_and_curvature_of_segs hvalid hcov).1
  have h1 := hθ g₁ hg₁
  have h2 := hθ g₂ hg₂
  refine cos_gt_point_eight_of_abs_le ?_
  exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

/-- 直接接入 `SameStrip.strip_arcData_upper`（以分段局部盒完全放电 `hcos` 与 `hcurv`）。 -/
theorem StripData.strip_arcData_upper_of_segs {S : StripData} {ΘLo ΘHi g_p g_q : ℝ}
    {L : ℝ → ℝ} {segs : List UpperRailSeg}
    (hp : g_p ∈ Ioo S.lo S.hi) (hq : g_q ∈ Ioo S.lo S.hi) (hne : g_p ≠ g_q)
    (hL : ∀ g ∈ Ioo S.lo S.hi, HasDerivAt L (S.speed 1 g) g)
    (hvalid : ∀ seg ∈ segs, seg.Valid ΘLo ΘHi)
    (hcov : S.CoveredBySegs segs)
    (hspan : ΘHi - ΘLo ≤ 0.643) :
    ArcData (S.rail 1 g_p) (S.rail 1 g_q) (S.normal 1 g_p) 1 := by
  have hcurv_all := (S.normalAngle_and_curvature_of_segs hvalid hcov).2
  exact S.strip_arcData_upper hp hq hne hL
    (fun g hg => hcurv_all g (Ioo_subset_Icc_self hg))
    (fun g hg => S.cos_normalAngle_upper_gt_of_segs_tight hvalid hcov hspan
      (Ioo_subset_Icc_self hg) (Ioo_subset_Icc_self hp))

/-- 直接接入 `SameStrip.strip_bracket_upper_rail`（以分段局部盒完全放电 `hcos` 与 `hcurv`）。 -/
theorem StripData.strip_bracket_upper_rail_of_segs {S : StripData} {K : Set P}
    {ΘLo ΘHi g_p g_q : ℝ} {L : ℝ → ℝ} {segs : List UpperRailSeg}
    (hp : g_p ∈ Ioo S.lo S.hi) (hq : g_q ∈ Ioo S.lo S.hi) (hne : g_p ≠ g_q)
    (hmem : ∀ᶠ g in 𝓝 g_p, S.rail 1 g ∈ K)
    (hmate : S.rail (-1) g_p ∈ K)
    (hL : ∀ g ∈ Ioo S.lo S.hi, HasDerivAt L (S.speed 1 g) g)
    (hvalid : ∀ seg ∈ segs, seg.Valid ΘLo ΘHi)
    (hcov : S.CoveredBySegs segs)
    (hspan : ΘHi - ΘLo ≤ 0.643)
    (hguard : ∃ b ∈ K, 2 * ‖b - S.rail 1 g_p‖ ^ 2 < ⟪S.normal 1 g_p, b - S.rail 1 g_p⟫) :
    Bracket K (S.rail 1 g_p) (S.rail 1 g_q) := by
  have hcurv_all := (S.normalAngle_and_curvature_of_segs hvalid hcov).2
  exact S.strip_bracket_upper_rail hp (Ioo_subset_Icc_self hq) hne hmem hmate
    (fun g hg => hcurv_all g (Ioo_subset_Icc_self hg))
    (fun g hg => S.cos_normalAngle_upper_gt_of_segs_tight hvalid hcov hspan
      (Ioo_subset_Icc_self hg) (Ioo_subset_Icc_self hp))
    hguard

/-- 直接接入 `SameStrip.strip_stop_upper_rail`（以分段局部盒完全放电 `hcos` 与 `hcurv`）。 -/
theorem StripData.strip_stop_upper_rail_of_segs {S : StripData} {K : Set P}
    {ΘLo ΘHi g_p g_q s : ℝ} {v : P} {L : ℝ → ℝ} {segs : List UpperRailSeg}
    (hp : g_p ∈ Ioo S.lo S.hi) (hq : g_q ∈ Ioo S.lo S.hi) (hne : g_p ≠ g_q)
    (hmem : ∀ᶠ g in 𝓝 g_p, S.rail 1 g ∈ K)
    (hmate : S.rail (-1) g_p ∈ K)
    (hL : ∀ g ∈ Ioo S.lo S.hi, HasDerivAt L (S.speed 1 g) g)
    (hvalid : ∀ seg ∈ segs, seg.Valid ΘLo ΘHi)
    (hcov : S.CoveredBySegs segs)
    (hspan : ΘHi - ΘLo ≤ 0.643)
    (hguard : ∃ b ∈ K, 2 * ‖b - S.rail 1 g_p‖ ^ 2 < ⟪S.normal 1 g_p, b - S.rail 1 g_p⟫)
    (hsupp : Support K (S.rail 1 g_p) (S.rail 1 g_q) s v) : False := by
  have hcurv_all := (S.normalAngle_and_curvature_of_segs hvalid hcov).2
  exact S.strip_stop_upper_rail hp (Ioo_subset_Icc_self hq) hne hmem hmate
    (fun g hg => hcurv_all g (Ioo_subset_Icc_self hg))
    (fun g hg => S.cos_normalAngle_upper_gt_of_segs_tight hvalid hcov hspan
      (Ioo_subset_Icc_self hg) (Ioo_subset_Icc_self hp))
    hguard hsupp

/-! ## 5. 对照 `Lean06/strip.py` 的真实条带 16 段有理证书（Lean 内核全自动核验） -/

/-- 由 `export_rational_boxes.py` 在 Arb 严格区间算术下对真实条带 `[-X, G]` 导出的 16 段无缝有理局部盒。
    覆盖区间 `[-0.739086, -0.283907] ⊇ [-X, G]`（同时覆盖复制条带 `t1` 的 `[H, G]`）。 -/
def realStripSegs16 : List UpperRailSeg :=
  [ ⟨-369543/500000, -682189/1000000, 1667/2000, 877/1000, -1621/5000, 8293/10000, 983/1000, 134/125⟩,
    ⟨-682189/1000000, -156323/250000, 1583/2000, 4169/5000, -457/1250, 4071/5000, 911/1000, 247/250⟩,
    ⟨-156323/250000, -113679/200000, 7507/10000, 3959/5000, -3903/10000, 319/400, 847/1000, 229/250⟩,
    ⟨-113679/200000, -511497/1000000, 7109/10000, 751/1000, -1011/2500, 779/1000, 197/250, 213/250⟩,
    ⟨-511497/1000000, -2273/5000, 6721/10000, 889/1250, -823/2000, 1897/2500, 147/200, 397/500⟩,
    ⟨-2273/5000, -426151/1000000, 6531/10000, 1681/2500, -2619/5000, 7481/10000, 709/1000, 37/50⟩,
    ⟨-426151/1000000, -198851/500000, 3171/5000, 3267/5000, -1303/2500, 737/1000, 171/250, 143/200⟩,
    ⟨-198851/500000, -184627/500000, 1539/2500, 1269/2000, -5183/10000, 1451/2000, 661/1000, 69/100⟩,
    ⟨-184627/500000, -35503/100000, 379/625, 6159/10000, -5777/10000, 1799/2500, 649/1000, 333/500⟩,
    ⟨-35503/100000, -68161/200000, 1493/2500, 6067/10000, -5751/10000, 446/625, 319/500, 327/500⟩,
    ⟨-68161/200000, -326581/1000000, 5881/10000, 239/400, -2863/5000, 283/400, 313/500, 643/1000⟩,
    ⟨-326581/1000000, -78089/250000, 579/1000, 1471/2500, -57/100, 7013/10000, 123/200, 79/125⟩,
    ⟨-78089/250000, -76311/250000, 1149/2000, 5793/10000, -6007/10000, 6981/10000, 609/1000, 31/50⟩,
    ⟨-76311/250000, -74533/250000, 57/100, 1437/2500, -749/1250, 139/200, 151/250, 123/200⟩,
    ⟨-74533/250000, -14551/50000, 1131/2000, 5703/10000, -5977/10000, 3459/5000, 599/1000, 609/1000⟩,
    ⟨-14551/50000, -283907/1000000, 561/1000, 2829/5000, -2981/5000, 1377/2000, 593/1000, 151/250⟩ ]

/-- Lean 内核纯代数核验：`realStripSegs16` 无缝覆盖 `[-739086/1000000, -283907/1000000]`。 -/
theorem realStripSegs16_chain :
    SegChain realStripSegs16 (-739086/1000000) (-283907/1000000) := by
  simp only [realStripSegs16, SegChain]
  norm_num

/-- Lean 内核纯代数核验：`realStripSegs16` 全部 16 段同时满足角包络 `[0.219, 0.390]` 与曲率 `< 2` 判据。 -/
theorem realStripSegs16_valid :
    ∀ seg ∈ realStripSegs16, seg.Valid (219 / 1000) (390 / 1000) := by
  intro seg hmem
  simp only [realStripSegs16, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold UpperRailSeg.Valid; norm_num)

/-- 端到端实例接入：任何满足 `StripData` 且 `[lo, hi] ⊆ [-0.739086, -0.283907]` 并在 `realStripSegs16`
    各段上满足 `(x, x', r)` 局部区间界的条带，均在 Lean 内核内自动放电 `hcos` 与 `hcurv` 并触发上轨排除。 -/
theorem StripData.strip_stop_upper_rail_of_realStripSegs16
    {S : StripData} {K : Set P} {g_p g_q s : ℝ} {v : P} {L : ℝ → ℝ}
    (hlo : (-739086 / 1000000 : ℝ) ≤ S.lo) (hhi : S.hi ≤ -283907 / 1000000)
    (hseg_bounds : ∀ seg ∈ realStripSegs16, ∀ g ∈ Icc S.lo S.hi, g ∈ Icc seg.a seg.b →
      seg.xLo ≤ S.x g ∧ S.x g ≤ seg.xHi ∧ S.x' g ≤ seg.xpHi ∧ seg.rLo ≤ S.r g)
    (hp : g_p ∈ Ioo S.lo S.hi) (hq : g_q ∈ Ioo S.lo S.hi) (hne : g_p ≠ g_q)
    (hmem : ∀ᶠ g in 𝓝 g_p, S.rail 1 g ∈ K)
    (hmate : S.rail (-1) g_p ∈ K)
    (hL : ∀ g ∈ Ioo S.lo S.hi, HasDerivAt L (S.speed 1 g) g)
    (hguard : ∃ b ∈ K, 2 * ‖b - S.rail 1 g_p‖ ^ 2 < ⟪S.normal 1 g_p, b - S.rail 1 g_p⟫)
    (hsupp : Support K (S.rail 1 g_p) (S.rail 1 g_q) s v) : False := by
  have hcov : S.CoveredBySegs realStripSegs16 := by
    intro g hg
    obtain ⟨seg, hmem_seg, hgab⟩ :=
      mem_of_segChain realStripSegs16_chain (hlo.trans hg.1) (hg.2.trans hhi)
    obtain ⟨hxlo, hxhi, hxphi, hrlo⟩ := hseg_bounds seg hmem_seg g hg hgab
    exact ⟨seg, hmem_seg, hgab, hxlo, hxhi, hxphi, hrlo⟩
  exact S.strip_stop_upper_rail_of_segs hp hq hne hmem hmate hL
    realStripSegs16_valid hcov (by norm_num) hguard hsupp

/-! ## 6. 公理审计 -/

#print axioms one_sub_sq_div_two_le_cos
#print axioms taylor3_le_sin
#print axioms cos_le_taylor4
#print axioms sin_le_taylor5
#print axioms taylor6_le_cos
#print axioms taylor7_le_sin
#print axioms three_lt_pi
#print axioms cos_gt_point_eight_of_sq_lt
#print axioms cos_gt_point_eight_of_abs_le
#print axioms le_arcsin_of_taylor5
#print axioms arcsin_le_of_taylor7
#print axioms StripData.scale
#print axioms StripData.scale_curvature
#print axioms counterexample_scale_breaks_hcurv
#print axioms counterexample_stripData_not_hcurv
#print axioms counterexample_stripData_not_hcos
#print axioms StripData.r_strictAntiOn
#print axioms StripData.r_ge_of_right_endpoint
#print axioms StripData.cos_normalAngle_upper_gt_of_x'_nonpos
#print axioms StripData.curvature_lower_neg_of_x'_nonpos
#print axioms StripData.curvature_upper_lt_two_of_c_bound
#print axioms StripData.curvature_upper_lt_two_of_local_box
#print axioms StripData.strip_stop_upper_rail_of_monotone_box
#print axioms StripData.upperRailSeg_point
#print axioms mem_of_segChain
#print axioms StripData.normalAngle_and_curvature_of_segs
#print axioms StripData.cos_normalAngle_upper_gt_of_segs
#print axioms StripData.cos_normalAngle_upper_gt_of_segs_tight
#print axioms StripData.strip_arcData_upper_of_segs
#print axioms StripData.strip_bracket_upper_rail_of_segs
#print axioms StripData.strip_stop_upper_rail_of_segs
#print axioms realStripSegs16_chain
#print axioms realStripSegs16_valid
#print axioms StripData.strip_stop_upper_rail_of_realStripSegs16

end
end DT

