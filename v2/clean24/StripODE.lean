import StripGateBridge
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Lean11G: 原文条带 ODE 右端、适用域分母非零、局部存在唯一性与 `StripData` 积分构造

本模块严格依据 `Delaunay.tex`（§2, §6）与 `arbproof.py` / `chart.py` 中实际使用的条带微分方程，
完成以下完全形式化（零 `sorry` / 零 `admit` / 零自定义公理 / 零 `native_decide`）：

1. **原文实际右端与势函数**：
   - 精确定义 `odeNum`、`odeDen`、`odeR`（对应 `R(x, g, U)`）、`odeK0`（对应 `K_0(x, g, U)`）
     及其对状态变量 `x` 的精确偏导 `odeDRx`、`odeK0Dx`（对应 `arbproof.py` 的 `rx` 与 `kx`）。
   - 证明精确偏导公式 `hasDerivAt_odeR_x` 与 `hasDerivAt_odeK0_x`。
2. **粗矩形反例与适用斜带管分母严格负（非零）**：
   - **反例** `odeDen_zero_in_naive_box`：证明对任意 `U ∈ [1.59, 1.60]`，在 `g = -0.74` 处存在
     `x ∈ (0.55, 0.88)` 使分母 `odeDen U (-0.74) x = 0`，严格排除把整个粗矩形 `[-X, G] × [0.55, 0.89]`
     当作无奇点适用域的错误宣称。
   - **适用斜带管** `admissibleSlice g := Icc (max 0.55 (0.30 - 0.7 * g)) 0.89`（`g ∈ [-0.75, -0.28]`）：
     利用二次凸性与初等三角界，纯代数证明整条斜带管上 `odeDen U g x ≤ -0.08 < 0`（一致远离零）。
   - **中央初值局部盒** `g ∈ [-0.742, -0.736]`, `x ∈ [0.869, 0.885]`, `U ∈ [1.593, 1.594]`：
     进一步证明 `odeDen U g x ≤ -0.25 < 0`、`odeNum U g x > 0`、`odeNum + odeDen < 0`，
     从而严格得到 `-1 < odeR U g x < 0`（既有 `‖odeR‖ ≤ 1` 又有 `0 < 1 + odeR`）。
3. **中央初值参数定位与存在唯一性**：
   - 证明 Dottie 常数 `X`（`cos X = X`, `X ∈ (0, 1)`）精确满足 `X ∈ (0.7390, 0.7392)`。
   - 证明对任意 `U ∈ [1.5934, 1.5936]`，初值方程 `odeK0 U (-X) x₀ = U * sin X - 1`
     在 `(0.875, 0.879)` 上存在**唯一**解 `x₀`。
4. **局部 Lipschitz、Picard-Lindelöf 局部存在性与 Grönwall 唯一性**：
   - 对任意满足 `odeDen ≤ -δ < 0` 的闭盒证出显式有界常数 `L` 与 Lipschitz 常数 `K`；
   - 通用局部存在性 `odeR_local_exists` 与中央初值显式局部存在唯一性 `odeR_local_existsUnique_at_central`
     （仅在局部区间 `[-X - 0.002, -X + 0.002]` 上，**严禁将局部存在称为全区间 `[-X, G]` 存在**）；
   - 斜带管上的全区间唯一性 `odeR_unique_on_admissibleTube`（凡轨道落入 `admissibleSlice` 且初值相同的两解必重合）。
5. **由给定 `x` 解积分构造 `r` 与 `O`，证出 `StripData`、唯一性、中央初值并端到端接入 `StripGateBridge`**：
   - 定义 `rFromX`（对数半径积分指数）与 `OFromX`（圆心向量积分），证明初值、正性、ODE 导数及唯一性；
   - 构造 `mkStripDataOfX` / `mkCentralStripDataOfX`（任意光滑 `x` 解）以及
     `mkStripDataOfODE` / `mkCentralStripDataOfODE`（原文实际 ODE 解，自动消去 `ContinuousOn x'` 假设）；
   - 证出中央初值对齐（`S.rail 1 (-X) = centralC X`、`S.rail (-1) (-X) = centralZ`）并无缝接入
     `StripData.full_first_copy_glue_and_gate_chain_of_arcLen`；
   - 将局部存在定理产出的局部解直接喂入 `mkCentralStripDataOfODE`，在 Lean 内核内**零外部解假设**
     产出真实局部 `StripData` 实例（仅定义在局部区间 `[-X, -X + 0.001]` 上）及局部门恒等式。
-/

open Set Real Filter Topology Metric
open scoped RealInnerProductSpace NNReal

namespace DT
noncomputable section

/-! ## 1. 初等三角泰勒界（自包含，无需外部数值表） -/

private theorem one_sub_sq_div_two_le_cos' (u : ℝ) : 1 - u ^ 2 / 2 ≤ Real.cos u := by
  suffices h : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t by
    rcases le_total 0 u with hu | hu
    · exact h u hu
    · simpa [Real.cos_neg] using h (-u) (by linarith)
  intro t ht
  let f : ℝ → ℝ := fun s => Real.cos s - (1 - s ^ 2 / 2)
  have hdf : ∀ s : ℝ, HasDerivAt f (-Real.sin s + s) s := by
    intro s
    have h1 := Real.hasDerivAt_cos s
    have h2 : HasDerivAt (fun z : ℝ => 1 - z ^ 2 / 2) (0 - (2 * s ^ (2 - 1)) / 2) s :=
      (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)
    convert h1.sub h2 using 1
    ring
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ => (hdf s).continuousAt.continuousWithinAt)
      (fun s _ => (hdf s).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [(hdf s).deriv]
    linarith [Real.sin_le (interior_subset hs : 0 ≤ s)]
  have h0 : f 0 ≤ f t := hmono (by simp) ht ht
  simp only [f, Real.cos_zero] at h0
  linarith

private theorem taylor3_le_sin' {u : ℝ} (hu : 0 ≤ u) : u - u ^ 3 / 6 ≤ Real.sin u := by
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
    linarith [one_sub_sq_div_two_le_cos' s]
  have h0 : f 0 ≤ f u := hmono (by simp) hu hu
  simp only [f, Real.sin_zero] at h0
  linarith

private theorem cos_le_taylor4' (u : ℝ) : Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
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
    linarith [taylor3_le_sin' (interior_subset hs : 0 ≤ s)]
  have h0 : f 0 ≤ f t := hmono (by simp) ht ht
  simp only [f, Real.cos_zero] at h0
  linarith

private theorem sin_le_taylor5' {u : ℝ} (hu : 0 ≤ u) :
    Real.sin u ≤ u - u ^ 3 / 6 + u ^ 5 / 120 := by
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
    linarith [cos_le_taylor4' s]
  have h0 : f 0 ≤ f u := hmono (by simp) hu hu
  simp only [f, Real.sin_zero] at h0
  linarith

private theorem taylor6_le_cos' (u : ℝ) :
    1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 ≤ Real.cos u := by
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
    linarith [sin_le_taylor5' (interior_subset hs : 0 ≤ s)]
  have h0 : f 0 ≤ f t := hmono (by simp) ht ht
  simp only [f, Real.cos_zero] at h0
  linarith

private theorem taylor7_le_sin' {u : ℝ} (hu : 0 ≤ u) :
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
    linarith [taylor6_le_cos' s]
  have h0 : f 0 ≤ f u := hmono (by simp) hu hu
  simp only [f, Real.sin_zero] at h0
  linarith

private theorem uIcc_subset_Ioo' {a b x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    uIcc x y ⊆ Ioo a b := by
  intro t ht
  rw [mem_uIcc] at ht
  rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨lt_of_lt_of_le hx.1 h1, lt_of_le_of_lt h2 hy.2⟩
  · exact ⟨lt_of_lt_of_le hy.1 h1, lt_of_le_of_lt h2 hx.2⟩

/-! ## 2. 原文实际 ODE 右端 `odeR`、势函数 `odeK0` 及精确偏导 -/

/-- 原文条带 ODE 右端分子：`N(U, g, x) = (1 - x²) (1 - U (x cos g + sin g))`
    （对应 `Delaunay.tex` §2 与 `arbproof.py` 第 20-22 行）。 -/
def odeNum (U g x : ℝ) : ℝ :=
  (1 - x ^ 2) * (1 - U * (x * Real.cos g + Real.sin g))

/-- 原文条带 ODE 右端分母：`D(U, g, x) = 1 + 2 x² - U (3 x cos g + (1 - x²) sin g)`。 -/
def odeDen (U g x : ℝ) : ℝ :=
  1 + 2 * x ^ 2 - U * (3 * x * Real.cos g + (1 - x ^ 2) * Real.sin g)

/-- 原文条带 ODE 精确右端：`R(U, g, x) = N(U, g, x) / D(U, g, x)`，
    以时间参数 `g` 为第一变元、状态 `x` 为第二变元以便直接对接 Picard-Lindelöf。 -/
def odeR (U g x : ℝ) : ℝ :=
  odeNum U g x / odeDen U g x

/-- 分子对 `x` 的偏导：`∂_x N(U, g, x)`。 -/
def odeNumDx (U g x : ℝ) : ℝ :=
  -2 * x * (1 - U * (x * Real.cos g + Real.sin g)) - (1 - x ^ 2) * (U * Real.cos g)

/-- 分母对 `x` 的偏导：`∂_x D(U, g, x) = 4 x - U (3 cos g - 2 x sin g)`。 -/
def odeDenDx (U g x : ℝ) : ℝ :=
  4 * x - U * (3 * Real.cos g - 2 * x * Real.sin g)

/-- 右端 `odeR` 对状态变量 `x` 的精确偏导：`∂_x R = (N_x D - N D_x) / D²`
    （与 `arbproof.py` 第 71 行的 `rx` 恒等）。 -/
def odeDRx (U g x : ℝ) : ℝ :=
  (odeNumDx U g x * odeDen U g x - odeNum U g x * odeDenDx U g x) / (odeDen U g x) ^ 2

/-- 原文势函数 `K_0(U, g, x) = (1 - 2 x² + U (x³ cos g + (1 - x²) sin g)) / (1 - x²)^(3/2)`
    （对应 `Delaunay.tex` §2 与 `arbproof.py` 第 26 行）。 -/
def odeK0 (U g x : ℝ) : ℝ :=
  (1 - 2 * x ^ 2 + U * (x ^ 3 * Real.cos g + (1 - x ^ 2) * Real.sin g)) /
    (Real.sqrt (1 - x ^ 2)) ^ 3

/-- 势函数对 `x` 的偏导公式：`∂_x K_0(U, g, x) = -x D(U, g, x) / ((1 - x²)² √(1 - x²))`
    （对应 `arbproof.py` 第 28-30 行的 `kx`）。 -/
def odeK0Dx (U g x : ℝ) : ℝ :=
  -x * odeDen U g x / ((1 - x ^ 2) ^ 2 * Real.sqrt (1 - x ^ 2))

/-- 分母的二次多项式标准形：`D(U, g, x) = (2 + U sin g) x² - 3 U cos g · x + (1 - U sin g)`。 -/
theorem odeDen_quadratic_form (U g x : ℝ) :
    odeDen U g x =
      (2 + U * Real.sin g) * x ^ 2 - (3 * U * Real.cos g) * x + (1 - U * Real.sin g) := by
  unfold odeDen
  ring

/-- 分子与分母之和的精确化简（用于证明 `R > -1`）：
    `N + D = (2 + x²) - U x (4 - x²) cos g - 2 U (1 - x²) sin g`。 -/
theorem odeNum_add_odeDen (U g x : ℝ) :
    odeNum U g x + odeDen U g x =
      (2 + x ^ 2) - U * x * (4 - x ^ 2) * Real.cos g - 2 * U * (1 - x ^ 2) * Real.sin g := by
  unfold odeNum odeDen
  ring

/-- `odeNum U g` 对 `x` 的精确导数。 -/
theorem hasDerivAt_odeNum_x (U g x : ℝ) :
    HasDerivAt (odeNum U g) (odeNumDx U g x) x := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (0 - 2 * x ^ (2 - 1)) x :=
    (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)
  have h2 : HasDerivAt (fun t : ℝ => 1 - U * (t * Real.cos g + Real.sin g))
      (0 - U * (1 * Real.cos g + 0)) x :=
    (hasDerivAt_const x (1 : ℝ)).sub
      ((((hasDerivAt_id' x).mul_const (Real.cos g)).add (hasDerivAt_const x (Real.sin g))).const_mul U)
  have hmul : HasDerivAt (fun t : ℝ => (1 - t ^ 2) * (1 - U * (t * Real.cos g + Real.sin g)))
      ((0 - 2 * x ^ (2 - 1)) * (1 - U * (x * Real.cos g + Real.sin g)) +
        (1 - x ^ 2) * (0 - U * (1 * Real.cos g + 0))) x := h1.mul h2
  have hval : (0 - 2 * x ^ (2 - 1)) * (1 - U * (x * Real.cos g + Real.sin g)) +
      (1 - x ^ 2) * (0 - U * (1 * Real.cos g + 0)) = odeNumDx U g x := by
    unfold odeNumDx; ring
  rw [hval] at hmul
  exact hmul

/-- `odeDen U g` 对 `x` 的精确导数。 -/
theorem hasDerivAt_odeDen_x (U g x : ℝ) :
    HasDerivAt (odeDen U g) (odeDenDx U g x) x := by
  have h1 : HasDerivAt (fun t : ℝ => 1 + 2 * t ^ 2) (0 + 2 * (2 * x ^ (2 - 1))) x :=
    (hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_pow 2 x).const_mul 2)
  have h2 : HasDerivAt (fun t : ℝ => 3 * t * Real.cos g + (1 - t ^ 2) * Real.sin g)
      ((3 * 1) * Real.cos g + (0 - 2 * x ^ (2 - 1)) * Real.sin g) x :=
    (((hasDerivAt_id' x).const_mul 3).mul_const (Real.cos g)).add
      (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)).mul_const (Real.sin g))
  have hsub : HasDerivAt (fun t : ℝ => 1 + 2 * t ^ 2 - U * (3 * t * Real.cos g + (1 - t ^ 2) * Real.sin g))
      ((0 + 2 * (2 * x ^ (2 - 1))) - U * ((3 * 1) * Real.cos g + (0 - 2 * x ^ (2 - 1)) * Real.sin g)) x :=
    h1.sub (h2.const_mul U)
  have hval : (0 + 2 * (2 * x ^ (2 - 1))) - U * ((3 * 1) * Real.cos g + (0 - 2 * x ^ (2 - 1)) * Real.sin g) =
      odeDenDx U g x := by
    unfold odeDenDx; ring
  rw [hval] at hsub
  exact hsub

/-- 在分母非零点，`odeR U g` 对 `x` 的精确偏导为 `odeDRx U g x`。 -/
theorem hasDerivAt_odeR_x {U g x : ℝ} (hden : odeDen U g x ≠ 0) :
    HasDerivAt (odeR U g) (odeDRx U g x) x := by
  unfold odeR odeDRx
  exact (hasDerivAt_odeNum_x U g x).div (hasDerivAt_odeDen_x U g x) hden

/-- 当 `|x| < 1` 时，`odeK0 U g` 对 `x` 的精确偏导为 `odeK0Dx U g x = -x D / ((1 - x²)² √(1 - x²))`。 -/
theorem hasDerivAt_odeK0_x {U g x : ℝ} (hx : 0 < 1 - x ^ 2) :
    HasDerivAt (odeK0 U g) (odeK0Dx U g x) x := by
  have hsq_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr hx
  have hsq_ne : Real.sqrt (1 - x ^ 2) ≠ 0 := hsq_pos.ne'
  have hsq_sq : (Real.sqrt (1 - x ^ 2)) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hx.le
  have h1x : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * x) x := by
    convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x) using 1
    ring
  have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2))
      ((-2 * x) / (2 * Real.sqrt (1 - x ^ 2))) x :=
    h1x.sqrt hx.ne'
  have hden : HasDerivAt (fun t : ℝ => (Real.sqrt (1 - t ^ 2)) ^ 3)
      (3 * (Real.sqrt (1 - x ^ 2)) ^ (3 - 1) * ((-2 * x) / (2 * Real.sqrt (1 - x ^ 2)))) x :=
    hsqrt.pow 3
  have hnum : HasDerivAt
      (fun t : ℝ => 1 - 2 * t ^ 2 + U * (t ^ 3 * Real.cos g + (1 - t ^ 2) * Real.sin g))
      (-4 * x + U * (3 * x ^ 2 * Real.cos g - 2 * x * Real.sin g)) x := by
    have ha : HasDerivAt (fun t : ℝ => 1 - 2 * t ^ 2) (0 - 2 * (2 * x ^ (2 - 1))) x :=
      (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).const_mul 2)
    have hb : HasDerivAt (fun t : ℝ => t ^ 3 * Real.cos g + (1 - t ^ 2) * Real.sin g)
        ((3 * x ^ (3 - 1)) * Real.cos g + (0 - 2 * x ^ (2 - 1)) * Real.sin g) x :=
      ((hasDerivAt_pow 3 x).mul_const (Real.cos g)).add
        (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)).mul_const (Real.sin g))
    convert ha.add (hb.const_mul U) using 1
    ring
  have hdiv := hnum.div hden (pow_ne_zero 3 hsq_ne)
  have hval :
      ((-4 * x + U * (3 * x ^ 2 * Real.cos g - 2 * x * Real.sin g)) * Real.sqrt (1 - x ^ 2) ^ 3 -
        (1 - 2 * x ^ 2 + U * (x ^ 3 * Real.cos g + (1 - x ^ 2) * Real.sin g)) *
          (3 * Real.sqrt (1 - x ^ 2) ^ (3 - 1) * (-2 * x / (2 * Real.sqrt (1 - x ^ 2))))) /
        (Real.sqrt (1 - x ^ 2) ^ 3) ^ 2 = odeK0Dx U g x := by
    unfold odeK0Dx odeDen
    have hx_ne : 1 - x ^ 2 ≠ 0 := hx.ne'
    have hpow2 : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := hsq_sq
    have hpow3 : Real.sqrt (1 - x ^ 2) ^ 3 = (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) := by
      calc Real.sqrt (1 - x ^ 2) ^ 3 = Real.sqrt (1 - x ^ 2) ^ 2 * Real.sqrt (1 - x ^ 2) := by ring
      _ = (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) := by rw [hpow2]
    have hpow6 : (Real.sqrt (1 - x ^ 2) ^ 3) ^ 2 = (1 - x ^ 2) ^ 3 := by
      calc (Real.sqrt (1 - x ^ 2) ^ 3) ^ 2 = (Real.sqrt (1 - x ^ 2) ^ 2) ^ 3 := by ring
      _ = (1 - x ^ 2) ^ 3 := by rw [hpow2]
    norm_num
    rw [hpow6, hpow3, hpow2]
    field_simp [hsq_ne, hx_ne]
    rw [hpow2]
    ring
  rw [hval] at hdiv
  exact hdiv

/-- 二次凸性端点判据：当 `2 + U sin g ≥ 0` 时，若闭区间端点 `[x₁, x₂]` 均满足
    `odeDen U g xᵢ ≤ B`，则整段 `[x₁, x₂]` 满足 `odeDen U g x ≤ B`。 -/
theorem odeDen_le_of_endpoints {U g x₁ x₂ x B : ℝ}
    (hconv : 0 ≤ 2 + U * Real.sin g)
    (hx : x ∈ Icc x₁ x₂)
    (h1 : odeDen U g x₁ ≤ B)
    (h2 : odeDen U g x₂ ≤ B) :
    odeDen U g x ≤ B := by
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with rfl | hlt
  · have hxeq : x = x₁ := le_antisymm hx.2 hx.1
    rwa [hxeq]
  · let t : ℝ := (x - x₁) / (x₂ - x₁)
    have hdx : 0 < x₂ - x₁ := sub_pos.mpr hlt
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hdx.le
    have ht1 : t ≤ 1 := (div_le_one hdx).mpr (by linarith [hx.2])
    have hx_eq : x = (1 - t) * x₁ + t * x₂ := by
      dsimp [t]; field_simp [hdx.ne']; ring
    have hident :
        odeDen U g x =
          (1 - t) * odeDen U g x₁ + t * odeDen U g x₂ -
            (2 + U * Real.sin g) * t * (1 - t) * (x₂ - x₁) ^ 2 := by
      rw [odeDen_quadratic_form, odeDen_quadratic_form, odeDen_quadratic_form, hx_eq]
      ring
    have hquad_nn : 0 ≤ (2 + U * Real.sin g) * t * (1 - t) * (x₂ - x₁) ^ 2 := by
      have h1mt : 0 ≤ 1 - t := by linarith
      have hsq : 0 ≤ (x₂ - x₁) ^ 2 := sq_nonneg _
      nlinarith [mul_nonneg hconv ht0, mul_nonneg h1mt hsq]
    have hcomb : (1 - t) * odeDen U g x₁ + t * odeDen U g x₂ ≤ B := by
      have h1mt : 0 ≤ 1 - t := by linarith
      nlinarith
    linarith

/-! ## 3. 粗矩形反例与全局斜带适用管的分母严格负证明 -/

/-- **反例（粗矩形 `[-0.74, -0.28] × [0.55, 0.89]` 分母有零点）**：
    对任意 `U ∈ [1.59, 1.60]`，在 `g = -0.74` 处存在 `x ∈ (0.55, 0.88)` 使
    `odeDen U (-0.74) x = 0`。因此不能宣称整个粗矩形 `[-X, G] × [0.55, 0.89]` 上分母非零。 -/
theorem odeDen_zero_in_naive_box {U : ℝ} (hU : U ∈ Icc (1.59 : ℝ) 1.60) :
    ∃ x ∈ Ioo (0.55 : ℝ) 0.88, odeDen U (-0.74) x = 0 := by
  have hcos_lo : (0.738 : ℝ) ≤ Real.cos (-0.74) := by
    rw [Real.cos_neg]
    have h := taylor6_le_cos' 0.74
    linarith [show (0.738 : ℝ) ≤ 1 - (0.74 : ℝ) ^ 2 / 2 + (0.74 : ℝ) ^ 4 / 24 - (0.74 : ℝ) ^ 6 / 720 by norm_num]
  have hcos_hi : Real.cos (-0.74) ≤ 0.740 := by
    rw [Real.cos_neg]
    have h := cos_le_taylor4' 0.74
    linarith [show 1 - (0.74 : ℝ) ^ 2 / 2 + (0.74 : ℝ) ^ 4 / 24 ≤ (0.740 : ℝ) by norm_num]
  have hsin_hi : Real.sin (-0.74) ≤ -0.672 := by
    rw [Real.sin_neg]
    have h := taylor3_le_sin' (u := 0.74) (by norm_num)
    linarith [show (0.672 : ℝ) ≤ 0.74 - (0.74 : ℝ) ^ 3 / 6 by norm_num]
  have hsin_lo : (-0.675 : ℝ) ≤ Real.sin (-0.74) := by
    rw [Real.sin_neg]
    have h := sin_le_taylor5' (u := 0.74) (by norm_num)
    linarith [show (0.74 : ℝ) - (0.74 : ℝ) ^ 3 / 6 + (0.74 : ℝ) ^ 5 / 120 ≤ 0.675 by norm_num]
  have hpos : 0 < odeDen U (-0.74) 0.55 := by
    unfold odeDen
    have hterm : 3 * (0.55 : ℝ) * Real.cos (-0.74) + (1 - (0.55 : ℝ) ^ 2) * Real.sin (-0.74) ≤ 0.753 := by
      nlinarith
    have hterm_nn : 0 ≤ 3 * (0.55 : ℝ) * Real.cos (-0.74) + (1 - (0.55 : ℝ) ^ 2) * Real.sin (-0.74) := by
      nlinarith
    nlinarith [hU.1, hU.2]
  have hneg : odeDen U (-0.74) 0.88 < 0 := by
    unfold odeDen
    have hterm : 1.795 ≤ 3 * (0.88 : ℝ) * Real.cos (-0.74) + (1 - (0.88 : ℝ) ^ 2) * Real.sin (-0.74) := by
      nlinarith
    nlinarith [hU.1, hU.2]
  have hcont : ContinuousOn (odeDen U (-0.74)) (Icc 0.55 0.88) := by
    intro x _
    exact (hasDerivAt_odeDen_x U (-0.74) x).continuousAt.continuousWithinAt
  have hmem : (0 : ℝ) ∈ Icc (odeDen U (-0.74) 0.88) (odeDen U (-0.74) 0.55) :=
    ⟨hneg.le, hpos.le⟩
  obtain ⟨x, hxIcc, hx0⟩ := intermediate_value_Icc' (by norm_num : (0.55 : ℝ) ≤ 0.88) hcont hmem
  refine ⟨x, ⟨lt_of_le_of_ne hxIcc.1 ?_, lt_of_le_of_ne hxIcc.2 ?_⟩, hx0⟩
  · rintro rfl; linarith
  · rintro rfl; linarith

/-- 覆盖真实条带轨迹的全局适用斜带截片：`x ∈ [max(0.55, 0.30 - 0.7 g), 0.89]`。 -/
def admissibleSlice (g : ℝ) : Set ℝ :=
  Icc (max (0.55 : ℝ) (0.30 - 0.7 * g)) 0.89

/-- **全局斜带适用管分母一致严格负（纯代数、零分段）**：
    对所有 `U ∈ [1.59, 1.60]`、`g ∈ [-0.75, -0.28]` 与 `x ∈ admissibleSlice g`，
    均有 `odeDen U g x ≤ -0.08 < 0`（从而分母处处非零且 `|odeDen U g x| ≥ 0.08`）。 -/
theorem odeDen_le_neg_on_admissibleTube {U g x : ℝ}
    (hU : U ∈ Icc (1.59 : ℝ) 1.60)
    (hg : g ∈ Icc (-0.75 : ℝ) (-0.28))
    (hx : x ∈ admissibleSlice g) :
    odeDen U g x ≤ -0.08 := by
  let t : ℝ := -g
  have ht_lo : (0.28 : ℝ) ≤ t := by dsimp [t]; linarith [hg.2]
  have ht_hi : t ≤ 0.75 := by dsimp [t]; linarith [hg.1]
  have hcos_lb : 1 - t ^ 2 / 2 ≤ Real.cos g := by
    have heq : Real.cos g = Real.cos t := by dsimp [t]; rw [Real.cos_neg]
    rw [heq]; exact one_sub_sq_div_two_le_cos' t
  have hsin_lb : -t ≤ Real.sin g := by
    have heq : Real.sin g = -Real.sin t := by dsimp [t]; rw [Real.sin_neg, neg_neg]
    rw [heq]; linarith [Real.sin_le (by linarith : 0 ≤ t)]
  have hconv : 0 ≤ 2 + U * Real.sin g := by
    nlinarith [hU.1, hU.2, hsin_lb, ht_hi]
  have hright : odeDen U g 0.89 ≤ -0.08 := by
    unfold odeDen
    have ht2 : t ^ 2 ≤ 0.75 ^ 2 := by nlinarith
    have hterm_lb : 1.76 ≤ 3 * (0.89 : ℝ) * Real.cos g + (1 - (0.89 : ℝ) ^ 2) * Real.sin g := by
      have hc : 1 - (0.75 : ℝ) ^ 2 / 2 ≤ Real.cos g := by linarith
      have hs : -(0.75 : ℝ) ≤ Real.sin g := by linarith
      nlinarith
    nlinarith [hU.1]
  have hleft : odeDen U g (max (0.55 : ℝ) (0.30 - 0.7 * g)) ≤ -0.08 := by
    rcases le_total (0.55 : ℝ) (0.30 - 0.7 * g) with hle | hle
    · rw [max_eq_right hle]
      have hx1_eq : (0.30 : ℝ) - 0.7 * g = 0.30 + 0.7 * t := by dsimp [t]; ring
      rw [hx1_eq]
      unfold odeDen
      have h1x_nn : 0 ≤ 1 - (0.30 + 0.7 * t) ^ 2 := by nlinarith
      have h3x_nn : 0 ≤ 3 * (0.30 + 0.7 * t) := by linarith
      have hterm_lb :
          3 * (0.30 + 0.7 * t) * (1 - t ^ 2 / 2) - (1 - (0.30 + 0.7 * t) ^ 2) * t ≤
          3 * (0.30 + 0.7 * t) * Real.cos g + (1 - (0.30 + 0.7 * t) ^ 2) * Real.sin g := by
        have h1 : 3 * (0.30 + 0.7 * t) * (1 - t ^ 2 / 2) ≤ 3 * (0.30 + 0.7 * t) * Real.cos g :=
          mul_le_mul_of_nonneg_left hcos_lb h3x_nn
        have h2 : (1 - (0.30 + 0.7 * t) ^ 2) * (-t) ≤ (1 - (0.30 + 0.7 * t) ^ 2) * Real.sin g :=
          mul_le_mul_of_nonneg_left hsin_lb h1x_nn
        linarith
      have hpoly_pos :
          0 ≤ 3 * (0.30 + 0.7 * t) * (1 - t ^ 2 / 2) - (1 - (0.30 + 0.7 * t) ^ 2) * t := by
        have ht2 : t ^ 2 ≤ 0.75 ^ 2 := by nlinarith
        have h1mt2 : (0.7 : ℝ) ≤ 1 - t ^ 2 / 2 := by linarith
        have h1x_le : 1 - (0.30 + 0.7 * t) ^ 2 ≤ 0.76 := by nlinarith
        nlinarith
      have hU_step :
          1 + 2 * (0.30 + 0.7 * t) ^ 2 -
            U * (3 * (0.30 + 0.7 * t) * Real.cos g + (1 - (0.30 + 0.7 * t) ^ 2) * Real.sin g) ≤
          1 + 2 * (0.30 + 0.7 * t) ^ 2 -
            1.59 * (3 * (0.30 + 0.7 * t) * (1 - t ^ 2 / 2) - (1 - (0.30 + 0.7 * t) ^ 2) * t) := by
        nlinarith [hU.1, hterm_lb, hpoly_pos]
      have hcubic :
          1 + 2 * (0.30 + 0.7 * t) ^ 2 -
            1.59 * (3 * (0.30 + 0.7 * t) * (1 - t ^ 2 / 2) - (1 - (0.30 + 0.7 * t) ^ 2) * t) =
          -0.08635625 + (t - 0.75) * (0.8904 * t ^ 2 + 1.6955 * t + 0.219525) := by
        ring
      have hQ_pos : 0 ≤ 0.8904 * t ^ 2 + 1.6955 * t + 0.219525 := by nlinarith
      have hprod_nonpos : (t - 0.75) * (0.8904 * t ^ 2 + 1.6955 * t + 0.219525) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hQ_pos
      linarith
    · rw [max_eq_left hle]
      have ht_le : t ≤ 0.36 := by dsimp [t]; linarith
      unfold odeDen
      have ht2 : t ^ 2 ≤ 0.36 ^ 2 := by nlinarith
      have hterm_lb : 1.29 ≤ 3 * (0.55 : ℝ) * Real.cos g + (1 - (0.55 : ℝ) ^ 2) * Real.sin g := by
        have hc : 1 - (0.36 : ℝ) ^ 2 / 2 ≤ Real.cos g := by linarith
        have hs : -(0.36 : ℝ) ≤ Real.sin g := by linarith
        nlinarith
      nlinarith [hU.1]
  exact odeDen_le_of_endpoints hconv hx hleft hright

theorem odeDen_ne_zero_on_admissibleTube {U g x : ℝ}
    (hU : U ∈ Icc (1.59 : ℝ) 1.60)
    (hg : g ∈ Icc (-0.75 : ℝ) (-0.28))
    (hx : x ∈ admissibleSlice g) :
    odeDen U g x ≠ 0 := by
  linarith [odeDen_le_neg_on_admissibleTube hU hg hx]

/-! ## 4. 中央初值常数 `X` 与 `x₀` 定位及中央局部盒精确界 -/

/-- Dottie 常数 `X ∈ (0, 1)`（满足 `cos X = X`）严格落在 `(0.7390, 0.7395)` 内。 -/
theorem dottie_X_bounds {X : ℝ} (hX : X ∈ Ioo (0 : ℝ) 1) (hcosX : Real.cos X = X) :
    X ∈ Ioo (0.7390 : ℝ) 0.7395 := by
  have hpi : (2 : ℝ) ≤ π := Real.two_le_pi
  have hanti : StrictAntiOn (fun t => Real.cos t - t) (Icc 0 1) := by
    intro a ha b hb hab
    have hcos_lt : Real.cos b < Real.cos a :=
      Real.strictAntiOn_cos ⟨ha.1, by linarith [ha.2]⟩ ⟨hb.1, by linarith [hb.2]⟩ hab
    linarith
  have hlo : 0 < Real.cos 0.7390 - 0.7390 := by
    have h := taylor6_le_cos' 0.7390
    linarith [show (0.7390 : ℝ) <
      1 - (0.7390 : ℝ) ^ 2 / 2 + (0.7390 : ℝ) ^ 4 / 24 - (0.7390 : ℝ) ^ 6 / 720 by norm_num]
  have hhi : Real.cos 0.7395 - 0.7395 < 0 := by
    have h := cos_le_taylor4' 0.7395
    linarith [show 1 - (0.7395 : ℝ) ^ 2 / 2 + (0.7395 : ℝ) ^ 4 / 24 < (0.7395 : ℝ) by norm_num]
  have hX0 : Real.cos X - X = 0 := by linarith
  constructor
  · by_contra hle
    push Not at hle
    have := hanti.antitoneOn ⟨hX.1.le, hX.2.le⟩ ⟨by norm_num, by norm_num⟩ hle
    linarith
  · by_contra hle
    push Not at hle
    have := hanti.antitoneOn ⟨by norm_num, by norm_num⟩ ⟨hX.1.le, hX.2.le⟩ hle
    linarith

private theorem central_box_trig_bounds {g : ℝ} (hg : g ∈ Icc (-0.742 : ℝ) (-0.736)) :
    Real.cos g ∈ Icc (0.737 : ℝ) 0.742 ∧ Real.sin g ∈ Icc (-0.676 : ℝ) (-0.671) := by
  let t : ℝ := -g
  have ht_lo : (0.736 : ℝ) ≤ t := by dsimp [t]; linarith [hg.2]
  have ht_hi : t ≤ 0.742 := by dsimp [t]; linarith [hg.1]
  have hpi : (2 : ℝ) ≤ π := Real.two_le_pi
  have hcos_eq : Real.cos g = Real.cos t := by dsimp [t]; rw [Real.cos_neg]
  have hsin_eq : Real.sin g = -Real.sin t := by dsimp [t]; rw [Real.sin_neg, neg_neg]
  have hcos_lo : (0.737 : ℝ) ≤ Real.cos t := by
    have h1 : Real.cos 0.742 ≤ Real.cos t :=
      Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by norm_num, by linarith⟩ ht_hi
    have h2 := taylor6_le_cos' 0.742
    have h3 : (0.737 : ℝ) ≤ 1 - (0.742 : ℝ) ^ 2 / 2 + (0.742 : ℝ) ^ 4 / 24 - (0.742 : ℝ) ^ 6 / 720 := by
      norm_num
    linarith
  have hcos_hi : Real.cos t ≤ 0.742 := by
    have h1 : Real.cos t ≤ Real.cos 0.736 :=
      Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith⟩ ⟨by linarith, by linarith⟩ ht_lo
    have h2 := cos_le_taylor4' 0.736
    have h3 : 1 - (0.736 : ℝ) ^ 2 / 2 + (0.736 : ℝ) ^ 4 / 24 ≤ (0.742 : ℝ) := by norm_num
    linarith
  have hsin_lo : (0.671 : ℝ) ≤ Real.sin t := by
    have h1 : Real.sin 0.736 ≤ Real.sin t :=
      Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ht_lo
    have h2 := taylor7_le_sin' (u := 0.736) (by norm_num)
    have h3 : (0.671 : ℝ) ≤
        0.736 - (0.736 : ℝ) ^ 3 / 6 + (0.736 : ℝ) ^ 5 / 120 - (0.736 : ℝ) ^ 7 / 5040 := by
      norm_num
    linarith
  have hsin_hi : Real.sin t ≤ 0.676 := by
    have h1 : Real.sin t ≤ Real.sin 0.742 :=
      Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ht_hi
    have h2 := sin_le_taylor5' (u := 0.742) (by norm_num)
    have h3 : (0.742 : ℝ) - (0.742 : ℝ) ^ 3 / 6 + (0.742 : ℝ) ^ 5 / 120 ≤ 0.676 := by norm_num
    linarith
  rw [hcos_eq, hsin_eq]
  exact ⟨⟨hcos_lo, hcos_hi⟩, ⟨by linarith, by linarith⟩⟩

/-- **中央局部盒上的全套精确界**：
    对 `U ∈ [1.593, 1.594]`、`g ∈ [-0.742, -0.736]`、`x ∈ [0.869, 0.885]`：
    (1) `odeDen U g x ≤ -0.25`（分母严格负且远离零）；
    (2) `0 < odeNum U g x` 且 `odeNum U g x + odeDen U g x < 0`；
    (3) `-1 < odeR U g x < 0`（从而 `‖odeR U g x‖ ≤ 1` 且 `0 < 1 + odeR U g x`）。 -/
theorem central_local_box_bounds {U g x : ℝ}
    (hU : U ∈ Icc (1.593 : ℝ) 1.594)
    (hg : g ∈ Icc (-0.742 : ℝ) (-0.736))
    (hx : x ∈ Icc (0.869 : ℝ) 0.885) :
    odeDen U g x ≤ -0.25 ∧
    0 < odeNum U g x ∧
    odeNum U g x + odeDen U g x < 0 ∧
    -1 < odeR U g x ∧
    odeR U g x < 0 := by
  obtain ⟨hcos, hsin⟩ := central_box_trig_bounds hg
  have hconv : 0 ≤ 2 + U * Real.sin g := by nlinarith [hU.1, hU.2, hsin.1]
  have hden_lo : odeDen U g 0.869 ≤ -0.25 := by
    unfold odeDen
    have hterm : 1.755 ≤ 3 * (0.869 : ℝ) * Real.cos g + (1 - (0.869 : ℝ) ^ 2) * Real.sin g := by
      nlinarith [hcos.1, hsin.1]
    nlinarith [hU.1]
  have hden_hi : odeDen U g 0.885 ≤ -0.25 := by
    unfold odeDen
    have hterm : 1.805 ≤ 3 * (0.885 : ℝ) * Real.cos g + (1 - (0.885 : ℝ) ^ 2) * Real.sin g := by
      nlinarith [hcos.1, hsin.1]
    nlinarith [hU.1]
  have hden : odeDen U g x ≤ -0.25 := odeDen_le_of_endpoints hconv hx hden_lo hden_hi
  have hnum_pos : 0 < odeNum U g x := by
    unfold odeNum
    have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hlin : x * Real.cos g + Real.sin g < 0 := by nlinarith [hx.1, hx.2, hcos.2, hsin.2]
    have hfac : 0 < 1 - U * (x * Real.cos g + Real.sin g) := by nlinarith [hU.1]
    exact mul_pos h1x hfac
  have hsum_neg : odeNum U g x + odeDen U g x < 0 := by
    rw [odeNum_add_odeDen]
    have hx4 : 0 ≤ x * (4 - x ^ 2) := by nlinarith [hx.1, hx.2]
    have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hcoef :
        x * (4 - x ^ 2) * (0.737 : ℝ) + 2 * (1 - x ^ 2) * (-0.676 : ℝ) ≤
        x * (4 - x ^ 2) * Real.cos g + 2 * (1 - x ^ 2) * Real.sin g := by
      have h1 := mul_le_mul_of_nonneg_left hcos.1 hx4
      have h2 := mul_le_mul_of_nonneg_left hsin.1 (by linarith : 0 ≤ 2 * (1 - x ^ 2))
      linarith
    let d : ℝ := x - 0.869
    have hd0 : 0 ≤ d := by dsimp [d]; linarith [hx.1]
    have hd1 : d ≤ 0.016 := by dsimp [d]; linarith [hx.2]
    have hx_eq : x = 0.869 + d := by dsimp [d]; ring
    have hcoef_pos : 0 ≤ x * (4 - x ^ 2) * (0.737 : ℝ) + 2 * (1 - x ^ 2) * (-0.676 : ℝ) := by
      rw [hx_eq]
      have hd2 : d ^ 2 ≤ 0.016 ^ 2 := by nlinarith
      have hd3 : d ^ 3 ≤ 0.016 ^ 3 := by nlinarith
      nlinarith
    have hU_step :
        (2 + x ^ 2) - U * x * (4 - x ^ 2) * Real.cos g - 2 * U * (1 - x ^ 2) * Real.sin g ≤
        (2 + x ^ 2) - 1.593 * (x * (4 - x ^ 2) * (0.737 : ℝ) + 2 * (1 - x ^ 2) * (-0.676 : ℝ)) := by
      have heq :
          U * x * (4 - x ^ 2) * Real.cos g + 2 * U * (1 - x ^ 2) * Real.sin g =
          U * (x * (4 - x ^ 2) * Real.cos g + 2 * (1 - x ^ 2) * Real.sin g) := by ring
      nlinarith [hU.1, hcoef, hcoef_pos, heq]
    have hpoly_neg :
        (2 + x ^ 2) - 1.593 * (x * (4 - x ^ 2) * (0.737 : ℝ) + 2 * (1 - x ^ 2) * (-0.676 : ℝ)) < 0 := by
      rw [hx_eq]
      have hd2 : d ^ 2 ≤ 0.016 ^ 2 := by nlinarith
      have hd3 : d ^ 3 ≤ 0.016 ^ 3 := by nlinarith
      have hexp :
          (2 + (0.869 + d) ^ 2) -
            1.593 * ((0.869 + d) * (4 - (0.869 + d) ^ 2) * (0.737 : ℝ) +
              2 * (1 - (0.869 + d) ^ 2) * (-0.676 : ℝ)) =
          (-28040258698731 / 1000000000000000 : ℝ) +
            d * (-4041587241197 / 1000000000000) +
            d ^ 2 * (1906988887 / 1000000000) +
            d ^ 3 * (1174041 / 1000000) := by
        ring
      rw [hexp]
      nlinarith
    linarith
  have hden_neg : odeDen U g x < 0 := by linarith
  have hR_neg : odeR U g x < 0 := div_neg_of_pos_of_neg hnum_pos hden_neg
  have hR_gt : -1 < odeR U g x := by
    unfold odeR
    rw [lt_div_iff_of_neg hden_neg]
    linarith
  exact ⟨hden, hnum_pos, hsum_neg, hR_gt, hR_neg⟩

/-- **中央初值 `x₀` 的存在唯一性（完全在 Lean 内核内证毕）**：
    对满足 `cos X = X` 的 Dottie 常数 `X ∈ (0, 1)` 与任意 `U ∈ [1.5934, 1.5936]`，
    方程 `odeK0 U (-X) x₀ = U * sin X - 1` 在 `(0.875, 0.879)` 上存在**唯一**解 `x₀`。 -/
theorem existsUnique_central_x0 {U X : ℝ}
    (hU : U ∈ Icc (1.5934 : ℝ) 1.5936)
    (hX : X ∈ Ioo (0 : ℝ) 1) (hcosX : Real.cos X = X) :
    ∃! x₀ : ℝ, x₀ ∈ Ioo (0.875 : ℝ) 0.879 ∧ odeK0 U (-X) x₀ = U * Real.sin X - 1 := by
  have hXb : X ∈ Ioo (0.7390 : ℝ) 0.7395 := dottie_X_bounds hX hcosX
  have hpi : (2 : ℝ) ≤ π := Real.two_le_pi
  have hsinX_lo : (0.6735 : ℝ) ≤ Real.sin X := by
    have h1 : Real.sin 0.7390 ≤ Real.sin X :=
      Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩
        ⟨by linarith [hXb.1], by linarith [hXb.2]⟩ hXb.1.le
    have h2 := taylor7_le_sin' (u := 0.7390) (by norm_num)
    have h3 : (0.6735 : ℝ) ≤
        0.7390 - (0.7390 : ℝ) ^ 3 / 6 + (0.7390 : ℝ) ^ 5 / 120 - (0.7390 : ℝ) ^ 7 / 5040 := by
      norm_num
    linarith
  have hsinX_hi : Real.sin X ≤ 0.6740 := by
    have h1 : Real.sin X ≤ Real.sin 0.7395 :=
      Real.strictMonoOn_sin.monotoneOn ⟨by linarith [hXb.1], by linarith [hXb.2]⟩
        ⟨by linarith, by linarith⟩ hXb.2.le
    have h2 := sin_le_taylor5' (u := 0.7395) (by norm_num)
    have h3 : (0.7395 : ℝ) - (0.7395 : ℝ) ^ 3 / 6 + (0.7395 : ℝ) ^ 5 / 120 ≤ 0.6740 := by norm_num
    linarith
  have hg_mem : -X ∈ Icc (-0.742 : ℝ) (-0.736) := ⟨by linarith [hXb.2], by linarith [hXb.1]⟩
  have hU_wide : U ∈ Icc (1.593 : ℝ) 1.594 := ⟨by linarith [hU.1], by linarith [hU.2]⟩
  have hderiv_pos : ∀ x ∈ Icc (0.875 : ℝ) 0.879,
      HasDerivAt (odeK0 U (-X)) (odeK0Dx U (-X) x) x ∧ 0 < odeK0Dx U (-X) x := by
    intro x hx
    have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hden : odeDen U (-X) x ≤ -0.25 :=
      (central_local_box_bounds hU_wide hg_mem (x := x) ⟨by linarith [hx.1], by linarith [hx.2]⟩).1
    refine ⟨hasDerivAt_odeK0_x h1x, ?_⟩
    unfold odeK0Dx
    have hnum_pos : 0 < -x * odeDen U (-X) x := by nlinarith [hx.1, hden]
    have hden_pos : 0 < (1 - x ^ 2) ^ 2 * Real.sqrt (1 - x ^ 2) :=
      mul_pos (pow_pos h1x 2) (Real.sqrt_pos.mpr h1x)
    exact div_pos hnum_pos hden_pos
  have hcont : ContinuousOn (odeK0 U (-X)) (Icc 0.875 0.879) :=
    fun x hx => (hderiv_pos x hx).1.continuousAt.continuousWithinAt
  have hmono : StrictMonoOn (odeK0 U (-X)) (Icc 0.875 0.879) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0.875 0.879) hcont ?_
    rw [interior_Icc]
    intro x hx
    obtain ⟨hd, hp⟩ := hderiv_pos x (Ioo_subset_Icc_self hx)
    rw [hd.deriv]
    exact hp
  have hcos_negX : Real.cos (-X) = X := by rw [Real.cos_neg, hcosX]
  have hsin_negX : Real.sin (-X) = -Real.sin X := Real.sin_neg X
  have hlo : odeK0 U (-X) 0.875 < U * Real.sin X - 1 := by
    unfold odeK0
    rw [hcos_negX, hsin_negX]
    have h1x : (0 : ℝ) < 1 - (0.875 : ℝ) ^ 2 := by norm_num
    have hsq_pos : 0 < Real.sqrt (1 - (0.875 : ℝ) ^ 2) := Real.sqrt_pos.mpr h1x
    have hc_lo : (0.484 : ℝ) ≤ Real.sqrt (1 - (0.875 : ℝ) ^ 2) := by
      have hsq : (0.484 : ℝ) ^ 2 ≤ 1 - (0.875 : ℝ) ^ 2 := by norm_num
      nlinarith [Real.sq_sqrt h1x.le]
    rw [div_lt_iff₀ (pow_pos hsq_pos 3)]
    have hc3_lo : (0.484 : ℝ) ^ 3 ≤ Real.sqrt (1 - (0.875 : ℝ) ^ 2) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hc_lo 3
    have hrhs_lb : (0.07315 : ℝ) * (0.484 : ℝ) ^ 3 ≤ (U * Real.sin X - 1) * Real.sqrt (1 - (0.875 : ℝ) ^ 2) ^ 3 := by
      have h1 : (0.07315 : ℝ) ≤ U * Real.sin X - 1 := by nlinarith [hU.1, hsinX_lo]
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 0.484) 3]
    have hlhs_ub :
        1 - 2 * (0.875 : ℝ) ^ 2 + U * ((0.875 : ℝ) ^ 3 * X + (1 - (0.875 : ℝ) ^ 2) * -Real.sin X) ≤
        0.0068 := by
      have hterm : (0.875 : ℝ) ^ 3 * X + (1 - (0.875 : ℝ) ^ 2) * -Real.sin X ≤ 0.3376 := by
        nlinarith [hXb.2, hsinX_lo]
      nlinarith [hU.1, hU.2]
    have hnum : (0.0068 : ℝ) < (0.07315 : ℝ) * (0.484 : ℝ) ^ 3 := by norm_num
    linarith
  have hhi : U * Real.sin X - 1 < odeK0 U (-X) 0.879 := by
    unfold odeK0
    rw [hcos_negX, hsin_negX]
    have h1x : (0 : ℝ) < 1 - (0.879 : ℝ) ^ 2 := by norm_num
    have hsq_pos : 0 < Real.sqrt (1 - (0.879 : ℝ) ^ 2) := Real.sqrt_pos.mpr h1x
    have hc_hi : Real.sqrt (1 - (0.879 : ℝ) ^ 2) ≤ 0.4769 := by
      have hsq : 1 - (0.879 : ℝ) ^ 2 ≤ (0.4769 : ℝ) ^ 2 := by norm_num
      nlinarith [Real.sq_sqrt h1x.le]
    rw [lt_div_iff₀ (pow_pos hsq_pos 3)]
    have hc3_hi : Real.sqrt (1 - (0.879 : ℝ) ^ 2) ^ 3 ≤ (0.4769 : ℝ) ^ 3 :=
      pow_le_pow_left₀ hsq_pos.le hc_hi 3
    have hrhs_ub : (U * Real.sin X - 1) * Real.sqrt (1 - (0.879 : ℝ) ^ 2) ^ 3 ≤ (0.0741 : ℝ) * (0.4769 : ℝ) ^ 3 := by
      have h1 : U * Real.sin X - 1 ≤ 0.0741 := by nlinarith [hU.2, hsinX_hi]
      have h0 : 0 ≤ U * Real.sin X - 1 := by nlinarith [hU.1, hsinX_lo]
      nlinarith [pow_nonneg hsq_pos.le 3]
    have hlhs_lb :
        0.0099 ≤ 1 - 2 * (0.879 : ℝ) ^ 2 + U * ((0.879 : ℝ) ^ 3 * X + (1 - (0.879 : ℝ) ^ 2) * -Real.sin X) := by
      have hterm : 0.34845 ≤ (0.879 : ℝ) ^ 3 * X + (1 - (0.879 : ℝ) ^ 2) * -Real.sin X := by
        nlinarith [hXb.1, hsinX_hi]
      nlinarith [hU.1, hU.2]
    have hnum : (0.0741 : ℝ) * (0.4769 : ℝ) ^ 3 < 0.0099 := by norm_num
    linarith
  obtain ⟨x₀, hx₀_icc, hx₀_eq⟩ :=
    intermediate_value_Icc (by norm_num : (0.875 : ℝ) ≤ 0.879) hcont ⟨hlo.le, hhi.le⟩
  have hx₀_ioo : x₀ ∈ Ioo (0.875 : ℝ) 0.879 := by
    refine ⟨lt_of_le_of_ne hx₀_icc.1 ?_, lt_of_le_of_ne hx₀_icc.2 ?_⟩
    · rintro rfl; linarith
    · rintro rfl; linarith
  refine ⟨x₀, ⟨hx₀_ioo, hx₀_eq⟩, ?_⟩
  intro y ⟨hy_ioo, hy_eq⟩
  exact hmono.injOn (Ioo_subset_Icc_self hy_ioo) hx₀_icc (hy_eq.trans hx₀_eq.symm)

/-! ## 5. 通用有界性、局部 Lipschitz、Picard-Lindelöf 局部存在性与 Grönwall 唯一性 -/

/-- 在任意满足 `x ∈ [0, 1]`、`U ∈ [0, 2]` 且 `odeDen U g x ≤ -δ < 0` 的点处，
    给出 `‖odeR U g x‖ ≤ 5 / δ` 与 `|odeDRx U g x| ≤ 202 / δ²` 的显式一致上界。 -/
theorem odeR_and_deriv_bounds {U g x δ : ℝ}
    (hU0 : 0 ≤ U) (hU2 : U ≤ 2)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hδ : 0 < δ) (hden : odeDen U g x ≤ -δ) :
    ‖odeR U g x‖ ≤ 5 / δ ∧ |odeDRx U g x| ≤ 202 / δ ^ 2 := by
  have hcos : |Real.cos g| ≤ 1 := Real.abs_cos_le_one g
  have hsin : |Real.sin g| ≤ 1 := Real.abs_sin_le_one g
  have h1x_nn : 0 ≤ 1 - x ^ 2 := by nlinarith
  have h1x_le : 1 - x ^ 2 ≤ 1 := by nlinarith
  have habs_N : |odeNum U g x| ≤ 5 := by
    unfold odeNum
    have hlin : |x * Real.cos g + Real.sin g| ≤ 2 := by
      calc |x * Real.cos g + Real.sin g|
          ≤ |x * Real.cos g| + |Real.sin g| := abs_add_le _ _
        _ = x * |Real.cos g| + |Real.sin g| := by rw [abs_mul, abs_of_nonneg hx0]
        _ ≤ 1 * 1 + 1 := by nlinarith [abs_nonneg (Real.cos g)]
        _ = 2 := by norm_num
    have hfac : |1 - U * (x * Real.cos g + Real.sin g)| ≤ 5 := by
      calc |1 - U * (x * Real.cos g + Real.sin g)|
          ≤ |1| + |U * (x * Real.cos g + Real.sin g)| := abs_sub _ _
        _ = 1 + U * |x * Real.cos g + Real.sin g| := by rw [abs_one, abs_mul, abs_of_nonneg hU0]
        _ ≤ 1 + 2 * 2 := by nlinarith [abs_nonneg (x * Real.cos g + Real.sin g)]
        _ = 5 := by norm_num
    rw [abs_mul, abs_of_nonneg h1x_nn]
    nlinarith [abs_nonneg (1 - U * (x * Real.cos g + Real.sin g))]
  have habs_D_lo : δ ≤ |odeDen U g x| := by
    rw [abs_of_neg (by linarith)]
    linarith
  have habs_D_hi : |odeDen U g x| ≤ 11 := by
    unfold odeDen
    have h1 : |1 + 2 * x ^ 2| ≤ 3 := by
      rw [abs_of_nonneg (by nlinarith)]
      nlinarith
    have h2 : |3 * x * Real.cos g + (1 - x ^ 2) * Real.sin g| ≤ 4 := by
      calc |3 * x * Real.cos g + (1 - x ^ 2) * Real.sin g|
          ≤ |3 * x * Real.cos g| + |(1 - x ^ 2) * Real.sin g| := abs_add_le _ _
        _ = (3 * x) * |Real.cos g| + (1 - x ^ 2) * |Real.sin g| := by
            simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
              abs_of_nonneg hx0, abs_of_nonneg h1x_nn]
        _ ≤ 3 * 1 + 1 * 1 := by nlinarith [abs_nonneg (Real.cos g), abs_nonneg (Real.sin g)]
        _ = 4 := by norm_num
    calc |1 + 2 * x ^ 2 - U * (3 * x * Real.cos g + (1 - x ^ 2) * Real.sin g)|
        ≤ |1 + 2 * x ^ 2| + |U * (3 * x * Real.cos g + (1 - x ^ 2) * Real.sin g)| := abs_sub _ _
      _ = |1 + 2 * x ^ 2| + U * |3 * x * Real.cos g + (1 - x ^ 2) * Real.sin g| := by
          rw [abs_mul, abs_of_nonneg hU0]
      _ ≤ 3 + 2 * 4 := by nlinarith [abs_nonneg (3 * x * Real.cos g + (1 - x ^ 2) * Real.sin g)]
      _ = 11 := by norm_num
  have habs_Nx : |odeNumDx U g x| ≤ 12 := by
    unfold odeNumDx
    have hlin : |1 - U * (x * Real.cos g + Real.sin g)| ≤ 5 := by
      have h0 : |x * Real.cos g + Real.sin g| ≤ 2 := by
        calc |x * Real.cos g + Real.sin g|
            ≤ |x * Real.cos g| + |Real.sin g| := abs_add_le _ _
          _ = x * |Real.cos g| + |Real.sin g| := by rw [abs_mul, abs_of_nonneg hx0]
          _ ≤ 2 := by nlinarith [abs_nonneg (Real.cos g)]
      calc |1 - U * (x * Real.cos g + Real.sin g)|
          ≤ |1| + U * |x * Real.cos g + Real.sin g| := by
            simpa [abs_mul, abs_of_nonneg hU0] using abs_sub (1 : ℝ) (U * (x * Real.cos g + Real.sin g))
        _ ≤ 5 := by rw [abs_one]; nlinarith [abs_nonneg (x * Real.cos g + Real.sin g)]
    calc |-2 * x * (1 - U * (x * Real.cos g + Real.sin g)) - (1 - x ^ 2) * (U * Real.cos g)|
        ≤ |-2 * x * (1 - U * (x * Real.cos g + Real.sin g))| + |(1 - x ^ 2) * (U * Real.cos g)| :=
          abs_sub _ _
      _ = (2 * x) * |1 - U * (x * Real.cos g + Real.sin g)| + (1 - x ^ 2) * (U * |Real.cos g|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            abs_of_nonneg hx0, abs_of_nonneg h1x_nn, abs_of_nonneg hU0]
      _ ≤ 2 * 5 + 1 * (2 * 1) := by
          have hA : U * |Real.cos g| ≤ 2 := by nlinarith [abs_nonneg (Real.cos g)]
          have hA0 : 0 ≤ U * |Real.cos g| := mul_nonneg hU0 (abs_nonneg _)
          nlinarith [abs_nonneg (1 - U * (x * Real.cos g + Real.sin g))]
      _ = 12 := by norm_num
  have habs_Dx : |odeDenDx U g x| ≤ 14 := by
    unfold odeDenDx
    have h2 : |3 * Real.cos g - 2 * x * Real.sin g| ≤ 5 := by
      calc |3 * Real.cos g - 2 * x * Real.sin g|
          ≤ |3 * Real.cos g| + |2 * x * Real.sin g| := abs_sub _ _
        _ = 3 * |Real.cos g| + (2 * x) * |Real.sin g| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
              abs_of_nonneg (by linarith : 0 ≤ 2 * x)]
        _ ≤ 3 * 1 + 2 * 1 := by nlinarith [abs_nonneg (Real.cos g), abs_nonneg (Real.sin g)]
        _ = 5 := by norm_num
    calc |4 * x - U * (3 * Real.cos g - 2 * x * Real.sin g)|
        ≤ |4 * x| + |U * (3 * Real.cos g - 2 * x * Real.sin g)| := abs_sub _ _
      _ = 4 * x + U * |3 * Real.cos g - 2 * x * Real.sin g| := by
          rw [abs_of_nonneg (by linarith), abs_mul, abs_of_nonneg hU0]
      _ ≤ 4 + 2 * 5 := by nlinarith [abs_nonneg (3 * Real.cos g - 2 * x * Real.sin g)]
      _ = 14 := by norm_num
  constructor
  · rw [Real.norm_eq_abs, odeR, abs_div]
    calc |odeNum U g x| / |odeDen U g x|
        ≤ 5 / |odeDen U g x| := div_le_div_of_nonneg_right habs_N (by linarith)
      _ ≤ 5 / δ := div_le_div_of_nonneg_left (by norm_num) hδ habs_D_lo
  · unfold odeDRx
    rw [abs_div, abs_pow]
    have hnum_le : |odeNumDx U g x * odeDen U g x - odeNum U g x * odeDenDx U g x| ≤ 202 := by
      calc |odeNumDx U g x * odeDen U g x - odeNum U g x * odeDenDx U g x|
          ≤ |odeNumDx U g x * odeDen U g x| + |odeNum U g x * odeDenDx U g x| := abs_sub _ _
        _ = |odeNumDx U g x| * |odeDen U g x| + |odeNum U g x| * |odeDenDx U g x| := by
            rw [abs_mul, abs_mul]
        _ ≤ 12 * 11 + 5 * 14 := by
            nlinarith [abs_nonneg (odeNumDx U g x), abs_nonneg (odeDen U g x),
              abs_nonneg (odeNum U g x), abs_nonneg (odeDenDx U g x)]
        _ = 202 := by norm_num
    have hsq_lo : δ ^ 2 ≤ |odeDen U g x| ^ 2 := by nlinarith
    calc |odeNumDx U g x * odeDen U g x - odeNum U g x * odeDenDx U g x| / |odeDen U g x| ^ 2
        ≤ 202 / |odeDen U g x| ^ 2 := div_le_div_of_nonneg_right hnum_le (sq_nonneg _)
      _ ≤ 202 / δ ^ 2 := div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hδ) hsq_lo

/-- 在任意满足 `Icc xLo xHi ⊆ [0, 1]` 且 `odeDen U g x ≤ -δ < 0` 的闭区间上，
    `odeR U g` 以显式常数 `K = 202 / δ²` 满足 `LipschitzOnWith K (odeR U g) (Icc xLo xHi)`。 -/
theorem odeR_lipschitzOnWith_Icc {U g xLo xHi δ : ℝ}
    (hU0 : 0 ≤ U) (hU2 : U ≤ 2)
    (hxLo0 : 0 ≤ xLo) (hxHi1 : xHi ≤ 1)
    (hδ : 0 < δ)
    (hden : ∀ x ∈ Icc xLo xHi, odeDen U g x ≤ -δ) :
    LipschitzOnWith ⟨202 / δ ^ 2, by positivity⟩ (odeR U g) (Icc xLo xHi) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Real.dist_eq, Real.dist_eq]
  change |odeR U g x - odeR U g y| ≤ (202 / δ ^ 2) * |x - y|
  rcases eq_or_ne x y with rfl | hne
  · simp
  · wlog hlt : x < y generalizing x y
    · have hgt : y < x := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      simpa [abs_sub_comm] using this y hy x hx hne.symm hgt
    have hsub : Icc x y ⊆ Icc xLo xHi := fun z hz => ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩
    have hdiff : ∀ z ∈ Icc x y, HasDerivAt (odeR U g) (odeDRx U g z) z := fun z hz =>
      hasDerivAt_odeR_x (by linarith [hden z (hsub hz)])
    have hcont : ContinuousOn (odeR U g) (Icc x y) :=
      fun z hz => (hdiff z hz).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (odeR U g) (odeDRx U g) hlt hcont
      (fun z hz => hdiff z (Ioo_subset_Icc_self hz))
    have hc_mem : c ∈ Icc xLo xHi := hsub (Ioo_subset_Icc_self hc)
    have hbd := (odeR_and_deriv_bounds hU0 hU2 (hxLo0.trans hc_mem.1) (hc_mem.2.trans hxHi1) hδ (hden c hc_mem)).2
    have hyx : 0 < y - x := sub_pos.mpr hlt
    have heq : odeR U g y - odeR U g x = odeDRx U g c * (y - x) := by
      rw [hslope, div_mul_cancel₀ _ hyx.ne']
    rw [abs_sub_comm, heq, abs_mul, abs_of_pos hyx, abs_sub_comm x y, abs_of_pos hyx]
    exact mul_le_mul_of_nonneg_right hbd hyx.le

/-- 在分母非零的区间上，`g ↦ odeR U g x` 连续。 -/
theorem odeR_continuousOn_g {U x : ℝ} {s : Set ℝ} (hden : ∀ g ∈ s, odeDen U g x ≠ 0) :
    ContinuousOn (fun g => odeR U g x) s := by
  have hnum : ContinuousOn (fun g => odeNum U g x) s := by
    unfold odeNum
    fun_prop
  have hdenC : ContinuousOn (fun g => odeDen U g x) s := by
    unfold odeDen
    fun_prop
  exact hnum.div hdenC hden

/-- 在 `Icc tmin tmax × closedBall x₀ a ⊆ ℝ × [0, 1]` 上，若分母 `odeDen ≤ -δ < 0`、
    有界常数 `‖odeR‖ ≤ L` 且 `L * max (tmax - t₀) (t₀ - tmin) ≤ a`，则满足 Mathlib `IsPicardLindelof`，
    从而存在局部解且该解全程留在 `closedBall x₀ a = [x₀ - a, x₀ + a]` 内。 -/
theorem odeR_local_exists {U tmin tmax t₀ x₀ δ : ℝ} {a L : ℝ≥0}
    (hU0 : 0 ≤ U) (hU2 : U ≤ 2)
    (ht₀ : t₀ ∈ Icc tmin tmax)
    (hxLo0 : 0 ≤ x₀ - (a : ℝ)) (hxHi1 : x₀ + (a : ℝ) ≤ 1)
    (hδ : 0 < δ)
    (hden : ∀ g ∈ Icc tmin tmax, ∀ x ∈ Icc (x₀ - (a : ℝ)) (x₀ + (a : ℝ)), odeDen U g x ≤ -δ)
    (hnorm : ∀ g ∈ Icc tmin tmax, ∀ x ∈ Icc (x₀ - (a : ℝ)) (x₀ + (a : ℝ)), ‖odeR U g x‖ ≤ (L : ℝ))
    (hmul : (L : ℝ) * max (tmax - t₀) (t₀ - tmin) ≤ (a : ℝ)) :
    ∃ α : ℝ → ℝ,
      α t₀ = x₀ ∧
      (∀ g ∈ Icc tmin tmax, α g ∈ Icc (x₀ - (a : ℝ)) (x₀ + (a : ℝ))) ∧
      (∀ g ∈ Icc tmin tmax, HasDerivWithinAt α (odeR U g (α g)) (Icc tmin tmax) g) ∧
      (∀ g ∈ Ioo tmin tmax, HasDerivAt α (odeR U g (α g)) g) := by
  let K : ℝ≥0 := ⟨202 / δ ^ 2, by positivity⟩
  have hPL : IsPicardLindelof (odeR U) ⟨t₀, ht₀⟩ x₀ a 0 L K := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro g hg
      rw [Real.closedBall_eq_Icc]
      exact odeR_lipschitzOnWith_Icc hU0 hU2 hxLo0 hxHi1 hδ (hden g hg)
    · intro x hx
      rw [Real.closedBall_eq_Icc] at hx
      exact odeR_continuousOn_g (fun g hg => by linarith [hden g hg x hx])
    · intro g hg x hx
      rw [Real.closedBall_eq_Icc] at hx
      exact hnorm g hg x hx
    · simpa using hmul
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hPL (mem_closedBall_self le_rfl)
  refine ⟨α.compProj, ?_, ?_, ?_, ?_⟩
  · rw [ODE.FunSpace.compProj_of_mem ht₀]
    rw [← hα, ODE.FunSpace.next_apply₀]
  · intro g _
    have hm := α.compProj_mem_closedBall hPL.mul_max_le (t := g)
    rwa [Real.closedBall_eq_Icc] at hm
  · intro g hg
    apply ODE.hasDerivWithinAt_picard_Icc ht₀ hPL.continuousOn_uncurry
      α.continuous_compProj.continuousOn (fun _ _ => α.compProj_mem_closedBall hPL.mul_max_le)
      x₀ hg |>.congr_of_mem _ hg
    intro t' ht'
    nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]
  · intro g hg
    have hd : HasDerivWithinAt α.compProj (odeR U g (α.compProj g)) (Icc tmin tmax) g := by
      apply ODE.hasDerivWithinAt_picard_Icc ht₀ hPL.continuousOn_uncurry
        α.continuous_compProj.continuousOn (fun _ _ => α.compProj_mem_closedBall hPL.mul_max_le)
        x₀ (Ioo_subset_Icc_self hg) |>.congr_of_mem _ (Ioo_subset_Icc_self hg)
      intro t' ht'
      nth_rw 1 [← hα]
      rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]
    exact hd.hasDerivAt (Icc_mem_nhds hg.1 hg.2)

/-- **斜带管上的全区间唯一性（Grönwall / `ODE_solution_unique_of_mem_Icc`）**：
    对任意 `U ∈ [1.59, 1.60]`、任意闭子区间 `[a, b] ⊆ [-0.75, -0.28]` 与锚点 `g₀ ∈ [a, b]`，
    若两解 `f₁, f₂` 在 `[a, b]` 上连续、在 `[a, b]` 内满足 `x' = odeR U g x`（闭区间内单侧/双向导数）、
    轨道全程落在 `admissibleSlice g` 内且 `f₁ g₀ = f₂ g₀`，则 `f₁ = f₂` 在整个 `[a, b]` 上恒等。 -/
theorem odeR_unique_on_admissibleTube {U a b g₀ : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hU : U ∈ Icc (1.59 : ℝ) 1.60)
    (hsub : Icc a b ⊆ Icc (-0.75 : ℝ) (-0.28))
    (hg₀ : g₀ ∈ Icc a b)
    (hf₁_cont : ContinuousOn f₁ (Icc a b))
    (hf₁_deriv : ∀ g ∈ Icc a b, HasDerivWithinAt f₁ (odeR U g (f₁ g)) (Icc a b) g)
    (hf₁_mem : ∀ g ∈ Icc a b, f₁ g ∈ admissibleSlice g)
    (hf₂_cont : ContinuousOn f₂ (Icc a b))
    (hf₂_deriv : ∀ g ∈ Icc a b, HasDerivWithinAt f₂ (odeR U g (f₂ g)) (Icc a b) g)
    (hf₂_mem : ∀ g ∈ Icc a b, f₂ g ∈ admissibleSlice g)
    (heq₀ : f₁ g₀ = f₂ g₀) :
    EqOn f₁ f₂ (Icc a b) := by
  let K : ℝ≥0 := ⟨202 / (0.08 : ℝ) ^ 2, by positivity⟩
  have hlip : ∀ g ∈ Icc a b, LipschitzOnWith K (odeR U g) (admissibleSlice g) := by
    intro g hg
    refine odeR_lipschitzOnWith_Icc (by linarith [hU.1]) (by linarith [hU.2])
      (le_max_of_le_left (by norm_num)) (by norm_num) (by norm_num : (0 : ℝ) < 0.08) ?_
    intro x hx
    exact odeDen_le_neg_on_admissibleTube hU (hsub hg) hx
  rw [← Icc_union_Icc_eq_Icc hg₀.1 hg₀.2]
  refine EqOn.union ?_ ?_
  · have hleft_sub : Icc a g₀ ⊆ Icc a b := Icc_subset_Icc_right hg₀.2
    refine ODE_solution_unique_of_mem_Icc_left (K := K)
      (fun g hg => hlip g (hleft_sub (Ioc_subset_Icc_self hg)))
      (hf₁_cont.mono hleft_sub)
      (fun g hg => by
        have hmem := hleft_sub (Ioc_subset_Icc_self hg)
        have hnhds : Icc a b ∈ 𝓝[Iic g] g := by
          rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
          refine ⟨Ioi a, Ioi_mem_nhds hg.1, ?_⟩
          intro y ⟨hy1, hy2⟩
          exact ⟨le_of_lt hy1, le_trans hy2 hmem.2⟩
        exact (hf₁_deriv g hmem).mono_of_mem_nhdsWithin hnhds)
      (fun g hg => hf₁_mem g (hleft_sub (Ioc_subset_Icc_self hg)))
      (hf₂_cont.mono hleft_sub)
      (fun g hg => by
        have hmem := hleft_sub (Ioc_subset_Icc_self hg)
        have hnhds : Icc a b ∈ 𝓝[Iic g] g := by
          rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
          refine ⟨Ioi a, Ioi_mem_nhds hg.1, ?_⟩
          intro y ⟨hy1, hy2⟩
          exact ⟨le_of_lt hy1, le_trans hy2 hmem.2⟩
        exact (hf₂_deriv g hmem).mono_of_mem_nhdsWithin hnhds)
      (fun g hg => hf₂_mem g (hleft_sub (Ioc_subset_Icc_self hg)))
      heq₀
  · have hright_sub : Icc g₀ b ⊆ Icc a b := Icc_subset_Icc_left hg₀.1
    refine ODE_solution_unique_of_mem_Icc_right (K := K)
      (fun g hg => hlip g (hright_sub (Ico_subset_Icc_self hg)))
      (hf₁_cont.mono hright_sub)
      (fun g hg => by
        have hmem := hright_sub (Ico_subset_Icc_self hg)
        have hnhds : Icc a b ∈ 𝓝[Ici g] g := by
          rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
          refine ⟨Iio b, Iio_mem_nhds hg.2, ?_⟩
          intro y ⟨hy1, hy2⟩
          exact ⟨le_trans hmem.1 hy2, le_of_lt hy1⟩
        exact (hf₁_deriv g hmem).mono_of_mem_nhdsWithin hnhds)
      (fun g hg => hf₁_mem g (hright_sub (Ico_subset_Icc_self hg)))
      (hf₂_cont.mono hright_sub)
      (fun g hg => by
        have hmem := hright_sub (Ico_subset_Icc_self hg)
        have hnhds : Icc a b ∈ 𝓝[Ici g] g := by
          rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
          refine ⟨Iio b, Iio_mem_nhds hg.2, ?_⟩
          intro y ⟨hy1, hy2⟩
          exact ⟨le_trans hmem.1 hy2, le_of_lt hy1⟩
        exact (hf₂_deriv g hmem).mono_of_mem_nhdsWithin hnhds)
      (fun g hg => hf₂_mem g (hright_sub (Ico_subset_Icc_self hg)))
      heq₀

/-- **中央初值处的显式局部存在唯一性定理（严格限于局部区间 `[-X - 0.002, -X + 0.002]`）**：
    对任意 `U ∈ [1.5934, 1.5936]`、Dottie 常数 `X ∈ (0, 1)`（`cos X = X`）及任意
    `x₀ ∈ (0.875, 0.879)`（特别是 `existsUnique_central_x0` 给出的唯一初值），
    在局部区间 `[-X - 0.002, -X + 0.002]` 上存在局部解 `α`，满足：
    - `α (-X) = x₀`；
    - 全程落在 `[0.869, 0.885] ⊂ admissibleSlice g` 内，且 `-1 < odeR U g (α g) < 0`；
    - 内点满足双向导数 `HasDerivAt α (odeR U g (α g)) g`；
    - 任何在同一局部闭区间上落入 `admissibleSlice` 且初值等于 `x₀` 的解必与 `α` 逐点相等。

    **严明边界**：此定理仅证明半径 `0.002` 的**局部存在唯一性**，绝不声称全区间 `[-X, G]` 的存在性。 -/
theorem odeR_local_existsUnique_at_central {U X x₀ : ℝ}
    (hU : U ∈ Icc (1.5934 : ℝ) 1.5936)
    (hX : X ∈ Ioo (0 : ℝ) 1) (hcosX : Real.cos X = X)
    (hx₀ : x₀ ∈ Ioo (0.875 : ℝ) 0.879) :
    ∃ α : ℝ → ℝ,
      α (-X) = x₀ ∧
      (∀ g ∈ Icc (-X - 0.002) (-X + 0.002),
        α g ∈ Icc (0.869 : ℝ) 0.885 ∧
        α g ∈ admissibleSlice g ∧
        -1 < odeR U g (α g) ∧ odeR U g (α g) < 0) ∧
      (∀ g ∈ Icc (-X - 0.002) (-X + 0.002),
        HasDerivWithinAt α (odeR U g (α g)) (Icc (-X - 0.002) (-X + 0.002)) g) ∧
      (∀ g ∈ Ioo (-X - 0.002) (-X + 0.002),
        HasDerivAt α (odeR U g (α g)) g) ∧
      (∀ β : ℝ → ℝ,
        ContinuousOn β (Icc (-X - 0.002) (-X + 0.002)) →
        (∀ g ∈ Icc (-X - 0.002) (-X + 0.002),
          HasDerivWithinAt β (odeR U g (β g)) (Icc (-X - 0.002) (-X + 0.002)) g) →
        (∀ g ∈ Icc (-X - 0.002) (-X + 0.002), β g ∈ admissibleSlice g) →
        β (-X) = x₀ →
        EqOn β α (Icc (-X - 0.002) (-X + 0.002))) := by
  have hXb : X ∈ Ioo (0.7390 : ℝ) 0.7395 := dottie_X_bounds hX hcosX
  have hU_box : U ∈ Icc (1.593 : ℝ) 1.594 := ⟨by linarith [hU.1], by linarith [hU.2]⟩
  have hU_tube : U ∈ Icc (1.59 : ℝ) 1.60 := ⟨by linarith [hU.1], by linarith [hU.2]⟩
  have hg_sub : Icc (-X - 0.002) (-X + 0.002) ⊆ Icc (-0.742 : ℝ) (-0.736) := fun g hg =>
    ⟨by linarith [hg.1, hXb.2], by linarith [hg.2, hXb.1]⟩
  have hx_sub : Icc (x₀ - 0.006) (x₀ + 0.006) ⊆ Icc (0.869 : ℝ) 0.885 := fun x hx =>
    ⟨by linarith [hx.1, hx₀.1], by linarith [hx.2, hx₀.2]⟩
  let a : ℝ≥0 := ⟨0.006, by norm_num⟩
  let L : ℝ≥0 := ⟨1, by norm_num⟩
  obtain ⟨α, hα0, hα_ball, hα_dwithin, hα_dat⟩ :=
    odeR_local_exists (U := U) (tmin := -X - 0.002) (tmax := -X + 0.002) (t₀ := -X) (x₀ := x₀)
      (δ := 0.25) (a := a) (L := L)
      (by linarith [hU.1]) (by linarith [hU.2])
      ⟨by norm_num, by norm_num⟩
      (by change 0 ≤ x₀ - 0.006; linarith [hx₀.1])
      (by change x₀ + 0.006 ≤ 1; linarith [hx₀.2])
      (by norm_num)
      (fun g hg x hx => (central_local_box_bounds hU_box (hg_sub hg) (hx_sub hx)).1)
      (fun g hg x hx => by
        have hb := central_local_box_bounds hU_box (hg_sub hg) (hx_sub hx)
        rw [Real.norm_eq_abs]
        change |odeR U g x| ≤ 1
        exact abs_le.mpr ⟨by linarith [hb.2.2.2.1], by linarith [hb.2.2.2.2]⟩)
      (by
        change (1 : ℝ) * max ((-X + 0.002) - (-X)) ((-X) - (-X - 0.002)) ≤ 0.006
        have h1 : (-X + 0.002) - (-X) = 0.002 := by ring
        have h2 : (-X) - (-X - 0.002) = 0.002 := by ring
        rw [h1, h2, max_self]; norm_num)
  have hα_props : ∀ g ∈ Icc (-X - 0.002) (-X + 0.002),
      α g ∈ Icc (0.869 : ℝ) 0.885 ∧
      α g ∈ admissibleSlice g ∧
      -1 < odeR U g (α g) ∧ odeR U g (α g) < 0 := by
    intro g hg
    have hbox : α g ∈ Icc (0.869 : ℝ) 0.885 := hx_sub (hα_ball g hg)
    have hgb := hg_sub hg
    have hslice : α g ∈ admissibleSlice g := by
      refine ⟨max_le (by linarith [hbox.1]) (by linarith [hbox.1, hgb.1]), by linarith [hbox.2]⟩
    have hb := central_local_box_bounds hU_box hgb hbox
    exact ⟨hbox, hslice, hb.2.2.2.1, hb.2.2.2.2⟩
  refine ⟨α, hα0, hα_props, hα_dwithin, hα_dat, ?_⟩
  intro β hβ_cont hβ_deriv hβ_mem hβ0
  exact odeR_unique_on_admissibleTube hU_tube
    (fun g hg => ⟨by linarith [(hg_sub hg).1], by linarith [(hg_sub hg).2]⟩)
    ⟨by norm_num, by norm_num⟩
    hβ_cont hβ_deriv hβ_mem
    (fun g hg => (hα_dwithin g hg).continuousWithinAt)
    hα_dwithin
    (fun g hg => (hα_props g hg).2.1)
    (hβ0.trans hα0.symm)

/-! ## 6. 由给定 `x` 解积分构造 `r` 与 `O`，证出 `StripData`、唯一性与中央初值 -/

/-- 对数半径的负导数被积函数：`ρ(g) = (1 + x'(g)) / x(g)`。 -/
def rIntegrand (x x' : ℝ → ℝ) (g : ℝ) : ℝ :=
  (1 + x' g) / x g

/-- 由给定 `x, x'` 与锚点初值 `(g₀, r₀)` 积分构造的精确半径函数：
    `r(g) = r₀ * exp (- ∫_{g₀}^{g} (1 + x'(t)) / x(t) dt)`。 -/
def rFromX (g₀ r₀ : ℝ) (x x' : ℝ → ℝ) (g : ℝ) : ℝ :=
  r₀ * Real.exp (-(∫ t in g₀..g, rIntegrand x x' t))

/-- 圆心前进速率标量被积因子：`s_O(g) = r(g) * (1 + x'(g)) / (x(g) * √(1 - x(g)²))`。 -/
def centerCoeffFromX (g₀ r₀ : ℝ) (x x' : ℝ → ℝ) (g : ℝ) : ℝ :=
  rFromX g₀ r₀ x x' g * (1 + x' g) / (x g * Real.sqrt (1 - x g ^ 2))

/-- 由给定 `x, x'` 与锚点初值 `(g₀, r₀, O₀)` 积分构造的精确圆心轨迹：
    `O(g) = O₀ + (∫_{g₀}^{g} s_O(t) cos t dt, ∫_{g₀}^{g} s_O(t) sin t dt)`。 -/
def OFromX (g₀ r₀ : ℝ) (O₀ : P) (x x' : ℝ → ℝ) (g : ℝ) : P :=
  O₀ + linVec2
    (∫ t in g₀..g, centerCoeffFromX g₀ r₀ x x' t * Real.cos t)
    (∫ t in g₀..g, centerCoeffFromX g₀ r₀ x x' t * Real.sin t)

@[simp] theorem rFromX_self (g₀ r₀ : ℝ) (x x' : ℝ → ℝ) :
    rFromX g₀ r₀ x x' g₀ = r₀ := by
  simp [rFromX]

theorem rFromX_pos {g₀ r₀ : ℝ} (hr₀ : 0 < r₀) (x x' : ℝ → ℝ) (g : ℝ) :
    0 < rFromX g₀ r₀ x x' g :=
  mul_pos hr₀ (Real.exp_pos _)

@[simp] theorem OFromX_self (g₀ r₀ : ℝ) (O₀ : P) (x x' : ℝ → ℝ) :
    OFromX g₀ r₀ O₀ x x' g₀ = O₀ := by
  simp [OFromX, linVec2]

/-- 在开区间 `(lo', hi')` 上，`rFromX` 处处精确满足条带半径 ODE `r' = -r (1 + x') / x`。 -/
theorem hasDerivAt_rFromX {lo' hi' g₀ r₀ g : ℝ} {x x' : ℝ → ℝ}
    (hg₀ : g₀ ∈ Ioo lo' hi') (hg : g ∈ Ioo lo' hi')
    (hx_cont : ContinuousOn x (Ioo lo' hi'))
    (hxp_cont : ContinuousOn x' (Ioo lo' hi'))
    (hx_ne : ∀ t ∈ Ioo lo' hi', x t ≠ 0) :
    HasDerivAt (rFromX g₀ r₀ x x') (-(rFromX g₀ r₀ x x' g * (1 + x' g) / x g)) g := by
  have hρ_cont : ContinuousOn (rIntegrand x x') (Ioo lo' hi') :=
    (continuousOn_const.add hxp_cont).div hx_cont hx_ne
  have hint : IntervalIntegrable (rIntegrand x x') MeasureTheory.volume g₀ g :=
    (hρ_cont.mono (uIcc_subset_Ioo' hg₀ hg)).intervalIntegrable
  have hmeas :=
    hρ_cont.stronglyMeasurableAtFilter (μ := MeasureTheory.volume) isOpen_Ioo g hg
  have hcat : ContinuousAt (rIntegrand x x') g :=
    hρ_cont.continuousAt (isOpen_Ioo.mem_nhds hg)
  have hd_int : HasDerivAt (fun u => ∫ t in g₀..u, rIntegrand x x' t) (rIntegrand x x' g) g :=
    intervalIntegral.integral_hasDerivAt_right hint hmeas hcat
  have hd_neg : HasDerivAt (fun u => -(∫ t in g₀..u, rIntegrand x x' t)) (-rIntegrand x x' g) g :=
    hd_int.neg
  have hd_exp : HasDerivAt (fun u => r₀ * Real.exp (-(∫ t in g₀..u, rIntegrand x x' t)))
      (r₀ * (Real.exp (-(∫ t in g₀..g, rIntegrand x x' t)) * (-rIntegrand x x' g))) g :=
    hd_neg.exp.const_mul r₀
  have hval :
      r₀ * (Real.exp (-(∫ t in g₀..g, rIntegrand x x' t)) * (-rIntegrand x x' g)) =
      -(rFromX g₀ r₀ x x' g * (1 + x' g) / x g) := by
    unfold rFromX rIntegrand
    ring
  rw [hval] at hd_exp
  exact hd_exp

/-- 半径 ODE 唯一性（积分因子法）：任何在 `[lo, hi]` 上满足初值 `r g₀ = r₀`
    与半径 ODE `r' = -r (1 + x') / x` 的函数必逐点等于 `rFromX g₀ r₀ x x'`。 -/
theorem rFromX_unique {lo' hi' lo hi g₀ r₀ : ℝ} {x x' r : ℝ → ℝ}
    (hsub : Icc lo hi ⊆ Ioo lo' hi')
    (hg₀ : g₀ ∈ Icc lo hi)
    (hx_cont : ContinuousOn x (Ioo lo' hi'))
    (hxp_cont : ContinuousOn x' (Ioo lo' hi'))
    (hx_ne : ∀ t ∈ Ioo lo' hi', x t ≠ 0)
    (hr_init : r g₀ = r₀)
    (hr_deriv : ∀ g ∈ Icc lo hi, HasDerivAt r (-(r g * (1 + x' g) / x g)) g) :
    EqOn r (rFromX g₀ r₀ x x') (Icc lo hi) := by
  have hρ_cont : ContinuousOn (rIntegrand x x') (Ioo lo' hi') :=
    (continuousOn_const.add hxp_cont).div hx_cont hx_ne
  let E : ℝ → ℝ := fun g => Real.exp (∫ t in g₀..g, rIntegrand x x' t)
  let q : ℝ → ℝ := fun g => r g * E g
  have hq_deriv : ∀ g ∈ Icc lo hi, HasDerivAt q 0 g := by
    intro g hg
    have hg' := hsub hg
    have hint : IntervalIntegrable (rIntegrand x x') MeasureTheory.volume g₀ g :=
      (hρ_cont.mono (uIcc_subset_Ioo' (hsub hg₀) hg')).intervalIntegrable
    have hmeas :=
      hρ_cont.stronglyMeasurableAtFilter (μ := MeasureTheory.volume) isOpen_Ioo g hg'
    have hcat : ContinuousAt (rIntegrand x x') g :=
      hρ_cont.continuousAt (isOpen_Ioo.mem_nhds hg')
    have hd_E : HasDerivAt E (E g * rIntegrand x x' g) g :=
      (intervalIntegral.integral_hasDerivAt_right hint hmeas hcat).exp
    have hmul := (hr_deriv g hg).mul hd_E
    convert hmul using 1
    unfold rIntegrand
    ring
  have hcont : ContinuousOn q (Icc lo hi) :=
    fun g hg => (hq_deriv g hg).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ q (interior (Icc lo hi)) := by
    rw [interior_Icc]
    exact fun g hg => (hq_deriv g (Ioo_subset_Icc_self hg)).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn q (Icc lo hi) :=
    monotoneOn_of_deriv_nonneg (convex_Icc lo hi) hcont hdiff (by
      rw [interior_Icc]; intro g hg; rw [(hq_deriv g (Ioo_subset_Icc_self hg)).deriv])
  have hanti : AntitoneOn q (Icc lo hi) :=
    antitoneOn_of_deriv_nonpos (convex_Icc lo hi) hcont hdiff (by
      rw [interior_Icc]; intro g hg; rw [(hq_deriv g (Ioo_subset_Icc_self hg)).deriv])
  intro g hg
  have hqg : q g = q g₀ := by
    rcases le_total g₀ g with hle | hle
    · exact le_antisymm (hanti hg₀ hg hle) (hmono hg₀ hg hle)
    · exact le_antisymm (hmono hg hg₀ hle) (hanti hg hg₀ hle)
  have hq0 : q g₀ = r₀ := by simp [q, E, hr_init]
  have hmul_eq : r g * Real.exp (∫ t in g₀..g, rIntegrand x x' t) = r₀ := by
    simpa [q, E] using hqg.trans hq0
  have hcancel : (r g * Real.exp (∫ t in g₀..g, rIntegrand x x' t)) *
      Real.exp (-(∫ t in g₀..g, rIntegrand x x' t)) =
      r₀ * Real.exp (-(∫ t in g₀..g, rIntegrand x x' t)) :=
    congrArg (fun z => z * Real.exp (-(∫ t in g₀..g, rIntegrand x x' t))) hmul_eq
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hcancel
  exact hcancel

/-- 在开区间 `(lo', hi')` 上，`OFromX` 处处精确满足条带圆心 ODE
    `O'(g) = (r(g) * (1 + x'(g)) / (x(g) * √(1 - x(g)²))) • eVec g`。 -/
theorem hasDerivAt_OFromX {lo' hi' g₀ r₀ g : ℝ} {O₀ : P} {x x' : ℝ → ℝ}
    (hg₀ : g₀ ∈ Ioo lo' hi') (hg : g ∈ Ioo lo' hi')
    (hx_cont : ContinuousOn x (Ioo lo' hi'))
    (hxp_cont : ContinuousOn x' (Ioo lo' hi'))
    (hx_ne : ∀ t ∈ Ioo lo' hi', x t ≠ 0)
    (h1x_pos : ∀ t ∈ Ioo lo' hi', 0 < 1 - x t ^ 2) :
    HasDerivAt (OFromX g₀ r₀ O₀ x x')
      ((rFromX g₀ r₀ x x' g * (1 + x' g) / (x g * Real.sqrt (1 - x g ^ 2))) • eVec g) g := by
  have hr_cont : ContinuousOn (rFromX g₀ r₀ x x') (Ioo lo' hi') := fun t ht =>
    (hasDerivAt_rFromX hg₀ ht hx_cont hxp_cont hx_ne).continuousAt.continuousWithinAt
  have hsq_cont : ContinuousOn (fun t => Real.sqrt (1 - x t ^ 2)) (Ioo lo' hi') :=
    (continuousOn_const.sub (hx_cont.pow 2)).sqrt
  have hcoeff_cont : ContinuousOn (centerCoeffFromX g₀ r₀ x x') (Ioo lo' hi') := by
    unfold centerCoeffFromX
    refine (hr_cont.mul (continuousOn_const.add hxp_cont)).div (hx_cont.mul hsq_cont) ?_
    intro t ht
    exact mul_ne_zero (hx_ne t ht) (Real.sqrt_pos.mpr (h1x_pos t ht)).ne'
  have hc1 : ContinuousOn (fun t => centerCoeffFromX g₀ r₀ x x' t * Real.cos t) (Ioo lo' hi') :=
    hcoeff_cont.mul Real.continuous_cos.continuousOn
  have hc2 : ContinuousOn (fun t => centerCoeffFromX g₀ r₀ x x' t * Real.sin t) (Ioo lo' hi') :=
    hcoeff_cont.mul Real.continuous_sin.continuousOn
  have hint1 : IntervalIntegrable (fun t => centerCoeffFromX g₀ r₀ x x' t * Real.cos t)
      MeasureTheory.volume g₀ g :=
    (hc1.mono (uIcc_subset_Ioo' hg₀ hg)).intervalIntegrable
  have hint2 : IntervalIntegrable (fun t => centerCoeffFromX g₀ r₀ x x' t * Real.sin t)
      MeasureTheory.volume g₀ g :=
    (hc2.mono (uIcc_subset_Ioo' hg₀ hg)).intervalIntegrable
  have hd1 := intervalIntegral.integral_hasDerivAt_right hint1
    (hc1.stronglyMeasurableAtFilter (μ := MeasureTheory.volume) isOpen_Ioo g hg)
    (hc1.continuousAt (isOpen_Ioo.mem_nhds hg))
  have hd2 := intervalIntegral.integral_hasDerivAt_right hint2
    (hc2.stronglyMeasurableAtFilter (μ := MeasureTheory.volume) isOpen_Ioo g hg)
    (hc2.continuousAt (isOpen_Ioo.mem_nhds hg))
  have hvec : HasDerivAt (OFromX g₀ r₀ O₀ x x')
      ((centerCoeffFromX g₀ r₀ x x' g * Real.cos g) • e0 +
        (centerCoeffFromX g₀ r₀ x x' g * Real.sin g) • e1) g := by
    have hlin : HasDerivAt
        (fun u => (∫ t in g₀..u, centerCoeffFromX g₀ r₀ x x' t * Real.cos t) • e0 +
                  (∫ t in g₀..u, centerCoeffFromX g₀ r₀ x x' t * Real.sin t) • e1)
        ((centerCoeffFromX g₀ r₀ x x' g * Real.cos g) • e0 +
          (centerCoeffFromX g₀ r₀ x x' g * Real.sin g) • e1) g :=
      (hd1.smul_const e0).add (hd2.smul_const e1)
    exact hlin.const_add O₀
  have hder_eq :
      (centerCoeffFromX g₀ r₀ x x' g * Real.cos g) • e0 +
        (centerCoeffFromX g₀ r₀ x x' g * Real.sin g) • e1 =
      (rFromX g₀ r₀ x x' g * (1 + x' g) / (x g * Real.sqrt (1 - x g ^ 2))) • eVec g := by
    unfold centerCoeffFromX eVec linVec2
    rw [smul_add, smul_smul, smul_smul]
  rw [hder_eq] at hvec
  exact hvec

/-- 圆心 ODE 唯一性：任何在 `[lo, hi]` 上满足初值 `O g₀ = O₀` 与相同圆心导数的 `O : ℝ → P`
    必逐点等于 `OFromX g₀ r₀ O₀ x x'`。 -/
theorem OFromX_unique {lo' hi' lo hi g₀ r₀ : ℝ} {O₀ : P} {x x' : ℝ → ℝ} {O : ℝ → P}
    (hsub : Icc lo hi ⊆ Ioo lo' hi')
    (hg₀ : g₀ ∈ Icc lo hi)
    (hx_cont : ContinuousOn x (Ioo lo' hi'))
    (hxp_cont : ContinuousOn x' (Ioo lo' hi'))
    (hx_ne : ∀ t ∈ Ioo lo' hi', x t ≠ 0)
    (h1x_pos : ∀ t ∈ Ioo lo' hi', 0 < 1 - x t ^ 2)
    (hO_init : O g₀ = O₀)
    (hO_deriv : ∀ g ∈ Icc lo hi,
      HasDerivAt O ((rFromX g₀ r₀ x x' g * (1 + x' g) / (x g * Real.sqrt (1 - x g ^ 2))) • eVec g) g) :
    EqOn O (OFromX g₀ r₀ O₀ x x') (Icc lo hi) := by
  intro g hg
  apply PiLp.ext
  intro i
  let f : ℝ → ℝ := fun t => (O t - OFromX g₀ r₀ O₀ x x' t) i
  have hf_deriv : ∀ t ∈ Icc lo hi, HasDerivAt f 0 t := by
    intro t ht
    have hd_sub := (hO_deriv t ht).sub
      (hasDerivAt_OFromX (r₀ := r₀) (O₀ := O₀) (hsub hg₀) (hsub ht) hx_cont hxp_cont hx_ne h1x_pos)
    have hzero :
        (rFromX g₀ r₀ x x' t * (1 + x' t) / (x t * Real.sqrt (1 - x t ^ 2))) • eVec t -
        (rFromX g₀ r₀ x x' t * (1 + x' t) / (x t * Real.sqrt (1 - x t ^ 2))) • eVec t = 0 :=
      sub_self _
    rw [hzero] at hd_sub
    have hinner := hd_sub.inner ℝ (hasDerivAt_const t (if i = 0 then e0 else e1))
    have hproj_eq : (fun u => ⟪(O - OFromX g₀ r₀ O₀ x x') u, if i = 0 then e0 else e1⟫) = f := by
      funext u
      dsimp [f]
      rw [dot2]
      fin_cases i <;> simp [e0, e1]
    rw [hproj_eq] at hinner
    simpa [inner_zero_left, inner_zero_right] using hinner
  have hcont : ContinuousOn f (Icc lo hi) :=
    fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Icc lo hi)) := by
    rw [interior_Icc]
    exact fun t ht => (hf_deriv t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn f (Icc lo hi) :=
    monotoneOn_of_deriv_nonneg (convex_Icc lo hi) hcont hdiff (by
      rw [interior_Icc]; intro t ht; rw [(hf_deriv t (Ioo_subset_Icc_self ht)).deriv])
  have hanti : AntitoneOn f (Icc lo hi) :=
    antitoneOn_of_deriv_nonpos (convex_Icc lo hi) hcont hdiff (by
      rw [interior_Icc]; intro t ht; rw [(hf_deriv t (Ioo_subset_Icc_self ht)).deriv])
  have hfg : f g = f g₀ := by
    rcases le_total g₀ g with hle | hle
    · exact le_antisymm (hanti hg₀ hg hle) (hmono hg₀ hg hle)
    · exact le_antisymm (hmono hg hg₀ hle) (hanti hg hg₀ hle)
  have hf0 : f g₀ = 0 := by simp [f, hO_init, OFromX_self]
  have hsub0 : O g i - OFromX g₀ r₀ O₀ x x' g i = 0 := by
    simpa [f] using hfg.trans hf0
  linarith

/-- 联合唯一性：对任何满足相同 `x` 解与锚点初值 `(r g₀, O g₀)` 的 `StripData`，
    其半径 `S.r` 与圆心 `S.O` 在 `[S.lo, S.hi]` 上必逐点等于积分构造 `rFromX` 与 `OFromX`。 -/
theorem StripData.eq_rFromX_OFromX (S : StripData) {lo' hi' g₀ : ℝ}
    (hsub : Icc S.lo S.hi ⊆ Ioo lo' hi')
    (hg₀ : g₀ ∈ Icc S.lo S.hi)
    (hx_cont : ContinuousOn S.x (Ioo lo' hi'))
    (hxp_cont : ContinuousOn S.x' (Ioo lo' hi'))
    (hx_ne : ∀ t ∈ Ioo lo' hi', S.x t ≠ 0)
    (h1x_pos : ∀ t ∈ Ioo lo' hi', 0 < 1 - S.x t ^ 2) :
    EqOn S.r (rFromX g₀ (S.r g₀) S.x S.x') (Icc S.lo S.hi) ∧
    EqOn S.O (OFromX g₀ (S.r g₀) (S.O g₀) S.x S.x') (Icc S.lo S.hi) := by
  have hr_eq : EqOn S.r (rFromX g₀ (S.r g₀) S.x S.x') (Icc S.lo S.hi) :=
    rFromX_unique hsub hg₀ hx_cont hxp_cont hx_ne rfl S.hd_r
  have hO_eq : EqOn S.O (OFromX g₀ (S.r g₀) (S.O g₀) S.x S.x') (Icc S.lo S.hi) := by
    refine OFromX_unique hsub hg₀ hx_cont hxp_cont hx_ne h1x_pos rfl ?_
    intro g hg
    simpa [hr_eq hg] using S.hd_O g hg
  exact ⟨hr_eq, hO_eq⟩

/-- **核心构造 1（由任意光滑 `x` 解构造完整 `StripData`）**：
    给定略宽开区间 `(lo', hi') ⊇ [lo, hi]` 上的函数 `x, x'`、初值 `(g₀, r₀, O₀)`，
    通过积分 `rFromX` 与 `OFromX` 直接产出满足全部 8 条公理的 `StripData`。 -/
def mkStripDataOfX
    {lo' hi' lo hi g₀ r₀ : ℝ} {O₀ : P} {x x' : ℝ → ℝ}
    (hsub : Icc lo hi ⊆ Ioo lo' hi')
    (hg₀ : g₀ ∈ Ioo lo' hi')
    (hwidth : hi - lo < 0.46)
    (hr₀ : 0 < r₀)
    (hx_lo : ∀ g ∈ Ioo lo' hi', 0.55 < x g)
    (hx_hi : ∀ g ∈ Ioo lo' hi', x g < 0.89)
    (hxp_pos : ∀ g ∈ Icc lo hi, 0 < 1 + x' g)
    (hd_x : ∀ g ∈ Ioo lo' hi', HasDerivAt x (x' g) g)
    (hxp_cont : ContinuousOn x' (Ioo lo' hi')) : StripData where
  lo := lo
  hi := hi
  O := OFromX g₀ r₀ O₀ x x'
  r := rFromX g₀ r₀ x x'
  x := x
  x' := x'
  width_lt := hwidth
  hx_lo := fun g hg => hx_lo g (hsub hg)
  hx_hi := fun g hg => hx_hi g (hsub hg)
  hr_pos := fun g _ => rFromX_pos hr₀ x x' g
  hxp_pos := hxp_pos
  hd_x := fun g hg => hd_x g (hsub hg)
  hd_r := fun g hg =>
    hasDerivAt_rFromX hg₀ (hsub hg)
      (fun t ht => (hd_x t ht).continuousAt.continuousWithinAt)
      hxp_cont
      (fun t ht => by linarith [hx_lo t ht])
  hd_O := fun g hg =>
    hasDerivAt_OFromX hg₀ (hsub hg)
      (fun t ht => (hd_x t ht).continuousAt.continuousWithinAt)
      hxp_cont
      (fun t ht => by linarith [hx_lo t ht])
      (fun t ht => by have h1 := hx_lo t ht; have h2 := hx_hi t ht; nlinarith)

/-- **核心构造 2（由原文实际 ODE 解 `x' = odeR U g (x g)` 构造 `StripData`）**：
    自动利用 `odeR` 在分母非零域的连续性消去 `ContinuousOn x'` 假设！ -/
def mkStripDataOfODE
    {U lo' hi' lo hi g₀ r₀ : ℝ} {O₀ : P} {x : ℝ → ℝ}
    (hsub : Icc lo hi ⊆ Ioo lo' hi')
    (hg₀ : g₀ ∈ Ioo lo' hi')
    (hwidth : hi - lo < 0.46)
    (hr₀ : 0 < r₀)
    (hx_lo : ∀ g ∈ Ioo lo' hi', 0.55 < x g)
    (hx_hi : ∀ g ∈ Ioo lo' hi', x g < 0.89)
    (hden_ne : ∀ g ∈ Ioo lo' hi', odeDen U g (x g) ≠ 0)
    (hxp_pos : ∀ g ∈ Icc lo hi, 0 < 1 + odeR U g (x g))
    (hd_x : ∀ g ∈ Ioo lo' hi', HasDerivAt x (odeR U g (x g)) g) : StripData :=
  mkStripDataOfX (O₀ := O₀) hsub hg₀ hwidth hr₀ hx_lo hx_hi hxp_pos hd_x (by
    have hx_cont : ContinuousOn x (Ioo lo' hi') :=
      fun g hg => (hd_x g hg).continuousAt.continuousWithinAt
    have hnum_cont : ContinuousOn (fun g => odeNum U g (x g)) (Ioo lo' hi') := by
      unfold odeNum
      exact (continuousOn_const.sub (hx_cont.pow 2)).mul
        (continuousOn_const.sub (continuousOn_const.mul
          ((hx_cont.mul Real.continuous_cos.continuousOn).add Real.continuous_sin.continuousOn)))
    have hden_cont : ContinuousOn (fun g => odeDen U g (x g)) (Ioo lo' hi') := by
      unfold odeDen
      exact (continuousOn_const.add (continuousOn_const.mul (hx_cont.pow 2))).sub
        (continuousOn_const.mul
          (((continuousOn_const.mul hx_cont).mul Real.continuous_cos.continuousOn).add
            ((continuousOn_const.sub (hx_cont.pow 2)).mul Real.continuous_sin.continuousOn)))
    exact hnum_cont.div hden_cont hden_ne)

/-- 中央初值半径 `r(-X) = X / x(-X)`。 -/
def centralR0 (X : ℝ) (x : ℝ → ℝ) : ℝ :=
  X / x (-X)

/-- 中央初值圆心 `O(-X) = (cos(π/2 - X) - r(-X) √(1 - x(-X)²)) • e(-X)`。 -/
def centralO0 (X : ℝ) (x : ℝ → ℝ) : P :=
  (Real.cos (Real.pi / 2 - X) - centralR0 X x * Real.sqrt (1 - (x (-X)) ^ 2)) • eVec (-X)

/-- **中央初值 `StripData` 构造（由给定 `x` 解）**。 -/
def mkCentralStripDataOfX
    {X lo' hi' lo hi : ℝ} {x x' : ℝ → ℝ}
    (hX_pos : 0 < X)
    (hsub : Icc lo hi ⊆ Ioo lo' hi')
    (hX_mem : -X ∈ Ioo lo' hi')
    (hwidth : hi - lo < 0.46)
    (hx_lo : ∀ g ∈ Ioo lo' hi', 0.55 < x g)
    (hx_hi : ∀ g ∈ Ioo lo' hi', x g < 0.89)
    (hxp_pos : ∀ g ∈ Icc lo hi, 0 < 1 + x' g)
    (hd_x : ∀ g ∈ Ioo lo' hi', HasDerivAt x (x' g) g)
    (hxp_cont : ContinuousOn x' (Ioo lo' hi')) : StripData :=
  mkStripDataOfX (g₀ := -X) (r₀ := centralR0 X x) (O₀ := centralO0 X x)
    hsub hX_mem hwidth
    (div_pos hX_pos (by linarith [hx_lo (-X) hX_mem]))
    hx_lo hx_hi hxp_pos hd_x hxp_cont

/-- **中央初值 `StripData` 构造（由原文实际 ODE 解 `x' = odeR U g (x g)`）**。 -/
def mkCentralStripDataOfODE
    {U X lo' hi' lo hi : ℝ} {x : ℝ → ℝ}
    (hX_pos : 0 < X)
    (hsub : Icc lo hi ⊆ Ioo lo' hi')
    (hX_mem : -X ∈ Ioo lo' hi')
    (hwidth : hi - lo < 0.46)
    (hx_lo : ∀ g ∈ Ioo lo' hi', 0.55 < x g)
    (hx_hi : ∀ g ∈ Ioo lo' hi', x g < 0.89)
    (hden_ne : ∀ g ∈ Ioo lo' hi', odeDen U g (x g) ≠ 0)
    (hxp_pos : ∀ g ∈ Icc lo hi, 0 < 1 + odeR U g (x g))
    (hd_x : ∀ g ∈ Ioo lo' hi', HasDerivAt x (odeR U g (x g)) g) : StripData :=
  mkStripDataOfODE (g₀ := -X) (r₀ := centralR0 X x) (O₀ := centralO0 X x)
    hsub hX_mem hwidth
    (div_pos hX_pos (by linarith [hx_lo (-X) hX_mem]))
    hx_lo hx_hi hden_ne hxp_pos hd_x

/-- 证明 `mkCentralStripDataOfX` 自动精确满足中央初值条件并对齐 `(Z, C)`！ -/
theorem mkCentralStripDataOfX_central_init
    {X lo' hi' lo hi : ℝ} {x x' : ℝ → ℝ}
    (hX_pos : 0 < X) (hcosX : Real.cos X = X)
    (hsub : Icc lo hi ⊆ Ioo lo' hi')
    (hX_in_Icc : -X ∈ Icc lo hi)
    (hwidth : hi - lo < 0.46)
    (hx_lo : ∀ g ∈ Ioo lo' hi', 0.55 < x g)
    (hx_hi : ∀ g ∈ Ioo lo' hi', x g < 0.89)
    (hxp_pos : ∀ g ∈ Icc lo hi, 0 < 1 + x' g)
    (hd_x : ∀ g ∈ Ioo lo' hi', HasDerivAt x (x' g) g)
    (hxp_cont : ContinuousOn x' (Ioo lo' hi')) :
    let S := mkCentralStripDataOfX hX_pos hsub (hsub hX_in_Icc) hwidth hx_lo hx_hi hxp_pos hd_x hxp_cont
    S.r (-X) = X / S.x (-X) ∧
    S.O (-X) = (Real.cos (Real.pi / 2 - X) - S.r (-X) * S.c (-X)) • eVec (-X) ∧
    S.rail 1 (-X) = centralC X ∧
    S.rail (-1) (-X) = centralZ ∧
    labelTop X (S.arcLen 1 (-X)) (-X) - labelBot (S.arcLen (-1) (-X)) (-X) =
      dist (S.rail 1 (-X)) (S.rail (-1) (-X)) := by
  let S := mkCentralStripDataOfX hX_pos hsub (hsub hX_in_Icc) hwidth hx_lo hx_hi hxp_pos hd_x hxp_cont
  have hr0 : S.r (-X) = X / S.x (-X) := by
    simp [S, mkCentralStripDataOfX, mkStripDataOfX, centralR0]
  have hO0 : S.O (-X) = (Real.cos (Real.pi / 2 - X) - S.r (-X) * S.c (-X)) • eVec (-X) := by
    simp [S, mkCentralStripDataOfX, mkStripDataOfX, centralO0, centralR0, StripData.c]
  have halign := S.central_init_align (u := S.arcLen 1 (-X)) (v := S.arcLen (-1) (-X))
    hX_in_Icc hcosX hX_pos.le hr0 hO0 (S.arcLen_self 1 (-X)) (S.arcLen_self (-1) (-X))
  exact ⟨hr0, hO0, halign.1, halign.2.1, halign.2.2.2.1⟩

/-- 证明 `mkCentralStripDataOfODE` 自动精确满足中央初值条件并对齐 `(Z, C)`！ -/
theorem mkCentralStripDataOfODE_central_init
    {U X lo' hi' lo hi : ℝ} {x : ℝ → ℝ}
    (hX_pos : 0 < X) (hcosX : Real.cos X = X)
    (hsub : Icc lo hi ⊆ Ioo lo' hi')
    (hX_in_Icc : -X ∈ Icc lo hi)
    (hwidth : hi - lo < 0.46)
    (hx_lo : ∀ g ∈ Ioo lo' hi', 0.55 < x g)
    (hx_hi : ∀ g ∈ Ioo lo' hi', x g < 0.89)
    (hden_ne : ∀ g ∈ Ioo lo' hi', odeDen U g (x g) ≠ 0)
    (hxp_pos : ∀ g ∈ Icc lo hi, 0 < 1 + odeR U g (x g))
    (hd_x : ∀ g ∈ Ioo lo' hi', HasDerivAt x (odeR U g (x g)) g) :
    let S := mkCentralStripDataOfODE hX_pos hsub (hsub hX_in_Icc) hwidth hx_lo hx_hi hden_ne hxp_pos hd_x
    S.r (-X) = X / S.x (-X) ∧
    S.O (-X) = (Real.cos (Real.pi / 2 - X) - S.r (-X) * S.c (-X)) • eVec (-X) ∧
    S.rail 1 (-X) = centralC X ∧
    S.rail (-1) (-X) = centralZ ∧
    labelTop X (S.arcLen 1 (-X)) (-X) - labelBot (S.arcLen (-1) (-X)) (-X) =
      dist (S.rail 1 (-X)) (S.rail (-1) (-X)) := by
  let S := mkCentralStripDataOfODE hX_pos hsub (hsub hX_in_Icc) hwidth hx_lo hx_hi hden_ne hxp_pos hd_x
  have hr0 : S.r (-X) = X / S.x (-X) := by
    simp [S, mkCentralStripDataOfODE, mkStripDataOfODE, mkStripDataOfX, centralR0]
  have hO0 : S.O (-X) = (Real.cos (Real.pi / 2 - X) - S.r (-X) * S.c (-X)) • eVec (-X) := by
    simp [S, mkCentralStripDataOfODE, mkStripDataOfODE, mkStripDataOfX, centralO0, centralR0, StripData.c]
  have halign := S.central_init_align (u := S.arcLen 1 (-X)) (v := S.arcLen (-1) (-X))
    hX_in_Icc hcosX hX_pos.le hr0 hO0 (S.arcLen_self 1 (-X)) (S.arcLen_self (-1) (-X))
  exact ⟨hr0, hO0, halign.1, halign.2.1, halign.2.2.2.1⟩

/-- **端到端对接 `StripGateBridge`（全区间 `[-X, G]`，以给定全区间 ODE 解 `x` 为输入）**：
    只要给定覆盖略宽开区间 `(lo', hi') ⊃ [lo, hi] ⊃ [-X, G]` 的原文 ODE 解 `x`（满足基本范围），
    即自动产出 `S : StripData`、自动放电中央初值 `hr0`、`hO0` 与弧长标签 `u, v`，
    无缝得到中央初始门 `(Z, C)`、整段 `[-X, G]` 门恒等式、换向圆与出口门 `(T, W)`、
    首次复制相似映射 `S_glue` 及任意 `m : ℕ` 次迭代粘合全链条！ -/
theorem mkCentralStripDataOfODE_full_chain
    {U X G D α H lo' hi' lo hi : ℝ} {x : ℝ → ℝ}
    (hX_mem : X ∈ Ioo (0 : ℝ) 1) (hcosX : Real.cos X = X)
    (hsub : Icc lo hi ⊆ Ioo lo' hi')
    (hlo : lo < -X) (hhi : G < hi)
    (hwidth : hi - lo < 0.46)
    (hXH : -X ≤ H) (hHG : H ≤ G) (hH : H = -G - D + α)
    (hswitch : α + Real.sin α = D - Real.sin D)
    (hD0 : 0 < D) (hDpi : D < Real.pi) (hα_mem : α ∈ Ioo (0 : ℝ) D)
    (hx_lo : ∀ g ∈ Ioo lo' hi', 0.55 < x g)
    (hx_hi : ∀ g ∈ Ioo lo' hi', x g < 0.89)
    (hden_ne : ∀ g ∈ Ioo lo' hi', odeDen U g (x g) ≠ 0)
    (hxp_pos : ∀ g ∈ Icc lo hi, 0 < 1 + odeR U g (x g))
    (hd_x : ∀ g ∈ Ioo lo' hi', HasDerivAt x (odeR U g (x g)) g) :
    let hX_in_Ioo : -X ∈ Ioo lo' hi' := hsub ⟨hlo.le, (hXH.trans hHG).trans hhi.le⟩
    let S := mkCentralStripDataOfODE hX_mem.1 hsub hX_in_Ioo hwidth hx_lo hx_hi hden_ne hxp_pos hd_x
    let u := S.arcLen 1 (-X)
    let v := S.arcLen (-1) (-X)
    let T := S.rail 1 G
    let B := S.rail (-1) G
    let r_star := switchRadius (S.r G) (S.x G) D
    let O_star := switchCenter T r_star G D
    let W := switchExit O_star r_star H α
    let hT := labelTop X u G
    let hB := labelBot v G
    let hW := switchExitLabel hB r_star D α
    let k := glueScale r_star α (S.r H) (S.x H)
    ∃ (hk : 0 < k),
      let S_glue := glueSimilar T (S.rail (-1) H) k hk
      let V := glueLabel hT (labelBot v H) k
      (S.rail 1 (-X) = centralC X ∧
       S.rail (-1) (-X) = centralZ ∧
       |labelTop X u (-X) - labelBot v (-X)| = dist (centralC X) centralZ) ∧
      (∀ g ∈ Icc (-X) G,
        labelTop X u g - labelBot v g = dist (S.rail 1 g) (S.rail (-1) g) ∧
        |labelTop X u g - labelBot v g| = dist (S.rail 1 g) (S.rail (-1) g)) ∧
      (O_star + r_star • eVec (G - D) = B ∧
       hW - hT = 2 * r_star * Real.sin α ∧
       |hW - hT| = dist W T) ∧
      (S_glue.f (S.rail (-1) H) = T ∧
       S_glue.f (S.rail 1 H) = W ∧
       V (labelBot v H) = hT ∧
       V (labelTop X u H) = hW) ∧
      (∀ m : ℕ,
        S_glue.f^[m + 1] (S.rail (-1) H) = S_glue.f^[m] T ∧
        S_glue.f^[m + 1] (S.rail 1 H) = S_glue.f^[m] W ∧
        V^[m + 1] (labelBot v H) = V^[m] hT ∧
        V^[m + 1] (labelTop X u H) = V^[m] hW ∧
        |V^[m] hW - V^[m] hT| = dist (S_glue.f^[m] W) (S_glue.f^[m] T) ∧
        ∀ g ∈ Icc (-X) G,
          |V^[m] (labelTop X u g) - V^[m] (labelBot v g)| =
            dist (S_glue.f^[m] (S.rail 1 g)) (S_glue.f^[m] (S.rail (-1) g))) := by
  have hX_in_Ioo : -X ∈ Ioo lo' hi' := hsub ⟨hlo.le, (hXH.trans hHG).trans hhi.le⟩
  let S := mkCentralStripDataOfODE hX_mem.1 hsub hX_in_Ioo hwidth hx_lo hx_hi hden_ne hxp_pos hd_x
  have hr0 : S.r (-X) = X / S.x (-X) := by
    simp [S, mkCentralStripDataOfODE, mkStripDataOfODE, mkStripDataOfX, centralR0]
  have hO0 : S.O (-X) = (Real.cos (Real.pi / 2 - X) - S.r (-X) * S.c (-X)) • eVec (-X) := by
    simp [S, mkCentralStripDataOfODE, mkStripDataOfODE, mkStripDataOfX, centralO0, centralR0, StripData.c]
  exact S.full_first_copy_glue_and_gate_chain_of_arcLen
    hlo hhi hcosX hX_mem.1.le hXH hHG hH hswitch
    (Real.sin_pos_of_pos_of_lt_pi hD0 hDpi)
    (Real.sin_pos_of_pos_of_lt_pi hα_mem.1 (hα_mem.2.trans hDpi))
    hr0 hO0

/-! ## 7. 无外部解假设的真实局部 `StripData` 实例与局部门恒等式（严明局部范围） -/

/-- **无外部 ODE 解假设的真实局部条带构造（仅限于局部区间 `[-X, -X + 0.001]`）**：
    对任意 `U ∈ [1.5934, 1.5936]`，完全在 Lean 内核内串联：
    1. `existsUnique_dottie_X` 给出唯一 Dottie 常数 `X ∈ (0.7390, 0.7392)`；
    2. `existsUnique_central_x0` 给出唯一中央初值 `x₀ ∈ (0.875, 0.879)`（满足 `odeK0 U (-X) x₀ = U sin X - 1`）；
    3. `odeR_local_existsUnique_at_central` 给出局部区间 `(-X - 0.002, -X + 0.002)` 上的唯一局部 ODE 解 `α`；
    4. `mkCentralStripDataOfODE` 积分构造半径 `r` 与圆心 `O`，产出覆盖 `[-X - 0.001, -X + 0.001]`
       的真实 `S : StripData` 实例，满足原文实际 ODE `x' = odeR U g (x g)`、中央初始门 `(Z, C)`
       及局部区间 `[-X, -X + 0.001]` 上的整段门标签差恒等式！

    **再次强调边界**：此处仅构造了中央初值附近的**局部**条带（宽 `0.002`），
    **并非**全区间 `[-X, G]`（宽 `≈ 0.4552`）上的全局存在性。 -/
theorem exists_local_central_stripData_of_ODE {U : ℝ}
    (hU : U ∈ Icc (1.5934 : ℝ) 1.5936) :
    ∃ (X x₀ : ℝ) (S : StripData),
      X ∈ Ioo (0.7390 : ℝ) 0.7395 ∧
      Real.cos X = X ∧
      x₀ ∈ Ioo (0.875 : ℝ) 0.879 ∧
      odeK0 U (-X) x₀ = U * Real.sin X - 1 ∧
      S.lo = -X - 0.001 ∧
      S.hi = -X + 0.001 ∧
      S.x (-X) = x₀ ∧
      (∀ g ∈ Icc S.lo S.hi, S.x' g = odeR U g (S.x g)) ∧
      S.r (-X) = X / S.x (-X) ∧
      S.O (-X) = (Real.cos (Real.pi / 2 - X) - S.r (-X) * S.c (-X)) • eVec (-X) ∧
      S.rail 1 (-X) = centralC X ∧
      S.rail (-1) (-X) = centralZ ∧
      (∀ g ∈ Icc (-X) (-X + 0.0005),
        labelTop X (S.arcLen 1 (-X)) g - labelBot (S.arcLen (-1) (-X)) g =
          dist (S.rail 1 g) (S.rail (-1) g) ∧
        |labelTop X (S.arcLen 1 (-X)) g - labelBot (S.arcLen (-1) (-X)) g| =
          dist (S.rail 1 g) (S.rail (-1) g)) := by
  obtain ⟨X, ⟨hX_ioo, hcosX⟩, _⟩ := existsUnique_dottie_X
  have hXb : X ∈ Ioo (0.7390 : ℝ) 0.7395 := dottie_X_bounds hX_ioo hcosX
  obtain ⟨x₀, ⟨hx₀_ioo, hx₀_eq⟩, _⟩ := existsUnique_central_x0 hU hX_ioo hcosX
  obtain ⟨α, hα0, hα_props, _, hα_dat, _⟩ :=
    odeR_local_existsUnique_at_central hU hX_ioo hcosX hx₀_ioo
  have hsub : Icc (-X - 0.001) (-X + 0.001) ⊆ Ioo (-X - 0.002) (-X + 0.002) := fun g hg =>
    ⟨by linarith [hg.1], by linarith [hg.2]⟩
  have hX_in : -X ∈ Ioo (-X - 0.002) (-X + 0.002) := ⟨by norm_num, by norm_num⟩
  have hU_box : U ∈ Icc (1.593 : ℝ) 1.594 := ⟨by linarith [hU.1], by linarith [hU.2]⟩
  have hden_ne : ∀ g ∈ Ioo (-X - 0.002) (-X + 0.002), odeDen U g (α g) ≠ 0 := by
    intro g hg
    have hg_icc : g ∈ Icc (-X - 0.002) (-X + 0.002) := Ioo_subset_Icc_self hg
    have hgb : g ∈ Icc (-0.742 : ℝ) (-0.736) := ⟨by linarith [hg.1, hXb.2], by linarith [hg.2, hXb.1]⟩
    have hxb : α g ∈ Icc (0.869 : ℝ) 0.885 := (hα_props g hg_icc).1
    linarith [(central_local_box_bounds hU_box hgb hxb).1]
  let S := mkCentralStripDataOfODE (U := U) (X := X)
    (lo' := -X - 0.002) (hi' := -X + 0.002) (lo := -X - 0.001) (hi := -X + 0.001) (x := α)
    hX_ioo.1 hsub hX_in (by ring_nf; norm_num)
    (fun g hg => by linarith [((hα_props g (Ioo_subset_Icc_self hg)).1).1])
    (fun g hg => by linarith [((hα_props g (Ioo_subset_Icc_self hg)).1).2])
    hden_ne
    (fun g hg => by linarith [(hα_props g (Ioo_subset_Icc_self (hsub hg))).2.2.1])
    hα_dat
  have hr0 : S.r (-X) = X / S.x (-X) := by
    simp [S, mkCentralStripDataOfODE, mkStripDataOfODE, mkStripDataOfX, centralR0]
  have hO0 : S.O (-X) = (Real.cos (Real.pi / 2 - X) - S.r (-X) * S.c (-X)) • eVec (-X) := by
    simp [S, mkCentralStripDataOfODE, mkStripDataOfODE, mkStripDataOfX, centralO0, centralR0, StripData.c]
  have hX_in_S : -X ∈ Icc S.lo S.hi := ⟨by change -X - 0.001 ≤ -X; linarith, by change -X ≤ -X + 0.001; linarith⟩
  have halign := S.central_init_align (u := S.arcLen 1 (-X)) (v := S.arcLen (-1) (-X))
    hX_in_S hcosX hX_ioo.1.le hr0 hO0 (S.arcLen_self 1 (-X)) (S.arcLen_self (-1) (-X))
  have hgate := S.gate_label_diff_identity_on_Icc
    (u := S.arcLen 1 (-X)) (v := S.arcLen (-1) (-X)) (X := X)
    (a := -X) (b := -X + 0.0005) (g₀ := -X)
    (fun g hg => ⟨by change -X - 0.001 ≤ g; linarith [hg.1], by change g ≤ -X + 0.001; linarith [hg.2]⟩)
    ⟨le_rfl, by norm_num⟩
    halign.2.2.1
    (fun g hg => S.hasDerivAt_arcLen hX_in_S
      ⟨by change -X - 0.001 < g; linarith [hg.1], by change g < -X + 0.001; linarith [hg.2]⟩)
    (fun g hg => S.hasDerivAt_arcLen hX_in_S
      ⟨by change -X - 0.001 < g; linarith [hg.1], by change g < -X + 0.001; linarith [hg.2]⟩)
  refine ⟨X, x₀, S, hXb, hcosX, hx₀_ioo, hx₀_eq, rfl, rfl, hα0, fun g _ => rfl, hr0, hO0,
    halign.1, halign.2.1, fun g hg => ⟨(hgate g hg).2.1, (hgate g hg).2.2⟩⟩

/-! ## 8. 公理审计 -/

#print axioms odeDen_quadratic_form
#print axioms odeNum_add_odeDen
#print axioms hasDerivAt_odeNum_x
#print axioms hasDerivAt_odeDen_x
#print axioms hasDerivAt_odeR_x
#print axioms hasDerivAt_odeK0_x
#print axioms odeDen_le_of_endpoints
#print axioms odeDen_zero_in_naive_box
#print axioms odeDen_le_neg_on_admissibleTube
#print axioms odeDen_ne_zero_on_admissibleTube
#print axioms dottie_X_bounds
#print axioms central_local_box_bounds
#print axioms existsUnique_central_x0
#print axioms odeR_and_deriv_bounds
#print axioms odeR_lipschitzOnWith_Icc
#print axioms odeR_continuousOn_g
#print axioms odeR_local_exists
#print axioms odeR_unique_on_admissibleTube
#print axioms odeR_local_existsUnique_at_central
#print axioms rFromX_self
#print axioms rFromX_pos
#print axioms OFromX_self
#print axioms hasDerivAt_rFromX
#print axioms rFromX_unique
#print axioms hasDerivAt_OFromX
#print axioms OFromX_unique
#print axioms StripData.eq_rFromX_OFromX
#print axioms mkCentralStripDataOfX_central_init
#print axioms mkCentralStripDataOfODE_central_init
#print axioms mkCentralStripDataOfODE_full_chain
#print axioms exists_local_central_stripData_of_ODE

end
end DT
