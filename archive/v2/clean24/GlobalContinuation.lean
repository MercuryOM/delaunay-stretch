import StripODE

/-!
# Lean15I: `StripODE` 严格内管全局延拓定理与剩余管界审计

本模块放于独立命名空间 `DT.Lean15I`，仅依赖 `StripODE`（零 `sorry` / 零 `admit` /
零 `native_decide` / 零自定义公理 / **绝不把全局存在性加进假设**），完成：

1. **`admissibleSlice` 几何与解析界（加强版）**：
   - 定义下界 `tubeLo g := max 0.55 (0.30 - 0.7 * g)`、严格内管 `innerSlice ε g`
     与开管 `strictTube g`；
   - 证明 `tubeLo` 为 `0.7`-Lipschitz 连续函数；
   - 由 `StripODE.odeDen_le_neg_on_admissibleTube` 与 `odeR_and_deriv_bounds` 推出
     `‖odeR U g x‖ ≤ 62.5`；
   - 证明**整个 `admissibleTube` 上 `odeNum U g x > 0` 且 `odeR U g x < 0`**
     （因此所有管内解严格递减，**向前延拓绝不可能触碰上界 `0.89`**！）；
   - **反例 `odeR_one_add_neg_in_innerSlice_001`**：证明即使在严格内管 `innerSlice 0.01`
     内（`g = -0.75, x = 0.835`），仍有 `1 + odeR U g x < 0`，因此 `StripData` 所需的
     `0 < 1 + odeR U g (x g)` **不可**由 `admissibleSlice` 或 `innerSlice 0.01` 自动推出。

2. **解谓词 `IsSolOn`、一致 Lipschitz 性、单调性与拼接引理**：
   - `IsSolOn U c d f`：在闭区间 `[c, d]` 上连续、全程落在 `admissibleSlice` 内并满足
     `HasDerivWithinAt f (odeR U g (f g)) (Icc c d) g`；
   - 证明 `IsSolOn` 的内点双向导数、限制、唯一性、`62.5`-Lipschitz 性、严格递减性
     与端点拼接 `IsSolOn.glue`（拼接点处亦自动满足区间/双向导数）。

3. **严格内管均匀步长局部存在定理**：
   - 由 `StripODE.odeR_local_exists` 导出：只要 `x₀ ∈ innerSlice ε t₀`（`ε > 0`），
     在均匀步长 `h = ε / (2 * M + 2)`（默认 `M = 62.5`，即 `h = ε / 127`）内必存在唯一局部解
     `IsSolOn U (max a (t₀ - h)) (min b (t₀ + h)) α`。

4. **半开区间端点极限闭延拓引理**：
   - 若 `F` 在半开区间 `[t₀, T)`（或 `(T, t₀]`）上每条闭子区间均为 `IsSolOn` 解，
     由 `62.5`-Lipschitz 性 + `ℝ` 完备性导出单侧极限 `xT` 必存在且落在闭集 `admissibleSlice T` 内，
     且补充 `F T := xT` 后自动满足 `IsSolOn U t₀ T F`（包括端点 `T` 处的单侧导数！）。

5. **无条件极大延拓/边界触碰二分定理（零全局存在假设、零先验解假设）**：
   - 向前：`odeR_maximal_right_or_hits_boundary` ——
     存在 `T ∈ [t₀, b]` 与唯一解 `f` 满足 `IsSolOn U t₀ T f` 且 **`T = b ∨ f T = tubeLo T`**
     （上界 `0.89` 已由 `odeR < 0` 自动排除！）；
   - 向后：`odeR_maximal_left_or_hits_boundary` ——
     存在 `T ∈ [a, t₀]` 与唯一解 `f` 满足 `IsSolOn U T t₀ f` 且
     `T = a ∨ f T = tubeLo T ∨ f T = 0.89`；
   - 双向：`odeR_maximal_Icc_or_hits_boundary`。

6. **严格内管 ⇒ 延拓至闭区间端点（含障碍函数微分不等式判据）**：
   - `odeR_extend_right_of_not_hit_tubeLo` / `odeR_extend_right_of_strictInner` /
     `odeR_extend_Icc_of_strictInner`；
   - **障碍函数判据 `odeR_extend_right_of_barrier`**：给定严格落在 `innerSlice ε` 内的
     光滑上下障碍 `(lo, hi)` 满足 `lo' < odeR U g (lo g)` 与 `odeR U g (hi g) < hi'`，
     自动由首次接触矛盾证出轨道全程夹在 `(lo, hi)` 内并延拓到整个闭区间 `[t₀, b]`！

7. **端到端对接 `StripODE.mkCentralStripDataOfODE`（绝不隐藏剩余外部条件）**：
   - 左侧 `[-X - 0.002, -X]` 直接由 `StripODE.odeR_local_existsUnique_at_central`
     无条件提供，仅需向右延拓 `[-X, G + 0.002]`；
   - `exists_global_central_stripData_of_ODE` 与 `exists_global_central_stripData_of_ODE_and_barrier`：
     仅需 (a) 向前不触碰 `tubeLo`（或严格内管/障碍函数）与 (b) `0 < 1 + odeR U g (f g)`
     两项精确剩余条件，即可无全局存在假设地构造覆盖 `[-X - 0.001, G + 0.001]` 的
     真实 `StripData` 实例及中央门与全段门标签恒等式。
-/

open Set Real Filter Topology Metric
open scoped RealInnerProductSpace NNReal

namespace DT
namespace Lean15I
noncomputable section

/-! ## 1. `admissibleSlice` 几何性质、强解析界与 `1 + odeR < 0` 反例 -/

/-- `admissibleSlice g` 的下边界：`max(0.55, 0.30 - 0.7 g)`。 -/
def tubeLo (g : ℝ) : ℝ :=
  max (0.55 : ℝ) (0.30 - 0.7 * g)

/-- 留有统一边距 `ε` 的严格内管闭截片。 -/
def innerSlice (ε g : ℝ) : Set ℝ :=
  Icc (tubeLo g + ε) (0.89 - ε)

/-- `admissibleSlice g` 的开内部。 -/
def strictTube (g : ℝ) : Set ℝ :=
  Ioo (tubeLo g) 0.89

@[simp] theorem admissibleSlice_eq_Icc (g : ℝ) :
    admissibleSlice g = Icc (tubeLo g) 0.89 := rfl

theorem tubeLo_ge_055 (g : ℝ) : (0.55 : ℝ) ≤ tubeLo g :=
  le_max_left _ _

theorem tubeLo_lipschitz (g₁ g₂ : ℝ) :
    |tubeLo g₁ - tubeLo g₂| ≤ 0.7 * |g₁ - g₂| := by
  unfold tubeLo
  have h1 : |max (0.55 : ℝ) (0.30 - 0.7 * g₁) - max (0.55 : ℝ) (0.30 - 0.7 * g₂)| ≤
      |(0.30 - 0.7 * g₁) - (0.30 - 0.7 * g₂)| := by
    rw [abs_le]
    constructor
    · have hle : max (0.55 : ℝ) (0.30 - 0.7 * g₂) ≤
          max (0.55 : ℝ) (0.30 - 0.7 * g₁) + |(0.30 - 0.7 * g₁) - (0.30 - 0.7 * g₂)| := by
        apply max_le
        · linarith [le_max_left (0.55 : ℝ) (0.30 - 0.7 * g₁),
            abs_nonneg ((0.30 - 0.7 * g₁) - (0.30 - 0.7 * g₂))]
        · linarith [le_max_right (0.55 : ℝ) (0.30 - 0.7 * g₁),
            neg_le_abs ((0.30 - 0.7 * g₁) - (0.30 - 0.7 * g₂))]
      linarith
    · have hle : max (0.55 : ℝ) (0.30 - 0.7 * g₁) ≤
          max (0.55 : ℝ) (0.30 - 0.7 * g₂) + |(0.30 - 0.7 * g₁) - (0.30 - 0.7 * g₂)| := by
        apply max_le
        · linarith [le_max_left (0.55 : ℝ) (0.30 - 0.7 * g₂),
            abs_nonneg ((0.30 - 0.7 * g₁) - (0.30 - 0.7 * g₂))]
        · linarith [le_max_right (0.55 : ℝ) (0.30 - 0.7 * g₂),
            le_abs_self ((0.30 - 0.7 * g₁) - (0.30 - 0.7 * g₂))]
      linarith
  have h2 : |(0.30 - 0.7 * g₁) - (0.30 - 0.7 * g₂)| = 0.7 * |g₁ - g₂| := by
    have heq : (0.30 - 0.7 * g₁) - (0.30 - 0.7 * g₂) = -(0.7 * (g₁ - g₂)) := by ring
    rw [heq, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.7)]
  linarith

theorem tubeLo_continuous : Continuous tubeLo :=
  continuous_const.max (continuous_const.sub (continuous_const.mul continuous_id))

theorem innerSlice_subset_strictTube {ε g : ℝ} (hε : 0 < ε) :
    innerSlice ε g ⊆ strictTube g := fun _ hx =>
  ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem strictTube_subset_admissibleSlice (g : ℝ) :
    strictTube g ⊆ admissibleSlice g :=
  Ioo_subset_Icc_self

theorem innerSlice_subset_admissibleSlice {ε g : ℝ} (hε : 0 < ε) :
    innerSlice ε g ⊆ admissibleSlice g :=
  (innerSlice_subset_strictTube hε).trans (strictTube_subset_admissibleSlice g)

theorem admissibleSlice_mem_bounds {g x : ℝ} (hx : x ∈ admissibleSlice g) :
    0.55 ≤ x ∧ x ≤ 0.89 :=
  ⟨(tubeLo_ge_055 g).trans hx.1, hx.2⟩

/-- `admissibleTube` 上由 `StripODE.odeR_and_deriv_bounds`（取 `δ = 0.08`）导出的
    一致上界：`‖odeR U g x‖ ≤ 62.5` 与 `|odeDRx U g x| ≤ 31562.5`。 -/
theorem odeR_bounds_on_admissibleTube {U g x : ℝ}
    (hU : U ∈ Icc (1.59 : ℝ) 1.60)
    (hg : g ∈ Icc (-0.75 : ℝ) (-0.28))
    (hx : x ∈ admissibleSlice g) :
    ‖odeR U g x‖ ≤ 62.5 ∧ |odeDRx U g x| ≤ 31562.5 := by
  have hb := admissibleSlice_mem_bounds hx
  have hden := odeDen_le_neg_on_admissibleTube hU hg hx
  have h := odeR_and_deriv_bounds (U := U) (g := g) (x := x) (δ := 0.08)
    (by linarith [hU.1]) (by linarith [hU.2])
    (by linarith [hb.1]) (by linarith [hb.2])
    (by norm_num) hden
  exact ⟨by linarith [show (5 : ℝ) / 0.08 = 62.5 by norm_num],
    by linarith [show (202 : ℝ) / (0.08 : ℝ) ^ 2 = 31562.5 by norm_num]⟩

/-- 局部初等正弦下界：`sin u ≥ u - u³/6`（`u ≥ 0`），用于无额外依赖地界定 `sin (-0.28)`。 -/
private theorem sin_ge_taylor3_local {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 3 / 6 ≤ Real.sin u := by
  have hcos : ∀ t : ℝ, 1 - t ^ 2 / 2 ≤ Real.cos t := by
    intro t
    suffices hnn : ∀ s : ℝ, 0 ≤ s → 1 - s ^ 2 / 2 ≤ Real.cos s by
      rcases le_total 0 t with ht | ht
      · exact hnn t ht
      · simpa [Real.cos_neg] using hnn (-t) (by linarith)
    intro s hs
    let p : ℝ → ℝ := fun z => Real.cos z - (1 - z ^ 2 / 2)
    have hdp : ∀ z : ℝ, HasDerivAt p (-Real.sin z + z) z := fun z => by
      have h1 := Real.hasDerivAt_cos z
      have h2 := (hasDerivAt_const z (1 : ℝ)).sub ((hasDerivAt_pow 2 z).div_const 2)
      convert h1.sub h2 using 1; ring
    have hmono : MonotoneOn p (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun z _ => (hdp z).continuousAt.continuousWithinAt)
        (fun z _ => (hdp z).differentiableAt.differentiableWithinAt)
        (fun z hz => by rw [(hdp z).deriv]; linarith [Real.sin_le (interior_subset hz : 0 ≤ z)])
    have h0 := hmono (by simp) hs hs
    simp only [p, Real.cos_zero] at h0; linarith
  let f : ℝ → ℝ := fun s => Real.sin s - (s - s ^ 3 / 6)
  have hdf : ∀ s : ℝ, HasDerivAt f (Real.cos s - (1 - s ^ 2 / 2)) s := fun s => by
    have h1 := Real.hasDerivAt_sin s
    have h2 := (hasDerivAt_id' s).sub ((hasDerivAt_pow 3 s).div_const 6)
    convert h1.sub h2 using 1; ring
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ => (hdf s).continuousAt.continuousWithinAt)
      (fun s _ => (hdf s).differentiableAt.differentiableWithinAt)
      (fun s _ => by rw [(hdf s).deriv]; linarith [hcos s])
  have h0 := hmono (by simp) hu hu
  simp only [f, Real.sin_zero] at h0; linarith

private theorem cos_le_taylor4_local (u : ℝ) :
    Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
  suffices h : ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 by
    rcases le_total 0 u with hu | hu
    · exact h u hu
    · have := h (-u) (by linarith)
      rw [Real.cos_neg] at this
      have h2 : (-u) ^ 2 = u ^ 2 := by ring
      have h4 : (-u) ^ 4 = u ^ 4 := by ring
      rwa [h2, h4] at this
  intro t ht
  let f : ℝ → ℝ := fun s => (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s
  have hdf : ∀ s : ℝ, HasDerivAt f (Real.sin s - (s - s ^ 3 / 6)) s := fun s => by
    have h1 := ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
      ((hasDerivAt_pow 4 s).div_const 24)
    convert h1.sub (Real.hasDerivAt_cos s) using 1; ring
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ => (hdf s).continuousAt.continuousWithinAt)
      (fun s _ => (hdf s).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [(hdf s).deriv]; linarith [sin_ge_taylor3_local (interior_subset hs : 0 ≤ s)])
  have h0 := hmono (by simp) ht ht
  simp only [f, Real.cos_zero] at h0; linarith

/-- **整个 `admissibleTube` 上分子严格正、右端严格负**！
    由此直接得到：任何管内解严格递减，向前延拓绝不可能触碰上界 `0.89`。 -/
theorem odeNum_pos_on_admissibleTube {U g x : ℝ}
    (hU : U ∈ Icc (1.59 : ℝ) 1.60)
    (hg : g ∈ Icc (-0.75 : ℝ) (-0.28))
    (hx : x ∈ admissibleSlice g) :
    0 < odeNum U g x := by
  have hb := admissibleSlice_mem_bounds hx
  have hpi : (2 : ℝ) ≤ π := Real.two_le_pi
  have hsin_ub : Real.sin g ≤ -0.27 := by
    have h1 : Real.sin g ≤ Real.sin (-0.28) :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [hg.1], by linarith [hg.2]⟩
        ⟨by linarith, by linarith⟩ hg.2
    have h2 : Real.sin (-0.28) = -Real.sin 0.28 := Real.sin_neg 0.28
    have h3 := sin_ge_taylor3_local (u := 0.28) (by norm_num)
    have h4 : (0.27 : ℝ) ≤ 0.28 - (0.28 : ℝ) ^ 3 / 6 := by norm_num
    linarith
  have hcos_ub : Real.cos g ≤ 1 := Real.cos_le_one g
  have hlin : x * Real.cos g + Real.sin g ≤ 0.62 := by
    nlinarith [hb.1, hb.2]
  have hfac : 0 < 1 - U * (x * Real.cos g + Real.sin g) := by
    rcases le_total 0 (x * Real.cos g + Real.sin g) with hnn | hnp
    · nlinarith [hU.2]
    · nlinarith [hU.1]
  have h1x : 0 < 1 - x ^ 2 := by nlinarith [hb.1, hb.2]
  exact mul_pos h1x hfac

theorem odeR_neg_on_admissibleTube {U g x : ℝ}
    (hU : U ∈ Icc (1.59 : ℝ) 1.60)
    (hg : g ∈ Icc (-0.75 : ℝ) (-0.28))
    (hx : x ∈ admissibleSlice g) :
    odeR U g x < 0 := by
  have hnum := odeNum_pos_on_admissibleTube hU hg hx
  have hden := odeDen_le_neg_on_admissibleTube hU hg hx
  exact div_neg_of_pos_of_neg hnum (by linarith)

/-- **反例：即使在严格内管 `innerSlice 0.01` 内，`0 < 1 + odeR U g x` 仍可严格失效**。
    取 `g = -0.75`、`x = 0.835 ∈ innerSlice 0.01 (-0.75) = [0.835, 0.880]`，
    对所有 `U ∈ [1.59, 1.60]` 均有 `1 + odeR U (-0.75) 0.835 < 0`。
    这证明 `StripODE.mkCentralStripDataOfODE` 所需的 `0 < 1 + odeR` 不可由 `innerSlice 0.01` 自动推出。 -/
theorem odeR_one_add_neg_in_innerSlice_001 {U : ℝ} (hU : U ∈ Icc (1.59 : ℝ) 1.60) :
    (0.835 : ℝ) ∈ innerSlice 0.01 (-0.75) ∧ 1 + odeR U (-0.75) 0.835 < 0 := by
  have hmem : (0.835 : ℝ) ∈ innerSlice 0.01 (-0.75) := by
    unfold innerSlice tubeLo
    norm_num
  have hcos_hi : Real.cos (-0.75) ≤ 0.733 := by
    rw [Real.cos_neg]
    have h := cos_le_taylor4_local 0.75
    have hn : 1 - (0.75 : ℝ) ^ 2 / 2 + (0.75 : ℝ) ^ 4 / 24 ≤ 0.733 := by norm_num
    linarith
  have hsin_hi : Real.sin (-0.75) ≤ -0.679 := by
    rw [Real.sin_neg]
    have h := sin_ge_taylor3_local (u := 0.75) (by norm_num)
    have hn : (0.679 : ℝ) ≤ 0.75 - (0.75 : ℝ) ^ 3 / 6 := by norm_num
    linarith
  have hsum_pos : 0 < odeNum U (-0.75) 0.835 + odeDen U (-0.75) 0.835 := by
    rw [odeNum_add_odeDen]
    have hcoef_ub :
        (0.835 : ℝ) * (4 - (0.835 : ℝ) ^ 2) * Real.cos (-0.75) +
          2 * (1 - (0.835 : ℝ) ^ 2) * Real.sin (-0.75) ≤ 1.615 := by nlinarith
    have heq :
        U * 0.835 * (4 - 0.835 ^ 2) * Real.cos (-0.75) +
          2 * U * (1 - 0.835 ^ 2) * Real.sin (-0.75) =
        U * ((0.835 : ℝ) * (4 - 0.835 ^ 2) * Real.cos (-0.75) +
          2 * (1 - 0.835 ^ 2) * Real.sin (-0.75)) := by ring
    have hU_term :
        U * ((0.835 : ℝ) * (4 - 0.835 ^ 2) * Real.cos (-0.75) +
          2 * (1 - 0.835 ^ 2) * Real.sin (-0.75)) ≤ 1.60 * 1.615 := by
      rcases le_total 0 ((0.835 : ℝ) * (4 - 0.835 ^ 2) * Real.cos (-0.75) +
          2 * (1 - 0.835 ^ 2) * Real.sin (-0.75)) with hnn | hnp
      · nlinarith [hU.2]
      · nlinarith [hU.1]
    nlinarith
  have hden_neg : odeDen U (-0.75) 0.835 < 0 := by
    have h := odeDen_le_neg_on_admissibleTube hU
      ⟨by norm_num, by norm_num⟩ (innerSlice_subset_admissibleSlice (by norm_num) hmem)
    linarith
  have hneg : 1 + odeR U (-0.75) 0.835 < 0 := by
    unfold odeR
    have heq : 1 + odeNum U (-0.75) 0.835 / odeDen U (-0.75) 0.835 =
        (odeNum U (-0.75) 0.835 + odeDen U (-0.75) 0.835) / odeDen U (-0.75) 0.835 := by
      field_simp [hden_neg.ne]; ring
    rw [heq]
    exact div_neg_of_pos_of_neg hsum_pos hden_neg
  exact ⟨hmem, hneg⟩

/-! ## 2. 管内解谓词 `IsSolOn`、一致 Lipschitz 性、单调性与拼接引理 -/

/-- 在闭区间 `[c, d]` 上停留于 `admissibleSlice` 内的原文 ODE 解。 -/
def IsSolOn (U c d : ℝ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Icc c d) ∧
  (∀ g ∈ Icc c d, f g ∈ admissibleSlice g) ∧
  (∀ g ∈ Icc c d, HasDerivWithinAt f (odeR U g (f g)) (Icc c d) g)

theorem IsSolOn.hasDerivAt_of_mem_Ioo {U c d g : ℝ} {f : ℝ → ℝ}
    (hf : IsSolOn U c d f) (hg : g ∈ Ioo c d) :
    HasDerivAt f (odeR U g (f g)) g :=
  (hf.2.2 g (Ioo_subset_Icc_self hg)).hasDerivAt (Icc_mem_nhds hg.1 hg.2)

theorem IsSolOn.mono {U c d c' d' : ℝ} {f : ℝ → ℝ}
    (hf : IsSolOn U c d f) (hsub : Icc c' d' ⊆ Icc c d) :
    IsSolOn U c' d' f :=
  ⟨hf.1.mono hsub,
   fun g hg => hf.2.1 g (hsub hg),
   fun g hg => (hf.2.2 g (hsub hg)).mono hsub⟩

theorem IsSolOn.congr {U c d : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : IsSolOn U c d f₁) (heq : EqOn f₂ f₁ (Icc c d)) :
    IsSolOn U c d f₂ :=
  ⟨hf₁.1.congr heq,
   fun g hg => by rw [heq hg]; exact hf₁.2.1 g hg,
   fun g hg => by rw [heq hg]; exact (hf₁.2.2 g hg).congr heq (heq hg)⟩

theorem IsSolOn.unique {U c d g₀ : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hU : U ∈ Icc (1.59 : ℝ) 1.60)
    (hsub : Icc c d ⊆ Icc (-0.75 : ℝ) (-0.28))
    (hg₀ : g₀ ∈ Icc c d)
    (hf₁ : IsSolOn U c d f₁) (hf₂ : IsSolOn U c d f₂)
    (heq : f₁ g₀ = f₂ g₀) :
    EqOn f₁ f₂ (Icc c d) :=
  odeR_unique_on_admissibleTube hU hsub hg₀
    hf₁.1 hf₁.2.2 hf₁.2.1
    hf₂.1 hf₂.2.2 hf₂.2.1 heq

/-- 管内解在任何闭子区间上均满足一致 `62.5`-Lipschitz 界。 -/
theorem IsSolOn.abs_sub_le {U c d g₁ g₂ : ℝ} {f : ℝ → ℝ}
    (hU : U ∈ Icc (1.59 : ℝ) 1.60)
    (hsub : Icc c d ⊆ Icc (-0.75 : ℝ) (-0.28))
    (hf : IsSolOn U c d f)
    (hg₁ : g₁ ∈ Icc c d) (hg₂ : g₂ ∈ Icc c d) :
    |f g₁ - f g₂| ≤ 62.5 * |g₁ - g₂| := by
  rcases eq_or_ne g₁ g₂ with rfl | hne
  · simp
  · wlog hlt : g₁ < g₂ generalizing g₁ g₂
    · have hgt : g₂ < g₁ := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      simpa [abs_sub_comm] using this hg₂ hg₁ hne.symm hgt
    have hsub12 : Icc g₁ g₂ ⊆ Icc c d := fun z hz => ⟨hg₁.1.trans hz.1, hz.2.trans hg₂.2⟩
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f (fun z => odeR U z (f z)) hlt
      (hf.1.mono hsub12)
      (fun z hz => hf.hasDerivAt_of_mem_Ioo ⟨lt_of_le_of_lt hg₁.1 hz.1, lt_of_lt_of_le hz.2 hg₂.2⟩)
    have hξ_cd : ξ ∈ Icc c d := hsub12 (Ioo_subset_Icc_self hξ)
    have hbd : |odeR U ξ (f ξ)| ≤ 62.5 := by
      simpa [Real.norm_eq_abs] using
        (odeR_bounds_on_admissibleTube hU (hsub hξ_cd) (hf.2.1 ξ hξ_cd)).1
    have hpos : 0 < g₂ - g₁ := sub_pos.mpr hlt
    have heq : f g₂ - f g₁ = odeR U ξ (f ξ) * (g₂ - g₁) := by
      rw [hslope, div_mul_cancel₀ _ hpos.ne']
    rw [abs_sub_comm, heq, abs_mul, abs_of_pos hpos, abs_sub_comm g₁ g₂, abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_right hbd hpos.le

/-- 管内解严格递减（由 `odeR < 0` 直接导出）。 -/
theorem IsSolOn.strictAntiOn {U c d : ℝ} {f : ℝ → ℝ}
    (hU : U ∈ Icc (1.59 : ℝ) 1.60)
    (hsub : Icc c d ⊆ Icc (-0.75 : ℝ) (-0.28))
    (hf : IsSolOn U c d f) :
    StrictAntiOn f (Icc c d) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc c d) hf.1 ?_
  rw [interior_Icc]
  intro g hg
  have hd := hf.hasDerivAt_of_mem_Ioo hg
  rw [hd.deriv]
  have hmem := Ioo_subset_Icc_self hg
  exact odeR_neg_on_admissibleTube hU (hsub hmem) (hf.2.1 g hmem)

/-- 单点退化闭区间 `[t₀, t₀]` 上的常数解总是合法的 `IsSolOn`。 -/
theorem isSolOn_self {U t₀ x₀ : ℝ} (hx₀ : x₀ ∈ admissibleSlice t₀) :
    IsSolOn U t₀ t₀ (fun _ => x₀) := by
  refine ⟨continuousOn_const, fun g hg => ?_, fun g hg => ?_⟩
  · have : g = t₀ := le_antisymm hg.2 hg.1
    subst this; exact hx₀
  · rw [hasDerivWithinAt_iff_tendsto_slope, Icc_self]
    have hgt : g = t₀ := le_antisymm hg.2 hg.1
    rw [hgt, Set.sdiff_self]
    simp [nhdsWithin_empty]

/-- **解的无缝拼接引理**（包括拼接点 `c` 处的区间/双向导数）。 -/
theorem IsSolOn.glue {U a c b : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hac : a ≤ c) (hcb : c ≤ b)
    (hf₁ : IsSolOn U a c f₁) (hf₂ : IsSolOn U c b f₂)
    (heq : f₁ c = f₂ c) :
    IsSolOn U a b (fun g => if g ≤ c then f₁ g else f₂ g) := by
  let f : ℝ → ℝ := fun g => if g ≤ c then f₁ g else f₂ g
  have hf_eq1 : EqOn f f₁ (Icc a c) := fun g hg => by simp [f, hg.2]
  have hf_eq2 : EqOn f f₂ (Icc c b) := fun g hg => by
    dsimp [f]
    split_ifs with hle
    · have : g = c := le_antisymm hle hg.1
      subst this; exact heq
    · rfl
  have hunion : Icc a c ∪ Icc c b = Icc a b := Icc_union_Icc_eq_Icc hac hcb
  have hmem : ∀ g ∈ Icc a b, f g ∈ admissibleSlice g := fun g hg => by
    rw [← hunion] at hg
    rcases hg with h1 | h2
    · rw [hf_eq1 h1]; exact hf₁.2.1 g h1
    · rw [hf_eq2 h2]; exact hf₂.2.1 g h2
  have hderiv : ∀ g ∈ Icc a b, HasDerivWithinAt f (odeR U g (f g)) (Icc a b) g := fun g hg => by
    rcases lt_trichotomy g c with hlt | rfl | hgt
    · have h1 : g ∈ Icc a c := ⟨hg.1, hlt.le⟩
      have hd1 : HasDerivWithinAt f (odeR U g (f g)) (Icc a c) g := by
        rw [hf_eq1 h1]
        exact (hf₁.2.2 g h1).congr hf_eq1 (hf_eq1 h1)
      have hnhds : Icc a c ∈ 𝓝[Icc a b] g := by
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
        exact ⟨Iio c, Iio_mem_nhds hlt, fun y ⟨hy1, hy2⟩ => ⟨hy2.1, le_of_lt hy1⟩⟩
      exact hd1.mono_of_mem_nhdsWithin hnhds
    · have h1 : g ∈ Icc a g := ⟨hac, le_rfl⟩
      have h2 : g ∈ Icc g b := ⟨le_rfl, hcb⟩
      have hd1 : HasDerivWithinAt f (odeR U g (f g)) (Icc a g) g := by
        rw [hf_eq1 h1]
        exact (hf₁.2.2 g h1).congr hf_eq1 (hf_eq1 h1)
      have hd2 : HasDerivWithinAt f (odeR U g (f g)) (Icc g b) g := by
        rw [hf_eq2 h2]
        exact (hf₂.2.2 g h2).congr hf_eq2 (hf_eq2 h2)
      rw [← hunion]
      exact hd1.union hd2
    · have h2 : g ∈ Icc c b := ⟨hgt.le, hg.2⟩
      have hd2 : HasDerivWithinAt f (odeR U g (f g)) (Icc c b) g := by
        rw [hf_eq2 h2]
        exact (hf₂.2.2 g h2).congr hf_eq2 (hf_eq2 h2)
      have hnhds : Icc c b ∈ 𝓝[Icc a b] g := by
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
        exact ⟨Ioi c, Ioi_mem_nhds hgt, fun y ⟨hy1, hy2⟩ => ⟨le_of_lt hy1, hy2.2⟩⟩
      exact hd2.mono_of_mem_nhdsWithin hnhds
  exact ⟨fun g hg => (hderiv g hg).continuousWithinAt, hmem, hderiv⟩

/-! ## 3. 严格内管均匀步长局部存在定理（由 `StripODE.odeR_local_exists` 直接导出） -/

/-- 与 `ε` 及向量场上界 `M` 对应的均匀 Picard–Lindelöf 步长。 -/
def uniformStep (ε M : ℝ) : ℝ :=
  ε / (2 * M + 2)

theorem uniformStep_pos {ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) :
    0 < uniformStep ε M :=
  div_pos hε (by linarith)

/-- 若中心点 `x₀ ∈ innerSlice ε t₀`，则以 `uniformStep ε M` 为时间半径、
    `ε / 2` 为空间半径的整个闭矩形均完全落入 `admissibleSlice` 内。 -/
theorem localBox_subset_admissibleSlice {ε M t₀ x₀ g x : ℝ}
    (hε : 0 < ε) (hM : 0 ≤ M)
    (hx₀ : x₀ ∈ innerSlice ε t₀)
    (hg : |g - t₀| ≤ uniformStep ε M)
    (hx : |x - x₀| ≤ ε / 2) :
    x ∈ admissibleSlice g := by
  have hstep : uniformStep ε M ≤ ε / 2 := by
    unfold uniformStep
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  have hlip := tubeLo_lipschitz t₀ g
  have hlo_diff : tubeLo t₀ - tubeLo g ≥ -(0.7 * |g - t₀|) := by
    have := (abs_le.mp hlip).1
    rw [abs_sub_comm t₀ g] at this
    linarith
  have hx_lo_raw : x₀ - ε / 2 ≤ x := by linarith [(abs_le.mp hx).1]
  have hx_hi_raw : x ≤ x₀ + ε / 2 := by linarith [(abs_le.mp hx).2]
  constructor
  · have h1 : 0.7 * |g - t₀| ≤ 0.7 * (ε / 2) :=
      mul_le_mul_of_nonneg_left (hg.trans hstep) (by norm_num)
    show tubeLo g ≤ x
    linarith [hx₀.1]
  · linarith [hx₀.2]

/-- **严格内管均匀步长局部存在定理（一般向量场上界 `M`）**。 -/
theorem odeR_uniform_local_step {U a b t₀ x₀ ε M : ℝ}
    (hU : U ∈ Icc (1.59 : ℝ) 1.60)
    (hsub : Icc a b ⊆ Icc (-0.75 : ℝ) (-0.28))
    (ht₀ : t₀ ∈ Icc a b)
    (hε : 0 < ε) (hM : 0 ≤ M)
    (hx₀ : x₀ ∈ innerSlice ε t₀)
    (hbd : ∀ g ∈ Icc a b, ∀ x ∈ admissibleSlice g, ‖odeR U g x‖ ≤ M) :
    let h := uniformStep ε M
    let tmin := max a (t₀ - h)
    let tmax := min b (t₀ + h)
    ∃ α : ℝ → ℝ,
      IsSolOn U tmin tmax α ∧ α t₀ = x₀ := by
  intro h tmin tmax
  have hh_pos : 0 < h := uniformStep_pos hε hM
  have ht₀_in : t₀ ∈ Icc tmin tmax :=
    ⟨max_le ht₀.1 (by linarith), le_min ht₀.2 (by linarith)⟩
  have hsub_ab : Icc tmin tmax ⊆ Icc a b := fun g hg =>
    ⟨(le_max_left a (t₀ - h)).trans hg.1, hg.2.trans (min_le_left b (t₀ + h))⟩
  have hbox_mem : ∀ g ∈ Icc tmin tmax, ∀ x ∈ Icc (x₀ - ε / 2) (x₀ + ε / 2),
      x ∈ admissibleSlice g := by
    intro g hg x hx
    refine localBox_subset_admissibleSlice hε hM hx₀ ?_ ?_
    · rw [abs_le]
      exact ⟨by linarith [(le_max_right a (t₀ - h)).trans hg.1],
             by linarith [hg.2.trans (min_le_right b (t₀ + h))]⟩
    · rw [abs_le]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hlo0 : 0 ≤ x₀ - ε / 2 := by
    have := admissibleSlice_mem_bounds (hbox_mem t₀ ht₀_in (x₀ - ε / 2) ⟨le_rfl, by linarith⟩)
    linarith [this.1]
  have hhi1 : x₀ + ε / 2 ≤ 1 := by
    have := admissibleSlice_mem_bounds (hbox_mem t₀ ht₀_in (x₀ + ε / 2) ⟨by linarith, le_rfl⟩)
    linarith [this.2]
  have hmax_le : max (tmax - t₀) (t₀ - tmin) ≤ h :=
    max_le (by linarith [min_le_right b (t₀ + h)]) (by linarith [le_max_right a (t₀ - h)])
  have hmul : M * max (tmax - t₀) (t₀ - tmin) ≤ ε / 2 := by
    have h1 : M * max (tmax - t₀) (t₀ - tmin) ≤ M * h :=
      mul_le_mul_of_nonneg_left hmax_le hM
    have h2 : M * h ≤ ε / 2 := by
      dsimp [h, uniformStep]
      rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    linarith
  obtain ⟨α, hα0, hα_ball, hα_deriv, _⟩ :=
    odeR_local_exists (U := U) (tmin := tmin) (tmax := tmax) (t₀ := t₀) (x₀ := x₀)
      (δ := 0.08) (a := ⟨ε / 2, by linarith⟩) (L := ⟨M, hM⟩)
      (by linarith [hU.1]) (by linarith [hU.2]) ht₀_in hlo0 hhi1 (by norm_num)
      (fun g hg x hx => odeDen_le_neg_on_admissibleTube hU (hsub (hsub_ab hg)) (hbox_mem g hg x hx))
      (fun g hg x hx => hbd g (hsub_ab hg) x (hbox_mem g hg x hx))
      hmul
  exact ⟨α,
    ⟨fun g hg => (hα_deriv g hg).continuousWithinAt,
     fun g hg => hbox_mem g hg (α g) (hα_ball g hg),
     hα_deriv⟩,
    hα0⟩

/-- 使用 `admissibleTube` 内解析界 `M = 62.5` 的默认均匀步长局部存在定理。 -/
theorem odeR_uniform_local_step_default {U a b t₀ x₀ ε : ℝ}
    (hU : U ∈ Icc (1.59 : ℝ) 1.60)
    (hsub : Icc a b ⊆ Icc (-0.75 : ℝ) (-0.28))
    (ht₀ : t₀ ∈ Icc a b)
    (hε : 0 < ε)
    (hx₀ : x₀ ∈ innerSlice ε t₀) :
    let h := uniformStep ε 62.5
    ∃ α : ℝ → ℝ,
      IsSolOn U (max a (t₀ - h)) (min b (t₀ + h)) α ∧ α t₀ = x₀ :=
  odeR_uniform_local_step hU hsub ht₀ hε (by norm_num) hx₀
    (fun g hg x hx => (odeR_bounds_on_admissibleTube hU (hsub hg) hx).1)

/-- 从任意开管内点 `x₀ ∈ strictTube t₀` 出发，存在正步长 `h > 0` 上的局部解。 -/
theorem odeR_local_step_of_strictTube {U a b t₀ x₀ : ℝ}
    (hU : U ∈ Icc (1.59 : ℝ) 1.60)
    (hsub : Icc a b ⊆ Icc (-0.75 : ℝ) (-0.28))
    (ht₀ : t₀ ∈ Icc a b)
    (hx₀ : x₀ ∈ strictTube t₀) :
    ∃ h > 0, ∃ α : ℝ → ℝ,
      IsSolOn U (max a (t₀ - h)) (min b (t₀ + h)) α ∧ α t₀ = x₀ := by
  let ε := min (x₀ - tubeLo t₀) (0.89 - x₀)
  have hε : 0 < ε := lt_min (sub_pos.mpr hx₀.1) (sub_pos.mpr hx₀.2)
  have hx₀_in : x₀ ∈ innerSlice ε t₀ :=
    ⟨by dsimp [ε]; linarith [min_le_left (x₀ - tubeLo t₀) (0.89 - x₀)],
     by dsimp [ε]; linarith [min_le_right (x₀ - tubeLo t₀) (0.89 - x₀)]⟩
  refine ⟨uniformStep ε 62.5, uniformStep_pos hε (by norm_num), ?_⟩
  exact odeR_uniform_local_step_default hU hsub ht₀ hε hx₀_in

/-! ## 4. 半开区间端点极限闭延拓引理（完备性 + 中值定理） -/

/-- `odeR U` 在 `admissibleTube` 任意一点 `(g₀, x₀)` 处联合连续。 -/
private theorem odeR_continuousAt_admissible {U g₀ x₀ : ℝ}
    (hU : U ∈ Icc (1.59 : ℝ) 1.60)
    (hg₀ : g₀ ∈ Icc (-0.75 : ℝ) (-0.28))
    (hx₀ : x₀ ∈ admissibleSlice g₀) :
    ContinuousAt (fun p : ℝ × ℝ => odeR U p.1 p.2) (g₀, x₀) := by
  have hden_ne : odeDen U g₀ x₀ ≠ 0 := odeDen_ne_zero_on_admissibleTube hU hg₀ hx₀
  have hnum : ContinuousAt (fun p : ℝ × ℝ => odeNum U p.1 p.2) (g₀, x₀) := by
    unfold odeNum; fun_prop
  have hden : ContinuousAt (fun p : ℝ × ℝ => odeDen U p.1 p.2) (g₀, x₀) := by
    unfold odeDen; fun_prop
  exact hnum.div hden hden_ne

/-- **右端点闭延拓引理**：
    若 `F` 在每个闭子区间 `[t₀, t]`（`t₀ ≤ t < T`）上均满足 `IsSolOn U t₀ t F`，
    则由一致 `62.5`-Lipschitz 性与 `ℝ` 的完备性，左极限 `xT` 必存在且属于 `admissibleSlice T`，
    补充 `F T := xT` 后自动满足闭区间 `IsSolOn U t₀ T`（含端点 `T` 处的左导数）！ -/
theorem isSolOn_close_right {U t₀ T : ℝ} {F : ℝ → ℝ}
    (hU : U ∈ Icc (1.59 : ℝ) 1.60)
    (hsub : Icc t₀ T ⊆ Icc (-0.75 : ℝ) (-0.28))
    (hlt : t₀ < T)
    (hF : ∀ t ∈ Ico t₀ T, IsSolOn U t₀ t F) :
    ∃ xT ∈ admissibleSlice T,
      IsSolOn U t₀ T (fun g => if g < T then F g else xT) := by
  have hLip : ∀ g₁ ∈ Ico t₀ T, ∀ g₂ ∈ Ico t₀ T, |F g₁ - F g₂| ≤ 62.5 * |g₁ - g₂| := by
    intro g₁ h1 g₂ h2
    let t := max g₁ g₂
    have ht : t ∈ Ico t₀ T := ⟨(le_max_left g₁ g₂).trans' h1.1, max_lt h1.2 h2.2⟩
    have hsub_t : Icc t₀ t ⊆ Icc (-0.75 : ℝ) (-0.28) := fun z hz => hsub ⟨hz.1, hz.2.trans ht.2.le⟩
    exact (hF t ht).abs_sub_le hU hsub_t ⟨h1.1, le_max_left _ _⟩ ⟨h2.1, le_max_right _ _⟩
  let seq : ℕ → ℝ := fun n => T - (T - t₀) / ((n : ℝ) + 1)
  have hseq_mem : ∀ n : ℕ, seq n ∈ Ico t₀ T := fun n => by
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hdiv_pos : 0 < (T - t₀) / ((n : ℝ) + 1) := div_pos (sub_pos.mpr hlt) hn_pos
    have hdiv_le : (T - t₀) / ((n : ℝ) + 1) ≤ T - t₀ :=
      div_le_self (sub_pos.mpr hlt).le (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1)
    exact ⟨by dsimp [seq]; linarith, by dsimp [seq]; linarith⟩
  have hseq_tend : Tendsto seq atTop (𝓝 T) := by
    have h0 : Tendsto (fun n : ℕ => (T - t₀) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [seq] using tendsto_const_nhds.sub h0
  have hcauchy : CauchySeq (fun n => F (seq n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hseq_tend.cauchySeq (ε / 62.5) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have hd : |seq m - seq n| < ε / 62.5 := by simpa [Real.dist_eq] using hN m hm n hn
    have hl := hLip (seq m) (hseq_mem m) (seq n) (hseq_mem n)
    have hmul : (62.5 : ℝ) * |seq m - seq n| < ε := by
      have := mul_lt_mul_of_pos_left hd (by norm_num : (0 : ℝ) < 62.5)
      linarith [show (62.5 : ℝ) * (ε / 62.5) = ε by ring]
    linarith
  obtain ⟨xT, hxT_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  let G : ℝ → ℝ := fun g => if g < T then F g else xT
  have hG_eq : ∀ g ∈ Ico t₀ T, G g = F g := fun g hg => by simp [G, hg.2]
  have hG_T : G T = xT := by simp [G]
  have hG_tend : Tendsto G (𝓝[<] T) (𝓝 xT) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have ev1 : ∀ᶠ n in atTop, dist (F (seq n)) xT < ε / 2 :=
      Metric.tendsto_atTop.mp hxT_lim (ε / 2) (by positivity) |> fun ⟨N, hN⟩ =>
        eventually_atTop.mpr ⟨N, hN⟩
    have ev2 : ∀ᶠ n in atTop, dist (seq n) T < ε / 125 :=
      Metric.tendsto_atTop.mp hseq_tend (ε / 125) (by positivity) |> fun ⟨N, hN⟩ =>
        eventually_atTop.mpr ⟨N, hN⟩
    obtain ⟨N, hN1, hN2⟩ := (ev1.and ev2).exists
    let δ := T - seq N
    have hδ : 0 < δ := sub_pos.mpr (hseq_mem N).2
    have hN2' : T - seq N < ε / 125 := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hseq_mem N).2)] at hN2; linarith
    refine ⟨δ, hδ, fun g hg hdist => ?_⟩
    have hg_lt : g < T := hg
    have hg_gt : seq N < g := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hg_lt)] at hdist; linarith
    have hg_mem : g ∈ Ico t₀ T := ⟨(hseq_mem N).1.trans hg_gt.le, hg_lt⟩
    rw [hG_eq g hg_mem, Real.dist_eq]
    have hdiff_F : |F g - F (seq N)| ≤ 62.5 * |g - seq N| := hLip g hg_mem (seq N) (hseq_mem N)
    have hdiff_g : |g - seq N| < ε / 125 := by
      rw [abs_of_pos (sub_pos.mpr hg_gt)]; linarith
    have hN1' : |F (seq N) - xT| < ε / 2 := by simpa [Real.dist_eq] using hN1
    have htri : |F g - xT| ≤ |F g - F (seq N)| + |F (seq N) - xT| := by
      simpa [sub_add_sub_cancel] using abs_add_le (F g - F (seq N)) (F (seq N) - xT)
    linarith
  have hxT_mem : xT ∈ admissibleSlice T := by
    have hlo_lim : Tendsto (fun n => tubeLo (seq n)) atTop (𝓝 (tubeLo T)) :=
      (tubeLo_continuous.tendsto T).comp hseq_tend
    have hlo_le : ∀ n, tubeLo (seq n) ≤ F (seq n) := fun n =>
      ((hF (seq n) (hseq_mem n)).2.1 (seq n) ⟨(hseq_mem n).1, le_rfl⟩).1
    have hhi_le : ∀ n, F (seq n) ≤ 0.89 := fun n =>
      ((hF (seq n) (hseq_mem n)).2.1 (seq n) ⟨(hseq_mem n).1, le_rfl⟩).2
    exact ⟨le_of_tendsto_of_tendsto' hlo_lim hxT_lim hlo_le,
           le_of_tendsto' hxT_lim hhi_le⟩
  have hG_mem : ∀ g ∈ Icc t₀ T, G g ∈ admissibleSlice g := fun g hg => by
    rcases eq_or_lt_of_le hg.2 with rfl | hlt_g
    · rw [hG_T]; exact hxT_mem
    · rw [hG_eq g ⟨hg.1, hlt_g⟩]
      exact (hF g ⟨hg.1, hlt_g⟩).2.1 g ⟨hg.1, le_rfl⟩
  have hG_cont_T : ContinuousWithinAt G (Icc t₀ T) T := by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hG_tend ε hε
    refine ⟨δ, hδ, fun y hy hdist => ?_⟩
    by_cases hEq : y = T
    · rw [hEq, dist_self]; exact hε
    · rw [hG_T]
      exact hδ_bd (lt_of_le_of_ne hy.2 hEq) hdist
  have hG_deriv : ∀ g ∈ Icc t₀ T, HasDerivWithinAt G (odeR U g (G g)) (Icc t₀ T) g := by
    intro g hg
    by_cases hEq : g = T
    · -- 端点 `T` 处的左导数：MVT + `odeR` 联合连续
      rw [hEq, hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hcat := odeR_continuousAt_admissible hU (hsub ⟨hlt.le, le_rfl⟩) hxT_mem
      rw [Metric.continuousAt_iff] at hcat
      obtain ⟨η, hη, hη_bd⟩ := hcat ε hε
      obtain ⟨δ₁, hδ₁, hδ₁_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hG_tend η hη
      let δ := min (min η δ₁) (T - t₀)
      have hδ : 0 < δ := lt_min (lt_min hη hδ₁) (sub_pos.mpr hlt)
      refine ⟨δ, hδ, fun y hy hdist => ?_⟩
      have hy_lt : y < T := lt_of_le_of_ne hy.1.2 hy.2
      have hy_gt : T - δ < y := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy_lt)] at hdist; linarith
      have hy_t₀ : t₀ ≤ y := by linarith [min_le_right (min η δ₁) (T - t₀)]
      have hsub_yT : Icc y T ⊆ Icc t₀ T := fun z hz => ⟨hy_t₀.trans hz.1, hz.2⟩
      have hG_cont_yT : ContinuousOn G (Icc y T) := fun z hz => by
        by_cases hzEq : z = T
        · rw [hzEq]; exact hG_cont_T.mono hsub_yT
        · have hz_lt : z < T := lt_of_le_of_ne hz.2 hzEq
          have hz_m : z ∈ Ico t₀ T := ⟨hy_t₀.trans hz.1, hz_lt⟩
          let t' := (z + T) / 2
          have ht'_m : t' ∈ Ico t₀ T := ⟨by dsimp [t']; linarith [hz_m.1], by dsimp [t']; linarith⟩
          have hcw : ContinuousWithinAt G (Icc t₀ t') z :=
            ((hF t' ht'_m).1 z ⟨hz_m.1, by dsimp [t']; linarith⟩).congr
              (fun w hw => hG_eq w ⟨hw.1, hw.2.trans_lt ht'_m.2⟩) (hG_eq z hz_m)
          have hnh : Icc t₀ t' ∈ 𝓝[Icc y T] z := by
            rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
            exact ⟨Iio t', Iio_mem_nhds (by dsimp [t']; linarith),
              fun w ⟨hw1, hw2⟩ => ⟨hy_t₀.trans hw2.1, hw1.le⟩⟩
          exact hcw.mono_of_mem_nhdsWithin hnh
      have hG_diff_yT : ∀ z ∈ Ioo y T, HasDerivAt G (odeR U z (G z)) z := fun z hz => by
        have hz_m : z ∈ Ico t₀ T := ⟨hy_t₀.trans hz.1.le, hz.2⟩
        let t' := (z + T) / 2
        have ht'_m : t' ∈ Ico t₀ T := ⟨by dsimp [t']; linarith [hz_m.1, hz.2], by dsimp [t']; linarith [hz.2]⟩
        have hd_F : HasDerivWithinAt G (odeR U z (G z)) (Icc t₀ t') z := by
          rw [hG_eq z hz_m]
          exact ((hF t' ht'_m).2.2 z ⟨hz_m.1, by dsimp [t']; linarith [hz.2]⟩).congr
            (fun w hw => hG_eq w ⟨hw.1, hw.2.trans_lt ht'_m.2⟩) (hG_eq z hz_m)
        have hnh : Icc t₀ t' ∈ 𝓝 z :=
          Icc_mem_nhds (by linarith [hy_t₀, hz.1]) (by dsimp [t']; linarith [hz.2])
        exact hd_F.hasDerivAt hnh
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope G (fun z => odeR U z (G z)) hy_lt
        hG_cont_yT hG_diff_yT
      have hξ_dT : T - ξ < δ := by linarith [hξ.1]
      have hξ_pair_dist : dist (ξ, G ξ) (T, xT) < η := by
        rw [Prod.dist_eq, max_lt_iff]
        constructor
        · rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hξ.2), show -(ξ - T) = T - ξ by ring]
          exact hξ_dT.trans_le ((min_le_left _ _).trans (min_le_left _ _))
        · apply hδ₁_bd hξ.2
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hξ.2), show -(ξ - T) = T - ξ by ring]
          exact hξ_dT.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hslope_eq : slope G T y = odeR U ξ (G ξ) := by
        rw [slope_def_field, hslope]
        have hne1 : y - T ≠ 0 := sub_ne_zero.mpr hy_lt.ne
        have hne2 : T - y ≠ 0 := sub_ne_zero.mpr hy_lt.ne'
        field_simp [hne1, hne2]
        ring
      rw [hslope_eq, hG_T]
      simpa using hη_bd hξ_pair_dist
    · have hlt_g : g < T := lt_of_le_of_ne hg.2 hEq
      let t' := (g + T) / 2
      have ht'_m : t' ∈ Ico t₀ T := ⟨by dsimp [t']; linarith [hg.1], by dsimp [t']; linarith⟩
      have hg_m : g ∈ Ico t₀ T := ⟨hg.1, hlt_g⟩
      have hd_F : HasDerivWithinAt G (odeR U g (G g)) (Icc t₀ t') g := by
        rw [hG_eq g hg_m]
        exact ((hF t' ht'_m).2.2 g ⟨hg.1, by dsimp [t']; linarith⟩).congr
          (fun w hw => hG_eq w ⟨hw.1, hw.2.trans_lt ht'_m.2⟩) (hG_eq g hg_m)
      have hnh : Icc t₀ t' ∈ 𝓝[Icc t₀ T] g := by
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
        exact ⟨Iio t', Iio_mem_nhds (by dsimp [t']; linarith),
          fun w ⟨hw1, hw2⟩ => ⟨hw2.1, hw1.le⟩⟩
      exact hd_F.mono_of_mem_nhdsWithin hnh
  exact ⟨xT, hxT_mem, fun g hg => (hG_deriv g hg).continuousWithinAt, hG_mem, hG_deriv⟩

/-- **左端点闭延拓引理**（与 `isSolOn_close_right` 对称）。 -/
theorem isSolOn_close_left {U T t₀ : ℝ} {F : ℝ → ℝ}
    (hU : U ∈ Icc (1.59 : ℝ) 1.60)
    (hsub : Icc T t₀ ⊆ Icc (-0.75 : ℝ) (-0.28))
    (hlt : T < t₀)
    (hF : ∀ t ∈ Ioc T t₀, IsSolOn U t t₀ F) :
    ∃ xT ∈ admissibleSlice T,
      IsSolOn U T t₀ (fun g => if T < g then F g else xT) := by
  have hLip : ∀ g₁ ∈ Ioc T t₀, ∀ g₂ ∈ Ioc T t₀, |F g₁ - F g₂| ≤ 62.5 * |g₁ - g₂| := by
    intro g₁ h1 g₂ h2
    let t := min g₁ g₂
    have ht : t ∈ Ioc T t₀ := ⟨lt_min h1.1 h2.1, (min_le_left _ _).trans h1.2⟩
    have hsub_t : Icc t t₀ ⊆ Icc (-0.75 : ℝ) (-0.28) := fun z hz => hsub ⟨ht.1.le.trans hz.1, hz.2⟩
    exact (hF t ht).abs_sub_le hU hsub_t ⟨min_le_left _ _, h1.2⟩ ⟨min_le_right _ _, h2.2⟩
  let seq : ℕ → ℝ := fun n => T + (t₀ - T) / ((n : ℝ) + 1)
  have hseq_mem : ∀ n : ℕ, seq n ∈ Ioc T t₀ := fun n => by
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hdiv_pos : 0 < (t₀ - T) / ((n : ℝ) + 1) := div_pos (sub_pos.mpr hlt) hn_pos
    have hdiv_le : (t₀ - T) / ((n : ℝ) + 1) ≤ t₀ - T :=
      div_le_self (sub_pos.mpr hlt).le (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1)
    exact ⟨by dsimp [seq]; linarith, by dsimp [seq]; linarith⟩
  have hseq_tend : Tendsto seq atTop (𝓝 T) := by
    have h0 : Tendsto (fun n : ℕ => (t₀ - T) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [seq] using tendsto_const_nhds.add h0
  have hcauchy : CauchySeq (fun n => F (seq n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hseq_tend.cauchySeq (ε / 62.5) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have hd : |seq m - seq n| < ε / 62.5 := by simpa [Real.dist_eq] using hN m hm n hn
    have hl := hLip (seq m) (hseq_mem m) (seq n) (hseq_mem n)
    have hmul : (62.5 : ℝ) * |seq m - seq n| < ε := by
      have := mul_lt_mul_of_pos_left hd (by norm_num : (0 : ℝ) < 62.5)
      linarith [show (62.5 : ℝ) * (ε / 62.5) = ε by ring]
    linarith
  obtain ⟨xT, hxT_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  let G : ℝ → ℝ := fun g => if T < g then F g else xT
  have hG_eq : ∀ g ∈ Ioc T t₀, G g = F g := fun g hg => by simp [G, hg.1]
  have hG_T : G T = xT := by simp [G]
  have hG_tend : Tendsto G (𝓝[>] T) (𝓝 xT) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have ev1 : ∀ᶠ n in atTop, dist (F (seq n)) xT < ε / 2 :=
      Metric.tendsto_atTop.mp hxT_lim (ε / 2) (by positivity) |> fun ⟨N, hN⟩ =>
        eventually_atTop.mpr ⟨N, hN⟩
    have ev2 : ∀ᶠ n in atTop, dist (seq n) T < ε / 125 :=
      Metric.tendsto_atTop.mp hseq_tend (ε / 125) (by positivity) |> fun ⟨N, hN⟩ =>
        eventually_atTop.mpr ⟨N, hN⟩
    obtain ⟨N, hN1, hN2⟩ := (ev1.and ev2).exists
    let δ := seq N - T
    have hδ : 0 < δ := sub_pos.mpr (hseq_mem N).1
    have hN2' : seq N - T < ε / 125 := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hseq_mem N).1)] at hN2; linarith
    refine ⟨δ, hδ, fun g hg hdist => ?_⟩
    have hg_gt : T < g := hg
    have hg_lt : g < seq N := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hg_gt)] at hdist; linarith
    have hg_mem : g ∈ Ioc T t₀ := ⟨hg_gt, hg_lt.le.trans (hseq_mem N).2⟩
    rw [hG_eq g hg_mem, Real.dist_eq]
    have hdiff_F : |F g - F (seq N)| ≤ 62.5 * |g - seq N| := hLip g hg_mem (seq N) (hseq_mem N)
    have hdiff_g : |g - seq N| < ε / 125 := by
      rw [abs_of_neg (sub_neg.mpr hg_lt)]; linarith
    have hN1' : |F (seq N) - xT| < ε / 2 := by simpa [Real.dist_eq] using hN1
    have htri : |F g - xT| ≤ |F g - F (seq N)| + |F (seq N) - xT| := by
      simpa [sub_add_sub_cancel] using abs_add_le (F g - F (seq N)) (F (seq N) - xT)
    linarith
  have hxT_mem : xT ∈ admissibleSlice T := by
    have hlo_lim : Tendsto (fun n => tubeLo (seq n)) atTop (𝓝 (tubeLo T)) :=
      (tubeLo_continuous.tendsto T).comp hseq_tend
    have hlo_le : ∀ n, tubeLo (seq n) ≤ F (seq n) := fun n =>
      ((hF (seq n) (hseq_mem n)).2.1 (seq n) ⟨le_rfl, (hseq_mem n).2⟩).1
    have hhi_le : ∀ n, F (seq n) ≤ 0.89 := fun n =>
      ((hF (seq n) (hseq_mem n)).2.1 (seq n) ⟨le_rfl, (hseq_mem n).2⟩).2
    exact ⟨le_of_tendsto_of_tendsto' hlo_lim hxT_lim hlo_le,
           le_of_tendsto' hxT_lim hhi_le⟩
  have hG_mem : ∀ g ∈ Icc T t₀, G g ∈ admissibleSlice g := fun g hg => by
    rcases eq_or_lt_of_le hg.1 with rfl | hgt_g
    · rw [hG_T]; exact hxT_mem
    · rw [hG_eq g ⟨hgt_g, hg.2⟩]
      exact (hF g ⟨hgt_g, hg.2⟩).2.1 g ⟨le_rfl, hg.2⟩
  have hG_cont_T : ContinuousWithinAt G (Icc T t₀) T := by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hG_tend ε hε
    refine ⟨δ, hδ, fun y hy hdist => ?_⟩
    by_cases hEq : y = T
    · rw [hEq, dist_self]; exact hε
    · rw [hG_T]
      exact hδ_bd (lt_of_le_of_ne hy.1 (Ne.symm hEq)) hdist
  have hG_deriv : ∀ g ∈ Icc T t₀, HasDerivWithinAt G (odeR U g (G g)) (Icc T t₀) g := by
    intro g hg
    by_cases hEq : g = T
    · rw [hEq, hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hcat := odeR_continuousAt_admissible hU (hsub ⟨le_rfl, hlt.le⟩) hxT_mem
      rw [Metric.continuousAt_iff] at hcat
      obtain ⟨η, hη, hη_bd⟩ := hcat ε hε
      obtain ⟨δ₁, hδ₁, hδ₁_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hG_tend η hη
      let δ := min (min η δ₁) (t₀ - T)
      have hδ : 0 < δ := lt_min (lt_min hη hδ₁) (sub_pos.mpr hlt)
      refine ⟨δ, hδ, fun y hy hdist => ?_⟩
      have hy_gt : T < y := lt_of_le_of_ne hy.1.1 (Ne.symm hy.2)
      have hy_lt : y < T + δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy_gt)] at hdist; linarith
      have hy_t₀ : y ≤ t₀ := by linarith [min_le_right (min η δ₁) (t₀ - T)]
      have hsub_Ty : Icc T y ⊆ Icc T t₀ := fun z hz => ⟨hz.1, hz.2.trans hy_t₀⟩
      have hG_cont_Ty : ContinuousOn G (Icc T y) := fun z hz => by
        by_cases hzEq : z = T
        · rw [hzEq]; exact hG_cont_T.mono hsub_Ty
        · have hz_gt : T < z := lt_of_le_of_ne hz.1 (Ne.symm hzEq)
          have hz_m : z ∈ Ioc T t₀ := ⟨hz_gt, hz.2.trans hy_t₀⟩
          let t' := (T + z) / 2
          have ht'_m : t' ∈ Ioc T t₀ := ⟨by dsimp [t']; linarith, by dsimp [t']; linarith [hz_m.2]⟩
          have hcw : ContinuousWithinAt G (Icc t' t₀) z :=
            ((hF t' ht'_m).1 z ⟨by dsimp [t']; linarith, hz_m.2⟩).congr
              (fun w hw => hG_eq w ⟨ht'_m.1.trans_le hw.1, hw.2⟩) (hG_eq z hz_m)
          have hnh : Icc t' t₀ ∈ 𝓝[Icc T y] z := by
            rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
            exact ⟨Ioi t', Ioi_mem_nhds (by dsimp [t']; linarith),
              fun w ⟨hw1, hw2⟩ => ⟨hw1.le, hw2.2.trans hy_t₀⟩⟩
          exact hcw.mono_of_mem_nhdsWithin hnh
      have hG_diff_Ty : ∀ z ∈ Ioo T y, HasDerivAt G (odeR U z (G z)) z := fun z hz => by
        have hz_m : z ∈ Ioc T t₀ := ⟨hz.1, hz.2.le.trans hy_t₀⟩
        let t' := (T + z) / 2
        have ht'_m : t' ∈ Ioc T t₀ := ⟨by dsimp [t']; linarith [hz.1], by dsimp [t']; linarith [hz.1, hz_m.2]⟩
        have hd_F : HasDerivWithinAt G (odeR U z (G z)) (Icc t' t₀) z := by
          rw [hG_eq z hz_m]
          exact ((hF t' ht'_m).2.2 z ⟨by dsimp [t']; linarith [hz.1], hz_m.2⟩).congr
            (fun w hw => hG_eq w ⟨ht'_m.1.trans_le hw.1, hw.2⟩) (hG_eq z hz_m)
        have hnh : Icc t' t₀ ∈ 𝓝 z :=
          Icc_mem_nhds (by dsimp [t']; linarith [hz.1]) (by linarith [hz.2, hy_t₀])
        exact hd_F.hasDerivAt hnh
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope G (fun z => odeR U z (G z)) hy_gt
        hG_cont_Ty hG_diff_Ty
      have hξ_dT : ξ - T < δ := by linarith [hξ.2]
      have hξ_pair_dist : dist (ξ, G ξ) (T, xT) < η := by
        rw [Prod.dist_eq, max_lt_iff]
        constructor
        · rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]
          exact hξ_dT.trans_le ((min_le_left _ _).trans (min_le_left _ _))
        · apply hδ₁_bd hξ.1
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]
          exact hξ_dT.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hslope_eq : slope G T y = odeR U ξ (G ξ) := by
        rw [slope_def_field, hslope]
      rw [hslope_eq, hG_T]
      simpa using hη_bd hξ_pair_dist
    · have hgt_g : T < g := lt_of_le_of_ne hg.1 (Ne.symm hEq)
      let t' := (T + g) / 2
      have ht'_m : t' ∈ Ioc T t₀ := ⟨by dsimp [t']; linarith, by dsimp [t']; linarith [hg.2]⟩
      have hg_m : g ∈ Ioc T t₀ := ⟨hgt_g, hg.2⟩
      have hd_F : HasDerivWithinAt G (odeR U g (G g)) (Icc t' t₀) g := by
        rw [hG_eq g hg_m]
        exact ((hF t' ht'_m).2.2 g ⟨by dsimp [t']; linarith, hg.2⟩).congr
          (fun w hw => hG_eq w ⟨ht'_m.1.trans_le hw.1, hw.2⟩) (hG_eq g hg_m)
      have hnh : Icc t' t₀ ∈ 𝓝[Icc T t₀] g := by
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
        exact ⟨Ioi t', Ioi_mem_nhds (by dsimp [t']; linarith),
          fun w ⟨hw1, hw2⟩ => ⟨hw1.le, hw2.2⟩⟩
      exact hd_F.mono_of_mem_nhdsWithin hnh
  exact ⟨xT, hxT_mem, fun g hg => (hG_deriv g hg).continuousWithinAt, hG_mem, hG_deriv⟩

/-! ## 5. 无条件极大延拓 / 边界触碰二分定理（零全局存在假设） -/

/-- **向前极大延拓二分定理（绝不假设全局存在，上界 `0.89` 已由 `odeR < 0` 自动排除）**：
    对任意 `U ∈ [1.59, 1.60]`、`[a, b] ⊆ [-0.75, -0.28]`、`t₀ ∈ [a, b]` 与
    严格开管初值 `x₀ ∈ strictTube t₀`，存在唯一极大右端点 `T ∈ [t₀, b]` 与解 `f`，使得：
    1. `IsSolOn U t₀ T f` 且 `f t₀ = x₀`；
    2. **`T = b ∨ f T = tubeLo T`**（要么延拓到闭右端点 `b`，要么在 `T` 处触碰下界 `tubeLo T`！）；
    3. `[t₀, T]` 内任何同初值管内解必与 `f` 逐点重合。 -/
theorem odeR_maximal_right_or_hits_boundary {U a b t₀ x₀ : ℝ}
    (hU : U ∈ Icc (1.59 : ℝ) 1.60)
    (hsub : Icc a b ⊆ Icc (-0.75 : ℝ) (-0.28))
    (ht₀ : t₀ ∈ Icc a b)
    (hx₀ : x₀ ∈ strictTube t₀) :
    ∃ T ∈ Icc t₀ b, ∃ f : ℝ → ℝ,
      IsSolOn U t₀ T f ∧ f t₀ = x₀ ∧
      (T = b ∨ f T = tubeLo T) ∧
      (∀ t ∈ Icc t₀ T, ∀ g, IsSolOn U t₀ t g → g t₀ = x₀ → EqOn g f (Icc t₀ t)) := by
  let R : Set ℝ := { t ∈ Icc t₀ b | ∃ f, IsSolOn U t₀ t f ∧ f t₀ = x₀ }
  have ht₀_R : t₀ ∈ R :=
    ⟨⟨le_rfl, ht₀.2⟩, ⟨fun _ => x₀, isSolOn_self (strictTube_subset_admissibleSlice t₀ hx₀), rfl⟩⟩
  have hR_ne : R.Nonempty := ⟨t₀, ht₀_R⟩
  have hR_bdd : BddAbove R := ⟨b, fun _ ht => ht.1.2⟩
  let T : ℝ := sSup R
  have hT_ge : t₀ ≤ T := le_csSup hR_bdd ht₀_R
  have hT_le : T ≤ b := csSup_le hR_ne (fun _ ht => ht.1.2)
  have hT_mem : T ∈ Icc t₀ b := ⟨hT_ge, hT_le⟩
  have hsub_t₀T : Icc t₀ T ⊆ Icc (-0.75 : ℝ) (-0.28) := fun z hz => hsub ⟨ht₀.1.trans hz.1, hz.2.trans hT_le⟩
  -- 构造闭区间 `[t₀, T]` 上的唯一极大解 `f`
  have hmax : ∃ f : ℝ → ℝ, IsSolOn U t₀ T f ∧ f t₀ = x₀ := by
    by_cases hEq : t₀ = T
    · rw [← hEq]
      exact ⟨fun _ => x₀, isSolOn_self (strictTube_subset_admissibleSlice t₀ hx₀), rfl⟩
    · have hlt : t₀ < T := lt_of_le_of_ne hT_ge hEq
      let F : ℝ → ℝ := fun g =>
        @dite ℝ (∃ t ∈ R, g ∈ Icc t₀ t) (Classical.propDecidable _)
          (fun h => (Classical.choose h.choose_spec.1.2) g)
          (fun _ => x₀)
      have hF_agree : ∀ t ∈ R, ∀ g_sol, IsSolOn U t₀ t g_sol → g_sol t₀ = x₀ →
          EqOn F g_sol (Icc t₀ t) := by
        intro t ht g_sol hg_sol hg0 z hz
        have hex : ∃ s ∈ R, z ∈ Icc t₀ s := ⟨t, ht, hz⟩
        change @dite ℝ (∃ s ∈ R, z ∈ Icc t₀ s) (Classical.propDecidable _)
          (fun h => (Classical.choose h.choose_spec.1.2) z) (fun _ => x₀) = g_sol z
        rw [dite_eq_left hex]
        let s := hex.choose
        have hs : s ∈ R := hex.choose_spec.1
        have hz_s : z ∈ Icc t₀ s := hex.choose_spec.2
        let f_s := Classical.choose hs.2
        have hf_s : IsSolOn U t₀ s f_s ∧ f_s t₀ = x₀ := Classical.choose_spec hs.2
        have hsub_min : Icc t₀ (min s t) ⊆ Icc (-0.75 : ℝ) (-0.28) :=
          fun w hw => hsub ⟨ht₀.1.trans hw.1, (hw.2.trans (min_le_right s t)).trans ht.1.2⟩
        have huniq := IsSolOn.unique hU hsub_min ⟨le_rfl, le_min hs.1.1 ht.1.1⟩
          (hf_s.1.mono (Icc_subset_Icc_right (min_le_left s t)))
          (hg_sol.mono (Icc_subset_Icc_right (min_le_right s t)))
          (hf_s.2.trans hg0.symm)
        exact huniq ⟨hz.1, le_min hz_s.2 hz.2⟩
      have hF_ico : ∀ t ∈ Ico t₀ T, IsSolOn U t₀ t F := by
        intro t ht
        obtain ⟨s, hs_R, hts⟩ := exists_lt_of_lt_csSup hR_ne ht.2
        obtain ⟨f_s, hf_s, hf_s0⟩ := hs_R.2
        have heq_s := hF_agree s hs_R f_s hf_s hf_s0
        exact (hf_s.mono (Icc_subset_Icc_right hts.le)).congr (heq_s.mono (Icc_subset_Icc_right hts.le))
      obtain ⟨xT, _, hG⟩ := isSolOn_close_right hU hsub_t₀T hlt hF_ico
      refine ⟨fun g => if g < T then F g else xT, hG, ?_⟩
      change (if t₀ < T then F t₀ else xT) = x₀
      rw [ite_eq_left hlt]
      exact hF_agree t₀ ht₀_R (fun _ => x₀) (isSolOn_self (strictTube_subset_admissibleSlice t₀ hx₀)) rfl
        ⟨le_rfl, le_rfl⟩
  obtain ⟨f, hf, hf0⟩ := hmax
  -- 若 `T < b` 且 `f T ∈ strictTube T`，则可用局部存在定理向右继续延拓，矛盾！
  have hterm : T = b ∨ f T = tubeLo T := by
    by_contra hnot
    push Not at hnot
    obtain ⟨hT_ne, hfT_ne⟩ := hnot
    have hT_lt : T < b := lt_of_le_of_ne hT_le hT_ne
    have hfT_mem := hf.2.1 T ⟨hT_ge, le_rfl⟩
    have hfT_lo : tubeLo T < f T := lt_of_le_of_ne hfT_mem.1 (Ne.symm hfT_ne)
    have hfT_hi : f T < 0.89 := by
      by_cases hEq : t₀ = T
      · rw [← hEq, hf0]; exact hx₀.2
      · have hlt : t₀ < T := lt_of_le_of_ne hT_ge hEq
        have hdec := hf.strictAntiOn hU hsub_t₀T ⟨le_rfl, hT_ge⟩ ⟨hT_ge, le_rfl⟩ hlt
        rw [hf0] at hdec
        linarith [hx₀.2]
    obtain ⟨h, hh_pos, α, hα, hα0⟩ :=
      odeR_local_step_of_strictTube hU hsub ⟨ht₀.1.trans hT_ge, hT_le⟩ ⟨hfT_lo, hfT_hi⟩
    let T' := min b (T + h)
    have hT'_gt : T < T' := lt_min hT_lt (by linarith)
    have hα_right : IsSolOn U T T' α :=
      hα.mono (fun z hz => ⟨(max_le (ht₀.1.trans hT_ge) (by linarith)).trans hz.1, hz.2⟩)
    let f_ext : ℝ → ℝ := fun g => if g ≤ T then f g else α g
    have hf_ext : IsSolOn U t₀ T' f_ext :=
      hf.glue hT_ge hT'_gt.le hα_right hα0.symm
    have hT'_R : T' ∈ R := ⟨⟨hT_ge.trans hT'_gt.le, min_le_left b (T + h)⟩,
      ⟨f_ext, hf_ext, by simp [f_ext, hT_ge, hf0]⟩⟩
    exact (not_lt_of_ge (le_csSup hR_bdd hT'_R)) hT'_gt
  refine ⟨T, hT_mem, f, hf, hf0, hterm, ?_⟩
  intro t ht g hg hg0
  have hsub_t : Icc t₀ t ⊆ Icc (-0.75 : ℝ) (-0.28) := fun z hz => hsub_t₀T ⟨hz.1, hz.2.trans ht.2⟩
  exact IsSolOn.unique hU hsub_t ⟨le_rfl, ht.1⟩ hg (hf.mono (Icc_subset_Icc_right ht.2)) (hg0.trans hf0.symm)

/-- **向后极大延拓二分定理（绝不假设全局存在）**：
    对任意 `U ∈ [1.59, 1.60]`、`[a, b] ⊆ [-0.75, -0.28]`、`t₀ ∈ [a, b]` 与
    严格开管初值 `x₀ ∈ strictTube t₀`，存在唯一极大左端点 `T ∈ [a, t₀]` 与解 `f`，使得：
    `T = a ∨ f T = tubeLo T ∨ f T = 0.89`。 -/
theorem odeR_maximal_left_or_hits_boundary {U a b t₀ x₀ : ℝ}
    (hU : U ∈ Icc (1.59 : ℝ) 1.60)
    (hsub : Icc a b ⊆ Icc (-0.75 : ℝ) (-0.28))
    (ht₀ : t₀ ∈ Icc a b)
    (hx₀ : x₀ ∈ strictTube t₀) :
    ∃ T ∈ Icc a t₀, ∃ f : ℝ → ℝ,
      IsSolOn U T t₀ f ∧ f t₀ = x₀ ∧
      (T = a ∨ f T = tubeLo T ∨ f T = 0.89) ∧
      (∀ t ∈ Icc T t₀, ∀ g, IsSolOn U t t₀ g → g t₀ = x₀ → EqOn g f (Icc t t₀)) := by
  let L : Set ℝ := { t ∈ Icc a t₀ | ∃ f, IsSolOn U t t₀ f ∧ f t₀ = x₀ }
  have ht₀_L : t₀ ∈ L :=
    ⟨⟨ht₀.1, le_rfl⟩, ⟨fun _ => x₀, isSolOn_self (strictTube_subset_admissibleSlice t₀ hx₀), rfl⟩⟩
  have hL_ne : L.Nonempty := ⟨t₀, ht₀_L⟩
  have hL_bdd : BddBelow L := ⟨a, fun _ ht => ht.1.1⟩
  let T : ℝ := sInf L
  have hT_ge : a ≤ T := le_csInf hL_ne (fun _ ht => ht.1.1)
  have hT_le : T ≤ t₀ := csInf_le hL_bdd ht₀_L
  have hT_mem : T ∈ Icc a t₀ := ⟨hT_ge, hT_le⟩
  have hsub_Tt₀ : Icc T t₀ ⊆ Icc (-0.75 : ℝ) (-0.28) := fun z hz => hsub ⟨hT_ge.trans hz.1, hz.2.trans ht₀.2⟩
  have hmax : ∃ f : ℝ → ℝ, IsSolOn U T t₀ f ∧ f t₀ = x₀ := by
    by_cases hEq : T = t₀
    · rw [hEq]
      exact ⟨fun _ => x₀, isSolOn_self (strictTube_subset_admissibleSlice t₀ hx₀), rfl⟩
    · have hlt : T < t₀ := lt_of_le_of_ne hT_le hEq
      let F : ℝ → ℝ := fun g =>
        @dite ℝ (∃ t ∈ L, g ∈ Icc t t₀) (Classical.propDecidable _)
          (fun h => (Classical.choose h.choose_spec.1.2) g)
          (fun _ => x₀)
      have hF_agree : ∀ t ∈ L, ∀ g_sol, IsSolOn U t t₀ g_sol → g_sol t₀ = x₀ →
          EqOn F g_sol (Icc t t₀) := by
        intro t ht g_sol hg_sol hg0 z hz
        have hex : ∃ s ∈ L, z ∈ Icc s t₀ := ⟨t, ht, hz⟩
        change @dite ℝ (∃ s ∈ L, z ∈ Icc s t₀) (Classical.propDecidable _)
          (fun h => (Classical.choose h.choose_spec.1.2) z) (fun _ => x₀) = g_sol z
        rw [dite_eq_left hex]
        let s := hex.choose
        have hs : s ∈ L := hex.choose_spec.1
        have hz_s : z ∈ Icc s t₀ := hex.choose_spec.2
        let f_s := Classical.choose hs.2
        have hf_s : IsSolOn U s t₀ f_s ∧ f_s t₀ = x₀ := Classical.choose_spec hs.2
        have hsub_max : Icc (max s t) t₀ ⊆ Icc (-0.75 : ℝ) (-0.28) :=
          fun w hw => hsub ⟨ht.1.1.trans ((le_max_right s t).trans hw.1), hw.2.trans ht₀.2⟩
        have huniq := IsSolOn.unique hU hsub_max ⟨max_le hs.1.2 ht.1.2, le_rfl⟩
          (hf_s.1.mono (Icc_subset_Icc_left (le_max_left s t)))
          (hg_sol.mono (Icc_subset_Icc_left (le_max_right s t)))
          (hf_s.2.trans hg0.symm)
        exact huniq ⟨max_le hz_s.1 hz.1, hz.2⟩
      have hF_ioc : ∀ t ∈ Ioc T t₀, IsSolOn U t t₀ F := by
        intro t ht
        obtain ⟨s, hs_L, hst⟩ := exists_lt_of_csInf_lt hL_ne ht.1
        obtain ⟨f_s, hf_s, hf_s0⟩ := hs_L.2
        have heq_s := hF_agree s hs_L f_s hf_s hf_s0
        exact (hf_s.mono (Icc_subset_Icc_left hst.le)).congr (heq_s.mono (Icc_subset_Icc_left hst.le))
      obtain ⟨xT, _, hG⟩ := isSolOn_close_left hU hsub_Tt₀ hlt hF_ioc
      refine ⟨fun g => if T < g then F g else xT, hG, ?_⟩
      change (if T < t₀ then F t₀ else xT) = x₀
      rw [ite_eq_left hlt]
      exact hF_agree t₀ ht₀_L (fun _ => x₀) (isSolOn_self (strictTube_subset_admissibleSlice t₀ hx₀)) rfl
        ⟨le_rfl, le_rfl⟩
  obtain ⟨f, hf, hf0⟩ := hmax
  have hterm : T = a ∨ f T = tubeLo T ∨ f T = 0.89 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨hT_ne, hfT_lo_ne, hfT_hi_ne⟩ := hnot
    have hT_gt : a < T := lt_of_le_of_ne hT_ge (Ne.symm hT_ne)
    have hfT_mem := hf.2.1 T ⟨le_rfl, hT_le⟩
    have hfT_lo : tubeLo T < f T := lt_of_le_of_ne hfT_mem.1 (Ne.symm hfT_lo_ne)
    have hfT_hi : f T < 0.89 := lt_of_le_of_ne hfT_mem.2 hfT_hi_ne
    obtain ⟨h, hh_pos, α, hα, hα0⟩ :=
      odeR_local_step_of_strictTube hU hsub ⟨hT_ge, hT_le.trans ht₀.2⟩ ⟨hfT_lo, hfT_hi⟩
    let T' := max a (T - h)
    have hT'_lt : T' < T := max_lt hT_gt (by linarith)
    have hα_left : IsSolOn U T' T α :=
      hα.mono (fun z hz => ⟨hz.1, hz.2.trans (le_min (hT_le.trans ht₀.2) (by linarith))⟩)
    let f_ext : ℝ → ℝ := fun g => if g ≤ T then α g else f g
    have hf_ext : IsSolOn U T' t₀ f_ext :=
      hα_left.glue hT'_lt.le hT_le hf hα0
    have hT'_L : T' ∈ L := ⟨⟨le_max_left a (T - h), hT'_lt.le.trans hT_le⟩,
      ⟨f_ext, hf_ext, by
        dsimp [f_ext]
        split_ifs with hle
        · have hEq : t₀ = T := le_antisymm hle hT_le
          rw [hEq, hα0, ← hEq, hf0]
        · exact hf0⟩⟩
    exact (not_lt_of_ge (csInf_le hL_bdd hT'_L)) hT'_lt
  refine ⟨T, hT_mem, f, hf, hf0, hterm, ?_⟩
  intro t ht g hg hg0
  have hsub_t : Icc t t₀ ⊆ Icc (-0.75 : ℝ) (-0.28) := fun z hz => hsub_Tt₀ ⟨ht.1.trans hz.1, hz.2⟩
  exact IsSolOn.unique hU hsub_t ⟨ht.2, le_rfl⟩ hg (hf.mono (Icc_subset_Icc_left ht.1)) (hg0.trans hf0.symm)

/-- **双向极大延拓二分定理（绝不假设全局存在）**：
    将向左与向右极大解在 `t₀` 处无缝拼接。 -/
theorem odeR_maximal_Icc_or_hits_boundary {U a b t₀ x₀ : ℝ}
    (hU : U ∈ Icc (1.59 : ℝ) 1.60)
    (hsub : Icc a b ⊆ Icc (-0.75 : ℝ) (-0.28))
    (ht₀ : t₀ ∈ Icc a b)
    (hx₀ : x₀ ∈ strictTube t₀) :
    ∃ T₁ ∈ Icc a t₀, ∃ T₂ ∈ Icc t₀ b, ∃ f : ℝ → ℝ,
      IsSolOn U T₁ T₂ f ∧ f t₀ = x₀ ∧
      (T₁ = a ∨ f T₁ = tubeLo T₁ ∨ f T₁ = 0.89) ∧
      (T₂ = b ∨ f T₂ = tubeLo T₂) := by
  obtain ⟨T₁, hT₁, f₁, hf₁, hf₁0, hterm₁, _⟩ := odeR_maximal_left_or_hits_boundary hU hsub ht₀ hx₀
  obtain ⟨T₂, hT₂, f₂, hf₂, hf₂0, hterm₂, _⟩ := odeR_maximal_right_or_hits_boundary hU hsub ht₀ hx₀
  let f : ℝ → ℝ := fun g => if g ≤ t₀ then f₁ g else f₂ g
  have hf : IsSolOn U T₁ T₂ f := hf₁.glue hT₁.2 hT₂.1 hf₂ (hf₁0.trans hf₂0.symm)
  have hf_T₁ : f T₁ = f₁ T₁ := by simp [f, hT₁.2]
  have hf_T₂ : f T₂ = f₂ T₂ := by
    dsimp [f]
    split_ifs with hle
    · have : T₂ = t₀ := le_antisymm hle hT₂.1
      subst this; exact hf₁0.trans hf₂0.symm
    · rfl
  exact ⟨T₁, hT₁, T₂, hT₂, f, hf, by simp [f, hf₁0],
    by rwa [hf_T₁], by rwa [hf_T₂]⟩

/-! ## 6. 严格内管 ⇒ 延拓到闭区间端点（含障碍函数判据） -/

/-- **最弱充分条件（向前）**：只要任何部分解在到达右端点 `b` 之前不触碰下界 `tubeLo`，
    即唯一延拓至完整闭区间 `[t₀, b]`。 -/
theorem odeR_extend_right_of_not_hit_tubeLo {U a b t₀ x₀ : ℝ}
    (hU : U ∈ Icc (1.59 : ℝ) 1.60)
    (hsub : Icc a b ⊆ Icc (-0.75 : ℝ) (-0.28))
    (ht₀ : t₀ ∈ Icc a b)
    (hx₀ : x₀ ∈ strictTube t₀)
    (havoid : ∀ t ∈ Ico t₀ b, ∀ f, IsSolOn U t₀ t f → f t₀ = x₀ → f t ≠ tubeLo t) :
    ∃ f : ℝ → ℝ,
      IsSolOn U t₀ b f ∧ f t₀ = x₀ ∧
      (∀ g, IsSolOn U t₀ b g → g t₀ = x₀ → EqOn g f (Icc t₀ b)) := by
  obtain ⟨T, hT, f, hf, hf0, hterm, huniq⟩ := odeR_maximal_right_or_hits_boundary hU hsub ht₀ hx₀
  have hTb : T = b := by
    by_cases hEq : T = b
    · exact hEq
    · rcases hterm with h1 | h2
      · exact h1
      · exact absurd h2 (havoid T ⟨hT.1, lt_of_le_of_ne hT.2 hEq⟩ f hf hf0)
  subst hTb
  exact ⟨f, hf, hf0, fun g hg hg0 => huniq T ⟨hT.1, le_rfl⟩ g hg hg0⟩

/-- **严格内管延拓定理（向前）**：只要从 `(t₀, x₀)` 出发的任何部分管内解均留在
    严格内管 `innerSlice ε`（`ε > 0`）内，即唯一延拓至闭区间 `[t₀, b]`！ -/
theorem odeR_extend_right_of_strictInner {U a b t₀ x₀ ε : ℝ}
    (hU : U ∈ Icc (1.59 : ℝ) 1.60)
    (hsub : Icc a b ⊆ Icc (-0.75 : ℝ) (-0.28))
    (ht₀ : t₀ ∈ Icc a b)
    (hε : 0 < ε)
    (hx₀ : x₀ ∈ innerSlice ε t₀)
    (hinner : ∀ t ∈ Ico t₀ b, ∀ f, IsSolOn U t₀ t f → f t₀ = x₀ → f t ∈ innerSlice ε t) :
    ∃ f : ℝ → ℝ,
      IsSolOn U t₀ b f ∧ f t₀ = x₀ ∧
      (∀ g ∈ Icc t₀ b, g < b → f g ∈ innerSlice ε g) ∧
      (∀ g, IsSolOn U t₀ b g → g t₀ = x₀ → EqOn g f (Icc t₀ b)) := by
  obtain ⟨f, hf, hf0, huniq⟩ := odeR_extend_right_of_not_hit_tubeLo hU hsub ht₀
    (innerSlice_subset_strictTube hε hx₀)
    (fun t ht g hg hg0 => by
      have hm := hinner t ht g hg hg0
      linarith [hm.1])
  refine ⟨f, hf, hf0, ?_, huniq⟩
  intro g hg hgb
  exact hinner g ⟨hg.1, hgb⟩ f (hf.mono (Icc_subset_Icc_right hg.2)) hf0

/-- **严格内管延拓定理（双向，覆盖完整闭区间 `[a, b]`）**。 -/
theorem odeR_extend_Icc_of_strictInner {U a b t₀ x₀ ε : ℝ}
    (hU : U ∈ Icc (1.59 : ℝ) 1.60)
    (hsub : Icc a b ⊆ Icc (-0.75 : ℝ) (-0.28))
    (ht₀ : t₀ ∈ Icc a b)
    (hε : 0 < ε)
    (hx₀ : x₀ ∈ innerSlice ε t₀)
    (hinnerL : ∀ t ∈ Ioc a t₀, ∀ f, IsSolOn U t t₀ f → f t₀ = x₀ → f t ∈ innerSlice ε t)
    (hinnerR : ∀ t ∈ Ico t₀ b, ∀ f, IsSolOn U t₀ t f → f t₀ = x₀ → f t ∈ innerSlice ε t) :
    ∃ f : ℝ → ℝ,
      IsSolOn U a b f ∧ f t₀ = x₀ ∧
      (∀ g ∈ Ioo a b, f g ∈ innerSlice ε g) ∧
      (∀ g, IsSolOn U a b g → g t₀ = x₀ → EqOn g f (Icc a b)) := by
  obtain ⟨T₁, hT₁, T₂, hT₂, f, hf, hf0, hterm₁, hterm₂⟩ :=
    odeR_maximal_Icc_or_hits_boundary hU hsub ht₀ (innerSlice_subset_strictTube hε hx₀)
  have hT₁_eq : T₁ = a := by
    by_cases hEq : T₁ = a
    · exact hEq
    · have hgt : a < T₁ := lt_of_le_of_ne hT₁.1 (Ne.symm hEq)
      rcases hterm₁ with h1 | h2 | h3
      · exact h1
      · exfalso
        have hm := hinnerL T₁ ⟨hgt, hT₁.2⟩ f (hf.mono (Icc_subset_Icc_right hT₂.1)) hf0
        linarith [hm.1]
      · exfalso
        have hm := hinnerL T₁ ⟨hgt, hT₁.2⟩ f (hf.mono (Icc_subset_Icc_right hT₂.1)) hf0
        linarith [hm.2]
  have hT₂_eq : T₂ = b := by
    by_cases hEq : T₂ = b
    · exact hEq
    · have hlt : T₂ < b := lt_of_le_of_ne hT₂.2 hEq
      rcases hterm₂ with h1 | h2
      · exact h1
      · exfalso
        have hm := hinnerR T₂ ⟨hT₂.1, hlt⟩ f (hf.mono (Icc_subset_Icc_left hT₁.2)) hf0
        linarith [hm.1]
  subst hT₁_eq; subst hT₂_eq
  refine ⟨f, hf, hf0, ?_, fun g hg hg0 => IsSolOn.unique hU hsub ht₀ hg hf (hg0.trans hf0.symm)⟩
  intro g hg
  rcases le_total g t₀ with hle | hge
  · exact hinnerL g ⟨hg.1, hle⟩ f (hf.mono (Icc_subset_Icc hg.1.le ht₀.2)) hf0
  · exact hinnerR g ⟨hge, hg.2⟩ f (hf.mono (Icc_subset_Icc ht₀.1 hg.2.le)) hf0

/-- **障碍函数（微分不等式）判据 ⇒ 自动全局延拓到 `[t₀, b]`（可构造验证！）**：
    只需在 `[t₀, b]` 上提供一条严格位于 `admissibleSlice` 上界之下的可微下障碍 `lo`
    （满足 `tubeLo g < lo g`、`lo t₀ < x₀` 与 `lo' g < odeR U g (lo g)`），
    由首次接触矛盾证出**任何**部分管内解都不可能触碰 `lo`（从而更不可能触碰 `tubeLo`），
    直接导出闭区间 `[t₀, b]` 上的唯一全局解，并严格满足 `lo g < f g ≤ x₀ < 0.89`！ -/
theorem odeR_extend_right_of_lower_barrier {U a b t₀ x₀ : ℝ} {lo lo' : ℝ → ℝ}
    (hU : U ∈ Icc (1.59 : ℝ) 1.60)
    (hsub : Icc a b ⊆ Icc (-0.75 : ℝ) (-0.28))
    (ht₀ : t₀ ∈ Icc a b)
    (hx₀ : x₀ ∈ strictTube t₀)
    (hlo_gt : ∀ g ∈ Icc t₀ b, tubeLo g < lo g)
    (hlo_init : lo t₀ < x₀)
    (hlo_deriv : ∀ g ∈ Icc t₀ b, HasDerivAt lo (lo' g) g)
    (hlo_bar : ∀ g ∈ Icc t₀ b, lo' g < odeR U g (lo g)) :
    ∃ f : ℝ → ℝ,
      IsSolOn U t₀ b f ∧ f t₀ = x₀ ∧
      (∀ g ∈ Icc t₀ b, lo g < f g ∧ f g ≤ x₀) ∧
      (∀ g, IsSolOn U t₀ b g → g t₀ = x₀ → EqOn g f (Icc t₀ b)) := by
  have hstay : ∀ t ∈ Icc t₀ b, ∀ f, IsSolOn U t₀ t f → f t₀ = x₀ →
      ∀ g ∈ Icc t₀ t, lo g < f g := by
    intro t ht f hf hf0 g hg
    by_contra hle
    push Not at hle
    let bad : Set ℝ := { s ∈ Icc t₀ t | f s ≤ lo s }
    have hbad_ne : bad.Nonempty := ⟨g, hg, hle⟩
    have hbad_bdd : BddBelow bad := ⟨t₀, fun _ hs => hs.1.1⟩
    let s₀ := sInf bad
    have hcont_sub : ContinuousOn (fun s => f s - lo s) (Icc t₀ t) :=
      hf.1.sub (fun s hs => (hlo_deriv s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt)
    have hbad_closed : IsClosed bad := by
      have heq : bad = Icc t₀ t ∩ (fun s => f s - lo s) ⁻¹' Iic 0 := by
        ext s; simp [bad]
      rw [heq]
      exact hcont_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hs₀_mem : s₀ ∈ bad := hbad_closed.csInf_mem hbad_ne hbad_bdd
    have hs₀_gt : t₀ < s₀ := by
      refine lt_of_le_of_ne hs₀_mem.1.1 ?_
      intro hEq
      have := hs₀_mem.2
      rw [← hEq, hf0] at this
      linarith [hlo_init]
    have hpos_left : ∀ s ∈ Ico t₀ s₀, lo s < f s := by
      intro s hs
      by_contra hcon
      push Not at hcon
      have hs_bad : s ∈ bad := ⟨⟨hs.1, hs.2.le.trans hs₀_mem.1.2⟩, hcon⟩
      exact (not_lt_of_ge (csInf_le hbad_bdd hs_bad)) hs.2
    have hcont_s₀ : ContinuousWithinAt (fun s => f s - lo s) (Icc t₀ s₀) s₀ :=
      (hcont_sub.mono (Icc_subset_Icc_right hs₀_mem.1.2)) s₀ ⟨hs₀_mem.1.1, le_rfl⟩
    have hge0 : 0 ≤ f s₀ - lo s₀ := by
      have hseq_lim : Tendsto (fun n : ℕ => s₀ - (s₀ - t₀) / ((n : ℝ) + 1)) atTop (𝓝 s₀) := by
        have h0 : Tendsto (fun n : ℕ => (s₀ - t₀) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub h0
      have hseq_in : ∀ n : ℕ, s₀ - (s₀ - t₀) / ((n : ℝ) + 1) ∈ Ico t₀ s₀ := fun n => by
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hd_pos : 0 < (s₀ - t₀) / ((n : ℝ) + 1) := div_pos (sub_pos.mpr hs₀_gt) hn
        have hd_le : (s₀ - t₀) / ((n : ℝ) + 1) ≤ s₀ - t₀ :=
          div_le_self (sub_pos.mpr hs₀_gt).le (by linarith)
        exact ⟨by linarith, by linarith⟩
      have hlim_within : Tendsto (fun n : ℕ => s₀ - (s₀ - t₀) / ((n : ℝ) + 1)) atTop (𝓝[Icc t₀ s₀] s₀) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
          (Eventually.of_forall fun n => Ico_subset_Icc_self (hseq_in n))
      exact ge_of_tendsto' (hcont_s₀.tendsto.comp hlim_within)
        (fun n => sub_nonneg.mpr (hpos_left _ (hseq_in n)).le)
    have hEq0 : f s₀ = lo s₀ := le_antisymm hs₀_mem.2 (sub_nonneg.mp hge0)
    -- 在首次接触点 `s₀`，左侧差商 ≤ 0，但导数 = odeR U s₀ (lo s₀) - lo' s₀ > 0，矛盾！
    have hs₀_tb : s₀ ∈ Icc t₀ b := ⟨hs₀_mem.1.1, hs₀_mem.1.2.trans ht.2⟩
    have hd_diff : HasDerivWithinAt (fun s => f s - lo s) (odeR U s₀ (lo s₀) - lo' s₀) (Icc t₀ s₀) s₀ := by
      rw [← hEq0]
      exact ((hf.2.2 s₀ hs₀_mem.1).mono (Icc_subset_Icc_right hs₀_mem.1.2)).sub
        ((hlo_deriv s₀ hs₀_tb).hasDerivWithinAt)
    have hbar_pos : 0 < odeR U s₀ (lo s₀) - lo' s₀ := sub_pos.mpr (hlo_bar s₀ hs₀_tb)
    have hslope_tend := (hasDerivWithinAt_iff_tendsto_slope.mp hd_diff)
    have hslope_neg_ev : ∀ᶠ s in 𝓝[Icc t₀ s₀ \ {s₀}] s₀, slope (fun z => f z - lo z) s₀ s ≤ 0 := by
      refine eventually_of_mem self_mem_nhdsWithin ?_
      intro s hs
      have hs_lt : s < s₀ := lt_of_le_of_ne hs.1.2 hs.2
      have hnum : 0 < f s - lo s := sub_pos.mpr (hpos_left s ⟨hs.1.1, hs_lt⟩)
      rw [slope_def_field, hEq0, sub_self, sub_zero]
      exact div_nonpos_of_nonneg_of_nonpos hnum.le (sub_neg.mpr hs_lt).le
    have hle0 : odeR U s₀ (lo s₀) - lo' s₀ ≤ 0 := by
      have hne : (𝓝[Icc t₀ s₀ \ {s₀}] s₀).NeBot := by
        rw [nhdsWithin_neBot]
        intro U hU_nhds
        rw [Metric.mem_nhds_iff] at hU_nhds
        obtain ⟨δ, hδ, hδ_sub⟩ := hU_nhds
        let y := s₀ - min (δ / 2) ((s₀ - t₀) / 2)
        have hmin_pos : 0 < min (δ / 2) ((s₀ - t₀) / 2) := lt_min (by linarith) (by linarith)
        have hy_lt : y < s₀ := by dsimp [y]; linarith
        refine ⟨y, hδ_sub ?_, ⟨⟨by dsimp [y]; linarith [min_le_right (δ / 2) ((s₀ - t₀) / 2)], hy_lt.le⟩, hy_lt.ne⟩⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hy_lt)]
        dsimp [y]; linarith [min_le_left (δ / 2) ((s₀ - t₀) / 2)]
      exact le_of_tendsto hslope_tend hslope_neg_ev
    linarith
  obtain ⟨f, hf, hf0, huniq⟩ := odeR_extend_right_of_not_hit_tubeLo hU hsub ht₀ hx₀
    (fun t ht g hg hg0 => by
      have h1 := hstay t ⟨ht.1, ht.2.le⟩ g hg hg0 t ⟨ht.1, le_rfl⟩
      have h2 := hlo_gt t ⟨ht.1, ht.2.le⟩
      linarith)
  refine ⟨f, hf, hf0, ?_, huniq⟩
  intro g hg
  refine ⟨hstay b ⟨ht₀.2, le_rfl⟩ f hf hf0 g hg, ?_⟩
  rcases eq_or_lt_of_le hg.1 with rfl | hgt
  · rw [hf0]
  · have hsub_t₀b : Icc t₀ b ⊆ Icc (-0.75 : ℝ) (-0.28) := fun z hz => hsub ⟨ht₀.1.trans hz.1, hz.2⟩
    have := hf.strictAntiOn hU hsub_t₀b ⟨le_rfl, ht₀.2⟩ hg hgt
    rw [hf0] at this
    exact this.le

/-! ## 7. 端到端对接 `StripODE.mkCentralStripDataOfODE`（绝不隐藏剩余条件） -/

/-- 将 `StripODE.odeR_local_existsUnique_at_central`（左侧 `[-X - 0.002, -X]`，无外部条件）
    与向前延拓定理 `odeR_extend_right_of_not_hit_tubeLo`（右侧 `[-X, b]`）拼接，
    导出完整闭区间 `[-X - 0.002, b]` 上的唯一 ODE 解。 -/
theorem exists_central_ode_on_Icc_of_forward_avoid {U X x₀ b : ℝ}
    (hU : U ∈ Icc (1.5934 : ℝ) 1.5936)
    (hX : X ∈ Ioo (0 : ℝ) 1) (hcosX : Real.cos X = X)
    (hx₀ : x₀ ∈ Ioo (0.875 : ℝ) 0.879)
    (hb_lo : -X ≤ b) (hb_hi : b ≤ -0.28)
    (havoid : ∀ t ∈ Ico (-X) b, ∀ f, IsSolOn U (-X) t f → f (-X) = x₀ → f t ≠ tubeLo t) :
    ∃ x : ℝ → ℝ,
      IsSolOn U (-X - 0.002) b x ∧
      x (-X) = x₀ ∧
      (∀ g ∈ Ioo (-X - 0.002) b, HasDerivAt x (odeR U g (x g)) g) ∧
      (∀ y, IsSolOn U (-X - 0.002) b y → y (-X) = x₀ → EqOn y x (Icc (-X - 0.002) b)) := by
  have hXb : X ∈ Ioo (0.7390 : ℝ) 0.7395 := dottie_X_bounds hX hcosX
  have hU_tube : U ∈ Icc (1.59 : ℝ) 1.60 := ⟨by linarith [hU.1], by linarith [hU.2]⟩
  have hsub_all : Icc (-X - 0.002) b ⊆ Icc (-0.75 : ℝ) (-0.28) := fun g hg =>
    ⟨by linarith [hg.1, hXb.2], hg.2.trans hb_hi⟩
  obtain ⟨α, hα0, hα_props, hα_deriv, _, _⟩ :=
    odeR_local_existsUnique_at_central hU hX hcosX hx₀
  have hα_left : IsSolOn U (-X - 0.002) (-X) α :=
    ⟨fun g hg => (hα_deriv g ⟨hg.1, by linarith [hg.2]⟩).continuousWithinAt.mono (Icc_subset_Icc_right (by norm_num)),
     fun g hg => (hα_props g ⟨hg.1, by linarith [hg.2]⟩).2.1,
     fun g hg => (hα_deriv g ⟨hg.1, by linarith [hg.2]⟩).mono (Icc_subset_Icc_right (by norm_num))⟩
  have hx₀_strict : x₀ ∈ strictTube (-X) := by
    unfold strictTube tubeLo
    exact ⟨max_lt (by linarith [hx₀.1]) (by linarith [hx₀.1, hXb.2]), by linarith [hx₀.2]⟩
  obtain ⟨β, hβ, hβ0, _⟩ :=
    odeR_extend_right_of_not_hit_tubeLo hU_tube hsub_all ⟨by norm_num, hb_lo⟩ hx₀_strict havoid
  let x : ℝ → ℝ := fun g => if g ≤ -X then α g else β g
  have hx_sol : IsSolOn U (-X - 0.002) b x :=
    hα_left.glue (by norm_num) hb_lo hβ (hα0.trans hβ0.symm)
  exact ⟨x, hx_sol, by simp [x, hα0],
    fun g hg => hx_sol.hasDerivAt_of_mem_Ioo hg,
    fun y hy hy0 => IsSolOn.unique hU_tube hsub_all ⟨by norm_num, hb_lo⟩ hy hx_sol (hy0.trans (by simp [x, hα0]))⟩

/-- **端到端构造全局 `StripData`（绝不假设全局 ODE 解存在！）**：
    仅需以下两项精确剩余外部条件：
    1. `havoid`：向前部分管内解不触碰下界 `tubeLo`（任何严格内管 `innerSlice ε` 或下障碍均足以推出）；
    2. `hslope`：解在 `[-X - 0.001, G + 0.001]` 上满足 `0 < 1 + odeR U g (x g)`
       （如 `odeR_one_add_neg_in_innerSlice_001` 所证，此项不可由 `innerSlice 0.01` 自动推出）。
    即在 Lean 内核内构造覆盖 `[-X - 0.001, G + 0.001]` 的真实 `S : StripData` 实例，
    并自动获得中央门 `(Z, C)` 对齐与整段 `[-X, G]` 的门标签差恒等式！ -/
theorem exists_global_central_stripData_of_ODE {U X x₀ G : ℝ}
    (hU : U ∈ Icc (1.5934 : ℝ) 1.5936)
    (hX : X ∈ Ioo (0 : ℝ) 1) (hcosX : Real.cos X = X)
    (hx₀ : x₀ ∈ Ioo (0.875 : ℝ) 0.879)
    (hXG : -X < G) (hG_hi : G ≤ -0.282)
    (havoid : ∀ t ∈ Ico (-X) (G + 0.002), ∀ f, IsSolOn U (-X) t f → f (-X) = x₀ → f t ≠ tubeLo t)
    (hslope : ∀ f, IsSolOn U (-X - 0.002) (G + 0.002) f → f (-X) = x₀ →
      ∀ g ∈ Icc (-X - 0.001) (G + 0.001), 0 < 1 + odeR U g (f g)) :
    ∃ S : StripData,
      S.lo = -X - 0.001 ∧
      S.hi = G + 0.001 ∧
      S.x (-X) = x₀ ∧
      (∀ g ∈ Icc S.lo S.hi, S.x' g = odeR U g (S.x g)) ∧
      (∀ g ∈ Icc S.lo S.hi, S.x g ∈ strictTube g) ∧
      S.rail 1 (-X) = centralC X ∧
      S.rail (-1) (-X) = centralZ ∧
      (∀ g ∈ Icc (-X) G,
        labelTop X (S.arcLen 1 (-X)) g - labelBot (S.arcLen (-1) (-X)) g =
          dist (S.rail 1 g) (S.rail (-1) g) ∧
        |labelTop X (S.arcLen 1 (-X)) g - labelBot (S.arcLen (-1) (-X)) g| =
          dist (S.rail 1 g) (S.rail (-1) g)) := by
  have hXb : X ∈ Ioo (0.7390 : ℝ) 0.7395 := dottie_X_bounds hX hcosX
  have hU_tube : U ∈ Icc (1.59 : ℝ) 1.60 := ⟨by linarith [hU.1], by linarith [hU.2]⟩
  obtain ⟨x, hx_sol, hx0, hx_dat, _⟩ :=
    exists_central_ode_on_Icc_of_forward_avoid hU hX hcosX hx₀ (by linarith) (by linarith) havoid
  have hsub_ext : Icc (-X - 0.001) (G + 0.001) ⊆ Ioo (-X - 0.002) (G + 0.002) := fun g hg =>
    ⟨by linarith [hg.1], by linarith [hg.2]⟩
  have hX_in_Ioo : -X ∈ Ioo (-X - 0.002) (G + 0.002) := ⟨by norm_num, by linarith⟩
  have hwidth : (G + 0.001) - (-X - 0.001) < 0.46 := by linarith [hXb.2]
  have hx_strict : ∀ g ∈ Ioo (-X - 0.002) (G + 0.002), x g ∈ strictTube g := by
    intro g hg
    have hg_icc : g ∈ Icc (-X - 0.002) (G + 0.002) := Ioo_subset_Icc_self hg
    have hm := hx_sol.2.1 g hg_icc
    have hlo_ne : x g ≠ tubeLo g := by
      rcases le_or_gt g (-X) with hle | hgt
      · have hgb : g ∈ Icc (-0.742 : ℝ) (-0.736) := ⟨by linarith [hg.1, hXb.2], by linarith [hle, hXb.1]⟩
        obtain ⟨α, hα0, hα_props, hα_deriv, _, _⟩ := odeR_local_existsUnique_at_central hU hX hcosX hx₀
        have hα_l : IsSolOn U (-X - 0.002) (-X) α :=
          ⟨fun z hz => (hα_deriv z ⟨hz.1, by linarith [hz.2]⟩).continuousWithinAt.mono (Icc_subset_Icc_right (by norm_num)),
           fun z hz => (hα_props z ⟨hz.1, by linarith [hz.2]⟩).2.1,
           fun z hz => (hα_deriv z ⟨hz.1, by linarith [hz.2]⟩).mono (Icc_subset_Icc_right (by norm_num))⟩
        have hsub_l : Icc (-X - 0.002) (-X) ⊆ Icc (-0.75 : ℝ) (-0.28) := fun z hz =>
          ⟨by linarith [hz.1, hXb.2], by linarith [hz.2, hXb.1]⟩
        have heq := IsSolOn.unique hU_tube hsub_l ⟨by norm_num, le_rfl⟩
          (hx_sol.mono (Icc_subset_Icc_right (by linarith))) hα_l (hx0.trans hα0.symm)
        have hbox := (hα_props g ⟨hg.1.le, by linarith [hle]⟩).1
        rw [heq ⟨hg.1.le, hle⟩]
        unfold tubeLo
        have h1 : (0.55 : ℝ) < α g := by linarith [hbox.1]
        have h2 : (0.30 : ℝ) - 0.7 * g < α g := by linarith [hbox.1, hgb.1]
        exact (max_lt h1 h2).ne'
      · exact havoid g ⟨hgt.le, hg.2⟩ x (hx_sol.mono (Icc_subset_Icc (by norm_num) hg.2.le)) hx0
    have hhi_ne : x g < 0.89 := by
      rcases le_or_gt g (-X) with hle | hgt
      · have hgb : g ∈ Icc (-0.742 : ℝ) (-0.736) := ⟨by linarith [hg.1, hXb.2], by linarith [hle, hXb.1]⟩
        obtain ⟨α, hα0, hα_props, hα_deriv, _, _⟩ := odeR_local_existsUnique_at_central hU hX hcosX hx₀
        have hα_l : IsSolOn U (-X - 0.002) (-X) α :=
          ⟨fun z hz => (hα_deriv z ⟨hz.1, by linarith [hz.2]⟩).continuousWithinAt.mono (Icc_subset_Icc_right (by norm_num)),
           fun z hz => (hα_props z ⟨hz.1, by linarith [hz.2]⟩).2.1,
           fun z hz => (hα_deriv z ⟨hz.1, by linarith [hz.2]⟩).mono (Icc_subset_Icc_right (by norm_num))⟩
        have hsub_l : Icc (-X - 0.002) (-X) ⊆ Icc (-0.75 : ℝ) (-0.28) := fun z hz =>
          ⟨by linarith [hz.1, hXb.2], by linarith [hz.2, hXb.1]⟩
        have heq := IsSolOn.unique hU_tube hsub_l ⟨by norm_num, le_rfl⟩
          (hx_sol.mono (Icc_subset_Icc_right (by linarith))) hα_l (hx0.trans hα0.symm)
        have hbox := (hα_props g ⟨hg.1.le, by linarith [hle]⟩).1
        rw [heq ⟨hg.1.le, hle⟩]
        linarith [hbox.2]
      · have hsub_all : Icc (-X - 0.002) (G + 0.002) ⊆ Icc (-0.75 : ℝ) (-0.28) := fun z hz =>
          ⟨by linarith [hz.1, hXb.2], by linarith [hz.2, hG_hi]⟩
        have hdec := hx_sol.strictAntiOn hU_tube hsub_all ⟨by norm_num, by linarith⟩ hg_icc hgt
        rw [hx0] at hdec
        linarith [hx₀.2]
    exact ⟨lt_of_le_of_ne hm.1 (Ne.symm hlo_ne), hhi_ne⟩
  have hden_ne : ∀ g ∈ Ioo (-X - 0.002) (G + 0.002), odeDen U g (x g) ≠ 0 := fun g hg =>
    odeDen_ne_zero_on_admissibleTube hU_tube
      ⟨by linarith [hg.1, hXb.2], by linarith [hg.2, hG_hi]⟩
      (hx_sol.2.1 g (Ioo_subset_Icc_self hg))
  let S := mkCentralStripDataOfODE (U := U) (X := X)
    (lo' := -X - 0.002) (hi' := G + 0.002) (lo := -X - 0.001) (hi := G + 0.001) (x := x)
    hX.1 hsub_ext hX_in_Ioo hwidth
    (fun g hg => by linarith [(tubeLo_ge_055 g), (hx_strict g hg).1])
    (fun g hg => (hx_strict g hg).2)
    hden_ne
    (hslope x hx_sol hx0)
    hx_dat
  have hr0 : S.r (-X) = X / S.x (-X) := by
    simp [S, mkCentralStripDataOfODE, mkStripDataOfODE, mkStripDataOfX, centralR0]
  have hO0 : S.O (-X) = (Real.cos (Real.pi / 2 - X) - S.r (-X) * S.c (-X)) • eVec (-X) := by
    simp [S, mkCentralStripDataOfODE, mkStripDataOfODE, mkStripDataOfX, centralO0, centralR0, StripData.c]
  have hX_in_S : -X ∈ Icc S.lo S.hi :=
    ⟨by change -X - 0.001 ≤ -X; linarith, by change -X ≤ G + 0.001; linarith⟩
  have halign := S.central_init_align (u := S.arcLen 1 (-X)) (v := S.arcLen (-1) (-X))
    hX_in_S hcosX hX.1.le hr0 hO0 (S.arcLen_self 1 (-X)) (S.arcLen_self (-1) (-X))
  have hgate := S.gate_label_diff_identity_on_Icc
    (u := S.arcLen 1 (-X)) (v := S.arcLen (-1) (-X)) (X := X)
    (a := -X) (b := G) (g₀ := -X)
    (fun g hg => ⟨by change -X - 0.001 ≤ g; linarith [hg.1], by change g ≤ G + 0.001; linarith [hg.2]⟩)
    ⟨le_rfl, hXG.le⟩
    halign.2.2.1
    (fun g hg => S.hasDerivAt_arcLen hX_in_S
      ⟨by change -X - 0.001 < g; linarith [hg.1], by change g < G + 0.001; linarith [hg.2]⟩)
    (fun g hg => S.hasDerivAt_arcLen hX_in_S
      ⟨by change -X - 0.001 < g; linarith [hg.1], by change g < G + 0.001; linarith [hg.2]⟩)
  exact ⟨S, rfl, rfl, hx0, fun _ _ => rfl, fun g hg => hx_strict g (hsub_ext hg),
    halign.1, halign.2.1, fun g hg => ⟨(hgate g hg).2.1, (hgate g hg).2.2⟩⟩

/-- **下障碍函数版全局 `StripData` 构造定理**：
    用具体可验证的下障碍微分不等式 `lo' < odeR U g (lo g)` 直接消去 `havoid`，
    仅保留 `hslope : ∀ g ∈ [-X - 0.001, G + 0.001], ∀ x ∈ [lo g, x₀], 0 < 1 + odeR U g x`
    这一逐点解析不等式（彻底摆脱对未知解 `f` 的量词依赖）！ -/
theorem exists_global_central_stripData_of_ODE_and_barrier
    {U X x₀ G : ℝ} {lo lo' : ℝ → ℝ}
    (hU : U ∈ Icc (1.5934 : ℝ) 1.5936)
    (hX : X ∈ Ioo (0 : ℝ) 1) (hcosX : Real.cos X = X)
    (hx₀ : x₀ ∈ Ioo (0.875 : ℝ) 0.879)
    (hXG : -X < G) (hG_hi : G ≤ -0.282)
    (hlo_gt : ∀ g ∈ Icc (-X) (G + 0.002), tubeLo g < lo g)
    (hlo_init : lo (-X) < x₀)
    (hlo_deriv : ∀ g ∈ Icc (-X) (G + 0.002), HasDerivAt lo (lo' g) g)
    (hlo_bar : ∀ g ∈ Icc (-X) (G + 0.002), lo' g < odeR U g (lo g))
    (hslope_bar : ∀ g ∈ Icc (-X - 0.001) (G + 0.001),
      ∀ x ∈ Icc (if g ≤ -X then 0.869 else lo g) (if g ≤ -X then 0.885 else x₀),
      0 < 1 + odeR U g x) :
    ∃ S : StripData,
      S.lo = -X - 0.001 ∧
      S.hi = G + 0.001 ∧
      S.x (-X) = x₀ ∧
      (∀ g ∈ Icc S.lo S.hi, S.x' g = odeR U g (S.x g)) ∧
      (∀ g ∈ Icc (-X) G, lo g < S.x g ∧ S.x g ≤ x₀) ∧
      S.rail 1 (-X) = centralC X ∧
      S.rail (-1) (-X) = centralZ := by
  have hXb : X ∈ Ioo (0.7390 : ℝ) 0.7395 := dottie_X_bounds hX hcosX
  have hU_tube : U ∈ Icc (1.59 : ℝ) 1.60 := ⟨by linarith [hU.1], by linarith [hU.2]⟩
  have hsub_all : Icc (-X - 0.002) (G + 0.002) ⊆ Icc (-0.75 : ℝ) (-0.28) := fun g hg =>
    ⟨by linarith [hg.1, hXb.2], by linarith [hg.2, hG_hi]⟩
  have hx₀_strict : x₀ ∈ strictTube (-X) := by
    unfold strictTube tubeLo
    exact ⟨max_lt (by linarith [hx₀.1]) (by linarith [hx₀.1, hXb.2]), by linarith [hx₀.2]⟩
  obtain ⟨β, hβ, hβ0, hβ_bar, hβ_uniq⟩ :=
    odeR_extend_right_of_lower_barrier hU_tube hsub_all ⟨by norm_num, by linarith⟩ hx₀_strict
      hlo_gt hlo_init hlo_deriv hlo_bar
  have havoid : ∀ t ∈ Ico (-X) (G + 0.002), ∀ f, IsSolOn U (-X) t f → f (-X) = x₀ → f t ≠ tubeLo t := by
    intro t ht f hf hf0
    have hsub_t : Icc (-X) t ⊆ Icc (-0.75 : ℝ) (-0.28) := fun z hz => hsub_all ⟨by linarith [hz.1], hz.2.trans ht.2.le⟩
    have heq := IsSolOn.unique hU_tube hsub_t ⟨le_rfl, ht.1⟩ hf (hβ.mono (Icc_subset_Icc_right ht.2.le)) (hf0.trans hβ0.symm)
    rw [heq ⟨ht.1, le_rfl⟩]
    linarith [(hβ_bar t ⟨ht.1, ht.2.le⟩).1, hlo_gt t ⟨ht.1, ht.2.le⟩]
  have hslope : ∀ f, IsSolOn U (-X - 0.002) (G + 0.002) f → f (-X) = x₀ →
      ∀ g ∈ Icc (-X - 0.001) (G + 0.001), 0 < 1 + odeR U g (f g) := by
    intro f hf hf0 g hg
    apply hslope_bar g hg (f g)
    split_ifs with hle
    · obtain ⟨α, hα0, hα_props, hα_deriv, _, _⟩ := odeR_local_existsUnique_at_central hU hX hcosX hx₀
      have hα_l : IsSolOn U (-X - 0.002) (-X) α :=
        ⟨fun z hz => (hα_deriv z ⟨hz.1, by linarith [hz.2]⟩).continuousWithinAt.mono (Icc_subset_Icc_right (by norm_num)),
         fun z hz => (hα_props z ⟨hz.1, by linarith [hz.2]⟩).2.1,
         fun z hz => (hα_deriv z ⟨hz.1, by linarith [hz.2]⟩).mono (Icc_subset_Icc_right (by norm_num))⟩
      have hsub_l : Icc (-X - 0.002) (-X) ⊆ Icc (-0.75 : ℝ) (-0.28) := fun z hz =>
        hsub_all ⟨hz.1, by linarith [hz.2]⟩
      have heq := IsSolOn.unique hU_tube hsub_l ⟨by norm_num, le_rfl⟩
        (hf.mono (Icc_subset_Icc_right (by linarith))) hα_l (hf0.trans hα0.symm)
      rw [heq ⟨by linarith [hg.1], hle⟩]
      exact (hα_props g ⟨by linarith [hg.1], by linarith [hle]⟩).1
    · push Not at hle
      have hsub_r : Icc (-X) (G + 0.002) ⊆ Icc (-0.75 : ℝ) (-0.28) := fun z hz =>
        hsub_all ⟨by linarith [hz.1], hz.2⟩
      have heq := IsSolOn.unique hU_tube hsub_r ⟨le_rfl, by linarith⟩
        (hf.mono (Icc_subset_Icc_left (by norm_num))) hβ (hf0.trans hβ0.symm)
      rw [heq ⟨hle.le, by linarith [hg.2]⟩]
      exact ⟨(hβ_bar g ⟨hle.le, by linarith [hg.2]⟩).1.le, (hβ_bar g ⟨hle.le, by linarith [hg.2]⟩).2⟩
  obtain ⟨S, hlo_eq, hhi_eq, hx0_eq, hxp_eq, hS_strict, hC, hZ, _⟩ :=
    exists_global_central_stripData_of_ODE hU hX hcosX hx₀ hXG hG_hi havoid hslope
  have hS_bar : ∀ g ∈ Icc (-X) G, lo g < S.x g ∧ S.x g ≤ x₀ := by
    intro g hg
    have hsub_r : Icc (-X) G ⊆ Icc (-0.75 : ℝ) (-0.28) := fun z hz =>
      hsub_all ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hSx_sol : IsSolOn U (-X) G S.x := by
      refine ⟨fun z hz => (S.hd_x z ⟨by rw [hlo_eq]; linarith [hz.1], by rw [hhi_eq]; linarith [hz.2]⟩).continuousAt.continuousWithinAt,
              fun z hz => strictTube_subset_admissibleSlice z
                (hS_strict z ⟨by rw [hlo_eq]; linarith [hz.1], by rw [hhi_eq]; linarith [hz.2]⟩),
              fun z hz => ?_⟩
      have hmem : z ∈ Icc S.lo S.hi := ⟨by rw [hlo_eq]; linarith [hz.1], by rw [hhi_eq]; linarith [hz.2]⟩
      have hd := S.hd_x z hmem
      rw [hxp_eq z hmem] at hd
      exact hd.hasDerivWithinAt
    have heq := IsSolOn.unique hU_tube hsub_r ⟨le_rfl, hXG.le⟩ hSx_sol
      (hβ.mono (Icc_subset_Icc_right (by linarith))) (hx0_eq.trans hβ0.symm)
    rw [heq hg]
    exact hβ_bar g ⟨hg.1, by linarith [hg.2]⟩
  exact ⟨S, hlo_eq, hhi_eq, hx0_eq, hxp_eq, hS_bar, hC, hZ⟩

/-! ## 8. 公理审计 -/

#print axioms admissibleSlice_eq_Icc
#print axioms tubeLo_ge_055
#print axioms tubeLo_lipschitz
#print axioms tubeLo_continuous
#print axioms odeR_bounds_on_admissibleTube
#print axioms odeNum_pos_on_admissibleTube
#print axioms odeR_neg_on_admissibleTube
#print axioms odeR_one_add_neg_in_innerSlice_001
#print axioms IsSolOn.hasDerivAt_of_mem_Ioo
#print axioms IsSolOn.mono
#print axioms IsSolOn.congr
#print axioms IsSolOn.unique
#print axioms IsSolOn.abs_sub_le
#print axioms IsSolOn.strictAntiOn
#print axioms isSolOn_self
#print axioms IsSolOn.glue
#print axioms uniformStep_pos
#print axioms localBox_subset_admissibleSlice
#print axioms odeR_uniform_local_step
#print axioms odeR_uniform_local_step_default
#print axioms odeR_local_step_of_strictTube
#print axioms isSolOn_close_right
#print axioms isSolOn_close_left
#print axioms odeR_maximal_right_or_hits_boundary
#print axioms odeR_maximal_left_or_hits_boundary
#print axioms odeR_maximal_Icc_or_hits_boundary
#print axioms odeR_extend_right_of_not_hit_tubeLo
#print axioms odeR_extend_right_of_strictInner
#print axioms odeR_extend_Icc_of_strictInner
#print axioms odeR_extend_right_of_lower_barrier
#print axioms exists_central_ode_on_Icc_of_forward_avoid
#print axioms exists_global_central_stripData_of_ODE
#print axioms exists_global_central_stripData_of_ODE_and_barrier

end
end Lean15I
end DT

