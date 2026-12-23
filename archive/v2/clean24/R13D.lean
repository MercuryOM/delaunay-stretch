import Combined
import StripGateBridge
import R12K
import Mathlib.Analysis.Calculus.MeanValue

open Filter Topology Metric Set Real
open scoped RealInnerProductSpace Classical

namespace DT
namespace Lean13D
noncomputable section

/-!
# Lean13D：`DT.Regular` 的完整形式化、局部有限族拼接、反例与实际重复结构对接

本模块仅只读依赖既有 `.olean`（`Combined`、`StripGateBridge`、`R12K` 及 Mathlib），
在独立命名空间 `DT.Lean13D` 内严格完成以下六部分形式化（零 `sorry`/`admit`/`native_decide`/自定义公理）：

1. **`DT.Regular` 的基础结构、孤立点、有限集与相似/镜像不变性**：
   - `regular_iff_abs`（对称绝对值等价刻画）、`regular_mono_exc`、`regular_mono_set`、`regular_of_local`；
   - `regular_of_isolated_pt`、`regular_finite`、`regular_finset`；
   - 放缩等距/相似不变性：`regular_similar`（任意 `DT.Similar`）、`regular_simIter`（`GlobalEmptyCircle.simIter`）、
     `regular_simIter_of_step`（由单步 `simStep` 标签伸缩归纳推出任意 `j` 层）、`regular_mirrorX`（镜像对称与反号标签）。
2. **分段光滑单射弧 → 局部 `1 + ε` 界与 `DT.Regular`**：
   - 核心 1D 微分中值引理 `local_near_unit_of_nonzero_speed`（仅需 `v t₀ ≠ 0`、`ContinuousAt v t₀` 与逐点导数界 `|ld t| ≤ ‖v t‖`，无需 `C²` 或 `ld` 连续性）及 `local_near_unit_of_continuous_label_deriv`（仅在 `t₀` 处要求 `|ld t₀| ≤ ‖v t₀‖` 与 `ContinuousAt ld t₀`）；
   - 紧区间单射参数局部化 `nhds_preimage_of_injOn_Icc`；
   - 单段光滑单射弧 `regular_smooth_arc`、有限断点分段光滑单射弧 `regular_piecewise_smooth_arc`、显式严格递增分划 `regular_partition_smooth_arc`。
3. **局部有限族（允许在紧闭例外集 `A` 处聚集）、`GeoRay` 保护射线与可数紧例外集拼接**：
   - `regular_of_locallyFinite_cover`（只需 `IsClosed A`、在 `K \ A` 上局部有限、各分片闭且分片交集落入 `A`）；
   - 推论：`regular_of_global_locallyFinite`、`regular_finite_iUnion`、`regular_union_closed`、`regular_union_isolated`；
   - 任意几何递减保护射线 `R : DT.GeoRay`（含退化情形）的孤立点分离 `geoRay_pt_isolated` 与 `regular_geoRay`，以及有限射线系统 `regular_raySystem`。
4. **对接实际几何对象（`CircleChart` 圆弧与 `StripData` 条带上下轨）**：
   - 任意 `F : CircleChart`（`r - l < 2π`）：自动证明 `hasDerivAt_circleChart_atAngle`、`injOn_circleChart_atAngle`、`regular_circleArc`；
     特化得到完整中央圆弧 `regular_central_arc_full`（光滑穿过纵轴中点 `(0, 1)`，例外集仅 `{C, mirrorX C}`）与换向圆弧 `regular_switch_arc`；
   - 任意 `S : StripData`（`SameStrip` / `StripGateBridge`）：**自动证明**非零连续速度 `StripData.norm_rail_deriv`、`StripData.continuousOn_rail_deriv` 与**全局单射性** `StripData.injOn_rail`（无需额外假设 `InjOn`），直接导出上下轨 `StripData.regular_rail_top` / `StripData.regular_rail_bot` 及有限多段条带链拼接 `regular_strip_chain`。
5. **推进到实际重复结构 `rightArm` / `fullConfig` 并接入 `DT.sharp_from_geometry` 与 `DT.sharp_adjacent`**：
   - 构造自相似例外集 `rightArmExc` / `fullConfigExc`，直接证明紧性（借 `R12K.isCompact_fullConfig`）、可数性与包含关系；
   - 证明自相似塔在 `{E}` 外（及双臂在 `{E, mirrorX E}` 外）的局部有限性；
   - **有限偏移层不相交归约**：由径向带 `Rmin * m ≤ dist E z ≤ Rmax * m` 与 `Rcore * m ≤ dist E z` 自动消除一切远层交集；
     在本构型具体参数区间（`0.036 < k < 0.038, Rmin = 1.35, Rmax = 987, Rcore = 33.4`）下，证明层间仅需检验 `d ∈ {1, 2}`，核心与层间仅需检验 `j ∈ {0, 1}`，其余全部自动空交；
   - 实际模板 `TemplateSpec`（上下轨 + 换向弧 + 三条 `GeoRay` + 有限附加点）装配为 `T0` 的紧性、可数紧例外集与 `DT.Regular`；
   - 双臂总装 `fullConfig_regular_bundle`（同时保留中央弧在 `(0, 1)` 与轴向柱 `Z` 非基点处的正则性，不强行将其塞入 `A`），直接接入 `DT.sharp_from_geometry` 与 `DT.sharp_adjacent`。
6. **五组反例定理（负测试，逐条验证核心前提的不可省略性）**：
   - `counterexample_corner_fails_regular`（90° 折角未入 `A`）；
   - `counterexample_cusp_zero_speed_fails_regular`（`C^∞` 全局单射尖点 `γ(t) = (t^2, t^3)`，满足处处 `|l'(t)| ≤ ‖γ'(t)‖`，仅违背 `v(0) ≠ 0`）；
   - `counterexample_self_intersection_fails_regular`（非单射自交曲线）；
   - `counterexample_nonclosed_exc_fails_regular`（可数但非闭例外集 `A`）；
   - `counterexample_nonlocallyfinite_fails_regular`（非局部有限闭族聚集）。
-/

/-! ## 第一部分：`DT.Regular` 的基础结构、孤立点与相似/镜像不变性 -/

/-- `DT.Regular K A h` 等价于对称绝对值形式 `|h y - h x| ≤ (1 + e) * dist x y`。 -/
theorem regular_iff_abs {K A : Set P} {h : P → ℝ} :
    Regular K A h ↔
      ∀ p ∈ K, p ∉ A → ∀ e : ℝ, 0 < e →
        ∃ V ∈ 𝓝 p, ∀ x ∈ K, ∀ y ∈ K, x ∈ V → y ∈ V →
          |h y - h x| ≤ (1 + e) * dist x y := by
  constructor
  · intro hreg p hp hpA e he
    obtain ⟨V, hV, hbound⟩ := hreg p hp hpA e he
    refine ⟨V, hV, fun x hx y hy hxV hyV => ?_⟩
    rw [abs_le]
    refine ⟨?_, hbound x hx y hy hxV hyV⟩
    have hswap := hbound y hy x hx hyV hxV
    rw [dist_comm] at hswap
    linarith
  · intro habs p hp hpA e he
    obtain ⟨V, hV, hbound⟩ := habs p hp hpA e he
    exact ⟨V, hV, fun x hx y hy hxV hyV => (le_abs_self _).trans (hbound x hx y hy hxV hyV)⟩

/-- 例外集单调性：扩大例外集保持 `DT.Regular`。 -/
theorem regular_mono_exc {K A₁ A₂ : Set P} {h : P → ℝ}
    (hsub : A₁ ⊆ A₂) (hreg : Regular K A₁ h) : Regular K A₂ h :=
  fun p hp hpA₂ e he => hreg p hp (fun h1 => hpA₂ (hsub h1)) e he

/-- 点集单调性：缩小点集保持 `DT.Regular`。 -/
theorem regular_mono_set {K₁ K₂ A : Set P} {h : P → ℝ}
    (hsub : K₁ ⊆ K₂) (hreg : Regular K₂ A h) : Regular K₁ A h := by
  intro p hp hpA e he
  obtain ⟨V, hV, hbound⟩ := hreg p (hsub hp) hpA e he
  exact ⟨V, hV, fun x hx y hy hxV hyV => hbound x (hsub hx) y (hsub hy) hxV hyV⟩

/-- 局部化原理：若对每个 `p ∈ K \ A` 均存在邻域 `U` 使 `K ∩ U ⊆ K'` 且 `Regular K' A h`，则 `Regular K A h`。 -/
theorem regular_of_local {K A : Set P} {h : P → ℝ}
    (hloc : ∀ p ∈ K, p ∉ A → ∃ K' : Set P, ∃ U ∈ 𝓝 p, K ∩ U ⊆ K' ∧ Regular K' A h) :
    Regular K A h := by
  intro p hp hpA e he
  obtain ⟨K', U, hU, hsub, hreg'⟩ := hloc p hp hpA
  have hp' : p ∈ K' := hsub ⟨hp, mem_of_mem_nhds hU⟩
  obtain ⟨V, hV, hbound⟩ := hreg' p hp' hpA e he
  refine ⟨U ∩ V, Filter.inter_mem hU hV, fun x hx y hy hxUV hyUV => ?_⟩
  exact hbound x (hsub ⟨hx, hxUV.1⟩) y (hsub ⟨hy, hyUV.1⟩) hxUV.2 hyUV.2

/-- 孤立点处的局部 `1 + e` 条件对任意标签函数 `h` 无条件成立。 -/
theorem regular_at_isolated_pt {K : Set P} {h : P → ℝ} {p : P}
    (hiso : ∃ V ∈ 𝓝 p, ∀ x ∈ K, x ∈ V → x = p) :
    ∀ e : ℝ, 0 < e →
      ∃ V ∈ 𝓝 p, ∀ x ∈ K, ∀ y ∈ K, x ∈ V → y ∈ V →
        h y - h x ≤ (1 + e) * dist x y := by
  intro e he
  obtain ⟨V, hV, honly⟩ := hiso
  refine ⟨V, hV, fun x hx y hy hxV hyV => ?_⟩
  rw [honly x hx hxV, honly y hy hyV, sub_self, dist_self, mul_zero]

/-- 若 `K \ A` 中的每一点均为 `K` 的孤立点，则对任意 `h` 恒有 `DT.Regular K A h`。 -/
theorem regular_of_isolated {K A : Set P} {h : P → ℝ}
    (hiso : ∀ p ∈ K, p ∉ A → ∃ V ∈ 𝓝 p, ∀ x ∈ K, x ∈ V → x = p) :
    Regular K A h :=
  fun p hp hpA => regular_at_isolated_pt (hiso p hp hpA)

/-- 任意有限点集 `F : Set P` 对任意标签 `h` 恒有 `DT.Regular F ∅ h`。 -/
theorem regular_finite {F : Set P} (hfin : F.Finite) (h : P → ℝ) :
    Regular F ∅ h := by
  apply regular_of_isolated
  intro p _ _
  have hclosed : IsClosed (F \ {p}) := (hfin.sdiff).isClosed
  refine ⟨(F \ {p})ᶜ, hclosed.isOpen_compl.mem_nhds (by simp), fun x hx hxV => ?_⟩
  by_contra hne
  exact hxV ⟨hx, hne⟩

/-- 任意 `Finset P` 对任意标签 `h` 恒有 `DT.Regular (S : Set P) ∅ h`。 -/
theorem regular_finset (S : Finset P) (h : P → ℝ) :
    Regular (S : Set P) ∅ h :=
  regular_finite S.finite_toSet h

/-- 通用放缩同胚不变性：若 `g` 满足 `dist (g x) (g y) = c * dist x y`（`c > 0`），
    且 `g` 具有连续逆（或为双射放缩），标签满足 `|h (g y) - h (g x)| = c * |h y - h x|`，
    则 `DT.Regular K A h → DT.Regular (g '' K) (g '' A) h`。 -/
theorem regular_of_scale_bijection {K A : Set P} {h : P → ℝ}
    {g ginv : P → P} {c : ℝ} (hc : 0 < c)
    (hleft : ∀ x, ginv (g x) = x)
    (hcont_inv : Continuous ginv)
    (hdist : ∀ x y, dist (g x) (g y) = c * dist x y)
    (hlabel : ∀ x ∈ K, ∀ y ∈ K, |h (g y) - h (g x)| = c * |h y - h x|)
    (hreg : Regular K A h) :
    Regular (g '' K) (g '' A) h := by
  rw [regular_iff_abs] at hreg ⊢
  rintro _ ⟨p, hpK, rfl⟩ hpA e he
  have hp_notA : p ∉ A := fun h1 => hpA ⟨p, h1, rfl⟩
  obtain ⟨V, hV, hbound⟩ := hreg p hpK hp_notA e he
  have hpreV : ginv ⁻¹' V ∈ 𝓝 (g p) := by
    have hcontAt : ContinuousAt ginv (g p) := hcont_inv.continuousAt
    rw [ContinuousAt, hleft p] at hcontAt
    exact hcontAt hV
  refine ⟨ginv ⁻¹' V, hpreV, ?_⟩
  rintro _ ⟨x, hxK, rfl⟩ _ ⟨y, hyK, rfl⟩ hxV hyV
  have hxV' : x ∈ V := by simpa [mem_preimage, hleft x] using hxV
  have hyV' : y ∈ V := by simpa [mem_preimage, hleft y] using hyV
  rw [hlabel x hxK y hyK, hdist x y]
  have hle := hbound x hxK y hyK hxV' hyV'
  have := mul_le_mul_of_nonneg_left hle hc.le
  linarith

private lemma continuous_flip (a b : ℝ) : Continuous (flip a b) := by
  have heq : flip a b = fun z => WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then a * z 0 else b * z 1) := rfl
  rw [heq]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · change Continuous (fun z : P => a * z 0)
    exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ => ℝ) 0)
  · change Continuous (fun z : P => b * z 1)
    exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ => ℝ) 1)

private lemma continuous_mirrorX : Continuous mirrorX := by
  have heq : mirrorX = flip (-1) 1 := by
    funext z; apply PiLp.ext; intro i; fin_cases i <;> simp [mirrorX, flip]
  rw [heq]; exact continuous_flip (-1) 1

private lemma continuous_conjY : Continuous conjY := by
  have heq : conjY = flip 1 (-1) := by
    funext z; apply PiLp.ext; intro i; fin_cases i <;> simp [conjY, flip]
  rw [heq]; exact continuous_flip 1 (-1)

private lemma continuous_simStep (E : P) (k : ℝ) : Continuous (simStep E k) := by
  unfold simStep
  exact continuous_const.add ((continuous_conjY.comp (continuous_id.sub continuous_const)).const_smul k)

private lemma continuous_simIter (E : P) (k : ℝ) (j : ℕ) : Continuous (simIter E k j) :=
  (continuous_simStep E k).iterate j

/-- `DT.Similar` 下的 `DT.Regular` 精确不变性。 -/
theorem regular_similar {K A : Set P} {h : P → ℝ} (g : Similar)
    (hlabel : ∀ x ∈ K, ∀ y ∈ K, |h (g.f y) - h (g.f x)| = g.k * |h y - h x|)
    (hreg : Regular K A h) :
    Regular (g.f '' K) (g.f '' A) h := by
  let ginv : P → P := fun z => g.k⁻¹ • flip g.a g.b (z - g.c)
  have hleft : ∀ x, ginv (g.f x) = x := by
    intro x
    dsimp [ginv, Similar.f]
    rw [add_sub_cancel_left, flip_smul, flip_involutive g.ax g.byy, smul_smul,
      inv_mul_cancel₀ g.pos.ne', one_smul]
  have hcont_inv : Continuous ginv :=
    ((continuous_flip g.a g.b).comp (continuous_id.sub continuous_const)).const_smul g.k⁻¹
  exact regular_of_scale_bijection g.pos hleft hcont_inv g.scale hlabel hreg

/-- `GlobalEmptyCircle.simIter E k j` 下的 `DT.Regular` 精确不变性。 -/
theorem regular_simIter {K A : Set P} {h : P → ℝ} (E : P) {k : ℝ} (hk : 0 < k) (j : ℕ)
    (hlabel : ∀ x ∈ K, ∀ y ∈ K, |h (simIter E k j y) - h (simIter E k j x)| = k ^ j * |h y - h x|)
    (hreg : Regular K A h) :
    Regular (simIter E k j '' K) (simIter E k j '' A) h := by
  let g := (realSim E k hk).pow j
  have hf : ∀ z, g.f z = simIter E k j z := fun z => realSim_pow_f E hk j z
  have hk_eq : g.k = k ^ j := realSim_pow_k E hk j
  have himgK : g.f '' K = simIter E k j '' K := by ext z; simp [hf]
  have himgA : g.f '' A = simIter E k j '' A := by ext z; simp [hf]
  rw [← himgK, ← himgA]
  refine regular_similar g (fun x hx y hy => ?_) hreg
  rw [hf x, hf y, hk_eq]
  exact hlabel x hx y hy

/-- 由单步 `simStep E k` 在不变池 `pool` 上的标签伸缩（与 `DT.Window.labels` 同形）
    自动归纳推出任意 `j` 步的标签伸缩。 -/
theorem simIter_label_scale_of_step {pool : Set P} {h : P → ℝ} {E : P} {k : ℝ}
    (hcopies : ∀ x ∈ pool, simStep E k x ∈ pool)
    (hstep : ∀ x ∈ pool, ∀ y ∈ pool, |h (simStep E k y) - h (simStep E k x)| = k * |h y - h x|)
    (j : ℕ) :
    (∀ x ∈ pool, simIter E k j x ∈ pool) ∧
    (∀ x ∈ pool, ∀ y ∈ pool, |h (simIter E k j y) - h (simIter E k j x)| = k ^ j * |h y - h x|) := by
  induction j with
  | zero =>
    refine ⟨fun x hx => hx, fun x _ y _ => ?_⟩
    simp [simIter_zero]
  | succ n ih =>
    refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
    · rw [simIter_succ]; exact hcopies _ (ih.1 x hx)
    · rw [simIter_succ, simIter_succ, hstep _ (ih.1 x hx) _ (ih.1 y hy), ih.2 x hx y hy, pow_succ]
      ring

/-- 由单步 `simStep` 标签伸缩自动推出任意第 `j` 层模板的 `DT.Regular`。 -/
theorem regular_simIter_of_step {T0 A0 pool : Set P} {h : P → ℝ} (E : P) {k : ℝ} (hk : 0 < k)
    (hsub : T0 ⊆ pool)
    (hcopies : ∀ x ∈ pool, simStep E k x ∈ pool)
    (hstep : ∀ x ∈ pool, ∀ y ∈ pool, |h (simStep E k y) - h (simStep E k x)| = k * |h y - h x|)
    (hreg : Regular T0 A0 h) (j : ℕ) :
    Regular (simIter E k j '' T0) (simIter E k j '' A0) h := by
  have hsc := (simIter_label_scale_of_step hcopies hstep j).2
  exact regular_simIter E hk j (fun x hx y hy => hsc x (hsub hx) y (hsub hy)) hreg

/-- `mirrorX` 下的 `DT.Regular` 精确不变性（只需 `|h (mirrorX y) - h (mirrorX x)| = |h y - h x|`）。 -/
theorem regular_mirrorX {K A : Set P} {h : P → ℝ}
    (hlabel : ∀ x ∈ K, ∀ y ∈ K, |h (mirrorX y) - h (mirrorX x)| = |h y - h x|)
    (hreg : Regular K A h) :
    Regular (mirrorX '' K) (mirrorX '' A) h := by
  refine regular_of_scale_bijection (g := mirrorX) (ginv := mirrorX) (c := 1) zero_lt_one
    mirrorX_involutive continuous_mirrorX (fun x y => by rw [one_mul, mirrorX_dist])
    (fun x hx y hy => by rw [one_mul]; exact hlabel x hx y hy) hreg

/-- 反号镜像标签 `h (mirrorX z) = -h z` 特化版。 -/
theorem regular_mirrorX_neg {K A : Set P} {h : P → ℝ}
    (hneg : ∀ z ∈ K, h (mirrorX z) = -h z)
    (hreg : Regular K A h) :
    Regular (mirrorX '' K) (mirrorX '' A) h := by
  refine regular_mirrorX (fun x hx y hy => ?_) hreg
  rw [hneg x hx, hneg y hy]
  have : -h y - -h x = -(h y - h x) := by ring
  rw [this, abs_neg]

/-! ## 第二部分：分段光滑单射弧 → 局部 `1 + ε` 与 `DT.Regular` -/

/-- 核心一维微积分引理：若 `γ` 在 `(t₀ - r, t₀ + r)` 上可导且导数 `v` 在 `t₀` 处连续非零，
    且标签复合函数 `l` 在 `(t₀ - r, t₀ + r)` 上可导并满足逐点导数界 `|ld t| ≤ ‖v t‖`，
    则对任意 `e > 0`，存在 `δ ∈ (0, r)` 使所有 `t₁, t₂ ∈ (t₀ - δ, t₀ + δ)` 满足
    `|l t₂ - l t₁| ≤ (1 + e) * dist (γ t₂) (γ t₁)`。 -/
theorem local_near_unit_of_nonzero_speed
    {γ v : ℝ → P} {l ld : ℝ → ℝ} {t₀ r : ℝ} (hr : 0 < r)
    (hγ : ∀ t ∈ Ioo (t₀ - r) (t₀ + r), HasDerivAt γ (v t) t)
    (hv_cont : ContinuousAt v t₀)
    (hv_ne : v t₀ ≠ 0)
    (hl : ∀ t ∈ Ioo (t₀ - r) (t₀ + r), HasDerivAt l (ld t) t)
    (hbound : ∀ t ∈ Ioo (t₀ - r) (t₀ + r), |ld t| ≤ ‖v t‖) :
    ∀ e : ℝ, 0 < e →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧
        ∀ t₁ ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ t₂ ∈ Ioo (t₀ - δ) (t₀ + δ),
          |l t₂ - l t₁| ≤ (1 + e) * dist (γ t₂) (γ t₁) := by
  intro e he
  set v₀ : P := v t₀
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv_ne
  set η : ℝ := (e / (2 + e)) * ‖v₀‖
  have hη_pos : 0 < η := mul_pos (div_pos he (by linarith)) hv₀_pos
  have hη_lt : η < ‖v₀‖ := by
    have hfrac : e / (2 + e) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    calc
      η = (e / (2 + e)) * ‖v₀‖ := rfl
      _ < 1 * ‖v₀‖ := mul_lt_mul_of_pos_right hfrac hv₀_pos
      _ = ‖v₀‖ := one_mul _
  have hratio : ‖v₀‖ + η = (1 + e) * (‖v₀‖ - η) := by
    dsimp [η]
    have hden : (2 : ℝ) + e ≠ 0 := by linarith
    field_simp [hden]
    ring
  have hev : ∀ᶠ t in 𝓝 t₀, dist (v t) v₀ < η :=
    (Metric.tendsto_nhds.mp hv_cont.tendsto) η hη_pos
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp hev
  set δ : ℝ := min r δ₁
  have hδ_pos : 0 < δ := lt_min hr hδ₁_pos
  have hδ_le_r : δ ≤ r := min_le_left r δ₁
  have hδ_le_1 : δ ≤ δ₁ := min_le_right r δ₁
  refine ⟨δ, hδ_pos, hδ_le_r, fun t₁ ht₁ t₂ ht₂ => ?_⟩
  have hsub_r : Ioo (t₀ - δ) (t₀ + δ) ⊆ Ioo (t₀ - r) (t₀ + r) :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hv_close : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ‖v t - v₀‖ ≤ η := by
    intro t ht
    have hd : dist t t₀ < δ₁ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hlt := hδ₁ hd
    rw [dist_eq_norm] at hlt
    exact hlt.le
  -- 1. 弦长下界：对余项 g(t) = γ(t) - t • v₀ 应用微分中值不等式
  let g : ℝ → P := fun t => γ t - t • v₀
  have hg_deriv : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), HasDerivWithinAt g (v t - v₀) (Ioo (t₀ - δ) (t₀ + δ)) t := by
    intro t ht
    have h1 := hγ t (hsub_r ht)
    have h2 : HasDerivAt (fun s : ℝ => s • v₀) v₀ t := by
      simpa using (hasDerivAt_id' t).smul_const v₀
    exact (h1.sub h2).hasDerivWithinAt
  have hg_mvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hg_deriv hv_close (convex_Ioo _ _) ht₁ ht₂
  have hg_eq : g t₂ - g t₁ = (γ t₂ - γ t₁) - (t₂ - t₁) • v₀ := by
    dsimp [g]; rw [sub_smul]; abel
  rw [hg_eq, Real.norm_eq_abs] at hg_mvt
  have hrev_tri : ‖(t₂ - t₁) • v₀‖ - ‖γ t₂ - γ t₁‖ ≤ ‖(γ t₂ - γ t₁) - (t₂ - t₁) • v₀‖ := by
    have h1 := norm_sub_norm_le ((t₂ - t₁) • v₀) (γ t₂ - γ t₁)
    rw [norm_sub_rev ((t₂ - t₁) • v₀)] at h1
    exact h1
  have hsmul_norm : ‖(t₂ - t₁) • v₀‖ = |t₂ - t₁| * ‖v₀‖ := by
    rw [norm_smul, Real.norm_eq_abs]
  have hchord_lb : (‖v₀‖ - η) * |t₂ - t₁| ≤ dist (γ t₂) (γ t₁) := by
    rw [dist_eq_norm]
    linarith
  -- 2. 标签差上界：对 l 应用微分中值不等式
  have hl_deriv : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), HasDerivWithinAt l (ld t) (Ioo (t₀ - δ) (t₀ + δ)) t :=
    fun t ht => (hl t (hsub_r ht)).hasDerivWithinAt
  have hl_bound : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ‖ld t‖ ≤ ‖v₀‖ + η := by
    intro t ht
    rw [Real.norm_eq_abs]
    have hvt : ‖v t‖ ≤ ‖v₀‖ + η := by
      have htri := norm_add_le (v t - v₀) v₀
      rw [sub_add_cancel] at htri
      linarith [hv_close t ht]
    exact (hbound t (hsub_r ht)).trans hvt
  have hl_mvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hl_deriv hl_bound (convex_Ioo _ _) ht₁ ht₂
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hl_mvt
  -- 3. 联立消去 |t₂ - t₁|
  calc
    |l t₂ - l t₁| ≤ (‖v₀‖ + η) * |t₂ - t₁| := hl_mvt
    _ = (1 + e) * ((‖v₀‖ - η) * |t₂ - t₁|) := by rw [hratio]; ring
    _ ≤ (1 + e) * dist (γ t₂) (γ t₁) := mul_le_mul_of_nonneg_left hchord_lb (by linarith)

/-- 变体引理：若 `ld` 在 `t₀` 处连续且仅在单点 `t₀` 满足 `|ld t₀| ≤ ‖v t₀‖`（不要求邻域逐点 `|ld t| ≤ ‖v t‖`），
    同样推出局部 `1 + e` 界。 -/
theorem local_near_unit_of_continuous_label_deriv
    {γ v : ℝ → P} {l ld : ℝ → ℝ} {t₀ r : ℝ} (hr : 0 < r)
    (hγ : ∀ t ∈ Ioo (t₀ - r) (t₀ + r), HasDerivAt γ (v t) t)
    (hv_cont : ContinuousAt v t₀)
    (hv_ne : v t₀ ≠ 0)
    (hl : ∀ t ∈ Ioo (t₀ - r) (t₀ + r), HasDerivAt l (ld t) t)
    (hld_cont : ContinuousAt ld t₀)
    (hbound₀ : |ld t₀| ≤ ‖v t₀‖) :
    ∀ e : ℝ, 0 < e →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧
        ∀ t₁ ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ t₂ ∈ Ioo (t₀ - δ) (t₀ + δ),
          |l t₂ - l t₁| ≤ (1 + e) * dist (γ t₂) (γ t₁) := by
  intro e he
  set v₀ : P := v t₀
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv_ne
  set η : ℝ := (e / (2 + e)) * ‖v₀‖
  have hη_pos : 0 < η := mul_pos (div_pos he (by linarith)) hv₀_pos
  have hratio : ‖v₀‖ + η = (1 + e) * (‖v₀‖ - η) := by
    dsimp [η]
    have hden : (2 : ℝ) + e ≠ 0 := by linarith
    field_simp [hden]
    ring
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp
    ((Metric.tendsto_nhds.mp hv_cont.tendsto) η hη_pos)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp
    ((Metric.tendsto_nhds.mp hld_cont.tendsto) η hη_pos)
  set δ : ℝ := min r (min δ₁ δ₂)
  have hδ_pos : 0 < δ := lt_min hr (lt_min hδ₁_pos hδ₂_pos)
  refine ⟨δ, hδ_pos, min_le_left _ _, fun t₁ ht₁ t₂ ht₂ => ?_⟩
  have hsub_r : Ioo (t₀ - δ) (t₀ + δ) ⊆ Ioo (t₀ - r) (t₀ + r) :=
    fun t ht => ⟨by linarith [ht.1, min_le_left r (min δ₁ δ₂)],
      by linarith [ht.2, min_le_left r (min δ₁ δ₂)]⟩
  have hv_close : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ‖v t - v₀‖ ≤ η := by
    intro t ht
    have hd : dist t t₀ < δ₁ := by
      rw [Real.dist_eq, abs_lt]
      have hle : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hlt := hδ₁ hd
    rw [dist_eq_norm] at hlt
    exact hlt.le
  have hld_bound : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ‖ld t‖ ≤ ‖v₀‖ + η := by
    intro t ht
    have hd : dist t t₀ < δ₂ := by
      rw [Real.dist_eq, abs_lt]
      have hle : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hlt := hδ₂ hd
    rw [Real.dist_eq] at hlt
    rw [Real.norm_eq_abs]
    have htri : |ld t| ≤ |ld t - ld t₀| + |ld t₀| := by
      have := abs_add_le (ld t - ld t₀) (ld t₀); rwa [sub_add_cancel] at this
    linarith
  let g : ℝ → P := fun t => γ t - t • v₀
  have hg_deriv : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), HasDerivWithinAt g (v t - v₀) (Ioo (t₀ - δ) (t₀ + δ)) t := by
    intro t ht
    have h1 := hγ t (hsub_r ht)
    have h2 : HasDerivAt (fun s : ℝ => s • v₀) v₀ t := by
      simpa using (hasDerivAt_id' t).smul_const v₀
    exact (h1.sub h2).hasDerivWithinAt
  have hg_mvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hg_deriv hv_close (convex_Ioo _ _) ht₁ ht₂
  have hg_eq : g t₂ - g t₁ = (γ t₂ - γ t₁) - (t₂ - t₁) • v₀ := by
    dsimp [g]; rw [sub_smul]; abel
  rw [hg_eq, Real.norm_eq_abs] at hg_mvt
  have hrev_tri : ‖(t₂ - t₁) • v₀‖ - ‖γ t₂ - γ t₁‖ ≤ ‖(γ t₂ - γ t₁) - (t₂ - t₁) • v₀‖ := by
    have h1 := norm_sub_norm_le ((t₂ - t₁) • v₀) (γ t₂ - γ t₁)
    rw [norm_sub_rev ((t₂ - t₁) • v₀)] at h1
    exact h1
  have hsmul_norm : ‖(t₂ - t₁) • v₀‖ = |t₂ - t₁| * ‖v₀‖ := by
    rw [norm_smul, Real.norm_eq_abs]
  have hchord_lb : (‖v₀‖ - η) * |t₂ - t₁| ≤ dist (γ t₂) (γ t₁) := by
    rw [dist_eq_norm]; linarith
  have hl_mvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hl t (hsub_r ht)).hasDerivWithinAt) hld_bound (convex_Ioo _ _) ht₁ ht₂
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hl_mvt
  calc
    |l t₂ - l t₁| ≤ (‖v₀‖ + η) * |t₂ - t₁| := hl_mvt
    _ = (1 + e) * ((‖v₀‖ - η) * |t₂ - t₁|) := by rw [hratio]; ring
    _ ≤ (1 + e) * dist (γ t₂) (γ t₁) := mul_le_mul_of_nonneg_left hchord_lb (by linarith)

/-- 紧区间连续单射的参数局部化引理：
    若 `γ` 在 `[a, b]` 上连续且在 `t₀ ∈ [a, b]` 处单射（无其他参数映射到 `γ t₀`），
    则对任意 `δ > 0`，存在 `V ∈ 𝓝 (γ t₀)` 使 `γ([a, b]) ∩ V` 中的每一点必由 `(t₀ - δ, t₀ + δ) ∩ [a, b]` 映射而来。 -/
theorem nhds_preimage_of_injOn_Icc {γ : ℝ → P} {a b t₀ δ : ℝ}
    (hcont : ContinuousOn γ (Icc a b))
    (ht₀ : t₀ ∈ Icc a b)
    (hinj : ∀ t ∈ Icc a b, γ t = γ t₀ → t = t₀)
    (hδ : 0 < δ) :
    ∃ V ∈ 𝓝 (γ t₀), ∀ x ∈ γ '' Icc a b, x ∈ V →
      ∃ t ∈ Icc a b, γ t = x ∧ t ∈ Ioo (t₀ - δ) (t₀ + δ) := by
  let S : Set ℝ := Icc a b \ Ioo (t₀ - δ) (t₀ + δ)
  have hS_comp : IsCompact S := isCompact_Icc.diff isOpen_Ioo
  have himg_closed : IsClosed (γ '' S) :=
    (hS_comp.image_of_continuousOn (hcont.mono sdiff_subset)).isClosed
  have hnot_mem : γ t₀ ∉ γ '' S := by
    rintro ⟨t, ⟨htI, htNot⟩, hteq⟩
    have := hinj t htI hteq
    subst this
    exact htNot ⟨by linarith, by linarith⟩
  refine ⟨(γ '' S)ᶜ, himg_closed.isOpen_compl.mem_nhds hnot_mem, ?_⟩
  rintro x ⟨t, htI, rfl⟩ hxV
  by_cases ht_in : t ∈ Ioo (t₀ - δ) (t₀ + δ)
  · exact ⟨t, htI, rfl, ht_in⟩
  · exact (hxV ⟨t, ⟨htI, ht_in⟩, rfl⟩).elim

/-- 分段光滑单射弧主定理：
    设 `γ` 在 `[a, b]` 上连续且单射，`B : Set ℝ` 为有限断点集，在开集 `(a, b) \ B` 上
    `γ` 可导、速度 `v` 连续且非零，标签复合 `h ∘ γ` 满足 `|(h ∘ γ)'(t)| ≤ ‖v t‖`。
    令弧例外集 `E_arc := γ '' ((B ∩ Icc a b) ∪ {a, b})`，则 `E_arc` 有限且
    `DT.Regular (γ '' Icc a b) E_arc h`。 -/
theorem regular_piecewise_smooth_arc
    {γ v : ℝ → P} {h : P → ℝ} {ld : ℝ → ℝ} {a b : ℝ} {B : Set ℝ}
    (hB : B.Finite)
    (hcont : ContinuousOn γ (Icc a b))
    (hinj : InjOn γ (Icc a b))
    (hγ : ∀ t ∈ Ioo a b \ B, HasDerivAt γ (v t) t)
    (hv_cont : ∀ t ∈ Ioo a b \ B, ContinuousAt v t)
    (hv_ne : ∀ t ∈ Ioo a b \ B, v t ≠ 0)
    (hl : ∀ t ∈ Ioo a b \ B, HasDerivAt (h ∘ γ) (ld t) t)
    (hbound : ∀ t ∈ Ioo a b \ B, |ld t| ≤ ‖v t‖) :
    Regular (γ '' Icc a b) (γ '' ((B ∩ Icc a b) ∪ {a, b})) h := by
  rw [regular_iff_abs]
  rintro _ ⟨t₀, ht₀I, rfl⟩ hnotE e he
  have ht₀_notB : t₀ ∉ B := fun hBmem =>
    hnotE ⟨t₀, Or.inl ⟨hBmem, ht₀I⟩, rfl⟩
  have ht₀_nea : t₀ ≠ a := fun hEq =>
    hnotE ⟨t₀, Or.inr (Or.inl hEq), rfl⟩
  have ht₀_neb : t₀ ≠ b := fun hEq =>
    hnotE ⟨t₀, Or.inr (Or.inr hEq), rfl⟩
  have ht₀_open : t₀ ∈ Ioo a b \ B :=
    ⟨⟨lt_of_le_of_ne ht₀I.1 ht₀_nea.symm, lt_of_le_of_ne ht₀I.2 ht₀_neb⟩, ht₀_notB⟩
  have hopen : IsOpen (Ioo a b \ B) := isOpen_Ioo.sdiff hB.isClosed
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen t₀ ht₀_open
  have hIoo_sub : Ioo (t₀ - r) (t₀ + r) ⊆ Ioo a b \ B := by
    intro t ht
    apply hr_sub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨δ, hδ_pos, _, hnear⟩ := local_near_unit_of_nonzero_speed hr_pos
    (fun t ht => hγ t (hIoo_sub ht))
    (hv_cont t₀ ht₀_open)
    (hv_ne t₀ ht₀_open)
    (fun t ht => hl t (hIoo_sub ht))
    (fun t ht => hbound t (hIoo_sub ht))
    e he
  obtain ⟨V, hV, hpre⟩ := nhds_preimage_of_injOn_Icc hcont ht₀I
    (fun t ht hEq => hinj ht ht₀I hEq) hδ_pos
  refine ⟨V, hV, fun x hx y hy hxV hyV => ?_⟩
  obtain ⟨t₁, _, rfl, ht₁⟩ := hpre x hx hxV
  obtain ⟨t₂, _, rfl, ht₂⟩ := hpre y hy hyV
  rw [dist_comm]
  exact hnear t₁ ht₁ t₂ ht₂

/-- 单段光滑单射弧推论（无内部断点）：例外集仅为两端点 `{γ a, γ b}`。 -/
theorem regular_smooth_arc
    {γ v : ℝ → P} {h : P → ℝ} {ld : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn γ (Icc a b))
    (hinj : InjOn γ (Icc a b))
    (hγ : ∀ t ∈ Ioo a b, HasDerivAt γ (v t) t)
    (hv_cont : ContinuousOn v (Ioo a b))
    (hv_ne : ∀ t ∈ Ioo a b, v t ≠ 0)
    (hl : ∀ t ∈ Ioo a b, HasDerivAt (h ∘ γ) (ld t) t)
    (hbound : ∀ t ∈ Ioo a b, |ld t| ≤ ‖v t‖) :
    Regular (γ '' Icc a b) ({γ a, γ b} : Set P) h := by
  have hreg := regular_piecewise_smooth_arc (B := ∅) finite_empty hcont hinj
    (fun t ht => hγ t ht.1)
    (fun t ht => (hv_cont t ht.1).continuousAt (isOpen_Ioo.mem_nhds ht.1))
    (fun t ht => hv_ne t ht.1)
    (fun t ht => hl t ht.1)
    (fun t ht => hbound t ht.1)
  have hE : γ '' ((∅ ∩ Icc a b) ∪ {a, b}) = {γ a, γ b} := by
    ext z; simp
  rwa [hE] at hreg

/-- 显式严格递增有限分划 `s : Fin (m + 1) → ℝ` 上的分段光滑单射弧定理：
    每段 `(s i, s (i+1))` 光滑且速度连续非零，例外集为全部节点像 `γ '' Set.range s`。 -/
theorem regular_partition_smooth_arc
    {m : ℕ} {s : Fin (m + 1) → ℝ} (_hs : StrictMono s)
    {γ v : ℝ → P} {h : P → ℝ} {ld : ℝ → ℝ}
    (hcont : ContinuousOn γ (Icc (s 0) (s (Fin.last m))))
    (hinj : InjOn γ (Icc (s 0) (s (Fin.last m))))
    (hγ : ∀ i : Fin m, ∀ t ∈ Ioo (s i.castSucc) (s i.succ), HasDerivAt γ (v t) t)
    (hv_cont : ∀ i : Fin m, ContinuousOn v (Ioo (s i.castSucc) (s i.succ)))
    (hv_ne : ∀ i : Fin m, ∀ t ∈ Ioo (s i.castSucc) (s i.succ), v t ≠ 0)
    (hl : ∀ i : Fin m, ∀ t ∈ Ioo (s i.castSucc) (s i.succ), HasDerivAt (h ∘ γ) (ld t) t)
    (hbound : ∀ i : Fin m, ∀ t ∈ Ioo (s i.castSucc) (s i.succ), |ld t| ≤ ‖v t‖) :
    Regular (γ '' Icc (s 0) (s (Fin.last m))) (γ '' Set.range s) h := by
  -- 任何落于 `(s 0, s (Fin.last m)) \ range s` 的点必落于唯一子开区间 `(s i, s (i+1))`
  have hlocate : ∀ t ∈ Ioo (s 0) (s (Fin.last m)) \ Set.range s,
      ∃ i : Fin m, t ∈ Ioo (s i.castSucc) (s i.succ) := by
    intro t ⟨⟨ht0, htm⟩, hnot⟩
    have hex : ∃ k : Fin (m + 1), t < s k := ⟨Fin.last m, htm⟩
    -- 找最小的 k 使 t < s k
    have hexN : ∃ k : ℕ, ∃ hk : k < m + 1, t < s ⟨k, hk⟩ := ⟨m, Nat.lt_succ_self m, htm⟩
    let k := Nat.find hexN
    obtain ⟨hk, htk⟩ := Nat.find_spec hexN
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      have hfin0 : (⟨k, hk⟩ : Fin (m + 1)) = 0 := by
        ext; exact hk0
      have hlt0 : t < s 0 := by
        have htk' : t < s ⟨k, hk⟩ := htk
        rwa [hfin0] at htk'
      linarith
    let i : Fin m := ⟨k - 1, by omega⟩
    have hi_succ : i.succ = ⟨k, hk⟩ := by ext; dsimp [i]; omega
    have hnot_prev : ¬ t < s i.castSucc := by
      intro hlt
      have hmin := Nat.find_min hexN (show k - 1 < k by omega)
      exact hmin ⟨by omega, hlt⟩
    have hne_prev : t ≠ s i.castSucc := fun heq => hnot ⟨i.castSucc, heq.symm⟩
    refine ⟨i, lt_of_le_of_ne (not_lt.mp hnot_prev) hne_prev.symm, ?_⟩
    rwa [hi_succ]
  have hreg := regular_piecewise_smooth_arc (B := Set.range s) (Set.finite_range s) hcont hinj
    (fun t ht => by obtain ⟨i, hi⟩ := hlocate t ht; exact hγ i t hi)
    (fun t ht => by
      obtain ⟨i, hi⟩ := hlocate t ht
      exact (hv_cont i t hi).continuousAt (isOpen_Ioo.mem_nhds hi))
    (fun t ht => by obtain ⟨i, hi⟩ := hlocate t ht; exact hv_ne i t hi)
    (fun t ht => by obtain ⟨i, hi⟩ := hlocate t ht; exact hl i t hi)
    (fun t ht => by obtain ⟨i, hi⟩ := hlocate t ht; exact hbound i t hi)
  refine regular_mono_exc ?_ hreg
  rintro _ ⟨t, ht, rfl⟩
  rcases ht with ⟨htR, _⟩ | (rfl | rfl)
  · exact ⟨t, htR, rfl⟩
  · exact ⟨s 0, ⟨0, rfl⟩, rfl⟩
  · exact ⟨s (Fin.last m), ⟨Fin.last m, rfl⟩, rfl⟩

/-! ## 第三部分：局部有限族拼接、`GeoRay` 保护射线与可数紧例外集 -/

/-- **局部有限族拼接主定理**（允许闭族在紧闭例外集 `A` 上无限聚集）：
    若 `A` 闭、`K ⊆ A ∪ ⋃ i, F i`、对每点 `p ∈ K \ A` 仅有限个 `F i` 触及 `p` 的某邻域、
    每个 `F i` 闭、不同分片交集均落入 `A`，且每个分片满足 `Regular (F i) A h`，
    则 `DT.Regular K A h`。 -/
theorem regular_of_locallyFinite_cover {ι : Type*} {K A : Set P} {F : ι → Set P} {h : P → ℝ}
    (hA_closed : IsClosed A)
    (hcov : K ⊆ A ∪ ⋃ i, F i)
    (hlocfin : ∀ p ∈ K, p ∉ A → ∃ U ∈ 𝓝 p, {i : ι | (F i ∩ U).Nonempty}.Finite)
    (hclosed : ∀ i, IsClosed (F i))
    (hdisj : ∀ i j, i ≠ j → F i ∩ F j ⊆ A)
    (hreg : ∀ i, Regular (F i) A h) :
    Regular K A h := by
  intro p hp hpA e he
  have hpU : p ∈ ⋃ i, F i := (hcov hp).resolve_left hpA
  obtain ⟨i₀, hp₀⟩ := mem_iUnion.mp hpU
  obtain ⟨U, hU, hSfin⟩ := hlocfin p hp hpA
  set S : Set ι := {i : ι | (F i ∩ U).Nonempty}
  set S' : Set ι := S \ {i₀}
  have hS'_fin : S'.Finite := hSfin.sdiff
  have hW_mem : (⋂ j ∈ S', (F j)ᶜ) ∈ 𝓝 p := by
    refine hS'_fin.isOpen_biInter (fun j _ => (hclosed j).isOpen_compl) |>.mem_nhds ?_
    refine mem_iInter₂.mpr fun j hj => ?_
    intro hpj
    exact hpA (hdisj i₀ j (Ne.symm hj.2) ⟨hp₀, hpj⟩)
  have hAc_mem : Aᶜ ∈ 𝓝 p := hA_closed.isOpen_compl.mem_nhds hpA
  obtain ⟨V₀, hV₀, hbound⟩ := hreg i₀ p hp₀ hpA e he
  refine ⟨U ∩ Aᶜ ∩ (⋂ j ∈ S', (F j)ᶜ) ∩ V₀,
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hU hAc_mem) hW_mem) hV₀,
    fun x hx y hy hxV hyV => ?_⟩
  have hmem_i₀ : ∀ z ∈ K, z ∈ U ∩ Aᶜ ∩ (⋂ j ∈ S', (F j)ᶜ) ∩ V₀ → z ∈ F i₀ := by
    intro z hzK hzV
    have hzNotA : z ∉ A := hzV.1.1.2
    obtain ⟨j, hzj⟩ := mem_iUnion.mp ((hcov hzK).resolve_left hzNotA)
    have hjS : j ∈ S := ⟨z, hzj, hzV.1.1.1⟩
    by_cases hji : j = i₀
    · rwa [← hji]
    · have hjS' : j ∈ S' := ⟨hjS, hji⟩
      exact (mem_iInter₂.mp hzV.1.2 j hjS' hzj).elim
  exact hbound x (hmem_i₀ x hx hxV) y (hmem_i₀ y hy hyV) hxV.2 hyV.2

/-- 全局 `LocallyFinite F` 推论。 -/
theorem regular_of_global_locallyFinite {ι : Type*} {K A : Set P} {F : ι → Set P} {h : P → ℝ}
    (hA_closed : IsClosed A)
    (hcov : K ⊆ A ∪ ⋃ i, F i)
    (hloc : LocallyFinite F)
    (hclosed : ∀ i, IsClosed (F i))
    (hdisj : ∀ i j, i ≠ j → F i ∩ F j ⊆ A)
    (hreg : ∀ i, Regular (F i) A h) :
    Regular K A h :=
  regular_of_locallyFinite_cover hA_closed hcov (fun p _ _ => hloc p) hclosed hdisj hreg

/-- 有限索引族拼接推论。 -/
theorem regular_finite_iUnion {ι : Type*} [Finite ι] {A : Set P} {F : ι → Set P} {h : P → ℝ}
    (hA_closed : IsClosed A)
    (hclosed : ∀ i, IsClosed (F i))
    (hdisj : ∀ i j, i ≠ j → F i ∩ F j ⊆ A)
    (hreg : ∀ i, Regular (F i) A h) :
    Regular (⋃ i, F i) A h :=
  regular_of_locallyFinite_cover hA_closed subset_union_right
    (fun _ _ _ => ⟨univ, Filter.univ_mem, Set.toFinite _⟩) hclosed hdisj hreg

/-- 两个闭集的并拼接推论。 -/
theorem regular_union_closed {K₁ K₂ A : Set P} {h : P → ℝ}
    (hA_closed : IsClosed A)
    (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂)
    (hdisj : K₁ ∩ K₂ ⊆ A)
    (hreg₁ : Regular K₁ A h) (hreg₂ : Regular K₂ A h) :
    Regular (K₁ ∪ K₂) A h := by
  let F : Bool → Set P := fun b => if b then K₁ else K₂
  have hunion : K₁ ∪ K₂ = ⋃ b : Bool, F b := by
    ext z; simp [F, Bool.exists_bool, or_comm]
  rw [hunion]
  refine regular_finite_iUnion hA_closed (fun b => by cases b <;> assumption) ?_
    (fun b => by cases b <;> assumption)
  intro i j hij
  cases i <;> cases j
  · exact (hij rfl).elim
  · simpa [F, inter_comm] using hdisj
  · simpa [F] using hdisj
  · exact (hij rfl).elim

/-- 向正则闭集添加有限个孤立附加点（如每层 6 个 `D0i`），只要与主集在 `A` 外不相交，不扩大例外集 `A`！ -/
theorem regular_union_finite_isolated {K D A : Set P} {h : P → ℝ}
    (hA_closed : IsClosed A)
    (hK_closed : IsClosed K)
    (hD_fin : D.Finite)
    (hdisj : K ∩ D ⊆ A)
    (hregK : Regular K A h) :
    Regular (K ∪ D) A h :=
  regular_union_closed hA_closed hK_closed hD_fin.isClosed hdisj hregK
    (regular_mono_exc (empty_subset A) (regular_finite hD_fin h))

/-- 几何递减保护射线 `R : DT.GeoRay` 的显式孤立半径分离定理：
    当 `R.rad > 0, 0 < R.ratio < 1, R.dir ≠ 0` 时，每个射线点 `R.pt i` 到其余所有点的距离
    均严格不小于 `R.rad * R.ratio ^ i * (1 - R.ratio) * ‖R.dir‖ > 0`。 -/
theorem geoRay_pt_isolated (R : GeoRay)
    (hrad : 0 < R.rad) (hratio : 0 < R.ratio) (hdir : R.dir ≠ 0) (i : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ R.limitSet, dist x (R.pt i) < r → x = R.pt i := by
  set r : ℝ := R.rad * R.ratio ^ i * (1 - R.ratio) * ‖R.dir‖
  have hr_pos : 0 < r := by
    have h1 : 0 < 1 - R.ratio := sub_pos.mpr R.ratio_lt_one
    have h2 : 0 < ‖R.dir‖ := norm_pos_iff.mpr hdir
    positivity
  refine ⟨r, hr_pos, fun x hx hlt => ?_⟩
  rcases hx with rfl | ⟨j, rfl⟩
  · -- x = R.base
    rw [dist_comm, R.dist_pt_base i] at hlt
    have hle : r ≤ R.rad * R.ratio ^ i * ‖R.dir‖ := by
      have hnn : 0 ≤ R.rad * R.ratio ^ i * ‖R.dir‖ := by positivity
      have h1 : 1 - R.ratio ≤ 1 := by linarith [R.ratio_nonneg]
      nlinarith
    linarith
  · -- x = R.pt j
    by_cases hij : j = i
    · rw [hij]
    · have hdist : dist (R.pt j) (R.pt i) = R.rad * |R.ratio ^ j - R.ratio ^ i| * ‖R.dir‖ := by
        unfold GeoRay.pt
        rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
        rw [show R.rad * R.ratio ^ j - R.rad * R.ratio ^ i =
            R.rad * (R.ratio ^ j - R.ratio ^ i) by ring,
          abs_mul, abs_of_pos hrad]
      have habs : R.ratio ^ i * (1 - R.ratio) ≤ |R.ratio ^ j - R.ratio ^ i| := by
        rcases lt_or_gt_of_ne hij with hlt' | hgt'
        · -- j < i: R.ratio^j ≥ R.ratio^(i-1) > R.ratio^i
          have hji : j + 1 ≤ i := hlt'
          have hpow : R.ratio ^ i ≤ R.ratio ^ (j + 1) :=
            pow_le_pow_of_le_one R.ratio_nonneg R.ratio_lt_one.le hji
          rw [pow_succ] at hpow
          have hge : R.ratio ^ i ≤ R.ratio ^ j :=
            pow_le_pow_of_le_one R.ratio_nonneg R.ratio_lt_one.le (Nat.le_of_lt hlt')
          rw [abs_of_nonneg (sub_nonneg.mpr hge)]
          have hpow_j : R.ratio ^ i ≤ R.ratio ^ j * R.ratio := hpow
          nlinarith [pow_pos hratio i, R.ratio_lt_one]
        · -- i < j: R.ratio^j ≤ R.ratio^(i+1) = R.ratio^i * R.ratio
          have hij' : i + 1 ≤ j := hgt'
          have hpow : R.ratio ^ j ≤ R.ratio ^ (i + 1) :=
            pow_le_pow_of_le_one R.ratio_nonneg R.ratio_lt_one.le hij'
          rw [pow_succ] at hpow
          have hle' : R.ratio ^ j ≤ R.ratio ^ i :=
            pow_le_pow_of_le_one R.ratio_nonneg R.ratio_lt_one.le (Nat.le_of_lt hgt')
          rw [abs_of_nonpos (sub_nonpos.mpr hle')]
          linarith
      have hge_r : r ≤ dist (R.pt j) (R.pt i) := by
        rw [hdist]
        have hmul := mul_le_mul_of_nonneg_left habs hrad.le
        have hmul2 := mul_le_mul_of_nonneg_right hmul (norm_nonneg R.dir)
        simpa [r, mul_assoc] using hmul2
      linarith

/-- 对**任意** `R : DT.GeoRay`（包括退化情形 `rad = 0`、`dir = 0`、`ratio = 0`）和任意 `h : P → ℝ`，
    均有 `DT.Regular R.limitSet {R.base} h`。 -/
theorem regular_geoRay (R : GeoRay) (h : P → ℝ) :
    Regular R.limitSet {R.base} h := by
  by_cases hdeg : R.rad = 0 ∨ R.dir = 0 ∨ R.ratio = 0
  · rcases hdeg with hrad0 | hdir0 | hrat0
    · have hsub : R.limitSet ⊆ {R.base} := by
        intro x hx
        rcases hx with rfl | ⟨i, rfl⟩
        · rfl
        · simp [GeoRay.pt, hrad0]
      exact fun p hp hpA => (hpA (hsub hp)).elim
    · have hsub : R.limitSet ⊆ {R.base} := by
        intro x hx
        rcases hx with rfl | ⟨i, rfl⟩
        · rfl
        · simp [GeoRay.pt, hdir0]
      exact fun p hp hpA => (hpA (hsub hp)).elim
    · have hsub : R.limitSet ⊆ {R.base, R.pt 0} := by
        intro x hx
        rcases hx with rfl | ⟨i, rfl⟩
        · exact Or.inl rfl
        · cases i with
          | zero => exact Or.inr rfl
          | succ n =>
            left
            simp [GeoRay.pt, hrat0]
      have hfin : R.limitSet.Finite := (Set.toFinite ({R.base, R.pt 0} : Set P)).subset hsub
      exact regular_mono_exc (empty_subset _) (regular_finite hfin h)
  · push Not at hdeg
    obtain ⟨hrad_ne, hdir_ne, hrat_ne⟩ := hdeg
    have hrad_pos : 0 < R.rad := lt_of_le_of_ne R.rad_nonneg (Ne.symm hrad_ne)
    have hrat_pos : 0 < R.ratio := lt_of_le_of_ne R.ratio_nonneg (Ne.symm hrat_ne)
    apply regular_of_isolated
    intro p hp hpA
    rcases hp with rfl | ⟨i, rfl⟩
    · exact (hpA rfl).elim
    · obtain ⟨r, hr_pos, hsep⟩ := geoRay_pt_isolated R hrad_pos hrat_pos hdir_ne i
      exact ⟨Metric.ball (R.pt i) r, Metric.ball_mem_nhds _ hr_pos,
        fun x hx hxV => hsep x hx (Metric.mem_ball.mp hxV)⟩

/-- 有限几何射线族拼接定理：若 `R : ι → GeoRay` 为有限族，`A` 闭且包含全部基点及两两射线交点，
    则 `DT.Regular (⋃ i, (R i).limitSet) A h` 对任意 `h` 成立。 -/
theorem regular_rayFamily {ι : Type*} [Finite ι] (R : ι → GeoRay) {A : Set P} (h : P → ℝ)
    (hA_closed : IsClosed A)
    (hbases : ∀ i, (R i).base ∈ A)
    (hdisj : ∀ i j, i ≠ j → (R i).limitSet ∩ (R j).limitSet ⊆ A) :
    Regular (⋃ i, (R i).limitSet) A h := by
  refine regular_finite_iUnion hA_closed (fun i => (R i).isCompact_limitSet.isClosed) hdisj
    (fun i => regular_mono_exc (singleton_subset_iff.mpr (hbases i)) (regular_geoRay (R i) h))

/-! ## 第四部分：对接实际几何对象（`CircleChart` 圆弧与 `StripData` 条带上下轨） -/

/-- `CircleChart.atAngle` 的显式导数公式：`F.atAngle'(t) = F.r • normalVec t`。 -/
theorem hasDerivAt_circleChart_atAngle (F : CircleChart) (t : ℝ) :
    HasDerivAt F.atAngle (F.r • normalVec t) t := by
  have heq : F.atAngle = fun s => F.center + F.r • unitVec s := by
    funext s
    apply PiLp.ext
    intro i
    fin_cases i
    · simpa [unitVec, PiLp.add_apply, PiLp.smul_apply] using F.x s
    · simpa [unitVec, PiLp.add_apply, PiLp.smul_apply] using F.y s
  rw [heq]
  have hunit : HasDerivAt unitVec (normalVec t) t := by
    have h0 : HasDerivAt (fun s => Real.cos s) (-Real.sin t) t := Real.hasDerivAt_cos t
    have h1 : HasDerivAt (fun s => Real.sin s) (Real.cos t) t := Real.hasDerivAt_sin t
    have heq' : unitVec = fun s => eVec s := by
      funext s; exact (eVec_eq_unitVec s).symm
    have hnorm' : normalVec t = rot90 (eVec t) := (rot90_eVec_eq_normalVec t).symm
    rw [heq', hnorm']
    exact hasDerivAt_eVec t
  have hadd : HasDerivAt (fun s => F.center + F.r • unitVec s) (0 + F.r • normalVec t) t :=
    (hasDerivAt_const t F.center).add (hunit.const_smul F.r)
  rwa [zero_add] at hadd

/-- `CircleChart.atAngle` 速度向量范数恒等于 `F.r > 0`。 -/
theorem norm_circleChart_deriv (F : CircleChart) (t : ℝ) :
    ‖F.r • normalVec t‖ = F.r := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos F.pos, norm_normalVec, mul_one]

/-- `CircleChart.atAngle` 速度向量全局连续。 -/
theorem continuous_circleChart_deriv (F : CircleChart) :
    Continuous (fun t => F.r • normalVec t) := by
  have hnorm : Continuous normalVec := by
    have heq : normalVec = fun t => WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then -Real.sin t else Real.cos t) := rfl
    rw [heq]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp ?_
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · change Continuous (fun t : ℝ => -Real.sin t); exact Real.continuous_sin.neg
    · change Continuous (fun t : ℝ => Real.cos t); exact Real.continuous_cos
  exact hnorm.const_smul F.r

/-- 当弧长角跨度 `r - l < 2π` 时，`CircleChart.atAngle` 在 `[l, r]` 上全局单射。 -/
theorem injOn_circleChart_atAngle (F : CircleChart) {l r : ℝ} (hspan : r - l < 2 * Real.pi) :
    InjOn F.atAngle (Icc l r) := by
  intro t₁ ht₁ t₂ ht₂ hEq
  have hcos : Real.cos t₁ = Real.cos t₂ := by
    have h0 := congrArg (fun p : P => p 0) hEq
    rw [F.x, F.x] at h0
    exact mul_left_cancel₀ F.pos.ne' (add_left_cancel h0)
  have hsin : Real.sin t₁ = Real.sin t₂ := by
    have h1 := congrArg (fun p : P => p 1) hEq
    rw [F.y, F.y] at h1
    exact mul_left_cancel₀ F.pos.ne' (add_left_cancel h1)
  have hcos_diff : Real.cos (t₂ - t₁) = 1 := by
    rw [Real.cos_sub, hcos, hsin]
    simpa [sq] using Real.cos_sq_add_sin_sq t₂
  have hsin_half : Real.sin ((t₂ - t₁) / 2) = 0 := by
    have h := Real.cos_two_mul' ((t₂ - t₁) / 2)
    rw [show 2 * ((t₂ - t₁) / 2) = t₂ - t₁ by ring, hcos_diff] at h
    have hsq : Real.sin ((t₂ - t₁) / 2) ^ 2 = 0 := by
      linarith [Real.sin_sq_add_cos_sq ((t₂ - t₁) / 2)]
    exact sq_eq_zero_iff.mp hsq
  have hbound : |(t₂ - t₁) / 2| < Real.pi := by
    rw [abs_lt]
    constructor <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpos := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < (t₂ - t₁) / 2)
      (by linarith [(abs_lt.mp hbound).2])
    linarith
  · have hpos := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < (t₁ - t₂) / 2)
      (by linarith [(abs_lt.mp hbound).1])
    have hneg : Real.sin ((t₁ - t₂) / 2) = 0 := by
      have : (t₁ - t₂) / 2 = -((t₂ - t₁) / 2) := by ring
      rw [this, Real.sin_neg, hsin_half, neg_zero]
    linarith

/-- 任意 `CircleChart` 圆弧的 `DT.Regular` 定理（只需 `r - l < 2π` 与标签角导数界 `|ld t| ≤ F.r`）。 -/
theorem regular_circleArc (F : CircleChart) {l r : ℝ} (hspan : r - l < 2 * Real.pi)
    {h : P → ℝ} {ld : ℝ → ℝ}
    (hl : ∀ t ∈ Ioo l r, HasDerivAt (h ∘ F.atAngle) (ld t) t)
    (hbound : ∀ t ∈ Ioo l r, |ld t| ≤ F.r) :
    Regular (F.atAngle '' Icc l r) ({F.atAngle l, F.atAngle r} : Set P) h := by
  refine regular_smooth_arc
    (v := fun t => F.r • normalVec t)
    (fun t _ => (hasDerivAt_circleChart_atAngle F t).continuousAt.continuousWithinAt)
    (injOn_circleChart_atAngle F hspan)
    (fun t _ => hasDerivAt_circleChart_atAngle F t)
    (continuous_circleChart_deriv F).continuousOn
    (fun t _ => by intro hz; have := norm_circleChart_deriv F t; rw [hz, norm_zero] at this; linarith [F.pos])
    hl
    (fun t ht => by rw [norm_circleChart_deriv F t]; exact hbound t ht)

/-- 单位弧长速率线性角标签 `h (F.atAngle t) = c₀ + σ * F.r * t`（`σ^2 = 1`）的 `CircleChart` 圆弧特化。 -/
theorem regular_circleArc_unit_speed (F : CircleChart) {l r c₀ σ : ℝ}
    (hspan : r - l < 2 * Real.pi) (hσ : σ ^ 2 = 1) {h : P → ℝ}
    (hval : ∀ t ∈ Icc l r, h (F.atAngle t) = c₀ + σ * F.r * t) :
    Regular (F.atAngle '' Icc l r) ({F.atAngle l, F.atAngle r} : Set P) h := by
  have hσ_abs : |σ| = 1 := by
    have hsq : |σ| ^ 2 = 1 := by rw [sq_abs, hσ]
    nlinarith [abs_nonneg σ]
  refine regular_circleArc F hspan (ld := fun _ => σ * F.r) (fun t ht => ?_) (fun t _ => ?_)
  · have hlin : HasDerivAt (fun s => c₀ + σ * F.r * s) (σ * F.r) t := by
      have h1 : HasDerivAt (fun s : ℝ => c₀ + σ * F.r * s) (0 + σ * F.r * 1) t :=
        (hasDerivAt_const t c₀).add ((hasDerivAt_id' t).const_mul (σ * F.r))
      simpa only [zero_add, mul_one] using h1
    have heq : (h ∘ F.atAngle) =ᶠ[𝓝 t] (fun s => c₀ + σ * F.r * s) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hval s (Ioo_subset_Icc_self hs)
    exact hlin.congr_of_eventuallyEq heq
  · rw [abs_mul, hσ_abs, one_mul, abs_of_pos F.pos]

/-- 实际完整中央圆弧（光滑跨越纵轴中点 `(0, 1)`）：
    `F_c.r = 1`，`2X < π`，`h (F_c.atAngle t) = π/2 - t`，在 `{C, mirrorX C}` 外处处满足 `DT.Regular`！ -/
theorem regular_central_arc_full (F_c : CircleChart) {X : ℝ}
    (hr : F_c.r = 1) (hXpi : 2 * X < Real.pi) {h : P → ℝ}
    (hval : ∀ t ∈ Icc (Real.pi / 2 - 2 * X) (Real.pi / 2 + 2 * X), h (F_c.atAngle t) = Real.pi / 2 - t) :
    Regular (F_c.atAngle '' Icc (Real.pi / 2 - 2 * X) (Real.pi / 2 + 2 * X))
      ({F_c.atAngle (Real.pi / 2 - 2 * X), F_c.atAngle (Real.pi / 2 + 2 * X)} : Set P) h := by
  refine regular_circleArc_unit_speed F_c (c₀ := Real.pi / 2) (σ := -1)
    (by linarith) (by norm_num) (fun t ht => ?_)
  rw [hval t ht, hr]; ring

/-- 实际换向圆弧 `a₀`（`l₀ = G - D, r₀ = G + D - 2α`, `0 < α < D < π/2`）：
    在端点 `{F₀.atAngle (G - D), F₀.atAngle (G + D - 2α)}` 外处处满足 `DT.Regular`。 -/
theorem regular_switch_arc (F₀ : CircleChart) {G D Al hB : ℝ}
    (hAl_pos : 0 < Al) (hD_lt : D < Real.pi / 2) {h : P → ℝ}
    (hval : ∀ t ∈ Icc (G - D) (G + D - 2 * Al), h (F₀.atAngle t) = hB + F₀.r * (t - (G - D))) :
    Regular (F₀.atAngle '' Icc (G - D) (G + D - 2 * Al))
      ({F₀.atAngle (G - D), F₀.atAngle (G + D - 2 * Al)} : Set P) h := by
  refine regular_circleArc_unit_speed F₀ (c₀ := hB - F₀.r * (G - D)) (σ := 1)
    (by linarith [Real.pi_pos]) (by norm_num) (fun t ht => ?_)
  rw [hval t ht]; ring

/-! ### 实际条带轨道 `DT.StripData`（零额外单射/光滑假设） -/

namespace StripData

variable (S : StripData)

/-- 条带单位切向的范数恒等于 `1`。 -/
theorem norm_tangent {σ : ℝ} (hσ : σ ^ 2 = 1) (g : ℝ) :
    ‖S.tangent σ g‖ = 1 := by
  have hσ_abs : |σ| = 1 := by
    have hsq : |σ| ^ 2 = 1 := by rw [sq_abs, hσ]
    nlinarith [abs_nonneg σ]
  unfold DT.StripData.tangent railTangent
  rw [norm_smul, Real.norm_eq_abs, abs_neg, hσ_abs, one_mul,
    rot90_eVec_eq_normalVec, norm_normalVec]

/-- 条带轨道速度向量的范数精确等于 `S.speed σ g > 0`。 -/
theorem norm_rail_deriv {σ g : ℝ} (hσ : σ ^ 2 = 1) (hg : g ∈ Icc S.lo S.hi) :
    ‖S.speed σ g • S.tangent σ g‖ = S.speed σ g := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (S.speed_pos hσ hg), norm_tangent S hσ g, mul_one]

/-- 条带轨道速度向量 `g ↦ S.speed σ g • S.tangent σ g` 在 `[S.lo, S.hi]` 上自动连续。 -/
theorem continuousOn_rail_deriv {σ : ℝ} :
    ContinuousOn (fun g => S.speed σ g • S.tangent σ g) (Icc S.lo S.hi) := by
  have hr_cont : ContinuousOn S.r (Icc S.lo S.hi) :=
    fun g hg => (S.hd_r g hg).continuousAt.continuousWithinAt
  have hx_cont : ContinuousOn S.x (Icc S.lo S.hi) :=
    fun g hg => (S.hd_x g hg).continuousAt.continuousWithinAt
  have hc_cont : ContinuousOn S.c (Icc S.lo S.hi) := by
    unfold DT.StripData.c
    exact Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub (hx_cont.pow 2))
  have hspeed_cont : ContinuousOn (S.speed σ) (Icc S.lo S.hi) := by
    unfold DT.StripData.speed
    refine hr_cont.mul ((continuousOn_const.div hc_cont (fun g hg => (S.c_pos hg).ne')).sub continuousOn_const)
  have hang_cont : ContinuousOn (fun g => g + σ * Real.arcsin (S.x g)) (Icc S.lo S.hi) :=
    continuousOn_id.add (continuousOn_const.mul (Real.continuous_arcsin.comp_continuousOn hx_cont))
  have hnorm_cont : Continuous normalVec := by
    have heq : normalVec = fun t => WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then -Real.sin t else Real.cos t) := rfl
    rw [heq]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp ?_
    rw [continuous_pi_iff]
    intro i; fin_cases i
    · change Continuous (fun t : ℝ => -Real.sin t); exact Real.continuous_sin.neg
    · change Continuous (fun t : ℝ => Real.cos t); exact Real.continuous_cos
  have htan_cont : ContinuousOn (S.tangent σ) (Icc S.lo S.hi) := by
    have heq : S.tangent σ = fun g => (-σ) • normalVec (g + σ * Real.arcsin (S.x g)) := by
      funext g
      unfold DT.StripData.tangent railTangent
      rw [rot90_eVec_eq_normalVec]
    rw [heq]
    exact ContinuousOn.smul (continuousOn_const (c := -σ)) (hnorm_cont.comp_continuousOn hang_cont)
  exact ContinuousOn.smul hspeed_cont htan_cont

/-- 由 `StripData.hasDerivAt_rail_proj_pos` **直接证明**上下轨在 `[S.lo, S.hi]` 上全局单射（无需额外假设 `InjOn`）！ -/
theorem injOn_rail {σ : ℝ} (hσ : σ ^ 2 = 1) :
    InjOn (S.rail σ) (Icc S.lo S.hi) := by
  intro g₁ hg₁ g₂ hg₂ hEq
  by_contra hne
  have hproj_strict : StrictMonoOn (fun s => ⟪S.rail σ s, eVec S.lo⟫) (Icc S.lo S.hi) := by
    have hlo : S.lo ∈ Icc S.lo S.hi := ⟨le_rfl, hg₁.1.trans hg₁.2⟩
    refine strictMonoOn_of_deriv_pos (convex_Icc S.lo S.hi) ?_ ?_
    · exact fun s hs => (S.hasDerivAt_rail_proj_pos hσ hs hlo).1.continuousAt.continuousWithinAt
    · intro s hs
      have hsI : s ∈ Icc S.lo S.hi := by
        rw [interior_Icc] at hs; exact Ioo_subset_Icc_self hs
      obtain ⟨hd, hpos⟩ := S.hasDerivAt_rail_proj_pos hσ hsI hlo
      rwa [hd.deriv]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt' := hproj_strict hg₁ hg₂ hlt
    dsimp only at hlt'
    rw [hEq] at hlt'
    exact lt_irrefl _ hlt'
  · have hgt' := hproj_strict hg₂ hg₁ hgt
    dsimp only at hgt'
    rw [hEq] at hgt'
    exact lt_irrefl _ hgt'

/-- 实际条带轨道（上轨 `σ = 1` 或下轨 `σ = -1`）在任意子区间 `[a, b] ⊆ [S.lo, S.hi]` 上的 `DT.Regular` 定理：
    直接由 `StripData` 与标签导数界 `|(h ∘ S.rail σ)'(g)| ≤ S.speed σ g` 导出，零额外单射/光滑前提！ -/
theorem regular_rail_on_Icc {σ a b : ℝ} {h : P → ℝ} {ld : ℝ → ℝ}
    (hσ : σ ^ 2 = 1)
    (hsub : Icc a b ⊆ Icc S.lo S.hi)
    (hl : ∀ g ∈ Ioo a b, HasDerivAt (h ∘ S.rail σ) (ld g) g)
    (hbound : ∀ g ∈ Ioo a b, |ld g| ≤ S.speed σ g) :
    Regular (S.rail σ '' Icc a b) ({S.rail σ a, S.rail σ b} : Set P) h := by
  refine regular_smooth_arc
    (v := fun g => S.speed σ g • S.tangent σ g)
    (fun g hg => (S.hasDerivAt_rail hσ (hsub hg)).continuousAt.continuousWithinAt)
    ((injOn_rail S hσ).mono hsub)
    (fun g hg => S.hasDerivAt_rail hσ (hsub (Ioo_subset_Icc_self hg)))
    ((continuousOn_rail_deriv S).mono (Ioo_subset_Icc_self.trans hsub))
    (fun g hg => by
      intro hz
      have h1 := norm_rail_deriv S hσ (hsub (Ioo_subset_Icc_self hg))
      rw [hz, norm_zero] at h1
      linarith [S.speed_pos hσ (hsub (Ioo_subset_Icc_self hg))])
    hl
    (fun g hg => by
      rw [norm_rail_deriv S hσ (hsub (Ioo_subset_Icc_self hg))]
      exact hbound g hg)

/-- 上轨 `σ = 1` 配对实际标签 `labelTop X u`（`u' = S.speed 1`）直接满足 `DT.Regular`。 -/
theorem regular_rail_top {u : ℝ → ℝ} {X a b : ℝ} {h : P → ℝ}
    (hsub : Icc a b ⊆ Icc S.lo S.hi)
    (hval : ∀ g ∈ Icc a b, h (S.rail 1 g) = labelTop X u g)
    (hu : ∀ g ∈ Ioo a b, HasDerivAt u (S.speed 1 g) g) :
    Regular (S.rail 1 '' Icc a b) ({S.rail 1 a, S.rail 1 b} : Set P) h := by
  refine regular_rail_on_Icc S (by norm_num) hsub (ld := S.speed 1) (fun g hg => ?_) (fun g hg => ?_)
  · have htop : HasDerivAt (labelTop X u) (S.speed 1 g) g := (hu g hg).const_add (2 * X)
    have heq : (h ∘ S.rail 1) =ᶠ[𝓝 g] labelTop X u := by
      filter_upwards [isOpen_Ioo.mem_nhds hg] with s hs
      exact hval s (Ioo_subset_Icc_self hs)
    exact htop.congr_of_eventuallyEq heq
  · rw [abs_of_pos (S.speed_pos (by norm_num) (hsub (Ioo_subset_Icc_self hg)))]

/-- 下轨 `σ = -1` 配对实际标签 `labelBot v`（`v' = S.speed (-1)`）直接满足 `DT.Regular`。 -/
theorem regular_rail_bot {v : ℝ → ℝ} {a b : ℝ} {h : P → ℝ}
    (hsub : Icc a b ⊆ Icc S.lo S.hi)
    (hval : ∀ g ∈ Icc a b, h (S.rail (-1) g) = labelBot v g)
    (hv : ∀ g ∈ Ioo a b, HasDerivAt v (S.speed (-1) g) g) :
    Regular (S.rail (-1) '' Icc a b) ({S.rail (-1) a, S.rail (-1) b} : Set P) h := by
  refine regular_rail_on_Icc S (by norm_num) hsub (ld := S.speed (-1)) (fun g hg => ?_) (fun g hg => ?_)
  · have heq : (h ∘ S.rail (-1)) =ᶠ[𝓝 g] v := by
      filter_upwards [isOpen_Ioo.mem_nhds hg] with s hs
      exact hval s (Ioo_subset_Icc_self hs)
    exact (hv g hg).congr_of_eventuallyEq heq
  · rw [abs_of_pos (S.speed_pos (by norm_num) (hsub (Ioo_subset_Icc_self hg)))]

/-- 有限多段 `StripData` 拼接链（覆盖宽度超过 `0.46` 的完整条带，如核心条带 `[-X, G]`）：
    每段宽度 `< 0.46` 自动满足非零光滑速度与单射性；若段间交点均落入有限节点集 `A`，则整条轨道满足 `DT.Regular`。 -/
theorem regular_strip_chain {m : ℕ} (S : Fin m → StripData) (a b : Fin m → ℝ)
    {σ : ℝ} (hσ : σ ^ 2 = 1) {h : P → ℝ} {ld : Fin m → ℝ → ℝ} {A : Set P}
    (hA_closed : IsClosed A)
    (hsub : ∀ i, Icc (a i) (b i) ⊆ Icc (S i).lo (S i).hi)
    (hl : ∀ i, ∀ g ∈ Ioo (a i) (b i), HasDerivAt (h ∘ (S i).rail σ) (ld i g) g)
    (hbound : ∀ i, ∀ g ∈ Ioo (a i) (b i), |ld i g| ≤ (S i).speed σ g)
    (hends : ∀ i, (S i).rail σ (a i) ∈ A ∧ (S i).rail σ (b i) ∈ A)
    (hdisj : ∀ i j, i ≠ j → ((S i).rail σ '' Icc (a i) (b i)) ∩ ((S j).rail σ '' Icc (a j) (b j)) ⊆ A) :
    Regular (⋃ i : Fin m, (S i).rail σ '' Icc (a i) (b i)) A h := by
  refine regular_finite_iUnion hA_closed ?_ hdisj ?_
  · intro i
    exact (isCompact_Icc.image_of_continuousOn
      (fun g hg => ((S i).hasDerivAt_rail hσ (hsub i hg)).continuousAt.continuousWithinAt)).isClosed
  · intro i
    refine regular_mono_exc ?_ (regular_rail_on_Icc (S i) hσ (hsub i) (hl i) (hbound i))
    rintro z (rfl | rfl)
    · exact (hends i).1
    · exact (hends i).2

end StripData

/-! ## 第五部分：推进到实际重复结构 `rightArm` / `fullConfig` 与 `DT.sharp_from_geometry` / `DT.sharp_adjacent` -/

/-- 右臂自相似例外集（对应论文中的 $A_0 \cap \{x \ge 0\}$，即核心基点 + 全体 $S^j(A_{T0})$ + 终端点 $E$）。 -/
def rightArmExc (A_core A_T0 : Set P) (E : P) (k : ℝ) : Set P :=
  rightArm A_core A_T0 E k

/-- 完整双臂自相似例外集（对应论文中的 $A_0$：右臂例外集及其镜像之并）。 -/
def fullConfigExc (A_core A_T0 : Set P) (E : P) (k : ℝ) : Set P :=
  fullConfig A_core A_T0 E k

theorem rightArmExc_subset {Core T0 A_core A_T0 : Set P} {E : P} {k : ℝ}
    (hc : A_core ⊆ Core) (ht : A_T0 ⊆ T0) :
    rightArmExc A_core A_T0 E k ⊆ rightArm Core T0 E k := by
  intro z hz
  rcases hz with (h1 | h2) | h3
  · exact Or.inl (Or.inl (hc h1))
  · obtain ⟨j, w, hw, rfl⟩ := mem_iUnion.mp h2
    exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, w, ht hw, rfl⟩))
  · exact Or.inr h3

theorem fullConfigExc_subset {Core T0 A_core A_T0 : Set P} {E : P} {k : ℝ}
    (hc : A_core ⊆ Core) (ht : A_T0 ⊆ T0) :
    fullConfigExc A_core A_T0 E k ⊆ fullConfig Core T0 E k := by
  intro z hz
  rcases hz with hr | ⟨w, hw, rfl⟩
  · exact Or.inl (rightArmExc_subset hc ht hr)
  · exact Or.inr ⟨w, rightArmExc_subset hc ht hw, rfl⟩

theorem countable_rightArmExc {A_core A_T0 : Set P} {E : P} {k : ℝ}
    (hc : A_core.Countable) (ht : A_T0.Countable) :
    (rightArmExc A_core A_T0 E k).Countable := by
  unfold rightArmExc rightArm
  exact (hc.union (Set.countable_iUnion fun j => ht.image (simIter E k j))).union (Set.countable_singleton E)

theorem countable_fullConfigExc {A_core A_T0 : Set P} {E : P} {k : ℝ}
    (hc : A_core.Countable) (ht : A_T0.Countable) :
    (fullConfigExc A_core A_T0 E k).Countable := by
  have hr := countable_rightArmExc (E := E) (k := k) hc ht
  exact hr.union (hr.image mirrorX)

theorem isCompact_rightArmExc {A_core A_T0 : Set P} {E : P} {k m Rmax : ℝ}
    (hc : IsCompact A_core) (ht : IsCompact A_T0)
    (hk0 : 0 < k) (hk1 : k < 1) (hm : 0 < m) (hR : 0 ≤ Rmax)
    (hT0_max : ∀ z ∈ A_T0, dist E z ≤ Rmax * m) :
    IsCompact (rightArmExc A_core A_T0 E k) := by
  -- 复用 R12K 的紧性证明思想：直接由 `fullConfig` 闭集交半空间？更直接：直接证明 `rightArm` 紧性，无需半空间假定！
  set U : Set P := (⋃ j : ℕ, simIter E k j '' A_T0) ∪ {E}
  have hU_bdd : Bornology.IsBounded U := by
    refine (Metric.isBounded_closedBall (x := E) (r := Rmax * m)).subset ?_
    intro z hz
    rw [Metric.mem_closedBall]
    rcases hz with hT | hE
    · obtain ⟨j, ⟨w, hw, rfl⟩⟩ := mem_iUnion.mp hT
      rw [dist_comm, simIter_dist_fix hk0.le]
      calc
        k ^ j * dist E w ≤ 1 * (Rmax * m) :=
          mul_le_mul (pow_le_one₀ hk0.le hk1.le) (hT0_max w hw) dist_nonneg zero_le_one
        _ = Rmax * m := one_mul _
    · rw [mem_singleton_iff] at hE; subst hE; rw [dist_self]; positivity
  have hU_closed : IsClosed U := by
    rw [← isSeqClosed_iff_isClosed]
    intro u z hu hlim
    by_cases hfreqE : ∃ᶠ n in atTop, u n = E
    · have hzE : z = E := by
        apply eq_of_forall_dist_le
        intro ε hε
        have hev : ∀ᶠ n in atTop, dist (u n) z < ε :=
          (tendsto_iff_dist_tendsto_zero.mp hlim).eventually (gt_mem_nhds hε)
        obtain ⟨n, hn_eq, hn_lt⟩ := (hfreqE.and_eventually hev).exists
        rw [hn_eq, dist_comm] at hn_lt; exact hn_lt.le
      rw [hzE]; exact Or.inr rfl
    · rw [Filter.not_frequently] at hfreqE
      obtain ⟨N₀, hN₀⟩ := hfreqE.exists_forall_of_atTop
      have hmemT : ∀ n ≥ N₀, ∃ j : ℕ, u n ∈ simIter E k j '' A_T0 := by
        intro n hn
        rcases hu n with hT | hE
        · exact mem_iUnion.mp hT
        · exact absurd (mem_singleton_iff.mp hE) (hN₀ n hn)
      by_cases hbdd_j : ∃ M : ℕ, ∀ n ≥ N₀, ∃ j < M, u n ∈ simIter E k j '' A_T0
      · obtain ⟨M, hM⟩ := hbdd_j
        let F : Set P := ⋃ j ∈ Finset.range M, simIter E k j '' A_T0
        have hF_compact : IsCompact F :=
          (Finset.range M).isCompact_biUnion fun j _ => ht.image (continuous_simIter E k j)
        have hF_ev : ∀ᶠ n in atTop, u n ∈ F := by
          refine eventually_atTop.mpr ⟨N₀, fun n hn => ?_⟩
          obtain ⟨j, hj, hmem⟩ := hM n hn
          exact mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj, hmem⟩
        obtain ⟨j, _, hjz⟩ := mem_iUnion₂.mp (hF_compact.isClosed.mem_of_tendsto hlim hF_ev)
        exact Or.inl (mem_iUnion.mpr ⟨j, hjz⟩)
      · have hzE : z = E := by
          apply eq_of_forall_dist_le
          intro ε hε
          have hε2 : 0 < ε / 2 := half_pos hε
          have hpow_lim : Tendsto (fun j : ℕ => k ^ j * (Rmax * m)) atTop (𝓝 0) := by
            simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hk0.le hk1).mul_const (Rmax * m)
          obtain ⟨J, hJ⟩ := (hpow_lim.eventually (gt_mem_nhds hε2)).exists_forall_of_atTop
          obtain ⟨N₁, hN₁⟩ := (tendsto_iff_dist_tendsto_zero.mp hlim |>.eventually (gt_mem_nhds hε2)).exists_forall_of_atTop
          have hunbdd : ∃ n ≥ max N₀ N₁, ∀ j < J, u n ∉ simIter E k j '' A_T0 := by
            by_contra hall
            push Not at hall
            apply hbdd_j
            have hfin : ∀ n : ℕ, ∃ j : ℕ, n ≥ N₀ → u n ∈ simIter E k j '' A_T0 := by
              intro n
              by_cases hn : n ≥ N₀
              · obtain ⟨j, hj⟩ := hmemT n hn; exact ⟨j, fun _ => hj⟩
              · exact ⟨0, fun h => (hn h).elim⟩
            choose jfn hjfn using hfin
            refine ⟨max J ((Finset.range (max N₀ N₁)).sup jfn + 1), fun n hn => ?_⟩
            by_cases hbig : n ≥ max N₀ N₁
            · obtain ⟨j, hjJ, hmem⟩ := hall n hbig
              exact ⟨j, lt_of_lt_of_le hjJ (le_max_left _ _), hmem⟩
            · have hlt : n < max N₀ N₁ := Nat.lt_of_not_ge hbig
              have hjle := Finset.le_sup (f := jfn) (Finset.mem_range.mpr hlt)
              exact ⟨jfn n, lt_of_lt_of_le (Nat.lt_succ_of_le hjle) (le_max_right _ _), hjfn n hn⟩
          obtain ⟨n, hn, hnot_small⟩ := hunbdd
          obtain ⟨j, hj_mem⟩ := hmemT n (le_trans (le_max_left _ _) hn)
          have hj_ge : J ≤ j := by
            by_contra hlt; exact hnot_small j (Nat.lt_of_not_ge hlt) hj_mem
          obtain ⟨w, hw, huw⟩ := hj_mem
          have hduE : dist (u n) E < ε / 2 := by
            rw [← huw, dist_comm, simIter_dist_fix hk0.le]
            exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hT0_max w hw) (pow_nonneg hk0.le j)) (hJ j hj_ge)
          have hduz : dist z (u n) < ε / 2 := by
            rw [dist_comm]; exact hN₁ n (le_trans (le_max_right _ _) hn)
          linarith [dist_triangle z (u n) E]
        rw [hzE]; exact Or.inr rfl
  have heq : rightArmExc A_core A_T0 E k = A_core ∪ U := by
    unfold rightArmExc rightArm; simp [U]
  rw [heq]
  exact hc.union (Metric.isCompact_of_isClosed_isBounded hU_closed hU_bdd)

/-- 完整双臂自相似例外集的紧性（直接调用 `R12K.isCompact_fullConfig`）。 -/
theorem isCompact_fullConfigExc {A_core A_T0 : Set P} {E : P} {k m Rmax : ℝ}
    (hc : IsCompact A_core) (ht : IsCompact A_T0)
    (hk0 : 0 < k) (hk1 : k < 1) (hm : 0 < m) (hR : 0 ≤ Rmax)
    (hT0_max : ∀ z ∈ A_T0, dist E z ≤ Rmax * m) :
    IsCompact (fullConfigExc A_core A_T0 E k) :=
  isCompact_fullConfig hc ht hk0 hk1 hm hR hT0_max

/-- 自相似模板塔 `{simIter E k j '' T0}_{j : ℕ}` 在任何非终端点 `p ≠ E` 处局部有限。 -/
theorem locallyFinite_simIter_away_from_E {T0 : Set P} {E : P} {k m Rmax : ℝ}
    (hk0 : 0 < k) (hk1 : k < 1)
    (hT0_max : ∀ z ∈ T0, dist E z ≤ Rmax * m)
    {p : P} (hpE : p ≠ E) :
    ∃ U ∈ 𝓝 p, {j : ℕ | (simIter E k j '' T0 ∩ U).Nonempty}.Finite := by
  set r : ℝ := dist p E / 2
  have hr : 0 < r := half_pos (dist_pos.mpr hpE)
  have hpow_lim : Tendsto (fun j : ℕ => k ^ j * (Rmax * m)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hk0.le hk1).mul_const (Rmax * m)
  obtain ⟨J, hJ⟩ := (hpow_lim.eventually (gt_mem_nhds hr)).exists_forall_of_atTop
  refine ⟨Metric.ball p r, Metric.ball_mem_nhds p hr, (Set.finite_lt_nat J).subset ?_⟩
  rintro j ⟨z, ⟨w, hw, rfl⟩, hzball⟩
  by_contra hnot
  have hjJ : J ≤ j := Nat.le_of_not_lt hnot
  have hdzE : dist E (simIter E k j w) < r := by
    rw [simIter_dist_fix hk0.le]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hT0_max w hw) (pow_nonneg hk0.le j)) (hJ j hjJ)
  have hdpz : dist p (simIter E k j w) < r := by
    rw [dist_comm]; exact Metric.mem_ball.mp hzball
  have htri := dist_triangle p (simIter E k j w) E
  rw [dist_comm (simIter E k j w) E] at htri
  have hr_eq : r = dist p E / 2 := rfl
  linarith

/-- 有限偏移层间不相交归约：若 `∀ z ∈ T0, Rmin * m ≤ dist E z ≤ Rmax * m` 且 `k ^ d * Rmax < Rmin`，
    则所有层距 `≥ d` 的模板层两两严格空交。 -/
theorem simIter_layer_disjoint_of_offset {T0 : Set P} {E : P} {k m Rmin Rmax : ℝ} {d : ℕ}
    (hk0 : 0 < k) (hk1 : k < 1) (hm : 0 < m)
    (hT0_min : ∀ z ∈ T0, Rmin * m ≤ dist E z)
    (hT0_max : ∀ z ∈ T0, dist E z ≤ Rmax * m)
    (hgap : k ^ d * Rmax < Rmin)
    {i j : ℕ} (hij : i + d ≤ j) :
    (simIter E k i '' T0) ∩ (simIter E k j '' T0) = ∅ := by
  ext z
  simp only [mem_inter_iff, mem_image, mem_empty_iff_false, iff_false, not_and]
  rintro ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, hEq⟩
  have hdist : dist E (simIter E k i w₁) = dist E (simIter E k j w₂) := by rw [hEq]
  rw [simIter_dist_fix hk0.le, simIter_dist_fix hk0.le] at hdist
  have hkj : k ^ j ≤ k ^ i * k ^ d := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one hk0.le hk1.le hij
  have h1 : k ^ i * (Rmin * m) ≤ k ^ i * dist E w₁ :=
    mul_le_mul_of_nonneg_left (hT0_min w₁ hw₁) (pow_nonneg hk0.le i)
  have h2 : k ^ j * dist E w₂ ≤ (k ^ i * k ^ d) * (Rmax * m) :=
    mul_le_mul hkj (hT0_max w₂ hw₂) dist_nonneg (mul_nonneg (pow_nonneg hk0.le i) (pow_nonneg hk0.le d))
  have hstrict : (k ^ i * k ^ d) * (Rmax * m) < k ^ i * (Rmin * m) := by
    have hpos : 0 < k ^ i * m := mul_pos (pow_pos hk0 i) hm
    have := mul_lt_mul_of_pos_right hgap hpos
    linarith
  linarith

/-- 核心与深层模板的不相交归约：若 `∀ z ∈ Core, Rcore * m ≤ dist E z` 且 `k ^ d * Rmax < Rcore`，
    则对一切 `j ≥ d`，`Core ∩ (simIter E k j '' T0) = ∅`。 -/
theorem core_layer_disjoint_of_offset {Core T0 : Set P} {E : P} {k m Rcore Rmax : ℝ} {d : ℕ}
    (hk0 : 0 < k) (hk1 : k < 1) (hm : 0 < m)
    (hCore_min : ∀ z ∈ Core, Rcore * m ≤ dist E z)
    (hT0_max : ∀ z ∈ T0, dist E z ≤ Rmax * m)
    (hgap : k ^ d * Rmax < Rcore)
    {j : ℕ} (hj : d ≤ j) :
    Core ∩ (simIter E k j '' T0) = ∅ := by
  ext z
  simp only [mem_inter_iff, mem_image, mem_empty_iff_false, iff_false, not_and]
  rintro hzC ⟨w, hw, rfl⟩
  have h1 := hCore_min _ hzC
  rw [simIter_dist_fix hk0.le] at h1
  have hkj : k ^ j ≤ k ^ d := pow_le_pow_of_le_one hk0.le hk1.le hj
  have h2 : k ^ j * dist E w ≤ k ^ d * (Rmax * m) :=
    mul_le_mul hkj (hT0_max w hw) dist_nonneg (pow_nonneg hk0.le d)
  have h3 : k ^ d * (Rmax * m) < Rcore * m := by
    have := mul_lt_mul_of_pos_right hgap hm
    linarith
  linarith

/-- 层对偏移归约（对 `i < j`）：利用 `simIter E k i` 的单射性，把任意层对交集归约到第 `0` 层与第 `j - i` 层的交集。 -/
theorem simIter_layer_inter_reduce {T0 : Set P} {E : P} {k : ℝ} (hk : 0 < k)
    {i j : ℕ} (hij : i ≤ j) :
    (simIter E k i '' T0) ∩ (simIter E k j '' T0) =
      simIter E k i '' (T0 ∩ (simIter E k (j - i) '' T0)) := by
  have hinj : Function.Injective (simIter E k i) := by
    intro x y hxy
    have h0 : dist (simIter E k i x) (simIter E k i y) = 0 := by rw [hxy, dist_self]
    rw [simIter_dist hk.le] at h0
    have hd : dist x y = 0 := (mul_eq_zero.mp h0).resolve_left (pow_pos hk i).ne'
    exact dist_eq_zero.mp hd
  have hsplit : j = i + (j - i) := (Nat.add_sub_of_le hij).symm
  ext z
  constructor
  · rintro ⟨⟨w₁, hw₁, rfl⟩, ⟨w₂, hw₂, hEq⟩⟩
    rw [hsplit, simIter_add] at hEq
    have hw : w₁ = simIter E k (j - i) w₂ := hinj hEq.symm
    exact ⟨w₁, ⟨hw₁, w₂, hw₂, hw.symm⟩, rfl⟩
  · rintro ⟨w₁, ⟨hw₁, ⟨w₂, hw₂, hwEq⟩⟩, rfl⟩
    refine ⟨⟨w₁, hw₁, rfl⟩, ⟨w₂, hw₂, ?_⟩⟩
    rw [hsplit, simIter_add, hwEq]

/-- 实构型具体参数区间的有限偏移代数界：
    对 `0.036 < k < 0.038`，自动导出 `k^3 * 987 < 1.35`（仅需 `d ∈ {1, 2}`）与 `k^2 * 987 < 33.4`（仅需 `j ∈ {0, 1}`）。 -/
theorem concrete_param_layer_disjoint_bounds {k : ℝ} (hk_lo : 0.036 < k) (hk_hi : k < 0.038) :
    k ^ 3 * (987 : ℝ) < 1.35 ∧ k ^ 2 * (987 : ℝ) < 33.4 := by
  have hk0 : 0 < k := by linarith
  have hk2 : k ^ 2 < (0.038 : ℝ) ^ 2 := by nlinarith
  have hk3 : k ^ 3 < (0.038 : ℝ) ^ 3 := by
    have : k ^ 2 * k < (0.038 : ℝ) ^ 2 * 0.038 := by nlinarith
    linarith
  constructor <;> nlinarith

/-- 由有限偏移交集检验自动推出**全体** `i ≠ j` 的模板层交集落入 `rightArmExc`！ -/
theorem all_layer_inter_subset_exc
    {T0 A_core A_T0 : Set P} {E : P} {k m Rmin Rmax : ℝ} {d_T : ℕ}
    (hk0 : 0 < k) (hk1 : k < 1) (hm : 0 < m)
    (hT0_min : ∀ z ∈ T0, Rmin * m ≤ dist E z)
    (hT0_max : ∀ z ∈ T0, dist E z ≤ Rmax * m)
    (hgap : k ^ d_T * Rmax < Rmin)
    (hfin_inter : ∀ d : ℕ, 1 ≤ d → d < d_T → T0 ∩ (simIter E k d '' T0) ⊆ A_T0)
    {i j : ℕ} (hij : i ≠ j) :
    (simIter E k i '' T0) ∩ (simIter E k j '' T0) ⊆ rightArmExc A_core A_T0 E k := by
  suffices hlt : ∀ a b : ℕ, a < b →
      (simIter E k a '' T0) ∩ (simIter E k b '' T0) ⊆ rightArmExc A_core A_T0 E k by
    rcases lt_or_gt_of_ne hij with h1 | h2
    · exact hlt i j h1
    · rw [inter_comm]; exact hlt j i h2
  intro a b hab
  by_cases hfar : a + d_T ≤ b
  · rw [simIter_layer_disjoint_of_offset hk0 hk1 hm hT0_min hT0_max hgap hfar]
    exact empty_subset _
  · rw [simIter_layer_inter_reduce hk0 hab.le]
    have hd1 : 1 ≤ b - a := by omega
    have hd2 : b - a < d_T := by omega
    rintro z ⟨w, hw, rfl⟩
    exact Or.inl (Or.inr (mem_iUnion.mpr ⟨a, w, hfin_inter (b - a) hd1 hd2 hw, rfl⟩))

/-- 右臂自相似构型 `rightArm Core T0 E k` 的 `DT.Regular` 组装主定理。 -/
theorem regular_rightArm
    {Core T0 A_core A_T0 : Set P} {E : P} {k m Rmax : ℝ} {h : P → ℝ}
    (hCore_comp : IsCompact Core) (hT0_comp : IsCompact T0)
    (hAcore_comp : IsCompact A_core) (hAT0_comp : IsCompact A_T0)
    (hAT0_sub : A_T0 ⊆ T0)
    (hk0 : 0 < k) (hk1 : k < 1) (hm : 0 < m) (hR : 0 ≤ Rmax)
    (hT0_max : ∀ z ∈ T0, dist E z ≤ Rmax * m)
    (hlabel_iter : ∀ j : ℕ, ∀ x ∈ T0, ∀ y ∈ T0,
      |h (simIter E k j y) - h (simIter E k j x)| = k ^ j * |h y - h x|)
    (hreg_core : Regular Core A_core h)
    (hreg_T0 : Regular T0 A_T0 h)
    (hinter_core : ∀ j : ℕ, Core ∩ (simIter E k j '' T0) ⊆ rightArmExc A_core A_T0 E k)
    (hinter_layers : ∀ i j : ℕ, i ≠ j →
      (simIter E k i '' T0) ∩ (simIter E k j '' T0) ⊆ rightArmExc A_core A_T0 E k) :
    Regular (rightArm Core T0 E k) (rightArmExc A_core A_T0 E k) h := by
  let A := rightArmExc A_core A_T0 E k
  have hA_closed : IsClosed A :=
    (isCompact_rightArmExc hAcore_comp hAT0_comp hk0 hk1 hm hR
      (fun z hz => hT0_max z (hAT0_sub hz))).isClosed
  -- 索引类型 `Option ℕ`：`none ↦ Core`，`some j ↦ simIter E k j '' T0`
  let F : Option ℕ → Set P
    | none => Core
    | some j => simIter E k j '' T0
  have hcov : rightArm Core T0 E k ⊆ A ∪ ⋃ idx : Option ℕ, F idx := by
    intro z hz
    rcases hz with (hC | hT) | hE
    · exact Or.inr (mem_iUnion.mpr ⟨none, hC⟩)
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hT
      exact Or.inr (mem_iUnion.mpr ⟨some j, hj⟩)
    · exact Or.inl (Or.inr hE)
  have hlocfin : ∀ p ∈ rightArm Core T0 E k, p ∉ A →
      ∃ U ∈ 𝓝 p, {idx : Option ℕ | (F idx ∩ U).Nonempty}.Finite := by
    intro p _ hpA
    have hpE : p ≠ E := fun hEq => hpA (Or.inr hEq)
    obtain ⟨U, hU, hfin⟩ := locallyFinite_simIter_away_from_E hk0 hk1 hT0_max hpE
    refine ⟨U, hU, ?_⟩
    have hsub : {idx : Option ℕ | (F idx ∩ U).Nonempty} ⊆
        insert none (Option.some '' {j : ℕ | (simIter E k j '' T0 ∩ U).Nonempty}) := by
      intro idx hidx
      cases idx with
      | none => exact Or.inl rfl
      | some j => exact Or.inr ⟨j, hidx, rfl⟩
    exact ((hfin.image Option.some).insert none).subset hsub
  have hclosed : ∀ idx : Option ℕ, IsClosed (F idx) := by
    intro idx; cases idx with
    | none => exact hCore_comp.isClosed
    | some j => exact (hT0_comp.image (continuous_simIter E k j)).isClosed
  have hdisj : ∀ idx₁ idx₂ : Option ℕ, idx₁ ≠ idx₂ → F idx₁ ∩ F idx₂ ⊆ A := by
    intro idx₁ idx₂ hne
    cases idx₁ with
    | none =>
      cases idx₂ with
      | none => exact (hne rfl).elim
      | some j => exact hinter_core j
    | some i =>
      cases idx₂ with
      | none => rw [inter_comm]; exact hinter_core i
      | some j => exact hinter_layers i j (fun hEq => hne (congrArg Option.some hEq))
  have hreg_each : ∀ idx : Option ℕ, Regular (F idx) A h := by
    intro idx; cases idx with
    | none =>
      exact regular_mono_exc (fun z hz => Or.inl (Or.inl hz)) hreg_core
    | some j =>
      refine regular_mono_exc (fun z hz => Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hz⟩))) ?_
      exact regular_simIter E hk0 j (hlabel_iter j) hreg_T0
  exact regular_of_locallyFinite_cover hA_closed hcov hlocfin hclosed hdisj hreg_each

/-- **完整双臂自相似构型 `fullConfig Core T0 E k` 的正则性与可数紧例外集总装定理**
    （精确保留中央圆弧在 `(0, 1)` 处与轴向柱 `Z` 非基点处的正则性，无需将 `(0, 1)` 或 `Z:l` 塞入例外集 `A`！）：
    以 `RealConfigIdx`（`center ↦ Core ∪ mirrorX '' Core`, `right j ↦ simIter^j(T0)`, `left j ↦ mirrorX(simIter^j(T0))`）
    作为局部有限覆盖族，由有限偏移交集检验一次性推出：
    1. `IsCompact (fullConfig Core T0 E k)`；
    2. `IsCompact (fullConfigExc A_core A_T0 E k)`；
    3. `(fullConfigExc A_core A_T0 E k).Countable`；
    4. `fullConfigExc A_core A_T0 E k ⊆ fullConfig Core T0 E k`；
    5. `DT.Regular (fullConfig Core T0 E k) (fullConfigExc A_core A_T0 E k) h`。 -/
theorem fullConfig_regular_bundle
    {Core T0 A_core A_T0 : Set P} {E : P} {k m Rmin Rmax Rcore : ℝ} {d_T d_C : ℕ} {h : P → ℝ}
    (hCore_comp : IsCompact Core) (hT0_comp : IsCompact T0)
    (hAcore_comp : IsCompact A_core) (hAT0_comp : IsCompact A_T0)
    (hAcore_count : A_core.Countable) (hAT0_count : A_T0.Countable)
    (hAcore_sub : A_core ⊆ Core) (hAT0_sub : A_T0 ⊆ T0)
    (hk0 : 0 < k) (hk1 : k < 1) (hm : 0 < m) (hR : 0 ≤ Rmax)
    (hT0_min : ∀ z ∈ T0, Rmin * m ≤ dist E z)
    (hT0_max : ∀ z ∈ T0, dist E z ≤ Rmax * m)
    (hCore_min : ∀ z ∈ Core, Rcore * m ≤ dist E z)
    (hCore_x : ∀ z ∈ Core, 0 ≤ z 0)
    (hT0_x_pos : ∀ z ∈ T0, 0 < z 0)
    (hgap_rx : Rmax * m * k < E 0)
    (hgap_T : k ^ d_T * Rmax < Rmin)
    (hgap_C : k ^ d_C * Rmax < Rcore)
    (hlabel_iter : ∀ j : ℕ, ∀ x ∈ T0, ∀ y ∈ T0,
      |h (simIter E k j y) - h (simIter E k j x)| = k ^ j * |h y - h x|)
    (hlabel_mirror : ∀ j : ℕ, ∀ x ∈ simIter E k j '' T0, ∀ y ∈ simIter E k j '' T0,
      |h (mirrorX y) - h (mirrorX x)| = |h y - h x|)
    (hreg_core_symm : Regular (Core ∪ mirrorX '' Core) (A_core ∪ mirrorX '' A_core) h)
    (hreg_T0 : Regular T0 A_T0 h)
    (hfin_inter_T : ∀ d : ℕ, 1 ≤ d → d < d_T → T0 ∩ (simIter E k d '' T0) ⊆ A_T0)
    (hfin_inter_C : ∀ j : ℕ, j < d_C → Core ∩ (simIter E k j '' T0) ⊆ rightArmExc A_core A_T0 E k) :
    IsCompact (fullConfig Core T0 E k) ∧
    IsCompact (fullConfigExc A_core A_T0 E k) ∧
    (fullConfigExc A_core A_T0 E k).Countable ∧
    fullConfigExc A_core A_T0 E k ⊆ fullConfig Core T0 E k ∧
    Regular (fullConfig Core T0 E k) (fullConfigExc A_core A_T0 E k) h := by
  have hK_comp : IsCompact (fullConfig Core T0 E k) :=
    isCompact_fullConfig hCore_comp hT0_comp hk0 hk1 hm hR hT0_max
  have hA_comp : IsCompact (fullConfigExc A_core A_T0 E k) :=
    isCompact_fullConfigExc hAcore_comp hAT0_comp hk0 hk1 hm hR (fun z hz => hT0_max z (hAT0_sub hz))
  have hA_count : (fullConfigExc A_core A_T0 E k).Countable :=
    countable_fullConfigExc hAcore_count hAT0_count
  have hA_sub : fullConfigExc A_core A_T0 E k ⊆ fullConfig Core T0 E k :=
    fullConfigExc_subset hAcore_sub hAT0_sub
  refine ⟨hK_comp, hA_comp, hA_count, hA_sub, ?_⟩
  -- 证明右臂所有模板层严格位于右半平面 x > 0
  have hlayer_x_pos : ∀ j : ℕ, ∀ z ∈ simIter E k j '' T0, 0 < z 0 := by
    rintro j z ⟨w, hw, rfl⟩
    cases j with
    | zero => simpa [simIter_zero] using hT0_x_pos w hw
    | succ n =>
      have hpow : k ^ (n + 1) ≤ k := by
        simpa [pow_one] using pow_le_pow_of_le_one hk0.le hk1.le (Nat.succ_pos n)
      have hcoord : E 0 - (simIter E k (n + 1) w) 0 ≤ dist E (simIter E k (n + 1) w) := by
        have h1 : (E 0 - (simIter E k (n + 1) w) 0) ^ 2 ≤ dist E (simIter E k (n + 1) w) ^ 2 := by
          rw [dist_eq_norm, norm2]; simp only [PiLp.sub_apply]
          nlinarith [sq_nonneg (E 1 - (simIter E k (n + 1) w) 1)]
        nlinarith [dist_nonneg (x := E) (y := simIter E k (n + 1) w)]
      rw [simIter_dist_fix hk0.le] at hcoord
      have hdz : k ^ (n + 1) * dist E w ≤ Rmax * m * k := by
        calc
          k ^ (n + 1) * dist E w ≤ k * (Rmax * m) := mul_le_mul hpow (hT0_max w hw) dist_nonneg hk0.le
          _ = Rmax * m * k := by ring
      linarith
  have hright_all_core : ∀ j : ℕ, Core ∩ (simIter E k j '' T0) ⊆ rightArmExc A_core A_T0 E k := by
    intro j
    by_cases hj : j < d_C
    · exact hfin_inter_C j hj
    · rw [core_layer_disjoint_of_offset hk0 hk1 hm hCore_min hT0_max hgap_C (Nat.le_of_not_lt hj)]
      exact empty_subset _
  have hright_all_layers : ∀ i j : ℕ, i ≠ j →
      (simIter E k i '' T0) ∩ (simIter E k j '' T0) ⊆ rightArmExc A_core A_T0 E k :=
    fun _ _ hij => all_layer_inter_subset_exc hk0 hk1 hm hT0_min hT0_max hgap_T hfin_inter_T hij
  let A := fullConfigExc A_core A_T0 E k
  let F : RealConfigIdx → Set P
    | .center => Core ∪ mirrorX '' Core
    | .right j => simIter E k j '' T0
    | .left j => mirrorX '' (simIter E k j '' T0)
  have hcov : fullConfig Core T0 E k ⊆ A ∪ ⋃ idx : RealConfigIdx, F idx := by
    intro z hz
    rcases hz with ((hC | hT) | hE) | ⟨w, ((hC | hT) | hE), rfl⟩
    · exact Or.inr (mem_iUnion.mpr ⟨.center, Or.inl hC⟩)
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hT
      exact Or.inr (mem_iUnion.mpr ⟨.right j, hj⟩)
    · exact Or.inl (Or.inl (Or.inr hE))
    · exact Or.inr (mem_iUnion.mpr ⟨.center, Or.inr ⟨w, hC, rfl⟩⟩)
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hT
      exact Or.inr (mem_iUnion.mpr ⟨.left j, ⟨w, hj, rfl⟩⟩)
    · exact Or.inl (Or.inr ⟨w, Or.inr hE, rfl⟩)
  have hlocfin : ∀ p ∈ fullConfig Core T0 E k, p ∉ A →
      ∃ U ∈ 𝓝 p, {idx : RealConfigIdx | (F idx ∩ U).Nonempty}.Finite := by
    intro p _ hpA
    have hpE : p ≠ E := fun hEq => hpA (Or.inl (Or.inr hEq))
    have hpmE : p ≠ mirrorX E := fun hEq => hpA (Or.inr ⟨E, Or.inr rfl, hEq.symm⟩)
    have hmpE : mirrorX p ≠ E := fun hEq => hpmE (by rw [← mirrorX_involutive p, hEq])
    obtain ⟨U₁, hU₁, hfin₁⟩ := locallyFinite_simIter_away_from_E hk0 hk1 hT0_max hpE
    obtain ⟨U₂, hU₂, hfin₂⟩ := locallyFinite_simIter_away_from_E hk0 hk1 hT0_max hmpE
    have hpreU₂ : mirrorX ⁻¹' U₂ ∈ 𝓝 p := continuous_mirrorX.continuousAt.preimage_mem_nhds hU₂
    refine ⟨U₁ ∩ mirrorX ⁻¹' U₂, Filter.inter_mem hU₁ hpreU₂, ?_⟩
    set S₁ := {j : ℕ | (simIter E k j '' T0 ∩ U₁).Nonempty}
    set S₂ := {j : ℕ | (simIter E k j '' T0 ∩ U₂).Nonempty}
    have hsub : {idx : RealConfigIdx | (F idx ∩ (U₁ ∩ mirrorX ⁻¹' U₂)).Nonempty} ⊆
        insert RealConfigIdx.center ((RealConfigIdx.right '' S₁) ∪ (RealConfigIdx.left '' S₂)) := by
      intro idx ⟨z, hzF, hzU₁, hzU₂⟩
      cases idx with
      | center => exact Or.inl rfl
      | right j => exact Or.inr (Or.inl ⟨j, ⟨z, hzF, hzU₁⟩, rfl⟩)
      | left j =>
        obtain ⟨w, hw, rfl⟩ := hzF
        have hwU₂ : w ∈ U₂ := by simpa [mem_preimage, mirrorX_involutive] using hzU₂
        exact Or.inr (Or.inr ⟨j, ⟨w, hw, hwU₂⟩, rfl⟩)
    exact (((hfin₁.image RealConfigIdx.right).union (hfin₂.image RealConfigIdx.left)).insert .center).subset hsub
  have hclosed : ∀ idx : RealConfigIdx, IsClosed (F idx) := by
    intro idx; cases idx with
    | center => exact (hCore_comp.union (hCore_comp.image continuous_mirrorX)).isClosed
    | right j => exact (hT0_comp.image (continuous_simIter E k j)).isClosed
    | left j => exact ((hT0_comp.image (continuous_simIter E k j)).image continuous_mirrorX).isClosed
  have hdisj : ∀ idx₁ idx₂ : RealConfigIdx, idx₁ ≠ idx₂ → F idx₁ ∩ F idx₂ ⊆ A := by
    intro idx₁ idx₂ hne z ⟨hz₁, hz₂⟩
    cases idx₁ with
    | center =>
      cases idx₂ with
      | center => exact (hne rfl).elim
      | right j =>
        have hzx : 0 < z 0 := hlayer_x_pos j z hz₂
        rcases hz₁ with hC | ⟨w, hwC, rfl⟩
        · exact Or.inl (hright_all_core j ⟨hC, hz₂⟩)
        · have : (mirrorX w) 0 ≤ 0 := by rw [mirrorX_apply_zero]; linarith [hCore_x w hwC]
          linarith
      | left j =>
        obtain ⟨u, hu, rfl⟩ := hz₂
        have hux : 0 < u 0 := hlayer_x_pos j u hu
        rcases hz₁ with hC | ⟨w, hwC, hEq⟩
        · have : (mirrorX u) 0 < 0 := by rw [mirrorX_apply_zero]; linarith
          linarith [hCore_x _ hC]
        · have hwu : w = u := by
            have := congrArg mirrorX hEq
            rwa [mirrorX_involutive, mirrorX_involutive] at this
          subst hwu
          exact Or.inr ⟨w, hright_all_core j ⟨hwC, hu⟩, rfl⟩
    | right i =>
      cases idx₂ with
      | center =>
        have hzx : 0 < z 0 := hlayer_x_pos i z hz₁
        rcases hz₂ with hC | ⟨w, hwC, rfl⟩
        · exact Or.inl (hright_all_core i ⟨hC, hz₁⟩)
        · have : (mirrorX w) 0 ≤ 0 := by rw [mirrorX_apply_zero]; linarith [hCore_x w hwC]
          linarith
      | right j =>
        exact Or.inl (hright_all_layers i j (fun hEq => hne (congrArg RealConfigIdx.right hEq)) ⟨hz₁, hz₂⟩)
      | left j =>
        have hzx : 0 < z 0 := hlayer_x_pos i z hz₁
        obtain ⟨u, hu, rfl⟩ := hz₂
        have : (mirrorX u) 0 < 0 := by rw [mirrorX_apply_zero]; linarith [hlayer_x_pos j u hu]
        linarith
    | left i =>
      cases idx₂ with
      | center =>
        obtain ⟨u, hu, rfl⟩ := hz₁
        have hux : 0 < u 0 := hlayer_x_pos i u hu
        rcases hz₂ with hC | ⟨w, hwC, hEq⟩
        · have : (mirrorX u) 0 < 0 := by rw [mirrorX_apply_zero]; linarith
          linarith [hCore_x _ hC]
        · have hwu : w = u := by
            have := congrArg mirrorX hEq
            rwa [mirrorX_involutive, mirrorX_involutive] at this
          subst hwu
          exact Or.inr ⟨w, hright_all_core i ⟨hwC, hu⟩, rfl⟩
      | right j =>
        have hzx : 0 < z 0 := hlayer_x_pos j z hz₂
        obtain ⟨u, hu, rfl⟩ := hz₁
        have : (mirrorX u) 0 < 0 := by rw [mirrorX_apply_zero]; linarith [hlayer_x_pos i u hu]
        linarith
      | left j =>
        obtain ⟨u, hu, rfl⟩ := hz₁
        obtain ⟨v, hv, hEq⟩ := hz₂
        have huv : v = u := by
          have := congrArg mirrorX hEq
          rwa [mirrorX_involutive, mirrorX_involutive] at this
        subst huv
        exact Or.inr ⟨v, hright_all_layers i j (fun hEq' => hne (congrArg RealConfigIdx.left hEq')) ⟨hu, hv⟩, rfl⟩
  have hreg_each : ∀ idx : RealConfigIdx, Regular (F idx) A h := by
    intro idx; cases idx with
    | center =>
      refine regular_mono_exc ?_ hreg_core_symm
      rintro z (hC | ⟨w, hwC, rfl⟩)
      · exact Or.inl (Or.inl (Or.inl hC))
      · exact Or.inr ⟨w, Or.inl (Or.inl hwC), rfl⟩
    | right j =>
      refine regular_mono_exc (fun z hz => Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hz⟩)))) ?_
      exact regular_simIter E hk0 j (hlabel_iter j) hreg_T0
    | left j =>
      refine regular_mono_exc ?_
        (regular_mirrorX (hlabel_mirror j) (regular_simIter E hk0 j (hlabel_iter j) hreg_T0))
      rintro z ⟨w, hw, hEq⟩
      exact Or.inr ⟨w, Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hw⟩)), hEq⟩
  exact regular_of_locallyFinite_cover hA_comp.isClosed hcov hlocfin hclosed hdisj hreg_each

/-- 实际重复层模板 `TemplateSpec`（由条带上下轨 + 换向圆弧 + 有限保护射线 + 有限附加孤立点构成），
    直接打包导出 `IsCompact T0`、`IsCompact A_T0`、`A_T0.Countable`、`A_T0 ⊆ T0` 与 `DT.Regular T0 A_T0 h`！ -/
structure TemplateSpec (h : P → ℝ) where
  strip : StripData
  a : ℝ
  b : ℝ
  hab : a ≤ b
  hsub_strip : Icc a b ⊆ Icc strip.lo strip.hi
  u : ℝ → ℝ
  v : ℝ → ℝ
  X : ℝ
  hval_top : ∀ g ∈ Icc a b, h (strip.rail 1 g) = labelTop X u g
  hval_bot : ∀ g ∈ Icc a b, h (strip.rail (-1) g) = labelBot v g
  hu : ∀ g ∈ Ioo a b, HasDerivAt u (strip.speed 1 g) g
  hv : ∀ g ∈ Ioo a b, HasDerivAt v (strip.speed (-1) g) g
  sw : CircleChart
  l₀ : ℝ
  r₀ : ℝ
  hlr₀ : l₀ ≤ r₀
  hspan₀ : r₀ - l₀ < 2 * Real.pi
  sw_ld : ℝ → ℝ
  hsw_l : ∀ t ∈ Ioo l₀ r₀, HasDerivAt (h ∘ sw.atAngle) (sw_ld t) t
  hsw_bound : ∀ t ∈ Ioo l₀ r₀, |sw_ld t| ≤ sw.r
  numRays : ℕ
  rays : Fin numRays → GeoRay
  extra : Finset P

namespace TemplateSpec

def topArc {h : P → ℝ} (M : TemplateSpec h) : Set P := M.strip.rail 1 '' Icc M.a M.b
def botArc {h : P → ℝ} (M : TemplateSpec h) : Set P := M.strip.rail (-1) '' Icc M.a M.b
def swArc {h : P → ℝ} (M : TemplateSpec h) : Set P := M.sw.atAngle '' Icc M.l₀ M.r₀
def rayUnion {h : P → ℝ} (M : TemplateSpec h) : Set P := ⋃ i : Fin M.numRays, (M.rays i).limitSet

/-- 模板完整点集 `T0`：上下条带轨 ∪ 换向圆弧 ∪ 全部保护射线 ∪ 有限附加点集。 -/
def carrier {h : P → ℝ} (M : TemplateSpec h) : Set P :=
  M.topArc ∪ M.botArc ∪ M.swArc ∪ M.rayUnion ∪ (M.extra : Set P)

/-- 模板有限例外集 `A_T0`：弧端点 ∪ 全部保护射线基点。 -/
def excSet {h : P → ℝ} (M : TemplateSpec h) : Set P :=
  {M.strip.rail 1 M.a, M.strip.rail 1 M.b,
   M.strip.rail (-1) M.a, M.strip.rail (-1) M.b,
   M.sw.atAngle M.l₀, M.sw.atAngle M.r₀} ∪
  (⋃ i : Fin M.numRays, {(M.rays i).base})

theorem excSet_finite {h : P → ℝ} (M : TemplateSpec h) : M.excSet.Finite := by
  unfold excSet
  refine (Set.toFinite _).union (Set.finite_iUnion fun _ => Set.finite_singleton _)

theorem excSet_subset_carrier {h : P → ℝ} (M : TemplateSpec h) : M.excSet ⊆ M.carrier := by
  intro z hz
  rcases hz with h1 | h2
  · simp only [mem_insert_iff, mem_singleton_iff] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨M.a, ⟨le_rfl, M.hab⟩, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨M.b, ⟨M.hab, le_rfl⟩, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨M.a, ⟨le_rfl, M.hab⟩, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨M.b, ⟨M.hab, le_rfl⟩, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨M.l₀, ⟨le_rfl, M.hlr₀⟩, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨M.r₀, ⟨M.hlr₀, le_rfl⟩, rfl⟩))
  · obtain ⟨i, hi⟩ := mem_iUnion.mp h2
    rw [mem_singleton_iff] at hi; subst hi
    exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i, (M.rays i).base_mem_limitSet⟩))

theorem isCompact_carrier {h : P → ℝ} (M : TemplateSpec h) : IsCompact M.carrier := by
  have htop : IsCompact M.topArc :=
    isCompact_Icc.image_of_continuousOn
      (fun g hg => (M.strip.hasDerivAt_rail (by norm_num) (M.hsub_strip hg)).continuousAt.continuousWithinAt)
  have hbot : IsCompact M.botArc :=
    isCompact_Icc.image_of_continuousOn
      (fun g hg => (M.strip.hasDerivAt_rail (by norm_num) (M.hsub_strip hg)).continuousAt.continuousWithinAt)
  have hsw : IsCompact M.swArc :=
    isCompact_Icc.image_of_continuousOn
      (fun t _ => (hasDerivAt_circleChart_atAngle M.sw t).continuousAt.continuousWithinAt)
  have hrays : IsCompact M.rayUnion :=
    isCompact_iUnion fun i => (M.rays i).isCompact_limitSet
  exact (((htop.union hbot).union hsw).union hrays).union M.extra.finite_toSet.isCompact

/-- 模板内分片两两交集仅落入 `excSet` 时，直接导出完整 `DT.Regular M.carrier M.excSet h`！ -/
theorem regular_carrier {h : P → ℝ} (M : TemplateSpec h)
    (h_tb : M.topArc ∩ M.botArc ⊆ M.excSet)
    (h_ts : M.topArc ∩ M.swArc ⊆ M.excSet)
    (h_bs : M.botArc ∩ M.swArc ⊆ M.excSet)
    (h_tr : M.topArc ∩ M.rayUnion ⊆ M.excSet)
    (h_br : M.botArc ∩ M.rayUnion ⊆ M.excSet)
    (h_sr : M.swArc ∩ M.rayUnion ⊆ M.excSet)
    (h_rr : ∀ i j : Fin M.numRays, i ≠ j → (M.rays i).limitSet ∩ (M.rays j).limitSet ⊆ M.excSet)
    (h_extra : (M.topArc ∪ M.botArc ∪ M.swArc ∪ M.rayUnion) ∩ (M.extra : Set P) ⊆ M.excSet) :
    Regular M.carrier M.excSet h := by
  have hA_closed : IsClosed M.excSet := M.excSet_finite.isClosed
  have htop_c : IsClosed M.topArc :=
    (isCompact_Icc.image_of_continuousOn
      (fun g hg => (M.strip.hasDerivAt_rail (by norm_num) (M.hsub_strip hg)).continuousAt.continuousWithinAt)).isClosed
  have hbot_c : IsClosed M.botArc :=
    (isCompact_Icc.image_of_continuousOn
      (fun g hg => (M.strip.hasDerivAt_rail (by norm_num) (M.hsub_strip hg)).continuousAt.continuousWithinAt)).isClosed
  have hsw_c : IsClosed M.swArc :=
    (isCompact_Icc.image_of_continuousOn
      (fun t _ => (hasDerivAt_circleChart_atAngle M.sw t).continuousAt.continuousWithinAt)).isClosed
  have hray_c : IsClosed M.rayUnion := (isCompact_iUnion fun i => (M.rays i).isCompact_limitSet).isClosed
  have hreg_top : Regular M.topArc M.excSet h :=
    regular_mono_exc (fun z hz => by
      rcases hz with rfl | rfl <;> exact Or.inl (by simp))
      (StripData.regular_rail_top M.strip M.hsub_strip M.hval_top M.hu)
  have hreg_bot : Regular M.botArc M.excSet h :=
    regular_mono_exc (fun z hz => by
      rcases hz with rfl | rfl <;> exact Or.inl (by simp))
      (StripData.regular_rail_bot M.strip M.hsub_strip M.hval_bot M.hv)
  have hreg_sw : Regular M.swArc M.excSet h :=
    regular_mono_exc (fun z hz => by
      rcases hz with rfl | rfl <;> exact Or.inl (by simp))
      (regular_circleArc M.sw M.hspan₀ M.hsw_l M.hsw_bound)
  have hreg_ray : Regular M.rayUnion M.excSet h :=
    regular_rayFamily M.rays h hA_closed (fun i => Or.inr (mem_iUnion.mpr ⟨i, rfl⟩)) h_rr
  have hreg_tb : Regular (M.topArc ∪ M.botArc) M.excSet h :=
    regular_union_closed hA_closed htop_c hbot_c h_tb hreg_top hreg_bot
  have hreg_tbs : Regular (M.topArc ∪ M.botArc ∪ M.swArc) M.excSet h :=
    regular_union_closed hA_closed (htop_c.union hbot_c) hsw_c
      (fun z ⟨hz1, hz2⟩ => hz1.elim (fun h => h_ts ⟨h, hz2⟩) (fun h => h_bs ⟨h, hz2⟩))
      hreg_tb hreg_sw
  have hreg_tbsr : Regular (M.topArc ∪ M.botArc ∪ M.swArc ∪ M.rayUnion) M.excSet h :=
    regular_union_closed hA_closed ((htop_c.union hbot_c).union hsw_c) hray_c
      (fun z ⟨hz1, hz2⟩ => hz1.elim (fun h1 => h1.elim (fun h => h_tr ⟨h, hz2⟩) (fun h => h_br ⟨h, hz2⟩))
        (fun h => h_sr ⟨h, hz2⟩))
      hreg_tbs hreg_ray
  exact regular_union_finite_isolated hA_closed (((htop_c.union hbot_c).union hsw_c).union hray_c)
    M.extra.finite_toSet h_extra hreg_tbsr

end TemplateSpec

/-- 完整双臂自相似例外集直接满足 `DT.Cover`（借 `DT.countable_cover` 放电紧可数覆盖前提）。 -/
theorem cover_fullConfigExc {Core T0 A_core A_T0 : Set P} {E : P} {k m Rmax : ℝ} {h : P → ℝ}
    (hc : IsCompact A_core) (ht : IsCompact A_T0)
    (hc_cnt : A_core.Countable) (ht_cnt : A_T0.Countable)
    (hAcore_sub : A_core ⊆ Core) (hAT0_sub : A_T0 ⊆ T0)
    (hk0 : 0 < k) (hk1 : k < 1) (hm : 0 < m) (hR : 0 ≤ Rmax)
    (hT0_max : ∀ z ∈ T0, dist E z ≤ Rmax * m)
    (hcont : ContinuousOn h (fullConfig Core T0 E k)) :
    Cover (fullConfigExc A_core A_T0 E k) h :=
  countable_cover
    (isCompact_fullConfigExc hc ht hk0 hk1 hm hR (fun z hz => hT0_max z (hAT0_sub hz)))
    (countable_fullConfigExc hc_cnt ht_cnt)
    (hcont.mono (fullConfigExc_subset hAcore_sub hAT0_sub))

/-- 实构型具体参数区间（`0.036 < k < 0.038, Rmin = 1.35, Rmax = 987, Rcore = 33.4`）的 `fullConfig_regular_bundle` 特化：
    由 `concrete_param_layer_disjoint_bounds` 自动放电全部远层空交，
    将无穷多层交互完全归约为 4 个显式近邻有限交集条件：`T0 ∩ S(T0)`、`T0 ∩ S²(T0)`、`Core ∩ T0`、`Core ∩ S(T0)`！ -/
theorem fullConfig_regular_bundle_concrete
    {Core T0 A_core A_T0 : Set P} {E : P} {k m : ℝ} {h : P → ℝ}
    (hCore_comp : IsCompact Core) (hT0_comp : IsCompact T0)
    (hAcore_comp : IsCompact A_core) (hAT0_comp : IsCompact A_T0)
    (hAcore_count : A_core.Countable) (hAT0_count : A_T0.Countable)
    (hAcore_sub : A_core ⊆ Core) (hAT0_sub : A_T0 ⊆ T0)
    (hk_lo : 0.036 < k) (hk_hi : k < 0.038)
    (hm_lo : 0.000758 < m) (hm_hi : m < 0.000759)
    (hEx : 1.06 < E 0)
    (hT0_min : ∀ z ∈ T0, (1.35 : ℝ) * m ≤ dist E z)
    (hT0_max : ∀ z ∈ T0, dist E z ≤ (987 : ℝ) * m)
    (hCore_min : ∀ z ∈ Core, (33.4 : ℝ) * m ≤ dist E z)
    (hCore_x : ∀ z ∈ Core, 0 ≤ z 0)
    (hT0_x_pos : ∀ z ∈ T0, 0 < z 0)
    (hlabel_iter : ∀ j : ℕ, ∀ x ∈ T0, ∀ y ∈ T0,
      |h (simIter E k j y) - h (simIter E k j x)| = k ^ j * |h y - h x|)
    (hlabel_mirror : ∀ j : ℕ, ∀ x ∈ simIter E k j '' T0, ∀ y ∈ simIter E k j '' T0,
      |h (mirrorX y) - h (mirrorX x)| = |h y - h x|)
    (hreg_core_symm : Regular (Core ∪ mirrorX '' Core) (A_core ∪ mirrorX '' A_core) h)
    (hreg_T0 : Regular T0 A_T0 h)
    (hinter_T1 : T0 ∩ (simIter E k 1 '' T0) ⊆ A_T0)
    (hinter_T2 : T0 ∩ (simIter E k 2 '' T0) ⊆ A_T0)
    (hinter_C0 : Core ∩ T0 ⊆ rightArmExc A_core A_T0 E k)
    (hinter_C1 : Core ∩ (simIter E k 1 '' T0) ⊆ rightArmExc A_core A_T0 E k) :
    IsCompact (fullConfig Core T0 E k) ∧
    IsCompact (fullConfigExc A_core A_T0 E k) ∧
    (fullConfigExc A_core A_T0 E k).Countable ∧
    fullConfigExc A_core A_T0 E k ⊆ fullConfig Core T0 E k ∧
    Regular (fullConfig Core T0 E k) (fullConfigExc A_core A_T0 E k) h := by
  have hb := concrete_param_layer_disjoint_bounds hk_lo hk_hi
  have hgap_rx : (987 : ℝ) * m * k < E 0 := by nlinarith
  refine fullConfig_regular_bundle (Rmin := 1.35) (Rmax := 987) (Rcore := 33.4) (d_T := 3) (d_C := 2)
    hCore_comp hT0_comp hAcore_comp hAT0_comp hAcore_count hAT0_count hAcore_sub hAT0_sub
    (by linarith) (by linarith) (by linarith) (by norm_num)
    hT0_min hT0_max hCore_min hCore_x hT0_x_pos hgap_rx hb.1 hb.2
    hlabel_iter hlabel_mirror hreg_core_symm hreg_T0 ?_ ?_
  · intro d hd1 hd3
    have hcases : d = 1 ∨ d = 2 := by omega
    rcases hcases with rfl | rfl
    · exact hinter_T1
    · exact hinter_T2
  · intro j hj2
    have hcases : j = 0 ∨ j = 1 := by omega
    rcases hcases with rfl | rfl
    · simpa [simIter_zero_image] using hinter_C0
    · exact hinter_C1

/-- 直接接入 `DT.sharp_from_geometry`：从 `fullConfig` 重复结构自动放电 `compact`、`exc`、`count`、`incl`、`reg` 五项前提！ -/
theorem sharp_from_geometry_of_fullConfig
    {U : ℝ} (hu : 1 ≤ U) (up : Core U)
    (T : ℕ → Mesh) (l r E : P)
    (ends : ∀ n, l ∈ (T n).sites ∧ r ∈ (T n).sites) (ne : l ≠ r)
    {Core T0 A_core A_T0 : Set P} {k m Rmin Rmax Rcore : ℝ} {d_T d_C : ℕ} {h : P → ℝ}
    (sub : ∀ n, ∀ x ∈ (T n).sites, x ∈ fullConfig Core T0 E k)
    (cont : ContinuousOn h (fullConfig Core T0 E k))
    (cal : h r - h l = U * dist l r)
    (long : Long T h)
    (hCore_comp : IsCompact Core) (hT0_comp : IsCompact T0)
    (hAcore_comp : IsCompact A_core) (hAT0_comp : IsCompact A_T0)
    (hAcore_count : A_core.Countable) (hAT0_count : A_T0.Countable)
    (hAcore_sub : A_core ⊆ Core) (hAT0_sub : A_T0 ⊆ T0)
    (hk0 : 0 < k) (hk1 : k < 1) (hm : 0 < m) (hR : 0 ≤ Rmax)
    (hT0_min : ∀ z ∈ T0, Rmin * m ≤ dist E z)
    (hT0_max : ∀ z ∈ T0, dist E z ≤ Rmax * m)
    (hCore_min : ∀ z ∈ Core, Rcore * m ≤ dist E z)
    (hCore_x : ∀ z ∈ Core, 0 ≤ z 0)
    (hT0_x_pos : ∀ z ∈ T0, 0 < z 0)
    (hgap_rx : Rmax * m * k < E 0)
    (hgap_T : k ^ d_T * Rmax < Rmin)
    (hgap_C : k ^ d_C * Rmax < Rcore)
    (hlabel_iter : ∀ j : ℕ, ∀ x ∈ T0, ∀ y ∈ T0,
      |h (simIter E k j y) - h (simIter E k j x)| = k ^ j * |h y - h x|)
    (hlabel_mirror : ∀ j : ℕ, ∀ x ∈ simIter E k j '' T0, ∀ y ∈ simIter E k j '' T0,
      |h (mirrorX y) - h (mirrorX x)| = |h y - h x|)
    (hreg_core_symm : Regular (Core ∪ mirrorX '' Core) (A_core ∪ mirrorX '' A_core) h)
    (hreg_T0 : Regular T0 A_T0 h)
    (hfin_inter_T : ∀ d : ℕ, 1 ≤ d → d < d_T → T0 ∩ (simIter E k d '' T0) ⊆ A_T0)
    (hfin_inter_C : ∀ j : ℕ, j < d_C → Core ∩ (simIter E k j '' T0) ⊆ rightArmExc A_core A_T0 E k) :
    Sharp U := by
  obtain ⟨hK_comp, hA_comp, hA_count, hA_sub, hreg⟩ :=
    fullConfig_regular_bundle hCore_comp hT0_comp hAcore_comp hAT0_comp
      hAcore_count hAT0_count hAcore_sub hAT0_sub hk0 hk1 hm hR
      hT0_min hT0_max hCore_min hCore_x hT0_x_pos hgap_rx hgap_T hgap_C
      hlabel_iter hlabel_mirror hreg_core_symm hreg_T0 hfin_inter_T hfin_inter_C
  exact sharp_from_geometry hu up T l r ends ne
    (fullConfig Core T0 E k) (fullConfigExc A_core A_T0 E k)
    hK_comp sub hA_comp hA_count hA_sub h cont cal long hreg

/-- 直接接入 `DT.sharp_adjacent`：自动放电 `compact`、`exc`、`count`、`incl`、`reg` 五项前提！ -/
theorem sharp_adjacent_of_fullConfig
    {T : ℕ → Mesh} {h : P → ℝ} {l r E : P} {U m k Rmin Rmax Rcore : ℝ} {d_T d_C : ℕ}
    {Core T0 A_core A_T0 : Set P}
    (hu : 1 ≤ U) (up : DT.Core U) (center : Center T (fullConfig Core T0 E k))
    (ends : ∀ n, l ∈ (T n).sites ∧ r ∈ (T n).sites) (ne : l ≠ r)
    (sub : ∀ n, ∀ z ∈ (T n).sites, z ∈ fullConfig Core T0 E k)
    (dense : Sample T (fullConfig Core T0 E k))
    (cont : ContinuousOn h (fullConfig Core T0 E k))
    (cal : h r - h l = U * dist l r)
    (L : Window (fullConfig Core T0 E k) (left (fullConfig Core T0 E k)) l m k T h)
    (R : Window (fullConfig Core T0 E k) (right (fullConfig Core T0 E k)) r m k T h)
    (wallsL : L.LocalWalls) (wallsR : R.LocalWalls)
    (testsL : L.Adjacent) (testsR : R.Adjacent)
    (hCore_comp : IsCompact Core) (hT0_comp : IsCompact T0)
    (hAcore_comp : IsCompact A_core) (hAT0_comp : IsCompact A_T0)
    (hAcore_count : A_core.Countable) (hAT0_count : A_T0.Countable)
    (hAcore_sub : A_core ⊆ Core) (hAT0_sub : A_T0 ⊆ T0)
    (hk0 : 0 < k) (hk1 : k < 1) (hm : 0 < m) (hR : 0 ≤ Rmax)
    (hT0_min : ∀ z ∈ T0, Rmin * m ≤ dist E z)
    (hT0_max : ∀ z ∈ T0, dist E z ≤ Rmax * m)
    (hCore_min : ∀ z ∈ Core, Rcore * m ≤ dist E z)
    (hCore_x : ∀ z ∈ Core, 0 ≤ z 0)
    (hT0_x_pos : ∀ z ∈ T0, 0 < z 0)
    (hgap_rx : Rmax * m * k < E 0)
    (hgap_T : k ^ d_T * Rmax < Rmin)
    (hgap_C : k ^ d_C * Rmax < Rcore)
    (hlabel_iter : ∀ j : ℕ, ∀ x ∈ T0, ∀ y ∈ T0,
      |h (simIter E k j y) - h (simIter E k j x)| = k ^ j * |h y - h x|)
    (hlabel_mirror : ∀ j : ℕ, ∀ x ∈ simIter E k j '' T0, ∀ y ∈ simIter E k j '' T0,
      |h (mirrorX y) - h (mirrorX x)| = |h y - h x|)
    (hreg_core_symm : Regular (Core ∪ mirrorX '' Core) (A_core ∪ mirrorX '' A_core) h)
    (hreg_T0 : Regular T0 A_T0 h)
    (hfin_inter_T : ∀ d : ℕ, 1 ≤ d → d < d_T → T0 ∩ (simIter E k d '' T0) ⊆ A_T0)
    (hfin_inter_C : ∀ j : ℕ, j < d_C → Core ∩ (simIter E k j '' T0) ⊆ rightArmExc A_core A_T0 E k) :
    Sharp U := by
  obtain ⟨hK_comp, hA_comp, hA_count, hA_sub, hreg⟩ :=
    fullConfig_regular_bundle hCore_comp hT0_comp hAcore_comp hAT0_comp
      hAcore_count hAT0_count hAcore_sub hAT0_sub hk0 hk1 hm hR
      hT0_min hT0_max hCore_min hCore_x hT0_x_pos hgap_rx hgap_T hgap_C
      hlabel_iter hlabel_mirror hreg_core_symm hreg_T0 hfin_inter_T hfin_inter_C
  exact sharp_adjacent hu up center ends ne hK_comp sub dense hA_comp hA_count hA_sub
    cont cal L R wallsL wallsR testsL testsR hreg

/-! ## 第六部分：五组反例定理（负测试：逐条证明核心假设不可省略） -/

/-- 反例 1（折角未入例外集 `A`）：
    两条单位速度光滑线段在原点成 90° 相接，标签在两臂上均为单位弧长速率，
    但若原点未收入 `A`，则 `¬ DT.Regular K ∅ h`（比值恒为 `√2 > 1.4`）。 -/
theorem counterexample_corner_fails_regular :
    let K₁ : Set P := (fun t : ℝ => vec2 t 0) '' Icc 0 1
    let K₂ : Set P := (fun t : ℝ => vec2 0 t) '' Icc 0 1
    let h : P → ℝ := fun p => p 1 - p 0
    Regular K₁ ∅ h ∧ Regular K₂ ∅ h ∧ ¬ Regular (K₁ ∪ K₂) ∅ h := by
  intro K₁ K₂ h
  refine ⟨?_, ?_, ?_⟩
  · -- K₁ 上 h(t, 0) = -t，满足 1-Lipschitz，故处处 Regular
    intro p _ _ e he
    refine ⟨univ, Filter.univ_mem, fun x hx y hy _ _ => ?_⟩
    rcases hx with ⟨s, _, rfl⟩
    rcases hy with ⟨t, _, rfl⟩
    have hdist : dist (vec2 s 0) (vec2 t 0) = |t - s| := by
      rw [dist_eq_norm]
      have hsq : ‖vec2 s 0 - vec2 t 0‖ ^ 2 = |t - s| ^ 2 := by
        rw [norm2, sq_abs]; simp [vec2, PiLp.sub_apply]; ring
      nlinarith [norm_nonneg (vec2 s 0 - vec2 t 0), abs_nonneg (t - s)]
    rw [hdist]
    have hval : h (vec2 t 0) - h (vec2 s 0) = -(t - s) := by simp [h, vec2]; ring
    rw [hval]
    have habs : -(t - s) ≤ |t - s| := neg_le_abs (t - s)
    nlinarith [abs_nonneg (t - s)]
  · -- K₂ 上 h(0, t) = t，同样 1-Lipschitz
    intro p _ _ e he
    refine ⟨univ, Filter.univ_mem, fun x hx y hy _ _ => ?_⟩
    rcases hx with ⟨s, _, rfl⟩
    rcases hy with ⟨t, _, rfl⟩
    have hdist : dist (vec2 0 s) (vec2 0 t) = |t - s| := by
      rw [dist_eq_norm]
      have hsq : ‖vec2 0 s - vec2 0 t‖ ^ 2 = |t - s| ^ 2 := by
        rw [norm2, sq_abs]; simp [vec2, PiLp.sub_apply]; ring
      nlinarith [norm_nonneg (vec2 0 s - vec2 0 t), abs_nonneg (t - s)]
    rw [hdist]
    have hval : h (vec2 0 t) - h (vec2 0 s) = t - s := by simp [h, vec2]
    rw [hval]
    have habs : t - s ≤ |t - s| := le_abs_self (t - s)
    nlinarith [abs_nonneg (t - s)]
  · -- K₁ ∪ K₂ 在原点处违背 e = 0.4（因 2 > 1.4 * √2，即 4 > 1.96 * 2 = 3.92）
    intro hreg
    have h0 : (0 : P) ∈ K₁ ∪ K₂ := Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, by
      apply PiLp.ext; intro i; fin_cases i <;> simp [vec2]⟩
    obtain ⟨V, hV, hbound⟩ := hreg 0 h0 (by simp) 0.4 (by norm_num)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hV
    set t : ℝ := min 1 (r / 2)
    have ht_pos : 0 < t := lt_min zero_lt_one (half_pos hr_pos)
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have ht_ltr : t < r := by
      have : t ≤ r / 2 := min_le_right _ _
      linarith
    have hxK : vec2 t 0 ∈ K₁ ∪ K₂ := Or.inl ⟨t, ⟨ht_pos.le, ht_le1⟩, rfl⟩
    have hyK : vec2 0 t ∈ K₁ ∪ K₂ := Or.inr ⟨t, ⟨ht_pos.le, ht_le1⟩, rfl⟩
    have hxV : vec2 t 0 ∈ V := hr_sub (by
      rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖vec2 t 0‖ ^ 2 = t ^ 2 := by rw [norm2]; simp [vec2]; ring
      have : ‖vec2 t 0‖ = t := by nlinarith [norm_nonneg (vec2 t 0)]
      rwa [this])
    have hyV : vec2 0 t ∈ V := hr_sub (by
      rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖vec2 0 t‖ ^ 2 = t ^ 2 := by rw [norm2]; simp [vec2]; ring
      have : ‖vec2 0 t‖ = t := by nlinarith [norm_nonneg (vec2 0 t)]
      rwa [this])
    have hle := hbound (vec2 t 0) hxK (vec2 0 t) hyK hxV hyV
    have hval : h (vec2 0 t) - h (vec2 t 0) = 2 * t := by simp [h, vec2]; ring
    rw [hval] at hle
    have hd_sq : dist (vec2 t 0) (vec2 0 t) ^ 2 = 2 * t ^ 2 := by
      rw [dist_eq_norm, norm2]; simp [vec2, PiLp.sub_apply]; ring
    have hle_sq : (2 * t) ^ 2 ≤ ((1 + (0.4 : ℝ)) * dist (vec2 t 0) (vec2 0 t)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hle 2
    rw [mul_pow, mul_pow, hd_sq] at hle_sq
    nlinarith [sq_pos_of_pos ht_pos]

/-- 反例 2（零速度尖点 `v(0) = 0`）：
    半立方抛物线 `γ(t) = (t^2, t^3)` 在 `[-1, 1]` 上全局 `C^∞` 且全局单射，
    标签函数 `h(x, y) = |x| * sign(y)` 沿弧拉回 `l(t) = t * |t|` 处处 `C¹` 且满足
    `∀ t, |l'(t)| = 2|t| ≤ ‖γ'(t)‖`！仅在 `t = 0` 处违反 `γ'(0) ≠ 0`，
    结果在原点处比值 `(h(γ s) - h(γ (-s))) / dist (γ (-s)) (γ s) = 1 / s → +∞`，
    彻底破坏 `DT.Regular`！ -/
theorem counterexample_cusp_zero_speed_fails_regular :
    let γ : ℝ → P := fun t => vec2 (t ^ 2) (t ^ 3)
    let v : ℝ → P := fun t => vec2 (2 * t) (3 * t ^ 2)
    let h : P → ℝ := fun p => if 0 ≤ p 1 then p 0 else -(p 0)
    InjOn γ (Icc (-1) 1) ∧
    (∀ t : ℝ, HasDerivAt γ (v t) t) ∧
    (∀ t : ℝ, HasDerivAt (h ∘ γ) (2 * |t|) t ∧ abs (2 * |t|) ≤ ‖v t‖) ∧
    v 0 = 0 ∧
    ¬ Regular (γ '' Icc (-1) 1) ∅ h := by
  intro γ v h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 全局单射：t₁^3 = t₂^3 推出 t₁ = t₂
    intro t₁ _ t₂ _ hEq
    have h1 : t₁ ^ 3 = t₂ ^ 3 := by
      simpa [γ, vec2] using congrArg (fun p : P => p 1) hEq
    have hsub : (t₁ - t₂) * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp hsub with h0 | hq
    · linarith
    · have ht1_sq : t₁ ^ 2 = 0 := by nlinarith [sq_nonneg (t₂ + t₁ / 2)]
      have ht2_sq : t₂ ^ 2 = 0 := by nlinarith [sq_nonneg (t₁ + t₂ / 2)]
      have ht10 : t₁ = 0 := sq_eq_zero_iff.mp ht1_sq
      have ht20 : t₂ = 0 := sq_eq_zero_iff.mp ht2_sq
      linarith
  · -- HasDerivAt γ (v t) t
    intro t
    have h0 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have h1 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by
      simpa using hasDerivAt_pow 3 t
    have heq : γ = fun s => (s ^ 2) • vec2 1 0 + (s ^ 3) • vec2 0 1 := by
      funext s; apply PiLp.ext; intro i; fin_cases i <;> simp [γ, vec2]
    have hveq : v t = (2 * t) • vec2 1 0 + (3 * t ^ 2) • vec2 0 1 := by
      apply PiLp.ext; intro i; fin_cases i <;> simp [v, vec2]
    rw [heq, hveq]
    exact (h0.smul_const (vec2 1 0)).add (h1.smul_const (vec2 0 1))
  · -- 标签拉回 h(γ t) = t * |t|，处处导数为 2|t| ≤ ‖v t‖
    intro t
    have hcomp : ∀ s : ℝ, (h ∘ γ) s = s * |s| := by
      intro s
      simp only [Function.comp_apply, h, γ]
      split_ifs with hs3
      · have hs : 0 ≤ s := by
          simp only [vec2_apply_one] at hs3
          by_contra hlt
          push Not at hlt
          nlinarith [sq_pos_of_neg hlt]
        simp only [vec2_apply_zero, abs_of_nonneg hs]; ring
      · have hs : s < 0 := by
          simp only [vec2_apply_one] at hs3
          by_contra hge
          push Not at hge
          exact hs3 (pow_nonneg hge 3)
        simp only [vec2_apply_zero, abs_of_neg hs]; ring
    have hderiv : HasDerivAt (h ∘ γ) (2 * |t|) t := by
      have hfn : h ∘ γ = fun s => s * |s| := funext hcomp
      rw [hfn]
      rcases lt_trichotomy t 0 with hlt | rfl | hgt
      · have hev : (fun s => s * |s|) =ᶠ[𝓝 t] (fun s => -(s ^ 2)) := by
          filter_upwards [gt_mem_nhds hlt] with s hs
          rw [abs_of_neg hs]; ring
        have hd : HasDerivAt (fun s : ℝ => -(s ^ 2)) (-(2 * t)) t := by
          have h1 := (hasDerivAt_pow 2 t).const_mul (-1 : ℝ)
          convert h1 using 1
          · funext s; ring
          · ring
        rw [abs_of_neg hlt]
        simpa [mul_neg] using hd.congr_of_eventuallyEq hev
      · rw [abs_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
        simp only [zero_add, abs_zero, mul_zero, sub_zero]
        have hev : (fun s : ℝ => s⁻¹ • (s * |s|)) =ᶠ[𝓝[≠] 0] (fun s => |s|) := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          have hs0 : s ≠ 0 := hs
          rw [smul_eq_mul, inv_mul_cancel_left₀ hs0]
        exact (continuous_abs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
          (by simpa [abs_zero] using hev.symm)
      · have hev : (fun s => s * |s|) =ᶠ[𝓝 t] (fun s => s ^ 2) := by
          filter_upwards [lt_mem_nhds hgt] with s hs
          rw [abs_of_pos hs]; ring
        have hd : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
        rw [abs_of_pos hgt]
        exact hd.congr_of_eventuallyEq hev
    refine ⟨hderiv, ?_⟩
    rw [abs_of_nonneg (by positivity)]
    have hsq : (2 * |t|) ^ 2 ≤ ‖v t‖ ^ 2 := by
      rw [norm2, mul_pow, sq_abs]
      simp only [v, vec2_apply_zero, vec2_apply_one]
      nlinarith [sq_nonneg (3 * t ^ 2)]
    nlinarith [norm_nonneg (v t), abs_nonneg t]
  · -- v 0 = 0
    apply PiLp.ext; intro i; fin_cases i <;> simp [v, vec2]
  · -- 原点处违背 Regular（对任意 e = 1，取 s 充分小使 1 / s > 2）
    intro hreg
    have h0 : (0 : P) ∈ γ '' Icc (-1) 1 := ⟨0, ⟨by norm_num, by norm_num⟩, by
      apply PiLp.ext; intro i; fin_cases i <;> simp [γ, vec2]⟩
    obtain ⟨V, hV, hbound⟩ := hreg 0 h0 (by simp) 1 (by norm_num)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hV
    set s : ℝ := min (1 / 4) (r / 2)
    have hs_pos : 0 < s := lt_min (by norm_num) (half_pos hr_pos)
    have hs_le4 : s ≤ 1 / 4 := min_le_left _ _
    have hs_le1 : s ≤ 1 := by linarith
    have hs_ltr : s < r := by linarith [min_le_right (1 / 4) (r / 2)]
    have hnorm_lt : ∀ t : ℝ, |t| = s → ‖γ t‖ < r := by
      intro t ht
      have ht_sq : t ^ 2 = s ^ 2 := by rw [← sq_abs, ht]
      have hsq : ‖γ t‖ ^ 2 < s ^ 2 := by
        rw [norm2]; simp only [γ, vec2_apply_zero, vec2_apply_one]
        have h1 : t ^ 2 * t ^ 2 + t ^ 3 * t ^ 3 = s ^ 4 + s ^ 6 := by
          have h2 : t ^ 3 * t ^ 3 = (t ^ 2) ^ 3 := by ring
          rw [h2, ht_sq]; ring
        rw [h1]
        have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hs_pos
        have hs2_le : s ^ 2 ≤ 1 / 16 := by nlinarith
        have hs4_le : s ^ 4 ≤ s ^ 2 / 16 := by
          have : s ^ 4 = s ^ 2 * s ^ 2 := by ring
          nlinarith
        have hs6_le : s ^ 6 ≤ s ^ 2 / 16 := by
          have : s ^ 6 = s ^ 4 * s ^ 2 := by ring
          have hs4_pos : 0 ≤ s ^ 4 := by positivity
          nlinarith
        linarith
      have hlt_s : ‖γ t‖ < s := by nlinarith [norm_nonneg (γ t)]
      linarith
    have hxK : γ (-s) ∈ γ '' Icc (-1) 1 := ⟨-s, ⟨by linarith, by linarith⟩, rfl⟩
    have hyK : γ s ∈ γ '' Icc (-1) 1 := ⟨s, ⟨by linarith, by linarith⟩, rfl⟩
    have hxV : γ (-s) ∈ V := hr_sub (by rw [Metric.mem_ball, dist_zero_right]; exact hnorm_lt (-s) (by rw [abs_neg, abs_of_pos hs_pos]))
    have hyV : γ s ∈ V := hr_sub (by rw [Metric.mem_ball, dist_zero_right]; exact hnorm_lt s (abs_of_pos hs_pos))
    have hle := hbound (γ (-s)) hxK (γ s) hyK hxV hyV
    have hhy : h (γ s) = s ^ 2 := by
      simp only [h, γ]
      split_ifs with hs3
      · simp only [vec2_apply_zero]
      · simp only [vec2_apply_one] at hs3
        exact (hs3 (pow_nonneg hs_pos.le 3)).elim
    have hhx : h (γ (-s)) = -(s ^ 2) := by
      simp only [h, γ]
      split_ifs with hs3
      · simp only [vec2_apply_one] at hs3
        exfalso; nlinarith [sq_pos_of_pos hs_pos]
      · simp only [vec2_apply_zero]; ring
    have hdist : dist (γ (-s)) (γ s) = 2 * s ^ 3 := by
      rw [dist_eq_norm]
      have hsq : ‖γ (-s) - γ s‖ ^ 2 = (2 * s ^ 3) ^ 2 := by
        rw [norm2]; simp [γ, vec2, PiLp.sub_apply]; ring
      nlinarith [norm_nonneg (γ (-s) - γ s), pow_pos hs_pos 3]
    rw [hhy, hhx, hdist] at hle
    nlinarith [sq_pos_of_pos hs_pos]

/-- 反例 3（非单射自交曲线）：
    两条穿过原点的垂直直线段（十字交叉）可视作非单射分片映射，在交叉点原点处违背 `DT.Regular`。 -/
theorem counterexample_self_intersection_fails_regular :
    let K : Set P := ((fun t : ℝ => vec2 t 0) '' Icc (-1) 1) ∪ ((fun t : ℝ => vec2 0 t) '' Icc (-1) 1)
    let h : P → ℝ := fun p => p 1 - p 0
    ¬ Regular K ∅ h := by
  intro K h hreg
  have hsub : ((fun t : ℝ => vec2 t 0) '' Icc 0 1) ∪ ((fun t : ℝ => vec2 0 t) '' Icc 0 1) ⊆ K := by
    rintro z (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact Or.inl ⟨t, ⟨by linarith [ht.1], ht.2⟩, rfl⟩
    · exact Or.inr ⟨t, ⟨by linarith [ht.1], ht.2⟩, rfl⟩
  exact counterexample_corner_fails_regular.2.2 (regular_mono_set hsub hreg)

/-- 反例 4（可数但非闭例外集 `A`）：
    `A = {vec2 (1/(n+1)) 0 | n : ℕ}` 可数但非闭（在原点聚集），`K = {0} ∪ A`，
    `h(0) = 0`，`h(vec2 (1/(n+1)) 0) = 1`。虽 `K \ A = {0}` 为单点，但 `¬ DT.Regular K A h`！ -/
theorem counterexample_nonclosed_exc_fails_regular :
    let A : Set P := Set.range (fun n : ℕ => vec2 (1 / ((n : ℝ) + 1)) 0)
    let K : Set P := insert (0 : P) A
    let h : P → ℝ := fun p => if p = 0 then 0 else 1
    A.Countable ∧ ¬ IsClosed A ∧ ¬ Regular K A h := by
  intro A K h
  have h0notA : (0 : P) ∉ A := by
    rintro ⟨n, hn⟩
    have h0 := congrArg (fun p : P => p 0) hn
    simp only [vec2_apply_zero, PiLp.zero_apply] at h0
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hlim : Tendsto (fun n : ℕ => vec2 (1 / ((n : ℝ) + 1)) 0) atTop (𝓝 (0 : P)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have heq : (fun n : ℕ => dist (vec2 (1 / ((n : ℝ) + 1)) 0) 0) =
        fun n : ℕ => 1 / ((n : ℝ) + 1) := by
      funext n
      rw [dist_zero_right]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hsq : ‖vec2 (1 / ((n : ℝ) + 1)) 0‖ ^ 2 = (1 / ((n : ℝ) + 1)) ^ 2 := by
        rw [norm2]; simp only [vec2_apply_zero, vec2_apply_one]; ring
      nlinarith [norm_nonneg (vec2 (1 / ((n : ℝ) + 1)) 0)]
    rw [heq]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨Set.countable_range _, ?_, ?_⟩
  · intro hclosed
    exact h0notA (hclosed.mem_of_tendsto hlim (Eventually.of_forall fun n => ⟨n, rfl⟩))
  · intro hreg
    obtain ⟨V, hV, hbound⟩ := hreg 0 (mem_insert 0 A) h0notA 1 (by norm_num)
    obtain ⟨n, hnV, hnd⟩ := ((hlim.eventually hV).and
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))).exists
    set y := vec2 (1 / ((n : ℝ) + 1)) 0
    have hy0 : y ≠ 0 := fun hEq => h0notA ⟨n, hEq⟩
    have hle := hbound 0 (mem_insert 0 A) y (mem_insert_of_mem 0 ⟨n, rfl⟩) (mem_of_mem_nhds hV) hnV
    have hhy : h y = 1 := ite_eq_right hy0
    have hh0 : h 0 = 0 := ite_eq_left rfl
    have hdy : dist (0 : P) y = 1 / ((n : ℝ) + 1) := by
      rw [dist_comm, dist_zero_right]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hsq : ‖y‖ ^ 2 = (1 / ((n : ℝ) + 1)) ^ 2 := by
        rw [norm2]; simp only [y, vec2_apply_zero, vec2_apply_one]; ring
      nlinarith [norm_nonneg y]
    rw [hhy, hh0, hdy] at hle
    linarith

/-- 反例 5（非局部有限闭族拼接）：
    可数多个两两不相交的闭单点集 `F 0 = {0}`、`F (n+1) = {vec2 (1/(n+1)) 0}`，
    每片均为闭集、两两不相交且满足 `Regular (F i) ∅ h`，但因在原点非局部有限，
    其并集违背 `DT.Regular (⋃ i, F i) ∅ h`！ -/
theorem counterexample_nonlocallyfinite_fails_regular :
    let F : ℕ → Set P := fun
      | 0 => {0}
      | n + 1 => {vec2 (1 / ((n : ℝ) + 1)) 0}
    let h : P → ℝ := fun p => if p = 0 then 0 else 1
    (∀ i, IsClosed (F i)) ∧
    (∀ i j, i ≠ j → F i ∩ F j = ∅) ∧
    (∀ i, Regular (F i) ∅ h) ∧
    ¬ Regular (⋃ i, F i) ∅ h := by
  intro F h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; cases i <;> exact isClosed_singleton
  · intro i j hij
    ext z
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    cases i with
    | zero =>
      cases j with
      | zero => exact (hij rfl).elim
      | succ n =>
        rintro rfl hEq
        have h0 := congrArg (fun p : P => p 0) hEq
        simp only [vec2_apply_zero, PiLp.zero_apply] at h0
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    | succ m =>
      cases j with
      | zero =>
        rintro rfl hEq
        have h0 := congrArg (fun p : P => p 0) hEq
        simp only [vec2_apply_zero, PiLp.zero_apply] at h0
        have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        linarith
      | succ n =>
        rintro rfl hEq
        have h0 := congrArg (fun p : P => p 0) hEq
        simp only [vec2_apply_zero] at h0
        have hm : (m : ℝ) + 1 ≠ 0 := by positivity
        have hn : (n : ℝ) + 1 ≠ 0 := by positivity
        have hmn : (m : ℝ) + 1 = (n : ℝ) + 1 := by
          field_simp [hm, hn] at h0
          linarith
        have : m = n := by exact_mod_cast (show (m : ℝ) = (n : ℝ) by linarith)
        exact hij (congrArg Nat.succ this)
  · intro i
    have hfin : (F i).Finite := by cases i <;> exact Set.finite_singleton _
    exact regular_finite hfin h
  · intro hreg
    have hsub : insert (0 : P) (Set.range (fun n : ℕ => vec2 (1 / ((n : ℝ) + 1)) 0)) ⊆ ⋃ i, F i := by
      rintro z (rfl | ⟨n, rfl⟩)
      · exact mem_iUnion.mpr ⟨0, rfl⟩
      · exact mem_iUnion.mpr ⟨n + 1, rfl⟩
    let A := Set.range (fun n : ℕ => vec2 (1 / ((n : ℝ) + 1)) 0)
    have hreg' : Regular (insert (0 : P) A) A h :=
      regular_mono_exc (empty_subset A) (regular_mono_set hsub hreg)
    exact counterexample_nonclosed_exc_fails_regular.2.2 hreg'

/-! ## 公理核查清单（`#print axioms`） -/

#print axioms regular_iff_abs
#print axioms regular_similar
#print axioms regular_simIter
#print axioms regular_simIter_of_step
#print axioms regular_mirrorX
#print axioms regular_mirrorX_neg
#print axioms local_near_unit_of_nonzero_speed
#print axioms local_near_unit_of_continuous_label_deriv
#print axioms regular_piecewise_smooth_arc
#print axioms regular_smooth_arc
#print axioms regular_partition_smooth_arc
#print axioms regular_of_locallyFinite_cover
#print axioms regular_finite_iUnion
#print axioms regular_union_closed
#print axioms regular_union_finite_isolated
#print axioms geoRay_pt_isolated
#print axioms regular_geoRay
#print axioms regular_rayFamily
#print axioms regular_circleArc
#print axioms regular_central_arc_full
#print axioms regular_switch_arc
#print axioms StripData.injOn_rail
#print axioms StripData.regular_rail_on_Icc
#print axioms StripData.regular_rail_top
#print axioms StripData.regular_rail_bot
#print axioms StripData.regular_strip_chain
#print axioms isCompact_rightArmExc
#print axioms isCompact_fullConfigExc
#print axioms countable_fullConfigExc
#print axioms cover_fullConfigExc
#print axioms locallyFinite_simIter_away_from_E
#print axioms simIter_layer_disjoint_of_offset
#print axioms core_layer_disjoint_of_offset
#print axioms concrete_param_layer_disjoint_bounds
#print axioms all_layer_inter_subset_exc
#print axioms regular_rightArm
#print axioms fullConfig_regular_bundle
#print axioms fullConfig_regular_bundle_concrete
#print axioms TemplateSpec.isCompact_carrier
#print axioms TemplateSpec.regular_carrier
#print axioms sharp_from_geometry_of_fullConfig
#print axioms sharp_adjacent_of_fullConfig
#print axioms counterexample_corner_fails_regular
#print axioms counterexample_cusp_zero_speed_fails_regular
#print axioms counterexample_self_intersection_fails_regular
#print axioms counterexample_nonclosed_exc_fails_regular
#print axioms counterexample_nonlocallyfinite_fails_regular

end
end Lean13D
end DT
