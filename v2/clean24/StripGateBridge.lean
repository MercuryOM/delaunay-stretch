import GateGlue
import SameStrip
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lean10G: `GateGlue` 与 `SameStrip` 联合桥接与全链条验证

本模块联合导入 `GateGlue` 与 `SameStrip`（在独立副本中仅将 `SameStrip` 内部辅助定义
`DT.vec2` 重命名为 `DT.linVec2` 以消除与 `GateGlue.DT.vec2` 的编译期重名冲突，不改变任何数学定义与定理陈述），
完成以下严格形式化验证（均不假设待证对齐或门恒等式）：

1. 平面标架对齐：`vec2 = linVec2`、`eVec = unitVec`、`rot90 (eVec θ) = normalVec θ`。
2. 实际 `StripData` 上下轨与 `stripTop`、`stripBot` 逐点对齐：
   `S.rail 1 g = stripTop S.O S.r S.x g`、`S.rail (-1) g = stripBot S.O S.r S.x g`。
3. 上下号、初始值、方向核查与由 `StripData.speed` 导数推出门标签差恒等式（含对调上下号的导数反证）。
4. 将实际 `StripData` 端到端接入 `DT.full_first_copy_glue_and_gate_chain`，
   同时展示与 `SameStrip` 同条带排除定理（`strip_stop_lower_rail` / `strip_stop_upper_rail` /
   `strip_copy_stop`）在同一 `StripData` 与同一复制相似映射 `S_glue : Similar` 上的联合衔接。
-/

open Set Real Filter Topology
open scoped RealInnerProductSpace

namespace DT
noncomputable section

/-! ## 1. 平面向量与标架对齐（`GateGlue` ↔ `SameStrip`） -/

/-- `GateGlue.vec2` 与 `SameStrip.linVec2`（原冲突名 `vec2`）在 `P` 上逐点相等。 -/
theorem vec2_eq_linVec2 (a b : ℝ) : vec2 a b = linVec2 a b := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp

/-- `SameStrip.eVec` 与 `GateGlue.unitVec` 逐点相等。 -/
theorem eVec_eq_unitVec (θ : ℝ) : eVec θ = unitVec θ := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp

/-- `SameStrip.rot90 (eVec θ)` 与 `GateGlue.normalVec θ` 逐点相等。 -/
theorem rot90_eVec_eq_normalVec (θ : ℝ) : rot90 (eVec θ) = normalVec θ := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp

namespace StripData

variable (S : StripData)

/-! ## 2. 实际 `StripData` 上下轨与 `stripTop`、`stripBot` 逐点对齐 -/

/-- 上轨（`σ = 1`）逐点等于 `GateGlue.stripTop`。 -/
theorem rail_top_eq_stripTop (g : ℝ) :
    S.rail 1 g = stripTop S.O S.r S.x g := by
  unfold rail normal normalAngle angle stripTop
  rw [one_mul, eVec_eq_unitVec]

/-- 下轨（`σ = -1`）逐点等于 `GateGlue.stripBot`。 -/
theorem rail_bot_eq_stripBot (g : ℝ) :
    S.rail (-1) g = stripBot S.O S.r S.x g := by
  unfold rail normal normalAngle angle stripBot
  rw [neg_one_mul, ← sub_eq_add_neg, eVec_eq_unitVec]

/-- `StripData` 自动放电 `0 < S.x g ∧ S.x g ≤ 1`（由 `0.55 < x < 0.89` 推出）。 -/
theorem x_bounds_of_mem {g : ℝ} (hg : g ∈ Icc S.lo S.hi) :
    0 < S.x g ∧ S.x g ≤ 1 :=
  ⟨S.x_pos hg, by linarith [S.hx_hi g hg]⟩

/-- 门向量精确方向与长度：`S.rail 1 g - S.rail (-1) g = (2 * S.r g * S.x g) • normalVec g`。 -/
theorem rail_top_sub_bot {g : ℝ} (hg : g ∈ Icc S.lo S.hi) :
    S.rail 1 g - S.rail (-1) g = (2 * S.r g * S.x g) • normalVec g := by
  rw [S.rail_top_eq_stripTop, S.rail_bot_eq_stripBot]
  have hξ : S.x g ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [S.hx_lo g hg], by linarith [S.hx_hi g hg]⟩
  exact stripTop_sub_stripBot hξ

/-- 上下轨门距精确等于 `2 * S.r g * S.x g`。 -/
theorem dist_rail_top_bot {g : ℝ} (hg : g ∈ Icc S.lo S.hi) :
    dist (S.rail 1 g) (S.rail (-1) g) = 2 * S.r g * S.x g := by
  rw [S.rail_top_eq_stripTop, S.rail_bot_eq_stripBot]
  exact dist_stripTop_stripBot (S.hr_pos g hg).le (S.x_pos hg).le (by linarith [S.hx_hi g hg])

/-! ## 3. 上下号、方向、初始值与由 `speed` 导数推出门标签差恒等式 -/

/-- 上轨速率 `S.speed 1 g` 精确展开为 `r(g) * (1 / √(1 - x(g)²) - 1)`，对应 `u'`。 -/
theorem speed_top_eq (g : ℝ) :
    S.speed 1 g = S.r g * (1 / Real.sqrt (1 - S.x g ^ 2) - 1) := rfl

/-- 下轨速率 `S.speed (-1) g` 精确展开为 `r(g) * (1 / √(1 - x(g)²) + 1)`，对应 `v'`。 -/
theorem speed_bot_eq (g : ℝ) :
    S.speed (-1) g = S.r g * (1 / Real.sqrt (1 - S.x g ^ 2) + 1) := by
  unfold speed c
  ring

/-- 上下轨速率差精确等于 `-2 * S.r g`。 -/
theorem speed_top_sub_bot (g : ℝ) :
    S.speed 1 g - S.speed (-1) g = -2 * S.r g := by
  unfold speed
  ring

/-- 在 `[S.lo, S.hi]` 上，上轨速率严格小于下轨速率（二者均严格为正）。 -/
theorem speed_top_lt_speed_bot {g : ℝ} (hg : g ∈ Icc S.lo S.hi) :
    0 < S.speed 1 g ∧ S.speed 1 g < S.speed (-1) g := by
  have h1 : 0 < S.speed 1 g := S.speed_pos (by norm_num) hg
  have hr : 0 < S.r g := S.hr_pos g hg
  exact ⟨h1, by linarith [S.speed_top_sub_bot g]⟩

/-- 方向核查：
    1. 上轨切向为 `-i e(g + a) = -normalVec (g + a)`，下轨切向为 `+i e(g - a) = normalVec (g - a)`；
    2. 上下轨切向沿前进轴 `unitVec g = e(g)` 的投影均为 `S.x g > 0`；
    3. 门向量 `p_t(g) - p_b(g)` 沿左法向 `normalVec g = i e(g)` 的投影为 `2 r(g) x(g) > 0`。 -/
theorem direction_and_sign_check {g : ℝ} (hg : g ∈ Icc S.lo S.hi) :
    S.tangent 1 g = -normalVec (g + S.angle g) ∧
    S.tangent (-1) g = normalVec (g - S.angle g) ∧
    ⟪S.tangent 1 g, unitVec g⟫ = S.x g ∧
    ⟪S.tangent (-1) g, unitVec g⟫ = S.x g ∧
    0 < ⟪S.tangent 1 g, unitVec g⟫ ∧
    0 < ⟪S.tangent (-1) g, unitVec g⟫ ∧
    ⟪S.rail 1 g - S.rail (-1) g, normalVec g⟫ = 2 * S.r g * S.x g ∧
    0 < ⟪S.rail 1 g - S.rail (-1) g, normalVec g⟫ := by
  have ht1 : S.tangent 1 g = -normalVec (g + S.angle g) := by
    unfold tangent railTangent angle
    rw [one_mul, neg_one_smul, rot90_eVec_eq_normalVec]
  have ht2 : S.tangent (-1) g = normalVec (g - S.angle g) := by
    unfold tangent railTangent angle
    rw [neg_neg, one_smul, neg_one_mul, ← sub_eq_add_neg, rot90_eVec_eq_normalVec]
  have hproj1 : ⟪S.tangent 1 g, unitVec g⟫ = S.x g := by
    rw [← eVec_eq_unitVec, tangent, inner_railTangent_eVec 1 g g (S.x g) (by norm_num)]
    simp only [sub_self, mul_zero, add_zero]
    exact S.sin_angle hg
  have hproj2 : ⟪S.tangent (-1) g, unitVec g⟫ = S.x g := by
    rw [← eVec_eq_unitVec, tangent, inner_railTangent_eVec (-1) g g (S.x g) (by norm_num)]
    simp only [sub_self, mul_zero, add_zero]
    exact S.sin_angle hg
  have hgate : ⟪S.rail 1 g - S.rail (-1) g, normalVec g⟫ = 2 * S.r g * S.x g := by
    rw [S.rail_top_sub_bot hg, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_normalVec]
    ring
  have hx_pos := S.x_pos hg
  have hr_pos := S.hr_pos g hg
  refine ⟨ht1, ht2, hproj1, hproj2, by linarith, by linarith, hgate, ?_⟩
  rw [hgate]
  positivity

/-- 由 `StripData.hd_x` 与 `StripData.hd_r` 直接推出门长 `2 r x` 的导数为 `-2 r`。 -/
theorem hasDerivAt_two_r_x {g : ℝ} (hg : g ∈ Icc S.lo S.hi) :
    HasDerivAt (fun t => 2 * S.r t * S.x t) (-2 * S.r g) g :=
  hasDerivAt_two_r_xi_of_ode (S.x_pos hg).ne' (S.hd_x g hg) (S.hd_r g hg)

/-- 由 `StripData.speed` 导数直接推出门标签差 `(2 X + u) - v` 的导数为 `-2 r`。 -/
theorem hasDerivAt_label_diff_of_speed {u v : ℝ → ℝ} {X g : ℝ}
    (hu : HasDerivAt u (S.speed 1 g) g)
    (hv : HasDerivAt v (S.speed (-1) g) g) :
    HasDerivAt (fun t => labelTop X u t - labelBot v t) (-2 * S.r g) g := by
  have htop : HasDerivAt (fun t => labelTop X u t) (S.speed 1 g) g :=
    hu.const_add (2 * X)
  have hsub := htop.sub hv
  rw [S.speed_top_sub_bot g] at hsub
  exact hsub

/-- 上下号反证核查：若误将上下轨速率对调（`u' = speed (-1)`、`v' = speed 1`），
    则门标签差导数为 `+2 r(g)`，与门长导数 `-2 r(g)` 严格不等（差 `4 r(g) > 0`），
    证明上下轨配对符号唯一锁定。 -/
theorem label_diff_deriv_ne_if_swapped {u v : ℝ → ℝ} {X g : ℝ}
    (hg : g ∈ Icc S.lo S.hi)
    (hu_swap : HasDerivAt u (S.speed (-1) g) g)
    (hv_swap : HasDerivAt v (S.speed 1 g) g) :
    deriv (fun t => labelTop X u t - labelBot v t) g ≠
      deriv (fun t => 2 * S.r t * S.x t) g := by
  have hd1 : HasDerivAt (fun t => labelTop X u t - labelBot v t) (2 * S.r g) g := by
    have h := (hu_swap.const_add (2 * X)).sub hv_swap
    have hval : S.speed (-1) g - S.speed 1 g = 2 * S.r g := by
      linarith [S.speed_top_sub_bot g]
    rw [hval] at h
    exact h
  have hd2 := S.hasDerivAt_two_r_x hg
  rw [hd1.deriv, hd2.deriv]
  have hr := S.hr_pos g hg
  linarith

/-- 由 `StripData.speed` 导数与任意锚点 `g₀ ∈ [a, b] ⊆ [S.lo, S.hi]` 处的初值，
    双向（`g ≥ g₀` 与 `g ≤ g₀`）推出全区间门标签差恒等式，且不预设目标恒等式。 -/
theorem gate_label_diff_identity_on_Icc
    {u v : ℝ → ℝ} {X a b g₀ : ℝ}
    (hsub : Icc a b ⊆ Icc S.lo S.hi)
    (hg₀ : g₀ ∈ Icc a b)
    (hinit : labelTop X u g₀ - labelBot v g₀ = 2 * S.r g₀ * S.x g₀)
    (hu : ∀ g ∈ Icc a b, HasDerivAt u (S.speed 1 g) g)
    (hv : ∀ g ∈ Icc a b, HasDerivAt v (S.speed (-1) g) g) :
    ∀ g ∈ Icc a b,
      labelTop X u g - labelBot v g = 2 * S.r g * S.x g ∧
      labelTop X u g - labelBot v g = dist (S.rail 1 g) (S.rail (-1) g) ∧
      |labelTop X u g - labelBot v g| = dist (S.rail 1 g) (S.rail (-1) g) := by
  let f : ℝ → ℝ := fun t => (labelTop X u t - labelBot v t) - 2 * S.r t * S.x t
  have hf_deriv : ∀ t ∈ Icc a b, HasDerivAt f 0 t := by
    intro t ht
    have h1 := S.hasDerivAt_label_diff_of_speed (X := X) (hu t ht) (hv t ht)
    have h2 := S.hasDerivAt_two_r_x (hsub ht)
    have hsubd : HasDerivAt (fun z => (labelTop X u z - labelBot v z) - 2 * S.r z * S.x z)
        (-2 * S.r t - -2 * S.r t) t := h1.sub h2
    simpa [f] using hsubd
  have hcont : ContinuousOn f (Icc a b) :=
    fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Icc a b)) := by
    rw [interior_Icc]
    exact fun t ht => (hf_deriv t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn f (Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont hdiff (by
      rw [interior_Icc]
      intro t ht
      rw [(hf_deriv t (Ioo_subset_Icc_self ht)).deriv])
  have hanti : AntitoneOn f (Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont hdiff (by
      rw [interior_Icc]
      intro t ht
      rw [(hf_deriv t (Ioo_subset_Icc_self ht)).deriv])
  intro g hg
  have hfg : f g = f g₀ := by
    rcases le_total g₀ g with hle | hle
    · exact le_antisymm (hanti hg₀ hg hle) (hmono hg₀ hg hle)
    · exact le_antisymm (hmono hg hg₀ hle) (hanti hg hg₀ hle)
  have hf0 : f g₀ = 0 := by dsimp [f]; linarith
  have hdiff_eq : labelTop X u g - labelBot v g = 2 * S.r g * S.x g := by
    have : f g = 0 := hfg.trans hf0
    dsimp [f] at this
    linarith
  have hdist := S.dist_rail_top_bot (hsub hg)
  have hr_nn : 0 ≤ S.r g := (S.hr_pos g (hsub hg)).le
  have hx_nn : 0 ≤ S.x g := (S.x_pos (hsub hg)).le
  refine ⟨hdiff_eq, by linarith, ?_⟩
  rw [hdiff_eq, hdist, abs_of_nonneg]
  positivity

/-- 中央初始门 `(Z, C)` 的 `StripData` 对齐核查（以 `S.c (-X)` 与 `eVec (-X)` 书写初值）：
    验证 `S.rail 1 (-X) = centralC X`、`S.rail (-1) (-X) = centralZ`，
    且初值标签差与几何距离精确等于 `2 X = 2 r(-X) x(-X)`。 -/
theorem central_init_align
    {u v : ℝ → ℝ} {X : ℝ}
    (hX_mem : -X ∈ Icc S.lo S.hi)
    (hcosX : Real.cos X = X) (hX : 0 ≤ X)
    (hr0 : S.r (-X) = X / S.x (-X))
    (hO0 : S.O (-X) = (Real.cos (Real.pi / 2 - X) - S.r (-X) * S.c (-X)) • eVec (-X))
    (hu0 : u (-X) = 0) (hv0 : v (-X) = 0) :
    S.rail 1 (-X) = centralC X ∧
    S.rail (-1) (-X) = centralZ ∧
    labelTop X u (-X) - labelBot v (-X) = 2 * S.r (-X) * S.x (-X) ∧
    labelTop X u (-X) - labelBot v (-X) = dist (S.rail 1 (-X)) (S.rail (-1) (-X)) ∧
    |labelTop X u (-X) - labelBot v (-X)| = dist (S.rail 1 (-X)) (S.rail (-1) (-X)) := by
  have hO0' : S.O (-X) =
      (Real.cos (Real.pi / 2 - X) - S.r (-X) * Real.sqrt (1 - (S.x (-X)) ^ 2)) • unitVec (-X) := by
    simpa [c, eVec_eq_unitVec] using hO0
  have hxb := S.x_bounds_of_mem hX_mem
  have hinit := central_init_gate_identity (O := S.O) (r := S.r) (ξ := S.x)
    hcosX hX hxb.1 hxb.2 hr0 hO0' hu0 hv0
  rw [← S.rail_top_eq_stripTop, ← S.rail_bot_eq_stripBot] at hinit
  refine ⟨hinit.1, hinit.2.1, hinit.2.2.1, ?_, ?_⟩
  · rw [hinit.1, hinit.2.1]; exact hinit.2.2.2.1
  · rw [hinit.1, hinit.2.1]; exact hinit.2.2.2.2

/-- 沿 `[-X, G]` 直接经由 `GateGlue.strip_gate_identity_from_ode` 与 `StripData.speed` 导数
    导出门标签差恒等式。 -/
theorem strip_gate_identity_from_speed
    {u v : ℝ → ℝ} {X G : ℝ}
    (hlo : S.lo ≤ -X) (hhi : G ≤ S.hi) (hXG : -X ≤ G)
    (hr0 : S.r (-X) = X / S.x (-X))
    (hu0 : u (-X) = 0) (hv0 : v (-X) = 0)
    (hu : ∀ g ∈ Icc (-X) G, HasDerivAt u (S.speed 1 g) g)
    (hv : ∀ g ∈ Icc (-X) G, HasDerivAt v (S.speed (-1) g) g) :
    ∀ g ∈ Icc (-X) G,
      labelTop X u g - labelBot v g = 2 * S.r g * S.x g ∧
      labelTop X u g - labelBot v g = dist (S.rail 1 g) (S.rail (-1) g) ∧
      |labelTop X u g - labelBot v g| = dist (S.rail 1 g) (S.rail (-1) g) := by
  have hsub : Icc (-X) G ⊆ Icc S.lo S.hi := fun g hg => ⟨hlo.trans hg.1, hg.2.trans hhi⟩
  have hres := strip_gate_identity_from_ode (O := S.O) (r := S.r) (ξ := S.x)
    (u := u) (v := v) (X := X) (G := G)
    hXG
    (fun g hg => S.x_bounds_of_mem (hsub hg))
    (fun g hg => (S.hr_pos g (hsub hg)).le)
    hr0 hu0 hv0
    (fun g hg => ⟨S.x' g, S.hd_x g (hsub hg), S.hd_r g (hsub hg),
      by simpa [S.speed_top_eq g] using hu g hg,
      by simpa [S.speed_bot_eq g] using hv g hg⟩)
  intro g hg
  simpa [S.rail_top_eq_stripTop g, S.rail_bot_eq_stripBot g] using hres g hg

/-! ## 4. 将实际 `StripData` 端到端接入 `full_first_copy_glue_and_gate_chain` -/

/-- 核心端到端桥接定理：
    将实际 `S : StripData` 接入 `DT.full_first_copy_glue_and_gate_chain`，
    自动放电 `hr_pos`、`hξ_bounds`、`hd_x`、`hd_r` 以及全部上下轨逐点对齐，
    直接以 `S.rail 1`（上轨）与 `S.rail (-1)`（下轨）给出：
    (1) 中央初始门 `(Z, C)`；
    (2) 整段 `[-X, G]` 门恒等式；
    (3) 换向圆与出口门 `(T, W)`；
    (4) 首次复制正相似映射 `S_glue : Similar` 与标签映射 `V` 的精确粘合；
    (5) 对任意 `m : ℕ` 的迭代粘合与全条带门恒等式。

    未在 `StripData` 内构造、显式保留的剩余前提一目了然（见 `SUMMARY.md` 逐项清单）。 -/
theorem full_first_copy_glue_and_gate_chain
    {u v : ℝ → ℝ} {X G D α H : ℝ}
    (hlo : S.lo ≤ -X) (hhi : G ≤ S.hi)
    (hcosX : Real.cos X = X) (hX : 0 ≤ X)
    (hXH : -X ≤ H) (hHG : H ≤ G)
    (hH : H = -G - D + α)
    (hswitch : α + Real.sin α = D - Real.sin D)
    (hsinD : 0 < Real.sin D) (hsinα : 0 < Real.sin α)
    (hr0 : S.r (-X) = X / S.x (-X))
    (hO0 : S.O (-X) = (Real.cos (Real.pi / 2 - X) - S.r (-X) * S.c (-X)) • eVec (-X))
    (hu0 : u (-X) = 0) (hv0 : v (-X) = 0)
    (hu : ∀ g ∈ Icc (-X) G, HasDerivAt u (S.speed 1 g) g)
    (hv : ∀ g ∈ Icc (-X) G, HasDerivAt v (S.speed (-1) g) g) :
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
      -- (1) 中央初始门 (Z, C)
      (S.rail 1 (-X) = centralC X ∧
       S.rail (-1) (-X) = centralZ ∧
       |labelTop X u (-X) - labelBot v (-X)| = dist (centralC X) centralZ) ∧
      -- (2) 整段 [-X, G] 门恒等式
      (∀ g ∈ Icc (-X) G,
        labelTop X u g - labelBot v g = dist (S.rail 1 g) (S.rail (-1) g) ∧
        |labelTop X u g - labelBot v g| = dist (S.rail 1 g) (S.rail (-1) g)) ∧
      -- (3) 换向圆与出口门 (T, W)
      (O_star + r_star • eVec (G - D) = B ∧
       hW - hT = 2 * r_star * Real.sin α ∧
       |hW - hT| = dist W T) ∧
      -- (4) 首次相似复制粘合
      (S_glue.f (S.rail (-1) H) = T ∧
       S_glue.f (S.rail 1 H) = W ∧
       V (labelBot v H) = hT ∧
       V (labelTop X u H) = hW) ∧
      -- (5) 任意 m : ℕ 次迭代粘合与全条带门恒等式
      (∀ m : ℕ,
        S_glue.f^[m + 1] (S.rail (-1) H) = S_glue.f^[m] T ∧
        S_glue.f^[m + 1] (S.rail 1 H) = S_glue.f^[m] W ∧
        V^[m + 1] (labelBot v H) = V^[m] hT ∧
        V^[m + 1] (labelTop X u H) = V^[m] hW ∧
        |V^[m] hW - V^[m] hT| = dist (S_glue.f^[m] W) (S_glue.f^[m] T) ∧
        ∀ g ∈ Icc (-X) G,
          |V^[m] (labelTop X u g) - V^[m] (labelBot v g)| =
            dist (S_glue.f^[m] (S.rail 1 g)) (S_glue.f^[m] (S.rail (-1) g))) := by
  have hsub : Icc (-X) G ⊆ Icc S.lo S.hi := fun g hg => ⟨hlo.trans hg.1, hg.2.trans hhi⟩
  have hO0' : S.O (-X) =
      (Real.cos (Real.pi / 2 - X) - S.r (-X) * Real.sqrt (1 - (S.x (-X)) ^ 2)) • unitVec (-X) := by
    simpa [c, eVec_eq_unitVec] using hO0
  have hmain := DT.full_first_copy_glue_and_gate_chain
    (O := S.O) (r := S.r) (ξ := S.x) (u := u) (v := v)
    (X := X) (G := G) (D := D) (α := α) (H := H)
    hcosX hX hXH hHG hH hswitch hsinD hsinα
    (fun g hg => S.hr_pos g (hsub hg))
    (fun g hg => S.x_bounds_of_mem (hsub hg))
    hr0 hO0' hu0 hv0
    (fun g hg => ⟨S.x' g, S.hd_x g (hsub hg), S.hd_r g (hsub hg),
      by simpa [S.speed_top_eq g] using hu g hg,
      by simpa [S.speed_bot_eq g] using hv g hg⟩)
  simpa [S.rail_top_eq_stripTop, S.rail_bot_eq_stripBot, eVec_eq_unitVec] using hmain

/-- 精简正性变体：用 `X ∈ (0, 1)` 与 `D ∈ (0, π)`、`α ∈ (0, D)` 自动放电 `0 ≤ X`、`0 < sin D`、`0 < sin α`。 -/
theorem full_first_copy_glue_and_gate_chain_of_bounds
    {u v : ℝ → ℝ} {X G D α H : ℝ}
    (hlo : S.lo ≤ -X) (hhi : G ≤ S.hi)
    (hX_mem : X ∈ Ioo (0 : ℝ) 1) (hcosX : Real.cos X = X)
    (hD0 : 0 < D) (hDpi : D < Real.pi)
    (hα_mem : α ∈ Ioo (0 : ℝ) D) (hswitch : α + Real.sin α = D - Real.sin D)
    (hXH : -X ≤ H) (hHG : H ≤ G) (hH : H = -G - D + α)
    (hr0 : S.r (-X) = X / S.x (-X))
    (hO0 : S.O (-X) = (Real.cos (Real.pi / 2 - X) - S.r (-X) * S.c (-X)) • eVec (-X))
    (hu0 : u (-X) = 0) (hv0 : v (-X) = 0)
    (hu : ∀ g ∈ Icc (-X) G, HasDerivAt u (S.speed 1 g) g)
    (hv : ∀ g ∈ Icc (-X) G, HasDerivAt v (S.speed (-1) g) g) :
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
            dist (S_glue.f^[m] (S.rail 1 g)) (S_glue.f^[m] (S.rail (-1) g))) :=
  S.full_first_copy_glue_and_gate_chain
    hlo hhi hcosX hX_mem.1.le hXH hHG hH hswitch
    (Real.sin_pos_of_pos_of_lt_pi hD0 hDpi)
    (Real.sin_pos_of_pos_of_lt_pi hα_mem.1 (hα_mem.2.trans hDpi))
    hr0 hO0 hu0 hv0 hu hv

/-! ## 5. 联合 `SameStrip` 同条带排除与 `GateGlue` 首次复制粘合 -/

/-- 与 `SameStrip` 的直接接口：由门标签导数 `hu`、`hv`（在 `[S.lo, S.hi]` 上）
    自动充当 `SameStrip.strip_stop_upper_rail` 与 `strip_stop_lower_rail` 所需的弧长原函数 `L`；
    无需另行假设第二套弧长函数。 -/
theorem strip_stop_lower_rail_of_label
    {K : Set P} {v : ℝ → ℝ} {g_p g_q s : ℝ} {w : P}
    (hp : g_p ∈ Ioo S.lo S.hi) (hq : g_q ∈ Ioo S.lo S.hi) (hne : g_p ≠ g_q)
    (hmem : ∀ᶠ g in 𝓝 g_p, S.rail (-1) g ∈ K)
    (hmate : S.rail 1 g_p ∈ K)
    (hv : ∀ g ∈ Icc S.lo S.hi, HasDerivAt v (S.speed (-1) g) g)
    (hcurv : ∀ g ∈ Ioo S.lo S.hi, S.curvature (-1) g < 0)
    (hsupp : Support K (S.rail (-1) g_p) (S.rail (-1) g_q) s w) : False :=
  S.strip_stop_lower_rail hp (Ioo_subset_Icc_self hq) hne hmem hmate
    hcurv hsupp

theorem strip_stop_upper_rail_of_label
    {K : Set P} {u : ℝ → ℝ} {g_p g_q s : ℝ} {w : P}
    (hp : g_p ∈ Ioo S.lo S.hi) (hq : g_q ∈ Ioo S.lo S.hi) (hne : g_p ≠ g_q)
    (hmem : ∀ᶠ g in 𝓝 g_p, S.rail 1 g ∈ K)
    (hmate : S.rail (-1) g_p ∈ K)
    (hu : ∀ g ∈ Icc S.lo S.hi, HasDerivAt u (S.speed 1 g) g)
    (hcurv : ∀ g ∈ Ioo S.lo S.hi, S.curvature 1 g < 2)
    (hcos : ∀ g ∈ Ioo S.lo S.hi, 0.8 < Real.cos (S.normalAngle 1 g - S.normalAngle 1 g_p))
    (hguard : ∃ b ∈ K, 2 * ‖b - S.rail 1 g_p‖ ^ 2 < ⟪S.normal 1 g_p, b - S.rail 1 g_p⟫)
    (hsupp : Support K (S.rail 1 g_p) (S.rail 1 g_q) s w) : False :=
  S.strip_stop_upper_rail hp (Ioo_subset_Icc_self hq) hne hmem hmate
    hcurv hcos hguard hsupp

/-- 联立 `GateGlue` 首次复制粘合映射 `S_glue` 与 `SameStrip.strip_copy_stop`：
    同一 `S_glue : Similar` 一方面精确把 `[H, G]` 起点门 `(S.rail (-1) H, S.rail 1 H)` 粘合到 `(T, W)`
    并保持全部门标签差恒等式，另一方面对任意同条带 `Bracket A p q`（如上述上下轨或异轨排除）
    直接排除第一相似拷贝中的支撑 `Support K (S_glue.f p) (S_glue.f q)`。 -/
theorem glue_copy_gate_and_strip_stop
    {u v : ℝ → ℝ} {X G D α H : ℝ}
    (hlo : S.lo ≤ -X) (hhi : G ≤ S.hi)
    (hcosX : Real.cos X = X) (hX : 0 ≤ X)
    (hXH : -X ≤ H) (hHG : H ≤ G)
    (hH : H = -G - D + α)
    (hswitch : α + Real.sin α = D - Real.sin D)
    (hsinD : 0 < Real.sin D) (hsinα : 0 < Real.sin α)
    (hr0 : S.r (-X) = X / S.x (-X))
    (hO0 : S.O (-X) = (Real.cos (Real.pi / 2 - X) - S.r (-X) * S.c (-X)) • eVec (-X))
    (hu0 : u (-X) = 0) (hv0 : v (-X) = 0)
    (hu : ∀ g ∈ Icc (-X) G, HasDerivAt u (S.speed 1 g) g)
    (hv : ∀ g ∈ Icc (-X) G, HasDerivAt v (S.speed (-1) g) g)
    {A K : Set P} :
    let T := S.rail 1 G
    let r_star := switchRadius (S.r G) (S.x G) D
    let W := switchExit (switchCenter T r_star G D) r_star H α
    let hT := labelTop X u G
    let hW := switchExitLabel (labelBot v G) r_star D α
    let k := glueScale r_star α (S.r H) (S.x H)
    ∃ (hk : 0 < k),
      let S_glue := glueSimilar T (S.rail (-1) H) k hk
      let V := glueLabel hT (labelBot v H) k
      S_glue.f (S.rail (-1) H) = T ∧
      S_glue.f (S.rail 1 H) = W ∧
      V (labelBot v H) = hT ∧
      V (labelTop X u H) = hW ∧
      ((∀ x ∈ A, S_glue.f x ∈ K) →
        ∀ {p q w : P} {s : ℝ}, p ≠ q → Bracket A p q →
          Support K (S_glue.f p) (S_glue.f q) s w → False) := by
  obtain ⟨hk, _, _, _, hglue, _⟩ :=
    S.full_first_copy_glue_and_gate_chain
      hlo hhi hcosX hX hXH hHG hH hswitch hsinD hsinα hr0 hO0 hu0 hv0 hu hv
  refine ⟨hk, hglue.1, hglue.2.1, hglue.2.2.1, hglue.2.2.2, ?_⟩
  intro hsub p q w s hne hbr hsupp
  exact strip_copy_stop _ hsub hne hbr hsupp

/-! ## 6. 由 `StripData.speed` 连续性与区间积分显式构造弧长标签 `u, v`（零外部标签函数假设） -/

/-- `StripData.speed σ` 在闭区间 `[S.lo, S.hi]` 上自动连续（仅由 `hd_r`、`hd_x` 与 `c > 0` 推出）。 -/
theorem continuousOn_speed (σ : ℝ) : ContinuousOn (S.speed σ) (Icc S.lo S.hi) := by
  have hr : ContinuousOn S.r (Icc S.lo S.hi) :=
    fun t ht => (S.hd_r t ht).continuousAt.continuousWithinAt
  have hx : ContinuousOn S.x (Icc S.lo S.hi) :=
    fun t ht => (S.hd_x t ht).continuousAt.continuousWithinAt
  have hc : ContinuousOn S.c (Icc S.lo S.hi) :=
    (continuousOn_const.sub (hx.pow 2)).sqrt
  have hinv : ContinuousOn (fun t => 1 / S.c t) (Icc S.lo S.hi) :=
    continuousOn_const.div hc (fun t ht => (S.c_pos ht).ne')
  exact hr.mul (hinv.sub continuousOn_const)

/-- 以 `StripData.speed σ` 的区间积分构造从 `g₀` 出发的精确弧长函数。 -/
def arcLen (σ g₀ g : ℝ) : ℝ :=
  ∫ t in g₀..g, S.speed σ t

@[simp] theorem arcLen_self (σ g₀ : ℝ) : S.arcLen σ g₀ g₀ = 0 :=
  intervalIntegral.integral_same

/-- 对任意起点 `g₀ ∈ [S.lo, S.hi]` 与内点 `g ∈ (S.lo, S.hi)`，
    `S.arcLen σ g₀` 在 `g` 处精确具有导数 `S.speed σ g`（微积分基本定理）。 -/
theorem hasDerivAt_arcLen {σ g₀ g : ℝ}
    (hg₀ : g₀ ∈ Icc S.lo S.hi) (hg : g ∈ Ioo S.lo S.hi) :
    HasDerivAt (S.arcLen σ g₀) (S.speed σ g) g := by
  have hcont := S.continuousOn_speed σ
  have hint : IntervalIntegrable (S.speed σ) MeasureTheory.volume g₀ g :=
    (hcont.mono (uIcc_subset_Icc hg₀ (Ioo_subset_Icc_self hg))).intervalIntegrable
  have hmeas :=
    (hcont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter (μ := MeasureTheory.volume) isOpen_Ioo g hg
  have hcat : ContinuousAt (S.speed σ) g :=
    hcont.continuousAt (Icc_mem_nhds hg.1 hg.2)
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcat

/-- 当 `S.lo < -X` 且 `G < S.hi`（即 `[-X, G] ⊂ (S.lo, S.hi)`，如 `chart.py` 的略宽积分管）时，
    直接以 `u := S.arcLen 1 (-X)`、`v := S.arcLen (-1) (-X)` 自动放电 `u, v` 的存在性、初值与
    `speed` 导数前提，无缝接入 `full_first_copy_glue_and_gate_chain`。 -/
theorem full_first_copy_glue_and_gate_chain_of_arcLen
    {X G D α H : ℝ}
    (hlo : S.lo < -X) (hhi : G < S.hi)
    (hcosX : Real.cos X = X) (hX : 0 ≤ X)
    (hXH : -X ≤ H) (hHG : H ≤ G)
    (hH : H = -G - D + α)
    (hswitch : α + Real.sin α = D - Real.sin D)
    (hsinD : 0 < Real.sin D) (hsinα : 0 < Real.sin α)
    (hr0 : S.r (-X) = X / S.x (-X))
    (hO0 : S.O (-X) = (Real.cos (Real.pi / 2 - X) - S.r (-X) * S.c (-X)) • eVec (-X)) :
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
  have hXG : -X ≤ G := hXH.trans hHG
  have hX_mem : -X ∈ Icc S.lo S.hi := ⟨hlo.le, hXG.trans hhi.le⟩
  exact S.full_first_copy_glue_and_gate_chain
    hlo.le hhi.le hcosX hX hXH hHG hH hswitch hsinD hsinα hr0 hO0
    (S.arcLen_self 1 (-X)) (S.arcLen_self (-1) (-X))
    (fun g hg => S.hasDerivAt_arcLen hX_mem ⟨lt_of_lt_of_le hlo hg.1, lt_of_le_of_lt hg.2 hhi⟩)
    (fun g hg => S.hasDerivAt_arcLen hX_mem ⟨lt_of_lt_of_le hlo hg.1, lt_of_le_of_lt hg.2 hhi⟩)

/-- 附带消减 `SameStrip` 弧长原函数假设：对任意非空 `StripData`（有内点 `g_p, g_q ∈ (S.lo, S.hi)`），
    无需外部假设 `L` 与 `hL`，直接用 `S.arcLen (-1) g_p` 放电 `strip_stop_lower_rail`。 -/
theorem strip_stop_lower_rail_no_L
    {K : Set P} {g_p g_q s : ℝ} {w : P}
    (hp : g_p ∈ Ioo S.lo S.hi) (hq : g_q ∈ Ioo S.lo S.hi) (hne : g_p ≠ g_q)
    (hmem : ∀ᶠ g in 𝓝 g_p, S.rail (-1) g ∈ K)
    (hmate : S.rail 1 g_p ∈ K)
    (hcurv : ∀ g ∈ Ioo S.lo S.hi, S.curvature (-1) g < 0)
    (hsupp : Support K (S.rail (-1) g_p) (S.rail (-1) g_q) s w) : False :=
  S.strip_stop_lower_rail hp (Ioo_subset_Icc_self hq) hne hmem hmate
    hcurv hsupp

/-- 同理，无需外部假设 `L` 与 `hL`，直接用 `S.arcLen 1 g_p` 放电 `strip_stop_upper_rail`。 -/
theorem strip_stop_upper_rail_no_L
    {K : Set P} {g_p g_q s : ℝ} {w : P}
    (hp : g_p ∈ Ioo S.lo S.hi) (hq : g_q ∈ Ioo S.lo S.hi) (hne : g_p ≠ g_q)
    (hmem : ∀ᶠ g in 𝓝 g_p, S.rail 1 g ∈ K)
    (hmate : S.rail (-1) g_p ∈ K)
    (hcurv : ∀ g ∈ Ioo S.lo S.hi, S.curvature 1 g < 2)
    (hcos : ∀ g ∈ Ioo S.lo S.hi, 0.8 < Real.cos (S.normalAngle 1 g - S.normalAngle 1 g_p))
    (hguard : ∃ b ∈ K, 2 * ‖b - S.rail 1 g_p‖ ^ 2 < ⟪S.normal 1 g_p, b - S.rail 1 g_p⟫)
    (hsupp : Support K (S.rail 1 g_p) (S.rail 1 g_q) s w) : False :=
  S.strip_stop_upper_rail hp (Ioo_subset_Icc_self hq) hne hmem hmate
    hcurv hcos hguard hsupp

end StripData

/-! ## 7. 公理审计 -/

#print axioms vec2_eq_linVec2
#print axioms eVec_eq_unitVec
#print axioms rot90_eVec_eq_normalVec
#print axioms StripData.rail_top_eq_stripTop
#print axioms StripData.rail_bot_eq_stripBot
#print axioms StripData.rail_top_sub_bot
#print axioms StripData.dist_rail_top_bot
#print axioms StripData.speed_top_eq
#print axioms StripData.speed_bot_eq
#print axioms StripData.speed_top_sub_bot
#print axioms StripData.speed_top_lt_speed_bot
#print axioms StripData.direction_and_sign_check
#print axioms StripData.hasDerivAt_two_r_x
#print axioms StripData.hasDerivAt_label_diff_of_speed
#print axioms StripData.label_diff_deriv_ne_if_swapped
#print axioms StripData.gate_label_diff_identity_on_Icc
#print axioms StripData.central_init_align
#print axioms StripData.strip_gate_identity_from_speed
#print axioms StripData.full_first_copy_glue_and_gate_chain
#print axioms StripData.full_first_copy_glue_and_gate_chain_of_bounds
#print axioms StripData.strip_stop_lower_rail_of_label
#print axioms StripData.strip_stop_upper_rail_of_label
#print axioms StripData.glue_copy_gate_and_strip_stop
#print axioms StripData.continuousOn_speed
#print axioms StripData.hasDerivAt_arcLen
#print axioms StripData.full_first_copy_glue_and_gate_chain_of_arcLen
#print axioms StripData.strip_stop_lower_rail_no_L
#print axioms StripData.strip_stop_upper_rail_no_L

end
end DT
