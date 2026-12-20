import Joint19
import Lean13E_ActualKh

/-!
# Lean20M：将 `Joint19.Ideal` 对接 `Lean13E_ActualKh` 与下界标签一致性验证

本模块置于命名空间 `DT.Lean20M`，只读依赖 `Joint19` 与 `Lean13E_ActualKh`（不修改任何上游文件，
不使用 `sorry` / `admit` / `native_decide` / 新公理，不假设目标结论本身）。

## 主要内容
1. **从 `DT.Path19.Ideal U X G B s` 完整提取 `Lean13E` 全部 ODE / 几何 / 粘合前提**
   - `switchM_eq_M`：精确恒等桥接 `DT.Lean13E.switchM` 与 `DT.Path19.M`；
   - `IdealParams` 与 `ideal_extract_params`：一次性导出 `U, X, G, B, α, H, s.lo, s.hi, r(-X), O(-X),
     odeK0(-X), odeDen * x' = odeNum, switchM = 0, k ∈ (0,1), E 0 > 0, P_* = U E 0`
     以及 `glueSimilar.f = simStep`、`glueLabel = labelStep`；
   - `ideal_exact_calibration`：将 `Lean13E.exact_calibration_of_stripODE` 全部前提由 `Ideal` 直接放电。
2. **轨道与圆弧的内在几何分离与右半平面性质（零额外假设）**
   - `rail_top_ne_bot` / `rail_cross_inj`：由 `SameStrip.strip_sweep_lower` 与 `rail_gate_ne`
     严格证明上下轨在整段 `[s.lo, s.hi]` 上无任何交点（含 `g₁ ≠ g₂`）；
   - `ideal_rail_top_x_strictMono`、`ideal_rail_top_y_strictAnti`：由 `admissibleSlice` 的
     `0.30 - 0.7 * g ≤ s.x g` 推出 `g + arcsin(s.x g) ∈ (0, π/2)`，从而上轨横坐标严格递增且恒正、
     纵坐标严格递减；
   - `ideal_rail_bot_x_strictMono`：推出 `g - arcsin(s.x g) ∈ (-π, 0)`，从而下轨横坐标严格递增，
     `s.rail (-1) g 0 ≥ 0` 且仅在 `g = -X`（即 `centralZ`）处为零；
   - `ideal_centralArc_inter_railTop`：中央右半弧与上轨 `[-X, G]` 仅交于 `centralC X`；
   - `ideal_centralArc_ne_centralZ`：中央右半弧不经 `centralZ`；
   - `ideal_centralArc_axis`：中央右半弧在右半平面且仅在 `u = 0`（`vec2 0 1`）处触虚轴；
   - `ideal_switchArc_x_pos_of_center_pos`：只要换向圆心 `0 < O_* 0`（`RealConfigJointData.hO0_pos` 已给），
     整段换向圆弧严格位于开右半平面 `z 0 > 0`。
3. **直接将 `Lean13E.actual_geometric_pieces_joint_agreement` 接到 `Ideal`**
   - `ideal_actual_geometric_pieces_joint_agreement`：零额外假设地给出五大实际紧片
     （中央弧、轴向列 `Z`、上轨 `[-X, G]`、下轨 `[-X, G]`、换向弧 `[G - B, -H - α]`）
     的紧性、连续标签与全部衔接点（`i, C, Z, B, T, W, p_b(H), p_t(H)`）在 `simStep E k` 与
     `labelStep P_* k` 下的精确一致性。
4. **实际 `Core` / `T0` 曲线集合、标签函数构造与 8 条辅助射线基点相容**
   - 显式构造 `coreCurveSet`、`hCoreCurve`（中央右半弧 + `[-X, H]` 上下轨）与
     `tplCurveSet`、`hTplCurve`（`[H, G]` 上下轨 + 换向圆弧），使用 `paramPieceLabel` 与
     `unionPieceLabel` 证明紧性、连续性、虚轴零条件与 `Core ∩ T0` 衔接一致，
     仅保留**未由内在单调性/扫描排除的不同曲线非意外交点** `NonAccidentalCurveSep`；
   - 构造 `ray_basepoint_agreement_from_ideal`，一次性验证 `Z, C, B, T, U, W0, P0, R0`
     全部 8 条保护射线基点位置与标签在 `simStep` / `simIter 2` / `labelStep` / `labelIter 2` 下精确相容。
5. **对接 `Lean13E.realConfigJointData_selfSimilar_label_and_calibration` 的前提核对与总装定理**
   - `ideal_realConfigJointData_selfSimilar_label_and_calibration`：从 `Ideal` + `RealConfigJointData`
     + 显式外部片段与非意外交点条件 `IdealCurveExtPack`，直接推出完整 12 合取端到端结论
     （紧性、全部无穷层一致、自相似、反对称、全集及端点连续、两端校准）。
-/

open Set Real Filter Topology Metric
open scoped RealInnerProductSpace Classical

namespace DT
namespace Lean20M
noncomputable section

open DT DT.Lean13E DT.Path19 DT.Anchored19 DT.Transfer19

/-! ## 第一部分：`DT.Path19.Ideal` 到 `Lean13E` 全部前提的精确桥接 -/

/-- `DT.Lean13E.switchM` 与 `DT.Path19.M` 逐点恒等。 -/
theorem switchM_eq_M (U G B : ℝ) (x : ℝ → ℝ) :
    switchM U G B (switchA B) (hOf G B) (x G) (x (hOf G B)) = DT.Path19.M U x G B := by
  rfl

/-- 从 `DT.Path19.Ideal U X G B s` 一次性提取的参数、角度、ODE、初值、接触与收缩结论包。 -/
structure IdealParams (U X G B : ℝ) (s : StripData) : Prop where
  hU_iv : UIv.mem U
  hU_wide : U ∈ Icc (1.5934 : ℝ) 1.5936
  hU_pos : 0 < U
  hX_ioo : X ∈ Ioo (0 : ℝ) 1
  hX_pos : 0 < X
  hX_width : 2 * X < Real.pi
  hcosX : Real.cos X = X
  hX_bounds : X ∈ Ioo (0.7390 : ℝ) 0.7395
  hg_box : gBIv.mem G
  hG_icc : G ∈ Icc (-0.284 : ℝ) (-0.283)
  hb_box : bBIv.mem B
  hB_ioo : B ∈ Ioo (0.70 : ℝ) 0.72
  hB_pos : 0 < B
  hB_lt_pi2 : B < Real.pi / 2
  hsinB_pos : 0 < Real.sin B
  hα_icc : switchA B ∈ Icc (0 : ℝ) 0.5
  hα_pos : 0 < switchA B
  hα_lt_B : switchA B < B
  hswitch : switchA B + Real.sin (switchA B) = B - Real.sin B
  hsinα_pos : 0 < Real.sin (switchA B)
  hsinα_lt_sinB : Real.sin (switchA B) < Real.sin B
  hH_icc : hOf G B ∈ Icc (-0.40 : ℝ) (-0.39)
  hH_eq : hOf G B = -G - B + switchA B
  hXH : -X ≤ hOf G B
  hHG : hOf G B ≤ G
  hXG : -X ≤ G
  hlo : s.lo < -X
  hhi : G < s.hi
  hX_mem : -X ∈ Icc s.lo s.hi
  hH_mem : hOf G B ∈ Icc s.lo s.hi
  hG_mem : G ∈ Icc s.lo s.hi
  hr0 : s.r (-X) = X / s.x (-X)
  hO0 : s.O (-X) = (Real.cos (Real.pi / 2 - X) - s.r (-X) * s.c (-X)) • eVec (-X)
  hinit_K0 : odeK0 U (-X) (s.x (-X)) = U * Real.sin X - 1
  hode_eq : ∀ g ∈ Icc (-X) G, DT.odeDen U g (s.x g) * s.x' g = DT.odeNum U g (s.x g)
  hswitchM : switchM U G B (switchA B) (hOf G B) (s.x G) (s.x (hOf G B)) = 0
  hk_ioo : scale s G B ∈ Ioo (0 : ℝ) 1
  hk_pos : 0 < scale s G B
  hk_lt_one : scale s G B < 1
  hposE : 0 < point s G B 0
  hcal : valStar s X G B = U * point s G B 0
  hgap : 0 < dist (mirrorX (point s G B)) (point s G B)
  hratio : (valStar s X G B - (-valStar s X G B)) /
    dist (mirrorX (point s G B)) (point s G B) = U

/-- 从 `hI : DT.Path19.Ideal U X G B s` 无额外假设提取 `IdealParams`。 -/
theorem ideal_extract_params {U X G B : ℝ} {s : StripData}
    (hI : Ideal U X G B s) : IdealParams U X G B s := by
  have hU_iv : UIv.mem U := hI.sel.a.u
  have hU_wide : U ∈ Icc (1.5934 : ℝ) 1.5936 := UIv_subset_wide hU_iv
  have hU_pos : 0 < U := by linarith [hU_wide.1]
  have hX_ioo : X ∈ Ioo (0 : ℝ) 1 := hI.sel.a.hx
  have hX_pos : 0 < X := hX_ioo.1
  have hcosX : Real.cos X = X := hI.sel.a.eq
  have hX_width : 2 * X < Real.pi := by linarith [hX_ioo.2, Real.pi_gt_three]
  have hX_bounds : X ∈ Ioo (0.7390 : ℝ) 0.7395 := DT.dottie_X_bounds hX_ioo hcosX
  have hg_box : gBIv.mem G := hI.sel.stat.1
  have hb_box : bBIv.mem B := hI.sel.stat.2.1
  have hG_icc : G ∈ Icc (-0.284 : ℝ) (-0.283) := by
    norm_num [Iv.mem, gBIv, GGZ, RBOXZ, SR, S] at hg_box
    exact ⟨by linarith [hg_box.1], by linarith [hg_box.2]⟩
  have hB_ioo : B ∈ Ioo (0.70 : ℝ) 0.72 := b_range hb_box
  have hB_pos : 0 < B := by linarith [hB_ioo.1]
  have hB_lt_pi2 : B < Real.pi / 2 := by linarith [hB_ioo.2, Real.pi_gt_three]
  have hsinB_pos : 0 < Real.sin B := Real.sin_pos_of_pos_of_lt_pi hB_pos (by linarith [Real.pi_pos])
  obtain ⟨hα_icc, hswitch⟩ := switchA_spec (Ioo_subset_Icc_self hB_ioo)
  have hα_pos : 0 < switchA B := by
    by_contra! hle
    have h0 : switchA B = 0 := by linarith [hα_icc.1]
    rw [h0, Real.sin_zero] at hswitch
    linarith [Real.sin_lt hB_pos]
  have hα_lt_B : switchA B < B := by linarith [hα_icc.2, hB_ioo.1]
  have hsinα_pos : 0 < Real.sin (switchA B) :=
    Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [hα_icc.2, Real.pi_gt_three])
  have hsinα_lt_sinB : Real.sin (switchA B) < Real.sin B :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos]) hB_lt_pi2.le hα_lt_B
  have hH_icc : hOf G B ∈ Icc (-0.40 : ℝ) (-0.39) := hOf_mem_Icc_of_box hg_box hb_box
  have hXH : -X ≤ hOf G B := by linarith [hH_icc.1, hX_bounds.1]
  have hHG : hOf G B ≤ G := by linarith [hH_icc.2, hG_icc.1]
  have hXG : -X ≤ G := hXH.trans hHG
  have hlo : s.lo < -X := by linarith [hI.lo]
  have hhi : G < s.hi := by linarith [hI.hi, hG_icc.2]
  have hX_mem : -X ∈ Icc s.lo s.hi := ⟨hlo.le, hXG.trans hhi.le⟩
  have hH_mem : hOf G B ∈ Icc s.lo s.hi := ⟨hlo.le.trans hXH, hHG.trans hhi.le⟩
  have hG_mem : G ∈ Icc s.lo s.hi := ⟨hlo.le.trans hXG, hhi.le⟩
  obtain ⟨hr0, hoo⟩ := DT.Lean18N.central_init_from_rails s hX_mem hX_pos hcosX hI.top hI.bot
  have hO0 : s.O (-X) = (Real.cos (Real.pi / 2 - X) - s.r (-X) * s.c (-X)) • eVec (-X) := by
    rw [Real.cos_pi_div_two_sub]
    exact hoo
  have hode_eq : ∀ g ∈ Icc (-X) G, DT.odeDen U g (s.x g) * s.x' g = DT.odeNum U g (s.x g) := by
    intro g hg
    have hu : g ∈ times X := ⟨hg.1, hg.2.trans hG_icc.2⟩
    have hden := DT.odeDen_le_neg_on_admissibleTube (UIv_subset_tube hU_iv)
      (in_tube_time hX_ioo hcosX hu) (hI.sel.a.tube hu)
    rw [hI.ode g ⟨hlo.le.trans hg.1, hg.2.trans hhi.le⟩, DT.odeR, mul_div_cancel₀ _ (by linarith)]
  have hswitchM : switchM U G B (switchA B) (hOf G B) (s.x G) (s.x (hOf G B)) = 0 := by
    rw [switchM_eq_M]
    exact hI.sel.zero
  exact ⟨hU_iv, hU_wide, hU_pos, hX_ioo, hX_pos, hX_width, hcosX, hX_bounds,
    hg_box, hG_icc, hb_box, hB_ioo, hB_pos, hB_lt_pi2, hsinB_pos,
    hα_icc, hα_pos, hα_lt_B, hswitch, hsinα_pos, hsinα_lt_sinB,
    hH_icc, rfl, hXH, hHG, hXG, hlo, hhi, hX_mem, hH_mem, hG_mem,
    hr0, hO0, hI.sel.a.init, hode_eq, hswitchM,
    hI.k, hI.k.1, hI.k.2, hI.positive, hI.calibration, hI.gap, hI.ratio⟩

/-- 将 `Lean13E.exact_calibration_of_stripODE` 直接接到 `DT.Path19.Ideal`。 -/
theorem ideal_exact_calibration {U X G B : ℝ} {s : StripData}
    (hI : Ideal U X G B s) :
    let u := s.arcLen 1 (-X)
    let v := s.arcLen (-1) (-X)
    let T := s.rail 1 G
    let r_star := switchRadius (s.r G) (s.x G) B
    let O_star := switchCenter T r_star G B
    let _k := scale s G B
    let E := point s G B
    let P_star := valStar s X G B
    (∀ g ∈ Icc (-X) G, stripInvariant U X s.O s.r s.x u v g = 0) ∧
    switchExitInvariant U O_star r_star B (switchA B) (hOf G B) (s.x (hOf G B))
      (labelTop X u G) (labelBot v G) = 0 ∧
    P_star = U * E 0 ∧
    P_star - (-P_star) = U * dist (mirrorX E) E := by
  have hp := ideal_extract_params hI
  have hcal := exact_calibration_of_stripODE (G := G) (D := B) (α := switchA B) (H := hOf G B)
    s hp.hlo hp.hhi hp.hcosX hp.hXH hp.hHG hp.hH_eq hp.hswitch hp.hsinB_pos hp.hsinα_pos
    hp.hr0 hp.hO0 hp.hinit_K0 hp.hode_eq hp.hswitchM hp.hk_lt_one
  exact ⟨hcal.1, hcal.2.1, hcal.2.2.1, hcal.2.2.2 hp.hposE.le⟩

/-- `glueSimilar.f` 与 `simStep (point s G B) (scale s G B)` 逐点恒等。 -/
theorem ideal_glueSimilar_eq_simStep {U X G B : ℝ} {s : StripData}
    (hI : Ideal U X G B s) (z : P) :
    (glueSimilar (s.rail 1 G) (s.rail (-1) (hOf G B)) (scale s G B) hI.k.1).f z =
      simStep (point s G B) (scale s G B) z :=
  glueSimilar_f_eq_simStep hI.k.1 hI.k.2 z

/-- `glueLabel` 与 `labelStep (valStar s X G B) (scale s G B)` 逐点恒等。 -/
theorem ideal_glueLabel_eq_labelStep {U X G B : ℝ} {s : StripData}
    (hI : Ideal U X G B s) (l : ℝ) :
    glueLabel (labelTop X (s.arcLen 1 (-X)) G) (labelBot (s.arcLen (-1) (-X)) (hOf G B))
      (scale s G B) l =
    labelStep (valStar s X G B) (scale s G B) l :=
  (labelStep_eq_glueLabel hI.k.2.ne l).symm

/-! ## 第二部分：轨道与圆弧的内在几何分离与右半平面性质（零额外假设） -/

/-- 由 `SameStrip.strip_sweep_lower` 与 `rail_gate_ne` 严格推出：
    任意 `StripData` 的上轨与下轨在整段 `[s.lo, s.hi]` 上**绝不相交**（含 `g₁ ≠ g₂`）。 -/
theorem rail_top_ne_bot (s : StripData) {g₁ g₂ : ℝ}
    (h1 : g₁ ∈ Icc s.lo s.hi) (h2 : g₂ ∈ Icc s.lo s.hi) :
    s.rail 1 g₁ ≠ s.rail (-1) g₂ := by
  intro heq
  by_cases hg : g₁ = g₂
  · subst hg
    exact s.rail_gate_ne (by norm_num : (1 : ℝ) ^ 2 = 1) h1 heq
  · have hsw := s.strip_sweep_lower (σ_p := 1) (σ_q := -1)
      (by norm_num) (by norm_num) h1 h2 hg
    rw [heq, sub_self, norm_zero, inner_zero_right] at hsw
    norm_num at hsw

/-- 统一的跨轨/同轨单射定理：对 `σ₁, σ₂ ∈ {1, -1}` 与 `g₁, g₂ ∈ [s.lo, s.hi]`，
    `s.rail σ₁ g₁ = s.rail σ₂ g₂ → σ₁ = σ₂ ∧ g₁ = g₂`。 -/
theorem rail_cross_inj (s : StripData) {σ₁ σ₂ g₁ g₂ : ℝ}
    (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1)
    (h1 : g₁ ∈ Icc s.lo s.hi) (h2 : g₂ ∈ Icc s.lo s.hi)
    (heq : s.rail σ₁ g₁ = s.rail σ₂ g₂) : σ₁ = σ₂ ∧ g₁ = g₂ := by
  rcases sq_eq_one_iff.mp hσ₁ with rfl | rfl <;>
  rcases sq_eq_one_iff.mp hσ₂ with rfl | rfl
  · refine ⟨rfl, ?_⟩
    by_contra hne
    exact s.rail_ne_of_ne (by norm_num) h1 h2 hne heq
  · exact False.elim (rail_top_ne_bot s h1 h2 heq)
  · exact False.elim (rail_top_ne_bot s h2 h1 heq.symm)
  · refine ⟨rfl, ?_⟩
    by_contra hne
    exact s.rail_ne_of_ne (by norm_num) h1 h2 hne heq

/-- 在 `Ideal` 下，对所有 `g ∈ [-X, G]` 有 `g + arcsin(s.x g) ∈ (0, π/2)`。 -/
theorem ideal_top_angle_mem_Ioo {U X G B : ℝ} {s : StripData}
    (hI : Ideal U X G B s) {g : ℝ} (hg : g ∈ Icc (-X) G) :
    g + s.angle g ∈ Ioo (0 : ℝ) (Real.pi / 2) := by
  have hp := ideal_extract_params hI
  have ht : g ∈ times X := ⟨hg.1, hg.2.trans hp.hG_icc.2⟩
  have htube : s.x g ∈ DT.admissibleSlice g := hI.sel.a.tube ht
  have hx_lin : 0.30 - 0.7 * g ≤ s.x g := le_trans (le_max_right _ _) htube.1
  have hneg_g_pos : 0 < -g := by linarith [hg.2, hp.hG_icc.2]
  have hneg_g_lt1 : -g < 1 := by linarith [hg.1, hp.hX_ioo.2]
  have hsin_lt : Real.sin (-g) < s.x g := by
    have h1 : Real.sin (-g) ≤ -g := (Real.sin_lt hneg_g_pos).le
    linarith
  have hneg_g_mem : -g ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hlt_a : -g < Real.arcsin (s.x g) := by
    rw [← Real.arcsin_sin hneg_g_mem.1 hneg_g_mem.2]
    exact Real.arcsin_lt_arcsin (Real.neg_one_le_sin (-g)) hsin_lt
      (by linarith [htube.2])
  have ha_lt_pi2 : Real.arcsin (s.x g) < Real.pi / 2 :=
    Real.arcsin_lt_pi_div_two.mpr (by linarith [htube.2])
  unfold StripData.angle
  exact ⟨by linarith, by linarith⟩

/-- 在 `Ideal` 下，对所有 `g ∈ [-X, G]` 有 `g - arcsin(s.x g) ∈ (-π, 0)`。 -/
theorem ideal_bot_angle_mem_Ioo {U X G B : ℝ} {s : StripData}
    (hI : Ideal U X G B s) {g : ℝ} (hg : g ∈ Icc (-X) G) :
    g - s.angle g ∈ Ioo (-Real.pi) 0 := by
  have hp := ideal_extract_params hI
  have hmem : g ∈ Icc s.lo s.hi := ⟨hp.hlo.le.trans hg.1, hg.2.trans hp.hhi.le⟩
  have hx_pos : 0 < s.x g := s.x_pos hmem
  have hx_hi : s.x g < 0.89 := s.hx_hi g hmem
  have ha_pos : 0 < Real.arcsin (s.x g) := Real.arcsin_pos.mpr hx_pos
  have ha_lt : Real.arcsin (s.x g) < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr (by linarith)
  unfold StripData.angle
  exact ⟨by linarith [hg.1, hp.hX_ioo.2, Real.pi_gt_three], by linarith [hg.2, hp.hG_icc.2]⟩

/-- 上轨第 `0` 坐标在 `[-X, G]` 上导数严格为正。 -/
private theorem hasDerivAt_rail_top_zero {U X G B : ℝ} {s : StripData}
    (hI : Ideal U X G B s) {g : ℝ} (hg : g ∈ Icc (-X) G) :
    HasDerivAt (fun t => s.rail 1 t 0) (s.speed 1 g * Real.sin (g + s.angle g)) g ∧
    0 < s.speed 1 g * Real.sin (g + s.angle g) := by
  have hp := ideal_extract_params hI
  have hmem : g ∈ Icc s.lo s.hi := ⟨hp.hlo.le.trans hg.1, hg.2.trans hp.hhi.le⟩
  have hd := s.hasDerivAt_rail (σ := 1) (by norm_num) hmem
  have hproj : HasDerivAt (fun t => ⟪s.rail 1 t, e0⟫)
      ⟪s.speed 1 g • s.tangent 1 g, e0⟫ g := by
    have h := hd.inner ℝ (hasDerivAt_const g e0)
    simpa [inner_zero_right, add_zero] using h
  have hfun : (fun t => ⟪s.rail 1 t, e0⟫) = (fun t => s.rail 1 t 0) := by
    funext t; rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, e0]
  have hval : ⟪s.speed 1 g • s.tangent 1 g, e0⟫ =
      s.speed 1 g * Real.sin (g + s.angle g) := by
    unfold StripData.tangent railTangent StripData.angle
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, e0, rot90, eVec]
  rw [hfun, hval] at hproj
  have hang := ideal_top_angle_mem_Ioo hI hg
  have hsin := Real.sin_pos_of_pos_of_lt_pi hang.1 (by linarith [hang.2, Real.pi_pos])
  exact ⟨hproj, mul_pos (s.speed_pos (by norm_num) hmem) hsin⟩

/-- 上轨第 `1` 坐标在 `[-X, G]` 上导数严格为负。 -/
private theorem hasDerivAt_rail_top_one {U X G B : ℝ} {s : StripData}
    (hI : Ideal U X G B s) {g : ℝ} (hg : g ∈ Icc (-X) G) :
    HasDerivAt (fun t => s.rail 1 t 1) (-(s.speed 1 g * Real.cos (g + s.angle g))) g ∧
    -(s.speed 1 g * Real.cos (g + s.angle g)) < 0 := by
  have hp := ideal_extract_params hI
  have hmem : g ∈ Icc s.lo s.hi := ⟨hp.hlo.le.trans hg.1, hg.2.trans hp.hhi.le⟩
  have hd := s.hasDerivAt_rail (σ := 1) (by norm_num) hmem
  have hproj : HasDerivAt (fun t => ⟪s.rail 1 t, e1⟫)
      ⟪s.speed 1 g • s.tangent 1 g, e1⟫ g := by
    have h := hd.inner ℝ (hasDerivAt_const g e1)
    simpa [inner_zero_right, add_zero] using h
  have hfun : (fun t => ⟪s.rail 1 t, e1⟫) = (fun t => s.rail 1 t 1) := by
    funext t; rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, e1]
  have hval : ⟪s.speed 1 g • s.tangent 1 g, e1⟫ =
      -(s.speed 1 g * Real.cos (g + s.angle g)) := by
    unfold StripData.tangent railTangent StripData.angle
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, e1, rot90, eVec]
  rw [hfun, hval] at hproj
  have hang := ideal_top_angle_mem_Ioo hI hg
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hang.1, Real.pi_pos], hang.2⟩
  have hspd : 0 < s.speed 1 g := s.speed_pos (by norm_num : (1 : ℝ) ^ 2 = 1) hmem
  exact ⟨hproj, by nlinarith⟩

/-- 下轨第 `0` 坐标在 `[-X, G]` 上导数严格为正。 -/
private theorem hasDerivAt_rail_bot_zero {U X G B : ℝ} {s : StripData}
    (hI : Ideal U X G B s) {g : ℝ} (hg : g ∈ Icc (-X) G) :
    HasDerivAt (fun t => s.rail (-1) t 0) (-(s.speed (-1) g * Real.sin (g - s.angle g))) g ∧
    0 < -(s.speed (-1) g * Real.sin (g - s.angle g)) := by
  have hp := ideal_extract_params hI
  have hmem : g ∈ Icc s.lo s.hi := ⟨hp.hlo.le.trans hg.1, hg.2.trans hp.hhi.le⟩
  have hd := s.hasDerivAt_rail (σ := -1) (by norm_num) hmem
  have hproj : HasDerivAt (fun t => ⟪s.rail (-1) t, e0⟫)
      ⟪s.speed (-1) g • s.tangent (-1) g, e0⟫ g := by
    have h := hd.inner ℝ (hasDerivAt_const g e0)
    simpa [inner_zero_right, add_zero] using h
  have hfun : (fun t => ⟪s.rail (-1) t, e0⟫) = (fun t => s.rail (-1) t 0) := by
    funext t; rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, e0]
  have hval : ⟪s.speed (-1) g • s.tangent (-1) g, e0⟫ =
      -(s.speed (-1) g * Real.sin (g - s.angle g)) := by
    unfold StripData.tangent railTangent StripData.angle
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, e0, rot90, eVec, sub_eq_add_neg]
  rw [hfun, hval] at hproj
  have hang := ideal_bot_angle_mem_Ioo hI hg
  have hsin_neg : Real.sin (g - s.angle g) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt hang.2 hang.1
  have hspd : 0 < s.speed (-1) g := s.speed_pos (by norm_num : (-1 : ℝ) ^ 2 = 1) hmem
  exact ⟨hproj, by nlinarith⟩

/-- 上轨在 `[-X, G]` 上横坐标严格递增且恒严格为正。 -/
theorem ideal_rail_top_x_strictMono {U X G B : ℝ} {s : StripData}
    (hI : Ideal U X G B s) :
    StrictMonoOn (fun t => s.rail 1 t 0) (Icc (-X) G) ∧
    ∀ g ∈ Icc (-X) G, 0 < s.rail 1 g 0 := by
  have hp := ideal_extract_params hI
  have hmono : StrictMonoOn (fun t => s.rail 1 t 0) (Icc (-X) G) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (-X) G)
      (fun g hg => (hasDerivAt_rail_top_zero hI hg).1.continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]
    intro g hg
    have hd := hasDerivAt_rail_top_zero hI (Ioo_subset_Icc_self hg)
    rw [hd.1.deriv]; exact hd.2
  refine ⟨hmono, fun g hg => ?_⟩
  have hC0 : 0 < s.rail 1 (-X) 0 := by
    rw [hI.top]
    simp only [centralC, unitVec_zero, Real.cos_pi_div_two_sub]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hp.hX_pos]) hp.hX_width
  exact lt_of_lt_of_le hC0 (hmono.monotoneOn ⟨le_rfl, hp.hXG⟩ hg hg.1)

/-- 上轨在 `[-X, G]` 上纵坐标严格递减，且 `s.rail 1 g 1 ≤ centralC X 1`（仅在 `g = -X` 取等）。 -/
theorem ideal_rail_top_y_strictAnti {U X G B : ℝ} {s : StripData}
    (hI : Ideal U X G B s) :
    StrictAntiOn (fun t => s.rail 1 t 1) (Icc (-X) G) ∧
    ∀ g ∈ Icc (-X) G, s.rail 1 g 1 ≤ centralC X 1 ∧ (s.rail 1 g 1 = centralC X 1 ↔ g = -X) := by
  have hp := ideal_extract_params hI
  have hanti : StrictAntiOn (fun t => s.rail 1 t 1) (Icc (-X) G) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc (-X) G)
      (fun g hg => (hasDerivAt_rail_top_one hI hg).1.continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]
    intro g hg
    have hd := hasDerivAt_rail_top_one hI (Ioo_subset_Icc_self hg)
    rw [hd.1.deriv]; exact hd.2
  refine ⟨hanti, fun g hg => ?_⟩
  have h0 : s.rail 1 (-X) 1 = centralC X 1 := congrArg (fun p : P => p 1) hI.top
  refine ⟨by rw [← h0]; exact hanti.antitoneOn ⟨le_rfl, hp.hXG⟩ hg hg.1, ?_⟩
  constructor
  · intro heq
    rw [← h0] at heq
    exact hanti.injOn hg ⟨le_rfl, hp.hXG⟩ heq
  · rintro rfl; exact h0

/-- 下轨在 `[-X, G]` 上横坐标严格递增，位于闭右半平面且仅在 `g = -X`（`centralZ`）处触虚轴。 -/
theorem ideal_rail_bot_x_strictMono {U X G B : ℝ} {s : StripData}
    (hI : Ideal U X G B s) :
    StrictMonoOn (fun t => s.rail (-1) t 0) (Icc (-X) G) ∧
    ∀ g ∈ Icc (-X) G, 0 ≤ s.rail (-1) g 0 ∧ (s.rail (-1) g 0 = 0 ↔ g = -X) := by
  have hp := ideal_extract_params hI
  have hmono : StrictMonoOn (fun t => s.rail (-1) t 0) (Icc (-X) G) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (-X) G)
      (fun g hg => (hasDerivAt_rail_bot_zero hI hg).1.continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]
    intro g hg
    have hd := hasDerivAt_rail_bot_zero hI (Ioo_subset_Icc_self hg)
    rw [hd.1.deriv]; exact hd.2
  refine ⟨hmono, fun g hg => ?_⟩
  have hZ0 : s.rail (-1) (-X) 0 = 0 := by rw [hI.bot]; simp [centralZ]
  refine ⟨by rw [← hZ0]; exact hmono.monotoneOn ⟨le_rfl, hp.hXG⟩ hg hg.1, ?_⟩
  constructor
  · intro heq
    rw [← hZ0] at heq
    exact hmono.injOn hg ⟨le_rfl, hp.hXG⟩ heq
  · rintro rfl; exact hZ0

/-- 中央右半弧在闭右半平面且仅在 `u = 0`（`vec2 0 1`）处触虚轴。 -/
theorem ideal_centralArc_axis {X : ℝ} (hX0 : 0 < X) (hXpi : 2 * X < Real.pi)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    0 ≤ centralArcPt X u 0 ∧ (centralArcPt X u 0 = 0 ↔ u = 0) := by
  refine ⟨centralArcPt_x_nonneg hX0 hXpi hu, ?_⟩
  constructor
  · intro h0
    simp only [centralArcPt, unitVec_zero, Real.cos_pi_div_two_sub] at h0
    by_contra hne
    have hpos : 0 < 2 * X * u := by
      have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hne)
      positivity
    have hlt : 2 * X * u < Real.pi := by nlinarith [hu.2]
    linarith [Real.sin_pos_of_pos_of_lt_pi hpos hlt]
  · rintro rfl
    simp [centralArcPt, unitVec_zero, Real.cos_pi_div_two]

/-- **中央右半弧与上轨 `[-X, G]` 仅交于 `centralC X`**（零额外假设）。 -/
theorem ideal_centralArc_inter_railTop {U X G B : ℝ} {s : StripData}
    (hI : Ideal U X G B s) {u g : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hg : g ∈ Icc (-X) G)
    (heq : centralArcPt X u = s.rail 1 g) :
    u = 1 ∧ g = -X ∧ centralArcPt X u = centralC X := by
  have hp := ideal_extract_params hI
  have h1_ub : 2 * X * u ≤ 2 * X := by nlinarith [hu.2, hp.hX_pos]
  have h1_mem : 2 * X * u ∈ Icc 0 Real.pi :=
    ⟨by nlinarith [hu.1, hp.hX_pos], h1_ub.trans hp.hX_width.le⟩
  have hy_arc : centralC X 1 ≤ centralArcPt X u 1 := by
    simp only [centralArcPt, centralC, unitVec_one, Real.sin_pi_div_two_sub]
    have h2 : 2 * X ∈ Icc 0 Real.pi := ⟨by linarith [hp.hX_pos], hp.hX_width.le⟩
    exact Real.strictAntiOn_cos.antitoneOn h1_mem h2 h1_ub
  have hy_rail := (ideal_rail_top_y_strictAnti hI).2 g hg
  have hy_eq : centralArcPt X u 1 = s.rail 1 g 1 := congrArg (fun p : P => p 1) heq
  have h1 : s.rail 1 g 1 = centralC X 1 := le_antisymm hy_rail.1 (by linarith)
  have hg_eq : g = -X := hy_rail.2.mp h1
  have h2 : centralArcPt X u 1 = centralC X 1 := by linarith
  simp only [centralArcPt, centralC, unitVec_one, Real.sin_pi_div_two_sub] at h2
  have hu_mul : 2 * X * u = 2 * X :=
    Real.injOn_cos h1_mem ⟨by linarith [hp.hX_pos], hp.hX_width.le⟩ h2
  have hu_eq : u = 1 := by nlinarith [hp.hX_pos]
  exact ⟨hu_eq, hg_eq, by rw [hu_eq, centralArcPt_one]⟩

/-- 中央右半弧绝不经过 `centralZ`（零额外假设）。 -/
theorem ideal_centralArc_ne_centralZ {X : ℝ} (hX0 : 0 < X) (hXpi : 2 * X < Real.pi)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    centralArcPt X u ≠ centralZ := by
  intro heq
  have hy := congrArg (fun p : P => p 1) heq
  simp only [centralArcPt, centralZ, unitVec_one, Real.sin_pi_div_two_sub, vec2] at hy
  norm_num at hy
  have hlt : 2 * X * u < Real.pi := by nlinarith [hu.2]
  have hgt : -1 < Real.cos (2 * X * u) := by
    have hcos_pi : Real.cos Real.pi = -1 := Real.cos_pi
    rw [← hcos_pi]
    exact Real.strictAntiOn_cos
      ⟨by nlinarith [hu.1], hlt.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hlt
  linarith

/-- 若换向圆心 `0 < O_* 0`（`RealConfigJointData.hO0_pos` 已给），
    则整段换向圆弧 `[G - B, -H - α]` 严格位于开右半平面 `z 0 > 0`。 -/
theorem ideal_switchArc_x_pos_of_center_pos {U X G B : ℝ} {s : StripData}
    (hI : Ideal U X G B s)
    (hO0_pos : 0 < switchCenter (s.rail 1 G) (switchRadius (s.r G) (s.x G) B) G B 0)
    {θ : ℝ} (hθ : θ ∈ Icc (G - B) (-hOf G B - switchA B)) :
    0 < switchArcPt (switchCenter (s.rail 1 G) (switchRadius (s.r G) (s.x G) B) G B)
      (switchRadius (s.r G) (s.x G) B) θ 0 := by
  have hp := ideal_extract_params hI
  have hr_star_pos : 0 < switchRadius (s.r G) (s.x G) B := by
    unfold switchRadius
    exact div_pos (mul_pos (s.hr_pos G hp.hG_mem) (s.x_pos hp.hG_mem)) hp.hsinB_pos
  have hθ_lo : -(Real.pi / 2) < θ := by linarith [hθ.1, hp.hG_icc.1, hp.hB_ioo.2, Real.pi_gt_three]
  have hθ_hi : θ < Real.pi / 2 := by linarith [hθ.2, hp.hH_icc.1, hp.hα_pos, Real.pi_gt_three]
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨hθ_lo, hθ_hi⟩
  unfold switchArcPt
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitVec_zero]
  nlinarith

/-! ## 第三部分：将 `Lean13E.actual_geometric_pieces_joint_agreement` 直接接到 `Ideal` -/

/-- **直接将 `actual_geometric_pieces_joint_agreement` 接到 `DT.Path19.Ideal`**（零额外几何/ODE 假设）。
    同时把 `S_glue.f` 与 `V` 桥接至 `simStep (point s G B) (scale s G B)` 与
    `labelStep (valStar s X G B) (scale s G B)`。 -/
theorem ideal_actual_geometric_pieces_joint_agreement {U X G B wZ ρ : ℝ} {s : StripData}
    (hI : Ideal U X G B s) (hwZ : 0 < wZ) (hρ : 1 < ρ) :
    let u := s.arcLen 1 (-X)
    let v := s.arcLen (-1) (-X)
    let T := s.rail 1 G
    let Bpt := s.rail (-1) G
    let r_star := switchRadius (s.r G) (s.x G) B
    let O_star := switchCenter T r_star G B
    let W := switchExit O_star r_star (hOf G B) (switchA B)
    let k := scale s G B
    let E := point s G B
    let P_star := valStar s X G B
    let hArcC := paramPieceLabel (Icc 0 1) (centralArcPt X) (centralArcLabel X)
    let hRayZ := guardRayLabel centralZ 0 (-(Real.pi / 2)) wZ ρ (fun _ => 0)
    let hTop := paramPieceLabel (Icc (-X) G) (s.rail 1) (labelTop X u)
    let hBot := paramPieceLabel (Icc (-X) G) (s.rail (-1)) (labelBot v)
    let hSwitch := paramPieceLabel (Icc (G - B) (-hOf G B - switchA B))
      (switchArcPt O_star r_star) (switchArcLabel (labelBot v G) r_star G B)
    -- 1. 五大实际片段紧性与标签连续性
    (IsCompact (centralArcPt X '' Icc 0 1) ∧ ContinuousOn hArcC (centralArcPt X '' Icc 0 1)) ∧
    (IsCompact (guardRaySet centralZ (-(Real.pi / 2)) wZ ρ) ∧
      ContinuousOn hRayZ (guardRaySet centralZ (-(Real.pi / 2)) wZ ρ)) ∧
    (IsCompact (s.rail 1 '' Icc (-X) G) ∧ ContinuousOn hTop (s.rail 1 '' Icc (-X) G)) ∧
    (IsCompact (s.rail (-1) '' Icc (-X) G) ∧ ContinuousOn hBot (s.rail (-1) '' Icc (-X) G)) ∧
    (IsCompact (switchArcPt O_star r_star '' Icc (G - B) (-hOf G B - switchA B)) ∧
      ContinuousOn hSwitch (switchArcPt O_star r_star '' Icc (G - B) (-hOf G B - switchA B))) ∧
    -- 2. 全部几何必然重合处与首次相似粘合精确一致（用 `simStep E k` 与 `labelStep P_star k` 表述）
    (hArcC (vec2 0 1) = 0 ∧
     s.rail 1 (-X) = centralC X ∧
     hArcC (centralC X) = hTop (s.rail 1 (-X)) ∧
     s.rail (-1) (-X) = centralZ ∧
     hRayZ centralZ = hBot (s.rail (-1) (-X)) ∧
     switchArcPt O_star r_star (G - B) = Bpt ∧
     hBot Bpt = hSwitch Bpt ∧
     simStep E k (s.rail (-1) (hOf G B)) = T ∧
     simStep E k (s.rail 1 (hOf G B)) = W ∧
     labelStep P_star k (hBot (s.rail (-1) (hOf G B))) = hTop T ∧
     labelStep P_star k (hTop (s.rail 1 (hOf G B))) = hSwitch W) := by
  intro u v T Bpt r_star O_star W k E P_star hArcC hRayZ hTop hBot hSwitch
  have hp := ideal_extract_params hI
  obtain ⟨hk, hc1, hc2, hc3, hc4, hc5, hag⟩ :=
    actual_geometric_pieces_joint_agreement (G := G) (D := B) (α := switchA B) (H := hOf G B)
      s hp.hlo hp.hhi hp.hX_pos hp.hX_width hp.hcosX hp.hXH hp.hHG hp.hH_eq
      hp.hB_pos hp.hB_lt_pi2 hp.hα_pos hp.hα_lt_B hp.hswitch hp.hr0 hp.hO0 hwZ hρ
  rcases hag with ⟨hi0, hC_eq, hC_lab, hZ_eq, hZ_lab, hB_eq, hB_lab, hS_bot, hS_top, hV_bot, hV_top⟩
  refine ⟨hc1, hc2, hc3, hc4, hc5, hi0, hC_eq, hC_lab, hZ_eq, hZ_lab, hB_eq, hB_lab, ?_, ?_, ?_, ?_⟩
  · rw [← ideal_glueSimilar_eq_simStep hI]; exact hS_bot
  · rw [← ideal_glueSimilar_eq_simStep hI]; exact hS_top
  · rw [← ideal_glueLabel_eq_labelStep hI]; exact hV_bot
  · rw [← ideal_glueLabel_eq_labelStep hI]; exact hV_top

/-! ## 第四部分：实际 `Core` / `T0` 曲线集合、标签构造与 8 条保护射线基点相容 -/

/-- `Ideal` 决定的换向圆半径 `r_*`。 -/
def swR (s : StripData) (G B : ℝ) : ℝ := switchRadius (s.r G) (s.x G) B

/-- `Ideal` 决定的换向圆心 `O_*`。 -/
def swO (s : StripData) (G B : ℝ) : P := switchCenter (s.rail 1 G) (swR s G B) G B

/-- `Ideal` 决定的换向出口点 `W`。 -/
def swW (s : StripData) (G B : ℝ) : P := switchExit (swO s G B) (swR s G B) (hOf G B) (switchA B)

/-- `Ideal` 决定的换向角区间 `[G - B, -H - α]`。 -/
def swI (G B : ℝ) : Set ℝ := Icc (G - B) (-hOf G B - switchA B)

-- 实际曲线片段集合
def coreArcSet (X : ℝ) : Set P := centralArcPt X '' Icc 0 1
def coreTopSet (s : StripData) (X G B : ℝ) : Set P := s.rail 1 '' Icc (-X) (hOf G B)
def coreBotSet (s : StripData) (X G B : ℝ) : Set P := s.rail (-1) '' Icc (-X) (hOf G B)
def coreCurveSet (s : StripData) (X G B : ℝ) : Set P :=
  coreArcSet X ∪ (coreTopSet s X G B ∪ coreBotSet s X G B)

def tplTopSet (s : StripData) (G B : ℝ) : Set P := s.rail 1 '' Icc (hOf G B) G
def tplBotSet (s : StripData) (G B : ℝ) : Set P := s.rail (-1) '' Icc (hOf G B) G
def tplSwitchSet (s : StripData) (G B : ℝ) : Set P :=
  switchArcPt (swO s G B) (swR s G B) '' swI G B
def tplCurveSet (s : StripData) (G B : ℝ) : Set P :=
  tplTopSet s G B ∪ (tplBotSet s G B ∪ tplSwitchSet s G B)

-- 实际曲线片段标签函数（直接由 `paramPieceLabel` 与 `unionPieceLabel` 构造）
def hCoreArc (X : ℝ) : P → ℝ :=
  paramPieceLabel (Icc 0 1) (centralArcPt X) (centralArcLabel X)
def hCoreTop (s : StripData) (X G B : ℝ) : P → ℝ :=
  paramPieceLabel (Icc (-X) (hOf G B)) (s.rail 1) (labelTop X (s.arcLen 1 (-X)))
def hCoreBot (s : StripData) (X G B : ℝ) : P → ℝ :=
  paramPieceLabel (Icc (-X) (hOf G B)) (s.rail (-1)) (labelBot (s.arcLen (-1) (-X)))
def hCoreCurve (s : StripData) (X G B : ℝ) : P → ℝ :=
  unionPieceLabel (coreArcSet X) (hCoreArc X)
    (unionPieceLabel (coreTopSet s X G B) (hCoreTop s X G B) (hCoreBot s X G B))

def hTplTop (s : StripData) (X G B : ℝ) : P → ℝ :=
  paramPieceLabel (Icc (hOf G B) G) (s.rail 1) (labelTop X (s.arcLen 1 (-X)))
def hTplBot (s : StripData) (X G B : ℝ) : P → ℝ :=
  paramPieceLabel (Icc (hOf G B) G) (s.rail (-1)) (labelBot (s.arcLen (-1) (-X)))
def hTplSwitch (s : StripData) (X G B : ℝ) : P → ℝ :=
  paramPieceLabel (swI G B) (switchArcPt (swO s G B) (swR s G B))
    (switchArcLabel (labelBot (s.arcLen (-1) (-X)) G) (swR s G B) G B)
def hTplCurve (s : StripData) (X G B : ℝ) : P → ℝ :=
  unionPieceLabel (tplTopSet s G B) (hTplTop s X G B)
    (unionPieceLabel (tplBotSet s G B) (hTplBot s X G B) (hTplSwitch s X G B))

/-- **仅保留未由内在单调性/扫描排除的不同曲线非意外交点条件**：
    其余全部交点（中央弧∩上轨、中央弧∩Z、上轨∩下轨、上轨/下轨在 `H` 衔接、下轨∩换向弧在 `B` 衔接）
    均已在 `Lean20M` 中由 `Ideal` 严格证明！ -/
structure NonAccidentalCurveSep (s : StripData) (X G B : ℝ) : Prop where
  arc_bot : ∀ u ∈ Icc (0 : ℝ) 1, ∀ g ∈ Icc (-X) G, centralArcPt X u ≠ s.rail (-1) g
  switch_top : ∀ θ ∈ swI G B, ∀ g ∈ Icc (-X) G, switchArcPt (swO s G B) (swR s G B) θ ≠ s.rail 1 g
  switch_bot : ∀ θ ∈ swI G B, ∀ g ∈ Icc (-X) G,
    switchArcPt (swO s G B) (swR s G B) θ = s.rail (-1) g → θ = G - B ∧ g = G
  switch_arc : ∀ θ ∈ swI G B, ∀ u ∈ Icc (0 : ℝ) 1,
    switchArcPt (swO s G B) (swR s G B) θ ≠ centralArcPt X u

/-- `coreCurveSet` 的紧性、连续标签、分段取值、右半平面与虚轴零条件。 -/
theorem coreCurve_props {U X G B : ℝ} {s : StripData}
    (hI : Ideal U X G B s) (hsep : NonAccidentalCurveSep s X G B) :
    IsCompact (coreCurveSet s X G B) ∧
    ContinuousOn (hCoreCurve s X G B) (coreCurveSet s X G B) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, hCoreCurve s X G B (centralArcPt X u) = centralArcLabel X u) ∧
    (∀ g ∈ Icc (-X) (hOf G B), hCoreCurve s X G B (s.rail 1 g) = labelTop X (s.arcLen 1 (-X)) g) ∧
    (∀ g ∈ Icc (-X) (hOf G B), hCoreCurve s X G B (s.rail (-1) g) = labelBot (s.arcLen (-1) (-X)) g) ∧
    (∀ z ∈ coreCurveSet s X G B, 0 ≤ z 0) ∧
    (∀ z ∈ coreCurveSet s X G B, z 0 = 0 → hCoreCurve s X G B z = 0) := by
  have hp := ideal_extract_params hI
  have hA := centralArc_piece_props hp.hX_pos hp.hX_width
  have hH_hi : hOf G B < s.hi := lt_of_le_of_lt hp.hHG hp.hhi
  have hR := strip_rail_piece_props s hp.hlo hH_hi hp.hX_mem
  have hsub_H : Icc (-X) (hOf G B) ⊆ Icc s.lo s.hi := fun g hg => ⟨hp.hlo.le.trans hg.1, hg.2.trans hH_hi.le⟩
  have hsub_XG : Icc (-X) (hOf G B) ⊆ Icc (-X) G := fun g hg => ⟨hg.1, hg.2.trans hp.hHG⟩
  -- 粘贴上轨[-X, H] 与 下轨[-X, H]（由 rail_top_ne_bot 严格不相交）
  have hTB := unionPieceLabel_props hR.1 hR.2.2.2.1 hR.2.1 hR.2.2.2.2.1
    (hA := hCoreTop s X G B) (hB := hCoreBot s X G B) (by
      rintro z ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, heq⟩
      exact False.elim (rail_top_ne_bot s (hsub_H hg₁) (hsub_H hg₂) heq.symm))
  -- 粘贴中央弧 与 (上轨 ∪ 下轨)（仅交于 centralC X，标签均为 2 * X）
  have hAll := unionPieceLabel_props hA.2.1 hTB.1 hA.2.2.1 hTB.2.2.2
    (hA := hCoreArc X)
    (hB := unionPieceLabel (coreTopSet s X G B) (hCoreTop s X G B) (hCoreBot s X G B)) (by
      rintro z ⟨u, hu, rfl⟩ hmem
      rcases hmem with ⟨g, hg, heq⟩ | ⟨g, hg, heq⟩
      · obtain ⟨hu1, hgX, _⟩ := ideal_centralArc_inter_railTop hI hu (hsub_XG hg) heq.symm
        subst hu1; subst hgX
        rw [centralArcPt_one]
        change hCoreArc X (centralC X) =
          unionPieceLabel (s.rail 1 '' Icc (-X) (hOf G B)) (hCoreTop s X G B) (hCoreBot s X G B) (centralC X)
        rw [← hI.top, hTB.2.1 _ ⟨-X, ⟨le_rfl, hp.hXH⟩, rfl⟩]
        dsimp only [hCoreTop]
        rw [hR.2.2.1 (-X) ⟨le_rfl, hp.hXH⟩, hI.top]
        dsimp only [hCoreArc]
        rw [hA.2.2.2.2]
        simp [labelTop]
      · exact False.elim (hsep.arc_bot u hu g (hsub_XG hg) heq.symm))
  have hv_arc : ∀ u ∈ Icc (0 : ℝ) 1, hCoreCurve s X G B (centralArcPt X u) = centralArcLabel X u := by
    intro u hu
    change unionPieceLabel (centralArcPt X '' Icc 0 1) (hCoreArc X)
      (unionPieceLabel (coreTopSet s X G B) (hCoreTop s X G B) (hCoreBot s X G B)) (centralArcPt X u) = _
    rw [hAll.2.1 _ ⟨u, hu, rfl⟩]
    exact paramPieceLabel_apply (centralArcPt_injOn hp.hX_pos hp.hX_width) hu
  have hv_top : ∀ g ∈ Icc (-X) (hOf G B),
      hCoreCurve s X G B (s.rail 1 g) = labelTop X (s.arcLen 1 (-X)) g := by
    intro g hg
    have hmem : s.rail 1 g ∈ coreTopSet s X G B ∪ coreBotSet s X G B := Or.inl ⟨g, hg, rfl⟩
    change unionPieceLabel (centralArcPt X '' Icc 0 1) (hCoreArc X)
      (unionPieceLabel (coreTopSet s X G B) (hCoreTop s X G B) (hCoreBot s X G B)) (s.rail 1 g) = _
    rw [hAll.2.2.1 _ hmem]
    change unionPieceLabel (s.rail 1 '' Icc (-X) (hOf G B)) (hCoreTop s X G B) (hCoreBot s X G B) (s.rail 1 g) = _
    rw [hTB.2.1 _ ⟨g, hg, rfl⟩]
    exact hR.2.2.1 g hg
  have hv_bot : ∀ g ∈ Icc (-X) (hOf G B),
      hCoreCurve s X G B (s.rail (-1) g) = labelBot (s.arcLen (-1) (-X)) g := by
    intro g hg
    have hmem : s.rail (-1) g ∈ coreTopSet s X G B ∪ coreBotSet s X G B := Or.inr ⟨g, hg, rfl⟩
    change unionPieceLabel (centralArcPt X '' Icc 0 1) (hCoreArc X)
      (unionPieceLabel (coreTopSet s X G B) (hCoreTop s X G B) (hCoreBot s X G B)) (s.rail (-1) g) = _
    rw [hAll.2.2.1 _ hmem]
    change unionPieceLabel (s.rail 1 '' Icc (-X) (hOf G B)) (hCoreTop s X G B) (hCoreBot s X G B) (s.rail (-1) g) = _
    rw [hTB.2.2.1 _ ⟨g, hg, rfl⟩]
    exact hR.2.2.2.2.2 g hg
  refine ⟨hAll.1, hAll.2.2.2, hv_arc, hv_top, hv_bot, ?_, ?_⟩
  · rintro z (⟨u, hu, rfl⟩ | ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩)
    · exact centralArcPt_x_nonneg hp.hX_pos hp.hX_width hu
    · exact ((ideal_rail_top_x_strictMono hI).2 g (hsub_XG hg)).le
    · exact ((ideal_rail_bot_x_strictMono hI).2 g (hsub_XG hg)).1
  · rintro z (⟨u, hu, rfl⟩ | ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩) hz0
    · have hu0 : u = 0 := (ideal_centralArc_axis hp.hX_pos hp.hX_width hu).2.mp hz0
      rw [hv_arc u hu, hu0]; simp [centralArcLabel]
    · linarith [(ideal_rail_top_x_strictMono hI).2 g (hsub_XG hg)]
    · have hgX : g = -X := ((ideal_rail_bot_x_strictMono hI).2 g (hsub_XG hg)).2.mp hz0
      rw [hv_bot g hg, hgX]; simp [labelBot]

/-- `tplCurveSet` 的紧性、连续标签、分段取值、右半平面与虚轴零条件。 -/
theorem tplCurve_props {U X G B : ℝ} {s : StripData}
    (hI : Ideal U X G B s) (hsep : NonAccidentalCurveSep s X G B)
    (hO0_pos : 0 < swO s G B 0) :
    IsCompact (tplCurveSet s G B) ∧
    ContinuousOn (hTplCurve s X G B) (tplCurveSet s G B) ∧
    (∀ g ∈ Icc (hOf G B) G, hTplCurve s X G B (s.rail 1 g) = labelTop X (s.arcLen 1 (-X)) g) ∧
    (∀ g ∈ Icc (hOf G B) G, hTplCurve s X G B (s.rail (-1) g) = labelBot (s.arcLen (-1) (-X)) g) ∧
    (∀ θ ∈ swI G B, hTplCurve s X G B (switchArcPt (swO s G B) (swR s G B) θ) =
      switchArcLabel (labelBot (s.arcLen (-1) (-X)) G) (swR s G B) G B θ) ∧
    (∀ z ∈ tplCurveSet s G B, 0 < z 0) ∧
    (∀ z ∈ tplCurveSet s G B, z 0 = 0 → hTplCurve s X G B z = 0) := by
  have hp := ideal_extract_params hI
  have hH_lo : s.lo < hOf G B := lt_of_lt_of_le hp.hlo hp.hXH
  have hR := strip_rail_piece_props s hH_lo hp.hhi hp.hX_mem
  have hsub_T : Icc (hOf G B) G ⊆ Icc s.lo s.hi := fun g hg => ⟨hH_lo.le.trans hg.1, hg.2.trans hp.hhi.le⟩
  have hsub_XG : Icc (hOf G B) G ⊆ Icc (-X) G := fun g hg => ⟨hp.hXH.trans hg.1, hg.2⟩
  have hξG : s.x G ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [s.hx_lo G hp.hG_mem], by linarith [s.hx_hi G hp.hG_mem]⟩
  have hSw := switchArc_piece_props (O := s.O) (r := s.r) (ξ := s.x)
    (hB := labelBot (s.arcLen (-1) (-X)) G)
    hp.hH_eq hp.hB_pos hp.hB_lt_pi2 hp.hα_pos hp.hα_lt_B hξG
    (s.hr_pos G hp.hG_mem) (s.x_pos hp.hG_mem)
  have hT_eq : stripTop s.O s.r s.x G = s.rail 1 G := (s.rail_top_eq_stripTop G).symm
  have hB_eq : stripBot s.O s.r s.x G = s.rail (-1) G := (s.rail_bot_eq_stripBot G).symm
  rw [hT_eq, hB_eq] at hSw
  -- 粘贴下轨[H, G] 与 换向弧（仅交于 B = s.rail (-1) G，标签均为 v(G)）
  have hBSw := unionPieceLabel_props hR.2.2.2.1 hSw.1 hR.2.2.2.2.1 hSw.2.1
    (hA := hTplBot s X G B) (hB := hTplSwitch s X G B) (by
      rintro z ⟨g, hg, rfl⟩ ⟨θ, hθ, heq⟩
      obtain ⟨_, hgG⟩ := hsep.switch_bot θ hθ g (hsub_XG hg) heq
      rw [hgG]
      exact (hR.2.2.2.2.2 G ⟨hp.hHG, le_rfl⟩).trans hSw.2.2.2.2.1.symm)
  -- 粘贴上轨[H, G] 与 (下轨[H, G] ∪ 换向弧)（严格不相交）
  have hAll := unionPieceLabel_props hR.1 hBSw.1 hR.2.1 hBSw.2.2.2
    (hA := hTplTop s X G B)
    (hB := unionPieceLabel (tplBotSet s G B) (hTplBot s X G B) (hTplSwitch s X G B)) (by
      rintro z ⟨g₁, hg₁, rfl⟩ hmem
      rcases hmem with ⟨g₂, hg₂, heq⟩ | ⟨θ, hθ, heq⟩
      · exact False.elim (rail_top_ne_bot s (hsub_T hg₁) (hsub_T hg₂) heq.symm)
      · exact False.elim (hsep.switch_top θ hθ g₁ (hsub_XG hg₁) heq))
  have hv_top : ∀ g ∈ Icc (hOf G B) G,
      hTplCurve s X G B (s.rail 1 g) = labelTop X (s.arcLen 1 (-X)) g := by
    intro g hg
    change unionPieceLabel (s.rail 1 '' Icc (hOf G B) G) (hTplTop s X G B)
      (unionPieceLabel (tplBotSet s G B) (hTplBot s X G B) (hTplSwitch s X G B)) (s.rail 1 g) = _
    rw [hAll.2.1 _ ⟨g, hg, rfl⟩]
    exact hR.2.2.1 g hg
  have hv_bot : ∀ g ∈ Icc (hOf G B) G,
      hTplCurve s X G B (s.rail (-1) g) = labelBot (s.arcLen (-1) (-X)) g := by
    intro g hg
    have hmem : s.rail (-1) g ∈ tplBotSet s G B ∪ tplSwitchSet s G B := Or.inl ⟨g, hg, rfl⟩
    change unionPieceLabel (s.rail 1 '' Icc (hOf G B) G) (hTplTop s X G B)
      (unionPieceLabel (tplBotSet s G B) (hTplBot s X G B) (hTplSwitch s X G B)) (s.rail (-1) g) = _
    rw [hAll.2.2.1 _ hmem]
    change unionPieceLabel (s.rail (-1) '' Icc (hOf G B) G) (hTplBot s X G B) (hTplSwitch s X G B) (s.rail (-1) g) = _
    rw [hBSw.2.1 _ ⟨g, hg, rfl⟩]
    exact hR.2.2.2.2.2 g hg
  have hv_sw : ∀ θ ∈ swI G B,
      hTplCurve s X G B (switchArcPt (swO s G B) (swR s G B) θ) =
        switchArcLabel (labelBot (s.arcLen (-1) (-X)) G) (swR s G B) G B θ := by
    intro θ hθ
    have hmem : switchArcPt (swO s G B) (swR s G B) θ ∈ tplBotSet s G B ∪ tplSwitchSet s G B :=
      Or.inr ⟨θ, hθ, rfl⟩
    change unionPieceLabel (s.rail 1 '' Icc (hOf G B) G) (hTplTop s X G B)
      (unionPieceLabel (tplBotSet s G B) (hTplBot s X G B) (hTplSwitch s X G B))
      (switchArcPt (swO s G B) (swR s G B) θ) = _
    rw [hAll.2.2.1 _ hmem]
    have hmem_sw : switchArcPt (switchCenter (s.rail 1 G) (switchRadius (s.r G) (s.x G) B) G B)
        (switchRadius (s.r G) (s.x G) B) θ ∈
        switchArcPt (switchCenter (s.rail 1 G) (switchRadius (s.r G) (s.x G) B) G B)
          (switchRadius (s.r G) (s.x G) B) '' Icc (G - B) (-hOf G B - switchA B) := ⟨θ, hθ, rfl⟩
    change unionPieceLabel (s.rail (-1) '' Icc (hOf G B) G) (hTplBot s X G B) (hTplSwitch s X G B)
      (switchArcPt (switchCenter (s.rail 1 G) (switchRadius (s.r G) (s.x G) B) G B)
        (switchRadius (s.r G) (s.x G) B) θ) = _
    rw [hBSw.2.2.1 _ hmem_sw]
    have hlen : (-hOf G B - switchA B) - (G - B) = 2 * (B - switchA B) := switch_arc_angle_len hp.hH_eq
    have hr_star_pos : 0 < swR s G B := by
      unfold swR switchRadius
      exact div_pos (mul_pos (s.hr_pos G hp.hG_mem) (s.x_pos hp.hG_mem)) hp.hsinB_pos
    change paramPieceLabel (swI G B) (switchArcPt (swO s G B) (swR s G B))
      (switchArcLabel (labelBot (s.arcLen (-1) (-X)) G) (swR s G B) G B)
      (switchArcPt (swO s G B) (swR s G B) θ) = _
    exact paramPieceLabel_apply
      (switchArcPt_injOn (O_star := swO s G B) hr_star_pos (by linarith [Real.pi_pos, hp.hB_lt_pi2, hp.hα_pos]))
      hθ
  have hpos : ∀ z ∈ tplCurveSet s G B, 0 < z 0 := by
    rintro z (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩ | ⟨θ, hθ, rfl⟩)
    · exact (ideal_rail_top_x_strictMono hI).2 g (hsub_XG hg)
    · have hne : g ≠ -X := by linarith [hg.1, hp.hH_icc.1, hp.hX_bounds.1]
      have hx := (ideal_rail_bot_x_strictMono hI).2 g (hsub_XG hg)
      exact lt_of_le_of_ne hx.1 (fun h0 => hne (hx.2.mp h0.symm))
    · exact ideal_switchArc_x_pos_of_center_pos hI hO0_pos hθ
  exact ⟨hAll.1, hAll.2.2.2, hv_top, hv_bot, hv_sw, hpos, fun z hz hz0 => by linarith [hpos z hz]⟩

/-- **`coreCurveSet ∩ tplCurveSet` 标签自动 100% 一致**（衔接点 `p_t(H)` 与 `p_b(H)`）。 -/
theorem coreCurve_tplCurve_agree {U X G B : ℝ} {s : StripData}
    (hI : Ideal U X G B s) (hsep : NonAccidentalCurveSep s X G B)
    (hO0_pos : 0 < swO s G B 0) :
    ∀ z ∈ coreCurveSet s X G B, z ∈ tplCurveSet s G B →
      hCoreCurve s X G B z = hTplCurve s X G B z := by
  have hp := ideal_extract_params hI
  have hC := coreCurve_props hI hsep
  have hT := tplCurve_props hI hsep hO0_pos
  have hsub_C : Icc (-X) (hOf G B) ⊆ Icc s.lo s.hi := fun g hg => ⟨hp.hlo.le.trans hg.1, hg.2.trans (hp.hHG.trans hp.hhi.le)⟩
  have hsub_T : Icc (hOf G B) G ⊆ Icc s.lo s.hi := fun g hg => ⟨(hp.hlo.le.trans hp.hXH).trans hg.1, hg.2.trans hp.hhi.le⟩
  have hsub_CXG : Icc (-X) (hOf G B) ⊆ Icc (-X) G := fun g hg => ⟨hg.1, hg.2.trans hp.hHG⟩
  have hsub_TXG : Icc (hOf G B) G ⊆ Icc (-X) G := fun g hg => ⟨hp.hXH.trans hg.1, hg.2⟩
  intro z hzC hzT
  rcases hzC with ⟨u, hu, rfl⟩ | ⟨g₁, hg₁, rfl⟩ | ⟨g₁, hg₁, rfl⟩
  · rcases hzT with ⟨g₂, hg₂, heq⟩ | ⟨g₂, hg₂, heq⟩ | ⟨θ, hθ, heq⟩
    · obtain ⟨_, hgX, _⟩ := ideal_centralArc_inter_railTop hI hu (hsub_TXG hg₂) heq.symm
      linarith [hg₂.1, hp.hH_icc.1, hp.hX_bounds.1]
    · exact False.elim (hsep.arc_bot u hu g₂ (hsub_TXG hg₂) heq.symm)
    · exact False.elim (hsep.switch_arc θ hθ u hu heq)
  · rcases hzT with ⟨g₂, hg₂, heq⟩ | ⟨g₂, hg₂, heq⟩ | ⟨θ, hθ, heq⟩
    · have hg_eq : g₁ = g₂ := (rail_cross_inj s (by norm_num) (by norm_num) (hsub_C hg₁) (hsub_T hg₂) heq.symm).2
      have h1 : g₁ = hOf G B := by linarith [hg₁.2, hg₂.1]
      rw [hC.2.2.2.1 g₁ hg₁, hg_eq, hT.2.2.1 g₂ hg₂, ← hg_eq]
    · exact False.elim (rail_top_ne_bot s (hsub_C hg₁) (hsub_T hg₂) heq.symm)
    · exact False.elim (hsep.switch_top θ hθ g₁ (hsub_CXG hg₁) heq)
  · rcases hzT with ⟨g₂, hg₂, heq⟩ | ⟨g₂, hg₂, heq⟩ | ⟨θ, hθ, heq⟩
    · exact False.elim (rail_top_ne_bot s (hsub_T hg₂) (hsub_C hg₁) heq)
    · have hg_eq : g₁ = g₂ := (rail_cross_inj s (by norm_num) (by norm_num) (hsub_C hg₁) (hsub_T hg₂) heq.symm).2
      rw [hC.2.2.2.2.1 g₁ hg₁, hg_eq, hT.2.2.2.1 g₂ hg₂, ← hg_eq]
    · obtain ⟨_, hgG⟩ := hsep.switch_bot θ hθ g₁ (hsub_CXG hg₁) heq
      linarith [hg₁.2, hp.hH_icc.2, hp.hG_icc.1]

/-- **8 条保护射线（`Z, C, B, T, U, W0, P0, R0`）基点位置与自相似标签精确相容定理**。 -/
theorem ray_basepoints_agreement_of_ideal {U X G B : ℝ} {s : StripData}
    (hI : Ideal U X G B s) :
    let u := s.arcLen 1 (-X)
    let v := s.arcLen (-1) (-X)
    let H := hOf G B
    let T := s.rail 1 G
    let Bpt := s.rail (-1) G
    let W := swW s G B
    let k := scale s G B
    let E := point s G B
    let P_star := valStar s X G B
    let hT_val := labelTop X u G
    let hB_val := labelBot v G
    let hW_val := switchExitLabel hB_val (swR s G B) B (switchA B)
    -- Z, C 基点
    s.rail (-1) (-X) = centralZ ∧ labelBot v (-X) = 0 ∧
    s.rail 1 (-X) = centralC X ∧ labelTop X u (-X) = 2 * X ∧
    -- T = S(p_b(H)) 与标签相容
    T = simStep E k (s.rail (-1) H) ∧
    hT_val = labelStep P_star k (labelBot v H) ∧
    -- U 基点 = S(B) 与标签
    labelStep P_star k hB_val = labelIter P_star k 1 hB_val ∧
    -- W0 基点 = W = S(p_t(H)) 与标签相容
    W = simStep E k (s.rail 1 H) ∧
    hW_val = labelStep P_star k (labelTop X u H) ∧
    -- P0 基点 = S(T) = S²(p_b(H)) 与标签相容
    simStep E k T = simIter E k 2 (s.rail (-1) H) ∧
    labelStep P_star k hT_val = labelIter P_star k 2 (labelBot v H) ∧
    -- R0 基点 = S²(B) 与标签
    simIter E k 2 Bpt = simStep E k (simStep E k Bpt) ∧
    labelIter P_star k 2 hB_val = labelStep P_star k (labelStep P_star k hB_val) := by
  intro u v H T Bpt W k E P_star hT_val hB_val hW_val
  have hp := ideal_extract_params hI
  have hag := ideal_actual_geometric_pieces_joint_agreement hI (wZ := 1) (ρ := 2) (by norm_num) (by norm_num)
  have hsub_XG : Icc (-X) G ⊆ Icc s.lo s.hi := fun g hg => ⟨hp.hlo.le.trans hg.1, hg.2.trans hp.hhi.le⟩
  have hT_pt : T = simStep E k (s.rail (-1) H) := hag.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
  have hW_pt : W = simStep E k (s.rail 1 H) := hag.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
  have hT_lab : hT_val = labelStep P_star k (labelBot v H) := by
    have h1 := hag.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [paramPieceLabel_apply (strip_rail_injOn s (by norm_num) hsub_XG) ⟨hp.hXH, hp.hHG⟩,
        paramPieceLabel_apply (strip_rail_injOn s (by norm_num) hsub_XG) ⟨hp.hXG, le_rfl⟩] at h1
    exact h1.symm
  have hW_lab : hW_val = labelStep P_star k (labelTop X u H) := by
    have h1 := hag.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hlen : (-H - switchA B) - (G - B) = 2 * (B - switchA B) := switch_arc_angle_len hp.hH_eq
    have hr_star_pos : 0 < swR s G B := by
      unfold swR switchRadius
      exact div_pos (mul_pos (s.hr_pos G hp.hG_mem) (s.x_pos hp.hG_mem)) hp.hsinB_pos
    have hW_sw : paramPieceLabel (Icc (G - B) (-hOf G B - switchA B)) (switchArcPt (swO s G B) (swR s G B))
        (switchArcLabel hB_val (swR s G B) G B) W = hW_val := by
      change paramPieceLabel (Icc (G - B) (-hOf G B - switchA B)) (switchArcPt (swO s G B) (swR s G B))
          (switchArcLabel hB_val (swR s G B) G B)
          (switchArcPt (swO s G B) (swR s G B) (-H - switchA B)) = hW_val
      rw [paramPieceLabel_apply
        (switchArcPt_injOn (O_star := swO s G B) hr_star_pos
          (by linarith [Real.pi_pos, hp.hB_lt_pi2, hp.hα_pos]))
        ⟨by linarith [hlen, hp.hα_lt_B], le_rfl⟩]
      change hB_val + swR s G B * ((-H - switchA B) - (G - B)) =
        hB_val + 2 * swR s G B * (B - switchA B)
      rw [hlen]; ring
    rw [paramPieceLabel_apply (strip_rail_injOn s (by norm_num) hsub_XG) ⟨hp.hXH, hp.hHG⟩] at h1
    change labelStep P_star k (labelTop X u H) =
      paramPieceLabel (Icc (G - B) (-hOf G B - switchA B)) (switchArcPt (swO s G B) (swR s G B))
        (switchArcLabel hB_val (swR s G B) G B) W at h1
    rw [hW_sw] at h1
    exact h1.symm
  refine ⟨hI.bot, by simp [labelBot, v], hI.top, by simp [labelTop, u],
    hT_pt, hT_lab, (labelIter_one _ _ _).symm, hW_pt, hW_lab, ?_, ?_, ?_, ?_⟩
  · rw [hT_pt]; simp only [simIter_succ, simIter_zero]
  · rw [hT_lab]; simp only [labelIter_succ, labelIter_zero]
  · simp only [simIter_succ, simIter_zero]
  · simp only [labelIter_succ, labelIter_zero]

/-! ## 第五部分：端到端核对与对接 `realConfigJointData_selfSimilar_label_and_calibration` -/

/-- **核对 `realConfigJointData_selfSimilar_label_and_calibration` 全部前提的端到端总装定理**：
    - 全部 14 项 ODE、初值、换向零接触、粘合尺度 `k`、不动点 `E` 条件**自动由 `Ideal` 放电**；
    - 仅保留 `D` 的既有环界/空圆字段与有限外部片段紧性/连续性/有限重合条件（绝不假设校准或无穷层重合！）。 -/
theorem ideal_realConfigJointData_selfSimilar_label_and_calibration
    (D : RealConfigJointData) {U G B : ℝ} {s : StripData} {hCore hT0 : P → ℝ}
    (hI : Ideal U D.X G B s)
    (hk_eq : D.k = scale s G B)
    (hE_eq : D.E = point s G B)
    (hCore_compact : IsCompact D.Core)
    (hT0_compact : IsCompact D.T0)
    (hCore_cont : ContinuousOn hCore D.Core)
    (hT0_cont : ContinuousOn hT0 D.T0)
    (hCore_T0 : ∀ z ∈ D.Core, z ∈ D.T0 → hCore z = hT0 z)
    (hCore_S1 : ∀ w ∈ D.T0, simStep D.E D.k w ∈ D.Core →
      hCore (simStep D.E D.k w) = labelStep (valStar s D.X G B) D.k (hT0 w))
    (hT0_S1 : ∀ w ∈ D.T0, simStep D.E D.k w ∈ D.T0 →
      hT0 (simStep D.E D.k w) = labelStep (valStar s D.X G B) D.k (hT0 w))
    (hT0_S2 : ∀ w ∈ D.T0, simIter D.E D.k 2 w ∈ D.T0 →
      hT0 (simIter D.E D.k 2 w) = labelIter (valStar s D.X G B) D.k 2 (hT0 w))
    (hCore_axis : ∀ z ∈ D.Core, z 0 = 0 → hCore z = 0)
    (hT0_axis : ∀ w ∈ D.T0, w 0 = 0 → hT0 w = 0) :
    let u := s.arcLen 1 (-D.X)
    let v := s.arcLen (-1) (-D.X)
    let V := glueLabel (labelTop D.X u G) (labelBot v (hOf G B)) D.k
    let P_star := valStar s D.X G B
    ∃ h : P → ℝ,
      IsCompact D.K ∧
      (∀ z ∈ D.Core, h z = hCore z) ∧
      (∀ j : ℕ, ∀ w ∈ D.T0, h (simIter D.E D.k j w) = V^[j] (hT0 w)) ∧
      (∀ z ∈ (⋃ j : ℕ, simIter D.E D.k j '' D.T0) ∪ {D.E}, h (simStep D.E D.k z) = V (h z)) ∧
      (∀ z ∈ D.K, h (mirrorX z) = -h z) ∧
      h D.E = P_star ∧
      h (mirrorX D.E) = -P_star ∧
      ContinuousOn h D.K ∧
      ContinuousWithinAt h D.K D.E ∧
      ContinuousWithinAt h D.K (mirrorX D.E) ∧
      mirrorX D.E ≠ D.E ∧
      h D.E - h (mirrorX D.E) = U * dist (mirrorX D.E) D.E := by
  intro u v V P_star
  have hp := ideal_extract_params hI
  have hk_ne1 : D.k ≠ 1 := D.hk1.ne
  have hP_eq : glueFixedLabel (labelTop D.X u G) (labelBot v (hOf G B)) D.k = P_star := by
    dsimp [P_star, valStar, u, v]; rw [← hk_eq]
  have hV_step : ∀ l : ℝ, labelStep P_star D.k l = V l := by
    intro l
    rw [← hP_eq]
    exact labelStep_eq_glueLabel hk_ne1 l
  have hV_iter2 : ∀ l : ℝ, labelIter P_star D.k 2 l = V^[2] l := by
    intro l
    rw [← hP_eq]
    exact labelIter_eq_glueLabel_iterate hk_ne1 2 l
  have hres := realConfigJointData_selfSimilar_label_and_calibration
    (U := U) (G := G) (D_ang := B) (α := switchA B) (H := hOf G B)
    (hCore := hCore) (hT0 := hT0) D s
    hp.hlo hp.hhi hp.hcosX hp.hXH hp.hHG hp.hH_eq hp.hswitch hp.hsinB_pos hp.hsinα_pos
    hp.hr0 hp.hO0 hp.hinit_K0 hp.hode_eq hp.hswitchM
    hk_eq (by rw [hE_eq, hk_eq]; rfl)
    hCore_compact hT0_compact hCore_cont hT0_cont hCore_T0
    (fun w hw hm => by rw [show glueLabel (labelTop D.X (s.arcLen 1 (-D.X)) G) (labelBot (s.arcLen (-1) (-D.X)) (hOf G B)) D.k = V from rfl, ← hV_step]; exact hCore_S1 w hw hm)
    (fun w hw hm => by rw [show glueLabel (labelTop D.X (s.arcLen 1 (-D.X)) G) (labelBot (s.arcLen (-1) (-D.X)) (hOf G B)) D.k = V from rfl, ← hV_step]; exact hT0_S1 w hw hm)
    (fun w hw hm => by rw [show glueLabel (labelTop D.X (s.arcLen 1 (-D.X)) G) (labelBot (s.arcLen (-1) (-D.X)) (hOf G B)) D.k = V from rfl, ← hV_iter2]; exact hT0_S2 w hw hm)
    hCore_axis hT0_axis
  change ∃ h : P → ℝ,
    IsCompact D.K ∧
    (∀ z ∈ D.Core, h z = hCore z) ∧
    (∀ j : ℕ, ∀ w ∈ D.T0, h (simIter D.E D.k j w) = V^[j] (hT0 w)) ∧
    (∀ z ∈ (⋃ j : ℕ, simIter D.E D.k j '' D.T0) ∪ {D.E}, h (simStep D.E D.k z) = V (h z)) ∧
    (∀ z ∈ D.K, h (mirrorX z) = -h z) ∧
    h D.E = glueFixedLabel (labelTop D.X u G) (labelBot v (hOf G B)) D.k ∧
    h (mirrorX D.E) = -glueFixedLabel (labelTop D.X u G) (labelBot v (hOf G B)) D.k ∧
    ContinuousOn h D.K ∧
    ContinuousWithinAt h D.K D.E ∧
    ContinuousWithinAt h D.K (mirrorX D.E) ∧
    mirrorX D.E ≠ D.E ∧
    h D.E - h (mirrorX D.E) = U * dist (mirrorX D.E) D.E at hres
  rw [hP_eq] at hres
  exact hres

/-- **`tplCurveSet` 上的首次自相似粘合一致性（`p_b(H) ↦ T` 与 `p_t(H) ↦ W`）**。 -/
theorem tplCurve_first_copy_glue_agree {U X G B : ℝ} {s : StripData}
    (hI : Ideal U X G B s) (hsep : NonAccidentalCurveSep s X G B)
    (hO0_pos : 0 < swO s G B 0) :
    let H := hOf G B
    let k := scale s G B
    let E := point s G B
    let P_star := valStar s X G B
    let hT0 := hTplCurve s X G B
    s.rail (-1) H ∈ tplCurveSet s G B ∧
    s.rail 1 H ∈ tplCurveSet s G B ∧
    simStep E k (s.rail (-1) H) ∈ tplCurveSet s G B ∧
    simStep E k (s.rail 1 H) ∈ tplCurveSet s G B ∧
    hT0 (simStep E k (s.rail (-1) H)) = labelStep P_star k (hT0 (s.rail (-1) H)) ∧
    hT0 (simStep E k (s.rail 1 H)) = labelStep P_star k (hT0 (s.rail 1 H)) := by
  intro H k E P_star hT0
  have hp := ideal_extract_params hI
  have hT := tplCurve_props hI hsep hO0_pos
  have hR := ray_basepoints_agreement_of_ideal hI
  have hpb_mem : s.rail (-1) H ∈ tplCurveSet s G B :=
    Or.inr (Or.inl ⟨H, ⟨le_rfl, hp.hHG⟩, rfl⟩)
  have hpt_mem : s.rail 1 H ∈ tplCurveSet s G B :=
    Or.inl ⟨H, ⟨le_rfl, hp.hHG⟩, rfl⟩
  have hT_eq : simStep E k (s.rail (-1) H) = s.rail 1 G := hR.2.2.2.2.1.symm
  have hW_eq : simStep E k (s.rail 1 H) = swW s G B := hR.2.2.2.2.2.2.2.1.symm
  have hT_mem : s.rail 1 G ∈ tplCurveSet s G B :=
    Or.inl ⟨G, ⟨hp.hHG, le_rfl⟩, rfl⟩
  have hlen_sw : (-H - switchA B) - (G - B) = 2 * (B - switchA B) := switch_arc_angle_len hp.hH_eq
  have hW_in_I : -H - switchA B ∈ Icc (G - B) (-H - switchA B) :=
    ⟨by linarith [hlen_sw, hp.hα_lt_B], le_rfl⟩
  have hW_mem : swW s G B ∈ tplCurveSet s G B :=
    Or.inr (Or.inr ⟨-H - switchA B, hW_in_I, rfl⟩)
  refine ⟨hpb_mem, hpt_mem, by rw [hT_eq]; exact hT_mem, by rw [hW_eq]; exact hW_mem, ?_, ?_⟩
  · change hTplCurve s X G B (simStep E k (s.rail (-1) H)) =
      labelStep P_star k (hTplCurve s X G B (s.rail (-1) H))
    rw [hT_eq, hT.2.2.1 G ⟨hp.hHG, le_rfl⟩, hT.2.2.2.1 H ⟨le_rfl, hp.hHG⟩]
    exact hR.2.2.2.2.2.1
  · change hTplCurve s X G B (simStep E k (s.rail 1 H)) =
      labelStep P_star k (hTplCurve s X G B (s.rail 1 H))
    rw [hW_eq]
    have hswW := hT.2.2.2.2.1 (-H - switchA B) hW_in_I
    change hTplCurve s X G B (switchArcPt (swO s G B) (swR s G B) (-H - switchA B)) = _
    rw [hswW, hT.2.2.1 H ⟨le_rfl, hp.hHG⟩]
    have hlen : (-H - switchA B) - (G - B) = 2 * (B - switchA B) := switch_arc_angle_len hp.hH_eq
    have heq_lab : switchArcLabel (labelBot (s.arcLen (-1) (-X)) G) (swR s G B) G B (-H - switchA B) =
        switchExitLabel (labelBot (s.arcLen (-1) (-X)) G) (swR s G B) B (switchA B) := by
      unfold switchArcLabel switchExitLabel
      rw [hlen]; ring
    rw [heq_lab]
    exact hR.2.2.2.2.2.2.2.2.1

/-- **曲线 + 外部辅助集装配版端到端定理**：
    从 `Ideal`、`RealConfigJointData`（要求 `D.F₀.center = swO s G B`）、`NonAccidentalCurveSep`
    自动构造实际曲线部分 `coreCurveSet` / `tplCurveSet` 及其标签，
    自动放电全部 ODE/初值/换向/粘合/校准条件、曲线紧性、曲线连续性、曲线衔接一致性与曲线虚轴零条件，
    仅保留外部辅助片段 `CoreExt` / `T0Ext` 的紧性、连续性、虚轴零与跨集相容条件！ -/
theorem ideal_curve_ext_realConfigJointData_selfSimilar_label_and_calibration
    (D : RealConfigJointData) {U G B : ℝ} {s : StripData}
    {CoreExt T0Ext : Set P} {hCoreExt hT0Ext : P → ℝ}
    (hI : Ideal U D.X G B s)
    (hk_eq : D.k = scale s G B)
    (hE_eq : D.E = point s G B)
    (hO_eq : D.F₀.center = swO s G B)
    (hCore_eq : D.Core = coreCurveSet s D.X G B ∪ CoreExt)
    (hT0_eq : D.T0 = tplCurveSet s G B ∪ T0Ext)
    (hsep : NonAccidentalCurveSep s D.X G B)
    -- 仅保留外部辅助片段与复制重合条件
    (hCE_compact : IsCompact CoreExt)
    (hTE_compact : IsCompact T0Ext)
    (hCE_cont : ContinuousOn hCoreExt CoreExt)
    (hTE_cont : ContinuousOn hT0Ext T0Ext)
    (hCE_agree : ∀ z ∈ coreCurveSet s D.X G B, z ∈ CoreExt → hCoreCurve s D.X G B z = hCoreExt z)
    (hTE_agree : ∀ z ∈ tplCurveSet s G B, z ∈ T0Ext → hTplCurve s D.X G B z = hT0Ext z)
    (hCE_T0 : ∀ z ∈ CoreExt, z ∈ T0Ext → hCoreExt z = hT0Ext z)
    (hCC_TE : ∀ z ∈ coreCurveSet s D.X G B, z ∈ T0Ext → hCoreCurve s D.X G B z = hT0Ext z)
    (hCE_TC : ∀ z ∈ CoreExt, z ∈ tplCurveSet s G B → hCoreExt z = hTplCurve s D.X G B z)
    (hCE_axis : ∀ z ∈ CoreExt, z 0 = 0 → hCoreExt z = 0)
    (hTE_axis : ∀ w ∈ T0Ext, w 0 = 0 → hT0Ext w = 0)
    (hCore_S1 : ∀ w ∈ D.T0, simStep D.E D.k w ∈ D.Core →
      unionPieceLabel (coreCurveSet s D.X G B) (hCoreCurve s D.X G B) hCoreExt (simStep D.E D.k w) =
      labelStep (valStar s D.X G B) D.k
        (unionPieceLabel (tplCurveSet s G B) (hTplCurve s D.X G B) hT0Ext w))
    (hT0_S1 : ∀ w ∈ D.T0, simStep D.E D.k w ∈ D.T0 →
      unionPieceLabel (tplCurveSet s G B) (hTplCurve s D.X G B) hT0Ext (simStep D.E D.k w) =
      labelStep (valStar s D.X G B) D.k
        (unionPieceLabel (tplCurveSet s G B) (hTplCurve s D.X G B) hT0Ext w))
    (hT0_S2 : ∀ w ∈ D.T0, simIter D.E D.k 2 w ∈ D.T0 →
      unionPieceLabel (tplCurveSet s G B) (hTplCurve s D.X G B) hT0Ext (simIter D.E D.k 2 w) =
      labelIter (valStar s D.X G B) D.k 2
        (unionPieceLabel (tplCurveSet s G B) (hTplCurve s D.X G B) hT0Ext w)) :
    let u := s.arcLen 1 (-D.X)
    let v := s.arcLen (-1) (-D.X)
    let V := glueLabel (labelTop D.X u G) (labelBot v (hOf G B)) D.k
    let P_star := valStar s D.X G B
    let hCore := unionPieceLabel (coreCurveSet s D.X G B) (hCoreCurve s D.X G B) hCoreExt
    let hT0 := unionPieceLabel (tplCurveSet s G B) (hTplCurve s D.X G B) hT0Ext
    ∃ h : P → ℝ,
      IsCompact D.K ∧
      (∀ z ∈ D.Core, h z = hCore z) ∧
      (∀ j : ℕ, ∀ w ∈ D.T0, h (simIter D.E D.k j w) = V^[j] (hT0 w)) ∧
      (∀ z ∈ (⋃ j : ℕ, simIter D.E D.k j '' D.T0) ∪ {D.E}, h (simStep D.E D.k z) = V (h z)) ∧
      (∀ z ∈ D.K, h (mirrorX z) = -h z) ∧
      h D.E = P_star ∧
      h (mirrorX D.E) = -P_star ∧
      ContinuousOn h D.K ∧
      ContinuousWithinAt h D.K D.E ∧
      ContinuousWithinAt h D.K (mirrorX D.E) ∧
      mirrorX D.E ≠ D.E ∧
      h D.E - h (mirrorX D.E) = U * dist (mirrorX D.E) D.E := by
  intro u v V P_star hCore hT0
  have hO0_pos : 0 < swO s G B 0 := hO_eq ▸ D.hO0_pos
  have hCC := coreCurve_props hI hsep
  have hTC := tplCurve_props hI hsep hO0_pos
  have hCT_agree := coreCurve_tplCurve_agree hI hsep hO0_pos
  have hCoreU := unionPieceLabel_props hCC.1 hCE_compact hCC.2.1 hCE_cont hCE_agree
  have hT0U := unionPieceLabel_props hTC.1 hTE_compact hTC.2.1 hTE_cont hTE_agree
  have hCore_compact : IsCompact D.Core := by rw [hCore_eq]; exact hCoreU.1
  have hT0_compact : IsCompact D.T0 := by rw [hT0_eq]; exact hT0U.1
  have hCore_cont : ContinuousOn hCore D.Core := by rw [hCore_eq]; exact hCoreU.2.2.2
  have hT0_cont : ContinuousOn hT0 D.T0 := by rw [hT0_eq]; exact hT0U.2.2.2
  have hCore_T0 : ∀ z ∈ D.Core, z ∈ D.T0 → hCore z = hT0 z := by
    intro z hzC hzT
    rw [hCore_eq] at hzC; rw [hT0_eq] at hzT
    dsimp only [hCore, hT0]
    rcases hzC with hzCC | hzCE <;> rcases hzT with hzTC | hzTE
    · rw [hCoreU.2.1 z hzCC, hT0U.2.1 z hzTC]; exact hCT_agree z hzCC hzTC
    · rw [hCoreU.2.1 z hzCC, hT0U.2.2.1 z hzTE]; exact hCC_TE z hzCC hzTE
    · rw [hCoreU.2.2.1 z hzCE, hT0U.2.1 z hzTC]; exact hCE_TC z hzCE hzTC
    · rw [hCoreU.2.2.1 z hzCE, hT0U.2.2.1 z hzTE]; exact hCE_T0 z hzCE hzTE
  have hCore_axis : ∀ z ∈ D.Core, z 0 = 0 → hCore z = 0 := by
    intro z hz hz0; rw [hCore_eq] at hz; dsimp only [hCore]
    rcases hz with hzCC | hzCE
    · rw [hCoreU.2.1 z hzCC]; exact hCC.2.2.2.2.2.2 z hzCC hz0
    · rw [hCoreU.2.2.1 z hzCE]; exact hCE_axis z hzCE hz0
  have hT0_axis : ∀ w ∈ D.T0, w 0 = 0 → hT0 w = 0 := by
    intro w hw hw0; rw [hT0_eq] at hw; dsimp only [hT0]
    rcases hw with hwTC | hwTE
    · rw [hT0U.2.1 w hwTC]; exact hTC.2.2.2.2.2.2 w hwTC hw0
    · rw [hT0U.2.2.1 w hwTE]; exact hTE_axis w hwTE hw0
  exact ideal_realConfigJointData_selfSimilar_label_and_calibration D hI hk_eq hE_eq
    hCore_compact hT0_compact hCore_cont hT0_cont hCore_T0 hCore_S1 hT0_S1 hT0_S2 hCore_axis hT0_axis

/-! ## 公理审计 -/

#print axioms tplCurve_first_copy_glue_agree
#print axioms ideal_curve_ext_realConfigJointData_selfSimilar_label_and_calibration

#print axioms switchM_eq_M
#print axioms ideal_extract_params
#print axioms ideal_exact_calibration
#print axioms ideal_glueSimilar_eq_simStep
#print axioms ideal_glueLabel_eq_labelStep
#print axioms rail_top_ne_bot
#print axioms rail_cross_inj
#print axioms ideal_top_angle_mem_Ioo
#print axioms ideal_bot_angle_mem_Ioo
#print axioms ideal_rail_top_x_strictMono
#print axioms ideal_rail_top_y_strictAnti
#print axioms ideal_rail_bot_x_strictMono
#print axioms ideal_centralArc_axis
#print axioms ideal_centralArc_inter_railTop
#print axioms ideal_centralArc_ne_centralZ
#print axioms ideal_switchArc_x_pos_of_center_pos
#print axioms ideal_actual_geometric_pieces_joint_agreement
#print axioms coreCurve_props
#print axioms tplCurve_props
#print axioms coreCurve_tplCurve_agree
#print axioms ray_basepoints_agreement_of_ideal
#print axioms ideal_realConfigJointData_selfSimilar_label_and_calibration

end
end Lean20M
end DT
