import Integrated

open Filter Topology Metric Set
open scoped RealInnerProductSpace Classical

namespace DT
namespace Lean15F
noncomputable section

/-!
# Lean15F：真实下界总装——将 `Lean13E.fullConfigLabel` 对接至 `Integrated.lean`

本模块严格位于独立命名空间 `DT.Lean15F`，只读导入 `Integrated`（含 `Joint`、`MeshBridge`、
`StrictSign` 以及 `Lean13E_Calibration`、`Lean13E_ActualKh`、`Lean13KAssembly`），
零 `sorry`、零 `admit`、零 `native_decide`、零自定义公理。

核心目标：
1. 直接以 `Lean13E.fullConfigLabel D.Core D.T0 D.E D.k P_star hCore hT0`（非存在量词隐藏）
   构造 `Lean13E.SelfSimLabelSpec`，仅依赖 `RealConfigJointData` 的环界与有限片段紧性/连续性/
   有限重合/虚轴归零条件，**不假设任何无穷层一致性**。
2. 逐项放电 `Integrated.lean` 中 `Lean13K.lower_without_initial_mesh` 的四个标签总装参数：
   - `hlabelsR`（右臂池自相似伸缩，由 `hF_self_similar` 与 `realSim_f` 推出）；
   - `hmirror_h`（全域镜像差不变，由 `hF_antisymm` 推出）；
   - `cont`（全域连续性 `ContinuousOn h D.K`，由 `hF_continuousOn` 推出）；
   - `cal`（两端校准 `h D.E - h (mirrorX D.E) = U * dist (mirrorX D.E) D.E`，
     在 `cal_iff_Pstar_eq` 中证明其充要等价于 `P_star = U * D.E 0`，并在
     `lower_from_fullConfigLabel_and_stripODE` 中通过 `Lean13E.exact_calibration_of_stripODE`
     在零校准假设下自动消除）。
3. 结合 `MeshBridge`（`DT.realize_samples` 与 `Lean13K.lower_without_initial_mesh`）消除初始网格
   `R`，同时消去总装参数 `h, hlabelsR, hmirror_h, cont, cal`（以及 ODE 版本中的 `P_star` 与 `hcal`）。
-/

/-! ## 第一部分：从 `RealConfigJointData` 与有限片段前提构造 `SelfSimLabelSpec` -/

/-- 由 `RealConfigJointData` 和有限片段前提构造 `Lean13E.SelfSimLabelSpec`。
    其 `hF` 在定义上恒等于 `Lean13E.fullConfigLabel D.Core D.T0 D.E D.k P_star hCore hT0`，
    其 `KSet` 在定义上恒等于 `D.K`。 -/
def mkLabelSpec (D : RealConfigJointData) (P_star : ℝ) (hCore hT0 : P → ℝ)
    (hCore_compact : IsCompact D.Core) (hT0_compact : IsCompact D.T0)
    (hCore_cont : ContinuousOn hCore D.Core) (hT0_cont : ContinuousOn hT0 D.T0)
    (hCore_T0 : ∀ z ∈ D.Core, z ∈ D.T0 → hCore z = hT0 z)
    (hCore_S1 : ∀ w ∈ D.T0, simStep D.E D.k w ∈ D.Core →
      hCore (simStep D.E D.k w) = Lean13E.labelStep P_star D.k (hT0 w))
    (hT0_S1 : ∀ w ∈ D.T0, simStep D.E D.k w ∈ D.T0 →
      hT0 (simStep D.E D.k w) = Lean13E.labelStep P_star D.k (hT0 w))
    (hT0_S2 : ∀ w ∈ D.T0, simIter D.E D.k 2 w ∈ D.T0 →
      hT0 (simIter D.E D.k 2 w) = Lean13E.labelIter P_star D.k 2 (hT0 w))
    (hCore_axis : ∀ z ∈ D.Core, z 0 = 0 → hCore z = 0)
    (hT0_axis : ∀ w ∈ D.T0, w 0 = 0 → hT0 w = 0) :
    Lean13E.SelfSimLabelSpec :=
  let hthr := Lean13E.r12k_annulus_disjoint_thresholds D.hk0 D.hk_hi D.hm0
  { Core := D.Core
    T0 := D.T0
    E := D.E
    k := D.k
    P_star := P_star
    hCore := hCore
    hT0 := hT0
    rCore := 33.4 * D.m
    rMin := 1.35 * D.m
    rMax := 987 * D.m
    hk0 := D.hk0
    hk1 := D.hk1
    hEx_pos := by linarith [D.hEx]
    hCore_compact := hCore_compact
    hT0_compact := hT0_compact
    hCore_cont := hCore_cont
    hT0_cont := hT0_cont
    hrCore_pos := by linarith [D.hm0]
    hrMin_pos := by linarith [D.hm0]
    hCore_min := D.hCore_min
    hT0_min := D.hT0_min
    hT0_max := D.hT0_max
    hgap_T0 := hthr.1
    hgap_Core := hthr.2
    hCore_x := D.hCore_x
    hT0_x := D.hT0_x
    hCore_T0 := hCore_T0
    hCore_S1 := hCore_S1
    hT0_S1 := hT0_S1
    hT0_S2 := hT0_S2
    hCore_axis := hCore_axis
    hT0_axis := hT0_axis }

theorem mkLabelSpec_hF_eq (D : RealConfigJointData) (P_star : ℝ) (hCore hT0 : P → ℝ)
    (hCore_compact : IsCompact D.Core) (hT0_compact : IsCompact D.T0)
    (hCore_cont : ContinuousOn hCore D.Core) (hT0_cont : ContinuousOn hT0 D.T0)
    (hCore_T0 : ∀ z ∈ D.Core, z ∈ D.T0 → hCore z = hT0 z)
    (hCore_S1 : ∀ w ∈ D.T0, simStep D.E D.k w ∈ D.Core →
      hCore (simStep D.E D.k w) = Lean13E.labelStep P_star D.k (hT0 w))
    (hT0_S1 : ∀ w ∈ D.T0, simStep D.E D.k w ∈ D.T0 →
      hT0 (simStep D.E D.k w) = Lean13E.labelStep P_star D.k (hT0 w))
    (hT0_S2 : ∀ w ∈ D.T0, simIter D.E D.k 2 w ∈ D.T0 →
      hT0 (simIter D.E D.k 2 w) = Lean13E.labelIter P_star D.k 2 (hT0 w))
    (hCore_axis : ∀ z ∈ D.Core, z 0 = 0 → hCore z = 0)
    (hT0_axis : ∀ w ∈ D.T0, w 0 = 0 → hT0 w = 0) :
    (mkLabelSpec D P_star hCore hT0 hCore_compact hT0_compact hCore_cont hT0_cont
      hCore_T0 hCore_S1 hT0_S1 hT0_S2 hCore_axis hT0_axis).hF =
      Lean13E.fullConfigLabel D.Core D.T0 D.E D.k P_star hCore hT0 :=
  rfl

theorem mkLabelSpec_KSet_eq (D : RealConfigJointData) (P_star : ℝ) (hCore hT0 : P → ℝ)
    (hCore_compact : IsCompact D.Core) (hT0_compact : IsCompact D.T0)
    (hCore_cont : ContinuousOn hCore D.Core) (hT0_cont : ContinuousOn hT0 D.T0)
    (hCore_T0 : ∀ z ∈ D.Core, z ∈ D.T0 → hCore z = hT0 z)
    (hCore_S1 : ∀ w ∈ D.T0, simStep D.E D.k w ∈ D.Core →
      hCore (simStep D.E D.k w) = Lean13E.labelStep P_star D.k (hT0 w))
    (hT0_S1 : ∀ w ∈ D.T0, simStep D.E D.k w ∈ D.T0 →
      hT0 (simStep D.E D.k w) = Lean13E.labelStep P_star D.k (hT0 w))
    (hT0_S2 : ∀ w ∈ D.T0, simIter D.E D.k 2 w ∈ D.T0 →
      hT0 (simIter D.E D.k 2 w) = Lean13E.labelIter P_star D.k 2 (hT0 w))
    (hCore_axis : ∀ z ∈ D.Core, z 0 = 0 → hCore z = 0)
    (hT0_axis : ∀ w ∈ D.T0, w 0 = 0 → hT0 w = 0) :
    (mkLabelSpec D P_star hCore hT0 hCore_compact hT0_compact hCore_cont hT0_cont
      hCore_T0 hCore_S1 hT0_S1 hT0_S2 hCore_axis hT0_axis).KSet = D.K :=
  rfl

/-! ## 第二部分：`fullConfigLabel` 到 `Integrated.lean` 四项标签参数的精确桥接 -/

/-- 由 `SelfSimLabelSpec` 导出 `Integrated.lean` 所需的 `hlabelsR`（右臂池自相似伸缩）。 -/
theorem hlabelsR_of_spec (D : RealConfigJointData) (P_star : ℝ) (hCore hT0 : P → ℝ)
    (hCore_compact : IsCompact D.Core) (hT0_compact : IsCompact D.T0)
    (hCore_cont : ContinuousOn hCore D.Core) (hT0_cont : ContinuousOn hT0 D.T0)
    (hCore_T0 : ∀ z ∈ D.Core, z ∈ D.T0 → hCore z = hT0 z)
    (hCore_S1 : ∀ w ∈ D.T0, simStep D.E D.k w ∈ D.Core →
      hCore (simStep D.E D.k w) = Lean13E.labelStep P_star D.k (hT0 w))
    (hT0_S1 : ∀ w ∈ D.T0, simStep D.E D.k w ∈ D.T0 →
      hT0 (simStep D.E D.k w) = Lean13E.labelStep P_star D.k (hT0 w))
    (hT0_S2 : ∀ w ∈ D.T0, simIter D.E D.k 2 w ∈ D.T0 →
      hT0 (simIter D.E D.k 2 w) = Lean13E.labelIter P_star D.k 2 (hT0 w))
    (hCore_axis : ∀ z ∈ D.Core, z 0 = 0 → hCore z = 0)
    (hT0_axis : ∀ w ∈ D.T0, w 0 = 0 → hT0 w = 0) :
    let h := Lean13E.fullConfigLabel D.Core D.T0 D.E D.k P_star hCore hT0
    ∀ x ∈ Lean13K.rightPool D, ∀ y ∈ Lean13K.rightPool D,
      |h (D.g.f y) - h (D.g.f x)| = D.k * |h y - h x| := by
  intro h x hx y hy
  let L := mkLabelSpec D P_star hCore hT0 hCore_compact hT0_compact hCore_cont hT0_cont
    hCore_T0 hCore_S1 hT0_S1 hT0_S2 hCore_axis hT0_axis
  have hx' : x ∈ (⋃ j : ℕ, simIter L.E L.k j '' L.T0) ∪ {L.E} := hx
  have hy' : y ∈ (⋃ j : ℕ, simIter L.E L.k j '' L.T0) ∪ {L.E} := hy
  have hfx : h (D.g.f x) = Lean13E.labelStep P_star D.k (h x) := by
    change L.hF ((realSim D.E D.k D.hk0).f x) = Lean13E.labelStep L.P_star L.k (L.hF x)
    rw [realSim_f]
    exact L.hF_self_similar hx'
  have hfy : h (D.g.f y) = Lean13E.labelStep P_star D.k (h y) := by
    change L.hF ((realSim D.E D.k D.hk0).f y) = Lean13E.labelStep L.P_star L.k (L.hF y)
    rw [realSim_f]
    exact L.hF_self_similar hy'
  rw [hfx, hfy]
  unfold Lean13E.labelStep
  rw [show P_star + D.k * (h y - P_star) - (P_star + D.k * (h x - P_star)) =
    D.k * (h y - h x) by ring, abs_mul, abs_of_pos D.hk0]

/-- 由 `SelfSimLabelSpec` 导出 `Integrated.lean` 所需的 `hmirror_h`（全域镜像差不变）。 -/
theorem hmirror_h_of_spec (D : RealConfigJointData) (P_star : ℝ) (hCore hT0 : P → ℝ)
    (hCore_compact : IsCompact D.Core) (hT0_compact : IsCompact D.T0)
    (hCore_cont : ContinuousOn hCore D.Core) (hT0_cont : ContinuousOn hT0 D.T0)
    (hCore_T0 : ∀ z ∈ D.Core, z ∈ D.T0 → hCore z = hT0 z)
    (hCore_S1 : ∀ w ∈ D.T0, simStep D.E D.k w ∈ D.Core →
      hCore (simStep D.E D.k w) = Lean13E.labelStep P_star D.k (hT0 w))
    (hT0_S1 : ∀ w ∈ D.T0, simStep D.E D.k w ∈ D.T0 →
      hT0 (simStep D.E D.k w) = Lean13E.labelStep P_star D.k (hT0 w))
    (hT0_S2 : ∀ w ∈ D.T0, simIter D.E D.k 2 w ∈ D.T0 →
      hT0 (simIter D.E D.k 2 w) = Lean13E.labelIter P_star D.k 2 (hT0 w))
    (hCore_axis : ∀ z ∈ D.Core, z 0 = 0 → hCore z = 0)
    (hT0_axis : ∀ w ∈ D.T0, w 0 = 0 → hT0 w = 0) :
    let h := Lean13E.fullConfigLabel D.Core D.T0 D.E D.k P_star hCore hT0
    ∀ x ∈ D.K, ∀ y ∈ D.K, |h (mirrorX y) - h (mirrorX x)| = |h y - h x| := by
  intro h x hx y hy
  let L := mkLabelSpec D P_star hCore hT0 hCore_compact hT0_compact hCore_cont hT0_cont
    hCore_T0 hCore_S1 hT0_S1 hT0_S2 hCore_axis hT0_axis
  have hx' : x ∈ L.KSet := hx
  have hy' : y ∈ L.KSet := hy
  change |L.hF (mirrorX y) - L.hF (mirrorX x)| = |L.hF y - L.hF x|
  rw [L.hF_antisymm hy', L.hF_antisymm hx', show -L.hF y - -L.hF x = -(L.hF y - L.hF x) by ring, abs_neg]

/-- 校准等式 `cal` 对 `fullConfigLabel` 的**精确充要条件**：
    `h D.E - h (mirrorX D.E) = U * dist (mirrorX D.E) D.E ↔ P_star = U * D.E 0`。 -/
theorem cal_iff_Pstar_eq (D : RealConfigJointData) (P_star U : ℝ) (hCore hT0 : P → ℝ)
    (hCore_compact : IsCompact D.Core) (hT0_compact : IsCompact D.T0)
    (hCore_cont : ContinuousOn hCore D.Core) (hT0_cont : ContinuousOn hT0 D.T0)
    (hCore_T0 : ∀ z ∈ D.Core, z ∈ D.T0 → hCore z = hT0 z)
    (hCore_S1 : ∀ w ∈ D.T0, simStep D.E D.k w ∈ D.Core →
      hCore (simStep D.E D.k w) = Lean13E.labelStep P_star D.k (hT0 w))
    (hT0_S1 : ∀ w ∈ D.T0, simStep D.E D.k w ∈ D.T0 →
      hT0 (simStep D.E D.k w) = Lean13E.labelStep P_star D.k (hT0 w))
    (hT0_S2 : ∀ w ∈ D.T0, simIter D.E D.k 2 w ∈ D.T0 →
      hT0 (simIter D.E D.k 2 w) = Lean13E.labelIter P_star D.k 2 (hT0 w))
    (hCore_axis : ∀ z ∈ D.Core, z 0 = 0 → hCore z = 0)
    (hT0_axis : ∀ w ∈ D.T0, w 0 = 0 → hT0 w = 0) :
    let h := Lean13E.fullConfigLabel D.Core D.T0 D.E D.k P_star hCore hT0
    h D.E - h (mirrorX D.E) = U * dist (mirrorX D.E) D.E ↔ P_star = U * D.E 0 := by
  intro h
  let L := mkLabelSpec D P_star hCore hT0 hCore_compact hT0_compact hCore_cont hT0_cont
    hCore_T0 hCore_S1 hT0_S1 hT0_S2 hCore_axis hT0_axis
  have hends : h D.E = P_star ∧ h (mirrorX D.E) = -P_star := L.hF_at_ends
  have hdist : dist (mirrorX D.E) D.E = 2 * D.E 0 :=
    Lean13E.dist_mirrorX_self (by linarith [D.hEx])
  rw [hends.1, hends.2, hdist]
  constructor <;> intro heq <;> linarith

/-- 四项总装参数适配器（显式接受 `hcal : P_star = U * D.E 0`）：
    一次性为 `h := fullConfigLabel D.Core D.T0 D.E D.k P_star hCore hT0` 交付
    `cont`、`cal`、`hlabelsR`、`hmirror_h`（外加奇对称律与两端点取值）。 -/
theorem fullConfigLabel_params_from_Pstar (D : RealConfigJointData) (P_star U : ℝ)
    (hCore hT0 : P → ℝ)
    (hCore_compact : IsCompact D.Core) (hT0_compact : IsCompact D.T0)
    (hCore_cont : ContinuousOn hCore D.Core) (hT0_cont : ContinuousOn hT0 D.T0)
    (hCore_T0 : ∀ z ∈ D.Core, z ∈ D.T0 → hCore z = hT0 z)
    (hCore_S1 : ∀ w ∈ D.T0, simStep D.E D.k w ∈ D.Core →
      hCore (simStep D.E D.k w) = Lean13E.labelStep P_star D.k (hT0 w))
    (hT0_S1 : ∀ w ∈ D.T0, simStep D.E D.k w ∈ D.T0 →
      hT0 (simStep D.E D.k w) = Lean13E.labelStep P_star D.k (hT0 w))
    (hT0_S2 : ∀ w ∈ D.T0, simIter D.E D.k 2 w ∈ D.T0 →
      hT0 (simIter D.E D.k 2 w) = Lean13E.labelIter P_star D.k 2 (hT0 w))
    (hCore_axis : ∀ z ∈ D.Core, z 0 = 0 → hCore z = 0)
    (hT0_axis : ∀ w ∈ D.T0, w 0 = 0 → hT0 w = 0)
    (hcal : P_star = U * D.E 0) :
    let h := Lean13E.fullConfigLabel D.Core D.T0 D.E D.k P_star hCore hT0
    ContinuousOn h D.K ∧
    (h D.E - h (mirrorX D.E) = U * dist (mirrorX D.E) D.E) ∧
    (∀ x ∈ Lean13K.rightPool D, ∀ y ∈ Lean13K.rightPool D,
      |h (D.g.f y) - h (D.g.f x)| = D.k * |h y - h x|) ∧
    (∀ x ∈ D.K, ∀ y ∈ D.K, |h (mirrorX y) - h (mirrorX x)| = |h y - h x|) ∧
    (∀ z ∈ D.K, h (mirrorX z) = -h z) ∧
    (h D.E = P_star ∧ h (mirrorX D.E) = -P_star) := by
  intro h
  let L := mkLabelSpec D P_star hCore hT0 hCore_compact hT0_compact hCore_cont hT0_cont
    hCore_T0 hCore_S1 hT0_S1 hT0_S2 hCore_axis hT0_axis
  refine ⟨L.hF_continuousOn, L.hF_endpoint_calibration hcal,
    hlabelsR_of_spec D P_star hCore hT0 hCore_compact hT0_compact hCore_cont hT0_cont
      hCore_T0 hCore_S1 hT0_S1 hT0_S2 hCore_axis hT0_axis,
    hmirror_h_of_spec D P_star hCore hT0 hCore_compact hT0_compact hCore_cont hT0_cont
      hCore_T0 hCore_S1 hT0_S1 hT0_S2 hCore_axis hT0_axis,
    fun z hz => L.hF_antisymm hz,
    L.hF_at_ends⟩

/-- 四项总装参数适配器（**零校准假设**，经 `Lean13E.exact_calibration_of_stripODE` 导出 `P_star = U * D.E 0`）：
    直接交付 `Integrated.lean` 所需的 `cont`、`cal`、`hlabelsR`、`hmirror_h`。 -/
theorem fullConfigLabel_params_from_stripODE (D : RealConfigJointData) (S : StripData)
    {U G D_ang α H : ℝ} {hCore hT0 : P → ℝ}
    (hlo : S.lo < -D.X) (hhi : G < S.hi)
    (hcosX : Real.cos D.X = D.X)
    (hXH : -D.X ≤ H) (hHG : H ≤ G) (hH : H = -G - D_ang + α)
    (hswitch : α + Real.sin α = D_ang - Real.sin D_ang)
    (hsinD : 0 < Real.sin D_ang) (hsinα : 0 < Real.sin α)
    (hr0 : S.r (-D.X) = D.X / S.x (-D.X))
    (hO0 : S.O (-D.X) = (Real.cos (Real.pi / 2 - D.X) - S.r (-D.X) * S.c (-D.X)) • eVec (-D.X))
    (hinit_K0 : odeK0 U (-D.X) (S.x (-D.X)) = U * Real.sin D.X - 1)
    (hode : ∀ g ∈ Icc (-D.X) G, odeDen U g (S.x g) * S.x' g = odeNum U g (S.x g))
    (hswitchM : Lean13E.switchM U G D_ang α H (S.x G) (S.x H) = 0)
    (hk_eq : D.k = glueScale (switchRadius (S.r G) (S.x G) D_ang) α (S.r H) (S.x H))
    (hE_eq : D.E = glueFixedPoint (S.rail 1 G) (S.rail (-1) H) D.k)
    (hCore_compact : IsCompact D.Core) (hT0_compact : IsCompact D.T0)
    (hCore_cont : ContinuousOn hCore D.Core) (hT0_cont : ContinuousOn hT0 D.T0)
    (hCore_T0 : ∀ z ∈ D.Core, z ∈ D.T0 → hCore z = hT0 z)
    (hCore_S1 : ∀ w ∈ D.T0, simStep D.E D.k w ∈ D.Core →
      hCore (simStep D.E D.k w) =
        glueLabel (labelTop D.X (S.arcLen 1 (-D.X)) G) (labelBot (S.arcLen (-1) (-D.X)) H) D.k (hT0 w))
    (hT0_S1 : ∀ w ∈ D.T0, simStep D.E D.k w ∈ D.T0 →
      hT0 (simStep D.E D.k w) =
        glueLabel (labelTop D.X (S.arcLen 1 (-D.X)) G) (labelBot (S.arcLen (-1) (-D.X)) H) D.k (hT0 w))
    (hT0_S2 : ∀ w ∈ D.T0, simIter D.E D.k 2 w ∈ D.T0 →
      hT0 (simIter D.E D.k 2 w) =
        (glueLabel (labelTop D.X (S.arcLen 1 (-D.X)) G) (labelBot (S.arcLen (-1) (-D.X)) H) D.k)^[2] (hT0 w))
    (hCore_axis : ∀ z ∈ D.Core, z 0 = 0 → hCore z = 0)
    (hT0_axis : ∀ w ∈ D.T0, w 0 = 0 → hT0 w = 0) :
    let u := S.arcLen 1 (-D.X)
    let v := S.arcLen (-1) (-D.X)
    let P_star := glueFixedLabel (labelTop D.X u G) (labelBot v H) D.k
    let h := Lean13E.fullConfigLabel D.Core D.T0 D.E D.k P_star hCore hT0
    P_star = U * D.E 0 ∧
    ContinuousOn h D.K ∧
    (h D.E - h (mirrorX D.E) = U * dist (mirrorX D.E) D.E) ∧
    (∀ x ∈ Lean13K.rightPool D, ∀ y ∈ Lean13K.rightPool D,
      |h (D.g.f y) - h (D.g.f x)| = D.k * |h y - h x|) ∧
    (∀ x ∈ D.K, ∀ y ∈ D.K, |h (mirrorX y) - h (mirrorX x)| = |h y - h x|) ∧
    (∀ z ∈ D.K, h (mirrorX z) = -h z) := by
  intro u v P_star h
  have hk1_glue : glueScale (switchRadius (S.r G) (S.x G) D_ang) α (S.r H) (S.x H) < 1 := by
    rw [← hk_eq]; exact D.hk1
  have hcal_all := Lean13E.exact_calibration_of_stripODE S hlo hhi hcosX hXH hHG hH hswitch hsinD hsinα
    hr0 hO0 hinit_K0 hode hswitchM hk1_glue
  have hP_cal : P_star = U * D.E 0 := by
    have hP_eq : glueFixedLabel (labelTop D.X u G) (labelBot v H)
        (glueScale (switchRadius (S.r G) (S.x G) D_ang) α (S.r H) (S.x H)) = P_star := by
      dsimp [P_star]; rw [hk_eq]
    have hE_eq' : glueFixedPoint (S.rail 1 G) (S.rail (-1) H)
        (glueScale (switchRadius (S.r G) (S.x G) D_ang) α (S.r H) (S.x H)) = D.E := by
      rw [hE_eq, hk_eq]
    have h1 := hcal_all.2.2.1
    dsimp only at h1
    rw [hP_eq, hE_eq'] at h1
    exact h1
  have hk_ne1 : D.k ≠ 1 := D.hk1.ne
  have hCore_S1' : ∀ w ∈ D.T0, simStep D.E D.k w ∈ D.Core →
      hCore (simStep D.E D.k w) = Lean13E.labelStep P_star D.k (hT0 w) := fun w hw hm => by
    rw [Lean13E.labelStep_eq_glueLabel hk_ne1]; exact hCore_S1 w hw hm
  have hT0_S1' : ∀ w ∈ D.T0, simStep D.E D.k w ∈ D.T0 →
      hT0 (simStep D.E D.k w) = Lean13E.labelStep P_star D.k (hT0 w) := fun w hw hm => by
    rw [Lean13E.labelStep_eq_glueLabel hk_ne1]; exact hT0_S1 w hw hm
  have hT0_S2' : ∀ w ∈ D.T0, simIter D.E D.k 2 w ∈ D.T0 →
      hT0 (simIter D.E D.k 2 w) = Lean13E.labelIter P_star D.k 2 (hT0 w) := fun w hw hm => by
    rw [Lean13E.labelIter_eq_glueLabel_iterate hk_ne1 2]; exact hT0_S2 w hw hm
  have hp := fullConfigLabel_params_from_Pstar D P_star U hCore hT0 hCore_compact hT0_compact
    hCore_cont hT0_cont hCore_T0 hCore_S1' hT0_S1' hT0_S2' hCore_axis hT0_axis hP_cal
  exact ⟨hP_cal, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩

/-- 辅助引理：若模板 `D.T0` 严格位于右开半平面 `0 < w 0`，则 `hT0_axis` 自动成立。 -/
theorem hT0_axis_of_pos_x {D : RealConfigJointData} {hT0 : P → ℝ}
    (hpos : ∀ w ∈ D.T0, 0 < w 0) :
    ∀ w ∈ D.T0, w 0 = 0 → hT0 w = 0 :=
  fun w hw hw0 => False.elim ((hpos w hw).ne' hw0)

/-! ## 第三部分：对接 `Integrated.lean`（经 `MeshBridge.DT.realize_samples` 消除 `R`、`h`、`hlabelsR`、`hmirror_h`、`cont`、`cal`） -/

/-- **真实下界总装定理 A（显式给定 `P_star = U * D.E 0`）**：
    调用 `Integrated.lean` 的 `Lean13K.lower_without_initial_mesh`（内部由 `MeshBridge.DT.realize_samples`
    消除 `R`），将标签函数固定为 `h := Lean13E.fullConfigLabel D.Core D.T0 D.E D.k P_star hCore hT0`，
    从而同时消去 `R, h, hlabelsR, hmirror_h, cont, cal`。 -/
theorem lower_from_fullConfigLabel_with_Pstar
    (D : RealConfigJointData)
    (hCore_compact : IsCompact D.Core) (hT0_compact : IsCompact D.T0)
    (A_core : SiteApprox D.Core) (A_T0 : SiteApprox D.T0)
    (depth : ℕ → ℕ) (hdepth_mono : Monotone depth) (hdepth_lim : Tendsto depth atTop atTop)
    (subdiv : ℕ → ℕ → ℕ) (hsub_mono : ∀ j, Monotone (fun n => subdiv n j))
    (minSub : ℕ → ℕ) (hminSub_lim : Tendsto minSub atTop atTop)
    (hminSub_le : ∀ n, ∀ j < depth n, minSub n ≤ subdiv n j)
    (hT0_err_anti : Antitone A_T0.err)
    (d_c : ℕ → ℕ) (hdc_lim : Tendsto d_c atTop atTop)
    (hsub_lim : ∀ j, Tendsto (fun n => subdiv n j) atTop atTop)
    -- 单层采样与有限接触角点条件
    (hCore_sub : ∀ n,
      arcFinset D.F_c (Real.pi / 2 - 2 * D.X) (Real.pi / 2 + 2 * D.X) (3 * Real.pi / 2) (d_c n) ⊆
        A_core.sites n ∪ (A_core.sites n).image mirrorX)
    (hCore_onB : ∀ n, ∀ z ∈ A_core.sites n,
      z ∈ insert zCorner (cArc D.X '' Icc 0 1) →
      z ∈ arcFinset D.F_c (Real.pi / 2 - 2 * D.X) (Real.pi / 2 + 2 * D.X) (3 * Real.pi / 2) (d_c n))
    (hT0_sub : ∀ m, arcFinset D.F₀ D.l₀ D.r₀ D.apex₀ m ⊆ A_T0.sites m)
    (hT0_onB : ∀ m, ∀ z ∈ A_T0.sites m, z ∈ arcTarget D.F₀ D.l₀ D.r₀ D.apex₀ →
      z ∈ arcFinset D.F₀ D.l₀ D.r₀ D.apex₀ m)
    (h0_Core_corners : ∀ z ∈ D.Core, dist D.F₀.center z = D.F₀.r →
      z ∈ arcCorners D.F₀ D.l₀ D.r₀ D.apex₀)
    (h1_Core_corners : ∀ z ∈ D.Core, dist (simIter D.E D.k 1 D.F₀.center) z = D.k ^ 1 * D.F₀.r →
      z ∈ simIter D.E D.k 1 '' arcCorners D.F₀ D.l₀ D.r₀ D.apex₀)
    (h1_T0_corners : ∀ z ∈ D.T0, dist (simIter D.E D.k 1 D.F₀.center) z = D.k ^ 1 * D.F₀.r →
      z ∈ simIter D.E D.k 1 '' arcCorners D.F₀ D.l₀ D.r₀ D.apex₀)
    (h2_T0_corners : ∀ z ∈ D.T0, dist (simIter D.E D.k 2 D.F₀.center) z = D.k ^ 2 * D.F₀.r →
      z ∈ simIter D.E D.k 2 '' arcCorners D.F₀ D.l₀ D.r₀ D.apex₀)
    -- `Center` 与 `LocalWalls` 最小剩余几何前提
    (hguards_core : ∀ n, Axial D.Core (Zheight n))
    (hE1_lo : -0.42 ≤ D.E 1) (hE1_hi : D.E 1 ≤ 0.25)
    (hCore_wing : ∀ p ∈ D.Core, p 0 ≠ 0 → -1.18 < p 1 ∧ p 1 < 1 ∧ -1 - p 1 < p 0)
    (wallsCert : Lean13K.ReducedLocalWallsCert D)
    -- `fullConfigLabel` 有限片段前提（无 `R`、无 `h`、无 `hlabelsR`、无 `hmirror_h`、无 `cont`、无 `cal`）
    {U P_star : ℝ} (hu : 1 ≤ U) (hcal : P_star = U * D.E 0)
    (hCore hT0 : P → ℝ)
    (hCore_cont : ContinuousOn hCore D.Core) (hT0_cont : ContinuousOn hT0 D.T0)
    (hCore_T0 : ∀ z ∈ D.Core, z ∈ D.T0 → hCore z = hT0 z)
    (hCore_S1 : ∀ w ∈ D.T0, simStep D.E D.k w ∈ D.Core →
      hCore (simStep D.E D.k w) = Lean13E.labelStep P_star D.k (hT0 w))
    (hT0_S1 : ∀ w ∈ D.T0, simStep D.E D.k w ∈ D.T0 →
      hT0 (simStep D.E D.k w) = Lean13E.labelStep P_star D.k (hT0 w))
    (hT0_S2 : ∀ w ∈ D.T0, simIter D.E D.k 2 w ∈ D.T0 →
      hT0 (simIter D.E D.k 2 w) = Lean13E.labelIter P_star D.k 2 (hT0 w))
    (hCore_axis : ∀ z ∈ D.Core, z 0 = 0 → hCore z = 0)
    (hT0_axis : ∀ w ∈ D.T0, w 0 = 0 → hT0 w = 0)
    -- 正则性与右臂 `00`/`01` 相邻检查（直接作用于 `fullConfigLabel`）
    {A : Set P} (exc : IsCompact A) (count : A.Countable) (incl : A ⊆ D.K)
    (h00 : Check D.K (Lean13K.rightTag D)
      (Lean13E.fullConfigLabel D.Core D.T0 D.E D.k P_star hCore hT0)
      (shell (right D.K) D.E D.m D.k) 0 0)
    (h01 : Check D.K (Lean13K.rightTag D)
      (Lean13E.fullConfigLabel D.Core D.T0 D.E D.k P_star hCore hT0)
      (shell (right D.K) D.E D.m D.k) 0 1)
    (h00_pool : CoverageLedger.CellOK (Lean13K.rightPool D) (Lean13K.rightTag D)
      (Lean13E.fullConfigLabel D.Core D.T0 D.E D.k P_star hCore hT0)
      (shell (right D.K) D.E D.m D.k 0 ∩ Lean13K.rightPool D)
      (shell (right D.K) D.E D.m D.k 0 ∩ Lean13K.rightPool D))
    (h01_pool : CoverageLedger.CellOK (Lean13K.rightPool D) (Lean13K.rightTag D)
      (Lean13E.fullConfigLabel D.Core D.T0 D.E D.k P_star hCore hT0)
      (shell (right D.K) D.E D.m D.k 0 ∩ Lean13K.rightPool D)
      (shell (right D.K) D.E D.m D.k 1))
    (reg : Regular D.K A (Lean13E.fullConfigLabel D.Core D.T0 D.E D.k P_star hCore hT0)) :
    Witnesses U ∧ (∀ u : ℝ, Universal u → U ≤ u) := by
  obtain ⟨hcont, hcal_eq, hlabelsR, hmirror_h, _, _⟩ :=
    fullConfigLabel_params_from_Pstar D P_star U hCore hT0 hCore_compact hT0_compact
      hCore_cont hT0_cont hCore_T0 hCore_S1 hT0_S1 hT0_S2 hCore_axis hT0_axis hcal
  exact Lean13K.lower_without_initial_mesh D hCore_compact hT0_compact A_core A_T0
    depth hdepth_mono hdepth_lim subdiv hsub_mono minSub hminSub_lim hminSub_le hT0_err_anti
    d_c hdc_lim hsub_lim hCore_sub hCore_onB hT0_sub hT0_onB
    h0_Core_corners h1_Core_corners h1_T0_corners h2_T0_corners
    hguards_core hE1_lo hE1_hi hCore_wing wallsCert
    hu exc count incl (Lean13E.fullConfigLabel D.Core D.T0 D.E D.k P_star hCore hT0)
    hcont hcal_eq hlabelsR hmirror_h h00 h01 h00_pool h01_pool reg

/-- **真实下界主定理 B（零校准假设、零初始网格 `R` 假设、直接对接 `fullConfigLabel` 与 `Integrated.lean`）**：
    同时联合 `Lean13E.exact_calibration_of_stripODE`、`Lean13E.fullConfigLabel` 与
    `Lean13K.lower_without_initial_mesh`（内部由 `MeshBridge.DT.realize_samples` 消除 `R`），
    彻底消去总装参数 `R, h, hlabelsR, hmirror_h, cont, cal, P_star, hP_cal`，
    严格保留所有明确有限前提（ODE 条件、有限片段重合/连续/虚轴归零、单层采样、
    `Center`/`ReducedLocalWallsCert` 剩余条件、`hu : 1 ≤ U`、`h00/h01/h00_pool/h01_pool` 与 `reg`）。
    **不假设上界 `Core U`**，结论严格为下界 `Witnesses U ∧ (∀ u, Universal u → U ≤ u)`。 -/
theorem lower_from_fullConfigLabel_and_stripODE
    (D : RealConfigJointData) (S : StripData)
    {U G D_ang α H : ℝ} (hu : 1 ≤ U)
    -- 1. 有限条带 ODE 与初值/换向零接触前提（零校准假设！）
    (hlo : S.lo < -D.X) (hhi : G < S.hi)
    (hcosX : Real.cos D.X = D.X)
    (hXH : -D.X ≤ H) (hHG : H ≤ G) (hH : H = -G - D_ang + α)
    (hswitch : α + Real.sin α = D_ang - Real.sin D_ang)
    (hsinD : 0 < Real.sin D_ang) (hsinα : 0 < Real.sin α)
    (hr0 : S.r (-D.X) = D.X / S.x (-D.X))
    (hO0 : S.O (-D.X) = (Real.cos (Real.pi / 2 - D.X) - S.r (-D.X) * S.c (-D.X)) • eVec (-D.X))
    (hinit_K0 : odeK0 U (-D.X) (S.x (-D.X)) = U * Real.sin D.X - 1)
    (hode : ∀ g ∈ Icc (-D.X) G, odeDen U g (S.x g) * S.x' g = odeNum U g (S.x g))
    (hswitchM : Lean13E.switchM U G D_ang α H (S.x G) (S.x H) = 0)
    (hk_eq : D.k = glueScale (switchRadius (S.r G) (S.x G) D_ang) α (S.r H) (S.x H))
    (hE_eq : D.E = glueFixedPoint (S.rail 1 G) (S.rail (-1) H) D.k)
    -- 2. 单层紧性、采样与有限接触角点条件
    (hCore_compact : IsCompact D.Core) (hT0_compact : IsCompact D.T0)
    (A_core : SiteApprox D.Core) (A_T0 : SiteApprox D.T0)
    (depth : ℕ → ℕ) (hdepth_mono : Monotone depth) (hdepth_lim : Tendsto depth atTop atTop)
    (subdiv : ℕ → ℕ → ℕ) (hsub_mono : ∀ j, Monotone (fun n => subdiv n j))
    (minSub : ℕ → ℕ) (hminSub_lim : Tendsto minSub atTop atTop)
    (hminSub_le : ∀ n, ∀ j < depth n, minSub n ≤ subdiv n j)
    (hT0_err_anti : Antitone A_T0.err)
    (d_c : ℕ → ℕ) (hdc_lim : Tendsto d_c atTop atTop)
    (hsub_lim : ∀ j, Tendsto (fun n => subdiv n j) atTop atTop)
    (hCore_sub : ∀ n,
      arcFinset D.F_c (Real.pi / 2 - 2 * D.X) (Real.pi / 2 + 2 * D.X) (3 * Real.pi / 2) (d_c n) ⊆
        A_core.sites n ∪ (A_core.sites n).image mirrorX)
    (hCore_onB : ∀ n, ∀ z ∈ A_core.sites n,
      z ∈ insert zCorner (cArc D.X '' Icc 0 1) →
      z ∈ arcFinset D.F_c (Real.pi / 2 - 2 * D.X) (Real.pi / 2 + 2 * D.X) (3 * Real.pi / 2) (d_c n))
    (hT0_sub : ∀ m, arcFinset D.F₀ D.l₀ D.r₀ D.apex₀ m ⊆ A_T0.sites m)
    (hT0_onB : ∀ m, ∀ z ∈ A_T0.sites m, z ∈ arcTarget D.F₀ D.l₀ D.r₀ D.apex₀ →
      z ∈ arcFinset D.F₀ D.l₀ D.r₀ D.apex₀ m)
    (h0_Core_corners : ∀ z ∈ D.Core, dist D.F₀.center z = D.F₀.r →
      z ∈ arcCorners D.F₀ D.l₀ D.r₀ D.apex₀)
    (h1_Core_corners : ∀ z ∈ D.Core, dist (simIter D.E D.k 1 D.F₀.center) z = D.k ^ 1 * D.F₀.r →
      z ∈ simIter D.E D.k 1 '' arcCorners D.F₀ D.l₀ D.r₀ D.apex₀)
    (h1_T0_corners : ∀ z ∈ D.T0, dist (simIter D.E D.k 1 D.F₀.center) z = D.k ^ 1 * D.F₀.r →
      z ∈ simIter D.E D.k 1 '' arcCorners D.F₀ D.l₀ D.r₀ D.apex₀)
    (h2_T0_corners : ∀ z ∈ D.T0, dist (simIter D.E D.k 2 D.F₀.center) z = D.k ^ 2 * D.F₀.r →
      z ∈ simIter D.E D.k 2 '' arcCorners D.F₀ D.l₀ D.r₀ D.apex₀)
    -- 3. `Center` 与 `LocalWalls` 最小剩余几何前提
    (hguards_core : ∀ n, Axial D.Core (Zheight n))
    (hE1_lo : -0.42 ≤ D.E 1) (hE1_hi : D.E 1 ≤ 0.25)
    (hCore_wing : ∀ p ∈ D.Core, p 0 ≠ 0 → -1.18 < p 1 ∧ p 1 < 1 ∧ -1 - p 1 < p 0)
    (wallsCert : Lean13K.ReducedLocalWallsCert D)
    -- 4. 有限片段标签连续性、有限重合与虚轴归零条件
    (hCore hT0 : P → ℝ)
    (hCore_cont : ContinuousOn hCore D.Core) (hT0_cont : ContinuousOn hT0 D.T0)
    (hCore_T0 : ∀ z ∈ D.Core, z ∈ D.T0 → hCore z = hT0 z)
    (hCore_S1 : ∀ w ∈ D.T0, simStep D.E D.k w ∈ D.Core →
      hCore (simStep D.E D.k w) =
        glueLabel (labelTop D.X (S.arcLen 1 (-D.X)) G) (labelBot (S.arcLen (-1) (-D.X)) H) D.k (hT0 w))
    (hT0_S1 : ∀ w ∈ D.T0, simStep D.E D.k w ∈ D.T0 →
      hT0 (simStep D.E D.k w) =
        glueLabel (labelTop D.X (S.arcLen 1 (-D.X)) G) (labelBot (S.arcLen (-1) (-D.X)) H) D.k (hT0 w))
    (hT0_S2 : ∀ w ∈ D.T0, simIter D.E D.k 2 w ∈ D.T0 →
      hT0 (simIter D.E D.k 2 w) =
        (glueLabel (labelTop D.X (S.arcLen 1 (-D.X)) G) (labelBot (S.arcLen (-1) (-D.X)) H) D.k)^[2] (hT0 w))
    (hCore_axis : ∀ z ∈ D.Core, z 0 = 0 → hCore z = 0)
    (hT0_axis : ∀ w ∈ D.T0, w 0 = 0 → hT0 w = 0)
    -- 5. 正则性与右臂 `00`/`01` 相邻检查（直接绑定到 `fullConfigLabel`）
    {A : Set P} (exc : IsCompact A) (count : A.Countable) (incl : A ⊆ D.K)
    (h00 : Check D.K (Lean13K.rightTag D)
      (Lean13E.fullConfigLabel D.Core D.T0 D.E D.k
        (glueFixedLabel (labelTop D.X (S.arcLen 1 (-D.X)) G) (labelBot (S.arcLen (-1) (-D.X)) H) D.k)
        hCore hT0)
      (shell (right D.K) D.E D.m D.k) 0 0)
    (h01 : Check D.K (Lean13K.rightTag D)
      (Lean13E.fullConfigLabel D.Core D.T0 D.E D.k
        (glueFixedLabel (labelTop D.X (S.arcLen 1 (-D.X)) G) (labelBot (S.arcLen (-1) (-D.X)) H) D.k)
        hCore hT0)
      (shell (right D.K) D.E D.m D.k) 0 1)
    (h00_pool : CoverageLedger.CellOK (Lean13K.rightPool D) (Lean13K.rightTag D)
      (Lean13E.fullConfigLabel D.Core D.T0 D.E D.k
        (glueFixedLabel (labelTop D.X (S.arcLen 1 (-D.X)) G) (labelBot (S.arcLen (-1) (-D.X)) H) D.k)
        hCore hT0)
      (shell (right D.K) D.E D.m D.k 0 ∩ Lean13K.rightPool D)
      (shell (right D.K) D.E D.m D.k 0 ∩ Lean13K.rightPool D))
    (h01_pool : CoverageLedger.CellOK (Lean13K.rightPool D) (Lean13K.rightTag D)
      (Lean13E.fullConfigLabel D.Core D.T0 D.E D.k
        (glueFixedLabel (labelTop D.X (S.arcLen 1 (-D.X)) G) (labelBot (S.arcLen (-1) (-D.X)) H) D.k)
        hCore hT0)
      (shell (right D.K) D.E D.m D.k 0 ∩ Lean13K.rightPool D)
      (shell (right D.K) D.E D.m D.k 1))
    (reg : Regular D.K A
      (Lean13E.fullConfigLabel D.Core D.T0 D.E D.k
        (glueFixedLabel (labelTop D.X (S.arcLen 1 (-D.X)) G) (labelBot (S.arcLen (-1) (-D.X)) H) D.k)
        hCore hT0)) :
    Witnesses U ∧ (∀ u : ℝ, Universal u → U ≤ u) := by
  obtain ⟨_, hcont, hcal_eq, hlabelsR, hmirror_h, _⟩ :=
    fullConfigLabel_params_from_stripODE D S hlo hhi hcosX hXH hHG hH hswitch hsinD hsinα
      hr0 hO0 hinit_K0 hode hswitchM hk_eq hE_eq hCore_compact hT0_compact
      hCore_cont hT0_cont hCore_T0 hCore_S1 hT0_S1 hT0_S2 hCore_axis hT0_axis
  exact Lean13K.lower_without_initial_mesh D hCore_compact hT0_compact A_core A_T0
    depth hdepth_mono hdepth_lim subdiv hsub_mono minSub hminSub_lim hminSub_le hT0_err_anti
    d_c hdc_lim hsub_lim hCore_sub hCore_onB hT0_sub hT0_onB
    h0_Core_corners h1_Core_corners h1_T0_corners h2_T0_corners
    hguards_core hE1_lo hE1_hi hCore_wing wallsCert
    hu exc count incl _ hcont hcal_eq hlabelsR hmirror_h h00 h01 h00_pool h01_pool reg

/-- **真实下界定理 C（直接接受右臂完整 `Adjacent` 而不拆分 `00`/`01` 池切片）**：
    显式调用 `MeshBridge` 的 `DT.realize_samples` 消除 `R`，同时经
    `fullConfigLabel_params_from_stripODE` 消除 `h, hlabelsR, hmirror_h, cont, cal, P_star, hP_cal`。 -/
theorem lower_from_fullConfigLabel_and_stripODE_right_adjacent
    (D : RealConfigJointData) (S : StripData)
    {U G D_ang α H : ℝ} (hu : 1 ≤ U)
    (hlo : S.lo < -D.X) (hhi : G < S.hi)
    (hcosX : Real.cos D.X = D.X)
    (hXH : -D.X ≤ H) (hHG : H ≤ G) (hH : H = -G - D_ang + α)
    (hswitch : α + Real.sin α = D_ang - Real.sin D_ang)
    (hsinD : 0 < Real.sin D_ang) (hsinα : 0 < Real.sin α)
    (hr0 : S.r (-D.X) = D.X / S.x (-D.X))
    (hO0 : S.O (-D.X) = (Real.cos (Real.pi / 2 - D.X) - S.r (-D.X) * S.c (-D.X)) • eVec (-D.X))
    (hinit_K0 : odeK0 U (-D.X) (S.x (-D.X)) = U * Real.sin D.X - 1)
    (hode : ∀ g ∈ Icc (-D.X) G, odeDen U g (S.x g) * S.x' g = odeNum U g (S.x g))
    (hswitchM : Lean13E.switchM U G D_ang α H (S.x G) (S.x H) = 0)
    (hk_eq : D.k = glueScale (switchRadius (S.r G) (S.x G) D_ang) α (S.r H) (S.x H))
    (hE_eq : D.E = glueFixedPoint (S.rail 1 G) (S.rail (-1) H) D.k)
    (hCore_compact : IsCompact D.Core) (hT0_compact : IsCompact D.T0)
    (A_core : SiteApprox D.Core) (A_T0 : SiteApprox D.T0)
    (depth : ℕ → ℕ) (hdepth_mono : Monotone depth) (hdepth_lim : Tendsto depth atTop atTop)
    (subdiv : ℕ → ℕ → ℕ) (hsub_mono : ∀ j, Monotone (fun n => subdiv n j))
    (minSub : ℕ → ℕ) (hminSub_lim : Tendsto minSub atTop atTop)
    (hminSub_le : ∀ n, ∀ j < depth n, minSub n ≤ subdiv n j)
    (hT0_err_anti : Antitone A_T0.err)
    (d_c : ℕ → ℕ) (hdc_lim : Tendsto d_c atTop atTop)
    (hsub_lim : ∀ j, Tendsto (fun n => subdiv n j) atTop atTop)
    (hCore_sub : ∀ n,
      arcFinset D.F_c (Real.pi / 2 - 2 * D.X) (Real.pi / 2 + 2 * D.X) (3 * Real.pi / 2) (d_c n) ⊆
        A_core.sites n ∪ (A_core.sites n).image mirrorX)
    (hCore_onB : ∀ n, ∀ z ∈ A_core.sites n,
      z ∈ insert zCorner (cArc D.X '' Icc 0 1) →
      z ∈ arcFinset D.F_c (Real.pi / 2 - 2 * D.X) (Real.pi / 2 + 2 * D.X) (3 * Real.pi / 2) (d_c n))
    (hT0_sub : ∀ m, arcFinset D.F₀ D.l₀ D.r₀ D.apex₀ m ⊆ A_T0.sites m)
    (hT0_onB : ∀ m, ∀ z ∈ A_T0.sites m, z ∈ arcTarget D.F₀ D.l₀ D.r₀ D.apex₀ →
      z ∈ arcFinset D.F₀ D.l₀ D.r₀ D.apex₀ m)
    (h0_Core_corners : ∀ z ∈ D.Core, dist D.F₀.center z = D.F₀.r →
      z ∈ arcCorners D.F₀ D.l₀ D.r₀ D.apex₀)
    (h1_Core_corners : ∀ z ∈ D.Core, dist (simIter D.E D.k 1 D.F₀.center) z = D.k ^ 1 * D.F₀.r →
      z ∈ simIter D.E D.k 1 '' arcCorners D.F₀ D.l₀ D.r₀ D.apex₀)
    (h1_T0_corners : ∀ z ∈ D.T0, dist (simIter D.E D.k 1 D.F₀.center) z = D.k ^ 1 * D.F₀.r →
      z ∈ simIter D.E D.k 1 '' arcCorners D.F₀ D.l₀ D.r₀ D.apex₀)
    (h2_T0_corners : ∀ z ∈ D.T0, dist (simIter D.E D.k 2 D.F₀.center) z = D.k ^ 2 * D.F₀.r →
      z ∈ simIter D.E D.k 2 '' arcCorners D.F₀ D.l₀ D.r₀ D.apex₀)
    (hguards_core : ∀ n, Axial D.Core (Zheight n))
    (hE1_lo : -0.42 ≤ D.E 1) (hE1_hi : D.E 1 ≤ 0.25)
    (hCore_wing : ∀ p ∈ D.Core, p 0 ≠ 0 → -1.18 < p 1 ∧ p 1 < 1 ∧ -1 - p 1 < p 0)
    (wallsCert : Lean13K.ReducedLocalWallsCert D)
    (hCore hT0 : P → ℝ)
    (hCore_cont : ContinuousOn hCore D.Core) (hT0_cont : ContinuousOn hT0 D.T0)
    (hCore_T0 : ∀ z ∈ D.Core, z ∈ D.T0 → hCore z = hT0 z)
    (hCore_S1 : ∀ w ∈ D.T0, simStep D.E D.k w ∈ D.Core →
      hCore (simStep D.E D.k w) =
        glueLabel (labelTop D.X (S.arcLen 1 (-D.X)) G) (labelBot (S.arcLen (-1) (-D.X)) H) D.k (hT0 w))
    (hT0_S1 : ∀ w ∈ D.T0, simStep D.E D.k w ∈ D.T0 →
      hT0 (simStep D.E D.k w) =
        glueLabel (labelTop D.X (S.arcLen 1 (-D.X)) G) (labelBot (S.arcLen (-1) (-D.X)) H) D.k (hT0 w))
    (hT0_S2 : ∀ w ∈ D.T0, simIter D.E D.k 2 w ∈ D.T0 →
      hT0 (simIter D.E D.k 2 w) =
        (glueLabel (labelTop D.X (S.arcLen 1 (-D.X)) G) (labelBot (S.arcLen (-1) (-D.X)) H) D.k)^[2] (hT0 w))
    (hCore_axis : ∀ z ∈ D.Core, z 0 = 0 → hCore z = 0)
    (hT0_axis : ∀ w ∈ D.T0, w 0 = 0 → hT0 w = 0)
    {A : Set P} (exc : IsCompact A) (count : A.Countable) (incl : A ⊆ D.K)
    (hadjR_front : ∀ d : ℕ, d ≤ 1 →
      Check D.K (Lean13K.rightTag D)
        (Lean13E.fullConfigLabel D.Core D.T0 D.E D.k
          (glueFixedLabel (labelTop D.X (S.arcLen 1 (-D.X)) G) (labelBot (S.arcLen (-1) (-D.X)) H) D.k)
          hCore hT0)
        (shell (right D.K) D.E D.m D.k) 0 d)
    (hadjR_body : ∀ d : ℕ, d ≤ 1 →
      Check (Lean13K.rightPool D) (Lean13K.rightTag D)
        (Lean13E.fullConfigLabel D.Core D.T0 D.E D.k
          (glueFixedLabel (labelTop D.X (S.arcLen 1 (-D.X)) G) (labelBot (S.arcLen (-1) (-D.X)) H) D.k)
          hCore hT0)
        (shell (right D.K) D.E D.m D.k) 1 (1 + d))
    (reg : Regular D.K A
      (Lean13E.fullConfigLabel D.Core D.T0 D.E D.k
        (glueFixedLabel (labelTop D.X (S.arcLen 1 (-D.X)) G) (labelBot (S.arcLen (-1) (-D.X)) H) D.k)
        hCore hT0)) :
    Witnesses U ∧ (∀ u : ℝ, Universal u → U ≤ u) := by
  obtain ⟨R⟩ := DT.realize_samples (K := D.K)
    (fullConfigSiteApprox A_core A_T0 D.E D.hk0 D.hk1 D.hT0_max
      depth hdepth_mono hdepth_lim subdiv hsub_mono minSub hminSub_lim hminSub_le hT0_err_anti)
  obtain ⟨_, hcont, hcal_eq, hlabelsR, hmirror_h, _⟩ :=
    fullConfigLabel_params_from_stripODE D S hlo hhi hcosX hXH hHG hH hswitch hsinD hsinα
      hr0 hO0 hinit_K0 hode hswitchM hk_eq hE_eq hCore_compact hT0_compact
      hCore_cont hT0_cont hCore_T0 hCore_S1 hT0_S1 hT0_S2 hCore_axis hT0_axis
  exact Lean13K.joint_lower_bound_from_right_adjacent D hCore_compact hT0_compact A_core A_T0
    depth hdepth_mono hdepth_lim subdiv hsub_mono minSub hminSub_lim hminSub_le hT0_err_anti
    d_c hdc_lim hsub_lim hCore_sub hCore_onB hT0_sub hT0_onB
    h0_Core_corners h1_Core_corners h1_T0_corners h2_T0_corners
    hguards_core hE1_lo hE1_hi hCore_wing wallsCert R
    hu exc count incl _ hcont hcal_eq hlabelsR hmirror_h hadjR_front hadjR_body reg

/-! ## 第四部分：全量公理审计 -/

#print axioms mkLabelSpec_hF_eq
#print axioms mkLabelSpec_KSet_eq
#print axioms hlabelsR_of_spec
#print axioms hmirror_h_of_spec
#print axioms cal_iff_Pstar_eq
#print axioms fullConfigLabel_params_from_Pstar
#print axioms fullConfigLabel_params_from_stripODE
#print axioms hT0_axis_of_pos_x
#print axioms lower_from_fullConfigLabel_with_Pstar
#print axioms lower_from_fullConfigLabel_and_stripODE
#print axioms lower_from_fullConfigLabel_and_stripODE_right_adjacent

end
end Lean15F
end DT
