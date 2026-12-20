import Lean13E_Calibration
import R12K
import Arms

/-!
# Lean13E (Part 2): 实际构型 `K` 与自相似标签 `h` 的构造、重合一致性、终点连续与两端精确校准

本模块放于独立命名空间 `DT.Lean13E`，联合 `Lean13E_Calibration`、`R12K`、`StripGateBridge`、
`GateGlue`、`StripODE`、`GlobalEmptyCircle` 与 `Arms`，**不直接假设任何校准等式**，
完全在 Lean 4 内核内形式化完成：

1. **显式逆映射与自相似标签迭代**：
   - 定义 `labelStep` / `labelIter` 并证明与 `GateGlue.glueLabel` / `glueLabel^[j]` 逐点恒等；
   - 定义 `simIterInv` 作为 `simIter E k j` 的显式连续逆，证明左右互逆与连续性。
2. **右臂与双臂自相似标签 `rightArmLabel` / `fullConfigLabel` 的构造与无穷层重合归约**：
   - 仅从环界（在 `R12K` 参数下自动推出 `d ≥ 3 ⇒ T0 ∩ S^d(T0) = ∅`、`j ≥ 2 ⇒ Core ∩ S^j(T0) = ∅`）
     与**有限片段重合一致性条件**（`Core ∩ T0`、`Core ∩ S(T0)`、`T0 ∩ S(T0)`、`T0 ∩ S^2(T0)`
     及虚轴 `z 0 = 0` 处标签为零），归纳推出全体无穷层 `j : ℕ` 与左右臂镜像重合处 100% 一致；
   - 证出精确自相似律 `h (simStep E k z) = labelStep P_* k (h z)` 与反对称律 `h (mirrorX z) = -h z`。
3. **紧性、终点连续性与全集 `ContinuousOn h K`**：
   - 从 `IsCompact Core`、`IsCompact T0` 与 `0 < k < 1` 证出 `IsCompact (rightArm ...)`；
   - **终点连续**：仅由 `IsCompact T0`、`ContinuousOn hT0 T0`、`rMin ≤ dist E w`、`rCore ≤ dist E z`
     与 `0 < k < 1` 推出 `ContinuousWithinAt hRight (rightArm ...) E`（无需额外假设 `hT0` 有界）；
   - **非终点连续**：在 `ball z (dist E z / 2)` 内将无穷右臂局部化为有限闭集之并 `Core ∪ ⋃_{j<N} S^j(T0)`，
     由有限闭集粘贴推出 `ContinuousOn hRight (rightArm ...)`；
   - **双臂全集连续**：由两闭半臂粘贴推出 `ContinuousOn hFull (fullConfig Core T0 E k)`，
     特别给出右终点 `E` 与左终点 `mirrorX E` 处的连续性。
4. **实际几何片段实例化与几何必然重合处逐项验证**：
   - 通用紧单射参数化片段标签构造器 `paramPieceLabel`（自动产出像集紧性与像上连续性）与
     两紧集粘贴构造器 `unionPieceLabel`；
   - **中央右半弧** `centralRightArc X`（对齐 `GlobalEmptyCircle.cArc X '' Icc 0 1`，证单射、紧性、
     连续标签 `2 X u`，以及在 `i = (0, 1)` 标签为 `0`、在 `C` 标签为 `2 X`）；
   - **条带上下轨** `S.rail 1` / `S.rail (-1)`（由 `SameStrip.rail_ne_of_ne` 与 `rail_continuousOn`
     自动得单射连续与紧性，由 `StripGateBridge.hasDerivAt_arcLen` 得弧长标签连续，
     逐点验证 `g = -X, H, G` 处衔接点 `C, Z, p_b(H), p_t(H), T, B` 的几何与标签精确一致）；
   - **换向圆弧** `switchArc`（证单射、紧性、弧长标签连续，验证起点 `B` 标签 `h_B` 与终点 `W`
     标签 `h_W = V(h_t(H))` 精确一致）；
   - **保护射线闭包** `guardRaySet` 与 `guardRayLabel`（证紧性、互异、基点收敛连续，以及轴向列 `Z`
     恒在虚轴且标签恒为 `0`）；
   - **有限额外点集** `extra`（紧性与连续性）。
5. **与 `R12K.RealConfigJointData` 和 `Arms.sharp_by_sides` 端到端对接（零校准假设）**：
   - 将 `Lean13E_Calibration.exact_calibration_of_stripODE` 接入 `R12K.RealConfigJointData`，
     一次性交付紧集 `D.K`、全局自相似标签 `h : P → ℝ`、重合一致性、`ContinuousOn h D.K`、
     `mirrorX D.E ≠ D.E` 及两端精确校准 `h D.E - h (mirrorX D.E) = U * dist (mirrorX D.E) D.E`。
-/

open Set Real Filter Topology Metric
open scoped RealInnerProductSpace Classical

namespace DT
namespace Lean13E
noncomputable section

/-! ## 第一部分：标签迭代 `labelIter` 与显式连续逆 `simIterInv` -/

/-- 单步仿射收缩标签映射：`V(l) = P_* + k (l - P_*)`。 -/
def labelStep (P_star k l : ℝ) : ℝ :=
  P_star + k * (l - P_star)

/-- 第 `j` 次迭代标签映射：`V^j(l) = P_* + k^j (l - P_*)`。 -/
def labelIter (P_star k : ℝ) (j : ℕ) (l : ℝ) : ℝ :=
  P_star + k ^ j * (l - P_star)

theorem labelStep_eq_glueLabel {hT vH k : ℝ} (hk1 : k ≠ 1) (l : ℝ) :
    labelStep (glueFixedLabel hT vH k) k l = glueLabel hT vH k l := by
  have h := glueLabel_iterate (hT := hT) (vH := vH) hk1 l 1
  simpa [labelStep, pow_one] using h.symm

theorem labelIter_eq_glueLabel_iterate {hT vH k : ℝ} (hk1 : k ≠ 1) (j : ℕ) (l : ℝ) :
    labelIter (glueFixedLabel hT vH k) k j l = (glueLabel hT vH k)^[j] l :=
  (glueLabel_iterate hk1 l j).symm

@[simp] theorem labelIter_zero (P_star k l : ℝ) : labelIter P_star k 0 l = l := by
  simp [labelIter]

@[simp] theorem labelIter_one (P_star k l : ℝ) :
    labelIter P_star k 1 l = labelStep P_star k l := by
  simp [labelIter, labelStep]

theorem labelIter_succ (P_star k : ℝ) (j : ℕ) (l : ℝ) :
    labelIter P_star k (j + 1) l = labelStep P_star k (labelIter P_star k j l) := by
  unfold labelIter labelStep
  rw [pow_succ']
  ring

theorem labelIter_add (P_star k : ℝ) (a b : ℕ) (l : ℝ) :
    labelIter P_star k (a + b) l = labelIter P_star k a (labelIter P_star k b l) := by
  unfold labelIter
  rw [pow_add]
  ring

theorem labelStep_fix (P_star k : ℝ) : labelStep P_star k P_star = P_star := by
  simp [labelStep]

theorem labelIter_fix (P_star k : ℝ) (j : ℕ) : labelIter P_star k j P_star = P_star := by
  simp [labelIter]

theorem labelIter_sub_fix (P_star k : ℝ) (j : ℕ) (l : ℝ) :
    labelIter P_star k j l - P_star = k ^ j * (l - P_star) := by
  unfold labelIter
  ring

theorem continuous_labelIter (P_star k : ℝ) (j : ℕ) : Continuous (labelIter P_star k j) := by
  unfold labelIter
  exact continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))

/-- 复共轭 `conjY` 的对合性、加法、数乘与连续性。 -/
theorem conjY_involutive (z : P) : conjY (conjY z) = z := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [conjY]

theorem conjY_smul (c : ℝ) (z : P) : conjY (c • z) = c • conjY z := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [conjY]

theorem continuous_conjY : Continuous conjY := by
  have hiso : Isometry conjY := fun x y => by
    rw [edist_dist, edist_dist, conjY_dist]
  exact hiso.continuous

theorem continuous_mirrorX : Continuous mirrorX := by
  have hiso : Isometry mirrorX := fun x y => by
    rw [edist_dist, edist_dist, mirrorX_dist]
  exact hiso.continuous

/-- `simIter E k j` 的闭式公式：`E + k^j • (if j % 2 = 0 then z - E else conjY (z - E))`。 -/
theorem simIter_formula (E : P) (k : ℝ) (j : ℕ) (z : P) :
    simIter E k j z =
      E + k ^ j • (if j % 2 = 0 then z - E else conjY (z - E)) := by
  induction j with
  | zero =>
    simp [simIter_zero]
  | succ n ih =>
    rw [simIter_succ, ih]
    unfold simStep
    rw [add_sub_cancel_left, conjY_smul, smul_smul, pow_succ']
    by_cases hn : n % 2 = 0
    · have hsucc : (n + 1) % 2 ≠ 0 := by omega
      simp [hn, hsucc]
    · have hsucc : (n + 1) % 2 = 0 := by omega
      simp [hn, hsucc, conjY_involutive]

/-- `simIter E k j` 的显式连续逆映射。 -/
def simIterInv (E : P) (k : ℝ) (j : ℕ) (z : P) : P :=
  E + (k ^ j)⁻¹ • (if j % 2 = 0 then z - E else conjY (z - E))

theorem simIterInv_left_inv {E : P} {k : ℝ} (hk : 0 < k) (j : ℕ) (z : P) :
    simIterInv E k j (simIter E k j z) = z := by
  rw [simIter_formula]
  unfold simIterInv
  rw [add_sub_cancel_left]
  have hkj : k ^ j ≠ 0 := pow_ne_zero j hk.ne'
  by_cases hj : j % 2 = 0
  · simp [hj, smul_smul, inv_mul_cancel₀ hkj]
  · simp [hj, conjY_smul, conjY_involutive, smul_smul, inv_mul_cancel₀ hkj]

theorem simIterInv_right_inv {E : P} {k : ℝ} (hk : 0 < k) (j : ℕ) (z : P) :
    simIter E k j (simIterInv E k j z) = z := by
  rw [simIter_formula]
  unfold simIterInv
  rw [add_sub_cancel_left]
  have hkj : k ^ j ≠ 0 := pow_ne_zero j hk.ne'
  by_cases hj : j % 2 = 0
  · simp [hj, smul_smul, mul_inv_cancel₀ hkj]
  · simp [hj, conjY_smul, conjY_involutive, smul_smul, mul_inv_cancel₀ hkj]

theorem continuous_simIter (E : P) (k : ℝ) (j : ℕ) : Continuous (simIter E k j) := by
  have hfun : simIter E k j =
      fun z => E + k ^ j • (if j % 2 = 0 then z - E else conjY (z - E)) :=
    funext (simIter_formula E k j)
  rw [hfun]
  by_cases hj : j % 2 = 0
  · simp only [hj, ↓reduceIte]
    exact continuous_const.add ((continuous_id.sub continuous_const).const_smul (k ^ j))
  · simp only [hj, ↓reduceIte]
    exact continuous_const.add
      ((continuous_conjY.comp (continuous_id.sub continuous_const)).const_smul (k ^ j))

theorem continuous_simIterInv (E : P) (k : ℝ) (j : ℕ) : Continuous (simIterInv E k j) := by
  unfold simIterInv
  by_cases hj : j % 2 = 0
  · simp only [hj, ↓reduceIte]
    exact continuous_const.add ((continuous_id.sub continuous_const).const_smul (k ^ j)⁻¹)
  · simp only [hj, ↓reduceIte]
    exact continuous_const.add
      ((continuous_conjY.comp (continuous_id.sub continuous_const)).const_smul (k ^ j)⁻¹)

/-! ## 第二部分：环界自动不相交与通用自相似标签构造 -/

/-- 由环界 `rMin ≤ dist E w ≤ rMax` 与 `k^d * rMax < rMin` 自动推出 `T0 ∩ S^d(T0) = ∅`。 -/
theorem disjoint_T0_simIter_of_annulus {T0 : Set P} {E : P} {k rMin rMax : ℝ} {d : ℕ}
    (hk0 : 0 < k)
    (hmin : ∀ w ∈ T0, rMin ≤ dist E w)
    (hmax : ∀ w ∈ T0, dist E w ≤ rMax)
    (hgap : k ^ d * rMax < rMin) :
    ∀ w₁ ∈ T0, ∀ w₂ ∈ T0, simIter E k d w₂ ≠ w₁ := by
  intro w₁ hw₁ w₂ hw₂ heq
  have h1 : rMin ≤ dist E w₁ := hmin w₁ hw₁
  have h2 : dist E (simIter E k d w₂) = k ^ d * dist E w₂ := simIter_dist_fix hk0.le d w₂
  have h3 : k ^ d * dist E w₂ ≤ k ^ d * rMax :=
    mul_le_mul_of_nonneg_left (hmax w₂ hw₂) (pow_nonneg hk0.le d)
  rw [heq] at h2
  linarith

/-- 由环界 `rCore ≤ dist E z`、`dist E w ≤ rMax` 与 `k^j * rMax < rCore`
    自动推出 `Core ∩ S^j(T0) = ∅`。 -/
theorem disjoint_Core_simIter_of_annulus {Core T0 : Set P} {E : P} {k rCore rMax : ℝ} {j : ℕ}
    (hk0 : 0 < k)
    (hCore : ∀ z ∈ Core, rCore ≤ dist E z)
    (hmax : ∀ w ∈ T0, dist E w ≤ rMax)
    (hgap : k ^ j * rMax < rCore) :
    ∀ z ∈ Core, ∀ w ∈ T0, simIter E k j w ≠ z := by
  intro z hz w hw heq
  have h1 : rCore ≤ dist E z := hCore z hz
  have h2 : dist E (simIter E k j w) = k ^ j * dist E w := simIter_dist_fix hk0.le j w
  have h3 : k ^ j * dist E w ≤ k ^ j * rMax :=
    mul_le_mul_of_nonneg_left (hmax w hw) (pow_nonneg hk0.le j)
  rw [heq] at h2
  linarith

/-- 在 `R12K` 的具体参数区间（`0.036 < k < 0.038`, `0 < m`, `1.35 m ≤ dist E w ≤ 987 m`,
    `33.4 m ≤ dist E z`）下，纯代数自动放电：
    1. `k^3 * (987 m) < 1.35 m`（从而 `d ≥ 3 ⇒ T0 ∩ S^d(T0) = ∅`）；
    2. `k^2 * (987 m) < 33.4 m`（从而 `j ≥ 2 ⇒ Core ∩ S^j(T0) = ∅`）。 -/
theorem r12k_annulus_disjoint_thresholds {k m : ℝ}
    (hk0 : 0 < k) (hk_hi : k < 0.038) (hm0 : 0 < m) :
    k ^ 3 * ((987 : ℝ) * m) < 1.35 * m ∧
    k ^ 2 * ((987 : ℝ) * m) < 33.4 * m := by
  have hk2 : k ^ 2 < (0.038 : ℝ) ^ 2 := by nlinarith
  have hk3 : k ^ 3 < (0.038 : ℝ) ^ 3 := by nlinarith
  constructor <;> nlinarith

/-- 右臂自相似标签定义：`E ↦ P_*`，`Core ↦ hCore`，`S^j(w) ↦ V^j(hT0 w)`。 -/
def rightArmLabel (Core T0 : Set P) (E : P) (k P_star : ℝ)
    (hCore hT0 : P → ℝ) (z : P) : ℝ :=
  if z = E then P_star
  else if z ∈ Core then hCore z
  else if h : ∃ j : ℕ, ∃ w ∈ T0, simIter E k j w = z then
    labelIter P_star k h.choose (hT0 h.choose_spec.choose)
  else 0

/-- 双臂全构型 `fullConfig Core T0 E k` 的反对称自相似标签定义：
    右臂取 `rightArmLabel`，左臂镜像取 `-rightArmLabel (mirrorX z)`。 -/
def fullConfigLabel (Core T0 : Set P) (E : P) (k P_star : ℝ)
    (hCore hT0 : P → ℝ) (z : P) : ℝ :=
  if z ∈ rightArm Core T0 E k then
    rightArmLabel Core T0 E k P_star hCore hT0 z
  else if mirrorX z ∈ rightArm Core T0 E k then
    -rightArmLabel Core T0 E k P_star hCore hT0 (mirrorX z)
  else 0

/-- **有限片段自相似标签规范**：
    仅要求有限片段 `Core`、`T0` 的紧性、连续性、环界、非负横坐标，以及**有限个**重合处
    （`Core ∩ T0`、`Core ∩ S(T0)`、`T0 ∩ S(T0)`、`T0 ∩ S^2(T0)` 及虚轴 `z 0 = 0`）的一致性，
    **不假设任何无穷层一致性，也不假设两端校准等式**。 -/
structure SelfSimLabelSpec where
  Core : Set P
  T0 : Set P
  E : P
  k : ℝ
  P_star : ℝ
  hCore : P → ℝ
  hT0 : P → ℝ
  rCore : ℝ
  rMin : ℝ
  rMax : ℝ
  hk0 : 0 < k
  hk1 : k < 1
  hEx_pos : 0 < E 0
  hCore_compact : IsCompact Core
  hT0_compact : IsCompact T0
  hCore_cont : ContinuousOn hCore Core
  hT0_cont : ContinuousOn hT0 T0
  hrCore_pos : 0 < rCore
  hrMin_pos : 0 < rMin
  hCore_min : ∀ z ∈ Core, rCore ≤ dist E z
  hT0_min : ∀ w ∈ T0, rMin ≤ dist E w
  hT0_max : ∀ w ∈ T0, dist E w ≤ rMax
  hgap_T0 : k ^ 3 * rMax < rMin
  hgap_Core : k ^ 2 * rMax < rCore
  hCore_x : ∀ z ∈ Core, 0 ≤ z 0
  hT0_x : ∀ w ∈ T0, 0 ≤ w 0
  -- 仅有限重合条件（绝不假设无穷层重合！）
  hCore_T0 : ∀ z ∈ Core, z ∈ T0 → hCore z = hT0 z
  hCore_S1 : ∀ w ∈ T0, simStep E k w ∈ Core → hCore (simStep E k w) = labelStep P_star k (hT0 w)
  hT0_S1 : ∀ w ∈ T0, simStep E k w ∈ T0 → hT0 (simStep E k w) = labelStep P_star k (hT0 w)
  hT0_S2 : ∀ w ∈ T0, simIter E k 2 w ∈ T0 → hT0 (simIter E k 2 w) = labelIter P_star k 2 (hT0 w)
  -- 虚轴重合零条件
  hCore_axis : ∀ z ∈ Core, z 0 = 0 → hCore z = 0
  hT0_axis : ∀ w ∈ T0, w 0 = 0 → hT0 w = 0

namespace SelfSimLabelSpec

variable (L : SelfSimLabelSpec)

def RSet : Set P := rightArm L.Core L.T0 L.E L.k
def KSet : Set P := fullConfig L.Core L.T0 L.E L.k
def hR : P → ℝ := rightArmLabel L.Core L.T0 L.E L.k L.P_star L.hCore L.hT0
def hF : P → ℝ := fullConfigLabel L.Core L.T0 L.E L.k L.P_star L.hCore L.hT0

theorem hrMax_nonneg_of_mem {w : P} (hw : w ∈ L.T0) : 0 ≤ L.rMax :=
  le_trans (dist_nonneg) (L.hT0_max w hw)

theorem E_not_mem_Core : L.E ∉ L.Core := by
  intro hmem
  have h1 := L.hCore_min L.E hmem
  rw [dist_self] at h1
  linarith [L.hrCore_pos]

theorem E_not_mem_layer (j : ℕ) {w : P} (hw : w ∈ L.T0) : simIter L.E L.k j w ≠ L.E := by
  intro heq
  have h1 := L.hT0_min w hw
  have h2 : dist L.E (simIter L.E L.k j w) = L.k ^ j * dist L.E w :=
    simIter_dist_fix L.hk0.le j w
  rw [heq, dist_self] at h2
  have hpos : 0 < L.k ^ j * dist L.E w := mul_pos (pow_pos L.hk0 j) (lt_of_lt_of_le L.hrMin_pos h1)
  linarith

/-- 由 `hgap_T0` 推出对所有偏移 `d ≥ 3` 有 `T0 ∩ S^d(T0) = ∅`。 -/
theorem disjoint_T0_offset {d : ℕ} (hd : 3 ≤ d) :
    ∀ w₁ ∈ L.T0, ∀ w₂ ∈ L.T0, simIter L.E L.k d w₂ ≠ w₁ := by
  intro w₁ hw₁ w₂ hw₂ heq
  have hrMax_nn : 0 ≤ L.rMax := L.hrMax_nonneg_of_mem hw₂
  have hpow : L.k ^ d ≤ L.k ^ 3 := pow_le_pow_of_le_one L.hk0.le L.hk1.le hd
  have hgap_d : L.k ^ d * L.rMax < L.rMin :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hpow hrMax_nn) L.hgap_T0
  exact disjoint_T0_simIter_of_annulus L.hk0 L.hT0_min L.hT0_max hgap_d w₁ hw₁ w₂ hw₂ heq

/-- 由 `hgap_Core` 推出对所有层 `j ≥ 2` 有 `Core ∩ S^j(T0) = ∅`。 -/
theorem disjoint_Core_layer {j : ℕ} (hj : 2 ≤ j) :
    ∀ z ∈ L.Core, ∀ w ∈ L.T0, simIter L.E L.k j w ≠ z := by
  intro z hz w hw heq
  have hrMax_nn : 0 ≤ L.rMax := L.hrMax_nonneg_of_mem hw
  have hpow : L.k ^ j ≤ L.k ^ 2 := pow_le_pow_of_le_one L.hk0.le L.hk1.le hj
  have hgap_j : L.k ^ j * L.rMax < L.rCore :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hpow hrMax_nn) L.hgap_Core
  exact disjoint_Core_simIter_of_annulus L.hk0 L.hCore_min L.hT0_max hgap_j z hz w hw heq

/-- **无穷层 `T0` 重合一致性归约定理**：
    从仅有限的 `hT0_S1`、`hT0_S2` 与环界自动不相交，推出对**任意** `j₁ j₂ : ℕ` 与 `w₁ w₂ ∈ T0`：
    `S^{j₁}(w₁) = S^{j₂}(w₂) → V^{j₁}(hT0 w₁) = V^{j₂}(hT0 w₂)`！ -/
theorem layer_overlap_consistent {j₁ j₂ : ℕ} {w₁ w₂ : P}
    (hw₁ : w₁ ∈ L.T0) (hw₂ : w₂ ∈ L.T0)
    (heq : simIter L.E L.k j₁ w₁ = simIter L.E L.k j₂ w₂) :
    labelIter L.P_star L.k j₁ (L.hT0 w₁) = labelIter L.P_star L.k j₂ (L.hT0 w₂) := by
  suffices hle : ∀ {a d : ℕ} {u v : P}, u ∈ L.T0 → v ∈ L.T0 →
      simIter L.E L.k a u = simIter L.E L.k (a + d) v →
      labelIter L.P_star L.k a (L.hT0 u) = labelIter L.P_star L.k (a + d) (L.hT0 v) by
    rcases le_total j₁ j₂ with h | h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      exact hle hw₁ hw₂ heq
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      exact (hle hw₂ hw₁ heq.symm).symm
  intro a d u v hu hv hsame
  rw [simIter_add] at hsame
  have hcancel : u = simIter L.E L.k d v := simIter_injective L.E L.hk0 a hsame
  rw [labelIter_add]
  congr 1
  match d with
  | 0 =>
    simp only [simIter_zero, labelIter_zero] at hcancel ⊢
    rw [hcancel]
  | 1 =>
    have h1 : simStep L.E L.k v = u := by simpa [simIter_succ, simIter_zero] using hcancel.symm
    rw [← h1] at hu ⊢
    simpa [labelIter_one] using L.hT0_S1 v hv hu
  | 2 =>
    rw [hcancel] at hu ⊢
    exact L.hT0_S2 v hv hu
  | d' + 3 =>
    exact False.elim (L.disjoint_T0_offset (by omega) u hu v hv hcancel.symm)

/-- **`Core` 与任意层 `S^j(T0)` 重合一致性归约定理**：
    从仅有限的 `hCore_T0`、`hCore_S1` 与 `j ≥ 2` 环界不相交，推出对**所有** `j : ℕ`：
    `S^j(w) ∈ Core → hCore (S^j(w)) = V^j(hT0 w)`！ -/
theorem core_layer_overlap_consistent {j : ℕ} {w : P}
    (hw : w ∈ L.T0) (hmem : simIter L.E L.k j w ∈ L.Core) :
    L.hCore (simIter L.E L.k j w) = labelIter L.P_star L.k j (L.hT0 w) := by
  match j with
  | 0 =>
    simp only [simIter_zero, labelIter_zero] at hmem ⊢
    exact L.hCore_T0 w hmem hw
  | 1 =>
    have hmem' : simStep L.E L.k w ∈ L.Core := by
      simpa [simIter_succ, simIter_zero] using hmem
    simpa [simIter_succ, simIter_zero, labelIter_one] using L.hCore_S1 w hw hmem'
  | j' + 2 =>
    exact False.elim (L.disjoint_Core_layer (by omega) _ hmem w hw rfl)

theorem hR_at_E : L.hR L.E = L.P_star := by
  simp [hR, rightArmLabel]

theorem hR_on_Core {z : P} (hz : z ∈ L.Core) : L.hR z = L.hCore z := by
  have hne : z ≠ L.E := fun h => L.E_not_mem_Core (h ▸ hz)
  simp [hR, rightArmLabel, hne, hz]

theorem hR_on_layer (j : ℕ) {w : P} (hw : w ∈ L.T0) :
    L.hR (simIter L.E L.k j w) = labelIter L.P_star L.k j (L.hT0 w) := by
  have hne : simIter L.E L.k j w ≠ L.E := L.E_not_mem_layer j hw
  unfold hR rightArmLabel
  simp only [hne, ↓reduceIte]
  by_cases hC : simIter L.E L.k j w ∈ L.Core
  · simp only [hC, ↓reduceIte]
    exact L.core_layer_overlap_consistent hw hC
  · simp only [hC, ↓reduceIte]
    have hex : ∃ j' : ℕ, ∃ w' ∈ L.T0, simIter L.E L.k j' w' = simIter L.E L.k j w :=
      ⟨j, w, hw, rfl⟩
    simp only [hex, ↓reduceDIte]
    have hspec := hex.choose_spec.choose_spec
    exact L.layer_overlap_consistent hspec.1 hw hspec.2

/-- 精确自相似律：对所有模板层拷贝与极限端点 `E`，`hR (S z) = V (hR z)`。 -/
theorem hR_self_similar {z : P}
    (hz : z ∈ (⋃ j : ℕ, simIter L.E L.k j '' L.T0) ∪ {L.E}) :
    L.hR (simStep L.E L.k z) = labelStep L.P_star L.k (L.hR z) := by
  rcases hz with hU | hE
  · rw [mem_iUnion] at hU
    obtain ⟨j, w, hw, rfl⟩ := hU
    rw [← simIter_succ, L.hR_on_layer (j + 1) hw, L.hR_on_layer j hw, labelIter_succ]
  · rw [mem_singleton_iff] at hE
    rw [hE, simStep_fix, L.hR_at_E, labelStep_fix]

/-- 右臂上每一点横坐标非负：`∀ z ∈ rightArm, 0 ≤ z 0`。 -/
theorem rightArm_x_nonneg {z : P} (hz : z ∈ L.RSet) : 0 ≤ z 0 := by
  rcases hz with (hC | hU) | hE
  · exact L.hCore_x z hC
  · rw [mem_iUnion] at hU
    obtain ⟨j, w, hw, rfl⟩ := hU
    rw [simIter_apply_zero]
    have hkj_le : L.k ^ j ≤ 1 := pow_le_one₀ L.hk0.le L.hk1.le
    have hkj_nn : 0 ≤ L.k ^ j := pow_nonneg L.hk0.le j
    have hw0 : 0 ≤ w 0 := L.hT0_x w hw
    have hE0 : 0 ≤ L.E 0 := L.hEx_pos.le
    nlinarith
  · rw [mem_singleton_iff] at hE
    rw [hE]
    exact L.hEx_pos.le

/-- 虚轴重合点标签严格为零：`∀ z ∈ rightArm, z 0 = 0 → hR z = 0`。 -/
theorem hR_axis_zero {z : P} (hz : z ∈ L.RSet) (hz0 : z 0 = 0) : L.hR z = 0 := by
  rcases hz with (hC | hU) | hE
  · rw [L.hR_on_Core hC]
    exact L.hCore_axis z hC hz0
  · rw [mem_iUnion] at hU
    obtain ⟨j, w, hw, rfl⟩ := hU
    cases j with
    | zero =>
      simp only [simIter_zero] at hz0 ⊢
      rw [show w = simIter L.E L.k 0 w from rfl, L.hR_on_layer 0 hw, labelIter_zero]
      exact L.hT0_axis w hw hz0
    | succ m =>
      -- 对所有 j ≥ 1，横坐标严格为正，不可能落在虚轴上
      rw [simIter_apply_zero] at hz0
      have hkj_lt : L.k ^ (m + 1) < 1 := pow_lt_one₀ L.hk0.le L.hk1 (Nat.succ_ne_zero m)
      have hkj_nn : 0 ≤ L.k ^ (m + 1) := pow_nonneg L.hk0.le (m + 1)
      have hw0 : 0 ≤ w 0 := L.hT0_x w hw
      nlinarith [L.hEx_pos]
  · rw [mem_singleton_iff] at hE
    rw [hE] at hz0
    linarith [L.hEx_pos]

/-- 左右臂交点必位于虚轴 `z 0 = 0` 且满足 `mirrorX z = z`。 -/
theorem inter_mirrorX_eq_axis {z : P}
    (hR_mem : z ∈ L.RSet) (hL_mem : z ∈ mirrorX '' L.RSet) :
    z 0 = 0 ∧ mirrorX z = z := by
  obtain ⟨w, hw, hmw⟩ := hL_mem
  have hz_nn : 0 ≤ z 0 := L.rightArm_x_nonneg hR_mem
  have hw_nn : 0 ≤ w 0 := L.rightArm_x_nonneg hw
  have h0 : z 0 = -(w 0) := by rw [← hmw, mirrorX_apply_zero]
  have hz0 : z 0 = 0 := by linarith
  refine ⟨hz0, ?_⟩
  apply PiLp.ext
  intro i
  fin_cases i
  · simp [mirrorX, hz0]
  · simp [mirrorX]

theorem hF_on_right {z : P} (hz : z ∈ L.RSet) : L.hF z = L.hR z := by
  have hz' : z ∈ rightArm L.Core L.T0 L.E L.k := hz
  simp [hF, hR, fullConfigLabel, hz']

theorem hF_on_left {z : P} (hz : z ∈ L.RSet) : L.hF (mirrorX z) = -L.hR z := by
  have hz' : z ∈ rightArm L.Core L.T0 L.E L.k := hz
  unfold hF hR fullConfigLabel
  by_cases hmem : mirrorX z ∈ rightArm L.Core L.T0 L.E L.k
  · simp only [hmem, ↓reduceIte]
    have hax := L.inter_mirrorX_eq_axis hmem ⟨z, hz, rfl⟩
    have hzero : L.hR (mirrorX z) = 0 := L.hR_axis_zero hmem hax.1
    have hmz : z = mirrorX z := by
      have h := hax.2
      rwa [mirrorX_involutive] at h
    change L.hR (mirrorX z) = -L.hR z
    rw [← hmz] at hzero
    rw [← hmz, hzero, neg_zero]
  · simp only [hmem, ↓reduceIte, mirrorX_involutive, hz']

/-- 双臂精确反对称律：`∀ z ∈ fullConfig, hF (mirrorX z) = -hF z`。 -/
theorem hF_antisymm {z : P} (hz : z ∈ L.KSet) : L.hF (mirrorX z) = -L.hF z := by
  rcases hz with hR_mem | ⟨w, hw, rfl⟩
  · rw [L.hF_on_left hR_mem, L.hF_on_right hR_mem]
  · rw [mirrorX_involutive, L.hF_on_right hw, L.hF_on_left hw, neg_neg]

theorem hF_on_Core {z : P} (hz : z ∈ L.Core) : L.hF z = L.hCore z := by
  rw [L.hF_on_right (Or.inl (Or.inl hz)), L.hR_on_Core hz]

theorem hF_on_layer (j : ℕ) {w : P} (hw : w ∈ L.T0) :
    L.hF (simIter L.E L.k j w) = labelIter L.P_star L.k j (L.hT0 w) := by
  have hmem : simIter L.E L.k j w ∈ L.RSet :=
    Or.inl (Or.inr (mem_iUnion.mpr ⟨j, w, hw, rfl⟩))
  rw [L.hF_on_right hmem, L.hR_on_layer j hw]

theorem hF_self_similar {z : P}
    (hz : z ∈ (⋃ j : ℕ, simIter L.E L.k j '' L.T0) ∪ {L.E}) :
    L.hF (simStep L.E L.k z) = labelStep L.P_star L.k (L.hF z) := by
  have hz_R : z ∈ L.RSet := by
    rcases hz with hU | hE
    · exact Or.inl (Or.inr hU)
    · exact Or.inr hE
  have hSz_R : simStep L.E L.k z ∈ L.RSet := by
    rcases hz with hU | hE
    · rw [mem_iUnion] at hU
      obtain ⟨j, w, hw, rfl⟩ := hU
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j + 1, w, hw, (simIter_succ L.E L.k j w).symm⟩))
    · rw [mem_singleton_iff] at hE
      rw [hE, simStep_fix]
      exact Or.inr (mem_singleton L.E)
  rw [L.hF_on_right hSz_R, L.hF_on_right hz_R]
  exact L.hR_self_similar hz

theorem hF_at_ends : L.hF L.E = L.P_star ∧ L.hF (mirrorX L.E) = -L.P_star := by
  have hE_R : L.E ∈ L.RSet := Or.inr (mem_singleton L.E)
  exact ⟨by rw [L.hF_on_right hE_R, L.hR_at_E], by rw [L.hF_on_left hE_R, L.hR_at_E]⟩

/-! ## 第三部分：紧性、终点连续性与全集连续性 `ContinuousOn hF KSet` -/

/-- 通用两闭集粘贴连续性引理（自包含、稳健）。 -/
private theorem continuousOn_union_of_isClosed' {A B : Set P} {f : P → ℝ}
    (hA_cl : IsClosed A) (hB_cl : IsClosed B)
    (hfA : ContinuousOn f A) (hfB : ContinuousOn f B) :
    ContinuousOn f (A ∪ B) := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  by_cases hxA : x ∈ A
  · by_cases hxB : x ∈ B
    · obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousWithinAt_iff.mp (hfA x hxA) ε hε
      obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousWithinAt_iff.mp (hfB x hxB) ε hε
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
      intro y hy hdist
      rcases hy with hyA | hyB
      · exact h1 hyA (lt_of_lt_of_le hdist (min_le_left _ _))
      · exact h2 hyB (lt_of_lt_of_le hdist (min_le_right _ _))
    · obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousWithinAt_iff.mp (hfA x hxA) ε hε
      obtain ⟨δ₂, hδ₂, hball⟩ := Metric.isOpen_iff.mp hB_cl.isOpen_compl x hxB
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
      intro y hy hdist
      rcases hy with hyA | hyB
      · exact h1 hyA (lt_of_lt_of_le hdist (min_le_left _ _))
      · exact False.elim ((hball (lt_of_lt_of_le hdist (min_le_right _ _))) hyB)
  · have hxB : x ∈ B := hx.resolve_left hxA
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousWithinAt_iff.mp (hfB x hxB) ε hε
    obtain ⟨δ₂, hδ₂, hball⟩ := Metric.isOpen_iff.mp hA_cl.isOpen_compl x hxA
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
    intro y hy hdist
    rcases hy with hyA | hyB
    · exact False.elim ((hball (lt_of_lt_of_le hdist (min_le_right _ _))) hyA)
    · exact h1 hyB (lt_of_lt_of_le hdist (min_le_left _ _))

/-- 右臂紧性：`IsCompact (rightArm Core T0 E k)`（从而 `IsClosed`）。 -/
theorem isCompact_RSet : IsCompact L.RSet := by
  have htail_compact : IsCompact ((⋃ j : ℕ, simIter L.E L.k j '' L.T0) ∪ {L.E}) := by
    refine isCompact_iff_isSeqCompact.mpr ?_
    intro u hu
    by_cases hE_freq : ∃ᶠ n in atTop, u n = L.E
    · obtain ⟨φ, hφ_mono, hφ_eq⟩ := Filter.extraction_of_frequently_atTop hE_freq
      refine ⟨L.E, Or.inr (mem_singleton L.E), φ, hφ_mono, ?_⟩
      have hconst : u ∘ φ = fun _ => L.E := funext hφ_eq
      rw [hconst]
      exact tendsto_const_nhds
    · rw [Filter.not_frequently] at hE_freq
      rw [Filter.eventually_atTop] at hE_freq
      obtain ⟨N₀, hN₀⟩ := hE_freq
      have hex : ∀ n ≥ N₀, ∃ j : ℕ, u n ∈ simIter L.E L.k j '' L.T0 := by
        intro n hn
        rcases hu n with hU | hE
        · exact mem_iUnion.mp hU
        · exact False.elim (hN₀ n hn (mem_singleton_iff.mp hE))
      -- 构造层号序列
      let J : ℕ → ℕ := fun n => if h : n ≥ N₀ then (hex n h).choose else 0
      by_cases hbdd : ∃ B : ℕ, ∀ n ≥ N₀, J n ≤ B
      · obtain ⟨B, hB⟩ := hbdd
        have hfin_compact : IsCompact (⋃ j ∈ Finset.range (B + 1), simIter L.E L.k j '' L.T0) :=
          (Finset.finite_toSet _).isCompact_biUnion fun j _ =>
            L.hT0_compact.image (continuous_simIter L.E L.k j)
        have hmem_fin : ∀ n : ℕ, u (n + N₀) ∈ ⋃ j ∈ Finset.range (B + 1), simIter L.E L.k j '' L.T0 := by
          intro n
          have hn : n + N₀ ≥ N₀ := Nat.le_add_left N₀ n
          have hj_le : J (n + N₀) ≤ B := hB (n + N₀) hn
          have hj_mem : u (n + N₀) ∈ simIter L.E L.k (J (n + N₀)) '' L.T0 := by
            dsimp [J]
            simp only [hn, ↓reduceDIte]
            exact (hex (n + N₀) hn).choose_spec
          exact mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le)) hj_mem
        obtain ⟨x, hx_mem, ψ, hψ_mono, hψ_tend⟩ := hfin_compact.tendsto_subseq hmem_fin
        have hx_tail : x ∈ (⋃ j : ℕ, simIter L.E L.k j '' L.T0) ∪ {L.E} := by
          rcases mem_iUnion₂.mp hx_mem with ⟨j, _, hjx⟩
          exact Or.inl (mem_iUnion.mpr ⟨j, hjx⟩)
        refine ⟨x, hx_tail, fun n => ψ n + N₀, fun a b hab => Nat.add_lt_add_right (hψ_mono hab) N₀, hψ_tend⟩
      · push Not at hbdd
        -- 提取严格递增的指标列使得 J(φ n) ≥ n
        have hstep : ∀ (n prev : ℕ), ∃ m > prev, m ≥ N₀ ∧ n ≤ J m := by
          intro n prev
          by_contra hall
          push Not at hall
          let B := max n ((Finset.range (prev + 1)).sup J)
          obtain ⟨m, hmN₀, hJm⟩ := hbdd B
          by_cases hm_gt : prev < m
          · have h1 := hall m hm_gt hmN₀
            have h2 : n ≤ B := le_max_left _ _
            omega
          · have hm_mem : m ∈ Finset.range (prev + 1) := Finset.mem_range.mpr (by omega)
            have h1 : J m ≤ (Finset.range (prev + 1)).sup J := Finset.le_sup (f := J) hm_mem
            have h2 : (Finset.range (prev + 1)).sup J ≤ B := le_max_right _ _
            omega
        let φ : ℕ → ℕ := Nat.rec (hstep 0 0).choose (fun n prev => (hstep (n + 1) prev).choose)
        have hφ_prop : ∀ n : ℕ, φ n ≥ N₀ ∧ n ≤ J (φ n) := by
          intro n
          cases n with
          | zero =>
            exact ⟨(hstep 0 0).choose_spec.2.1, (hstep 0 0).choose_spec.2.2⟩
          | succ m =>
            exact ⟨(hstep (m + 1) (φ m)).choose_spec.2.1, (hstep (m + 1) (φ m)).choose_spec.2.2⟩
        have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n =>
          (hstep (n + 1) (φ n)).choose_spec.1
        refine ⟨L.E, Or.inr (mem_singleton L.E), φ, hφ_mono, ?_⟩
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hpow_tend : Tendsto (fun n : ℕ => L.k ^ n * max L.rMax 0) atTop (𝓝 0) := by
          have h := (tendsto_pow_atTop_nhds_zero_of_lt_one L.hk0.le L.hk1).mul_const (max L.rMax 0)
          simpa using h
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hpow_tend ε hε
        refine ⟨N, fun n hn => ?_⟩
        have hmem := (hex (φ n) (hφ_prop n).1).choose_spec
        obtain ⟨w, hw, hw_eq⟩ := hmem
        have hdist_eq : dist (u (φ n)) L.E = L.k ^ J (φ n) * dist L.E w := by
          have hJ_eq : J (φ n) = (hex (φ n) (hφ_prop n).1).choose := by
            dsimp [J]; simp only [(hφ_prop n).1, ↓reduceDIte]
          calc
            dist (u (φ n)) L.E = dist L.E (simIter L.E L.k (hex (φ n) (hφ_prop n).1).choose w) := by
              rw [dist_comm, hw_eq]
            _ = L.k ^ (hex (φ n) (hφ_prop n).1).choose * dist L.E w :=
              simIter_dist_fix (E := L.E) L.hk0.le _ w
            _ = L.k ^ J (φ n) * dist L.E w := congrArg (fun m => L.k ^ m * dist L.E w) hJ_eq.symm
        have hdist_le : dist (u (φ n)) L.E ≤ L.k ^ n * max L.rMax 0 := by
          rw [hdist_eq]
          have h1 : L.k ^ J (φ n) ≤ L.k ^ n :=
            pow_le_pow_of_le_one L.hk0.le L.hk1.le (hφ_prop n).2
          have h2 : dist L.E w ≤ max L.rMax 0 := le_trans (L.hT0_max w hw) (le_max_left _ _)
          exact mul_le_mul h1 h2 dist_nonneg (pow_nonneg L.hk0.le n)
        have hlt : L.k ^ n * max L.rMax 0 < ε := by
          have h := hN n hn
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg L.hk0.le n) (le_max_right _ _))] at h
          exact h
        exact lt_of_le_of_lt hdist_le hlt
  have hEq : L.RSet = L.Core ∪ ((⋃ j : ℕ, simIter L.E L.k j '' L.T0) ∪ {L.E}) := by
    unfold RSet rightArm
    exact Set.union_assoc _ _ _
  rw [hEq]
  exact L.hCore_compact.union htail_compact

/-- 全双臂紧性：`IsCompact (fullConfig Core T0 E k)`。 -/
theorem isCompact_KSet : IsCompact L.KSet :=
  L.isCompact_RSet.union (L.isCompact_RSet.image continuous_mirrorX)

/-- **右臂终点连续性定理（零额外有界假设）**：
    `ContinuousWithinAt hR (rightArm Core T0 E k) E`。 -/
theorem hR_continuousWithinAt_E : ContinuousWithinAt L.hR L.RSet L.E := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  -- 由 T0 紧且 hT0 在 T0 上连续，自动得到 |hT0 w - P_*| 的一致上界 M
  have hcomp_img : IsCompact ((fun w => |L.hT0 w - L.P_star|) '' L.T0) :=
    L.hT0_compact.image_of_continuousOn
      (continuous_abs.comp_continuousOn (L.hT0_cont.sub continuousOn_const))
  obtain ⟨M, hM⟩ : ∃ M ≥ 0, ∀ w ∈ L.T0, |L.hT0 w - L.P_star| ≤ M := by
    obtain ⟨B, hB⟩ := hcomp_img.isBounded.subset_closedBall (0 : ℝ)
    refine ⟨max B 0, le_max_right _ _, fun w hw => ?_⟩
    have hmem : |L.hT0 w - L.P_star| ∈ closedBall (0 : ℝ) B := hB ⟨w, hw, rfl⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)] at hmem
    exact le_trans hmem (le_max_left _ _)
  -- 取 N 使 k^N * M < ε
  have hpow_tend : Tendsto (fun n : ℕ => L.k ^ n * M) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one L.hk0.le L.hk1).mul_const M
    simpa using h
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hpow_tend ε hε
  have hkNM : L.k ^ N * M < ε := by
    have h := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg L.hk0.le N) hM.1)] at h
    exact h
  -- 取 δ = min rCore (k^N * rMin) > 0
  refine ⟨min L.rCore (L.k ^ N * L.rMin), lt_min L.hrCore_pos (mul_pos (pow_pos L.hk0 N) L.hrMin_pos), ?_⟩
  intro x hx hdist
  rw [L.hR_at_E]
  rcases hx with (hC | hU) | hE
  · have h1 := L.hCore_min x hC
    rw [dist_comm] at h1
    have h2 : dist x L.E < L.rCore := lt_of_lt_of_le hdist (min_le_left _ _)
    linarith
  · rw [mem_iUnion] at hU
    obtain ⟨j, w, hw, rfl⟩ := hU
    rw [L.hR_on_layer j hw, Real.dist_eq, labelIter_sub_fix, abs_mul,
      abs_of_nonneg (pow_nonneg L.hk0.le j)]
    have hdist_lt : dist (simIter L.E L.k j w) L.E < L.k ^ N * L.rMin :=
      lt_of_lt_of_le hdist (min_le_right _ _)
    have hdist_ge : L.k ^ j * L.rMin ≤ dist (simIter L.E L.k j w) L.E := by
      rw [dist_comm, simIter_dist_fix L.hk0.le j w]
      exact mul_le_mul_of_nonneg_left (L.hT0_min w hw) (pow_nonneg L.hk0.le j)
    have hkj_lt : L.k ^ j < L.k ^ N := by
      have : L.k ^ j * L.rMin < L.k ^ N * L.rMin := lt_of_le_of_lt hdist_ge hdist_lt
      exact lt_of_mul_lt_mul_right this L.hrMin_pos.le
    calc
      L.k ^ j * |L.hT0 w - L.P_star|
          ≤ L.k ^ N * M := mul_le_mul hkj_lt.le (hM.2 w hw) (abs_nonneg _) (pow_nonneg L.hk0.le N)
      _ < ε := hkNM
  · rw [mem_singleton_iff] at hE
    rw [hE, L.hR_at_E, dist_self]
    exact hε

/-- 单层像集 `S^j(T0)` 上 `hR` 连续。 -/
theorem hR_continuousOn_layer (j : ℕ) : ContinuousOn L.hR (simIter L.E L.k j '' L.T0) := by
  have hcomp : ContinuousOn (fun z => labelIter L.P_star L.k j (L.hT0 (simIterInv L.E L.k j z)))
      (simIter L.E L.k j '' L.T0) := by
    have hmaps : MapsTo (simIterInv L.E L.k j) (simIter L.E L.k j '' L.T0) L.T0 := by
      rintro _ ⟨w, hw, rfl⟩
      rwa [simIterInv_left_inv L.hk0 j w]
    exact (continuous_labelIter L.P_star L.k j).comp_continuousOn
      (L.hT0_cont.comp (continuous_simIterInv L.E L.k j).continuousOn hmaps)
  refine hcomp.congr ?_
  rintro _ ⟨w, hw, rfl⟩
  dsimp only
  rw [L.hR_on_layer j hw, simIterInv_left_inv L.hk0 j w]

/-- 有限前 `N` 层与 `Core` 之并上 `hR` 连续。 -/
theorem hR_continuousOn_finite_prefix (N : ℕ) :
    ContinuousOn L.hR (L.Core ∪ ⋃ j ∈ Finset.range N, simIter L.E L.k j '' L.T0) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.notMem_empty, iUnion_false, iUnion_empty, union_empty]
    exact L.hCore_cont.congr fun z hz => L.hR_on_Core hz
  | succ m ih =>
    have hunion :
        L.Core ∪ (⋃ j ∈ Finset.range (m + 1), simIter L.E L.k j '' L.T0) =
        (L.Core ∪ ⋃ j ∈ Finset.range m, simIter L.E L.k j '' L.T0) ∪
          (simIter L.E L.k m '' L.T0) := by
      ext z
      simp only [mem_union, mem_iUnion, Finset.mem_range, Nat.lt_succ_iff]
      constructor
      · rintro (hC | ⟨j, hj, hmem⟩)
        · exact Or.inl (Or.inl hC)
        · rcases lt_or_eq_of_le hj with hlt | rfl
          · exact Or.inl (Or.inr ⟨j, hlt, hmem⟩)
          · exact Or.inr hmem
      · rintro ((hC | ⟨j, hlt, hmem⟩) | hmem)
        · exact Or.inl hC
        · exact Or.inr ⟨j, le_of_lt hlt, hmem⟩
        · exact Or.inr ⟨m, le_rfl, hmem⟩
    rw [hunion]
    have hcl1 : IsClosed (L.Core ∪ ⋃ j ∈ Finset.range m, simIter L.E L.k j '' L.T0) :=
      (L.hCore_compact.union ((Finset.finite_toSet _).isCompact_biUnion fun j _ =>
        L.hT0_compact.image (continuous_simIter L.E L.k j))).isClosed
    have hcl2 : IsClosed (simIter L.E L.k m '' L.T0) :=
      (L.hT0_compact.image (continuous_simIter L.E L.k m)).isClosed
    exact continuousOn_union_of_isClosed' hcl1 hcl2 ih (L.hR_continuousOn_layer m)

/-- **右臂全集连续性定理**：`ContinuousOn hR (rightArm Core T0 E k)`。 -/
theorem hR_continuousOn : ContinuousOn L.hR L.RSet := by
  intro z hz
  by_cases hzE : z = L.E
  · rw [hzE]
    exact L.hR_continuousWithinAt_E
  · have hρ : 0 < dist L.E z := dist_pos.mpr (Ne.symm hzE)
    -- 取 N 使 k^N * max rMax 0 < dist E z / 2
    have hpow_tend : Tendsto (fun n : ℕ => L.k ^ n * max L.rMax 0) atTop (𝓝 0) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one L.hk0.le L.hk1).mul_const (max L.rMax 0)
      simpa using h
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hpow_tend (dist L.E z / 2) (half_pos hρ)
    have hkN : L.k ^ N * max L.rMax 0 < dist L.E z / 2 := by
      have h := hN N le_rfl
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (pow_nonneg L.hk0.le N) (le_max_right _ _))] at h
      exact h
    let F_N := L.Core ∪ ⋃ j ∈ Finset.range N, simIter L.E L.k j '' L.T0
    -- 在 ball z (dist E z / 2) 内，RSet 落在 F_N 中
    have hloc : ∀ y ∈ L.RSet, dist y z < dist L.E z / 2 → y ∈ F_N := by
      intro y hy hdyz
      rcases hy with (hC | hU) | hE
      · exact Or.inl hC
      · rw [mem_iUnion] at hU
        obtain ⟨j, w, hw, rfl⟩ := hU
        by_cases hj : j < N
        · exact Or.inr (mem_biUnion (Finset.mem_range.mpr hj) ⟨w, hw, rfl⟩)
        · exfalso
          have hj_ge : N ≤ j := Nat.le_of_not_lt hj
          have hdist_Ey : dist L.E (simIter L.E L.k j w) < dist L.E z / 2 := by
            rw [simIter_dist_fix L.hk0.le j w]
            have h1 : L.k ^ j ≤ L.k ^ N := pow_le_pow_of_le_one L.hk0.le L.hk1.le hj_ge
            have h2 : dist L.E w ≤ max L.rMax 0 := le_trans (L.hT0_max w hw) (le_max_left _ _)
            exact lt_of_le_of_lt (mul_le_mul h1 h2 dist_nonneg (pow_nonneg L.hk0.le N)) hkN
          have htri : dist L.E z ≤ dist L.E (simIter L.E L.k j w) + dist (simIter L.E L.k j w) z :=
            dist_triangle _ _ _
          linarith
      · rw [mem_singleton_iff] at hE
        rw [hE] at hdyz
        linarith
    have hzF : z ∈ F_N := hloc z hz (by rw [dist_self]; exact half_pos hρ)
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousWithinAt_iff.mp (L.hR_continuousOn_finite_prefix N z hzF) ε hε
    refine ⟨min δ (dist L.E z / 2), lt_min hδ (half_pos hρ), ?_⟩
    intro y hy hdist
    have hyF : y ∈ F_N := hloc y hy (lt_of_lt_of_le hdist (min_le_right _ _))
    exact hcont hyF (lt_of_lt_of_le hdist (min_le_left _ _))

/-- **双臂全集连续性定理（含两端点 `E` 与 `mirrorX E` 连续性）**：
    `ContinuousOn hF (fullConfig Core T0 E k)`。 -/
theorem hF_continuousOn : ContinuousOn L.hF L.KSet := by
  have hclR : IsClosed L.RSet := L.isCompact_RSet.isClosed
  have hclL : IsClosed (mirrorX '' L.RSet) := (L.isCompact_RSet.image continuous_mirrorX).isClosed
  have hcR : ContinuousOn L.hF L.RSet := L.hR_continuousOn.congr fun z hz => L.hF_on_right hz
  have hcL : ContinuousOn L.hF (mirrorX '' L.RSet) := by
    have hmaps : MapsTo mirrorX (mirrorX '' L.RSet) L.RSet := by
      rintro _ ⟨w, hw, rfl⟩
      rwa [mirrorX_involutive]
    have hcomp : ContinuousOn (fun z => -L.hR (mirrorX z)) (mirrorX '' L.RSet) :=
      (L.hR_continuousOn.comp continuous_mirrorX.continuousOn hmaps).neg
    refine hcomp.congr ?_
    rintro _ ⟨w, hw, rfl⟩
    dsimp only
    rw [L.hF_on_left hw, mirrorX_involutive]
  exact continuousOn_union_of_isClosed' hclR hclL hcR hcL

/-- 右终点连续与左终点连续的显式推论。 -/
theorem hF_continuousWithinAt_ends :
    ContinuousWithinAt L.hF L.KSet L.E ∧
    ContinuousWithinAt L.hF L.KSet (mirrorX L.E) :=
  ⟨L.hF_continuousOn L.E (Or.inl (Or.inr (mem_singleton L.E))),
   L.hF_continuousOn (mirrorX L.E) (Or.inr ⟨L.E, Or.inr (mem_singleton L.E), rfl⟩)⟩

/-- **两端精确校准定理**：一旦 `P_star = U * E 0`（由 `Lean13E_Calibration.exact_calibration_of_stripODE`
    从 ODE 与收缩关系推出），立得 `hF E - hF (mirrorX E) = U * dist (mirrorX E) E`。 -/
theorem hF_endpoint_calibration {U : ℝ} (hcal : L.P_star = U * L.E 0) :
    L.hF L.E - L.hF (mirrorX L.E) = U * dist (mirrorX L.E) L.E := by
  rw [L.hF_at_ends.1, L.hF_at_ends.2, dist_mirrorX_self L.hEx_pos.le, hcal]
  ring

end SelfSimLabelSpec

/-! ## 第四部分：实际几何片段实例化（中央弧、条带上下轨、换向圆弧、保护射线闭包与额外点） -/

/-! ### 4.1 通用紧单射参数化标签与两紧集粘贴 -/

/-- 给定参数化 `γ : ℝ → P` 与标量标签 `ℓ : ℝ → ℝ` 在集合 `I` 上的像标签函数。 -/
def paramPieceLabel (I : Set ℝ) (γ : ℝ → P) (ℓ : ℝ → ℝ) (z : P) : ℝ :=
  if h : ∃ t ∈ I, γ t = z then ℓ h.choose else 0

theorem paramPieceLabel_apply {I : Set ℝ} {γ : ℝ → P} {ℓ : ℝ → ℝ}
    (hinj : InjOn γ I) {t : ℝ} (ht : t ∈ I) :
    paramPieceLabel I γ ℓ (γ t) = ℓ t := by
  unfold paramPieceLabel
  have hex : ∃ s ∈ I, γ s = γ t := ⟨t, ht, rfl⟩
  simp only [hex, ↓reduceDIte]
  have hEq : hex.choose = t := hinj hex.choose_spec.1 ht hex.choose_spec.2
  rw [hEq]

/-- **紧单射参数化片段连续性定理**：
    若 `I` 紧、`γ` 在 `I` 上连续单射、`ℓ` 在 `I` 上连续，则 `γ '' I` 紧且
    `paramPieceLabel I γ ℓ` 在 `γ '' I` 上连续！ -/
theorem paramPieceLabel_isCompact_and_continuousOn {I : Set ℝ} {γ : ℝ → P} {ℓ : ℝ → ℝ}
    (hI : IsCompact I) (hγ_cont : ContinuousOn γ I) (hinj : InjOn γ I)
    (hℓ_cont : ContinuousOn ℓ I) :
    IsCompact (γ '' I) ∧ ContinuousOn (paramPieceLabel I γ ℓ) (γ '' I) := by
  refine ⟨hI.image_of_continuousOn hγ_cont, ?_⟩
  rintro _ ⟨t₀, ht₀, rfl⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hseq : ∀ n : ℕ, ∃ t ∈ I,
      dist (γ t) (γ t₀) < (1 : ℝ) / (n + 1) ∧
      ε ≤ dist (paramPieceLabel I γ ℓ (γ t)) (paramPieceLabel I γ ℓ (γ t₀)) := by
    intro n
    obtain ⟨y, ⟨t, ht, rfl⟩, hd, hfar⟩ := hnot (1 / (n + 1 : ℝ)) (by positivity)
    exact ⟨t, ht, hd, hfar⟩
  let u : ℕ → ℝ := fun n => (hseq n).choose
  have hu_mem : ∀ n : ℕ, u n ∈ I := fun n => (hseq n).choose_spec.1
  have hu_dist : ∀ n : ℕ, dist (γ (u n)) (γ t₀) < 1 / (n + 1 : ℝ) := fun n =>
    (hseq n).choose_spec.2.1
  have hu_far : ∀ n : ℕ, ε ≤ dist (ℓ (u n)) (ℓ t₀) := fun n => by
    have h := (hseq n).choose_spec.2.2
    rwa [paramPieceLabel_apply hinj (hu_mem n), paramPieceLabel_apply hinj ht₀] at h
  obtain ⟨t₁, ht₁, φ, hφ_mono, hφ_tend⟩ := hI.tendsto_subseq hu_mem
  -- γ (u (φ n)) 同时趋于 γ t₁ 与 γ t₀
  have hγ_t1 : Tendsto (fun n => γ (u (φ n))) atTop (𝓝 (γ t₁)) :=
    (hγ_cont t₁ ht₁).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hφ_tend (Eventually.of_forall fun n => hu_mem (φ n)))
  have hγ_t0 : Tendsto (fun n => γ (u (φ n))) atTop (𝓝 (γ t₀)) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
    refine ⟨N, fun n hn => ?_⟩
    have h1 : (N : ℝ) + 1 ≤ (φ n : ℝ) + 1 := by
      have : N ≤ φ n := le_trans hn (hφ_mono.id_le n)
      exact_mod_cast Nat.add_le_add_right this 1
    have h2 : (1 : ℝ) / ((φ n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) h1
    exact lt_of_lt_of_le (hu_dist (φ n)) (le_trans h2 hN.le)
  have ht_eq : t₁ = t₀ := hinj ht₁ ht₀ (tendsto_nhds_unique hγ_t1 hγ_t0)
  rw [ht_eq] at hφ_tend
  have hℓ_tend : Tendsto (fun n => ℓ (u (φ n))) atTop (𝓝 (ℓ t₀)) :=
    (hℓ_cont t₀ ht₀).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hφ_tend (Eventually.of_forall fun n => hu_mem (φ n)))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hℓ_tend ε hε
  linarith [hN N le_rfl, hu_far (φ N)]

/-- 两紧集粘贴标签：若 `hA`、`hB` 分别在紧集 `A`、`B` 上连续且在 `A ∩ B` 上一致，
    则粘贴函数在 `A ∪ B` 上连续且在各自片段上保持原值。 -/
def unionPieceLabel (A : Set P) (hA hB : P → ℝ) (z : P) : ℝ :=
  if z ∈ A then hA z else hB z

theorem unionPieceLabel_props {A B : Set P} {hA hB : P → ℝ}
    (hAc : IsCompact A) (hBc : IsCompact B)
    (hcA : ContinuousOn hA A) (hcB : ContinuousOn hB B)
    (hagree : ∀ z ∈ A, z ∈ B → hA z = hB z) :
    IsCompact (A ∪ B) ∧
    (∀ z ∈ A, unionPieceLabel A hA hB z = hA z) ∧
    (∀ z ∈ B, unionPieceLabel A hA hB z = hB z) ∧
    ContinuousOn (unionPieceLabel A hA hB) (A ∪ B) := by
  have h1 : ∀ z ∈ A, unionPieceLabel A hA hB z = hA z := fun z hz => by
    simp [unionPieceLabel, hz]
  have h2 : ∀ z ∈ B, unionPieceLabel A hA hB z = hB z := fun z hz => by
    unfold unionPieceLabel
    by_cases hzA : z ∈ A
    · simp only [hzA, ↓reduceIte]; exact hagree z hzA hz
    · simp only [hzA, ↓reduceIte]
  refine ⟨hAc.union hBc, h1, h2,
    SelfSimLabelSpec.continuousOn_union_of_isClosed' hAc.isClosed hBc.isClosed
      (hcA.congr h1) (hcB.congr h2)⟩

/-! ### 4.2 片段 1：中央右半弧 `centralRightArc X`（对齐 `GlobalEmptyCircle.cArc`） -/

/-- 中央右半弧参数化 `u ↦ e(π/2 - 2 X u)`（`u ∈ [0, 1]`）。 -/
def centralArcPt (X u : ℝ) : P := unitVec (Real.pi / 2 - 2 * X * u)

/-- 中央右半弧弧长标签 `u ↦ 2 X u`。 -/
def centralArcLabel (X u : ℝ) : ℝ := 2 * X * u

theorem centralArcPt_eq_cArc (X u : ℝ) : centralArcPt X u = cArc X u := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [centralArcPt, cArc, unitVec]

theorem centralArcPt_zero (X : ℝ) : centralArcPt X 0 = vec2 0 1 := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [centralArcPt, unitVec, Real.cos_pi_div_two, Real.sin_pi_div_two]

theorem centralArcPt_one (X : ℝ) : centralArcPt X 1 = centralC X := by
  simp [centralArcPt, centralC]

theorem centralArcPt_continuous (X : ℝ) : Continuous (centralArcPt X) := by
  have h1 : Continuous (fun u : ℝ => Real.pi / 2 - 2 * X * u) :=
    continuous_const.sub (continuous_const.mul continuous_id)
  have hu : Continuous unitVec :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_unitVec x).continuousAt
  exact hu.comp h1

theorem centralArcPt_injOn {X : ℝ} (hX0 : 0 < X) (hXpi : 2 * X < Real.pi) :
    InjOn (centralArcPt X) (Icc 0 1) := by
  intro u₁ hu₁ u₂ hu₂ heq
  have h1 := congrArg (fun p : P => p 1) heq
  simp only [centralArcPt, unitVec_one, Real.sin_pi_div_two_sub] at h1
  have hθ1 : 2 * X * u₁ ∈ Icc 0 Real.pi := ⟨by nlinarith [hu₁.1], by nlinarith [hu₁.2]⟩
  have hθ2 : 2 * X * u₂ ∈ Icc 0 Real.pi := ⟨by nlinarith [hu₂.1], by nlinarith [hu₂.2]⟩
  have hmul : 2 * X * u₁ = 2 * X * u₂ := Real.injOn_cos hθ1 hθ2 h1
  nlinarith

theorem centralArcPt_x_nonneg {X u : ℝ} (hX0 : 0 < X) (hXpi : 2 * X < Real.pi)
    (hu : u ∈ Icc 0 1) : 0 ≤ centralArcPt X u 0 := by
  simp only [centralArcPt, unitVec_zero, Real.cos_pi_div_two_sub]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hu.1]) (by nlinarith [hu.2])

/-- 中央右半弧紧性、连续标签与端点（`i = (0, 1)` 处为 `0`，`C` 处为 `2 X`）验证。 -/
theorem centralArc_piece_props {X : ℝ} (hX0 : 0 < X) (hXpi : 2 * X < Real.pi) :
    let A := centralArcPt X '' Icc 0 1
    let hA := paramPieceLabel (Icc 0 1) (centralArcPt X) (centralArcLabel X)
    A = cArc X '' Icc 0 1 ∧
    IsCompact A ∧
    ContinuousOn hA A ∧
    hA (vec2 0 1) = 0 ∧
    hA (centralC X) = 2 * X := by
  intro A hA
  have hfun : centralArcPt X = cArc X := funext (centralArcPt_eq_cArc X)
  have hinj := centralArcPt_injOn hX0 hXpi
  have hlab_cont : Continuous (centralArcLabel X) := by
    unfold centralArcLabel
    exact continuous_const.mul continuous_id
  have hcp := paramPieceLabel_isCompact_and_continuousOn (ℓ := centralArcLabel X) isCompact_Icc
    (centralArcPt_continuous X).continuousOn hinj hlab_cont.continuousOn
  refine ⟨by dsimp only [A]; rw [hfun], hcp.1, hcp.2, ?_, ?_⟩
  · dsimp only [hA]
    rw [← centralArcPt_zero X, paramPieceLabel_apply hinj ⟨le_rfl, zero_le_one⟩]
    simp [centralArcLabel]
  · dsimp only [hA]
    rw [← centralArcPt_one X, paramPieceLabel_apply hinj ⟨zero_le_one, le_rfl⟩]
    simp [centralArcLabel]

/-! ### 4.3 片段 2：条带上下轨 `S.rail 1` / `S.rail (-1)`（自动单射连续与衔接验证） -/

/-- 由 `SameStrip.rail_ne_of_ne` 自动导出任意子闭区间 `[a, b] ⊆ [S.lo, S.hi]` 上轨道单射。 -/
theorem strip_rail_injOn (S : StripData) {σ a b : ℝ} (hσ : σ ^ 2 = 1)
    (hsub : Icc a b ⊆ Icc S.lo S.hi) :
    InjOn (S.rail σ) (Icc a b) := by
  intro g₁ hg₁ g₂ hg₂ heq
  by_contra hne
  exact S.rail_ne_of_ne hσ (hsub hg₁) (hsub hg₂) hne heq

/-- 条带上下轨紧性、弧长标签连续性与衔接点（`-X, H, G`）值定理。 -/
theorem strip_rail_piece_props (S : StripData) {X a b : ℝ}
    (hlo : S.lo < a) (hhi : b < S.hi) (hX_mem : -X ∈ Icc S.lo S.hi) :
    let u := S.arcLen 1 (-X)
    let v := S.arcLen (-1) (-X)
    let hTop := paramPieceLabel (Icc a b) (S.rail 1) (labelTop X u)
    let hBot := paramPieceLabel (Icc a b) (S.rail (-1)) (labelBot v)
    IsCompact (S.rail 1 '' Icc a b) ∧
    ContinuousOn hTop (S.rail 1 '' Icc a b) ∧
    (∀ g ∈ Icc a b, hTop (S.rail 1 g) = labelTop X u g) ∧
    IsCompact (S.rail (-1) '' Icc a b) ∧
    ContinuousOn hBot (S.rail (-1) '' Icc a b) ∧
    (∀ g ∈ Icc a b, hBot (S.rail (-1) g) = labelBot v g) := by
  intro u v hTop hBot
  have hsub : Icc a b ⊆ Icc S.lo S.hi := fun g hg => ⟨hlo.le.trans hg.1, hg.2.trans hhi.le⟩
  have hsub_oo : Icc a b ⊆ Ioo S.lo S.hi := fun g hg => ⟨lt_of_lt_of_le hlo hg.1, lt_of_le_of_lt hg.2 hhi⟩
  have hu_cont : ContinuousOn (labelTop X u) (Icc a b) := fun g hg =>
    ((S.hasDerivAt_arcLen hX_mem (hsub_oo hg)).const_add (2 * X)).continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn (labelBot v) (Icc a b) := fun g hg =>
    (S.hasDerivAt_arcLen hX_mem (hsub_oo hg)).continuousAt.continuousWithinAt
  have hinj1 := strip_rail_injOn S (by norm_num : (1 : ℝ) ^ 2 = 1) hsub
  have hinj2 := strip_rail_injOn S (by norm_num : (-1 : ℝ) ^ 2 = 1) hsub
  have h1 := paramPieceLabel_isCompact_and_continuousOn isCompact_Icc
    ((S.rail_continuousOn (by norm_num : (1 : ℝ) ^ 2 = 1)).mono hsub) hinj1 hu_cont
  have h2 := paramPieceLabel_isCompact_and_continuousOn isCompact_Icc
    ((S.rail_continuousOn (by norm_num : (-1 : ℝ) ^ 2 = 1)).mono hsub) hinj2 hv_cont
  exact ⟨h1.1, h1.2, fun g hg => paramPieceLabel_apply hinj1 hg,
    h2.1, h2.2, fun g hg => paramPieceLabel_apply hinj2 hg⟩

/-! ### 4.4 片段 3：换向圆弧 `switchArc`（单射、紧性、连续标签与 `B`/`W` 衔接） -/

def switchArcPt (O_star : P) (r_star θ : ℝ) : P :=
  O_star + r_star • unitVec θ

def switchArcLabel (hB r_star G D θ : ℝ) : ℝ :=
  hB + r_star * (θ - (G - D))

/-- 当角区间宽度 `< 2π` 且 `r_* > 0` 时，圆弧参数化严格单射。 -/
theorem switchArcPt_injOn {O_star : P} {r_star a b : ℝ}
    (hr : 0 < r_star) (hwidth : b - a < 2 * Real.pi) :
    InjOn (switchArcPt O_star r_star) (Icc a b) := by
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  unfold switchArcPt at heq
  have hsub : r_star • unitVec θ₁ = r_star • unitVec θ₂ := add_left_cancel heq
  have hu : unitVec θ₁ = unitVec θ₂ := smul_right_injective P hr.ne' hsub
  have hcos : Real.cos θ₁ = Real.cos θ₂ := congrArg (fun p : P => p 0) hu
  have hsin : Real.sin θ₁ = Real.sin θ₂ := congrArg (fun p : P => p 1) hu
  have hcos_sub : Real.cos (θ₁ - θ₂) = 1 := by
    rw [Real.cos_sub, hcos, hsin]
    have h := Real.sin_sq_add_cos_sq θ₂
    nlinarith
  have hbound : |θ₁ - θ₂| < 2 * Real.pi := by
    rw [abs_lt]
    constructor <;> linarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2]
  by_contra hne
  have hpos : 0 < |θ₁ - θ₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hcos_abs : Real.cos |θ₁ - θ₂| = 1 := by
    rcases le_total 0 (θ₁ - θ₂) with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.cos_neg]; exact hcos_sub
  rcases le_total |θ₁ - θ₂| Real.pi with hle | hge
  · have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.le, hle⟩ hpos
    rw [Real.cos_zero, hcos_abs] at hlt
    linarith
  · let u := 2 * Real.pi - |θ₁ - θ₂|
    have hu_pos : 0 < u := by dsimp [u]; linarith
    have hu_le : u ≤ Real.pi := by dsimp [u]; linarith
    have hcos_u : Real.cos u = 1 := by
      dsimp [u]
      rw [Real.cos_two_pi_sub, hcos_abs]
    have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hu_pos.le, hu_le⟩ hu_pos
    rw [Real.cos_zero, hcos_u] at hlt
    linarith

/-- 换向圆弧紧性、连续标签与端点 `B`（标签 `h_B`）/`W`（标签 `h_W`）精确衔接定理。 -/
theorem switchArc_piece_props {O : ℝ → P} {r ξ : ℝ → ℝ} {G D α H hB : ℝ}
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
    let hArc := paramPieceLabel I (switchArcPt O_star r_star) (switchArcLabel hB r_star G D)
    IsCompact (switchArcPt O_star r_star '' I) ∧
    ContinuousOn hArc (switchArcPt O_star r_star '' I) ∧
    switchArcPt O_star r_star (G - D) = B ∧
    switchArcPt O_star r_star (-H - α) = W ∧
    hArc B = hB ∧
    hArc W = switchExitLabel hB r_star D α := by
  intro T B r_star O_star W I hArc
  have hsinD : 0 < Real.sin D := Real.sin_pos_of_pos_of_lt_pi hD_pos (by linarith [Real.pi_pos])
  have hr_star_pos : 0 < r_star := by dsimp [r_star, switchRadius]; positivity
  have hlen : (-H - α) - (G - D) = 2 * (D - α) := switch_arc_angle_len hH
  have hwidth : (-H - α) - (G - D) < 2 * Real.pi := by linarith [Real.pi_pos]
  have hle : G - D ≤ -H - α := by linarith
  have hinj := switchArcPt_injOn (O_star := O_star) hr_star_pos hwidth
  have hpt_cont : Continuous (switchArcPt O_star r_star) :=
    continuous_const.add
      ((continuous_iff_continuousAt.mpr fun x => (hasDerivAt_unitVec x).continuousAt).const_smul r_star)
  have hlab_cont : Continuous (switchArcLabel hB r_star G D) :=
    continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
  have hcp := paramPieceLabel_isCompact_and_continuousOn isCompact_Icc hpt_cont.continuousOn hinj
    hlab_cont.continuousOn
  have hB_eq : switchArcPt O_star r_star (G - D) = B := switch_entry_B_eq hsinD.ne' hξG
  have hW_eq : switchArcPt O_star r_star (-H - α) = W := rfl
  refine ⟨hcp.1, hcp.2, hB_eq, hW_eq, ?_, ?_⟩
  · dsimp only [hArc, I]
    rw [← hB_eq, paramPieceLabel_apply hinj ⟨le_rfl, hle⟩]
    simp [switchArcLabel]
  · dsimp only [hArc, I]
    rw [← hW_eq, paramPieceLabel_apply hinj ⟨hle, le_rfl⟩]
    unfold switchArcLabel switchExitLabel
    rw [hlen]
    ring

/-! ### 4.5 片段 4：保护射线闭包 `guardRaySet` 与 `guardRayLabel`（含轴向列 `Z`） -/

/-- 第 `l` 号保护点 `q_l = q + w ρ^{-l} e(θ)`。 -/
def guardRayPt (q : P) (θ w ρ : ℝ) (l : ℕ) : P :=
  q + (w * (ρ ^ l)⁻¹) • unitVec θ

/-- 保护射线闭包：`{q} ∪ {q_l | l ∈ ℕ}`。 -/
def guardRaySet (q : P) (θ w ρ : ℝ) : Set P :=
  {q} ∪ range (guardRayPt q θ w ρ)

/-- 保护射线标签：`q ↦ h_q`，`q_l ↦ h_q + w ρ^{-l} σ_l`。 -/
def guardRayLabel (q : P) (hq θ w ρ : ℝ) (σ : ℕ → ℝ) (z : P) : ℝ :=
  if h : ∃ l : ℕ, guardRayPt q θ w ρ l = z then
    hq + w * (ρ ^ h.choose)⁻¹ * σ h.choose
  else hq

theorem guardRayPt_dist (q : P) (θ : ℝ) {w ρ : ℝ} (hw : 0 < w) (hρ : 1 < ρ) (l : ℕ) :
    dist (guardRayPt q θ w ρ l) q = w * (ρ ^ l)⁻¹ := by
  unfold guardRayPt
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hw.le (inv_nonneg.mpr (pow_nonneg (by linarith) l)))]

theorem guardRayPt_ne_base (q : P) (θ : ℝ) {w ρ : ℝ} (hw : 0 < w) (hρ : 1 < ρ) (l : ℕ) :
    guardRayPt q θ w ρ l ≠ q := by
  intro heq
  have h := guardRayPt_dist q θ hw hρ l
  rw [heq, dist_self] at h
  have hpos : 0 < w * (ρ ^ l)⁻¹ := mul_pos hw (inv_pos.mpr (pow_pos (by linarith) l))
  linarith

theorem guardRayPt_injective (q : P) (θ : ℝ) {w ρ : ℝ} (hw : 0 < w) (hρ : 1 < ρ) :
    Function.Injective (guardRayPt q θ w ρ) := by
  intro l₁ l₂ heq
  have h1 := guardRayPt_dist q θ hw hρ l₁
  have h2 := guardRayPt_dist q θ hw hρ l₂
  rw [heq] at h1
  have hinv : (ρ ^ l₁)⁻¹ = (ρ ^ l₂)⁻¹ := mul_left_cancel₀ hw.ne' (h1.symm.trans h2)
  have hpow : ρ ^ l₁ = ρ ^ l₂ := inv_injective hinv
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (pow_lt_pow_right₀ hρ hlt).ne hpow
  · exact (pow_lt_pow_right₀ hρ hgt).ne hpow.symm

theorem guardRayPt_tendsto (q : P) (θ : ℝ) {w ρ : ℝ} (hw : 0 < w) (hρ : 1 < ρ) :
    Tendsto (guardRayPt q θ w ρ) atTop (𝓝 q) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hinv_lt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have hinv_nn : 0 ≤ ρ⁻¹ := inv_nonneg.mpr (by linarith)
  have htend : Tendsto (fun l : ℕ => w * (ρ⁻¹) ^ l) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nn hinv_lt).const_mul w
    simpa using h
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ε hε
  refine ⟨N, fun l hl => ?_⟩
  rw [guardRayPt_dist q θ hw hρ l, ← inv_pow]
  have h := hN l hl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hw.le (pow_nonneg hinv_nn l))] at h
  exact h

/-- 保护射线闭包紧性、基点与射线点标签精确值及连续性定理。 -/
theorem guardRay_piece_props (q : P) (hq θ : ℝ) {w ρ : ℝ} {σ : ℕ → ℝ}
    (hw : 0 < w) (hρ : 1 < ρ) (hσ_bdd : ∃ M ≥ 0, ∀ l : ℕ, |σ l| ≤ M) :
    IsCompact (guardRaySet q θ w ρ) ∧
    guardRayLabel q hq θ w ρ σ q = hq ∧
    (∀ l : ℕ, guardRayLabel q hq θ w ρ σ (guardRayPt q θ w ρ l) = hq + w * (ρ ^ l)⁻¹ * σ l) ∧
    ContinuousOn (guardRayLabel q hq θ w ρ σ) (guardRaySet q θ w ρ) := by
  have hbase : guardRayLabel q hq θ w ρ σ q = hq := by
    unfold guardRayLabel
    have hnot : ¬ ∃ l : ℕ, guardRayPt q θ w ρ l = q := fun ⟨l, hl⟩ =>
      guardRayPt_ne_base q θ hw hρ l hl
    simp only [hnot, ↓reduceDIte]
  have hpt : ∀ l : ℕ, guardRayLabel q hq θ w ρ σ (guardRayPt q θ w ρ l) =
      hq + w * (ρ ^ l)⁻¹ * σ l := by
    intro l
    unfold guardRayLabel
    have hex : ∃ l' : ℕ, guardRayPt q θ w ρ l' = guardRayPt q θ w ρ l := ⟨l, rfl⟩
    simp only [hex, ↓reduceDIte]
    have hEq : hex.choose = l := guardRayPt_injective q θ hw hρ hex.choose_spec
    rw [hEq]
  have hcomp : IsCompact (guardRaySet q θ w ρ) := by
    have hset : guardRaySet q θ w ρ = insert q (range (guardRayPt q θ w ρ)) := by
      ext x; simp [guardRaySet]
    rw [hset]
    exact (guardRayPt_tendsto q θ hw hρ).isCompact_insert_range
  have hcont : ContinuousOn (guardRayLabel q hq θ w ρ σ) (guardRaySet q θ w ρ) := by
    intro z hz
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    rcases hz with hq_eq | ⟨l₀, rfl⟩
    · rw [mem_singleton_iff] at hq_eq
      rw [hq_eq, hbase]
      obtain ⟨M, hM0, hM⟩ := hσ_bdd
      have hinv_lt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
      have hinv_nn : 0 ≤ ρ⁻¹ := inv_nonneg.mpr (by linarith)
      by_cases hM_zero : M = 0
      · refine ⟨1, zero_lt_one, fun y hy _ => ?_⟩
        rcases hy with hyq | ⟨l, rfl⟩
        · rw [mem_singleton_iff.mp hyq, hbase, dist_self]; exact hε
        · rw [hpt l, Real.dist_eq]
          have hσ0 : σ l = 0 := abs_nonpos_iff.mp (by linarith [hM l])
          rw [hσ0, mul_zero, add_zero, sub_self, abs_zero]
          exact hε
      · have hM_pos : 0 < M := lt_of_le_of_ne hM0 (Ne.symm hM_zero)
        refine ⟨ε / M, div_pos hε hM_pos, fun y hy hdist => ?_⟩
        rcases hy with hyq | ⟨l, rfl⟩
        · rw [mem_singleton_iff.mp hyq, hbase, dist_self]; exact hε
        · rw [hpt l, Real.dist_eq, add_sub_cancel_left, abs_mul,
            abs_of_nonneg (mul_nonneg hw.le (inv_nonneg.mpr (pow_nonneg (by linarith) l)))]
          have hd := guardRayPt_dist q θ hw hρ l
          rw [← hd]
          calc
            dist (guardRayPt q θ w ρ l) q * |σ l|
                ≤ dist (guardRayPt q θ w ρ l) q * M :=
                  mul_le_mul_of_nonneg_left (hM l) dist_nonneg
            _ < (ε / M) * M := mul_lt_mul_of_pos_right hdist hM_pos
            _ = ε := div_mul_cancel₀ ε hM_pos.ne'
    · -- 射线点 q_{l₀} 是孤立点
      let δ := (w * (ρ ^ (l₀ + 1))⁻¹) * (ρ - 1) / 2
      have hδ_pos : 0 < δ := by
        dsimp [δ]
        have hρ_pos : 0 < ρ := by linarith
        have hρ_sub : 0 < ρ - 1 := by linarith
        positivity
      have hδ_lt : w * (ρ ^ (l₀ + 1))⁻¹ * (ρ - 1) / 2 < w * (ρ ^ (l₀ + 1))⁻¹ * (ρ - 1) := by
        dsimp only [δ] at hδ_pos
        linarith
      refine ⟨δ, hδ_pos, fun y hy hdist => ?_⟩
      -- 证明 y 必等于 q_{l₀}
      have hy_eq : y = guardRayPt q θ w ρ l₀ := by
        rcases hy with hyq | ⟨l, rfl⟩
        · exfalso
          rw [mem_singleton_iff.mp hyq, dist_comm, guardRayPt_dist q θ hw hρ l₀] at hdist
          dsimp only [δ] at hdist
          have hρ_pos : 0 < ρ := by linarith
          have h1 : w * (ρ ^ (l₀ + 1))⁻¹ * (ρ - 1) < w * (ρ ^ l₀)⁻¹ := by
            rw [pow_succ, mul_inv]
            have hmul : w * ((ρ ^ l₀)⁻¹ * ρ⁻¹) * (ρ - 1) = w * (ρ ^ l₀)⁻¹ * (1 - ρ⁻¹) := by
              field_simp [hρ_pos.ne']
            rw [hmul]
            have hpos : 0 < w * (ρ ^ l₀)⁻¹ := mul_pos hw (inv_pos.mpr (pow_pos hρ_pos l₀))
            nlinarith [inv_pos.mpr hρ_pos]
          linarith
        · by_contra hne
          have hl_ne : l ≠ l₀ := fun h => hne (congrArg _ h)
          have hdist_eq : dist (guardRayPt q θ w ρ l) (guardRayPt q θ w ρ l₀) =
              |w * (ρ ^ l)⁻¹ - w * (ρ ^ l₀)⁻¹| := by
            unfold guardRayPt
            rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, norm_unitVec, mul_one,
              Real.norm_eq_abs]
          rw [hdist_eq] at hdist
          dsimp only [δ] at hdist
          have hρ_pos : 0 < ρ := by linarith
          rcases lt_or_gt_of_ne hl_ne with hlt | hgt
          · have hge : l + 1 ≤ l₀ := hlt
            have hpow_le : ρ ^ (l + 1) ≤ ρ ^ l₀ := pow_le_pow_right₀ hρ.le hge
            have hdiff : w * (ρ ^ l₀)⁻¹ * (ρ - 1) ≤ w * (ρ ^ l)⁻¹ - w * (ρ ^ l₀)⁻¹ := by
              have hinv_le : (ρ ^ l₀)⁻¹ ≤ (ρ ^ (l + 1))⁻¹ :=
                inv_anti₀ (pow_pos hρ_pos (l + 1)) hpow_le
              have hρ_eq : (ρ ^ (l + 1))⁻¹ * ρ = (ρ ^ l)⁻¹ := by
                rw [pow_succ, mul_inv]; field_simp [hρ_pos.ne']
              have : (ρ ^ l₀)⁻¹ * ρ ≤ (ρ ^ l)⁻¹ := by
                calc (ρ ^ l₀)⁻¹ * ρ ≤ (ρ ^ (l + 1))⁻¹ * ρ := mul_le_mul_of_nonneg_right hinv_le hρ_pos.le
                _ = (ρ ^ l)⁻¹ := hρ_eq
              nlinarith
            have habs : w * (ρ ^ l)⁻¹ - w * (ρ ^ l₀)⁻¹ ≤ |w * (ρ ^ l)⁻¹ - w * (ρ ^ l₀)⁻¹| :=
              le_abs_self _
            have h1 : w * (ρ ^ (l₀ + 1))⁻¹ ≤ w * (ρ ^ l₀)⁻¹ :=
              mul_le_mul_of_nonneg_left
                (inv_anti₀ (pow_pos hρ_pos l₀) (pow_le_pow_right₀ hρ.le (Nat.le_succ l₀))) hw.le
            have h2 : w * (ρ ^ (l₀ + 1))⁻¹ * (ρ - 1) ≤ w * (ρ ^ l₀)⁻¹ * (ρ - 1) :=
              mul_le_mul_of_nonneg_right h1 (by linarith)
            linarith
          · have hge : l₀ + 1 ≤ l := hgt
            have hpow_le : ρ ^ (l₀ + 1) ≤ ρ ^ l := pow_le_pow_right₀ hρ.le hge
            have hinv_le : (ρ ^ l)⁻¹ ≤ (ρ ^ (l₀ + 1))⁻¹ :=
              inv_anti₀ (pow_pos hρ_pos (l₀ + 1)) hpow_le
            have hdiff : w * (ρ ^ (l₀ + 1))⁻¹ * (ρ - 1) ≤ w * (ρ ^ l₀)⁻¹ - w * (ρ ^ l)⁻¹ := by
              have hρ_eq : (ρ ^ (l₀ + 1))⁻¹ * ρ = (ρ ^ l₀)⁻¹ := by
                rw [pow_succ, mul_inv]; field_simp [hρ_pos.ne']
              nlinarith
            have habs : w * (ρ ^ l₀)⁻¹ - w * (ρ ^ l)⁻¹ ≤ |w * (ρ ^ l)⁻¹ - w * (ρ ^ l₀)⁻¹| := by
              rw [abs_sub_comm]; exact le_abs_self _
            linarith
      rw [hy_eq, dist_self]
      exact hε
  exact ⟨hcomp, hbase, hpt, hcont⟩

/-- 轴向保护列 `Z`（基点 `Z = (0, -1)`，方向 `-π/2`，零斜率 `σ ≡ 0`）：
    整列严格位于虚轴 `z 0 = 0` 且标签恒为 `0`。 -/
theorem axial_Z_ray_props {w ρ : ℝ} (hw : 0 < w) (hρ : 1 < ρ) :
    IsCompact (guardRaySet centralZ (-(Real.pi / 2)) w ρ) ∧
    (∀ z ∈ guardRaySet centralZ (-(Real.pi / 2)) w ρ, z 0 = 0) ∧
    (∀ z ∈ guardRaySet centralZ (-(Real.pi / 2)) w ρ,
      guardRayLabel centralZ 0 (-(Real.pi / 2)) w ρ (fun _ => 0) z = 0) ∧
    ContinuousOn (guardRayLabel centralZ 0 (-(Real.pi / 2)) w ρ (fun _ => 0))
      (guardRaySet centralZ (-(Real.pi / 2)) w ρ) := by
  have hprops := guardRay_piece_props centralZ 0 (-(Real.pi / 2)) hw hρ
    (σ := fun _ => 0) ⟨0, le_rfl, fun _ => by simp⟩
  refine ⟨hprops.1, ?_, ?_, hprops.2.2.2⟩
  · intro z hz
    rcases hz with hq | ⟨l, rfl⟩
    · rw [mem_singleton_iff.mp hq]; simp [centralZ]
    · simp [guardRayPt, centralZ, unitVec, Real.cos_neg, Real.cos_pi_div_two]
  · intro z hz
    rcases hz with hq | ⟨l, rfl⟩
    · rw [mem_singleton_iff.mp hq]; exact hprops.2.1
    · rw [hprops.2.2.1 l]; ring

/-! ### 4.6 片段 5：有限额外点集（如每层 6 点 `D00..D05`） -/

theorem finite_extra_piece_props (F : Finset P) (hExtra : P → ℝ) :
    IsCompact (F : Set P) ∧ ContinuousOn hExtra (F : Set P) := by
  refine ⟨F.finite_toSet.isCompact, ?_⟩
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  by_cases hother : (F.erase x).Nonempty
  · let δ := (F.erase x).inf' hother (fun y => dist y x)
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_inf'_iff]
      intro y hy
      exact dist_pos.mpr (Finset.ne_of_mem_erase hy)
    refine ⟨δ, hδ_pos, fun y hy hdist => ?_⟩
    by_cases hyx : y = x
    · rw [hyx, dist_self]; exact hε
    · exfalso
      have hy_er : y ∈ F.erase x := Finset.mem_erase.mpr ⟨hyx, Finset.mem_coe.mp hy⟩
      have hle : δ ≤ dist y x := Finset.inf'_le (fun z => dist z x) hy_er
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hother
    refine ⟨1, zero_lt_one, fun y hy _ => ?_⟩
    have hyx : y = x := by
      by_contra hne
      have : y ∈ F.erase x := Finset.mem_erase.mpr ⟨hne, Finset.mem_coe.mp hy⟩
      rw [hother] at this
      exact Finset.notMem_empty y this
    rw [hyx, dist_self]
    exact hε

/-! ### 4.7 实际几何片段全衔接一致性联合验证（`i, C, Z, B, T, W, p_b(H), p_t(H)`） -/

/-- **实际几何片段全衔接一致性联合定理**：
    从 `S : StripData` 实际构造中央右半弧、轴向保护列 `Z`、条带上轨 `[-X, G]`、条带下轨 `[-X, G]`
    与换向圆弧 `[G - D, -H - α]` 五大紧片及其弧长标签，**不假设任何校准或门恒等式**，
    一次性证明：
    1. 五大片均紧且标签各自连续；
    2. 顶轴点 `i = (0, 1)` 标签为 `0`；
    3. 中央上角 `C = S.rail 1 (-X)` 处中央弧与上轨标签精确相等（`= 2 X`）；
    4. 中央下角 `Z = S.rail (-1) (-X)` 处轴向列 `Z` 与下轨标签精确相等（`= 0`）；
    5. 换向入口 `B = S.rail (-1) G` 处下轨与换向弧标签精确相等（`= v(G)`）；
    6. 首次相似副本粘合门 `(T, W)`：`S_glue(p_b(H)) = T`、`S_glue(p_t(H)) = W`，且
       `V(hBot(p_b(H))) = hTop(T)`、`V(hTop(p_t(H))) = hSwitch(W)` 精确重合一致！ -/
theorem actual_geometric_pieces_joint_agreement (S : StripData)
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
      -- 1. 五大实际片段紧性与标签连续性
      (IsCompact (centralArcPt X '' Icc 0 1) ∧ ContinuousOn hArcC (centralArcPt X '' Icc 0 1)) ∧
      (IsCompact (guardRaySet centralZ (-(Real.pi / 2)) wZ ρ) ∧
        ContinuousOn hRayZ (guardRaySet centralZ (-(Real.pi / 2)) wZ ρ)) ∧
      (IsCompact (S.rail 1 '' Icc (-X) G) ∧ ContinuousOn hTop (S.rail 1 '' Icc (-X) G)) ∧
      (IsCompact (S.rail (-1) '' Icc (-X) G) ∧ ContinuousOn hBot (S.rail (-1) '' Icc (-X) G)) ∧
      (IsCompact (switchArcPt O_star r_star '' Icc (G - D) (-H - α)) ∧
        ContinuousOn hSwitch (switchArcPt O_star r_star '' Icc (G - D) (-H - α))) ∧
      -- 2. 全部几何必然重合处标签精确一致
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
  have hsinD : 0 < Real.sin D := Real.sin_pos_of_pos_of_lt_pi hD0 (by linarith [Real.pi_pos])
  have hsinα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
  have hchain := S.full_first_copy_glue_and_gate_chain_of_arcLen
    hlo hhi hcosX hX0.le hXH hHG hH hswitch hsinD hsinα hr0 hO0
  obtain ⟨hk, hcent_res, _, _, hglue_res, _⟩ := hchain
  have hcArc := centralArc_piece_props hX0 hXpi
  have hZRay := axial_Z_ray_props hwZ hρ
  have hRails := strip_rail_piece_props S hlo hhi hX_mem
  have hξG : S.x G ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [S.hx_lo G hG_mem], by linarith [S.hx_hi G hG_mem]⟩
  have hSw := switchArc_piece_props (O := S.O) (r := S.r) (ξ := S.x) (hB := labelBot v G)
    hH hD0 hDlt hα0 hαlt hξG (S.hr_pos G hG_mem) (S.x_pos hG_mem)
  have hT_eq : stripTop S.O S.r S.x G = T := (S.rail_top_eq_stripTop G).symm
  have hB_eq : stripBot S.O S.r S.x G = B := (S.rail_bot_eq_stripBot G).symm
  rw [hT_eq, hB_eq] at hSw
  refine ⟨hk, ⟨hcArc.2.1, hcArc.2.2.1⟩, ⟨hZRay.1, hZRay.2.2.2⟩,
    ⟨hRails.1, hRails.2.1⟩, ⟨hRails.2.2.2.1, hRails.2.2.2.2.1⟩, ⟨hSw.1, hSw.2.1⟩, ?_⟩
  have hTop_X : hTop (S.rail 1 (-X)) = 2 * X := by
    have h1 : hTop (S.rail 1 (-X)) = labelTop X u (-X) := hRails.2.2.1 (-X) ⟨le_rfl, hXG⟩
    rw [h1]
    simp [labelTop, u]
  have hBot_X : hBot (S.rail (-1) (-X)) = 0 := by
    have h1 : hBot (S.rail (-1) (-X)) = labelBot v (-X) := hRails.2.2.2.2.2 (-X) ⟨le_rfl, hXG⟩
    rw [h1]
    simp [labelBot, v]
  have hTop_H : hTop (S.rail 1 H) = labelTop X u H := hRails.2.2.1 H ⟨hXH, hHG⟩
  have hBot_H : hBot (S.rail (-1) H) = labelBot v H := hRails.2.2.2.2.2 H ⟨hXH, hHG⟩
  have hTop_G : hTop T = labelTop X u G := hRails.2.2.1 G ⟨hXG, le_rfl⟩
  have hBot_G : hBot B = labelBot v G := hRails.2.2.2.2.2 G ⟨hXG, le_rfl⟩
  have hArc_C : hArcC (centralC X) = 2 * X := hcArc.2.2.2.2
  have hRay_Z : hRayZ centralZ = 0 := hZRay.2.2.1 centralZ (Or.inl (mem_singleton centralZ))
  have hSw_B : hSwitch B = labelBot v G := hSw.2.2.2.2.1
  have hSw_W : hSwitch W = switchExitLabel (labelBot v G) r_star D α := hSw.2.2.2.2.2
  refine ⟨hcArc.2.2.2.1, hcent_res.1, hArc_C.trans hTop_X.symm,
    hcent_res.2.1, hRay_Z.trans hBot_X.symm,
    hSw.2.2.1, hBot_G.trans hSw_B.symm,
    hglue_res.1, hglue_res.2.1,
    by rw [hBot_H, hTop_G]; exact hglue_res.2.2.1,
    by rw [hTop_H, hSw_W]; exact hglue_res.2.2.2⟩

/-! ## 第五部分：端到端总装——对接 `R12K.RealConfigJointData`、`StripGateBridge`、`GateGlue` 与 `Arms` -/

/-- **端到端主定理（零校准假设、无缝对接 `R12K.RealConfigJointData` 与 `Arms.sharp_by_sides`）**：
    将 `R12K.RealConfigJointData`、驱动条带 `S : StripData`（满足原文 $U$-ODE、中央初值
    `K_0(-X) = U sin X - 1` 与换向零接触 `M_U(G, D) = 0`）以及有限片段 `D.Core`、`D.T0` 的紧性、
    连续性与**仅有限重合条件**联立，**绝不假设任何校准等式**，在 Lean 4 内核一次性产出全局自相似标签
    `h : P → ℝ`，证明：
    1. `IsCompact D.K`；
    2. 重合一致：`Core`、全部无穷层 `S^j(T0)`（`∀ j : ℕ`）、双臂镜像完全一致；
    3. 精确自相似律 `h (simStep D.E D.k z) = V (h z)` 与反对称律 `h (mirrorX z) = -h z`；
    4. **全集连续性与两端点连续性**：`ContinuousOn h D.K`（特别含 `E` 与 `mirrorX E` 连续）；
    5. `mirrorX D.E ≠ D.E`；
    6. **两端精确校准**：`h D.E - h (mirrorX D.E) = U * dist (mirrorX D.E) D.E`！ -/
theorem realConfigJointData_selfSimilar_label_and_calibration
    (D : RealConfigJointData) (S : StripData)
    {U G D_ang α H : ℝ} {hCore hT0 : P → ℝ}
    -- 1. 驱动条带 ODE 与初值/接触条件（绝不假设校准！）
    (hlo : S.lo < -D.X) (hhi : G < S.hi)
    (hcosX : Real.cos D.X = D.X)
    (hXH : -D.X ≤ H) (hHG : H ≤ G) (hH : H = -G - D_ang + α)
    (hswitch : α + Real.sin α = D_ang - Real.sin D_ang)
    (hsinD : 0 < Real.sin D_ang) (hsinα : 0 < Real.sin α)
    (hr0 : S.r (-D.X) = D.X / S.x (-D.X))
    (hO0 : S.O (-D.X) = (Real.cos (Real.pi / 2 - D.X) - S.r (-D.X) * S.c (-D.X)) • eVec (-D.X))
    (hinit_K0 : odeK0 U (-D.X) (S.x (-D.X)) = U * Real.sin D.X - 1)
    (hode : ∀ g ∈ Icc (-D.X) G, odeDen U g (S.x g) * S.x' g = odeNum U g (S.x g))
    (hswitchM : switchM U G D_ang α H (S.x G) (S.x H) = 0)
    -- 2. `D.k` 与 `D.E` 即 `GateGlue` 粘合尺度与不动点
    (hk_eq : D.k = glueScale (switchRadius (S.r G) (S.x G) D_ang) α (S.r H) (S.x H))
    (hE_eq : D.E = glueFixedPoint (S.rail 1 G) (S.rail (-1) H) D.k)
    -- 3. 有限片段 `Core` 与 `T0` 的紧性、连续性与有限重合条件（绝不假设无穷层重合！）
    (hCore_compact : IsCompact D.Core)
    (hT0_compact : IsCompact D.T0)
    (hCore_cont : ContinuousOn hCore D.Core)
    (hT0_cont : ContinuousOn hT0 D.T0)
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
    let V := glueLabel (labelTop D.X u G) (labelBot v H) D.k
    let P_star := glueFixedLabel (labelTop D.X u G) (labelBot v H) D.k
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
  have hk1_glue : glueScale (switchRadius (S.r G) (S.x G) D_ang) α (S.r H) (S.x H) < 1 := by
    rw [← hk_eq]; exact D.hk1
  -- 由 ODE + 收缩关系严格推出 P_* = U * E 0（零校准假设！）
  have hcal_all := exact_calibration_of_stripODE S hlo hhi hcosX hXH hHG hH hswitch hsinD hsinα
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
  -- 用 R12K 参数自动放电环界不相交阈值
  have hthr := r12k_annulus_disjoint_thresholds D.hk0 D.hk_hi D.hm0
  have hk_ne1 : D.k ≠ 1 := D.hk1.ne
  -- 构造 SelfSimLabelSpec
  let L : SelfSimLabelSpec :=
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
      hCore_S1 := fun w hw hmem => by
        rw [labelStep_eq_glueLabel hk_ne1]
        exact hCore_S1 w hw hmem
      hT0_S1 := fun w hw hmem => by
        rw [labelStep_eq_glueLabel hk_ne1]
        exact hT0_S1 w hw hmem
      hT0_S2 := fun w hw hmem => by
        rw [labelIter_eq_glueLabel_iterate hk_ne1 2]
        exact hT0_S2 w hw hmem
      hCore_axis := hCore_axis
      hT0_axis := hT0_axis }
  refine ⟨L.hF, L.isCompact_KSet,
    fun z hz => L.hF_on_Core hz,
    fun j w hw => by rw [L.hF_on_layer j hw, labelIter_eq_glueLabel_iterate hk_ne1 j],
    fun z hz => by rw [L.hF_self_similar hz, labelStep_eq_glueLabel hk_ne1],
    fun z hz => L.hF_antisymm hz,
    L.hF_at_ends.1,
    L.hF_at_ends.2,
    L.hF_continuousOn,
    L.hF_continuousWithinAt_ends.1,
    L.hF_continuousWithinAt_ends.2,
    mirrorX_ne_self_of_pos (by linarith [D.hEx]),
    L.hF_endpoint_calibration hP_cal⟩

/-! ## 公理审计 -/

#print axioms labelStep_eq_glueLabel
#print axioms labelIter_eq_glueLabel_iterate
#print axioms simIter_formula
#print axioms simIterInv_left_inv
#print axioms simIterInv_right_inv
#print axioms continuous_simIter
#print axioms continuous_simIterInv
#print axioms disjoint_T0_simIter_of_annulus
#print axioms disjoint_Core_simIter_of_annulus
#print axioms r12k_annulus_disjoint_thresholds
#print axioms SelfSimLabelSpec.layer_overlap_consistent
#print axioms SelfSimLabelSpec.core_layer_overlap_consistent
#print axioms SelfSimLabelSpec.hR_self_similar
#print axioms SelfSimLabelSpec.hR_axis_zero
#print axioms SelfSimLabelSpec.hF_antisymm
#print axioms SelfSimLabelSpec.isCompact_RSet
#print axioms SelfSimLabelSpec.isCompact_KSet
#print axioms SelfSimLabelSpec.hR_continuousWithinAt_E
#print axioms SelfSimLabelSpec.hR_continuousOn
#print axioms SelfSimLabelSpec.hF_continuousOn
#print axioms SelfSimLabelSpec.hF_continuousWithinAt_ends
#print axioms SelfSimLabelSpec.hF_endpoint_calibration
#print axioms paramPieceLabel_apply
#print axioms paramPieceLabel_isCompact_and_continuousOn
#print axioms unionPieceLabel_props
#print axioms centralArcPt_eq_cArc
#print axioms centralArcPt_injOn
#print axioms centralArc_piece_props
#print axioms strip_rail_injOn
#print axioms strip_rail_piece_props
#print axioms switchArcPt_injOn
#print axioms switchArc_piece_props
#print axioms guardRayPt_ne_base
#print axioms guardRayPt_injective
#print axioms guardRayPt_tendsto
#print axioms guardRay_piece_props
#print axioms axial_Z_ray_props
#print axioms finite_extra_piece_props
#print axioms actual_geometric_pieces_joint_agreement
#print axioms realConfigJointData_selfSimilar_label_and_calibration

end
end Lean13E
end DT
