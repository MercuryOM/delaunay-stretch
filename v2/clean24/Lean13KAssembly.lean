import R12I
import R12J
import R12K
import Combined

open Filter Topology Metric Set
open scoped RealInnerProductSpace Classical

namespace DT
namespace Lean13K
noncomputable section

/-!
# Lean13K：双臂总装（联合 `R12J`、`R12K`、`R12I`、`Arms`、`Adjacent` 与 `Combined.sharp_adjacent`）

本模块严格位于独立命名空间 `DT.Lean13K`，仅只读导入预编译 `.olean`
（`R12I`、`R12J`、`R12K`、`Combined` 及其底层模块），零 `sorry`、零 `admit`、
零自定义公理、零 `native_decide`。

核心工作：
1. **定义比对与统一**：精确对齐 `GlobalEmptyCircle.mirrorX`、`MultiFan.Similar.mirrorX`、
   `R12J.yAxisMirror`、`CoverageLedger.yAxisMirror`，以及 `realSim` 在左/右臂间的共轭关系；
   证明 `right D.K = rightArm ...`、`left D.K = mirrorX '' rightArm ...`、`mirrorX D.E ≠ D.E`。
2. **消除可证实例前提**：仅由 `RealConfigJointData`（不加额外几何假设）证明：
   - `rightPool D` / `leftPool D` 的子集包含、`copies` 不变性、双臂 `Repeat`、
     `pocket_in_pool`、`shell` 的 `Level 1 → Level 0 ∩ pool` 原像（`right_shell_one_preimage`）、
     左/右臂 `shell` 镜像等价；
   - `Tail D.K D.E D.m D.k` 与左臂 `Tail D.K (mirrorX D.E) D.m D.k`（仅需右臂 `FourGuards`）；
   - `Center.top`（`Axial D.K 1`）、`Center.base`（`Axial D.K (-1)`）、`Center.arc`、
     `Center.spokes` 以及全体 `rightPool D ∪ leftPool D` 上的 `Wing`；
   - 基于 `R12K` 全局空圆与同一重剖分网格 `T'` 构造纯几何扇形标签 `rightTag D` / `leftTag D`，
     完整证明 `keep`、镜像转移 `rightTag_mirror` 以及 `fan : tag → Barrier T'`；
   - 将 `R12K` 的 `.right 2` 全局空圆直接接入 `R12J.localWalls_of_cert`，
     **彻底消除 `hO2_L0`、`hO2_L2`、`pocket_in_pool`、`cert.wP1` 归属/圆周等式与 `htag_eq`**；
   - 通过 `yAxisMirror` 将右臂 `R.LocalWalls`、`R.Adjacent`、`R.labels` 完整转移至左臂 `L`；
   - 结合 `R12I.adjacent_of_00_01_pool` 与已证 `right_shell_one_preimage` 消除右臂 `11`/`12` 块。
3. **同一 `T'` 总装主定理（严格区分无上界下界与条件精确值）**：
   - `joint_windows_and_center_from_template`：不依赖 `h`/`Regular`/`Adjacent`/`Core U`，
     直接在同一 `T'` 上同时交付 `Center`、`ends`、`Sample`、全族 `Spokes`/`Barrier`、
     `DiscreteWitness`、以及双臂 `Window` + `LocalWalls`；
   - `joint_lower_bound_from_template` / `joint_lower_bound_from_00_01_pool`：**不假设上界 `Core U`**，
     在同一 `T'` 上证出 `Long T' h`、`Witnesses U` 以及 `∀ u, Universal u → U ≤ u`；
   - `joint_sharp_adjacent_from_template` / `joint_sharp_adjacent_from_00_01_pool`：显式把
     `(up : Core U)` 作为未证前提传入 `DT.sharp_adjacent`，仅在该条件下输出 `Sharp U`，
     绝不把假设上界后的条件定理宣称为无条件精确值。
-/

/-! ## 第一部分：镜像与自相似变换的定义比对与等价性 -/

theorem yAxisMirror_f_eq_mirrorX (z : P) :
    Lean12J.yAxisMirror.f z = mirrorX z := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [Lean12J.yAxisMirror, Similar.f, flip, mirrorX]

theorem coverage_yAxisMirror_f_eq_mirrorX (z : P) :
    CoverageLedger.yAxisMirror.f z = mirrorX z := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [CoverageLedger.yAxisMirror, Similar.f, flip, mirrorX]

theorem mirrorX_simStep (E : P) (k : ℝ) (z : P) :
    simStep (mirrorX E) k (mirrorX z) = mirrorX (simStep E k z) := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change -(E 0) + k * (-(z 0) - -(E 0)) = -(E 0 + k * (z 0 - E 0))
    ring
  · change E 1 + k * (-(z 1 - E 1)) = E 1 + k * (-(z 1 - E 1))
    rfl

theorem mirrorX_simIter (E : P) (k : ℝ) (j : ℕ) (z : P) :
    simIter (mirrorX E) k j (mirrorX z) = mirrorX (simIter E k j z) := by
  induction j with
  | zero => simp [simIter_zero]
  | succ n ih =>
    rw [simIter_succ, simIter_succ, ih, mirrorX_simStep]

/-- 左臂交替共轭收缩相似映射。 -/
def gLeft (D : RealConfigJointData) : Similar :=
  realSim (mirrorX D.E) D.k D.hk0

theorem gLeft_k (D : RealConfigJointData) : (gLeft D).k = D.k := rfl
theorem gRight_k (D : RealConfigJointData) : D.g.k = D.k := rfl

theorem gLeft_f_mirrorX (D : RealConfigJointData) (z : P) :
    (gLeft D).f (mirrorX z) = mirrorX (D.g.f z) := by
  change (realSim (mirrorX D.E) D.k D.hk0).f (mirrorX z) = mirrorX ((realSim D.E D.k D.hk0).f z)
  rw [realSim_f, realSim_f, mirrorX_simStep]

theorem gLeft_fixed (D : RealConfigJointData) :
    (gLeft D).f (mirrorX D.E) = mirrorX D.E := by
  rw [gLeft_f_mirrorX]
  change mirrorX ((realSim D.E D.k D.hk0).f D.E) = mirrorX D.E
  rw [realSim_f, simStep_fix]

theorem gRight_fixed (D : RealConfigJointData) : D.g.f D.E = D.E := by
  change (realSim D.E D.k D.hk0).f D.E = D.E
  rw [realSim_f, simStep_fix]

/-! ## 第二部分：左右臂点集分解、`rightPool`/`leftPool`、`Repeat` 与 `Tail` 消除 -/

/-- 由 `RealConfigJointData` 推出右臂全体站点满足 `0 ≤ z 0`。 -/
theorem rightArm_x_nonneg (D : RealConfigJointData) :
    ∀ z ∈ rightArm D.Core D.T0 D.E D.k, 0 ≤ z 0 := by
  have hineqs := concrete_param_tail_ineqs D.hk_lo D.hk_hi D.hm_lo D.hm_hi
    D.hEx D.hEnorm D.hdiff D.hsum D.hmirrorE
  have hrx := right_arm_tail_x_nonneg D.hk0 D.hk1 D.hm0 (by norm_num : (0 : ℝ) ≤ 987)
    hineqs.2.2.2.2.2.2
  intro z hz
  rcases hz with (hcore | hT) | hE
  · exact D.hCore_x z hcore
  · obtain ⟨j, ⟨w, hw, rfl⟩⟩ := mem_iUnion.mp hT
    cases j with
    | zero => simpa [simIter_zero] using D.hT0_x w hw
    | succ m => exact hrx.2 (m + 1) (Nat.succ_pos m) w (D.hT0_max w hw)
  · rw [mem_singleton_iff] at hE; subst hE; exact hrx.1

/-- `DT.right D.K` 精确等于 `GlobalEmptyCircle.rightArm D.Core D.T0 D.E D.k`。 -/
theorem right_fullConfig_eq (D : RealConfigJointData) :
    right D.K = rightArm D.Core D.T0 D.E D.k := by
  ext x
  constructor
  · rintro ⟨hxK, hx0⟩
    rcases hxK with hxR | ⟨y, hyR, rfl⟩
    · exact hxR
    · have hy0 : 0 ≤ y 0 := rightArm_x_nonneg D y hyR
      rw [mirrorX_apply_zero] at hx0
      have hyz : y 0 = 0 := by linarith
      have hfix : mirrorX y = y := by
        apply PiLp.ext; intro i; fin_cases i
        · simp [mirrorX, hyz]
        · simp [mirrorX]
      rwa [hfix]
  · intro hxR
    exact ⟨Or.inl hxR, rightArm_x_nonneg D x hxR⟩

/-- `DT.left D.K` 精确等于 `mirrorX '' rightArm D.Core D.T0 D.E D.k`。 -/
theorem left_fullConfig_eq (D : RealConfigJointData) :
    left D.K = mirrorX '' rightArm D.Core D.T0 D.E D.k := by
  ext x
  constructor
  · rintro ⟨hxK, hx0⟩
    rcases hxK with hxR | ⟨y, hyR, rfl⟩
    · have hge : 0 ≤ x 0 := rightArm_x_nonneg D x hxR
      have hxz : x 0 = 0 := by linarith
      have hfix : mirrorX x = x := by
        apply PiLp.ext; intro i; fin_cases i
        · simp [mirrorX, hxz]
        · simp [mirrorX]
      exact ⟨x, hxR, hfix⟩
    · exact ⟨y, hyR, rfl⟩
  · rintro ⟨y, hyR, rfl⟩
    refine ⟨Or.inr ⟨y, hyR, rfl⟩, ?_⟩
    rw [mirrorX_apply_zero]
    linarith [rightArm_x_nonneg D y hyR]

theorem mirrorX_image_right (D : RealConfigJointData) :
    mirrorX '' right D.K = left D.K := by
  rw [right_fullConfig_eq, left_fullConfig_eq]

theorem mirrorX_image_left (D : RealConfigJointData) :
    mirrorX '' left D.K = right D.K := by
  rw [← mirrorX_image_right, image_image]
  ext z; simp [mirrorX_involutive]

theorem mirrorX_mem_K (D : RealConfigJointData) {z : P} (hz : z ∈ D.K) :
    mirrorX z ∈ D.K := by
  rcases hz with hr | ⟨w, hw, rfl⟩
  · exact Or.inr ⟨z, hr, rfl⟩
  · rw [mirrorX_involutive]; exact Or.inl hw

theorem mirrorX_E_ne_E (D : RealConfigJointData) : mirrorX D.E ≠ D.E := by
  intro heq
  have h0 : (mirrorX D.E) 0 = D.E 0 := congrArg (fun p : P => p 0) heq
  rw [mirrorX_apply_zero] at h0
  linarith [D.hEx]

/-- 右臂自相似池 `rightPool D := (⋃ j, S^j(T0)) ∪ {E}`。 -/
def rightPool (D : RealConfigJointData) : Set P :=
  (⋃ j : ℕ, simIter D.E D.k j '' D.T0) ∪ {D.E}

/-- 左臂自相似池 `leftPool D := mirrorX '' rightPool D`。 -/
def leftPool (D : RealConfigJointData) : Set P :=
  mirrorX '' rightPool D

theorem rightPool_sub_right (D : RealConfigJointData) : rightPool D ⊆ right D.K := by
  rw [right_fullConfig_eq]
  intro z hz
  rcases hz with hT | hE
  · exact Or.inl (Or.inr hT)
  · exact Or.inr hE

theorem rightPool_sub_K (D : RealConfigJointData) : rightPool D ⊆ D.K :=
  fun _ hz => (rightPool_sub_right D hz).1

theorem leftPool_sub_left (D : RealConfigJointData) : leftPool D ⊆ left D.K := by
  rw [← mirrorX_image_right]
  exact image_mono (rightPool_sub_right D)

theorem leftPool_sub_K (D : RealConfigJointData) : leftPool D ⊆ D.K :=
  fun _ hz => (leftPool_sub_left D hz).1

theorem rightPool_copies (D : RealConfigJointData) :
    ∀ x ∈ rightPool D, D.g.f x ∈ rightPool D := by
  intro x hx
  change (realSim D.E D.k D.hk0).f x ∈ rightPool D
  rw [realSim_f]
  rcases hx with hT | hE
  · obtain ⟨j, ⟨w, hw, rfl⟩⟩ := mem_iUnion.mp hT
    left
    refine mem_iUnion.mpr ⟨j + 1, ⟨w, hw, ?_⟩⟩
    rw [simIter_succ]
  · rw [mem_singleton_iff] at hE
    subst hE
    right
    rw [simStep_fix, mem_singleton_iff]

theorem leftPool_copies (D : RealConfigJointData) :
    ∀ x ∈ leftPool D, (gLeft D).f x ∈ leftPool D := by
  rintro _ ⟨x, hx, rfl⟩
  rw [gLeft_f_mirrorX]
  exact ⟨D.g.f x, rightPool_copies D x hx, rfl⟩

/-- **消除右臂 `Repeat` 前提**：直接由 `RealConfigJointData` 证出 `Repeat (right D.K) (rightPool D) D.E D.m D.g`。 -/
theorem right_repeat (D : RealConfigJointData) :
    Repeat (right D.K) (rightPool D) D.E D.m D.g where
  fixed := gRight_fixed D
  start := by
    intro p hpR hnot
    rw [right_fullConfig_eq] at hpR
    rcases hpR with (hcore | hT) | hE
    · have hc := D.hCore_min p hcore
      rw [dist_comm] at hc
      linarith [D.hm0]
    · exact (hnot (Or.inl hT)).elim
    · exact (hnot (Or.inr hE)).elim
  preimage := by
    intro p hpPool hlt
    rcases hpPool with hT | hE
    · obtain ⟨j, ⟨w, hw, rfl⟩⟩ := mem_iUnion.mp hT
      cases j with
      | zero =>
        rw [simIter_zero, dist_comm] at hlt
        have hmin := D.hT0_min w hw
        linarith [D.hm0]
      | succ j' =>
        refine ⟨simIter D.E D.k j' w, rightPool_sub_right D (Or.inl (mem_iUnion.mpr ⟨j', ⟨w, hw, rfl⟩⟩)), ?_⟩
        change (realSim D.E D.k D.hk0).f (simIter D.E D.k j' w) = simIter D.E D.k (j' + 1) w
        rw [realSim_f, simIter_succ]
    · rw [mem_singleton_iff] at hE
      subst hE
      exact ⟨D.E, rightPool_sub_right D (Or.inr rfl), gRight_fixed D⟩

/-- **消除左臂 `Repeat` 前提**：由右臂 `Repeat` 与 `mirrorX` 自动导出左臂 `Repeat`。 -/
theorem left_repeat (D : RealConfigJointData) :
    Repeat (left D.K) (leftPool D) (mirrorX D.E) D.m (gLeft D) where
  fixed := gLeft_fixed D
  start := by
    intro p hpL hnot
    rw [← mirrorX_image_right] at hpL
    obtain ⟨q, hqR, rfl⟩ := hpL
    have hqnot : q ∉ rightPool D := fun h => hnot ⟨q, h, rfl⟩
    rw [mirrorX_dist]
    exact (right_repeat D).start q hqR hqnot
  preimage := by
    rintro _ ⟨q, hqPool, rfl⟩ hlt
    rw [mirrorX_dist] at hlt
    obtain ⟨w, hwR, hwEq⟩ := (right_repeat D).preimage q hqPool hlt
    refine ⟨mirrorX w, ?_, ?_⟩
    · rw [← mirrorX_image_right]; exact ⟨w, hwR, rfl⟩
    · rw [gLeft_f_mirrorX, hwEq]

/-- **消除 `pocket_in_pool` 前提**：`dist x E < 8.02 m` 自动排除 `Core`（因 `Core` 距 `E` 至少 `33.4 m`）。 -/
theorem right_pocket_in_pool (D : RealConfigJointData) :
    ∀ x ∈ right D.K, dist x D.E < 8.02 * D.m → x ∈ rightPool D := by
  intro x hxR hlt
  rw [right_fullConfig_eq] at hxR
  rcases hxR with (hcore | hT) | hE
  · have hc := D.hCore_min x hcore
    rw [dist_comm] at hc
    linarith [D.hm0]
  · exact Or.inl hT
  · exact Or.inr hE

/-- **消除 `R12I.adjacent_of_00_01_pool` 的 `hprev0` 前提**：
    右臂 `shell 1` 的每个点都有 `shell 0 ∩ rightPool D` 中的 `D.g`-原像。 -/
theorem right_shell_one_preimage (D : RealConfigJointData) :
    ∀ x ∈ shell (right D.K) D.E D.m D.g.k 1,
      ∃ z ∈ shell (right D.K) D.E D.m D.g.k 0 ∩ rightPool D, D.g.f z = x := by
  intro x hx
  have hlo : 0.45 * (D.m * D.k) ≤ dist x D.E := by
    simpa [gRight_k, pow_one] using hx.2.1
  have hhi : dist x D.E < 0.45 * D.m := by
    have h := hx.2.2 0 (by omega)
    simpa [gRight_k, pow_zero, mul_one] using h
  have hxPool : x ∈ rightPool D := (right_repeat D).inside (by omega) hx
  rcases hxPool with hT | hE
  · obtain ⟨j, ⟨w, hw, rfl⟩⟩ := mem_iUnion.mp hT
    cases j with
    | zero =>
      rw [simIter_zero, dist_comm] at hhi
      have hmin := D.hT0_min w hw
      linarith [D.hm0]
    | succ j' =>
      let z : P := simIter D.E D.k j' w
      have hzPool : z ∈ rightPool D := Or.inl (mem_iUnion.mpr ⟨j', ⟨w, hw, rfl⟩⟩)
      have hzR : z ∈ right D.K := rightPool_sub_right D hzPool
      have hgf : D.g.f z = simIter D.E D.k (j' + 1) w := by
        change (realSim D.E D.k D.hk0).f (simIter D.E D.k j' w) = simIter D.E D.k (j' + 1) w
        rw [realSim_f, simIter_succ]
      have hdist : dist (simIter D.E D.k (j' + 1) w) D.E = D.k * dist z D.E := calc
        dist (simIter D.E D.k (j' + 1) w) D.E = dist (D.g.f z) (D.g.f D.E) := by rw [hgf, gRight_fixed D]
        _ = D.k * dist z D.E := D.g.scale z D.E
      have hzlo : 0.45 * (D.m * D.g.k ^ 0) ≤ dist z D.E := by
        simp only [pow_zero, mul_one]
        rw [hdist] at hlo
        exact le_of_mul_le_mul_left (by linarith) D.hk0
      have hz0 : z ∈ shell (right D.K) D.E D.m D.g.k 0 :=
        ⟨hzR, hzlo, fun j hj => (Nat.not_lt_zero j hj).elim⟩
      exact ⟨z, ⟨hz0, hzPool⟩, hgf⟩
  · rw [mem_singleton_iff] at hE
    subst hE
    rw [dist_self] at hlo
    have hpos : 0 < 0.45 * (D.m * D.k) := mul_pos (by norm_num) (mul_pos D.hm0 D.hk0)
    linarith

/-- 左臂壳层精确等于右臂壳层的 `mirrorX` 镜像。 -/
theorem shell_left_eq_mirrorX_shell_right (D : RealConfigJointData) (i : ℕ) :
    shell (left D.K) (mirrorX D.E) D.m D.k i =
      mirrorX '' shell (right D.K) D.E D.m D.k i := by
  ext y
  constructor
  · rintro ⟨hyL, hlo, hhi⟩
    rw [← mirrorX_image_right] at hyL
    obtain ⟨x, hxR, rfl⟩ := hyL
    refine ⟨x, ⟨hxR, ?_, ?_⟩, rfl⟩
    · rwa [mirrorX_dist] at hlo
    · intro j hj
      have h := hhi j hj
      rwa [mirrorX_dist] at h
  · rintro ⟨x, ⟨hxR, hlo, hhi⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← mirrorX_image_right]; exact ⟨x, hxR, rfl⟩
    · rwa [mirrorX_dist]
    · intro j hj
      rw [mirrorX_dist]
      exact hhi j hj

/-- 右臂 `Tail`：直接由右臂 `FourGuards (rightPool D) D.E D.m` 导出。 -/
theorem tail_right_of_guards (D : RealConfigJointData)
    (fg : FourGuards (rightPool D) D.E D.m) :
    Tail D.K D.E D.m D.g.k :=
  Lean12J.tail_of_pool_guards D.hm0 D.hk_lo D.hk_hi (rightPool_sub_K D)
    (gRight_fixed D) (rightPool_copies D) fg

/-- 左臂 `Tail`：对 `Tail.model` 中的 `HasCopy` 取符号 `a ↦ -a`，由右臂 `Tail` 零新增前提导出。 -/
theorem tail_left_of_guards (D : RealConfigJointData)
    (fg : FourGuards (rightPool D) D.E D.m) :
    Tail D.K (mirrorX D.E) D.m (gLeft D).k := by
  have tR := tail_right_of_guards D fg
  obtain ⟨S, hS, hcopy⟩ := tR.model
  refine ⟨tR.mpos, tR.lo, tR.hi, S, hS, fun n => ?_⟩
  obtain ⟨a, b, ha, hb, hsub⟩ := hcopy n
  refine ⟨-a, b, by linarith [show (-a) ^ 2 = a ^ 2 by ring], hb, fun z hz => ?_⟩
  have hm := mirrorX_mem_K D (hsub z hz)
  have heq : mirrorX (D.E + (D.m * D.g.k ^ n) • flip a b z) =
      mirrorX D.E + (D.m * (gLeft D).k ^ n) • flip (-a) b z := by
    apply PiLp.ext; intro i; fin_cases i
    · change -(D.E 0 + (D.m * D.k ^ n) * (a * z 0)) =
        -(D.E 0) + (D.m * D.k ^ n) * ((-a) * z 0)
      ring
    · change D.E 1 + (D.m * D.k ^ n) * (b * z 1) =
        D.E 1 + (D.m * D.k ^ n) * (b * z 1)
      rfl
  rwa [← heq]

/-! ## 第三部分：纯几何扇形标签 `rightTag` / `leftTag` 及其 `keep` / 镜像 / `Barrier` 证明 -/

/-- `Similar.mapCircle` 下开圆弧 `Ioo` 的精确等变性（补充 `R12K` 的闭圆弧 `Icc` 定理）。 -/
theorem mapCircle_Ioo_image (g : Similar) (F : CircleChart) (l r : ℝ) :
    (g.mapCircle F).atAngle '' Ioo (g.mapArcL l r) (g.mapArcR l r) =
      g.f '' (F.atAngle '' Ioo l r) := by
  have hneg1 : (-1 : ℝ) ≠ 1 := by norm_num
  have hadd2pi : ∀ t : ℝ, F.atAngle (t + 2 * Real.pi) = F.atAngle t := fun t => by
    apply PiLp.ext; intro i; fin_cases i
    · change F.atAngle (t + 2 * Real.pi) 0 = F.atAngle t 0
      rw [F.x, F.x, Real.cos_add_two_pi]
    · change F.atAngle (t + 2 * Real.pi) 1 = F.atAngle t 1
      rw [F.y, F.y, Real.sin_add_two_pi]
  ext z
  simp only [mem_image, Similar.mapCircle, mem_Ioo]
  rcases sq_eq_one_iff.mp g.ax with ha | ha <;> rcases sq_eq_one_iff.mp g.byy with hb | hb
  · simp only [Similar.angleShift, Similar.mapArcL, Similar.mapArcR, ha, hb, ↓reduceIte]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨F.atAngle t, ⟨t, ht, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, rfl⟩
  · simp only [Similar.angleShift, Similar.mapArcL, Similar.mapArcR, ha, hb, hneg1, ↓reduceIte]
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      exact ⟨F.atAngle (-t), ⟨-t, ⟨by linarith, by linarith⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, ⟨ht1, ht2⟩, rfl⟩, rfl⟩
      exact ⟨-t, ⟨by linarith, by linarith⟩, by simp⟩
  · simp only [Similar.angleShift, Similar.mapArcL, Similar.mapArcR, ha, hb, hneg1, ↓reduceIte]
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      exact ⟨F.atAngle (Real.pi - t), ⟨Real.pi - t, ⟨by linarith, by linarith⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, ⟨ht1, ht2⟩, rfl⟩, rfl⟩
      exact ⟨Real.pi - t, ⟨by linarith, by linarith⟩, by congr 2; ring⟩
  · simp only [Similar.angleShift, Similar.mapArcL, Similar.mapArcR, ha, hb, hneg1, ↓reduceIte]
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      refine ⟨F.atAngle (t - Real.pi), ⟨t - Real.pi, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
      congr 1
      have heq : t + Real.pi = (t - Real.pi) + 2 * Real.pi := by ring
      rw [heq, hadd2pi]
    · rintro ⟨_, ⟨t, ⟨ht1, ht2⟩, rfl⟩, rfl⟩
      refine ⟨t + Real.pi, ⟨by linarith, by linarith⟩, ?_⟩
      congr 1
      have heq : t + Real.pi + Real.pi = t + 2 * Real.pi := by ring
      rw [heq, hadd2pi]

theorem realConfig_arc_Icc_right (D : RealConfigJointData) (j : ℕ) :
    (D.F (.right j)).atAngle '' Icc (D.l (.right j)) (D.r (.right j)) =
      simIter D.E D.k j '' (D.F₀.atAngle '' Icc D.l₀ D.r₀) := by
  dsimp only [RealConfigJointData.F, RealConfigJointData.l, RealConfigJointData.r,
    realConfigCircle, realArcL, realArcR]
  rw [(D.g.pow j).mapCircle_arc_image D.F₀ D.l₀ D.r₀]
  ext z; simp only [mem_image, RealConfigJointData.g, realSim_pow_f]

theorem realConfig_arc_Ioo_right (D : RealConfigJointData) (j : ℕ) :
    (D.F (.right j)).atAngle '' Ioo (D.l (.right j)) (D.r (.right j)) =
      simIter D.E D.k j '' (D.F₀.atAngle '' Ioo D.l₀ D.r₀) := by
  dsimp only [RealConfigJointData.F, RealConfigJointData.l, RealConfigJointData.r,
    realConfigCircle, realArcL, realArcR]
  rw [mapCircle_Ioo_image (D.g.pow j) D.F₀ D.l₀ D.r₀]
  ext z; simp only [mem_image, RealConfigJointData.g, realSim_pow_f]

theorem realConfig_apex_right (D : RealConfigJointData) (j : ℕ) :
    (D.F (.right j)).atAngle (D.apex (.right j)) =
      simIter D.E D.k j (D.F₀.atAngle D.apex₀) := by
  dsimp only [RealConfigJointData.F, RealConfigJointData.apex, realConfigCircle, realArcApex]
  rw [(D.g.pow j).mapCircle_atAngle_apex D.F₀ D.apex₀]
  exact realSim_pow_f D.E D.hk0 j (D.F₀.atAngle D.apex₀)

theorem realConfig_arc_Icc_left (D : RealConfigJointData) (j : ℕ) :
    (D.F (.left j)).atAngle '' Icc (D.l (.left j)) (D.r (.left j)) =
      mirrorX '' ((D.F (.right j)).atAngle '' Icc (D.l (.right j)) (D.r (.right j))) := by
  dsimp only [RealConfigJointData.F, RealConfigJointData.l, RealConfigJointData.r,
    realConfigCircle, realArcL, realArcR]
  rw [Similar.mirrorX.mapCircle_arc_image]
  ext z; simp only [mem_image, similar_mirrorX_f]

theorem realConfig_arc_Ioo_left (D : RealConfigJointData) (j : ℕ) :
    (D.F (.left j)).atAngle '' Ioo (D.l (.left j)) (D.r (.left j)) =
      mirrorX '' ((D.F (.right j)).atAngle '' Ioo (D.l (.right j)) (D.r (.right j))) := by
  dsimp only [RealConfigJointData.F, RealConfigJointData.l, RealConfigJointData.r,
    realConfigCircle, realArcL, realArcR]
  rw [mapCircle_Ioo_image Similar.mirrorX]
  ext z; simp only [mem_image, similar_mirrorX_f]

theorem realConfig_apex_left (D : RealConfigJointData) (j : ℕ) :
    (D.F (.left j)).atAngle (D.apex (.left j)) =
      mirrorX ((D.F (.right j)).atAngle (D.apex (.right j))) := by
  dsimp only [RealConfigJointData.F, RealConfigJointData.apex, realConfigCircle, realArcApex]
  rw [Similar.mirrorX.mapCircle_atAngle_apex]
  exact similar_mirrorX_f _

/-- 单圆同弧不同点标签（纯几何，不依赖 `T`）。 -/
def circleArcTag (D : RealConfigJointData) (idx : RealConfigIdx) (p q : P) : Prop :=
  ∃ a c : ℝ,
    a ∈ Icc (D.l idx) (D.r idx) ∧
    c ∈ Icc (D.l idx) (D.r idx) ∧
    a ≠ c ∧
    p = (D.F idx).atAngle a ∧ q = (D.F idx).atAngle c

/-- 单圆内部辐条横截标签（纯几何，不依赖 `T`）。 -/
def circleCrossTag (D : RealConfigJointData) (idx : RealConfigIdx) (p q : P) : Prop :=
  ∃ t ∈ Ioo (D.l idx) (D.r idx),
    Crosses p q ((D.F idx).atAngle (D.apex idx)) ((D.F idx).atAngle t)

/-- 右臂纯几何扇形标签：中央圆弧/非池中央辐条横截、或任意右臂换向圆 `j` 的同弧不同点/内部辐条横截。 -/
def rightTag (D : RealConfigJointData) (p q : P) : Prop :=
  circleArcTag D .center p q ∨
  (circleCrossTag D .center p q ∧ (p ∉ rightPool D ∨ q ∉ rightPool D)) ∨
  (∃ j : ℕ, circleArcTag D (.right j) p q) ∨
  (∃ j : ℕ, circleCrossTag D (.right j) p q)

/-- 左臂纯几何扇形标签：中央圆弧/非池中央辐条横截、或任意左臂换向圆 `j` 的同弧不同点/内部辐条横截。 -/
def leftTag (D : RealConfigJointData) (p q : P) : Prop :=
  circleArcTag D .center p q ∨
  (circleCrossTag D .center p q ∧ (p ∉ leftPool D ∨ q ∉ leftPool D)) ∨
  (∃ j : ℕ, circleArcTag D (.left j) p q) ∨
  (∃ j : ℕ, circleCrossTag D (.left j) p q)

/-- `rightPool D` 中任意点均严格位于单位圆外（因而绝不在中央圆周上）。 -/
theorem rightPool_strict_outside_central (D : RealConfigJointData) {z : P} (hz : z ∈ rightPool D) :
    1 < dist (0 : P) z := by
  have hineqs := concrete_param_tail_ineqs D.hk_lo D.hk_hi D.hm_lo D.hm_hi
    D.hEx D.hEnorm D.hdiff D.hsum D.hmirrorE
  have htail := central_tail_strict_outside D.hk0 D.hk1 D.hm0 (by norm_num : (0 : ℝ) ≤ 987)
    hineqs.2.2.2.1
  rcases hz with hT | hE
  · obtain ⟨j, ⟨w, hw, rfl⟩⟩ := mem_iUnion.mp hT
    cases j with
    | zero => simpa [simIter_zero] using D.hcent_T0 w hw
    | succ m => exact htail.2 (m + 1) (Nat.succ_pos m) w (D.hT0_max w hw)
  · rw [mem_singleton_iff] at hE; subst hE; exact htail.1

private lemma circleArcTag_atAngle_ne (D : RealConfigJointData) (idx : RealConfigIdx)
    {a c : ℝ} (ha : a ∈ Icc (D.l idx) (D.r idx)) (hc : c ∈ Icc (D.l idx) (D.r idx)) (hne : a ≠ c) :
    (D.F idx).atAngle a ≠ (D.F idx).atAngle c := by
  intro heq
  have hord := realArc_order D.g D.hX_pos D.hX_width D.hlr₀ D.hrd₀ D.hdl₀ idx
  dsimp only [RealConfigJointData.l, RealConfigJointData.r] at ha hc
  have hlt2pi : |c - a| < 2 * Real.pi := by
    rw [abs_lt]; constructor <;> linarith [ha.1, ha.2, hc.1, hc.2, hord.1, hord.2.1, hord.2.2]
  have hdiff_ne : c - a ≠ 0 := sub_ne_zero.mpr hne.symm
  have hhalf_ne : Real.sin ((c - a) / 2) ≠ 0 := by
    rcases lt_or_gt_of_ne hdiff_ne with hlt | hgt
    · have h1 : 0 < Real.sin ((a - c) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [(abs_lt.mp hlt2pi).1])
      have h2 : Real.sin ((c - a) / 2) = -Real.sin ((a - c) / 2) := by
        rw [← Real.sin_neg]; congr 1; ring
      linarith
    · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [(abs_lt.mp hlt2pi).2])).ne'
  have hdist : dist ((D.F idx).atAngle a) ((D.F idx).atAngle c) = 0 := by rw [heq, dist_self]
  have hsq : dist ((D.F idx).atAngle a) ((D.F idx).atAngle c) ^ 2 =
      4 * (D.F idx).r ^ 2 * Real.sin ((c - a) / 2) ^ 2 := by
    rw [dist_eq_norm, norm2]
    simp only [PiLp.sub_apply, (D.F idx).x, (D.F idx).y, add_sub_add_left_eq_sub, ← mul_sub]
    have hcos : Real.cos a - Real.cos c = 2 * Real.sin ((c - a) / 2) * Real.sin ((a + c) / 2) := by
      rw [Real.cos_sub_cos]
      have : (a - c) / 2 = -((c - a) / 2) := by ring
      rw [this, Real.sin_neg]; ring
    have hsin : Real.sin a - Real.sin c = -2 * Real.sin ((c - a) / 2) * Real.cos ((a + c) / 2) := by
      rw [Real.sin_sub_sin]
      have : (a - c) / 2 = -((c - a) / 2) := by ring
      rw [this, Real.sin_neg]; ring
    rw [hcos, hsin]
    have hpyth := Real.sin_sq_add_cos_sq ((a + c) / 2)
    nlinarith
  rw [hdist] at hsq
  have hpos : 0 < 4 * (D.F idx).r ^ 2 * Real.sin ((c - a) / 2) ^ 2 := by
    have hr := (D.F idx).pos
    have hs : 0 < Real.sin ((c - a) / 2) ^ 2 := sq_pos_of_ne_zero hhalf_ne
    positivity
  linarith

/-- **消除右臂 `Window.keep` 前提**：`rightTag D` 在 `rightPool D` 上关于 `D.g` 精确不变。 -/
theorem rightTag_keep (D : RealConfigJointData) :
    ∀ x ∈ rightPool D, ∀ y ∈ rightPool D, rightTag D x y → rightTag D (D.g.f x) (D.g.f y) := by
  intro x hx y hy htag
  rcases htag with hcent | ⟨_, hnot⟩ | ⟨j, harc⟩ | ⟨j, hcross⟩
  · -- `x ∈ rightPool D` 严格在单位圆外，与中央圆弧矛盾
    obtain ⟨a, _, _, _, _, rfl, _⟩ := hcent
    have hdist : dist (0 : P) ((D.F .center).atAngle a) = 1 := by
      have h := (D.F .center).dist_center_atAngle a
      change dist D.F_c.center (D.F_c.atAngle a) = D.F_c.r at h
      rwa [D.hc_center, D.hc_r] at h
    linarith [rightPool_strict_outside_central D hx]
  · -- 非池守卫自动排除 `x, y ∈ rightPool D`
    rcases hnot with hnx | hny
    · exact (hnx hx).elim
    · exact (hny hy).elim
  · -- 右臂第 `j` 层换向圆弧 → 第 `j + 1` 层换向圆弧
    right; right; left
    refine ⟨j + 1, ?_⟩
    obtain ⟨a, c, ha, hc, hne, rfl, rfl⟩ := harc
    have hxy_ne : (D.F (.right j)).atAngle a ≠ (D.F (.right j)).atAngle c :=
      circleArcTag_atAngle_ne D (.right j) ha hc hne
    have hmem_a : D.g.f ((D.F (.right j)).atAngle a) ∈
        (D.F (.right (j + 1))).atAngle '' Icc (D.l (.right (j + 1))) (D.r (.right (j + 1))) := by
      rw [realConfig_arc_Icc_right]
      have ha' : (D.F (.right j)).atAngle a ∈
          simIter D.E D.k j '' (D.F₀.atAngle '' Icc D.l₀ D.r₀) := by
        rw [← realConfig_arc_Icc_right]; exact ⟨a, ha, rfl⟩
      obtain ⟨w, hw, hweq⟩ := ha'
      refine ⟨w, hw, ?_⟩
      rw [simIter_succ, hweq]
      exact (realSim_f D.E D.hk0 _).symm
    have hmem_c : D.g.f ((D.F (.right j)).atAngle c) ∈
        (D.F (.right (j + 1))).atAngle '' Icc (D.l (.right (j + 1))) (D.r (.right (j + 1))) := by
      rw [realConfig_arc_Icc_right]
      have hc' : (D.F (.right j)).atAngle c ∈
          simIter D.E D.k j '' (D.F₀.atAngle '' Icc D.l₀ D.r₀) := by
        rw [← realConfig_arc_Icc_right]; exact ⟨c, hc, rfl⟩
      obtain ⟨w, hw, hweq⟩ := hc'
      refine ⟨w, hw, ?_⟩
      rw [simIter_succ, hweq]
      exact (realSim_f D.E D.hk0 _).symm
    obtain ⟨a', ha', ha'eq⟩ := hmem_a
    obtain ⟨c', hc', hc'eq⟩ := hmem_c
    refine ⟨a', c', ha', hc', ?_, ha'eq.symm, hc'eq.symm⟩
    intro heq
    apply hxy_ne
    have hfg : D.g.f ((D.F (.right j)).atAngle a) = D.g.f ((D.F (.right j)).atAngle c) := by
      rw [← ha'eq, ← hc'eq, heq]
    have hd : dist (D.g.f ((D.F (.right j)).atAngle a)) (D.g.f ((D.F (.right j)).atAngle c)) = 0 := by
      rw [hfg, dist_self]
    rw [D.g.scale] at hd
    exact dist_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left D.g.pos.ne')
  · -- 右臂第 `j` 层辐条横截 → 第 `j + 1` 层辐条横截
    right; right; right
    refine ⟨j + 1, ?_⟩
    obtain ⟨t, ht, hcr⟩ := hcross
    have hmem_t : D.g.f ((D.F (.right j)).atAngle t) ∈
        (D.F (.right (j + 1))).atAngle '' Ioo (D.l (.right (j + 1))) (D.r (.right (j + 1))) := by
      rw [realConfig_arc_Ioo_right]
      have ht' : (D.F (.right j)).atAngle t ∈
          simIter D.E D.k j '' (D.F₀.atAngle '' Ioo D.l₀ D.r₀) := by
        rw [← realConfig_arc_Ioo_right]; exact ⟨t, ht, rfl⟩
      obtain ⟨w, hw, hweq⟩ := ht'
      refine ⟨w, hw, ?_⟩
      rw [simIter_succ, hweq]
      exact (realSim_f D.E D.hk0 _).symm
    obtain ⟨t', ht', ht'eq⟩ := hmem_t
    have hapex : D.g.f ((D.F (.right j)).atAngle (D.apex (.right j))) =
        (D.F (.right (j + 1))).atAngle (D.apex (.right (j + 1))) := by
      rw [realConfig_apex_right, realConfig_apex_right, simIter_succ]
      exact realSim_f D.E D.hk0 _
    refine ⟨t', ht', ?_⟩
    rw [← hapex, ht'eq]
    exact D.g.transverse hcr

private lemma central_atAngle_mirrorX (D : RealConfigJointData) (t : ℝ) :
    mirrorX ((D.F .center).atAngle t) = (D.F .center).atAngle (Real.pi - t) := by
  apply PiLp.ext; intro i; fin_cases i
  · change -(D.F_c.atAngle t 0) = D.F_c.atAngle (Real.pi - t) 0
    rw [D.F_c.x, D.F_c.x, D.hc_center, D.hc_r, Real.cos_pi_sub]; simp
  · change D.F_c.atAngle t 1 = D.F_c.atAngle (Real.pi - t) 1
    rw [D.F_c.y, D.F_c.y, D.hc_center, D.hc_r, Real.sin_pi_sub]

/-- **标签镜像转移定理**：`mirrorX` 将 `rightTag D` 完整映射为 `leftTag D`。 -/
theorem rightTag_mirror (D : RealConfigJointData) :
    ∀ x y, rightTag D x y → leftTag D (mirrorX x) (mirrorX y) := by
  intro x y htag
  rcases htag with hcent | ⟨hcc, hnot⟩ | ⟨j, harc⟩ | ⟨j, hcross⟩
  · left
    obtain ⟨a, c, ha, hc, hne, rfl, rfl⟩ := hcent
    refine ⟨Real.pi - a, Real.pi - c, ?_, ?_, ?_,
      central_atAngle_mirrorX D a, central_atAngle_mirrorX D c⟩
    · dsimp [RealConfigJointData.l, RealConfigJointData.r, realArcL, realArcR] at ha ⊢
      exact ⟨by linarith [ha.2], by linarith [ha.1]⟩
    · dsimp [RealConfigJointData.l, RealConfigJointData.r, realArcL, realArcR] at hc ⊢
      exact ⟨by linarith [hc.2], by linarith [hc.1]⟩
    · intro heq; apply hne; linarith
  · right; left
    obtain ⟨t, ht, hcr⟩ := hcc
    refine ⟨⟨Real.pi - t, ?_, ?_⟩, ?_⟩
    · dsimp [RealConfigJointData.l, RealConfigJointData.r, realArcL, realArcR] at ht ⊢
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · have htr := Lean12J.yAxisMirror.transverse hcr
      simp only [yAxisMirror_f_eq_mirrorX] at htr
      have hap : mirrorX ((D.F .center).atAngle (D.apex .center)) =
          (D.F .center).atAngle (D.apex .center) := by
        change mirrorX (D.F_c.atAngle (3 * Real.pi / 2)) = D.F_c.atAngle (3 * Real.pi / 2)
        rw [centralCircle_atAngle_apex_eq_zCorner D.F_c D.hc_center D.hc_r]
        apply PiLp.ext; intro i; fin_cases i <;> simp [mirrorX, zCorner]
      rwa [hap, central_atAngle_mirrorX] at htr
    · rcases hnot with hnx | hny
      · left; rintro ⟨w, hw, hweq⟩
        have : w = x := by
          have := congrArg mirrorX hweq
          simpa [mirrorX_involutive] using this
        subst this; exact hnx hw
      · right; rintro ⟨w, hw, hweq⟩
        have : w = y := by
          have := congrArg mirrorX hweq
          simpa [mirrorX_involutive] using this
        subst this; exact hny hw
  · right; right; left
    refine ⟨j, ?_⟩
    obtain ⟨a, c, ha, hc, hne, rfl, rfl⟩ := harc
    have hxy_ne : (D.F (.right j)).atAngle a ≠ (D.F (.right j)).atAngle c :=
      circleArcTag_atAngle_ne D (.right j) ha hc hne
    have hma : mirrorX ((D.F (.right j)).atAngle a) ∈
        (D.F (.left j)).atAngle '' Icc (D.l (.left j)) (D.r (.left j)) := by
      rw [realConfig_arc_Icc_left]; exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    have hmc : mirrorX ((D.F (.right j)).atAngle c) ∈
        (D.F (.left j)).atAngle '' Icc (D.l (.left j)) (D.r (.left j)) := by
      rw [realConfig_arc_Icc_left]; exact ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    obtain ⟨a', ha', ha'eq⟩ := hma
    obtain ⟨c', hc', hc'eq⟩ := hmc
    refine ⟨a', c', ha', hc', ?_, ha'eq.symm, hc'eq.symm⟩
    intro heq
    apply hxy_ne
    have hm : mirrorX ((D.F (.right j)).atAngle a) = mirrorX ((D.F (.right j)).atAngle c) := by
      rw [← ha'eq, ← hc'eq, heq]
    have := congrArg mirrorX hm
    simpa [mirrorX_involutive] using this
  · right; right; right
    refine ⟨j, ?_⟩
    obtain ⟨t, ht, hcr⟩ := hcross
    have hmt : mirrorX ((D.F (.right j)).atAngle t) ∈
        (D.F (.left j)).atAngle '' Ioo (D.l (.left j)) (D.r (.left j)) := by
      rw [realConfig_arc_Ioo_left]; exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    obtain ⟨t', ht', ht'eq⟩ := hmt
    have htr := Lean12J.yAxisMirror.transverse hcr
    simp only [yAxisMirror_f_eq_mirrorX] at htr
    rw [← realConfig_apex_left, ← ht'eq] at htr
    exact ⟨t', ht', htr⟩

/-- 反向镜像转移：`mirrorX` 亦将 `leftTag D` 完整映射回 `rightTag D`。 -/
theorem leftTag_mirror (D : RealConfigJointData) :
    ∀ x y, leftTag D x y → rightTag D (mirrorX x) (mirrorX y) := by
  intro x y htag
  rcases htag with hcent | ⟨hcc, hnot⟩ | ⟨j, harc⟩ | ⟨j, hcross⟩
  · left
    obtain ⟨a, c, ha, hc, hne, rfl, rfl⟩ := hcent
    refine ⟨Real.pi - a, Real.pi - c, ?_, ?_, ?_,
      central_atAngle_mirrorX D a, central_atAngle_mirrorX D c⟩
    · dsimp [RealConfigJointData.l, RealConfigJointData.r, realArcL, realArcR] at ha ⊢
      exact ⟨by linarith [ha.2], by linarith [ha.1]⟩
    · dsimp [RealConfigJointData.l, RealConfigJointData.r, realArcL, realArcR] at hc ⊢
      exact ⟨by linarith [hc.2], by linarith [hc.1]⟩
    · intro heq; apply hne; linarith
  · right; left
    obtain ⟨t, ht, hcr⟩ := hcc
    refine ⟨⟨Real.pi - t, ?_, ?_⟩, ?_⟩
    · dsimp [RealConfigJointData.l, RealConfigJointData.r, realArcL, realArcR] at ht ⊢
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · have htr := Lean12J.yAxisMirror.transverse hcr
      simp only [yAxisMirror_f_eq_mirrorX] at htr
      have hap : mirrorX ((D.F .center).atAngle (D.apex .center)) =
          (D.F .center).atAngle (D.apex .center) := by
        change mirrorX (D.F_c.atAngle (3 * Real.pi / 2)) = D.F_c.atAngle (3 * Real.pi / 2)
        rw [centralCircle_atAngle_apex_eq_zCorner D.F_c D.hc_center D.hc_r]
        apply PiLp.ext; intro i; fin_cases i <;> simp [mirrorX, zCorner]
      rwa [hap, central_atAngle_mirrorX] at htr
    · rcases hnot with hnx | hny
      · left; intro hmem; exact hnx ⟨mirrorX x, hmem, mirrorX_involutive x⟩
      · right; intro hmem; exact hny ⟨mirrorX y, hmem, mirrorX_involutive y⟩
  · right; right; left
    refine ⟨j, ?_⟩
    obtain ⟨a, c, ha, hc, hne, rfl, rfl⟩ := harc
    have hxy_ne : (D.F (.left j)).atAngle a ≠ (D.F (.left j)).atAngle c :=
      circleArcTag_atAngle_ne D (.left j) ha hc hne
    have hma : (D.F (.left j)).atAngle a ∈
        mirrorX '' ((D.F (.right j)).atAngle '' Icc (D.l (.right j)) (D.r (.right j))) := by
      rw [← realConfig_arc_Icc_left]; exact ⟨a, ha, rfl⟩
    have hmc : (D.F (.left j)).atAngle c ∈
        mirrorX '' ((D.F (.right j)).atAngle '' Icc (D.l (.right j)) (D.r (.right j))) := by
      rw [← realConfig_arc_Icc_left]; exact ⟨c, hc, rfl⟩
    obtain ⟨_, ⟨a', ha', rfl⟩, ha'eq⟩ := hma
    obtain ⟨_, ⟨c', hc', rfl⟩, hc'eq⟩ := hmc
    have hma' : mirrorX ((D.F (.left j)).atAngle a) = (D.F (.right j)).atAngle a' := by
      rw [← ha'eq, mirrorX_involutive]
    have hmc' : mirrorX ((D.F (.left j)).atAngle c) = (D.F (.right j)).atAngle c' := by
      rw [← hc'eq, mirrorX_involutive]
    refine ⟨a', c', ha', hc', ?_, hma', hmc'⟩
    intro heq
    apply hxy_ne
    rw [← ha'eq, ← hc'eq, heq]
  · right; right; right
    refine ⟨j, ?_⟩
    obtain ⟨t, ht, hcr⟩ := hcross
    have hmt : (D.F (.left j)).atAngle t ∈
        mirrorX '' ((D.F (.right j)).atAngle '' Ioo (D.l (.right j)) (D.r (.right j))) := by
      rw [← realConfig_arc_Ioo_left]; exact ⟨t, ht, rfl⟩
    obtain ⟨_, ⟨t', ht', rfl⟩, ht'eq⟩ := hmt
    have htr := Lean12J.yAxisMirror.transverse hcr
    simp only [yAxisMirror_f_eq_mirrorX] at htr
    have hap : mirrorX ((D.F (.left j)).atAngle (D.apex (.left j))) =
        (D.F (.right j)).atAngle (D.apex (.right j)) := by
      rw [realConfig_apex_left, mirrorX_involutive]
    have hmt' : mirrorX ((D.F (.left j)).atAngle t) = (D.F (.right j)).atAngle t' := by
      rw [← ht'eq, mirrorX_involutive]
    rw [hap, hmt'] at htr
    exact ⟨t', ht', htr⟩

/-- **消除左臂 `Window.keep` 前提**：由 `rightTag_keep` + `rightTag_mirror` + `leftTag_mirror` 自动导出。 -/
theorem leftTag_keep (D : RealConfigJointData) :
    ∀ x ∈ leftPool D, ∀ y ∈ leftPool D, leftTag D x y → leftTag D ((gLeft D).f x) ((gLeft D).f y) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ htag
  rw [gLeft_f_mirrorX, gLeft_f_mirrorX]
  have hr : rightTag D x y := by
    have := leftTag_mirror D (mirrorX x) (mirrorX y) htag
    rwa [mirrorX_involutive, mirrorX_involutive] at this
  exact rightTag_mirror D _ _ (rightTag_keep D x hx y hy hr)

/-- **全族 `Spokes` → 双臂 `Window.fan` 自动放电**：对任意具备全族 `Spokes` 的同一 `T'`，
    `rightTag D` 与 `leftTag D` 均自动导出 `Barrier T'`！ -/
theorem rightTag_fan_of_spokes (D : RealConfigJointData) {T' : ℕ → Mesh}
    (hspokes : ∀ idx : RealConfigIdx, Spokes T' (D.F idx) (D.l idx) (D.r idx) (D.apex idx)) :
    ∀ x y, rightTag D x y → Barrier T' x y := by
  have hbar_arc : ∀ idx : RealConfigIdx, ∀ a c : ℝ,
      a ∈ Icc (D.l idx) (D.r idx) → c ∈ Icc (D.l idx) (D.r idx) → a ≠ c →
      Barrier T' ((D.F idx).atAngle a) ((D.F idx).atAngle c) := by
    intro idx a c ha hc hne
    have hord := realArc_order D.g D.hX_pos D.hX_width D.hlr₀ D.hrd₀ D.hdl₀ idx
    exact fan_pair (hspokes idx) hord.2.1 hord.2.2 ha hc hne
  have hbar_cross : ∀ idx : RealConfigIdx, ∀ t ∈ Ioo (D.l idx) (D.r idx), ∀ p q : P,
      Crosses p q ((D.F idx).atAngle (D.apex idx)) ((D.F idx).atAngle t) → Barrier T' p q := by
    intro idx t ht p q hcr
    let Rel : P → P → Prop := fun u v => u = (D.F idx).atAngle (D.apex idx) ∧ v = (D.F idx).atAngle t
    refine block_barrier (F := Rel) ?_ ⟨_, _, ⟨rfl, rfl⟩, hcr⟩
    rintro a b ⟨rfl, rfl⟩
    exact hspokes idx t ht
  intro x y htag
  rcases htag with ⟨a, c, ha, hc, hne, rfl, rfl⟩ | ⟨⟨t, ht, hcr⟩, _⟩ |
      ⟨j, a, c, ha, hc, hne, rfl, rfl⟩ | ⟨j, t, ht, hcr⟩
  · exact hbar_arc .center a c ha hc hne
  · exact hbar_cross .center t ht x y hcr
  · exact hbar_arc (.right j) a c ha hc hne
  · exact hbar_cross (.right j) t ht x y hcr

theorem leftTag_fan_of_spokes (D : RealConfigJointData) {T' : ℕ → Mesh}
    (hspokes : ∀ idx : RealConfigIdx, Spokes T' (D.F idx) (D.l idx) (D.r idx) (D.apex idx)) :
    ∀ x y, leftTag D x y → Barrier T' x y := by
  have hbar_arc : ∀ idx : RealConfigIdx, ∀ a c : ℝ,
      a ∈ Icc (D.l idx) (D.r idx) → c ∈ Icc (D.l idx) (D.r idx) → a ≠ c →
      Barrier T' ((D.F idx).atAngle a) ((D.F idx).atAngle c) := by
    intro idx a c ha hc hne
    have hord := realArc_order D.g D.hX_pos D.hX_width D.hlr₀ D.hrd₀ D.hdl₀ idx
    exact fan_pair (hspokes idx) hord.2.1 hord.2.2 ha hc hne
  have hbar_cross : ∀ idx : RealConfigIdx, ∀ t ∈ Ioo (D.l idx) (D.r idx), ∀ p q : P,
      Crosses p q ((D.F idx).atAngle (D.apex idx)) ((D.F idx).atAngle t) → Barrier T' p q := by
    intro idx t ht p q hcr
    let Rel : P → P → Prop := fun u v => u = (D.F idx).atAngle (D.apex idx) ∧ v = (D.F idx).atAngle t
    refine block_barrier (F := Rel) ?_ ⟨_, _, ⟨rfl, rfl⟩, hcr⟩
    rintro a b ⟨rfl, rfl⟩
    exact hspokes idx t ht
  intro x y htag
  rcases htag with ⟨a, c, ha, hc, hne, rfl, rfl⟩ | ⟨⟨t, ht, hcr⟩, _⟩ |
      ⟨j, a, c, ha, hc, hne, rfl, rfl⟩ | ⟨j, t, ht, hcr⟩
  · exact hbar_arc .center a c ha hc hne
  · exact hbar_cross .center t ht x y hcr
  · exact hbar_arc (.left j) a c ha hc hne
  · exact hbar_cross (.left j) t ht x y hcr

/-! ## 第四部分：`R12K` 全局空圆 `a2` 直接接入 `R12J.LocalWalls`（消除 `hO2_L0`、`hO2_L2`、`htag_eq` 与 `wP1` 圆周归属） -/

/-- `R12J` 所需的最小化右臂局部壁证书（已消除 `hO2_L0`、`hO2_L2`、`pocket_in_pool`、`htag_eq`
    以及 `P1` 的 `rightPool` 归属与 `dist P1 O2 = r2 * m`）：
    仅保留 `FourGuards`、`a2` 圆心/半径与 4 个见证盒（其中 `P1` 直接绑定 `a2` 扇形顶点）及三锥覆盖。 -/
structure ReducedLocalWallsCert (D : RealConfigJointData) : Prop where
  fg : FourGuards (rightPool D) D.E D.m
  o2x : |((D.F (.right 2)).center - D.E) 0 - (-0.9990) * D.m| ≤ 0.0001 * D.m
  o2y : |((D.F (.right 2)).center - D.E) 1 - (-0.3899) * D.m| ≤ 0.0001 * D.m
  r2b : |(D.F (.right 2)).r / D.m - 1.0699| ≤ 0.0001
  p1x : |((D.F (.right 2)).atAngle (D.apex (.right 2)) - D.E) 0 - (-0.0258) * D.m| ≤ 0.0001 * D.m
  p1y : |((D.F (.right 2)).atAngle (D.apex (.right 2)) - D.E) 1 - 0.0545 * D.m| ≤ 0.0001 * D.m
  wA90 : Lean12J.CircleBoxAt (rightPool D) D.E D.m (D.F (.right 2)).center
    ((D.F (.right 2)).r / D.m) 0.0420 (-0.1428)
  wD12 : Lean12J.BoxAt (rightPool D) D.E D.m 0.0593 0.0621
  wD15 : Lean12J.BoxAt (rightPool D) D.E D.m 0.1856 0.0855
  hsec : ∀ p ∈ shell (right D.K) D.E D.m D.k 0,
    0.45 * D.m ≤ dist p D.E → dist p D.E < 8.02 * D.m → Lean12J.InThreeSectors D.E p

/-- 由 `ReducedLocalWallsCert` 的 `P1` 盒不等式自动导出 `0.0171 * m < dist P1 E < 0.45 * m`
    （从而自动排除 `p = P1` 与 `q = P1`，放电 `htag_eq`！）。 -/
theorem apex2_dist_bounds (D : RealConfigJointData) (cert : ReducedLocalWallsCert D) :
    0.0171 * D.m < dist ((D.F (.right 2)).atAngle (D.apex (.right 2))) D.E ∧
    dist ((D.F (.right 2)).atAngle (D.apex (.right 2))) D.E < 0.45 * D.m := by
  let P1 := (D.F (.right 2)).atAngle (D.apex (.right 2))
  have hm := D.hm0
  have hx := abs_le.mp cert.p1x
  have hy := abs_le.mp cert.p1y
  have hsq_eq : dist P1 D.E ^ 2 = (P1 - D.E) 0 ^ 2 + (P1 - D.E) 1 ^ 2 := by
    rw [dist_eq_norm, norm2]; ring
  have hx_lo : (0.0257 * D.m) ^ 2 ≤ (P1 - D.E) 0 ^ 2 := by nlinarith only [hx.1, hx.2, hm]
  have hy_lo : (0.0544 * D.m) ^ 2 ≤ (P1 - D.E) 1 ^ 2 := by nlinarith only [hy.1, hy.2, hm]
  have hx_hi : (P1 - D.E) 0 ^ 2 ≤ (0.0259 * D.m) ^ 2 := by nlinarith only [hx.1, hx.2, hm]
  have hy_hi : (P1 - D.E) 1 ^ 2 ≤ (0.0546 * D.m) ^ 2 := by nlinarith only [hy.1, hy.2, hm]
  have hdn : 0 ≤ dist P1 D.E := dist_nonneg
  constructor
  · have h1 : (0.0171 * D.m) ^ 2 < dist P1 D.E ^ 2 := by nlinarith only [hsq_eq, hx_lo, hy_lo, hm]
    nlinarith only [h1, hdn, hm]
  · have h2 : dist P1 D.E ^ 2 < (0.45 * D.m) ^ 2 := by nlinarith only [hsq_eq, hx_hi, hy_hi, hm]
    nlinarith only [h2, hdn, hm]

/-- 由 `IsCompact D.T0` 与单层二进圆弧采样 `hT0_sub`，自动推出整条闭圆弧 `F₀ '' Icc l₀ r₀ ⊆ D.T0`
    （从而 `a2` 弧上任意角点如 `A90 = a2(0.90)` 自动属于 `rightPool D` 且精确满足 `dist z O2 = r2 * m`）。 -/
theorem arc_Icc_subset_T0 (D : RealConfigJointData)
    (hT0_compact : IsCompact D.T0) (A_T0 : SiteApprox D.T0)
    (hT0_sub : ∀ m, arcFinset D.F₀ D.l₀ D.r₀ D.apex₀ m ⊆ A_T0.sites m) :
    D.F₀.atAngle '' Icc D.l₀ D.r₀ ⊆ D.T0 := by
  rintro _ ⟨t, ht, rfl⟩
  have hcont : Continuous D.F₀.atAngle := by
    have h0 : Continuous (fun s : ℝ => D.F₀.center 0 + D.F₀.r * Real.cos s) :=
      continuous_const.add (continuous_const.mul Real.continuous_cos)
    have h1 : Continuous (fun s : ℝ => D.F₀.center 1 + D.F₀.r * Real.sin s) :=
      continuous_const.add (continuous_const.mul Real.continuous_sin)
    have hpi : Continuous (fun s : ℝ => (fun i : Fin 2 =>
        if i = 0 then D.F₀.center 0 + D.F₀.r * Real.cos s
        else D.F₀.center 1 + D.F₀.r * Real.sin s)) :=
      continuous_pi fun i => by fin_cases i <;> simpa using ‹_›
    have heq : D.F₀.atAngle = fun s => WithLp.toLp 2 (fun i : Fin 2 =>
        if i = 0 then D.F₀.center 0 + D.F₀.r * Real.cos s
        else D.F₀.center 1 + D.F₀.r * Real.sin s) := by
      funext s; apply PiLp.ext; intro i; fin_cases i
      · simp [D.F₀.x]
      · simp [D.F₀.y]
    rw [heq]
    exact (PiLp.continuous_toLp 2 _).comp hpi
  have happrox : ∀ n : ℕ, ∃ s ∈ dyadicGrid D.l₀ D.r₀ n,
      |s - t| ≤ (D.r₀ - D.l₀) / (2 : ℝ) ^ n := by
    intro n
    have hlen : 0 < D.r₀ - D.l₀ := sub_pos.mpr D.hlr₀
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    let u : ℝ := (t - D.l₀) / (D.r₀ - D.l₀) * (2 : ℝ) ^ n
    have hu0 : 0 ≤ u := by
      dsimp only [u]
      exact mul_nonneg (div_nonneg (sub_nonneg.mpr ht.1) hlen.le) h2pos.le
    have hu_le : u ≤ (2 : ℝ) ^ n := by
      dsimp only [u]
      have h1 : (t - D.l₀) / (D.r₀ - D.l₀) ≤ 1 := (div_le_one hlen).mpr (by linarith [ht.2])
      nlinarith
    let k : ℕ := Nat.floor u
    have hk_le_u : (k : ℝ) ≤ u := Nat.floor_le hu0
    have hu_lt_k1 : u < (k : ℝ) + 1 := Nat.lt_floor_add_one u
    have hk_le_2n : k ≤ 2 ^ n := by
      have hcast : (k : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
        simpa [Nat.cast_pow, Nat.cast_ofNat] using hk_le_u.trans hu_le
      exact Nat.cast_le.mp hcast
    refine ⟨dyadicPt D.l₀ D.r₀ n k,
      Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le_2n), rfl⟩, ?_⟩
    have hdiff : dyadicPt D.l₀ D.r₀ n k - t = ((k : ℝ) - u) * ((D.r₀ - D.l₀) / (2 : ℝ) ^ n) := by
      dsimp only [dyadicPt, u]
      field_simp [hlen.ne', h2pos.ne']
      ring
    rw [hdiff, abs_mul, abs_of_pos (div_pos hlen h2pos)]
    have habs : |(k : ℝ) - u| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    nlinarith [div_pos hlen h2pos]
  choose seq hseq_mem hseq_err using happrox
  have hseq_lim : Tendsto seq atTop (𝓝 t) := by
    have h0 : Tendsto (fun n : ℕ => (D.r₀ - D.l₀) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa [div_eq_mul_inv, inv_pow, one_div] using hinv.const_mul (D.r₀ - D.l₀)
    have hdist : Tendsto (fun n => dist (seq n) t) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h0
      simpa [Real.dist_eq] using hseq_err n
    exact tendsto_iff_dist_tendsto_zero.mpr hdist
  have hpt_lim : Tendsto (fun n => D.F₀.atAngle (seq n)) atTop (𝓝 (D.F₀.atAngle t)) :=
    (hcont.tendsto t).comp hseq_lim
  refine hT0_compact.isClosed.mem_of_tendsto hpt_lim (Eventually.of_forall fun n => ?_)
  exact A_T0.subset n (hT0_sub n (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨seq n, hseq_mem n, rfl⟩)))

/-- 若 `A90` 由 `a2` 弧上角 `tA90 ∈ Icc (D.l (.right 2)) (D.r (.right 2))` 给出，则自动满足 `CircleBoxAt` 的池归属与圆周等式！ -/
theorem wA90_of_arc_angle (D : RealConfigJointData)
    (hT0_compact : IsCompact D.T0) (A_T0 : SiteApprox D.T0)
    (hT0_sub : ∀ m, arcFinset D.F₀ D.l₀ D.r₀ D.apex₀ m ⊆ A_T0.sites m)
    {tA90 : ℝ} (ht : tA90 ∈ Icc (D.l (.right 2)) (D.r (.right 2)))
    (hx : |((D.F (.right 2)).atAngle tA90 - D.E) 0 - 0.0420 * D.m| ≤ 0.0001 * D.m)
    (hy : |((D.F (.right 2)).atAngle tA90 - D.E) 1 - (-0.1428) * D.m| ≤ 0.0001 * D.m) :
    Lean12J.CircleBoxAt (rightPool D) D.E D.m (D.F (.right 2)).center
      ((D.F (.right 2)).r / D.m) 0.0420 (-0.1428) := by
  have hmem_arc : (D.F (.right 2)).atAngle tA90 ∈
      simIter D.E D.k 2 '' (D.F₀.atAngle '' Icc D.l₀ D.r₀) := by
    rw [← realConfig_arc_Icc_right]
    exact ⟨tA90, ht, rfl⟩
  obtain ⟨w, hw, hweq⟩ := hmem_arc
  have hwT0 : w ∈ D.T0 := arc_Icc_subset_T0 D hT0_compact A_T0 hT0_sub hw
  refine ⟨(D.F (.right 2)).atAngle tA90,
    Or.inl (mem_iUnion.mpr ⟨2, ⟨w, hwT0, hweq⟩⟩), ?_, hx, hy⟩
  rw [div_mul_cancel₀ _ D.hm0.ne', dist_comm]
  exact (D.F (.right 2)).dist_center_atAngle tA90

/-- **核心桥接定理（`R12K` 全局空圆 `a2` → `R12J.Pocket 0`）**：
    彻底消除 `hO2_L0`、`hO2_L2`、`htag_eq` 与 `cert.wP1` 的圆周归属证明！ -/
theorem right_pocket0_of_global_empty (D : RealConfigJointData)
    (hapex0_mem : D.F₀.atAngle D.apex₀ ∈ D.T0)
    (cert : ReducedLocalWallsCert D) :
    Pocket (rightPool D) (rightTag D) (shell (right D.K) D.E D.m D.g.k) D.E D.m D.g.k 0 := by
  let O2 : P := (D.F (.right 2)).center
  let r2 : ℝ := (D.F (.right 2)).r / D.m
  have hr2m : r2 * D.m = (D.F (.right 2)).r := div_mul_cancel₀ _ D.hm0.ne'
  have hP1_pool : (D.F (.right 2)).atAngle (D.apex (.right 2)) ∈ rightPool D := by
    rw [realConfig_apex_right]
    exact Or.inl (mem_iUnion.mpr ⟨2, ⟨D.F₀.atAngle D.apex₀, hapex0_mem, rfl⟩⟩)
  have hP1_circ : dist ((D.F (.right 2)).atAngle (D.apex (.right 2))) O2 = r2 * D.m := by
    rw [hr2m, dist_comm]
    exact (D.F (.right 2)).dist_center_atAngle _
  have hfullCert : Lean12J.PocketCert (rightPool D) D.E D.m O2 r2 :=
    { o2x := cert.o2x
      o2y := cert.o2y
      r2b := cert.r2b
      wP1 := ⟨(D.F (.right 2)).atAngle (D.apex (.right 2)), hP1_pool, hP1_circ, cert.p1x, cert.p1y⟩
      wA90 := cert.wA90
      wD12 := cert.wD12
      wD15 := cert.wD15 }
  have hemp2 := D.global_empty_all (.right 2)
  have hO2_L0 : ∀ p ∈ shell (right D.K) D.E D.m D.g.k 0,
      0.45 * D.m ≤ dist p D.E → dist p D.E < 8.02 * D.m → r2 * D.m ≤ dist p O2 := by
    intro p hp _ _
    rw [hr2m, dist_comm]
    exact hemp2.1 p hp.1.1
  have hO2_L2 : ∀ q ∈ shell (right D.K) D.E D.m D.g.k 2,
      dist q D.E < 0.0171 * D.m → r2 * D.m ≤ dist q O2 := by
    intro q hq _
    rw [hr2m, dist_comm]
    exact hemp2.1 q hq.1.1
  have htag_eq : ∀ p ∈ shell (right D.K) D.E D.m D.g.k 0,
      ∀ q ∈ shell (right D.K) D.E D.m D.g.k 2,
      0.45 * D.m ≤ dist p D.E → dist p D.E < 8.02 * D.m → dist q D.E < 0.0171 * D.m →
      dist p O2 = r2 * D.m → dist q O2 = r2 * D.m → rightTag D p q := by
    intro p hp q hq hplo _ hqhi hp_eq hq_eq
    have hp_on : p ∈ arcTarget (D.F (.right 2)) (D.l (.right 2)) (D.r (.right 2)) (D.apex (.right 2)) :=
      hemp2.2 p hp.1.1 (by rw [dist_comm, hp_eq, hr2m])
    have hq_on : q ∈ arcTarget (D.F (.right 2)) (D.l (.right 2)) (D.r (.right 2)) (D.apex (.right 2)) :=
      hemp2.2 q hq.1.1 (by rw [dist_comm, hq_eq, hr2m])
    have hP1_bds := apex2_dist_bounds D cert
    rcases hp_on with rfl | ⟨a, ha, rfl⟩
    · linarith [hP1_bds.2]
    rcases hq_on with rfl | ⟨c, hc, rfl⟩
    · linarith [hP1_bds.1]
    have hne : a ≠ c := by
      intro heq
      subst heq
      linarith [D.hm0]
    exact Or.inr (Or.inr (Or.inl ⟨2, a, c, ha, hc, hne, rfl, rfl⟩))
  exact Lean12J.pocket0_of_cert D.hm0 hfullCert cert.hsec hO2_L0 hO2_L2 htag_eq

/-! ## 第五部分：双臂 `Window` 构造与 `LocalWalls` / `Adjacent` 镜像转移 -/

/-- 由 `RealConfigJointData`、全局 `Spokes`、右臂 `FourGuards` 与右臂标签伸缩构造右臂 `Window`。 -/
def mkRightWindow (D : RealConfigJointData) {T' : ℕ → Mesh} {h : P → ℝ}
    (hspokes : ∀ idx : RealConfigIdx, Spokes T' (D.F idx) (D.l idx) (D.r idx) (D.apex idx))
    (fg : FourGuards (rightPool D) D.E D.m)
    (hlabelsR : ∀ x ∈ rightPool D, ∀ y ∈ rightPool D,
      |h (D.g.f y) - h (D.g.f x)| = D.k * |h y - h x|) :
    Window D.K (right D.K) D.E D.m D.k T' h :=
  radial (tail_right_of_guards D fg) (right_repeat D) (rightPool_sub_K D)
    (rightPool_copies D) hlabelsR (rightTag D) (rightTag_keep D)
    (rightTag_fan_of_spokes D hspokes)

/-- 左臂标签伸缩自动由右臂标签伸缩 + `h` 镜像差不变推出。 -/
theorem left_labels_of_mirror (D : RealConfigJointData) {h : P → ℝ}
    (hlabelsR : ∀ x ∈ rightPool D, ∀ y ∈ rightPool D,
      |h (D.g.f y) - h (D.g.f x)| = D.k * |h y - h x|)
    (hmirror_h : ∀ x ∈ D.K, ∀ y ∈ D.K, |h (mirrorX y) - h (mirrorX x)| = |h y - h x|) :
    ∀ x ∈ leftPool D, ∀ y ∈ leftPool D,
      |h ((gLeft D).f y) - h ((gLeft D).f x)| = D.k * |h y - h x| := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [gLeft_f_mirrorX, gLeft_f_mirrorX,
    hmirror_h _ (rightPool_sub_K D (rightPool_copies D x hx))
      _ (rightPool_sub_K D (rightPool_copies D y hy)),
    hmirror_h x (rightPool_sub_K D hx) y (rightPool_sub_K D hy)]
  exact hlabelsR x hx y hy

/-- 自动构造左臂 `Window`（零额外左臂几何/标签假设）。 -/
def mkLeftWindow (D : RealConfigJointData) {T' : ℕ → Mesh} {h : P → ℝ}
    (hspokes : ∀ idx : RealConfigIdx, Spokes T' (D.F idx) (D.l idx) (D.r idx) (D.apex idx))
    (fg : FourGuards (rightPool D) D.E D.m)
    (hlabelsR : ∀ x ∈ rightPool D, ∀ y ∈ rightPool D,
      |h (D.g.f y) - h (D.g.f x)| = D.k * |h y - h x|)
    (hmirror_h : ∀ x ∈ D.K, ∀ y ∈ D.K, |h (mirrorX y) - h (mirrorX x)| = |h y - h x|) :
    Window D.K (left D.K) (mirrorX D.E) D.m D.k T' h :=
  radial (tail_left_of_guards D fg) (left_repeat D) (leftPool_sub_K D)
    (leftPool_copies D) (left_labels_of_mirror D hlabelsR hmirror_h)
    (leftTag D) (leftTag_keep D) (leftTag_fan_of_spokes D hspokes)

/-- **右臂 `LocalWalls` 自动装配**：由 `R12K` 全局空圆 `a2` + `ReducedLocalWallsCert` 一步导出。 -/
theorem right_localWalls (D : RealConfigJointData) {T' : ℕ → Mesh} {h : P → ℝ}
    (hspokes : ∀ idx : RealConfigIdx, Spokes T' (D.F idx) (D.l idx) (D.r idx) (D.apex idx))
    (hapex0_mem : D.F₀.atAngle D.apex₀ ∈ D.T0)
    (cert : ReducedLocalWallsCert D)
    (hlabelsR : ∀ x ∈ rightPool D, ∀ y ∈ rightPool D,
      |h (D.g.f y) - h (D.g.f x)| = D.k * |h y - h x|) :
    (mkRightWindow D hspokes cert.fg hlabelsR).LocalWalls :=
  Lean12J.radial_localWalls_of_pocket0 (tail_right_of_guards D cert.fg) (right_repeat D)
    (rightPool_sub_K D) (rightPool_copies D) hlabelsR (rightTag D) (rightTag_keep D)
    (rightTag_fan_of_spokes D hspokes) cert.fg (right_pocket_in_pool D)
    (right_pocket0_of_global_empty D hapex0_mem cert)

private lemma localWalls_of_isometry_eq {M : Similar} (hk : M.k = 1)
    {K BR BL : Set P} {TR TL : ℕ → Mesh} {hR hL : P → ℝ} {e e' : P} {m k : ℝ}
    (he : M.f e = e')
    (WR : Window K BR e m k TR hR) (WL : Window K BL e' m k TL hL)
    (hfront : ∀ x ∈ WR.frontSet, M.f x ∈ WL.frontSet)
    (hbody : ∀ x ∈ WR.bodySet, M.f x ∈ WL.bodySet)
    (hpre : ∀ j, ∀ y ∈ WL.level j, ∃ x ∈ WR.level j, M.f x = y)
    (htag : ∀ x y, WR.tag x y → WL.tag (M.f x) (M.f y))
    (wallsR : WR.LocalWalls) :
    WL.LocalWalls := by
  subst he
  exact Lean12J.localWalls_of_isometry hk WR WL hfront hbody hpre htag wallsR

/-- **左臂 `LocalWalls` 零前提自动镜像导出**：经 `R12J.localWalls_of_isometry` 与 `yAxisMirror` 直接从右臂推出。 -/
theorem left_localWalls_of_right (D : RealConfigJointData) {T' : ℕ → Mesh} {h : P → ℝ}
    (hspokes : ∀ idx : RealConfigIdx, Spokes T' (D.F idx) (D.l idx) (D.r idx) (D.apex idx))
    (fg : FourGuards (rightPool D) D.E D.m)
    (hlabelsR : ∀ x ∈ rightPool D, ∀ y ∈ rightPool D,
      |h (D.g.f y) - h (D.g.f x)| = D.k * |h y - h x|)
    (hmirror_h : ∀ x ∈ D.K, ∀ y ∈ D.K, |h (mirrorX y) - h (mirrorX x)| = |h y - h x|)
    (wallsR : (mkRightWindow D hspokes fg hlabelsR).LocalWalls) :
    (mkLeftWindow D hspokes fg hlabelsR hmirror_h).LocalWalls :=
  localWalls_of_isometry_eq (M := Lean12J.yAxisMirror) rfl (yAxisMirror_f_eq_mirrorX D.E)
    (mkRightWindow D hspokes fg hlabelsR)
    (mkLeftWindow D hspokes fg hlabelsR hmirror_h)
    (fun x hx => by
      rw [yAxisMirror_f_eq_mirrorX]
      exact mirrorX_mem_K D hx)
    (fun x hx => by
      rw [yAxisMirror_f_eq_mirrorX]
      exact ⟨x, hx, rfl⟩)
    (fun j y hy => by
      change y ∈ shell (left D.K) (mirrorX D.E) D.m D.k j at hy
      rw [shell_left_eq_mirrorX_shell_right] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, hx, yAxisMirror_f_eq_mirrorX x⟩)
    (fun x y hxy => by
      rw [yAxisMirror_f_eq_mirrorX, yAxisMirror_f_eq_mirrorX]
      exact rightTag_mirror D x y hxy)
    wallsR

/-- **左臂 `Adjacent` 零前提自动镜像导出**：经 `DT.pull yAxisMirror` 直接从右臂 `R.Adjacent` + `hmirror_h` 推出！ -/
theorem left_adjacent_of_right (D : RealConfigJointData) {T' : ℕ → Mesh} {h : P → ℝ}
    (hspokes : ∀ idx : RealConfigIdx, Spokes T' (D.F idx) (D.l idx) (D.r idx) (D.apex idx))
    (fg : FourGuards (rightPool D) D.E D.m)
    (hlabelsR : ∀ x ∈ rightPool D, ∀ y ∈ rightPool D,
      |h (D.g.f y) - h (D.g.f x)| = D.k * |h y - h x|)
    (hmirror_h : ∀ x ∈ D.K, ∀ y ∈ D.K, |h (mirrorX y) - h (mirrorX x)| = |h y - h x|)
    (adjR : (mkRightWindow D hspokes fg hlabelsR).Adjacent) :
    (mkLeftWindow D hspokes fg hlabelsR hmirror_h).Adjacent := by
  have transfer : ∀ {SR SL : Set P} {i j : ℕ},
      (∀ x ∈ SR, mirrorX x ∈ SL) →
      Check SR (rightTag D) h (shell (right D.K) D.E D.m D.k) i j →
      Check SL (leftTag D) h (shell (left D.K) (mirrorX D.E) D.m D.k) i j := by
    intro SR SL i j hS hchk p' hp' q' hq' s v supp gap
    rw [shell_left_eq_mirrorX_shell_right] at hp' hq'
    obtain ⟨p, hp, rfl⟩ := hp'
    obtain ⟨q, hq, rfl⟩ := hq'
    have hsupp' : Support SL (Lean12J.yAxisMirror.f p) (Lean12J.yAxisMirror.f q) s v := by
      simpa [yAxisMirror_f_eq_mirrorX] using supp
    obtain ⟨b, w, suppR⟩ := pull Lean12J.yAxisMirror
      (fun x hx => by rw [yAxisMirror_f_eq_mirrorX]; exact hS x hx) hsupp'
    rw [mirrorX_dist, hmirror_h p hp.1.1 q hq.1.1] at gap
    exact rightTag_mirror D p q (hchk p hp q hq b w suppR gap)
  constructor
  · intro d hd
    exact transfer (fun x hx => mirrorX_mem_K D hx) (adjR.1 d hd)
  · intro d hd
    exact transfer (fun x hx => ⟨x, hx, rfl⟩) (adjR.2 d hd)

/-- **右臂 `11`/`12` 块消除定理（接入 `R12I.adjacent_of_00_01_pool`）**：
    仅需右臂 `00`/`01` 块（及 `Level 0 ∩ rightPool D` 上的 `pool`-见证版本），
    自动推出完整 `R.Adjacent`（消除 `11` 块 105 格与 `12` 块 196 格）！ -/
theorem right_adjacent_of_00_01_pool (D : RealConfigJointData) {T' : ℕ → Mesh} {h : P → ℝ}
    (hspokes : ∀ idx : RealConfigIdx, Spokes T' (D.F idx) (D.l idx) (D.r idx) (D.apex idx))
    (fg : FourGuards (rightPool D) D.E D.m)
    (hlabelsR : ∀ x ∈ rightPool D, ∀ y ∈ rightPool D,
      |h (D.g.f y) - h (D.g.f x)| = D.k * |h y - h x|)
    (h00 : Check D.K (rightTag D) h (shell (right D.K) D.E D.m D.k) 0 0)
    (h01 : Check D.K (rightTag D) h (shell (right D.K) D.E D.m D.k) 0 1)
    (h00_pool : CoverageLedger.CellOK (rightPool D) (rightTag D) h
      (shell (right D.K) D.E D.m D.k 0 ∩ rightPool D)
      (shell (right D.K) D.E D.m D.k 0 ∩ rightPool D))
    (h01_pool : CoverageLedger.CellOK (rightPool D) (rightTag D) h
      (shell (right D.K) D.E D.m D.k 0 ∩ rightPool D)
      (shell (right D.K) D.E D.m D.k 1)) :
    (mkRightWindow D hspokes fg hlabelsR).Adjacent :=
  LocalFanReduction.adjacent_of_00_01_pool
    (mkRightWindow D hspokes fg hlabelsR) rfl (right_shell_one_preimage D)
    h00 h01 h00_pool h01_pool

/-! ## 第六部分：`Arms.Center` 实例前提消除（`top`、`base`、全池 `Wing`、`arc`、`spokes`） -/

/-- 中央圆顶极点 `(0, 1)` 在 `d ≥ 1` 时必落入双臂二进网格 `arcFinset`！ -/
theorem top_mem_bilateral_arcFinset (F_c : CircleChart) (X : ℝ) {d : ℕ} (hd : 1 ≤ d) :
    F_c.atAngle (Real.pi / 2) ∈
      arcFinset F_c (Real.pi / 2 - 2 * X) (Real.pi / 2 + 2 * X) (3 * Real.pi / 2) d := by
  rw [arcFinset, Finset.mem_insert]
  right
  let k : ℕ := 2 ^ (d - 1)
  have hk_lt : k < 2 ^ d + 1 := by
    have hle : 2 ^ (d - 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le d 1)
    omega
  refine Finset.mem_image.mpr ⟨dyadicPt (Real.pi / 2 - 2 * X) (Real.pi / 2 + 2 * X) d k,
    Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk_lt, rfl⟩, ?_⟩
  congr 1
  have h2d : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
    have hsub : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
    conv_lhs => rw [hsub, pow_succ]
    ring
  have h2pos : (2 : ℝ) ^ (d - 1) ≠ 0 := by positivity
  dsimp only [dyadicPt, k]
  rw [Nat.cast_pow, Nat.cast_ofNat, h2d]
  field_simp [h2pos]
  ring

/-- **消除 `Center.top` 前提**：由单层核心采样 `hCore_sub` + `hdc_lim` 自动证出 `Axial D.K 1`。 -/
theorem axial_top_of_core_sampling (D : RealConfigJointData)
    (A_core : SiteApprox D.Core) (d_c : ℕ → ℕ) (hdc_lim : Tendsto d_c atTop atTop)
    (hCore_sub : ∀ n,
      arcFinset D.F_c (Real.pi / 2 - 2 * D.X) (Real.pi / 2 + 2 * D.X) (3 * Real.pi / 2) (d_c n) ⊆
        A_core.sites n ∪ (A_core.sites n).image mirrorX) :
    Axial D.K 1 := by
  obtain ⟨n, hn⟩ := (hdc_lim.eventually (eventually_ge_atTop 1)).exists
  have hmem := hCore_sub n (top_mem_bilateral_arcFinset D.F_c D.X hn)
  have hK : D.F_c.atAngle (Real.pi / 2) ∈ D.K := by
    rw [Finset.mem_union] at hmem
    rcases hmem with h1 | h2
    · exact Or.inl (Or.inl (Or.inl (A_core.subset n h1)))
    · obtain ⟨w, hw, hweq⟩ := Finset.mem_image.mp h2
      rw [← hweq]
      exact Or.inr ⟨w, Or.inl (Or.inl (A_core.subset n hw)), rfl⟩
  refine ⟨D.F_c.atAngle (Real.pi / 2), hK, ?_, ?_⟩
  · rw [D.F_c.x, D.hc_center, D.hc_r, Real.cos_pi_div_two]; simp
  · rw [D.F_c.y, D.hc_center, D.hc_r, Real.sin_pi_div_two]; simp

/-- **消除 `Center.base` 前提**：由 `hCore_sub 0` 自动证出 `Axial D.K (-1)`。 -/
theorem axial_base_of_core_sampling (D : RealConfigJointData)
    (A_core : SiteApprox D.Core) (d_c : ℕ → ℕ)
    (hCore_sub : ∀ n,
      arcFinset D.F_c (Real.pi / 2 - 2 * D.X) (Real.pi / 2 + 2 * D.X) (3 * Real.pi / 2) (d_c n) ⊆
        A_core.sites n ∪ (A_core.sites n).image mirrorX) :
    Axial D.K (-1) := by
  have hmem := hCore_sub 0 (Finset.mem_insert_self _ _)
  have hK : D.F_c.atAngle (3 * Real.pi / 2) ∈ D.K := by
    rw [Finset.mem_union] at hmem
    rcases hmem with h1 | h2
    · exact Or.inl (Or.inl (Or.inl (A_core.subset 0 h1)))
    · obtain ⟨w, hw, hweq⟩ := Finset.mem_image.mp h2
      rw [← hweq]
      exact Or.inr ⟨w, Or.inl (Or.inl (A_core.subset 0 hw)), rfl⟩
  refine ⟨D.F_c.atAngle (3 * Real.pi / 2), hK, ?_, ?_⟩
  · rw [centralCircle_atAngle_apex_eq_zCorner D.F_c D.hc_center D.hc_r]; simp [zCorner]
  · rw [centralCircle_atAngle_apex_eq_zCorner D.F_c D.hc_center D.hc_r]; simp [zCorner]

/-- 轴向守卫由 `Core` 自动提升至 `D.K`。 -/
theorem axial_guards_of_core (D : RealConfigJointData)
    (hguards : ∀ n, Axial D.Core (Zheight n)) :
    ∀ n, Axial D.K (Zheight n) := by
  intro n
  obtain ⟨z, hz, hx, hy⟩ := hguards n
  exact ⟨z, Or.inl (Or.inl (Or.inl hz)), hx, hy⟩

/-- **消除全池无穷层 `Wing` 与单位圆外条件**：
    仅需一个标量界 `-0.42 ≤ D.E 1 ≤ 0.25` 与单层 `Core` 几何框，即可证出全构型 `D.K` 上全部 `Wing`！ -/
theorem wings_of_core_and_E1 (D : RealConfigJointData)
    (hE1_lo : -0.42 ≤ D.E 1) (hE1_hi : D.E 1 ≤ 0.25)
    (hCore_wing : ∀ p ∈ D.Core, p 0 ≠ 0 → -1.18 < p 1 ∧ p 1 < 1 ∧ -1 - p 1 < p 0) :
    ∀ p ∈ D.K, p 0 ≠ 0 → Wing p := by
  have hcent := D.global_empty_all .center
  have hnorm_ge1 : ∀ z ∈ D.K, 1 ≤ ‖z‖ ^ 2 := by
    intro z hz
    have h1 : 1 ≤ dist (0 : P) z := by
      have h := hcent.1 z hz
      change D.F_c.r ≤ dist D.F_c.center z at h
      rwa [D.hc_center, D.hc_r] at h
    rw [dist_zero_left] at h1
    nlinarith [norm_nonneg z]
  have hwing_mirror : ∀ z, Wing z → Wing (mirrorX z) := by
    intro z ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [mirrorX_apply_one] using h1
    · simpa [mirrorX_apply_one] using h2
    · simpa [mirrorX_apply_zero, mirrorX_apply_one, abs_neg] using h3
    · rwa [mirrorX_norm]
  have hright_wing : ∀ p ∈ rightArm D.Core D.T0 D.E D.k, p 0 ≠ 0 → Wing p := by
    intro p hp hp0
    have hpK : p ∈ D.K := Or.inl hp
    have hge1 := hnorm_ge1 p hpK
    rcases hp with (hcore | hT) | hE
    · obtain ⟨h1, h2, h3⟩ := hCore_wing p hcore hp0
      have hpx : 0 ≤ p 0 := D.hCore_x p hcore
      exact ⟨h1, h2, by rwa [abs_of_nonneg hpx], hge1⟩
    · obtain ⟨j, ⟨w, hw, rfl⟩⟩ := mem_iUnion.mp hT
      have hdist : dist (simIter D.E D.k j w) D.E ≤ 987 * D.m := by
        rw [dist_comm, simIter_dist_fix D.hk0.le]
        have hkj : D.k ^ j ≤ 1 := pow_le_one₀ D.hk0.le D.hk1.le
        have hwmax := D.hT0_max w hw
        have hnn : 0 ≤ dist D.E w := dist_nonneg
        nlinarith [mul_le_mul_of_nonneg_right hkj hnn]
      have hdist_lt : dist (simIter D.E D.k j w) D.E < 0.75 := by nlinarith [D.hm_hi]
      have hdx : |simIter D.E D.k j w 0 - D.E 0| ≤ dist (simIter D.E D.k j w) D.E := by
        have hsq : (simIter D.E D.k j w 0 - D.E 0) ^ 2 ≤ dist (simIter D.E D.k j w) D.E ^ 2 := by
          rw [dist_eq_norm, norm2]; simp only [PiLp.sub_apply]; nlinarith [sq_nonneg (simIter D.E D.k j w 1 - D.E 1)]
        rw [abs_le]; constructor <;> nlinarith [dist_nonneg (x := simIter D.E D.k j w) (y := D.E)]
      have hdy : |simIter D.E D.k j w 1 - D.E 1| ≤ dist (simIter D.E D.k j w) D.E := by
        have hsq : (simIter D.E D.k j w 1 - D.E 1) ^ 2 ≤ dist (simIter D.E D.k j w) D.E ^ 2 := by
          rw [dist_eq_norm, norm2]; simp only [PiLp.sub_apply]; nlinarith [sq_nonneg (simIter D.E D.k j w 0 - D.E 0)]
        rw [abs_le]; constructor <;> nlinarith [dist_nonneg (x := simIter D.E D.k j w) (y := D.E)]
      have hdx_b := abs_le.mp hdx
      have hdy_b := abs_le.mp hdy
      have hpx_pos : 0.31 < simIter D.E D.k j w 0 := by linarith [D.hEx]
      refine ⟨by linarith, by linarith, ?_, hge1⟩
      rw [abs_of_pos (by linarith)]
      linarith
    · rw [mem_singleton_iff] at hE; subst hE
      refine ⟨by linarith, by linarith, ?_, hge1⟩
      rw [abs_of_pos (by linarith [D.hEx])]
      linarith [D.hEx]
  intro p hp hp0
  rcases hp with hr | ⟨w, hw, rfl⟩
  · exact hright_wing p hr hp0
  · have hw0 : w 0 ≠ 0 := by
      intro h; apply hp0; rw [mirrorX_apply_zero, h, neg_zero]
    exact hwing_mirror w (hright_wing w hw hw0)

/-- 奇对称标签校准辅助引理：`h (mirrorX z) = -h z` 且 `h E = U * E 0` 直接给出 `cal` 与 `hmirror_h`。 -/
theorem mirror_h_and_cal_of_odd (D : RealConfigJointData) {h : P → ℝ} {U : ℝ}
    (hodd : ∀ z ∈ D.K, h (mirrorX z) = -h z)
    (hE_val : h D.E = U * D.E 0) :
    (∀ x ∈ D.K, ∀ y ∈ D.K, |h (mirrorX y) - h (mirrorX x)| = |h y - h x|) ∧
    h D.E - h (mirrorX D.E) = U * dist (mirrorX D.E) D.E := by
  constructor
  · intro x hx y hy
    rw [hodd y hy, hodd x hx, show -h y - -h x = -(h y - h x) by ring, abs_neg]
  · have hE_K : D.E ∈ D.K := Or.inl (Or.inr rfl)
    have hdist : dist (mirrorX D.E) D.E = 2 * D.E 0 := by
      have hsq : dist (mirrorX D.E) D.E ^ 2 = (2 * D.E 0) ^ 2 := by
        rw [dist_eq_norm, norm2]
        simp only [PiLp.sub_apply, mirrorX_apply_zero, mirrorX_apply_one]
        ring
      have hpos : 0 < 2 * D.E 0 := by linarith [D.hEx]
      nlinarith [dist_nonneg (x := mirrorX D.E) (y := D.E)]
    rw [hodd D.E hE_K, hdist, hE_val]
    ring

/-! ## 第七部分：同一 `T'` 总装主定理（几何层、无上界下界层、条件 `sharp_adjacent` 层） -/

/-- **总装第一层（纯几何双臂窗口 + `Center` + `LocalWalls` + `Sample` + `Spokes` + `DiscreteWitness`）**：
    不依赖标签函数 `h`、`R.Adjacent`、`Regular` 或任何上界 `Core U`！
    在**同一个**重剖分网格序列 `T'` 上同时构造并证出：
    - 站点守恒、`sub`、双臂端点 `ends`、`Sample T' D.K`；
    - 完整 `Center T' D.K`（已自动消除 `top`、`base`、`arc`、`spokes` 及全池 `Wing`）；
    - 全族 `RealConfigIdx` 的 `Spokes`、`Barrier` 与 `DiscreteWitness` 紧域/`cxt0` 57 点排边；
    - 对任意满足右臂伸缩与镜像差不变的标签函数 `h`，同时交付双臂 `Window` `R, L` 及双臂 `LocalWalls`！ -/
theorem joint_windows_and_center_from_template
    (D : RealConfigJointData)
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
    -- `Center` 最小剩余几何前提（`top`、`base`、`arc`、`spokes` 与全池 `Wing` 均已消除）
    (hguards_core : ∀ n, Axial D.Core (Zheight n))
    (hE1_lo : -0.42 ≤ D.E 1) (hE1_hi : D.E 1 ≤ 0.25)
    (hCore_wing : ∀ p ∈ D.Core, p 0 ≠ 0 → -1.18 < p 1 ∧ p 1 < 1 ∧ -1 - p 1 < p 0)
    -- 右臂 `LocalWalls` 最小剩余证书（`hO2_L0`/`hO2_L2`/`pocket_in_pool`/`htag_eq`/左臂均已消除）
    (wallsCert : ReducedLocalWallsCert D)
    -- 显式未证输入：一般有限点集上的初始合法实现 `R`（绝不假设 `R` 存在！）
    (R : DelaunayRealization D.K
      (fullConfigSiteApprox A_core A_T0 D.E D.hk0 D.hk1
        D.hT0_max depth hdepth_mono hdepth_lim subdiv hsub_mono minSub hminSub_lim hminSub_le hT0_err_anti)) :
    let A_full := fullConfigSiteApprox A_core A_T0 D.E D.hk0 D.hk1
      D.hT0_max depth hdepth_mono hdepth_lim subdiv hsub_mono minSub hminSub_lim hminSub_le hT0_err_anti
    ∃ T' : ℕ → Mesh,
      (∀ n, (T' n).sites = A_full.sites n) ∧
      (∀ n, ∀ z ∈ (T' n).sites, z ∈ D.K) ∧
      (∀ n, mirrorX D.E ∈ (T' n).sites ∧ D.E ∈ (T' n).sites) ∧
      Sample T' D.K ∧
      Nonempty (Center T' D.K) ∧
      (∀ idx : RealConfigIdx, Spokes T' (D.F idx) (D.l idx) (D.r idx) (D.apex idx)) ∧
      (∃ N_c : ℕ, ∀ n ≥ N_c, cxt0ArcFinset D.X ⊆ (T' n).sites ∧ zCorner ∈ (T' n).sites) ∧
      (∀ {Θ : Type} [TopologicalSpace Θ] {Dom : Set Θ}, IsCompact Dom →
        ∀ {P₁ P₂ : Θ → P}, ContinuousOn P₁ Dom → ContinuousOn P₂ Dom →
        (∀ θ ∈ Dom, Four D.K (P₁ θ) (P₂ θ)) →
        ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ θ ∈ Dom, ∀ p' q' : P,
          dist p' (P₁ θ) < δ → dist q' (P₂ θ) < δ → ¬ (T' n).edge p' q') ∧
      (∀ (h : P → ℝ),
        (∀ x ∈ rightPool D, ∀ y ∈ rightPool D,
          |h (D.g.f y) - h (D.g.f x)| = D.k * |h y - h x|) →
        (∀ x ∈ D.K, ∀ y ∈ D.K, |h (mirrorX y) - h (mirrorX x)| = |h y - h x|) →
        ∃ (WR : Window D.K (right D.K) D.E D.m D.k T' h)
          (WL : Window D.K (left D.K) (mirrorX D.E) D.m D.k T' h),
          WR.level = shell (right D.K) D.E D.m D.k ∧
          WR.frontSet = D.K ∧ WR.bodySet = rightPool D ∧ WR.tag = rightTag D ∧
          WR.LocalWalls ∧ WL.LocalWalls) := by
  intro A_full
  obtain ⟨T', hsites, hsubK, hends, hsamp, hspokes, _, _, hcxt0, hdisc⟩ :=
    D.joint_real_config_from_template A_core A_T0 depth hdepth_mono hdepth_lim
      subdiv hsub_mono minSub hminSub_lim hminSub_le hT0_err_anti d_c hdc_lim hsub_lim
      hCore_sub hCore_onB hT0_sub hT0_onB
      h0_Core_corners h1_Core_corners h1_T0_corners h2_T0_corners R
  have hapex0_mem : D.F₀.atAngle D.apex₀ ∈ D.T0 :=
    A_T0.subset 0 (hT0_sub 0 (Finset.mem_insert_self _ _))
  have hcenter : Center T' D.K :=
    { top := axial_top_of_core_sampling D A_core d_c hdc_lim hCore_sub
      base := axial_base_of_core_sampling D A_core d_c hCore_sub
      guards := axial_guards_of_core D hguards_core
      wings := wings_of_core_and_E1 D hE1_lo hE1_hi hCore_wing
      F := D.F_c
      X := D.X
      width := D.hX_width
      arc := by
        intro p hp hp0 hnorm
        have hcent := D.global_empty_all .center
        have hdist : dist D.F_c.center p = D.F_c.r := by
          rw [D.hc_center, D.hc_r, dist_zero_left]
          nlinarith [norm_nonneg p]
        rcases hcent.2 p hp hdist with rfl | ⟨t, ht, htp⟩
        · exfalso
          have h0 : (D.F_c.atAngle (3 * Real.pi / 2)) 0 = 0 := by
            rw [centralCircle_atAngle_apex_eq_zCorner D.F_c D.hc_center D.hc_r]; simp [zCorner]
          exact hp0 h0
        · exact ⟨t, ht, htp⟩
      spokes := hspokes .center }
  refine ⟨T', hsites, hsubK, hends, hsamp, ⟨hcenter⟩, hspokes, hcxt0, hdisc, ?_⟩
  intro h hlabelsR hmirror_h
  let WR := mkRightWindow D hspokes wallsCert.fg hlabelsR
  let WL := mkLeftWindow D hspokes wallsCert.fg hlabelsR hmirror_h
  have hwallsR : WR.LocalWalls := right_localWalls D hspokes hapex0_mem wallsCert hlabelsR
  have hwallsL : WL.LocalWalls := left_localWalls_of_right D hspokes wallsCert.fg hlabelsR hmirror_h hwallsR
  exact ⟨WR, WL, rfl, rfl, rfl, rfl, hwallsR, hwallsL⟩

/-- **总装第二层（严格无上界下界主定理 — 绝不假设 `Core U`！）**：
    在同一重剖分网格 `T'` 上联合 `R12J` + `R12K` + `R12I` + `Arms` + `Adjacent` + `Compact`，
    直接从右臂 `00`/`01` 块（及 `pool` 子切片）导出 `Long T' h`、`Witnesses U` 与 `∀ u, Universal u → U ≤ u`！ -/
theorem joint_lower_bound_from_00_01_pool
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
    (wallsCert : ReducedLocalWallsCert D)
    -- 显式未证输入：初始合法网格实现 `R`
    (R : DelaunayRealization D.K
      (fullConfigSiteApprox A_core A_T0 D.E D.hk0 D.hk1
        D.hT0_max depth hdepth_mono hdepth_lim subdiv hsub_mono minSub hminSub_lim hminSub_le hT0_err_anti))
    -- 标签函数 `h`、正则性 `Regular` 与右臂 `00`/`01` 相邻检查（已消除 `11`/`12` 与整个左臂！）
    {U : ℝ} (hu : 1 ≤ U) {A : Set P} (exc : IsCompact A) (count : A.Countable) (incl : A ⊆ D.K)
    (h : P → ℝ) (cont : ContinuousOn h D.K)
    (cal : h D.E - h (mirrorX D.E) = U * dist (mirrorX D.E) D.E)
    (hlabelsR : ∀ x ∈ rightPool D, ∀ y ∈ rightPool D,
      |h (D.g.f y) - h (D.g.f x)| = D.k * |h y - h x|)
    (hmirror_h : ∀ x ∈ D.K, ∀ y ∈ D.K, |h (mirrorX y) - h (mirrorX x)| = |h y - h x|)
    (h00 : Check D.K (rightTag D) h (shell (right D.K) D.E D.m D.k) 0 0)
    (h01 : Check D.K (rightTag D) h (shell (right D.K) D.E D.m D.k) 0 1)
    (h00_pool : CoverageLedger.CellOK (rightPool D) (rightTag D) h
      (shell (right D.K) D.E D.m D.k 0 ∩ rightPool D)
      (shell (right D.K) D.E D.m D.k 0 ∩ rightPool D))
    (h01_pool : CoverageLedger.CellOK (rightPool D) (rightTag D) h
      (shell (right D.K) D.E D.m D.k 0 ∩ rightPool D)
      (shell (right D.K) D.E D.m D.k 1))
    (reg : Regular D.K A h) :
    Witnesses U ∧ (∀ u : ℝ, Universal u → U ≤ u) := by
  obtain ⟨T', _, hsubK, hends, hsamp, ⟨hcenter⟩, hspokes, _, _, _⟩ :=
    joint_windows_and_center_from_template D A_core A_T0 depth hdepth_mono hdepth_lim
      subdiv hsub_mono minSub hminSub_lim hminSub_le hT0_err_anti d_c hdc_lim hsub_lim
      hCore_sub hCore_onB hT0_sub hT0_onB
      h0_Core_corners h1_Core_corners h1_T0_corners h2_T0_corners
      hguards_core hE1_lo hE1_hi hCore_wing wallsCert R
  have hapex0_mem : D.F₀.atAngle D.apex₀ ∈ D.T0 :=
    A_T0.subset 0 (hT0_sub 0 (Finset.mem_insert_self _ _))
  have hcomp : IsCompact D.K :=
    isCompact_fullConfig hCore_compact hT0_compact D.hk0 D.hk1 D.hm0 (by norm_num : (0 : ℝ) ≤ 987) D.hT0_max
  let WR := mkRightWindow D hspokes wallsCert.fg hlabelsR
  let WL := mkLeftWindow D hspokes wallsCert.fg hlabelsR hmirror_h
  have hwallsR : WR.LocalWalls := right_localWalls D hspokes hapex0_mem wallsCert hlabelsR
  have hwallsL : WL.LocalWalls := left_localWalls_of_right D hspokes wallsCert.fg hlabelsR hmirror_h hwallsR
  have hadjR : WR.Adjacent := right_adjacent_of_00_01_pool D hspokes wallsCert.fg hlabelsR h00 h01 h00_pool h01_pool
  have hadjL : WL.Adjacent := left_adjacent_of_right D hspokes wallsCert.fg hlabelsR hmirror_h hadjR
  have hlong : Long T' h :=
    six_long hcenter hcomp hsubK hsamp WL WR (WL.complete hadjL hwallsL) (WR.complete hadjR hwallsR)
  have hwit : Witnesses U :=
    compact_lower hu T' (mirrorX D.E) D.E hends (mirrorX_E_ne_E D) D.K A hcomp hsubK h cont cal hlong reg
      (countable_cover exc count (cont.mono incl))
  exact ⟨hwit, (witnesses_iff U).mp hwit⟩

/-- **总装第三层（显式以未证上界 `up : Core U` 为前提接入 `DT.sharp_adjacent`）**：
    严格将上界 `up : Core U` 保留为显式未证假设，通过 `DT.sharp_adjacent` 导出条件 `Sharp U`；
    **绝不宣称无条件证明精确值**。 -/
theorem joint_sharp_adjacent_from_00_01_pool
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
    (wallsCert : ReducedLocalWallsCert D)
    (R : DelaunayRealization D.K
      (fullConfigSiteApprox A_core A_T0 D.E D.hk0 D.hk1
        D.hT0_max depth hdepth_mono hdepth_lim subdiv hsub_mono minSub hminSub_lim hminSub_le hT0_err_anti))
    {U : ℝ} (hu : 1 ≤ U) (up : Core U)
    {A : Set P} (exc : IsCompact A) (count : A.Countable) (incl : A ⊆ D.K)
    (h : P → ℝ) (cont : ContinuousOn h D.K)
    (cal : h D.E - h (mirrorX D.E) = U * dist (mirrorX D.E) D.E)
    (hlabelsR : ∀ x ∈ rightPool D, ∀ y ∈ rightPool D,
      |h (D.g.f y) - h (D.g.f x)| = D.k * |h y - h x|)
    (hmirror_h : ∀ x ∈ D.K, ∀ y ∈ D.K, |h (mirrorX y) - h (mirrorX x)| = |h y - h x|)
    (h00 : Check D.K (rightTag D) h (shell (right D.K) D.E D.m D.k) 0 0)
    (h01 : Check D.K (rightTag D) h (shell (right D.K) D.E D.m D.k) 0 1)
    (h00_pool : CoverageLedger.CellOK (rightPool D) (rightTag D) h
      (shell (right D.K) D.E D.m D.k 0 ∩ rightPool D)
      (shell (right D.K) D.E D.m D.k 0 ∩ rightPool D))
    (h01_pool : CoverageLedger.CellOK (rightPool D) (rightTag D) h
      (shell (right D.K) D.E D.m D.k 0 ∩ rightPool D)
      (shell (right D.K) D.E D.m D.k 1))
    (reg : Regular D.K A h) :
    Sharp U := by
  obtain ⟨T', _, hsubK, hends, hsamp, ⟨hcenter⟩, hspokes, _, _, _⟩ :=
    joint_windows_and_center_from_template D A_core A_T0 depth hdepth_mono hdepth_lim
      subdiv hsub_mono minSub hminSub_lim hminSub_le hT0_err_anti d_c hdc_lim hsub_lim
      hCore_sub hCore_onB hT0_sub hT0_onB
      h0_Core_corners h1_Core_corners h1_T0_corners h2_T0_corners
      hguards_core hE1_lo hE1_hi hCore_wing wallsCert R
  have hapex0_mem : D.F₀.atAngle D.apex₀ ∈ D.T0 :=
    A_T0.subset 0 (hT0_sub 0 (Finset.mem_insert_self _ _))
  have hcomp : IsCompact D.K :=
    isCompact_fullConfig hCore_compact hT0_compact D.hk0 D.hk1 D.hm0 (by norm_num : (0 : ℝ) ≤ 987) D.hT0_max
  let WR := mkRightWindow D hspokes wallsCert.fg hlabelsR
  let WL := mkLeftWindow D hspokes wallsCert.fg hlabelsR hmirror_h
  have hwallsR : WR.LocalWalls := right_localWalls D hspokes hapex0_mem wallsCert hlabelsR
  have hwallsL : WL.LocalWalls := left_localWalls_of_right D hspokes wallsCert.fg hlabelsR hmirror_h hwallsR
  have hadjR : WR.Adjacent := right_adjacent_of_00_01_pool D hspokes wallsCert.fg hlabelsR h00 h01 h00_pool h01_pool
  have hadjL : WL.Adjacent := left_adjacent_of_right D hspokes wallsCert.fg hlabelsR hmirror_h hadjR
  exact sharp_adjacent hu up hcenter hends (mirrorX_E_ne_E D) hcomp hsubK hsamp
    exc count incl cont cal WL WR hwallsL hwallsR hadjL hadjR reg

/-- **直接接受右臂 `Adjacent`（不强制拆分 `00/01` 池切片）的无上界下界版本**。 -/
theorem joint_lower_bound_from_right_adjacent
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
    (wallsCert : ReducedLocalWallsCert D)
    (R : DelaunayRealization D.K
      (fullConfigSiteApprox A_core A_T0 D.E D.hk0 D.hk1
        D.hT0_max depth hdepth_mono hdepth_lim subdiv hsub_mono minSub hminSub_lim hminSub_le hT0_err_anti))
    {U : ℝ} (hu : 1 ≤ U) {A : Set P} (exc : IsCompact A) (count : A.Countable) (incl : A ⊆ D.K)
    (h : P → ℝ) (cont : ContinuousOn h D.K)
    (cal : h D.E - h (mirrorX D.E) = U * dist (mirrorX D.E) D.E)
    (hlabelsR : ∀ x ∈ rightPool D, ∀ y ∈ rightPool D,
      |h (D.g.f y) - h (D.g.f x)| = D.k * |h y - h x|)
    (hmirror_h : ∀ x ∈ D.K, ∀ y ∈ D.K, |h (mirrorX y) - h (mirrorX x)| = |h y - h x|)
    (hadjR_front : ∀ d : ℕ, d ≤ 1 → Check D.K (rightTag D) h (shell (right D.K) D.E D.m D.k) 0 d)
    (hadjR_body : ∀ d : ℕ, d ≤ 1 → Check (rightPool D) (rightTag D) h (shell (right D.K) D.E D.m D.k) 1 (1 + d))
    (reg : Regular D.K A h) :
    Witnesses U ∧ (∀ u : ℝ, Universal u → U ≤ u) := by
  obtain ⟨T', _, hsubK, hends, hsamp, ⟨hcenter⟩, hspokes, _, _, _⟩ :=
    joint_windows_and_center_from_template D A_core A_T0 depth hdepth_mono hdepth_lim
      subdiv hsub_mono minSub hminSub_lim hminSub_le hT0_err_anti d_c hdc_lim hsub_lim
      hCore_sub hCore_onB hT0_sub hT0_onB
      h0_Core_corners h1_Core_corners h1_T0_corners h2_T0_corners
      hguards_core hE1_lo hE1_hi hCore_wing wallsCert R
  have hapex0_mem : D.F₀.atAngle D.apex₀ ∈ D.T0 :=
    A_T0.subset 0 (hT0_sub 0 (Finset.mem_insert_self _ _))
  have hcomp : IsCompact D.K :=
    isCompact_fullConfig hCore_compact hT0_compact D.hk0 D.hk1 D.hm0 (by norm_num : (0 : ℝ) ≤ 987) D.hT0_max
  let WR := mkRightWindow D hspokes wallsCert.fg hlabelsR
  let WL := mkLeftWindow D hspokes wallsCert.fg hlabelsR hmirror_h
  have hwallsR : WR.LocalWalls := right_localWalls D hspokes hapex0_mem wallsCert hlabelsR
  have hwallsL : WL.LocalWalls := left_localWalls_of_right D hspokes wallsCert.fg hlabelsR hmirror_h hwallsR
  have hadjR : WR.Adjacent := ⟨hadjR_front, hadjR_body⟩
  have hadjL : WL.Adjacent := left_adjacent_of_right D hspokes wallsCert.fg hlabelsR hmirror_h hadjR
  have hlong : Long T' h :=
    six_long hcenter hcomp hsubK hsamp WL WR (WL.complete hadjL hwallsL) (WR.complete hadjR hwallsR)
  have hwit : Witnesses U :=
    compact_lower hu T' (mirrorX D.E) D.E hends (mirrorX_E_ne_E D) D.K A hcomp hsubK h cont cal hlong reg
      (countable_cover exc count (cont.mono incl))
  exact ⟨hwit, (witnesses_iff U).mp hwit⟩

/-- **直接接受右臂 `Adjacent` 并显式以未证上界 `up : Core U` 为前提接入 `DT.sharp_adjacent` 的条件版本**。 -/
theorem joint_sharp_adjacent_from_right_adjacent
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
    (wallsCert : ReducedLocalWallsCert D)
    (R : DelaunayRealization D.K
      (fullConfigSiteApprox A_core A_T0 D.E D.hk0 D.hk1
        D.hT0_max depth hdepth_mono hdepth_lim subdiv hsub_mono minSub hminSub_lim hminSub_le hT0_err_anti))
    {U : ℝ} (hu : 1 ≤ U) (up : Core U)
    {A : Set P} (exc : IsCompact A) (count : A.Countable) (incl : A ⊆ D.K)
    (h : P → ℝ) (cont : ContinuousOn h D.K)
    (cal : h D.E - h (mirrorX D.E) = U * dist (mirrorX D.E) D.E)
    (hlabelsR : ∀ x ∈ rightPool D, ∀ y ∈ rightPool D,
      |h (D.g.f y) - h (D.g.f x)| = D.k * |h y - h x|)
    (hmirror_h : ∀ x ∈ D.K, ∀ y ∈ D.K, |h (mirrorX y) - h (mirrorX x)| = |h y - h x|)
    (hadjR_front : ∀ d : ℕ, d ≤ 1 → Check D.K (rightTag D) h (shell (right D.K) D.E D.m D.k) 0 d)
    (hadjR_body : ∀ d : ℕ, d ≤ 1 → Check (rightPool D) (rightTag D) h (shell (right D.K) D.E D.m D.k) 1 (1 + d))
    (reg : Regular D.K A h) :
    Sharp U := by
  obtain ⟨T', _, hsubK, hends, hsamp, ⟨hcenter⟩, hspokes, _, _, _⟩ :=
    joint_windows_and_center_from_template D A_core A_T0 depth hdepth_mono hdepth_lim
      subdiv hsub_mono minSub hminSub_lim hminSub_le hT0_err_anti d_c hdc_lim hsub_lim
      hCore_sub hCore_onB hT0_sub hT0_onB
      h0_Core_corners h1_Core_corners h1_T0_corners h2_T0_corners
      hguards_core hE1_lo hE1_hi hCore_wing wallsCert R
  have hapex0_mem : D.F₀.atAngle D.apex₀ ∈ D.T0 :=
    A_T0.subset 0 (hT0_sub 0 (Finset.mem_insert_self _ _))
  have hcomp : IsCompact D.K :=
    isCompact_fullConfig hCore_compact hT0_compact D.hk0 D.hk1 D.hm0 (by norm_num : (0 : ℝ) ≤ 987) D.hT0_max
  let WR := mkRightWindow D hspokes wallsCert.fg hlabelsR
  let WL := mkLeftWindow D hspokes wallsCert.fg hlabelsR hmirror_h
  have hwallsR : WR.LocalWalls := right_localWalls D hspokes hapex0_mem wallsCert hlabelsR
  have hwallsL : WL.LocalWalls := left_localWalls_of_right D hspokes wallsCert.fg hlabelsR hmirror_h hwallsR
  have hadjR : WR.Adjacent := ⟨hadjR_front, hadjR_body⟩
  have hadjL : WL.Adjacent := left_adjacent_of_right D hspokes wallsCert.fg hlabelsR hmirror_h hadjR
  exact sharp_adjacent hu up hcenter hends (mirrorX_E_ne_E D) hcomp hsubK hsamp
    exc count incl cont cal WL WR hwallsL hwallsR hadjL hadjR reg

/-! ## 全量公理审计 (`#print axioms`) -/

#print axioms yAxisMirror_f_eq_mirrorX
#print axioms coverage_yAxisMirror_f_eq_mirrorX
#print axioms mirrorX_simStep
#print axioms mirrorX_simIter
#print axioms gLeft_f_mirrorX
#print axioms gLeft_fixed
#print axioms gRight_fixed
#print axioms rightArm_x_nonneg
#print axioms right_fullConfig_eq
#print axioms left_fullConfig_eq
#print axioms mirrorX_image_right
#print axioms mirrorX_image_left
#print axioms mirrorX_mem_K
#print axioms mirrorX_E_ne_E
#print axioms rightPool_sub_right
#print axioms rightPool_sub_K
#print axioms leftPool_sub_left
#print axioms leftPool_sub_K
#print axioms rightPool_copies
#print axioms leftPool_copies
#print axioms right_repeat
#print axioms left_repeat
#print axioms right_pocket_in_pool
#print axioms right_shell_one_preimage
#print axioms shell_left_eq_mirrorX_shell_right
#print axioms tail_right_of_guards
#print axioms tail_left_of_guards
#print axioms mapCircle_Ioo_image
#print axioms realConfig_arc_Icc_right
#print axioms realConfig_arc_Ioo_right
#print axioms realConfig_apex_right
#print axioms realConfig_arc_Icc_left
#print axioms realConfig_arc_Ioo_left
#print axioms realConfig_apex_left
#print axioms rightPool_strict_outside_central
#print axioms rightTag_keep
#print axioms rightTag_mirror
#print axioms leftTag_mirror
#print axioms leftTag_keep
#print axioms rightTag_fan_of_spokes
#print axioms leftTag_fan_of_spokes
#print axioms apex2_dist_bounds
#print axioms arc_Icc_subset_T0
#print axioms wA90_of_arc_angle
#print axioms right_pocket0_of_global_empty
#print axioms mkRightWindow
#print axioms left_labels_of_mirror
#print axioms mkLeftWindow
#print axioms right_localWalls
#print axioms left_localWalls_of_right
#print axioms left_adjacent_of_right
#print axioms right_adjacent_of_00_01_pool
#print axioms top_mem_bilateral_arcFinset
#print axioms axial_top_of_core_sampling
#print axioms axial_base_of_core_sampling
#print axioms axial_guards_of_core
#print axioms wings_of_core_and_E1
#print axioms mirror_h_and_cal_of_odd
#print axioms joint_windows_and_center_from_template
#print axioms joint_lower_bound_from_00_01_pool
#print axioms joint_sharp_adjacent_from_00_01_pool
#print axioms joint_lower_bound_from_right_adjacent
#print axioms joint_sharp_adjacent_from_right_adjacent

end
end Lean13K
end DT
