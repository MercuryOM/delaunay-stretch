import CoverageLedger
import DualEndpoints
import UpperRailComplete
import R12A
import R12B
import R12C
import R12E
import R12F
import R12G
import R12H
import R12K

/-!
# Lean13G: 端点总接入与分支覆盖到 `CoverageLedger.CellOK` 的形式化证明

本模块在独立命名空间 `DT.Lean13G` 中，针对 `A-H/result.csv` 全部 381 行逐行审计检出的
**39 条非空未决/归约子域、角点与 `l = ∞` 端点**（含 **H 组全部 21 条**、**A 组 4 条**、
**B 组 3 条**、**C 组 2 条**、**E 组 2 条**、**F 组隐藏 5 条**、**G 组 2 条**），
使用 `R12K` 的 `Spokes`/`Barrier`、`DualEndpoints`、`SameStrip`/`UpperRailComplete` 以及
`guard` 射线基点（`GeoRay.base ∈ GeoRay.limitSet`）给出严格到 `CoverageLedger.CellOK` 的
分支覆盖定理，并严格区分“条件归约”与“无条件已证”（绝不把归约等同已证）。

核心内容：
1. **第一部分：`CellOK` 分支组合算子、`guard` 基点桥接与“归约≠已证”反例定理**
   - `cellOK_of_guard_base_pair` / `cellOK_of_guard_base_right` / `cellOK_of_guard_base_left`；
   - `not_cellOK_of_bad_point`、`not_four_and_not_bracket_on_empty_circle`；
   - `counterexample_reduction_not_proof_circle` 与 `counterexample_reduction_not_proof_dual_endpoint`：
     形式化证明单点共圆弦或双端点缺口若未放电，即便补集 100% 闭合，`CellOK` 仍严格为假。
2. **第二部分：`R12K` `Spokes` / `Barrier` 到 `CellOK` 的全分支接入（覆盖全部 18 条圆弧/共圆角点格）**
   - 覆盖 H 组 7 条圆弧接缝（`#11, #75, #78, #131, #165, #604, #652`）的 `l = ∞`；
   - 覆盖 F/G 组 5 条壳层切分圆弧×非局部射线（`#366, #459, #503, #737, #804`）的 `l = ∞`；
   - 覆盖 A/B/E/F 组 6 条单共圆角点（`#28, #334, #37, #112, #338, #460`，含 `#334` 单辐条全横截与离角 `Four` + 单角点两条路径）；
   - 联合 `R12K.RealConfigJointData.joint_real_config_from_template`（以显式未证输入 `R : DelaunayRealization` 为前提，绝不声称 `R` 存在！），对同一重剖分网格 `T'` 一次性放电全部 `RealConfigIdx` 换向圆与中央圆的 `CellOK` 分支。
3. **第三部分：H 组 14 条条带轨道接缝 `l = ∞` 接入 `CellOK`（`SameStrip` + `DualEndpoints` + `UpperRailComplete` + `guard` 基点）**
   - 下轨接缝（`#32, #34, #95, #96, #149, #150, #641, #642`）与上轨接缝（`#54, #56, #115, #116, #617, #618`）；
   - 严格区分 `l ∈ ℕ`、`t = t_seam`（同点）、`t ∈ (0, 1)`（`SameStrip` / `UpperRailComplete`）与远端点 `t = 1 - t_seam`（`DualEndpoints` 或 `guard` 基点 `CellOK`，**绝不在端点假设 `NormalAt`**）；
   - 通过 `Similar` 迭代将周期副本接缝无缝搬运至 `bodySet ⊆ pool`。
4. **第四部分：A/B/C 组 7 条 1D 共享端点异轨边线接入 `CellOK`（`#27, #49, #90, #348, #378, #719, #749`）**
   - 严格区分门角点 `(1, 0)`（精确门等式）、开内点 1D 边线（`SameStrip.strip_bracket_diff_rail`）以及 `#49, #348, #378` 中被包含的远双端点角点（`v = 1` / `u = 0`，缺 `NormalAt`，必须经 `DualEndpoints` 或 `guard` 基点 `CellOK` 闭合！）；
   - 直接桥接 `R12C.pair719_complete_assembly` 与 `R12C.pair749_complete_assembly` 到 `CellOK`。
5. **第五部分：与 `CoverageLedger`（899 格）逐格内核核验的 39 条 `pair_id` 对应总表**
   - 全部 39 条 `pair_id` 经 `decide`（零 `native_decide`）在 Lean 4 内核逐条与 `pairs00..12` 精确 1-based 编号与 `PairClass` 对齐；
   - 内核证明 H 组 21 条穷尽全部 899 格中的 `arcLocalRaySeam`（21 = 7 + 14）；
   - 内核证明各组计数守恒 `4 + 3 + 2 + 0 + 2 + 5 + 2 + 21 = 39`、分支守恒 `18 + 14 + 7 = 39`、见证域守恒 `29 (frontSet) + 10 (bodySet) = 39`、且 10 条 `bodySet` 格双端均满足 `inPool = true`。
-/

open Set Filter Topology Real
open scoped RealInnerProductSpace Classical

namespace DT
namespace Lean13G
noncomputable section

open DT.CoverageLedger

/-! ## 第一部分：`CellOK` 分支组合算子、`guard` 基点桥接与“归约≠已证”反例 -/

/-- `CellOK` 对左右集合的单调性（子集继承 `CellOK`）。 -/
theorem cellOK_of_subset {D : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {A A' B B' : Set P} (hA : A ⊆ A') (hB : B ⊆ B')
    (hc : CellOK D tag h A' B') : CellOK D tag h A B :=
  fun p hp q hq s v supp gap => hc p (hA hp) q (hB hq) s v supp gap

/-- `CellOK` 左侧并集分支覆盖。 -/
theorem cellOK_of_union_left {D : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {A₁ A₂ B : Set P}
    (h₁ : CellOK D tag h A₁ B) (h₂ : CellOK D tag h A₂ B) :
    CellOK D tag h (A₁ ∪ A₂) B := by
  intro p hp q hq s v supp gap
  rcases hp with hp₁ | hp₂
  · exact h₁ p hp₁ q hq s v supp gap
  · exact h₂ p hp₂ q hq s v supp gap

/-- `CellOK` 右侧并集分支覆盖。 -/
theorem cellOK_of_union_right {D : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {A B₁ B₂ : Set P}
    (h₁ : CellOK D tag h A B₁) (h₂ : CellOK D tag h A B₂) :
    CellOK D tag h A (B₁ ∪ B₂) := by
  intro p hp q hq s v supp gap
  rcases hq with hq₁ | hq₂
  · exact h₁ p hp q hq₁ s v supp gap
  · exact h₂ p hp q hq₂ s v supp gap

/-- `CellOK` 右侧 `insert` 分支覆盖（专门匹配 `GeoRay.limitSet = insert R.base (Set.range R.pt)`）。 -/
theorem cellOK_of_insert_right {D : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {A B : Set P} {b₀ : P}
    (hbase : CellOK D tag h A {b₀}) (hrest : CellOK D tag h A B) :
    CellOK D tag h A (insert b₀ B) := by
  intro p hp q hq s v supp gap
  rcases hq with rfl | hqB
  · exact hbase p hp q rfl s v supp gap
  · exact hrest p hp q hqB s v supp gap

/-- `CellOK` 左侧 `insert` 分支覆盖（匹配 `R.limitSet × curve` 情形）。 -/
theorem cellOK_of_insert_left {D : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {A B : Set P} {a₀ : P}
    (hbase : CellOK D tag h {a₀} B) (hrest : CellOK D tag h A B) :
    CellOK D tag h (insert a₀ A) B := by
  intro p hp q hq s v supp gap
  rcases hp with rfl | hpA
  · exact hbase p rfl q hq s v supp gap
  · exact hrest p hpA q hq s v supp gap

/-- 单点同点对 `{p} × {p}` 无条件满足 `CellOK`（`dist p p < |h p - h p|` 为假）。 -/
theorem cellOK_singleton_same {D : Set P} {tag : P → P → Prop} {h : P → ℝ} (p : P) :
    CellOK D tag h {p} {p} := by
  intro x hx y hy s v _ gap
  rw [mem_singleton_iff] at hx hy
  subst hx; subst hy
  simp at gap

/-- 单点满足 `Passed` 即推出单点 `CellOK`。 -/
theorem cellOK_singleton_passed {D : Set P} {tag : P → P → Prop} {h : P → ℝ} {p q : P}
    (hp : Passed D tag h p q) : CellOK D tag h {p} {q} := by
  intro x hx y hy s v supp gap
  rw [mem_singleton_iff] at hx hy
  subst hx; subst hy
  exact passed_sound hp supp gap

/-- 单点门安全（`|h q - h p| ≤ dist p q`）直接推出单点 `CellOK`。 -/
theorem cellOK_singleton_gate {D : Set P} {tag : P → P → Prop} {h : P → ℝ} {p q : P}
    (hgate : |h q - h p| ≤ dist p q) : CellOK D tag h {p} {q} :=
  cellOK_singleton_passed (Or.inl hgate)

/-- 单点 `tag`（例如 `Barrier T' p q → tag p q`）直接推出单点 `CellOK`。 -/
theorem cellOK_singleton_tag {D : Set P} {tag : P → P → Prop} {h : P → ℝ} {p q : P}
    (ht : tag p q) : CellOK D tag h {p} {q} :=
  cellOK_singleton_passed (Or.inr (Or.inl ht))

/-- 单点 `Four D p q ∨ Four D q p` 直接推出单点 `CellOK`。 -/
theorem cellOK_singleton_four {D : Set P} {tag : P → P → Prop} {h : P → ℝ} {p q : P}
    (hf : Four D p q ∨ Four D q p) : CellOK D tag h {p} {q} := by
  rcases hf with h1 | h2
  · exact cellOK_singleton_passed (Or.inr (Or.inr (Or.inl h1)))
  · exact cellOK_singleton_passed (Or.inr (Or.inr (Or.inr (Or.inl h2))))

/-- 直接由支撑矛盾 `Support D p q s v → False` 推出 `CellOK`。 -/
theorem cellOK_of_support_false {D : Set P} {tag : P → P → Prop} {h : P → ℝ} {A B : Set P}
    (hno : ∀ p ∈ A, ∀ q ∈ B, ∀ s v, Support D p q s v → False) :
    CellOK D tag h A B :=
  fun p hp q hq s v supp _ => (hno p hp q hq s v supp).elim

/-- **`guard` 射线基点对接入 `CellOK`**：
    若两条保护射线 `R₁, R₂ : GeoRay` 已满足 `guardDiffPair` 的 `CellOK D tag h R₁.limitSet R₂.limitSet`，
    因 `R₁.base ∈ R₁.limitSet` 且 `R₂.base ∈ R₂.limitSet`，其双基点对 `{R₁.base} × {R₂.base}`
    直接满足 `CellOK`（无需端点 `NormalAt`，可直接闭合 H 组远端点及 `#49, #348, #378` 双端点角点）。 -/
theorem cellOK_of_guard_base_pair {D : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {R₁ R₂ : GeoRay}
    (hguard : CellOK D tag h R₁.limitSet R₂.limitSet) :
    CellOK D tag h {R₁.base} {R₂.base} :=
  cellOK_of_subset
    (singleton_subset_iff.mpr R₁.base_mem_limitSet)
    (singleton_subset_iff.mpr R₂.base_mem_limitSet)
    hguard

/-- `guard` 射线基点（右侧）接入单点 `CellOK`。 -/
theorem cellOK_of_guard_base_right {D : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {G_left : Set P} {p : P} {R : GeoRay}
    (hp : p ∈ G_left) (hguard : CellOK D tag h G_left R.limitSet) :
    CellOK D tag h {p} {R.base} :=
  cellOK_of_subset (singleton_subset_iff.mpr hp)
    (singleton_subset_iff.mpr R.base_mem_limitSet) hguard

/-- `guard` 射线基点（左侧）接入单点 `CellOK`。 -/
theorem cellOK_of_guard_base_left {D : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {R : GeoRay} {G_right : Set P} {q : P}
    (hq : q ∈ G_right) (hguard : CellOK D tag h R.limitSet G_right) :
    CellOK D tag h {R.base} {q} :=
  cellOK_of_subset (singleton_subset_iff.mpr R.base_mem_limitSet)
    (singleton_subset_iff.mpr hq) hguard

/-! ### “不要把归约等同已证”的形式化否定与反例 -/

/-- **单点失守即整格失败**：只要 `A × B` 中存在哪怕唯一一对 `(p₀, q₀)` 同时满足
    `Support D p₀ q₀ s v`、`dist p₀ q₀ < |h q₀ - h p₀|` 与 `¬ tag p₀ q₀`，则 `¬ CellOK D tag h A B`。
    这严格说明：即使 2D 开区域与全部 `l ∈ ℕ` 均已闭合，若剩余单角点或 `l = ∞` 仅“归约”而未放电，
    `CellOK` 依然严格不成立。 -/
theorem not_cellOK_of_bad_point {D : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {A B : Set P} {p₀ q₀ v : P} {s : ℝ}
    (hp₀ : p₀ ∈ A) (hq₀ : q₀ ∈ B)
    (hsupp : Support D p₀ q₀ s v)
    (hgap : dist p₀ q₀ < |h q₀ - h p₀|)
    (hnotag : ¬ tag p₀ q₀) :
    ¬ CellOK D tag h A B :=
  fun hc => hnotag (hc p₀ hp₀ q₀ hq₀ s v hsupp hgap)

/-- **空圆弦四向不可排除定理**：若 `p ≠ q` 落在关于 `D` 为空的圆 `C(O, r)` 上，
    则 `Four D p q`、`Four D q p`、`Bracket D p q`、`Bracket D q p` 四个几何排除分支
    **同时不成立**；因此任何超限空圆弦（18 条共圆格的角点/`l = ∞`）在数学上**必须**依赖 `tag`（`R12K` `Spokes`）。 -/
theorem not_four_and_not_bracket_on_empty_circle {D : Set P} {O p q : P} {r : ℝ}
    (hp : ‖p - O‖ ^ 2 = r ^ 2) (hq : ‖q - O‖ ^ 2 = r ^ 2)
    (hempty : ∀ z ∈ D, r ^ 2 ≤ ‖z - O‖ ^ 2) (hne : p ≠ q) :
    ¬ Four D p q ∧ ¬ Four D q p ∧ ¬ Bracket D p q ∧ ¬ Bracket D q p :=
  ⟨not_four_on_empty_circle hp hq hempty,
   not_four_on_empty_circle hq hp hempty,
   not_bracket_on_empty_circle hp hq hempty hne,
   not_bracket_on_empty_circle hq hp hempty hne.symm⟩

/-- **反例 1（空圆单点归约 ≠ `CellOK` 已证）**：
    在单位圆周 `D = {z | ‖z‖ = 1}` 上取两点 `p₀ = (1, 0), q₀ = (0, 1)`，设 `h z = 2 * z 1`（满足
    `dist p₀ q₀ = √2 < 2 = |h q₀ - h p₀|`）且未接入 `Spokes`（`tag := fun _ _ => False`）。
    尽管 `D` 是空圆、且任意除去 `p₀` 的平凡补集均闭合，但 `¬ CellOK D (fun _ _ => False) h {p₀} {q₀}`，
    且 `Four` 与 `Bracket` 均不成立。 -/
theorem counterexample_reduction_not_proof_circle :
    let D : Set P := { z : P | ‖z‖ ^ 2 = 1 }
    let p₀ : P := linVec2 1 0
    let q₀ : P := linVec2 0 1
    let h : P → ℝ := fun z => 2 * z 1
    (¬ Four D p₀ q₀ ∧ ¬ Four D q₀ p₀ ∧ ¬ Bracket D p₀ q₀ ∧ ¬ Bracket D q₀ p₀) ∧
    ¬ CellOK D (fun _ _ => False) h {p₀} {q₀} := by
  dsimp only
  let D : Set P := { z : P | ‖z‖ ^ 2 = 1 }
  let p₀ : P := linVec2 1 0
  let q₀ : P := linVec2 0 1
  let h : P → ℝ := fun z => 2 * z 1
  have hp : ‖p₀ - (0 : P)‖ ^ 2 = (1 : ℝ) ^ 2 := by
    rw [sub_zero, ← real_inner_self_eq_norm_sq, dot2]; simp [p₀]
  have hq : ‖q₀ - (0 : P)‖ ^ 2 = (1 : ℝ) ^ 2 := by
    rw [sub_zero, ← real_inner_self_eq_norm_sq, dot2]; simp [q₀]
  have hempty : ∀ z ∈ D, (1 : ℝ) ^ 2 ≤ ‖z - (0 : P)‖ ^ 2 := by
    intro z hz; rw [sub_zero, one_pow]; exact hz.ge
  have hne : p₀ ≠ q₀ := by
    intro heq
    have h0 := congrArg (fun z : P => z 0) heq
    simp [p₀, q₀] at h0
  refine ⟨not_four_and_not_bracket_on_empty_circle hp hq hempty hne, ?_⟩
  have hsupp : Support D p₀ q₀ 1 (0 : P) := by
    refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · unfold val
      rw [one_mul, one_mul, inner_zero_left, inner_zero_left]
      have hp1 : ‖p₀‖ ^ 2 = 1 := by simpa using hp
      have hq1 : ‖q₀‖ ^ 2 = 1 := by simpa using hq
      linarith
    · intro z hz
      unfold val
      rw [one_mul, one_mul, inner_zero_left, inner_zero_left]
      have hp1 : ‖p₀‖ ^ 2 = 1 := by simpa using hp
      have hz1 : ‖z‖ ^ 2 = 1 := hz
      linarith
  have hgap : dist p₀ q₀ < |h q₀ - h p₀| := by
    have hd_sq : (dist p₀ q₀) ^ 2 = 2 := by
      rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, dot2]
      simp [p₀, q₀]; norm_num
    have hd_nn : 0 ≤ dist p₀ q₀ := dist_nonneg
    have hdiff : |h q₀ - h p₀| = 2 := by
      simp [h, p₀, q₀]
    rw [hdiff]
    nlinarith
  exact not_cellOK_of_bad_point (mem_singleton p₀) (mem_singleton q₀) hsupp hgap id

/-- **反例 2（双端点无 `NormalAt`/无 `DualEndpoints` 时 `SameStrip` 归约 ≠ `CellOK` 已证）**：
    直接封装 `SameStrip.dual_endpoint_support_counterexample`：在严格负曲率抛物弧闭端点
    `p = (0,0), q = (1,-1)` 处，即便满足下轨法向负内积与 `sweep_lower`，若未提供 `DualEndpoints`
    的 `Four` 见证或 `guard` 基点 `CellOK` 且 `tag := fun _ _ => False`，则 `¬ CellOK`！ -/
theorem counterexample_reduction_not_proof_dual_endpoint :
    let A : Set P := { z : P | ∃ t ∈ Icc (0 : ℝ) 1, z = linVec2 t (-(t ^ 2)) }
    let q : P := linVec2 1 (-1)
    let a : P := linVec2 (2 / 5) (-(1 / 5))
    let h : P → ℝ := fun z => 2 * z 0
    ¬ CellOK (A ∪ {a}) (fun _ _ => False) h A {q} := by
  dsimp only
  let A : Set P := { z : P | ∃ t ∈ Icc (0 : ℝ) 1, z = linVec2 t (-(t ^ 2)) }
  let p : P := linVec2 0 0
  let q : P := linVec2 1 (-1)
  let a : P := linVec2 (2 / 5) (-(1 / 5))
  let h : P → ℝ := fun z => 2 * z 0
  obtain ⟨_, _, s, v, hsupp⟩ := dual_endpoint_support_counterexample
  have hpA : p ∈ A := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [p]⟩
  have hgap : dist p q < |h q - h p| := by
    have hd_sq : (dist p q) ^ 2 = 2 := by
      rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, dot2]
      simp [p, q]; norm_num
    have hd_nn : 0 ≤ dist p q := dist_nonneg
    have hdiff : |h q - h p| = 2 := by simp [h, p, q]
    rw [hdiff]
    nlinarith
  exact not_cellOK_of_bad_point hpA (mem_singleton q) hsupp hgap id

/-! ## 第二部分：`R12K` `Spokes` / `Barrier` 到 `CellOK` 的分支接入（全部 18 条圆弧/共圆角点格） -/

/-- 从 `R12K` 产出的 `Spokes T' (D.F idx) (D.l idx) (D.r idx) (D.apex idx)` 直接导出
    同圆弧任意相异两角点的 `Barrier T'`。 -/
theorem barrier_of_r12k_spokes (D : RealConfigJointData) {T' : ℕ → Mesh}
    (idx : RealConfigIdx)
    (hsp : Spokes T' (D.F idx) (D.l idx) (D.r idx) (D.apex idx))
    {a c : ℝ} (ha : a ∈ Icc (D.l idx) (D.r idx)) (hc : c ∈ Icc (D.l idx) (D.r idx))
    (hne : a ≠ c) :
    Barrier T' ((D.F idx).atAngle a) ((D.F idx).atAngle c) := by
  have hord := realArc_order D.g D.hX_pos D.hX_width D.hlr₀ D.hrd₀ D.hdl₀ idx
  exact fan_pair hsp hord.2.1 hord.2.2 ha hc hne

/-- 从 `R12K` 产出的 `Spokes` 直接导出跨辐条 `Crosses → Barrier T'`。 -/
theorem barrier_cross_of_r12k_spokes (D : RealConfigJointData) {T' : ℕ → Mesh}
    (idx : RealConfigIdx)
    (hsp : Spokes T' (D.F idx) (D.l idx) (D.r idx) (D.apex idx))
    {t : ℝ} (ht : t ∈ Ioo (D.l idx) (D.r idx)) {p q : P}
    (hcr : Crosses p q ((D.F idx).atAngle (D.apex idx)) ((D.F idx).atAngle t)) :
    Barrier T' p q := by
  refine block_barrier
    (F := fun a b => ∃ s ∈ Ioo (D.l idx) (D.r idx),
      a = (D.F idx).atAngle (D.apex idx) ∧ b = (D.F idx).atAngle s)
    (by
      rintro _ _ ⟨s, hs, rfl, rfl⟩
      exact hsp s hs)
    ⟨(D.F idx).atAngle (D.apex idx), (D.F idx).atAngle t,
     ⟨t, ht, rfl, rfl⟩, hcr⟩

/-- **同圆弧任意子集对直接接入 `CellOK`**：
    给定 `R12K` 对 `idx : RealConfigIdx` 产出的 `Spokes T'` 与 `htag : ∀ x y, Barrier T' x y → tag x y`，
    任意落在 `(D.F idx).atAngle '' Icc (D.l idx) (D.r idx)` 内的子集 `A, B` 直接满足 `CellOK`
    （`p = q` 平凡闭合，`p ≠ q` 经 `fan_pair` 进 `Barrier T'` 再进 `tag`）。 -/
theorem cellOK_sameCircleArc_of_r12k_spokes (D : RealConfigJointData)
    {K_set : Set P} {T' : ℕ → Mesh} {tag : P → P → Prop} {h : P → ℝ}
    (idx : RealConfigIdx)
    (htag : ∀ x y, Barrier T' x y → tag x y)
    (hsp : Spokes T' (D.F idx) (D.l idx) (D.r idx) (D.apex idx))
    {A B : Set P}
    (hA : A ⊆ (D.F idx).atAngle '' Icc (D.l idx) (D.r idx))
    (hB : B ⊆ (D.F idx).atAngle '' Icc (D.l idx) (D.r idx)) :
    CellOK K_set tag h A B := by
  intro p hp q hq s v _ gap
  by_cases hpq : p = q
  · subst hpq; simp at gap
  · obtain ⟨a, ha, rfl⟩ := hA hp
    obtain ⟨c, hc, rfl⟩ := hB hq
    have hac : a ≠ c := fun e => hpq (congrArg (D.F idx).atAngle e)
    exact htag _ _ (barrier_of_r12k_spokes D idx hsp ha hc hac)

/-- **H 组 7 条圆弧局部射线接缝总接入 `CellOK`**
    （`#11 c×C`, `#75 a0×B`, `#78 a0×W0`, `#131 a1_L0×U`, `#165 a2_L0×R0`, `#604 a1_L1×W1`, `#652 a3_L1×R1`）：
    - `q = R.pt l`（全部 `l ∈ ℕ`）：由 `hnat`（例如 `R12H.seam_full_nat_passed`）接入；
    - `q = R.base`（`l = ∞`，落于圆弧 `D.F idx` 上）：由 `R12K` `Spokes` 经 `cellOK_sameCircleArc_of_r12k_spokes`
      一次性闭合（`p = R.base` 平凡，`p ≠ R.base` 走 `Barrier T' → tag`）。 -/
theorem cellOK_circle_seam_of_nat_and_r12k_spokes (D : RealConfigJointData)
    {K_set : Set P} {T' : ℕ → Mesh} {tag : P → P → Prop} {h : P → ℝ}
    (idx : RealConfigIdx)
    {γ : ℝ → P} {t_lo t_hi θ_base : ℝ} (R : GeoRay)
    (htag : ∀ x y, Barrier T' x y → tag x y)
    (hsp : Spokes T' (D.F idx) (D.l idx) (D.r idx) (D.apex idx))
    (hγ_on : γ '' Icc t_lo t_hi ⊆ (D.F idx).atAngle '' Icc (D.l idx) (D.r idx))
    (hbase_eq : R.base = (D.F idx).atAngle θ_base)
    (hθ_base : θ_base ∈ Icc (D.l idx) (D.r idx))
    (hnat : ∀ t ∈ Icc t_lo t_hi, ∀ l : ℕ, Passed K_set tag h (γ t) (R.pt l)) :
    CellOK K_set tag h (γ '' Icc t_lo t_hi) R.limitSet := by
  refine cellOK_of_insert_right ?_ ?_
  · refine cellOK_sameCircleArc_of_r12k_spokes D idx htag hsp hγ_on ?_
    rw [singleton_subset_iff, hbase_eq]
    exact ⟨θ_base, hθ_base, rfl⟩
  · refine cellOK_of_passed ?_
    rintro _ ⟨t, ht, rfl⟩ _ ⟨l, rfl⟩
    exact hnat t ht l

/-- **F/G 组 5 条壳层切分圆弧×非局部射线 `l = ∞` 接入 `CellOK`（弧在左、射线在右：`#366 a1_L0×W1`, `#737 a2_L1×W2`）**：
    - `q = R.pt l`（全部 `l ∈ ℕ`，即 `r > 0`）：由 F/G 组的圆外 `Four`/`Bracket` `hpos` 闭合；
    - `q = R.base`（`l = ∞`，即 `r = 0`）：由 `R12K` `Spokes` 闭合。 -/
theorem cellOK_nonlocal_circle_ray_right_of_r12k_spokes (D : RealConfigJointData)
    {K_set : Set P} {T' : ℕ → Mesh} {tag : P → P → Prop} {h : P → ℝ}
    (idx : RealConfigIdx)
    {γ : ℝ → P} {t_lo t_hi θ_base : ℝ} (R : GeoRay)
    (htag : ∀ x y, Barrier T' x y → tag x y)
    (hsp : Spokes T' (D.F idx) (D.l idx) (D.r idx) (D.apex idx))
    (hγ_on : γ '' Icc t_lo t_hi ⊆ (D.F idx).atAngle '' Icc (D.l idx) (D.r idx))
    (hbase_eq : R.base = (D.F idx).atAngle θ_base)
    (hθ_base : θ_base ∈ Icc (D.l idx) (D.r idx))
    (hpos : ∀ t ∈ Icc t_lo t_hi, ∀ l : ℕ, Passed K_set tag h (γ t) (R.pt l)) :
    CellOK K_set tag h (γ '' Icc t_lo t_hi) R.limitSet :=
  cellOK_circle_seam_of_nat_and_r12k_spokes D idx R htag hsp hγ_on hbase_eq hθ_base hpos

/-- **F/G 组 5 条壳层切分圆弧×非局部射线 `l = ∞` 接入 `CellOK`（射线在左、弧在右：`#459 U×a1_L1`, `#503 R0×a2_L1`, `#804 R1×a3_L2`）**。 -/
theorem cellOK_nonlocal_circle_ray_left_of_r12k_spokes (D : RealConfigJointData)
    {K_set : Set P} {T' : ℕ → Mesh} {tag : P → P → Prop} {h : P → ℝ}
    (idx : RealConfigIdx)
    {γ : ℝ → P} {t_lo t_hi θ_base : ℝ} (R : GeoRay)
    (htag : ∀ x y, Barrier T' x y → tag x y)
    (hsp : Spokes T' (D.F idx) (D.l idx) (D.r idx) (D.apex idx))
    (hγ_on : γ '' Icc t_lo t_hi ⊆ (D.F idx).atAngle '' Icc (D.l idx) (D.r idx))
    (hbase_eq : R.base = (D.F idx).atAngle θ_base)
    (hθ_base : θ_base ∈ Icc (D.l idx) (D.r idx))
    (hpos : ∀ l : ℕ, ∀ t ∈ Icc t_lo t_hi, Passed K_set tag h (R.pt l) (γ t)) :
    CellOK K_set tag h R.limitSet (γ '' Icc t_lo t_hi) := by
  refine cellOK_of_insert_left ?_ ?_
  · refine cellOK_sameCircleArc_of_r12k_spokes D idx htag hsp ?_ hγ_on
    rw [singleton_subset_iff, hbase_eq]
    exact ⟨θ_base, hθ_base, rfl⟩
  · refine cellOK_of_passed ?_
    rintro _ ⟨l, rfl⟩ _ ⟨t, ht, rfl⟩
    exact hpos l t ht

/-- **A/B 组单共圆角点曲线对接入 `CellOK`（`#28 b0×t1` 及 `#334 b1×t2` 离角纯 `Four` + 角点方案）**：
    - 除唯一共圆角点 `(u₀, v₀)` 外的一切 `(u, v)` 由 `hoff`（例如 `R12A.passed_cocircular_corner`）给出 `Passed`；
    - 唯一共圆角点 `(γ₁ u₀, γ₂ v₀) = ((D.F idx).atAngle a, (D.F idx).atAngle c)`（`a ≠ c`）由 `R12K` `Spokes` 闭合。 -/
theorem cellOK_cocircular_curve_corner_of_r12k_spokes (D : RealConfigJointData)
    {K_set : Set P} {T' : ℕ → Mesh} {tag : P → P → Prop} {h : P → ℝ}
    (idx : RealConfigIdx)
    {γ₁ γ₂ : ℝ → P} {u_lo u_hi v_lo v_hi u₀ v₀ a c : ℝ}
    (htag : ∀ x y, Barrier T' x y → tag x y)
    (hsp : Spokes T' (D.F idx) (D.l idx) (D.r idx) (D.apex idx))
    (ha : a ∈ Icc (D.l idx) (D.r idx)) (hc : c ∈ Icc (D.l idx) (D.r idx)) (hac : a ≠ c)
    (hγ₁0 : γ₁ u₀ = (D.F idx).atAngle a) (hγ₂0 : γ₂ v₀ = (D.F idx).atAngle c)
    (hoff : ∀ u ∈ Icc u_lo u_hi, ∀ v ∈ Icc v_lo v_hi,
      (u ≠ u₀ ∨ v ≠ v₀) → Passed K_set tag h (γ₁ u) (γ₂ v)) :
    CellOK K_set tag h (γ₁ '' Icc u_lo u_hi) (γ₂ '' Icc v_lo v_hi) := by
  refine cellOK_of_passed ?_
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  by_cases hcorner : u = u₀ ∧ v = v₀
  · rcases hcorner with ⟨rfl, rfl⟩
    rw [hγ₁0, hγ₂0]
    exact Or.inr (Or.inl (htag _ _ (barrier_of_r12k_spokes D idx hsp ha hc hac)))
  · exact hoff u hu v hv (not_and_or.mp hcorner)

/-- **B 组 `#334 (b1 × t2)` 单条已证换向圆辐条全矩形横截接入 `CellOK`**：
    只要对全部 `(u, v) ∈ [u_lo, u_hi] × [v_lo, v_hi]`，弦 `(γ₁ u, γ₂ v)` 严格真交叉
    `D.F idx` 的辐条 `(apex, atAngle t)`，则 `R12K` `Spokes` 一次性推出整格 `CellOK`。 -/
theorem cellOK_cocircular_curve_uniform_cross_of_r12k_spokes (D : RealConfigJointData)
    {K_set : Set P} {T' : ℕ → Mesh} {tag : P → P → Prop} {h : P → ℝ}
    (idx : RealConfigIdx)
    {γ₁ γ₂ : ℝ → P} {u_lo u_hi v_lo v_hi t : ℝ}
    (htag : ∀ x y, Barrier T' x y → tag x y)
    (hsp : Spokes T' (D.F idx) (D.l idx) (D.r idx) (D.apex idx))
    (ht : t ∈ Ioo (D.l idx) (D.r idx))
    (hcross : ∀ u ∈ Icc u_lo u_hi, ∀ v ∈ Icc v_lo v_hi,
      Crosses (γ₁ u) (γ₂ v) ((D.F idx).atAngle (D.apex idx)) ((D.F idx).atAngle t)) :
    CellOK K_set tag h (γ₁ '' Icc u_lo u_hi) (γ₂ '' Icc v_lo v_hi) := by
  refine cellOK_of_passed ?_
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  exact Or.inr (Or.inl (htag _ _ (barrier_cross_of_r12k_spokes D idx hsp ht (hcross u hu v hv))))

/-- **E/F 组孤立共圆角点曲线×射线接入 `CellOK`（弧在左、射线在右：`#37 b0×W0`, `#112 t1×B`, `#338 b1×W1`）**：
    - `q = R.pt l`（`l ∈ ℕ`）：由 `hnat` 闭合；
    - `q = R.base` 且 `t ≠ t₀`：由 `hoff_base`（`ENDPOINT_FOUR_PULL` / `circle_ext_four`）闭合；
    - 唯一孤立角点 `(γ t₀, R.base) = ((D.F idx).atAngle a, (D.F idx).atAngle c)`：由 `R12K` `Spokes` 闭合。 -/
theorem cellOK_cocircular_ray_corner_right_of_r12k_spokes (D : RealConfigJointData)
    {K_set : Set P} {T' : ℕ → Mesh} {tag : P → P → Prop} {h : P → ℝ}
    (idx : RealConfigIdx)
    {γ : ℝ → P} {t_lo t_hi t₀ a c : ℝ} (R : GeoRay)
    (htag : ∀ x y, Barrier T' x y → tag x y)
    (hsp : Spokes T' (D.F idx) (D.l idx) (D.r idx) (D.apex idx))
    (ha : a ∈ Icc (D.l idx) (D.r idx)) (hc : c ∈ Icc (D.l idx) (D.r idx)) (hac : a ≠ c)
    (hγ0 : γ t₀ = (D.F idx).atAngle a) (hbase : R.base = (D.F idx).atAngle c)
    (hnat : ∀ t ∈ Icc t_lo t_hi, ∀ l : ℕ, Passed K_set tag h (γ t) (R.pt l))
    (hoff_base : ∀ t ∈ Icc t_lo t_hi, t ≠ t₀ → Passed K_set tag h (γ t) R.base) :
    CellOK K_set tag h (γ '' Icc t_lo t_hi) R.limitSet := by
  refine cellOK_of_insert_right ?_ ?_
  · refine cellOK_of_passed ?_
    rintro _ ⟨t, ht, rfl⟩ y hy
    rw [mem_singleton_iff] at hy; subst hy
    by_cases hteq : t = t₀
    · subst hteq
      rw [hγ0, hbase]
      exact Or.inr (Or.inl (htag _ _ (barrier_of_r12k_spokes D idx hsp ha hc hac)))
    · exact hoff_base t ht hteq
  · refine cellOK_of_passed ?_
    rintro _ ⟨t, ht, rfl⟩ _ ⟨l, rfl⟩
    exact hnat t ht l

/-- **F 组孤立共圆角点射线×曲线接入 `CellOK`（射线在左、弧在右：`#460 U×t2`）**。 -/
theorem cellOK_cocircular_ray_corner_left_of_r12k_spokes (D : RealConfigJointData)
    {K_set : Set P} {T' : ℕ → Mesh} {tag : P → P → Prop} {h : P → ℝ}
    (idx : RealConfigIdx)
    {γ : ℝ → P} {t_lo t_hi t₀ a c : ℝ} (R : GeoRay)
    (htag : ∀ x y, Barrier T' x y → tag x y)
    (hsp : Spokes T' (D.F idx) (D.l idx) (D.r idx) (D.apex idx))
    (ha : a ∈ Icc (D.l idx) (D.r idx)) (hc : c ∈ Icc (D.l idx) (D.r idx)) (hac : a ≠ c)
    (hbase : R.base = (D.F idx).atAngle a) (hγ0 : γ t₀ = (D.F idx).atAngle c)
    (hnat : ∀ l : ℕ, ∀ t ∈ Icc t_lo t_hi, Passed K_set tag h (R.pt l) (γ t))
    (hoff_base : ∀ t ∈ Icc t_lo t_hi, t ≠ t₀ → Passed K_set tag h R.base (γ t)) :
    CellOK K_set tag h R.limitSet (γ '' Icc t_lo t_hi) := by
  refine cellOK_of_insert_left ?_ ?_
  · refine cellOK_of_passed ?_
    rintro x hx _ ⟨t, ht, rfl⟩
    rw [mem_singleton_iff] at hx; subst hx
    by_cases hteq : t = t₀
    · subst hteq
      rw [hbase, hγ0]
      exact Or.inr (Or.inl (htag _ _ (barrier_of_r12k_spokes D idx hsp ha hc hac)))
    · exact hoff_base t ht hteq
  · refine cellOK_of_passed ?_
    rintro _ ⟨l, rfl⟩ _ ⟨t, ht, rfl⟩
    exact hnat l t ht

/-- **`R12K` 端到端单层模板总装直通全部共圆 `CellOK`**：
    直接以 `R12K.RealConfigJointData.joint_real_config_from_template` 的精确前提（**显式暴露未证输入
    `R : DelaunayRealization D.K A_full`，绝不假定其存在！**）为输入，产出**同一重剖分网格 `T'`**，
    同时向全部 `RealConfigIdx`（中央圆 `.center` 与右/左臂全部换向圆 `.right j`/`.left j`）提供：
    1. 全局 `Sample T' D.K` 与 `Spokes T'`；
    2. 任意同圆弧子集对 `CellOK`；
    3. 任意 H 组圆弧接缝 / F-G 组 `l = ∞` 非局部圆弧射线的 `CellOK`；
    4. 任意 A/B/E/F 组单共圆角点与单辐条横截格的 `CellOK`！ -/
theorem r12k_template_discharges_circle_spokes_to_cellOK
    (D : RealConfigJointData)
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
    (R : DelaunayRealization D.K
      (fullConfigSiteApprox A_core A_T0 D.E D.hk0 D.hk1
        D.hT0_max depth hdepth_mono hdepth_lim subdiv hsub_mono minSub hminSub_lim hminSub_le hT0_err_anti)) :
    ∃ T' : ℕ → Mesh,
      Sample T' D.K ∧
      (∀ idx : RealConfigIdx, Spokes T' (D.F idx) (D.l idx) (D.r idx) (D.apex idx)) ∧
      (∀ {K_set : Set P} {tag : P → P → Prop} {h : P → ℝ},
        (∀ x y, Barrier T' x y → tag x y) →
        ∀ idx : RealConfigIdx, ∀ {A B : Set P},
          A ⊆ (D.F idx).atAngle '' Icc (D.l idx) (D.r idx) →
          B ⊆ (D.F idx).atAngle '' Icc (D.l idx) (D.r idx) →
          CellOK K_set tag h A B) := by
  obtain ⟨T', _, _, _, hsamp, hspokes, _, _, _, _⟩ :=
    D.joint_real_config_from_template A_core A_T0 depth hdepth_mono hdepth_lim
      subdiv hsub_mono minSub hminSub_lim hminSub_le hT0_err_anti d_c hdc_lim hsub_lim
      hCore_sub hCore_onB hT0_sub hT0_onB h0_Core_corners h1_Core_corners h1_T0_corners h2_T0_corners R
  refine ⟨T', hsamp, hspokes, ?_⟩
  intro K_set tag h htag idx A B hA hB
  exact cellOK_sameCircleArc_of_r12k_spokes D idx htag (hspokes idx) hA hB

/-! ## 第三部分：H 组 14 条条带轨道接缝 `l = ∞` 接入 `CellOK`（`SameStrip` + `DualEndpoints` + `UpperRailComplete` + `guard` 基点） -/

/-- 辅助二分：闭区间 `[lo, hi]` 任一点 `g` 相对端点 `g_end ∈ {lo, hi}` 必落入：
    同点 `g = g_end`、严格内点 `g ∈ (lo, hi)`、或远端点 `g = g_far` 三支之一。 -/
theorem endpoint_trichotomy {lo hi g g_end g_far : ℝ}
    (hg : g ∈ Icc lo hi)
    (hend : (g_end = lo ∧ g_far = hi) ∨ (g_end = hi ∧ g_far = lo)) :
    g = g_end ∨ g ∈ Ioo lo hi ∨ g = g_far := by
  by_cases hioo : g ∈ Ioo lo hi
  · exact Or.inr (Or.inl hioo)
  · have hside : g = lo ∨ g = hi := by
      rcases hg.1.eq_or_lt with h1 | h1
      · exact Or.inl h1.symm
      · rcases hg.2.eq_or_lt with h2 | h2
        · exact Or.inr h2
        · exact (hioo ⟨h1, h2⟩).elim
    rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hside with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
    · rcases hside with rfl | rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl

/-- **H 组 8 条下轨局部射线接缝接入 `CellOK`**
    （`#32 b0×Z`, `#34 b0×B`, `#95 b1×T`, `#96 b1×U`, `#149 b2×P0`, `#150 b2×R0`, `#641 b3×P1`, `#642 b3×R1`）：
    - `l ∈ ℕ`：由 `hnat`（`R12H.seam_full_nat_passed`）接入；
    - `l = ∞`（`q = R.base = S.rail (-1) g_end`）：
      1. `g = g_end`：同点平凡；
      2. `g ∈ Ioo S.lo S.hi`：由 `SameStrip.strip_bracket_lower_rail` 产出 `Bracket D`；
      3. `g = g_far`（远双端点，**零 `NormalAt` 假设**）：由 `hfar` 放电（既可由 `DualEndpoints` 的 `Four` / H 尾盒 `Four`，
         也可由 `cellOK_of_guard_base_pair` 的 `guard` 基点 `CellOK` 放电）。 -/
theorem cellOK_strip_lower_seam_full {D : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {S : StripData} {g_end g_far : ℝ} (R : GeoRay)
    (hend : (g_end = S.lo ∧ g_far = S.hi) ∨ (g_end = S.hi ∧ g_far = S.lo))
    (hbase : R.base = S.rail (-1) g_end)
    (hbot_mem : ∀ g ∈ Icc S.lo S.hi, S.rail (-1) g ∈ D)
    (htop_mem : ∀ g ∈ Ioo S.lo S.hi, S.rail 1 g ∈ D)
    (hcurv_bot : ∀ g ∈ Ioo S.lo S.hi, S.curvature (-1) g < 0)
    (hnat : ∀ g ∈ Icc S.lo S.hi, ∀ l : ℕ, Passed D tag h (S.rail (-1) g) (R.pt l))
    (hfar : CellOK D tag h {S.rail (-1) g_far} {R.base}) :
    CellOK D tag h (S.rail (-1) '' Icc S.lo S.hi) R.limitSet := by
  refine cellOK_of_insert_right ?_ ?_
  · intro p hp q hq s v supp gap
    rcases hp with ⟨g, hg, rfl⟩
    rw [mem_singleton_iff] at hq; subst hq
    have hlo_le_hi : S.lo ≤ S.hi := hg.1.trans hg.2
    have hg_end_icc : g_end ∈ Icc S.lo S.hi := by
      rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨le_rfl, hlo_le_hi⟩
      · exact ⟨hlo_le_hi, le_rfl⟩
    rcases endpoint_trichotomy hg hend with rfl | hioo | rfl
    · rw [hbase] at gap; simp at gap
    · have hne : g ≠ g_end := by
        rcases hend with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hioo.1.ne'
        · exact hioo.2.ne
      have hmem : ∀ᶠ u in 𝓝 g, S.rail (-1) u ∈ D :=
        Filter.mem_of_superset (Ioo_mem_nhds hioo.1 hioo.2) fun u hu => hbot_mem u (Ioo_subset_Icc_self hu)
      have hbrk : Bracket D (S.rail (-1) g) (S.rail (-1) g_end) :=
        S.strip_bracket_lower_rail hioo hg_end_icc hne hmem (htop_mem g hioo) hcurv_bot
      rw [hbase] at supp gap ⊢
      exact passed_sound (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hbrk))))))) supp gap
    · exact hfar _ rfl _ rfl s v supp gap
  · refine cellOK_of_passed ?_
    rintro _ ⟨g, hg, rfl⟩ _ ⟨l, rfl⟩
    exact hnat g hg l

/-- **H 组 6 条上轨局部射线接缝接入 `CellOK`（`SameStrip` 一般上轨接口）**
    （`#54 t0×C`, `#56 t0×T`, `#115 t1×W0`, `#116 t1×P0`, `#617 t2×W1`, `#618 t2×P1`）：
    - `l ∈ ℕ`：由 `hnat` 接入；
    - `l = ∞`：同点平凡 + 开内点 `SameStrip.strip_bracket_upper_rail` + 远端点 `hfar`（`DualEndpoints` 或 `guard` 基点 `CellOK`）。 -/
theorem cellOK_strip_upper_seam_full {D : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {S : StripData} {g_end g_far : ℝ} (R : GeoRay)
    (hend : (g_end = S.lo ∧ g_far = S.hi) ∨ (g_end = S.hi ∧ g_far = S.lo))
    (hbase : R.base = S.rail 1 g_end)
    (htop_mem : ∀ g ∈ Icc S.lo S.hi, S.rail 1 g ∈ D)
    (hbot_mem : ∀ g ∈ Ioo S.lo S.hi, S.rail (-1) g ∈ D)
    (hcurv_top : ∀ g ∈ Ioo S.lo S.hi, S.curvature 1 g < 2)
    (hcos_top : ∀ g₁ ∈ Ioo S.lo S.hi, ∀ g₂ ∈ Ioo S.lo S.hi,
      0.8 < Real.cos (S.normalAngle 1 g₁ - S.normalAngle 1 g₂))
    (hguard_top : ∀ g ∈ Ioo S.lo S.hi,
      ∃ b ∈ D, 2 * ‖b - S.rail 1 g‖ ^ 2 < ⟪S.normal 1 g, b - S.rail 1 g⟫)
    (hnat : ∀ g ∈ Icc S.lo S.hi, ∀ l : ℕ, Passed D tag h (S.rail 1 g) (R.pt l))
    (hfar : CellOK D tag h {S.rail 1 g_far} {R.base}) :
    CellOK D tag h (S.rail 1 '' Icc S.lo S.hi) R.limitSet := by
  refine cellOK_of_insert_right ?_ ?_
  · intro p hp q hq s v supp gap
    rcases hp with ⟨g, hg, rfl⟩
    rw [mem_singleton_iff] at hq; subst hq
    have hlo_le_hi : S.lo ≤ S.hi := hg.1.trans hg.2
    have hg_end_icc : g_end ∈ Icc S.lo S.hi := by
      rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨le_rfl, hlo_le_hi⟩
      · exact ⟨hlo_le_hi, le_rfl⟩
    rcases endpoint_trichotomy hg hend with rfl | hioo | rfl
    · rw [hbase] at gap; simp at gap
    · have hne : g ≠ g_end := by
        rcases hend with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hioo.1.ne'
        · exact hioo.2.ne
      have hmem : ∀ᶠ u in 𝓝 g, S.rail 1 u ∈ D :=
        Filter.mem_of_superset (Ioo_mem_nhds hioo.1 hioo.2) fun u hu => htop_mem u (Ioo_subset_Icc_self hu)
      have hbrk : Bracket D (S.rail 1 g) (S.rail 1 g_end) :=
        S.strip_bracket_upper_rail hioo hg_end_icc hne hmem (hbot_mem g hioo)
          hcurv_top (fun u hu => hcos_top u hu g hioo) (hguard_top g hioo)
      rw [hbase] at supp gap ⊢
      exact passed_sound (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hbrk))))))) supp gap
    · exact hfar _ rfl _ rfl s v supp gap
  · refine cellOK_of_passed ?_
    rintro _ ⟨g, hg, rfl⟩ _ ⟨l, rfl⟩
    exact hnat g hg l

/-- **H 组上轨接缝直连 `UpperRailComplete` 分段保护盒证书到 `CellOK`**
    （消除 `hcurv_top`/`hcos_top`/`hguard_top` 三个前提，直接复用内核已证的 16 段 `T:3` / 10 段 `D04` 保护盒！）。 -/
theorem cellOK_strip_upper_seam_of_guardSegs {D : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {S : StripData} {ΘLo ΘHi bxLo bxHi byLo byHi g_end g_far : ℝ} {b : P}
    {gsegs : List UpperRailGuardSeg} (R : GeoRay)
    (hend : (g_end = S.lo ∧ g_far = S.hi) ∨ (g_end = S.hi ∧ g_far = S.lo))
    (hbase : R.base = S.rail 1 g_end)
    (htop_mem : ∀ g ∈ Icc S.lo S.hi, S.rail 1 g ∈ D)
    (hbot_mem : ∀ g ∈ Ioo S.lo S.hi, S.rail (-1) g ∈ D)
    (hbD : b ∈ D) (hb : b 0 ∈ Icc bxLo bxHi ∧ b 1 ∈ Icc byLo byHi)
    (hvalid : ∀ gseg ∈ gsegs, gseg.Valid ΘLo ΘHi bxLo bxHi byLo byHi)
    (hcov : S.CoveredByGuardSegs gsegs)
    (hspan : ΘHi - ΘLo ≤ 0.643)
    (hnat : ∀ g ∈ Icc S.lo S.hi, ∀ l : ℕ, Passed D tag h (S.rail 1 g) (R.pt l))
    (hfar : CellOK D tag h {S.rail 1 g_far} {R.base}) :
    CellOK D tag h (S.rail 1 '' Icc S.lo S.hi) R.limitSet := by
  refine cellOK_of_insert_right ?_ ?_
  · intro p hp q hq s v supp gap
    rcases hp with ⟨g, hg, rfl⟩
    rw [mem_singleton_iff] at hq; subst hq
    have hlo_le_hi : S.lo ≤ S.hi := hg.1.trans hg.2
    have hg_end_icc : g_end ∈ Icc S.lo S.hi := by
      rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨le_rfl, hlo_le_hi⟩
      · exact ⟨hlo_le_hi, le_rfl⟩
    rcases endpoint_trichotomy hg hend with rfl | hioo | rfl
    · rw [hbase] at gap; simp at gap
    · have hne : g ≠ g_end := by
        rcases hend with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hioo.1.ne'
        · exact hioo.2.ne
      have hmem : ∀ᶠ u in 𝓝 g, S.rail 1 u ∈ D :=
        Filter.mem_of_superset (Ioo_mem_nhds hioo.1 hioo.2) fun u hu => htop_mem u (Ioo_subset_Icc_self hu)
      rw [hbase] at supp
      exact (S.strip_stop_upper_rail_of_guardSegs hioo hg_end_icc hne hmem (hbot_mem g hioo)
        hbD hb hvalid hcov hspan supp).elim
    · exact hfar _ rfl _ rfl s v supp gap
  · refine cellOK_of_passed ?_
    rintro _ ⟨g, hg, rfl⟩ _ ⟨l, rfl⟩
    exact hnat g hg l

/-- **统一闭条带 `DualEndpoints.closed_strip_passed` + H 组 `l ∈ ℕ` 一步接入 `CellOK`**
    （同时覆盖上下轨 `σ ∈ {-1, 1}`，由 `StripDualFourWitnesses D S` 自动放电远双端点）。 -/
theorem cellOK_strip_seam_from_closed_strip {D : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {S : StripData} {σ g_end : ℝ} (R : GeoRay)
    (hσ : σ ^ 2 = 1) (hg_end : g_end ∈ Icc S.lo S.hi)
    (hbase : R.base = S.rail σ g_end)
    (htop_mem : ∀ g ∈ Icc S.lo S.hi, S.rail 1 g ∈ D)
    (hbot_mem : ∀ g ∈ Icc S.lo S.hi, S.rail (-1) g ∈ D)
    (hgate : ∀ g ∈ Icc S.lo S.hi,
      |h (S.rail 1 g) - h (S.rail (-1) g)| = dist (S.rail 1 g) (S.rail (-1) g))
    (hcurv_bot : ∀ g ∈ Ioo S.lo S.hi, S.curvature (-1) g < 0)
    (hcurv_top : ∀ g ∈ Ioo S.lo S.hi, S.curvature 1 g < 2)
    (hcos_top : ∀ g₁ ∈ Ioo S.lo S.hi, ∀ g₂ ∈ Ioo S.lo S.hi,
      0.8 < Real.cos (S.normalAngle 1 g₁ - S.normalAngle 1 g₂))
    (hguard_top : ∀ g ∈ Ioo S.lo S.hi,
      ∃ b ∈ D, 2 * ‖b - S.rail 1 g‖ ^ 2 < ⟪S.normal 1 g, b - S.rail 1 g⟫)
    (hdiff_neg : ∀ σ_p : ℝ, σ_p ^ 2 = 1 → ∀ g_p ∈ Ioo S.lo S.hi, ∀ g_q ∈ Icc S.lo S.hi,
      ⟪S.normal σ_p g_p, S.rail (-σ_p) g_q - S.rail σ_p g_p⟫ < 0)
    (hfour : StripDualFourWitnesses D S)
    (hnat : ∀ g ∈ Icc S.lo S.hi, ∀ l : ℕ, Passed D tag h (S.rail σ g) (R.pt l)) :
    CellOK D tag h (S.rail σ '' Icc S.lo S.hi) R.limitSet := by
  refine cellOK_of_insert_right ?_ ?_
  · refine cellOK_of_passed ?_
    rintro _ ⟨g, hg, rfl⟩ y hy
    rw [mem_singleton_iff] at hy; subst hy
    rw [hbase]
    exact closed_strip_passed htop_mem hbot_mem hgate hcurv_bot hcurv_top hcos_top
      hguard_top hdiff_neg hfour hσ hσ hg hg_end
  · refine cellOK_of_passed ?_
    rintro _ ⟨g, hg, rfl⟩ _ ⟨l, rfl⟩
    exact hnat g hg l

/-- **周期复制条带（`11` 块 `bodySet ⊆ pool`：`#617 t2×W1`, `#618 t2×P1`, `#641 b3×P1`, `#642 b3×R1`）接入 `CellOK`**：
    将 `DualEndpoints.repeated_closed_strip_sound_iterate`（处理任意第 `m` 层复制条带的 `l = ∞`）
    与 `hnat`（处理全部 `l ∈ ℕ`）合并，直接推出 `CellOK W.pool W.tag h`（并支持单调限制到 `W.bodySet`）。 -/
theorem cellOK_repeated_strip_seam_iterate
    {K B : Set P} {e : P} {m₀ k : ℝ} {T : ℕ → Mesh} {h : P → ℝ}
    (W : Window K B e m₀ k T h) {S : StripData}
    {σ g_end : ℝ} (m : ℕ) (R_m : GeoRay)
    (hσ : σ ^ 2 = 1) (hg_end : g_end ∈ Icc S.lo S.hi)
    (hbase : R_m.base = W.S.f^[m] (S.rail σ g_end))
    (htop_pool : ∀ g ∈ Icc S.lo S.hi, S.rail 1 g ∈ W.pool)
    (hbot_pool : ∀ g ∈ Icc S.lo S.hi, S.rail (-1) g ∈ W.pool)
    (hgate : ∀ g ∈ Icc S.lo S.hi,
      |h (S.rail 1 g) - h (S.rail (-1) g)| = dist (S.rail 1 g) (S.rail (-1) g))
    (hcurv_bot : ∀ g ∈ Ioo S.lo S.hi, S.curvature (-1) g < 0)
    (hcurv_top : ∀ g ∈ Ioo S.lo S.hi, S.curvature 1 g < 2)
    (hcos_top : ∀ g₁ ∈ Ioo S.lo S.hi, ∀ g₂ ∈ Ioo S.lo S.hi,
      0.8 < Real.cos (S.normalAngle 1 g₁ - S.normalAngle 1 g₂))
    (hguard_body : ∀ g ∈ Ioo S.lo S.hi,
      ∃ b ∈ W.bodySet, 2 * ‖b - S.rail 1 g‖ ^ 2 < ⟪S.normal 1 g, b - S.rail 1 g⟫)
    (hdiff_neg : ∀ σ_p : ℝ, σ_p ^ 2 = 1 → ∀ g_p ∈ Ioo S.lo S.hi, ∀ g_q ∈ Icc S.lo S.hi,
      ⟪S.normal σ_p g_p, S.rail (-σ_p) g_q - S.rail σ_p g_p⟫ < 0)
    (hfour_body : StripDualFourWitnesses W.bodySet S)
    (hnat : ∀ g ∈ Icc S.lo S.hi, ∀ l : ℕ,
      Passed W.pool W.tag h (W.S.f^[m] (S.rail σ g)) (R_m.pt l)) :
    CellOK W.pool W.tag h ((fun g => W.S.f^[m] (S.rail σ g)) '' Icc S.lo S.hi) R_m.limitSet := by
  refine cellOK_of_insert_right ?_ ?_
  · intro p hp q hq s v supp gap
    rcases hp with ⟨g, hg, rfl⟩
    rw [mem_singleton_iff] at hq; subst hq
    rw [hbase] at supp gap
    exact (repeated_closed_strip_sound_iterate W htop_pool hbot_pool hgate
      hcurv_bot hcurv_top hcos_top hguard_body hdiff_neg hfour_body
      m hσ hσ hg hg_end supp gap).elim
  · refine cellOK_of_passed ?_
    rintro _ ⟨g, hg, rfl⟩ _ ⟨l, rfl⟩
    exact hnat g hg l

/-! ## 第四部分：A/B/C 组 7 条 1D 共享端点异轨边线接入 `CellOK`（`#27, #49, #90, #348, #378, #719, #749`） -/

/-- **下轨 × 下一条带下轨 1D 边线归约总接入 `CellOK`**
    （`#27 b0×b1`, `#90 b1×b2`, `#378 b2×b3`, `#749 b3×b4`）：
    曲线 1 为 `S.rail (-1)`（`u ∈ [S.lo, S.hi]`），曲线 2 为 `γ₂`（`v ∈ [v_lo, v_hi]`）且共享上轨右端
    `γ₂ v_lo = S.rail 1 S.hi`：
    1. 主域 `v > v_lo`（以及 `v = v_lo` 时的非尾段 `u < u_cut`）：由 A/B/C 组 2D/1D 证书 `hmain` 闭合；
    2. 门角点 `(S.hi, v_lo)`：由精确门等式 `hgate` 闭合；
    3. 1D 内点边线 `u ∈ Ioo S.lo S.hi, v = v_lo`：由 `SameStrip.strip_bracket_diff_rail` 产出 `Bracket D` 闭合；
    4. 远双端点角点 `(S.lo, v_lo) = (S.rail (-1) S.lo, S.rail 1 S.hi)`（对 `#378` 其 1D 边线 `[0, 1) × {0}` 包含 `u = 0` 至关重要！）：
       由 `hdual` 放电（来自 `DualEndpoints.StripDualFourWitnesses.diagBotTop`、`guard` 基点 `CellOK` 或 A/C 组 1D `Four`）。 -/
theorem cellOK_bot_bot_1d_strip_edge {D : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {S : StripData} {γ₂ : ℝ → P} {v_lo v_hi : ℝ}
    (hcoinc : γ₂ v_lo = S.rail 1 S.hi)
    (hbot_mem : ∀ u ∈ Icc S.lo S.hi, S.rail (-1) u ∈ D)
    (htop_mem : ∀ u ∈ Ioo S.lo S.hi, S.rail 1 u ∈ D)
    (hdiff_neg : ∀ u ∈ Ioo S.lo S.hi, ⟪S.normal (-1) u, S.rail 1 S.hi - S.rail (-1) u⟫ < 0)
    (hgate : |h (S.rail 1 S.hi) - h (S.rail (-1) S.hi)| ≤ dist (S.rail (-1) S.hi) (S.rail 1 S.hi))
    (hdual : CellOK D tag h {S.rail (-1) S.lo} {S.rail 1 S.hi})
    (h2d_open : ∀ u ∈ Icc S.lo S.hi, ∀ v ∈ Ioc v_lo v_hi, Passed D tag h (S.rail (-1) u) (γ₂ v)) :
    CellOK D tag h (S.rail (-1) '' Icc S.lo S.hi) (γ₂ '' Icc v_lo v_hi) := by
  intro p hp q hq s w supp gap
  rcases hp with ⟨u, hu, rfl⟩
  rcases hq with ⟨v, hv, rfl⟩
  rcases hv.1.eq_or_lt with rfl | hv_pos
  · rw [hcoinc] at supp gap ⊢
    have hlo_le_hi : S.lo ≤ S.hi := hu.1.trans hu.2
    rcases endpoint_trichotomy hu (Or.inr ⟨rfl, rfl⟩) with rfl | hu_ioo | rfl
    · exact passed_sound (Or.inl hgate) supp gap
    · have hmem : ∀ᶠ t in 𝓝 u, S.rail (-1) t ∈ D :=
        Filter.mem_of_superset (Ioo_mem_nhds hu_ioo.1 hu_ioo.2) fun t ht =>
          hbot_mem t (Ioo_subset_Icc_self ht)
      have hbrk : Bracket D (S.rail (-1) u) (S.rail 1 S.hi) := by
        simpa using S.strip_bracket_diff_rail (σ_p := -1) (σ_q := 1) (by norm_num) (by norm_num)
          hu ⟨hlo_le_hi, le_rfl⟩ hu_ioo.2.ne hmem (by simpa using htop_mem u hu_ioo)
          (hdiff_neg u hu_ioo)
      exact passed_sound (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hbrk))))))) supp gap
    · exact hdual _ rfl _ rfl s w supp gap
  · exact passed_sound (h2d_open u hu v ⟨hv_pos, hv.2⟩) supp gap

/-- **上轨 × 下一条带上轨 1D 边线归约总接入 `CellOK`**
    （`#49 t0×t1`, `#348 t1×t2`, `#719 t2×t3`）：
    曲线 1 为 `γ₁`（`u ∈ [u_lo, u_hi]`）且 `γ₁ u_hi = S.rail (-1) S.lo`，曲线 2 为下一条带上轨
    `S.rail 1`（`v ∈ [S.lo, S.hi]`）：
    1. 主域 `u < u_hi`：由 A/B/C 组 2D 证书 `h2d_open` 闭合；
    2. 门角点 `(u_hi, S.lo)`：由精确门等式 `hgate` 闭合；
    3. 1D 内点边线 `u = u_hi, v ∈ Ioo S.lo S.hi`：由 `SameStrip.strip_bracket_diff_rail` 在内点 `q = S.rail 1 v` 处产出 `Bracket D q p` 闭合；
    4. 远双端点角点 `(u_hi, S.hi) = (S.rail (-1) S.lo, S.rail 1 S.hi)`（对 `#49` 与 `#348` 其 1D 边线 `{1} × (0, 1]` 包含 `v = 1` 至关重要！）：
       由 `hdual` 放电（来自 `DualEndpoints.StripDualFourWitnesses.diagBotTop`、`guard` 基点 `CellOK` 或 C 组 1D `Four`）。 -/
theorem cellOK_top_top_1d_strip_edge {D : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {S : StripData} {γ₁ : ℝ → P} {u_lo u_hi : ℝ}
    (hcoinc : γ₁ u_hi = S.rail (-1) S.lo)
    (htop_mem : ∀ v ∈ Icc S.lo S.hi, S.rail 1 v ∈ D)
    (hbot_mem : ∀ v ∈ Ioo S.lo S.hi, S.rail (-1) v ∈ D)
    (hdiff_neg : ∀ v ∈ Ioo S.lo S.hi, ⟪S.normal 1 v, S.rail (-1) S.lo - S.rail 1 v⟫ < 0)
    (hgate : |h (S.rail 1 S.lo) - h (S.rail (-1) S.lo)| ≤ dist (S.rail (-1) S.lo) (S.rail 1 S.lo))
    (hdual : CellOK D tag h {S.rail (-1) S.lo} {S.rail 1 S.hi})
    (h2d_open : ∀ u ∈ Ico u_lo u_hi, ∀ v ∈ Icc S.lo S.hi, Passed D tag h (γ₁ u) (S.rail 1 v)) :
    CellOK D tag h (γ₁ '' Icc u_lo u_hi) (S.rail 1 '' Icc S.lo S.hi) := by
  intro p hp q hq s w supp gap
  rcases hp with ⟨u, hu, rfl⟩
  rcases hq with ⟨v, hv, rfl⟩
  rcases hu.2.lt_or_eq with hu_lt | rfl
  · exact passed_sound (h2d_open u ⟨hu.1, hu_lt⟩ v hv) supp gap
  · rw [hcoinc] at supp gap ⊢
    have hlo_le_hi : S.lo ≤ S.hi := hv.1.trans hv.2
    rcases endpoint_trichotomy hv (Or.inl ⟨rfl, rfl⟩) with rfl | hv_ioo | rfl
    · exact passed_sound (Or.inl hgate) supp gap
    · have hmem : ∀ᶠ t in 𝓝 v, S.rail 1 t ∈ D :=
        Filter.mem_of_superset (Ioo_mem_nhds hv_ioo.1 hv_ioo.2) fun t ht =>
          htop_mem t (Ioo_subset_Icc_self ht)
      have hbrk : Bracket D (S.rail 1 v) (S.rail (-1) S.lo) :=
        S.strip_bracket_diff_rail (σ_p := 1) (σ_q := -1) (by norm_num) (by norm_num)
          hv ⟨le_rfl, hlo_le_hi⟩ hv_ioo.1.ne' hmem (hbot_mem v hv_ioo) (hdiff_neg v hv_ioo)
      exact passed_sound (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hbrk))))))) supp gap
    · exact hdual _ rfl _ rfl s w supp gap

/-- **直接把 `R12C.pair719_complete_assembly`（`#719 t2 × t3`）的 1D 尾段 `(0, v_tail]` 用 `SameStrip` 接到 `CellOK`**
    （注：当 `v_tail < 1` 如 `v_tail = 1/8` 时，尾段 `(0, v_tail]` 100% 落在开内点 `Ioo S.lo S.hi`，
    完全由 `SameStrip.strip_bracket_diff_rail` 放电，而远端点已由 C 组 1D `Four` 闭合）。 -/
theorem cellOK_pair719_from_strip3
    {D : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {S : StripData} {t2 : ℝ → P} {φ : ℝ → ℝ} {u_cut v_tail : ℝ}
    (hφ_ioo : ∀ v ∈ Ioc (0 : ℝ) v_tail, φ v ∈ Ioo S.lo S.hi)
    (hcoinc : t2 1 = S.rail (-1) S.lo)
    (hgate : |h (S.rail 1 (φ 0)) - h (t2 1)| = dist (t2 1) (S.rail 1 (φ 0)))
    (hbody : ∀ u ∈ Icc 0 u_cut, ∀ v ∈ Icc 0 1, Passed D tag h (t2 u) (S.rail 1 (φ v)))
    (hband : ∀ u ∈ Ico u_cut 1, ∀ v ∈ Icc 0 1, Four D (t2 u) (S.rail 1 (φ v)))
    (hedge_1d : ∀ v ∈ Icc v_tail 1, Four D (t2 1) (S.rail 1 (φ v)))
    (htop_mem : ∀ g ∈ Icc S.lo S.hi, S.rail 1 g ∈ D)
    (hbot_mem : ∀ g ∈ Ioo S.lo S.hi, S.rail (-1) g ∈ D)
    (hdiff_neg : ∀ g ∈ Ioo S.lo S.hi, ⟪S.normal 1 g, S.rail (-1) S.lo - S.rail 1 g⟫ < 0) :
    CellOK D tag h (t2 '' Icc 0 1) ((fun v => S.rail 1 (φ v)) '' Icc 0 1) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ s w supp gap
  refine Lean12C.pair719_complete_assembly (t2 := t2) (t3 := fun t => S.rail 1 (φ t))
    (b3 := fun _ => S.rail (-1) S.lo) hcoinc hgate hbody hband hedge_1d ?_ u hu v hv s w supp gap
  intro v' hv' s' w' supp' gap'
  have hioo := hφ_ioo v' hv'
  have hlo_le_hi : S.lo ≤ S.hi := hioo.1.le.trans hioo.2.le
  have hmem : ∀ᶠ g in 𝓝 (φ v'), S.rail 1 g ∈ D :=
    Filter.mem_of_superset (Ioo_mem_nhds hioo.1 hioo.2) fun g hg => htop_mem g (Ioo_subset_Icc_self hg)
  have hbrk : Bracket D (S.rail 1 (φ v')) (S.rail (-1) S.lo) :=
    S.strip_bracket_diff_rail (σ_p := 1) (σ_q := -1) (by norm_num) (by norm_num)
      (Ioo_subset_Icc_self hioo) ⟨le_rfl, hlo_le_hi⟩ hioo.1.ne' hmem (hbot_mem _ hioo) (hdiff_neg _ hioo)
  exact passed_sound (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hbrk))))))) supp' gap'

/-- **直接把 `R12C.pair749_complete_assembly`（`#749 b3 × b4`）的 1D 尾段 `(u_tail, 1)` 用 `SameStrip` 接到 `CellOK`**。 -/
theorem cellOK_pair749_from_strip3
    {D : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {S : StripData} {b4 : ℝ → P} {ψ : ℝ → ℝ} {v_cut u_tail : ℝ}
    (hψ_ioo : ∀ u ∈ Ioo u_tail (1 : ℝ), ψ u ∈ Ioo S.lo S.hi)
    (hcoinc : b4 0 = S.rail 1 S.hi)
    (hgate : |h (b4 0) - h (S.rail (-1) (ψ 1))| = dist (S.rail (-1) (ψ 1)) (b4 0))
    (hbody : ∀ u ∈ Icc 0 1, ∀ v ∈ Icc v_cut 1, Passed D tag h (S.rail (-1) (ψ u)) (b4 v))
    (hband : ∀ u ∈ Icc 0 1, ∀ v ∈ Ioc 0 v_cut, Four D (S.rail (-1) (ψ u)) (b4 v))
    (hedge_1d : ∀ u ∈ Icc 0 u_tail, Four D (S.rail (-1) (ψ u)) (b4 0))
    (hbot_mem : ∀ g ∈ Icc S.lo S.hi, S.rail (-1) g ∈ D)
    (htop_mem : ∀ g ∈ Ioo S.lo S.hi, S.rail 1 g ∈ D)
    (hdiff_neg : ∀ g ∈ Ioo S.lo S.hi, ⟪S.normal (-1) g, S.rail 1 S.hi - S.rail (-1) g⟫ < 0) :
    CellOK D tag h ((fun u => S.rail (-1) (ψ u)) '' Icc 0 1) (b4 '' Icc 0 1) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ s w supp gap
  refine Lean12C.pair749_complete_assembly (b3 := fun t => S.rail (-1) (ψ t)) (b4 := b4)
    (t3 := fun _ => S.rail 1 S.hi) hcoinc hgate hbody hband hedge_1d ?_ u hu v hv s w supp gap
  intro u' hu' s' w' supp' gap'
  have hioo := hψ_ioo u' hu'
  have hlo_le_hi : S.lo ≤ S.hi := hioo.1.le.trans hioo.2.le
  have hmem : ∀ᶠ g in 𝓝 (ψ u'), S.rail (-1) g ∈ D :=
    Filter.mem_of_superset (Ioo_mem_nhds hioo.1 hioo.2) fun g hg => hbot_mem g (Ioo_subset_Icc_self hg)
  have hbrk : Bracket D (S.rail (-1) (ψ u')) (S.rail 1 S.hi) := by
    simpa using S.strip_bracket_diff_rail (σ_p := -1) (σ_q := 1) (by norm_num) (by norm_num)
      (Ioo_subset_Icc_self hioo) ⟨hlo_le_hi, le_rfl⟩ hioo.2.ne hmem
      (by simpa using htop_mem _ hioo) (hdiff_neg _ hioo)
  exact passed_sound (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hbrk))))))) supp' gap'

/-! ## 第五部分：与 `CoverageLedger`（899 格）内核严格对齐的 39 条 `pair_id` 对应总表 -/

/-- A–H 审计来源组标签。 -/
inductive AuditGroup where
  | A | B | C | D | E | F | G | H
  deriving DecidableEq, Repr

/-- 见证资格域：`00/01` 块为 `frontSetK`，`11/12` 块严格限制 `bodySetPool`。 -/
inductive WitnessScope where
  | frontSetK
  | bodySetPool
  deriving DecidableEq, Repr

/-- 39 条非空未决/归约子域、角点与 `l = ∞` 格的精确接入分支分类。 -/
inductive EndpointBranch where
  | r12kSpokesSingleCorner      -- A/B/E/F: 单共圆角点 (6 格: #28, #334, #37, #112, #338, #460)
  | r12kSpokesNonLocalRayInf    -- F/G: 壳层切分圆弧×非局部射线 l=∞ (5 格: #366, #459, #503, #737, #804)
  | r12kSpokesLocalSeamInf      -- H: 局部圆弧射线接缝 l=∞ (7 格: #11, #75, #78, #131, #165, #604, #652)
  | stripSeamSameStripAndDual   -- H: 局部条带射线接缝 l=∞ (14 格: SameStrip + DualEndpoints/guard 基点)
  | stripEdgeOppositeRailWithDual    -- A/B: 1D 共享端点异轨边线含远双端点 (3 格: #49, #348, #378)
  | stripEdgeOppositeRailInteriorOnly -- A/C: 1D 共享端点异轨边线仅开内点 (4 格: #27, #90, #719, #749)
  deriving DecidableEq, Repr

/-- `CoverageLedger` 四区块的类型化组件对。 -/
inductive TypedPair where
  | b00 (a b : SiteL0)
  | b01 (a : SiteL0) (b : SiteP)
  | b11 (a b : SiteP)
  | b12 (a b : SiteP)
  deriving DecidableEq, Repr

/-- 由 `CoverageLedger` 四张规范列表精确计算任意 `TypedPair` 的 `PairClass`。 -/
def TypedPair.pairClass : TypedPair → PairClass
  | .b00 a b => classify00 a b
  | .b01 a b => classify01 a b
  | .b11 a b => classify11 a b
  | .b12 a b => classify12 a b

/-- 由 `CoverageLedger` 核验 `TypedPair` 所需见证域。 -/
def TypedPair.expectedScope : TypedPair → WitnessScope
  | .b00 _ _ | .b01 _ _ => .frontSetK
  | .b11 _ _ | .b12 _ _ => .bodySetPool

/-- 核验双端点是否均属 `pool`（`11`/`12` 块必须为 `true`）。 -/
def TypedPair.bothInPool : TypedPair → Bool
  | .b00 a b => a.inPool && b.inPool
  | .b01 a b => a.inPool && b.inPool
  | .b11 a b => a.inPool && b.inPool
  | .b12 a b => a.inPool && b.inPool

/-- 规范 1-based `pair_id` 到 `TypedPair` 的精确查找（对应 `coverage_ledger_full.csv` 1..899）：
    `1..276` 为 `pairs00`，`277..598` 为 `pairs01`，`599..703` 为 `pairs11`，`704..899` 为 `pairs12`。 -/
def ledgerLookup (pid : Nat) : Option TypedPair :=
  if pid == 0 then none
  else if pid ≤ 276 then
    (pairs00[pid - 1]?).map (fun p => .b00 p.1 p.2)
  else if pid ≤ 598 then
    (pairs01[pid - 277]?).map (fun p => .b01 p.1 p.2)
  else if pid ≤ 703 then
    (pairs11[pid - 599]?).map (fun p => .b11 p.1 p.2)
  else if pid ≤ 899 then
    (pairs12[pid - 704]?).map (fun p => .b12 p.1 p.2)
  else none

/-- 逐条审计台账记录结构（保留原 `pair_id`、组别、类型化对、分类、见证域与接入分支）。 -/
structure ReducedPairEntry where
  pairId : Nat
  group : AuditGroup
  pair : TypedPair
  pairClass : PairClass
  scope : WitnessScope
  branch : EndpointBranch
  selfReportedNone : Bool  -- 标记源 CSV 的 unresolved 列误标 NONE 但实际依赖归约的格（F 组 5 格）
  deriving DecidableEq, Repr

/-- **全部 39 条非空未决/归约子域、角点与 `l = ∞` 格的完整 `pair_id` 对应表**
    （经逐行审计 `A-H/result.csv` 全部 381 行检出，含 F 组 5 条隐藏 `r = 0` 归约格）。 -/
def reduced39 : List ReducedPairEntry :=
  [ -- Group A (4 cells, block 00, frontSet)
    ⟨27,  .A, .b00 .b0 .b1,       .nonAdjArcPair,   .frontSetK,   .stripEdgeOppositeRailInteriorOnly, false⟩,
    ⟨28,  .A, .b00 .b0 .t1,       .nonAdjArcPair,   .frontSetK,   .r12kSpokesSingleCorner,            false⟩,
    ⟨49,  .A, .b00 .t0 .t1,       .nonAdjArcPair,   .frontSetK,   .stripEdgeOppositeRailWithDual,     false⟩,
    ⟨90,  .A, .b00 .b1 .b2,       .nonAdjArcPair,   .frontSetK,   .stripEdgeOppositeRailInteriorOnly, false⟩,
    -- Group B (3 cells, block 01, frontSet)
    ⟨334, .B, .b01 .b1 .t_next,   .nonAdjArcPair,   .frontSetK,   .r12kSpokesSingleCorner,            false⟩,
    ⟨348, .B, .b01 .t1 .t_next,   .nonAdjArcPair,   .frontSetK,   .stripEdgeOppositeRailWithDual,     false⟩,
    ⟨378, .B, .b01 .b2 .b_next2,  .nonAdjArcPair,   .frontSetK,   .stripEdgeOppositeRailWithDual,     false⟩,
    -- Group C (2 cells, block 12, bodySet)
    ⟨719, .C, .b12 .t_next .t_next,   .nonAdjArcPair, .bodySetPool, .stripEdgeOppositeRailInteriorOnly, false⟩,
    ⟨749, .C, .b12 .b_next2 .b_next2, .nonAdjArcPair, .bodySetPool, .stripEdgeOppositeRailInteriorOnly, false⟩,
    -- Group E (2 cells, block 00, frontSet)
    ⟨37,  .E, .b00 .b0 .W0,       .arcNonLocalRay,  .frontSetK,   .r12kSpokesSingleCorner,            false⟩,
    ⟨112, .E, .b00 .t1 .B,        .arcNonLocalRay,  .frontSetK,   .r12kSpokesSingleCorner,            false⟩,
    -- Group F (5 cells, block 01, frontSet; NOTE: selfReportedNone = true in F/result.csv!)
    ⟨338, .F, .b01 .b1 .W,        .arcNonLocalRay,  .frontSetK,   .r12kSpokesSingleCorner,            true⟩,
    ⟨366, .F, .b01 .a1_L0 .W,     .arcNonLocalRay,  .frontSetK,   .r12kSpokesNonLocalRayInf,          true⟩,
    ⟨459, .F, .b01 .U .a_tail,    .arcNonLocalRay,  .frontSetK,   .r12kSpokesNonLocalRayInf,          true⟩,
    ⟨460, .F, .b01 .U .t_next,    .arcNonLocalRay,  .frontSetK,   .r12kSpokesSingleCorner,            true⟩,
    ⟨503, .F, .b01 .R0 .a_mid,    .arcNonLocalRay,  .frontSetK,   .r12kSpokesNonLocalRayInf,          true⟩,
    -- Group G (2 cells, block 12, bodySet)
    ⟨737, .G, .b12 .a_mid .W,     .arcNonLocalRay,  .bodySetPool, .r12kSpokesNonLocalRayInf,          false⟩,
    ⟨804, .G, .b12 .R .a_mid,     .arcNonLocalRay,  .bodySetPool, .r12kSpokesNonLocalRayInf,          false⟩,
    -- Group H (ALL 21 cells: 15 in block 00 frontSet + 6 in block 11 bodySet)
    ⟨11,  .H, .b00 .c .C,         .arcLocalRaySeam, .frontSetK,   .r12kSpokesLocalSeamInf,            false⟩,
    ⟨32,  .H, .b00 .b0 .Z,        .arcLocalRaySeam, .frontSetK,   .stripSeamSameStripAndDual,         false⟩,
    ⟨34,  .H, .b00 .b0 .B,        .arcLocalRaySeam, .frontSetK,   .stripSeamSameStripAndDual,         false⟩,
    ⟨54,  .H, .b00 .t0 .C,        .arcLocalRaySeam, .frontSetK,   .stripSeamSameStripAndDual,         false⟩,
    ⟨56,  .H, .b00 .t0 .T,        .arcLocalRaySeam, .frontSetK,   .stripSeamSameStripAndDual,         false⟩,
    ⟨75,  .H, .b00 .a0 .B,        .arcLocalRaySeam, .frontSetK,   .r12kSpokesLocalSeamInf,            false⟩,
    ⟨78,  .H, .b00 .a0 .W0,       .arcLocalRaySeam, .frontSetK,   .r12kSpokesLocalSeamInf,            false⟩,
    ⟨95,  .H, .b00 .b1 .T,        .arcLocalRaySeam, .frontSetK,   .stripSeamSameStripAndDual,         false⟩,
    ⟨96,  .H, .b00 .b1 .U,        .arcLocalRaySeam, .frontSetK,   .stripSeamSameStripAndDual,         false⟩,
    ⟨115, .H, .b00 .t1 .W0,       .arcLocalRaySeam, .frontSetK,   .stripSeamSameStripAndDual,         false⟩,
    ⟨116, .H, .b00 .t1 .P0,       .arcLocalRaySeam, .frontSetK,   .stripSeamSameStripAndDual,         false⟩,
    ⟨131, .H, .b00 .a1_L0 .U,     .arcLocalRaySeam, .frontSetK,   .r12kSpokesLocalSeamInf,            false⟩,
    ⟨149, .H, .b00 .b2 .P0,       .arcLocalRaySeam, .frontSetK,   .stripSeamSameStripAndDual,         false⟩,
    ⟨150, .H, .b00 .b2 .R0,       .arcLocalRaySeam, .frontSetK,   .stripSeamSameStripAndDual,         false⟩,
    ⟨165, .H, .b00 .a2_L0 .R0,    .arcLocalRaySeam, .frontSetK,   .r12kSpokesLocalSeamInf,            false⟩,
    ⟨604, .H, .b11 .a_tail .W,    .arcLocalRaySeam, .bodySetPool, .r12kSpokesLocalSeamInf,            false⟩,
    ⟨617, .H, .b11 .t_next .W,    .arcLocalRaySeam, .bodySetPool, .stripSeamSameStripAndDual,         false⟩,
    ⟨618, .H, .b11 .t_next .P,    .arcLocalRaySeam, .bodySetPool, .stripSeamSameStripAndDual,         false⟩,
    ⟨641, .H, .b11 .b_next2 .P,   .arcLocalRaySeam, .bodySetPool, .stripSeamSameStripAndDual,         false⟩,
    ⟨642, .H, .b11 .b_next2 .R,   .arcLocalRaySeam, .bodySetPool, .stripSeamSameStripAndDual,         false⟩,
    ⟨652, .H, .b11 .a_head .R,    .arcLocalRaySeam, .bodySetPool, .r12kSpokesLocalSeamInf,            false⟩ ]

/-- 单条记录与 `CoverageLedger` 的完整一致性谓词。 -/
def ReducedPairEntry.matchesLedger (e : ReducedPairEntry) : Bool :=
  (ledgerLookup e.pairId == some e.pair) &&
  (e.pair.pairClass == e.pairClass) &&
  (e.pair.expectedScope == e.scope)

theorem reduced39_length : reduced39.length = 39 := by decide

theorem reduced39_pairId_nodup : (reduced39.map (fun e => e.pairId)).Nodup := by decide

/-- **内核精确核验**：全部 39 条 `pair_id` 与 `CoverageLedger` 的 1-based 编号、类型化站点对、
    `PairClass` 及见证资格域 `frontSet`/`bodySet` **100% 精确一致**。 -/
theorem reduced39_exact_ledger_match :
    reduced39.all ReducedPairEntry.matchesLedger = true := by decide

/-- **内核核验 H 组 21 条穷尽全部 899 格局部接缝**：
    H 组的 21 条记录（7 条圆弧接缝 + 14 条条带接缝）精确等于 `CoverageLedger` 全部
    `PairClass.arcLocalRaySeam` 格（00 块 15 格 + 11 块 6 格 = 21 格，零遗漏）。 -/
theorem reduced39_h21_exhaustive :
    let hPairs := (reduced39.filter (fun e => e.group == .H)).map (fun e => e.pair)
    let allSeam00 := (pairs00.filter (fun p => classify00 p.1 p.2 == .arcLocalRaySeam)).map (fun p => TypedPair.b00 p.1 p.2)
    let allSeam11 := (pairs11.filter (fun p => classify11 p.1 p.2 == .arcLocalRaySeam)).map (fun p => TypedPair.b11 p.1 p.2)
    hPairs = allSeam00 ++ allSeam11 ∧
    hPairs.length = 21 ∧
    countClass .arcLocalRaySeam = 21 := by
  refine ⟨by decide, by decide, count_arcLocalRaySeam⟩

/-- **各组计数守恒核验**（`A=4, B=3, C=2, D=0, E=2, F=5, G=2, H=21`，总计 `39`）。 -/
theorem reduced39_group_counts :
    (reduced39.filter (fun e => e.group == .A)).length = 4 ∧
    (reduced39.filter (fun e => e.group == .B)).length = 3 ∧
    (reduced39.filter (fun e => e.group == .C)).length = 2 ∧
    (reduced39.filter (fun e => e.group == .D)).length = 0 ∧
    (reduced39.filter (fun e => e.group == .E)).length = 2 ∧
    (reduced39.filter (fun e => e.group == .F)).length = 5 ∧
    (reduced39.filter (fun e => e.group == .G)).length = 2 ∧
    (reduced39.filter (fun e => e.group == .H)).length = 21 := by decide

/-- **按接入分支计数守恒核验**：
    - `R12K Spokes` 分支合计 `6 + 5 + 7 = 18` 格；
    - H 组条带 `l = ∞`（`SameStrip` + `DualEndpoints`/`guard` 基点）合计 `14` 格；
    - A/B/C 组 1D 异轨边线合计 `3 (含远双端点) + 4 (仅内点) = 7` 格；
    - 总计 `18 + 14 + 7 = 39` 格。 -/
theorem reduced39_branch_counts :
    (reduced39.filter (fun e => e.branch == .r12kSpokesSingleCorner)).length = 6 ∧
    (reduced39.filter (fun e => e.branch == .r12kSpokesNonLocalRayInf)).length = 5 ∧
    (reduced39.filter (fun e => e.branch == .r12kSpokesLocalSeamInf)).length = 7 ∧
    (reduced39.filter (fun e => e.branch == .stripSeamSameStripAndDual)).length = 14 ∧
    (reduced39.filter (fun e => e.branch == .stripEdgeOppositeRailWithDual)).length = 3 ∧
    (reduced39.filter (fun e => e.branch == .stripEdgeOppositeRailInteriorOnly)).length = 4 := by
  decide

/-- **见证域与 `pool` 资格核验**：
    `frontSetK = 29` 格，`bodySetPool = 10` 格，且全部 10 条 `bodySetPool` 格双端均严格满足 `inPool = true`。 -/
theorem reduced39_scope_and_pool :
    (reduced39.filter (fun e => e.scope == .frontSetK)).length = 29 ∧
    (reduced39.filter (fun e => e.scope == .bodySetPool)).length = 10 ∧
    ((reduced39.filter (fun e => e.scope == .bodySetPool)).all (fun e => e.pair.bothInPool)) = true := by
  decide

/-- **隐藏归约审计核验**：精确锁定 F 组 5 条在 `F/result.csv` `unresolved_subdomain` 列误标为 `NONE`、
    但在 `closed_endpoints_audit` / `premises_required` 实际归约 `r = 0` 到 `tag`/`Spokes` 的格
    （`#338, #366, #459, #460, #503`）。 -/
theorem reduced39_hidden_f5_audit :
    ((reduced39.filter (fun e => e.selfReportedNone)).map (fun e => e.pairId)) =
      [338, 366, 459, 460, 503] := by decide

/-! ## 公理全量审计 (`#print axioms`) -/

#print axioms cellOK_of_subset
#print axioms cellOK_of_union_left
#print axioms cellOK_of_union_right
#print axioms cellOK_of_insert_right
#print axioms cellOK_of_insert_left
#print axioms cellOK_singleton_same
#print axioms cellOK_singleton_passed
#print axioms cellOK_singleton_gate
#print axioms cellOK_singleton_tag
#print axioms cellOK_singleton_four
#print axioms cellOK_of_support_false
#print axioms cellOK_of_guard_base_pair
#print axioms cellOK_of_guard_base_right
#print axioms cellOK_of_guard_base_left
#print axioms not_cellOK_of_bad_point
#print axioms not_four_and_not_bracket_on_empty_circle
#print axioms counterexample_reduction_not_proof_circle
#print axioms counterexample_reduction_not_proof_dual_endpoint
#print axioms barrier_of_r12k_spokes
#print axioms barrier_cross_of_r12k_spokes
#print axioms cellOK_sameCircleArc_of_r12k_spokes
#print axioms cellOK_circle_seam_of_nat_and_r12k_spokes
#print axioms cellOK_nonlocal_circle_ray_right_of_r12k_spokes
#print axioms cellOK_nonlocal_circle_ray_left_of_r12k_spokes
#print axioms cellOK_cocircular_curve_corner_of_r12k_spokes
#print axioms cellOK_cocircular_curve_uniform_cross_of_r12k_spokes
#print axioms cellOK_cocircular_ray_corner_right_of_r12k_spokes
#print axioms cellOK_cocircular_ray_corner_left_of_r12k_spokes
#print axioms r12k_template_discharges_circle_spokes_to_cellOK
#print axioms endpoint_trichotomy
#print axioms cellOK_strip_lower_seam_full
#print axioms cellOK_strip_upper_seam_full
#print axioms cellOK_strip_upper_seam_of_guardSegs
#print axioms cellOK_strip_seam_from_closed_strip
#print axioms cellOK_repeated_strip_seam_iterate
#print axioms cellOK_bot_bot_1d_strip_edge
#print axioms cellOK_top_top_1d_strip_edge
#print axioms cellOK_pair719_from_strip3
#print axioms cellOK_pair749_from_strip3
#print axioms reduced39_length
#print axioms reduced39_pairId_nodup
#print axioms reduced39_exact_ledger_match
#print axioms reduced39_h21_exhaustive
#print axioms reduced39_group_counts
#print axioms reduced39_branch_counts
#print axioms reduced39_scope_and_pool
#print axioms reduced39_hidden_f5_audit

end
end Lean13G
end DT
