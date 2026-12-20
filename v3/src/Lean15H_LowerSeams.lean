import Lean14B_CircleSeams
import Lean13KAssembly
import MeshBridge

/-!
# Lean15H: 下界接缝总装 —— 接通 `Lean14B` 同圆七类、`EndpointCellOKBridge`、`R12K` 与 `MeshBridge`

本模块严格位于独立命名空间 `DT.Lean15H`，单进程 `-j1 -DautoImplicit=false` 编译，
零 `sorry`、零 `admit`、零 `native_decide`、零自定义公理、零未证假设目标。

核心成果：
1. **消除 `R : DelaunayRealization` 并产出同一个 `T'`**（通过 `MeshBridge.realize_samples` +
   `R12K.RealConfigJointData.joint_real_config_from_template`），同时自动给出：
   - 全族 `idx : RealConfigIdx`（`.center`, `.right j`, `.left j`）的 `Spokes T'`；
   - 纯几何 `tag`：`Lean13K.rightTag D` / `Lean13K.leftTag D`，以及 `rightTag_fan_of_spokes`、
     `leftTag_fan_of_spokes`（`tag → Barrier T'`）、`keep` 不变性与双臂 `mirrorX` 转移。
2. **优先处理奇偶翻转（右臂 + 左臂 2×2 完整表）**：
   - 继承 `Lean14B` 右臂（`a = 1, b = (-1)^j`）：偶层保序递增 `(0,1) ↦ (l,r)`，奇层反序递减 `(0,1) ↦ (r,l)`；
   - 补齐左臂镜像（`a = -1, b = (-1)^j`）：偶层反序递减 `(0,1) ↦ (r,l)`（单次翻转），
     奇层保序递增 `(0,1) ↦ (l,r)`（双重翻转恢复！）；
   - 补齐左臂中央圆弧 `leftCentralArc`（严格递增 `π/2 → r = π/2 + 2X`）与 7 个基点的镜像恒等。
3. **直接对接 `Lean14B` 同圆七类**（`#11, #75, #78, #131, #165, #604, #652`）：
   - 既直接调用 `Lean14B.pair11_c_C_cellOK` 至 `pair652_a3L1_R1_cellOK`（`tag := Barrier T'`, `htag := id`），
     又给出更强的 `tag := rightTag D` 版本（直接适配 `mkRightWindow`）及左臂镜像 `tag := leftTag D` 版本，
     并证明 `tag` 单调性 `CellOK rightTag → CellOK (Barrier T')` 以及 `#131 ∪ #604` 的全域覆盖。
4. **对接 `EndpointCellOKBridge`（`Lean13G.reduced39`）**：
   - 对全部 **18 条圆弧/共圆角点格**（H 组 7 条接缝 + F/G 组 5 条 `l = ∞` 非局部射线 + A/B/E/F 组 6 条单角点），
     在同一 `T'`、`Spokes`、`rightTag D` / `leftTag D` / `Barrier T'` 下给出 `CellOK` 接入定理；
   - 对 **14 条条带接缝** 与 **7 条 1D 异轨边线**，在同一 `tag := rightTag D` 下给出显式条件接入定理
     （**绝不**把外部 `hnat`/`StripData`/`hfar`/`hdual`/`h2d_open`/`hgate` 误称为无条件已证）。
5. **内核 `decide` 核验台账**（`18 + 14 + 7 = 39`，奇偶分类，10 条 `bodySetPool` 且双端 `inPool = true`）。
-/

open Set Filter Topology Real
open scoped RealInnerProductSpace Classical

namespace DT
namespace Lean15H
noncomputable section

open DT.CoverageLedger
open DT.Lean13G
open DT.Lean13K
open DT.Lean14B

/-! ## 第一部分：`tag` 单调性、纯几何 `rightTag`/`leftTag` 到 `CellOK` 与 `Barrier T'` -/

/-- `CellOK` 关于 `tag` 谓词的单调性：若 `tag₁ ≤ tag₂`，则 `CellOK K_set tag₁ h A B → CellOK K_set tag₂ h A B`。 -/
theorem cellOK_of_tag_mono {K_set : Set P} {tag₁ tag₂ : P → P → Prop} {h : P → ℝ}
    {A B : Set P} (hsub : ∀ x y, tag₁ x y → tag₂ x y)
    (hc : CellOK K_set tag₁ h A B) : CellOK K_set tag₂ h A B :=
  fun p hp q hq s v supp gap => hsub p q (hc p hp q hq s v supp gap)

/-- `Passed` 关于 `tag` 谓词的单调性。 -/
theorem passed_of_tag_mono {K_set : Set P} {tag₁ tag₂ : P → P → Prop} {h : P → ℝ}
    {p q : P} (hsub : ∀ x y, tag₁ x y → tag₂ x y)
    (hp : Passed K_set tag₁ h p q) : Passed K_set tag₂ h p q := by
  rcases hp with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact Or.inl h1
  · exact Or.inr (Or.inl (hsub p q h2))
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h8))))))

/-- 在给定 `Spokes` 下，任何满足 `rightTag D` 的 `CellOK` 均自动升级为 `CellOK`（`tag := Barrier T'`）。 -/
theorem cellOK_barrier_of_rightTag (D : RealConfigJointData) {K_set : Set P} {T' : ℕ → Mesh}
    {h : P → ℝ} {A B : Set P}
    (hspokes : ∀ idx : RealConfigIdx, Spokes T' (D.F idx) (D.l idx) (D.r idx) (D.apex idx))
    (hc : CellOK K_set (rightTag D) h A B) : CellOK K_set (Barrier T') h A B :=
  cellOK_of_tag_mono (rightTag_fan_of_spokes D hspokes) hc

/-- 在给定 `Spokes` 下，任何满足 `leftTag D` 的 `CellOK` 均自动升级为 `CellOK`（`tag := Barrier T'`）。 -/
theorem cellOK_barrier_of_leftTag (D : RealConfigJointData) {K_set : Set P} {T' : ℕ → Mesh}
    {h : P → ℝ} {A B : Set P}
    (hspokes : ∀ idx : RealConfigIdx, Spokes T' (D.F idx) (D.l idx) (D.r idx) (D.apex idx))
    (hc : CellOK K_set (leftTag D) h A B) : CellOK K_set (Barrier T') h A B :=
  cellOK_of_tag_mono (leftTag_fan_of_spokes D hspokes) hc

/-- 右臂有效图卡索引谓词（中央圆或右臂任意层 `j`）。 -/
def IsRightIdx : RealConfigIdx → Prop
  | .center => True
  | .right _ => True
  | .left _ => False

/-- 左臂有效图卡索引谓词（中央圆或左臂任意层 `j`）。 -/
def IsLeftIdx : RealConfigIdx → Prop
  | .center => True
  | .right _ => False
  | .left _ => True

theorem circleArcTag_implies_rightTag (D : RealConfigJointData) {idx : RealConfigIdx}
    (hidx : IsRightIdx idx) {p q : P} (ht : circleArcTag D idx p q) :
    rightTag D p q := by
  cases idx with
  | center => exact Or.inl ht
  | right j => exact Or.inr (Or.inr (Or.inl ⟨j, ht⟩))
  | left _ => exact hidx.elim

theorem circleArcTag_implies_leftTag (D : RealConfigJointData) {idx : RealConfigIdx}
    (hidx : IsLeftIdx idx) {p q : P} (ht : circleArcTag D idx p q) :
    leftTag D p q := by
  cases idx with
  | center => exact Or.inl ht
  | right _ => exact hidx.elim
  | left j => exact Or.inr (Or.inr (Or.inl ⟨j, ht⟩))

theorem circleCrossTag_right_implies_rightTag (D : RealConfigJointData) (j : ℕ) {p q : P}
    (ht : circleCrossTag D (.right j) p q) : rightTag D p q :=
  Or.inr (Or.inr (Or.inr ⟨j, ht⟩))

theorem circleCrossTag_center_implies_rightTag (D : RealConfigJointData) {p q : P}
    (ht : circleCrossTag D .center p q) (hnot : p ∉ rightPool D ∨ q ∉ rightPool D) :
    rightTag D p q :=
  Or.inr (Or.inl ⟨ht, hnot⟩)

theorem circleCrossTag_left_implies_leftTag (D : RealConfigJointData) (j : ℕ) {p q : P}
    (ht : circleCrossTag D (.left j) p q) : leftTag D p q :=
  Or.inr (Or.inr (Or.inr ⟨j, ht⟩))

theorem circleCrossTag_center_implies_leftTag (D : RealConfigJointData) {p q : P}
    (ht : circleCrossTag D .center p q) (hnot : p ∉ leftPool D ∨ q ∉ leftPool D) :
    leftTag D p q :=
  Or.inr (Or.inl ⟨ht, hnot⟩)

/-- 纯几何通用接缝桥接（右臂 `rightTag D`）：无须预设 `Spokes` 即可导出 `rightTag D` 与
    `CellOK K_set (rightTag D) h`；一旦接入同一个 `T'` 的 `Spokes`，即自动升级为 `Barrier T'`。 -/
theorem seam_of_circleArcTag_right (D : RealConfigJointData)
    {K_set : Set P} {h : P → ℝ} {idx : RealConfigIdx} (hidx : IsRightIdx idx)
    {γ : ℝ → P} {θ : ℝ → ℝ} {dom : Set ℝ} {t_seam : ℝ} {base : P} {θ_base : ℝ}
    (hγ_eq : ∀ t ∈ dom, γ t = (D.F idx).atAngle (θ t))
    (hθ_mem : ∀ t ∈ dom, θ t ∈ Icc (D.l idx) (D.r idx))
    (hbase_eq : base = (D.F idx).atAngle θ_base)
    (hθb_mem : θ_base ∈ Icc (D.l idx) (D.r idx))
    (hseam_pt : t_seam ∈ dom → γ t_seam = base)
    (hne_angle : ∀ t ∈ dom, t ≠ t_seam → θ t ≠ θ_base) :
    (∀ t ∈ dom, t ≠ t_seam → rightTag D (γ t) base) ∧
    CellOK K_set (rightTag D) h (γ '' dom) {base} := by
  have hrt : ∀ t ∈ dom, t ≠ t_seam → rightTag D (γ t) base := fun t ht hne =>
    circleArcTag_implies_rightTag D hidx
      ⟨θ t, θ_base, hθ_mem t ht, hθb_mem, hne_angle t ht hne, hγ_eq t ht, hbase_eq⟩
  have hcell : CellOK K_set (rightTag D) h (γ '' dom) {base} := by
    rintro p ⟨t, ht, rfl⟩ q hq s v _ gap
    rw [mem_singleton_iff] at hq; subst hq
    by_cases hteq : t = t_seam
    · subst hteq; rw [hseam_pt ht] at gap; simp at gap
    · exact hrt t ht hteq
  exact ⟨hrt, hcell⟩

/-- 纯几何通用接缝桥接（左臂 `leftTag D`）。 -/
theorem seam_of_circleArcTag_left (D : RealConfigJointData)
    {K_set : Set P} {h : P → ℝ} {idx : RealConfigIdx} (hidx : IsLeftIdx idx)
    {γ : ℝ → P} {θ : ℝ → ℝ} {dom : Set ℝ} {t_seam : ℝ} {base : P} {θ_base : ℝ}
    (hγ_eq : ∀ t ∈ dom, γ t = (D.F idx).atAngle (θ t))
    (hθ_mem : ∀ t ∈ dom, θ t ∈ Icc (D.l idx) (D.r idx))
    (hbase_eq : base = (D.F idx).atAngle θ_base)
    (hθb_mem : θ_base ∈ Icc (D.l idx) (D.r idx))
    (hseam_pt : t_seam ∈ dom → γ t_seam = base)
    (hne_angle : ∀ t ∈ dom, t ≠ t_seam → θ t ≠ θ_base) :
    (∀ t ∈ dom, t ≠ t_seam → leftTag D (γ t) base) ∧
    CellOK K_set (leftTag D) h (γ '' dom) {base} := by
  have hlt : ∀ t ∈ dom, t ≠ t_seam → leftTag D (γ t) base := fun t ht hne =>
    circleArcTag_implies_leftTag D hidx
      ⟨θ t, θ_base, hθ_mem t ht, hθb_mem, hne_angle t ht hne, hγ_eq t ht, hbase_eq⟩
  have hcell : CellOK K_set (leftTag D) h (γ '' dom) {base} := by
    rintro p ⟨t, ht, rfl⟩ q hq s v _ gap
    rw [mem_singleton_iff] at hq; subst hq
    by_cases hteq : t = t_seam
    · subst hteq; rw [hseam_pt ht] at gap; simp at gap
    · exact hlt t ht hteq
  exact ⟨hlt, hcell⟩

/-- 任意同圆弧子集对直接满足 `CellOK K_set (rightTag D) h`。 -/
theorem cellOK_sameCircleArc_rightTag (D : RealConfigJointData)
    {K_set : Set P} {h : P → ℝ} {idx : RealConfigIdx} (hidx : IsRightIdx idx)
    {A B : Set P}
    (hA : A ⊆ (D.F idx).atAngle '' Icc (D.l idx) (D.r idx))
    (hB : B ⊆ (D.F idx).atAngle '' Icc (D.l idx) (D.r idx)) :
    CellOK K_set (rightTag D) h A B := by
  intro p hp q hq s v _ gap
  by_cases hpq : p = q
  · subst hpq; simp at gap
  · obtain ⟨a, ha, rfl⟩ := hA hp
    obtain ⟨c, hc, rfl⟩ := hB hq
    have hac : a ≠ c := fun e => hpq (congrArg (D.F idx).atAngle e)
    exact circleArcTag_implies_rightTag D hidx ⟨a, c, ha, hc, hac, rfl, rfl⟩

/-- 任意同圆弧子集对直接满足 `CellOK K_set (leftTag D) h`。 -/
theorem cellOK_sameCircleArc_leftTag (D : RealConfigJointData)
    {K_set : Set P} {h : P → ℝ} {idx : RealConfigIdx} (hidx : IsLeftIdx idx)
    {A B : Set P}
    (hA : A ⊆ (D.F idx).atAngle '' Icc (D.l idx) (D.r idx))
    (hB : B ⊆ (D.F idx).atAngle '' Icc (D.l idx) (D.r idx)) :
    CellOK K_set (leftTag D) h A B := by
  intro p hp q hq s v _ gap
  by_cases hpq : p = q
  · subst hpq; simp at gap
  · obtain ⟨a, ha, rfl⟩ := hA hp
    obtain ⟨c, hc, rfl⟩ := hB hq
    have hac : a ≠ c := fun e => hpq (congrArg (D.F idx).atAngle e)
    exact circleArcTag_implies_leftTag D hidx ⟨a, c, ha, hc, hac, rfl, rfl⟩

/-! ## 第二部分：奇偶翻转优先处理 —— 左臂镜像与双臂 2×2 统一奇偶定理 -/

/-- 左臂第 `j` 层换向圆弧 `mirrorX (a_j)` 的真实点位。 -/
def leftSwitchArc (D : RealConfigJointData) (j : ℕ) (t : ℝ) : P :=
  mirrorX (switchArc D j t)

/-- 左臂第 `j` 层换向圆弧在 `D.F (.left j)` 图卡上的真实角参数（双重翻转：`even` 递减、`odd` 递增）。 -/
def leftSwitchArcAngle (D : RealConfigJointData) (j : ℕ) (t : ℝ) : ℝ :=
  if Even j then Real.pi - switch0Angle D t else switch0Angle D t + Real.pi

/-- 左臂中央圆弧 `mirrorX (c)` 的真实角参数（严格递增：`π/2 → π/2 + 2X = r`）。 -/
def leftCentralArcAngle (D : RealConfigJointData) (t : ℝ) : ℝ :=
  Real.pi / 2 + 2 * D.X * t

/-- 左臂中央圆弧的真实点位。 -/
def leftCentralArc (D : RealConfigJointData) (t : ℝ) : P :=
  mirrorX (centralArc D t)

/-- 左臂偶层图卡参数（相对右臂偶层发生单次翻转：`l = π - r₀`, `r = π - l₀`, `apex = 3π - apex₀`）。 -/
theorem left_arc_params_even (D : RealConfigJointData) {j : ℕ} (hj : Even j) :
    D.l (.left j) = Real.pi - D.r₀ ∧
    D.r (.left j) = Real.pi - D.l₀ ∧
    D.apex (.left j) = 3 * Real.pi - D.apex₀ := by
  have hneg : (-1 : ℝ) ≠ 1 := by norm_num
  have hr := right_arc_params_even D hj
  dsimp [RealConfigJointData.l, RealConfigJointData.r, RealConfigJointData.apex,
    realArcL, realArcR, realArcApex] at hr ⊢
  rw [hr.1, hr.2.1, hr.2.2]
  simp [Similar.mapArcL, Similar.mapArcR, Similar.mapArcApex, Similar.mirrorX, hneg]

/-- 左臂奇层图卡参数（双重翻转：`l = l₀ + π`, `r = r₀ + π`, `apex = apex₀ + π`）。 -/
theorem left_arc_params_odd (D : RealConfigJointData) {j : ℕ} (hj : Odd j) :
    D.l (.left j) = D.l₀ + Real.pi ∧
    D.r (.left j) = D.r₀ + Real.pi ∧
    D.apex (.left j) = D.apex₀ + Real.pi := by
  have hneg : (-1 : ℝ) ≠ 1 := by norm_num
  have hr := right_arc_params_odd D hj
  dsimp [RealConfigJointData.l, RealConfigJointData.r, RealConfigJointData.apex,
    realArcL, realArcR, realArcApex] at hr ⊢
  rw [hr.1, hr.2.1, hr.2.2]
  simp only [Similar.mapArcL, Similar.mapArcR, Similar.mapArcApex, Similar.mirrorX, hneg,
    ↓reduceIte]
  exact ⟨by ring, by ring, by ring⟩

private lemma mirrorX_atAngle_right_eq_left (D : RealConfigJointData) (j : ℕ) (θ : ℝ) :
    mirrorX ((D.F (.right j)).atAngle θ) = (D.F (.left j)).atAngle (Real.pi - θ) := by
  have hneg : (-1 : ℝ) ≠ 1 := by norm_num
  change mirrorX ((D.F (.right j)).atAngle θ) =
    (Similar.mirrorX.mapCircle (D.F (.right j))).atAngle (Real.pi - θ)
  dsimp only [Similar.mapCircle]
  rw [similar_mirrorX_f]
  congr 2
  simp [Similar.angleShift, Similar.mirrorX, hneg]

/-- 左臂偶数层：`leftSwitchArc D j t = (D.F (.left j)).atAngle (π - switch0Angle D t)`（反序递减）。 -/
theorem leftSwitchArc_eq_atAngle_even (D : RealConfigJointData) {j : ℕ} (hj : Even j) (t : ℝ) :
    leftSwitchArc D j t = (D.F (.left j)).atAngle (Real.pi - switch0Angle D t) := by
  unfold leftSwitchArc
  rw [switchArc_eq_atAngle_even D hj t, mirrorX_atAngle_right_eq_left]

/-- 左臂奇数层：`leftSwitchArc D j t = (D.F (.left j)).atAngle (switch0Angle D t + π)`（保序递增）。 -/
theorem leftSwitchArc_eq_atAngle_odd (D : RealConfigJointData) {j : ℕ} (hj : Odd j) (t : ℝ) :
    leftSwitchArc D j t = (D.F (.left j)).atAngle (switch0Angle D t + Real.pi) := by
  unfold leftSwitchArc
  rw [switchArc_eq_atAngle_odd D hj t, mirrorX_atAngle_right_eq_left]
  congr 1; ring

/-- 左臂统一公式：对任意 `j : ℕ` 与 `t : ℝ`，`leftSwitchArc D j t = (D.F (.left j)).atAngle (leftSwitchArcAngle D j t)`。 -/
theorem leftSwitchArc_eq_atAngle (D : RealConfigJointData) (j : ℕ) (t : ℝ) :
    leftSwitchArc D j t = (D.F (.left j)).atAngle (leftSwitchArcAngle D j t) := by
  by_cases hj : Even j
  · simp [leftSwitchArcAngle, hj, leftSwitchArc_eq_atAngle_even D hj]
  · simp [leftSwitchArcAngle, hj, leftSwitchArc_eq_atAngle_odd D (Nat.not_even_iff_odd.mp hj)]

/-- 左臂偶层角参数严格递减（相对右臂偶层单次翻转）。 -/
theorem leftSwitchArcAngle_strictAnti_even (D : RealConfigJointData) {j : ℕ} (hj : Even j)
    {s t : ℝ} (hst : s < t) :
    leftSwitchArcAngle D j t < leftSwitchArcAngle D j s := by
  simp only [leftSwitchArcAngle, hj, ↓reduceIte, switch0Angle]
  nlinarith [D.hlr₀]

/-- 左臂奇层角参数严格递增（双重翻转恢复保序）。 -/
theorem leftSwitchArcAngle_strictMono_odd (D : RealConfigJointData) {j : ℕ} (hj : Odd j)
    {s t : ℝ} (hst : s < t) :
    leftSwitchArcAngle D j s < leftSwitchArcAngle D j t := by
  have hne : ¬ Even j := Nat.not_even_iff_odd.mpr hj
  simp only [leftSwitchArcAngle, hne, ↓reduceIte, switch0Angle]
  nlinarith [D.hlr₀]

theorem leftSwitchArcAngle_injective (D : RealConfigJointData) (j : ℕ) :
    Function.Injective (leftSwitchArcAngle D j) := by
  intro s t hst
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · by_cases hj : Even j
    · exact (leftSwitchArcAngle_strictAnti_even D hj hlt).ne' hst
    · exact (leftSwitchArcAngle_strictMono_odd D (Nat.not_even_iff_odd.mp hj) hlt).ne hst
  · by_cases hj : Even j
    · exact (leftSwitchArcAngle_strictAnti_even D hj hgt).ne hst
    · exact (leftSwitchArcAngle_strictMono_odd D (Nat.not_even_iff_odd.mp hj) hgt).ne' hst

theorem leftSwitchArcAngle_mem_Icc (D : RealConfigJointData) (j : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    leftSwitchArcAngle D j t ∈ Icc (D.l (.left j)) (D.r (.left j)) := by
  have h0 : D.l₀ ≤ switch0Angle D t ∧ switch0Angle D t ≤ D.r₀ := by
    unfold switch0Angle
    constructor <;> nlinarith [D.hlr₀, ht.1, ht.2]
  by_cases hj : Even j
  · obtain ⟨hl, hr, _⟩ := left_arc_params_even D hj
    rw [hl, hr]
    simp only [leftSwitchArcAngle, hj, ↓reduceIte, mem_Icc]
    exact ⟨by linarith [h0.2], by linarith [h0.1]⟩
  · have hodd : Odd j := Nat.not_even_iff_odd.mp hj
    obtain ⟨hl, hr, _⟩ := left_arc_params_odd D hodd
    rw [hl, hr]
    simp only [leftSwitchArcAngle, hj, ↓reduceIte, mem_Icc]
    exact ⟨by linarith [h0.1], by linarith [h0.2]⟩

theorem leftSwitchArcAngle_zero_even (D : RealConfigJointData) {j : ℕ} (hj : Even j) :
    leftSwitchArcAngle D j 0 = D.r (.left j) := by
  rw [(left_arc_params_even D hj).2.1]
  simp [leftSwitchArcAngle, hj, switch0Angle]

theorem leftSwitchArcAngle_one_even (D : RealConfigJointData) {j : ℕ} (hj : Even j) :
    leftSwitchArcAngle D j 1 = D.l (.left j) := by
  rw [(left_arc_params_even D hj).1]
  simp [leftSwitchArcAngle, hj, switch0Angle]

theorem leftSwitchArcAngle_zero_odd (D : RealConfigJointData) {j : ℕ} (hj : Odd j) :
    leftSwitchArcAngle D j 0 = D.l (.left j) := by
  have hne : ¬ Even j := Nat.not_even_iff_odd.mpr hj
  rw [(left_arc_params_odd D hj).1]
  simp [leftSwitchArcAngle, hne, switch0Angle]

theorem leftSwitchArcAngle_one_odd (D : RealConfigJointData) {j : ℕ} (hj : Odd j) :
    leftSwitchArcAngle D j 1 = D.r (.left j) := by
  have hne : ¬ Even j := Nat.not_even_iff_odd.mpr hj
  rw [(left_arc_params_odd D hj).2.1]
  simp [leftSwitchArcAngle, hne, switch0Angle]

/-- 左臂偶层两端单次翻转核验：`(0, 1) ↦ (r, l)` 且互异。 -/
theorem left_even_switch_endpoints_flipped (D : RealConfigJointData) {j : ℕ} (hj : Even j) :
    leftSwitchArc D j 0 = (D.F (.left j)).atAngle (D.r (.left j)) ∧
    leftSwitchArc D j 1 = (D.F (.left j)).atAngle (D.l (.left j)) ∧
    leftSwitchArc D j 0 ≠ (D.F (.left j)).atAngle (D.l (.left j)) ∧
    leftSwitchArc D j 1 ≠ (D.F (.left j)).atAngle (D.r (.left j)) := by
  have hord := realArc_order D.g D.hX_pos D.hX_width D.hlr₀ D.hrd₀ D.hdl₀ (.left j)
  have h0 : leftSwitchArc D j 0 = (D.F (.left j)).atAngle (D.r (.left j)) := by
    rw [leftSwitchArc_eq_atAngle, leftSwitchArcAngle_zero_even D hj]
  have h1 : leftSwitchArc D j 1 = (D.F (.left j)).atAngle (D.l (.left j)) := by
    rw [leftSwitchArc_eq_atAngle, leftSwitchArcAngle_one_even D hj]
  have hne : (D.F (.left j)).atAngle (D.l (.left j)) ≠ (D.F (.left j)).atAngle (D.r (.left j)) :=
    (D.F (.left j)).atAngle_ne_of_lt hord.1 (hord.2.1.trans hord.2.2)
  exact ⟨h0, h1, by rw [h0]; exact hne.symm, by rw [h1]; exact hne⟩

/-- 左臂奇层两端双重翻转恢复核验：`(0, 1) ↦ (l, r)` 且互异。 -/
theorem left_odd_switch_endpoints_restored (D : RealConfigJointData) {j : ℕ} (hj : Odd j) :
    leftSwitchArc D j 0 = (D.F (.left j)).atAngle (D.l (.left j)) ∧
    leftSwitchArc D j 1 = (D.F (.left j)).atAngle (D.r (.left j)) ∧
    leftSwitchArc D j 0 ≠ (D.F (.left j)).atAngle (D.r (.left j)) ∧
    leftSwitchArc D j 1 ≠ (D.F (.left j)).atAngle (D.l (.left j)) := by
  have hord := realArc_order D.g D.hX_pos D.hX_width D.hlr₀ D.hrd₀ D.hdl₀ (.left j)
  have h0 : leftSwitchArc D j 0 = (D.F (.left j)).atAngle (D.l (.left j)) := by
    rw [leftSwitchArc_eq_atAngle, leftSwitchArcAngle_zero_odd D hj]
  have h1 : leftSwitchArc D j 1 = (D.F (.left j)).atAngle (D.r (.left j)) := by
    rw [leftSwitchArc_eq_atAngle, leftSwitchArcAngle_one_odd D hj]
  have hne : (D.F (.left j)).atAngle (D.l (.left j)) ≠ (D.F (.left j)).atAngle (D.r (.left j)) :=
    (D.F (.left j)).atAngle_ne_of_lt hord.1 (hord.2.1.trans hord.2.2)
  exact ⟨h0, h1, by rw [h0]; exact hne, by rw [h1]; exact hne.symm⟩

/-- **双臂 2×2 奇偶翻转总表定理**：
    对任意 `isLeft : Bool` 与层号 `j : ℕ`，记 `flipped := xor isLeft (decide (Odd j))`：
    - `flipped = false`（右偶 / 左奇）：角参数严格递增，`(0, 1) ↦ (l, r)`；
    - `flipped = true` （右奇 / 左偶）：角参数严格递减，`(0, 1) ↦ (r, l)`。 -/
theorem switch_parity_2x2_table (D : RealConfigJointData) (isLeft : Bool) (j : ℕ) :
    let idx := if isLeft then RealConfigIdx.left j else RealConfigIdx.right j
    let arc := if isLeft then leftSwitchArc D j else switchArc D j
    let ang := if isLeft then leftSwitchArcAngle D j else switchArcAngle D j
    let flipped := xor isLeft (decide (Odd j))
    (∀ t : ℝ, arc t = (D.F idx).atAngle (ang t)) ∧
    Function.Injective ang ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ang t ∈ Icc (D.l idx) (D.r idx)) ∧
    (if flipped then
      (∀ s t, s < t → ang t < ang s) ∧
      arc 0 = (D.F idx).atAngle (D.r idx) ∧
      arc 1 = (D.F idx).atAngle (D.l idx)
    else
      (∀ s t, s < t → ang s < ang t) ∧
      arc 0 = (D.F idx).atAngle (D.l idx) ∧
      arc 1 = (D.F idx).atAngle (D.r idx)) := by
  intro idx arc ang flipped
  cases isLeft with
  | false =>
    by_cases hj : Even j
    · have hno : ¬ Odd j := Nat.not_odd_iff_even.mpr hj
      simp only [idx, arc, ang, flipped, Bool.false_eq_true, ↓reduceIte, hno, decide_false,
        Bool.xor_false]
      exact ⟨switchArc_eq_atAngle D j, switchArcAngle_injective D j,
        fun _ ht => switchArcAngle_mem_Icc D j ht,
        fun _ _ hst => switchArcAngle_strictMono_even D hj hst,
        (even_switch_endpoints D hj).1, (even_switch_endpoints D hj).2.1⟩
    · have hodd : Odd j := Nat.not_even_iff_odd.mp hj
      simp only [idx, arc, ang, flipped, Bool.false_eq_true, ↓reduceIte, hodd, decide_true,
        Bool.xor_true, Bool.not_false]
      exact ⟨switchArc_eq_atAngle D j, switchArcAngle_injective D j,
        fun _ ht => switchArcAngle_mem_Icc D j ht,
        fun _ _ hst => switchArcAngle_strictAnti_odd D hodd hst,
        (odd_switch_endpoints_flipped D hodd).1, (odd_switch_endpoints_flipped D hodd).2.1⟩
  | true =>
    by_cases hj : Even j
    · have hno : ¬ Odd j := Nat.not_odd_iff_even.mpr hj
      simp only [idx, arc, ang, flipped, ↓reduceIte, hno, decide_false, Bool.xor_false]
      exact ⟨leftSwitchArc_eq_atAngle D j, leftSwitchArcAngle_injective D j,
        fun _ ht => leftSwitchArcAngle_mem_Icc D j ht,
        fun _ _ hst => leftSwitchArcAngle_strictAnti_even D hj hst,
        (left_even_switch_endpoints_flipped D hj).1, (left_even_switch_endpoints_flipped D hj).2.1⟩
    · have hodd : Odd j := Nat.not_even_iff_odd.mp hj
      simp only [idx, arc, ang, flipped, ↓reduceIte, hodd, decide_true, Bool.xor_true,
        Bool.not_true, Bool.false_eq_true]
      exact ⟨leftSwitchArc_eq_atAngle D j, leftSwitchArcAngle_injective D j,
        fun _ ht => leftSwitchArcAngle_mem_Icc D j ht,
        fun _ _ hst => leftSwitchArcAngle_strictMono_odd D hodd hst,
        (left_odd_switch_endpoints_restored D hodd).1, (left_odd_switch_endpoints_restored D hodd).2.1⟩

/-- 左臂中央圆弧角参数与两端核验：`t = 0 ↦ π/2`, `t = 1 ↦ π/2 + 2X = r`（严格递增，与右臂反向）。 -/
theorem leftCentralArc_eq_atAngle (D : RealConfigJointData) (t : ℝ) :
    leftCentralArc D t = (D.F .center).atAngle (leftCentralArcAngle D t) := by
  unfold leftCentralArc leftCentralArcAngle
  change mirrorX (D.F_c.atAngle (Real.pi / 2 - 2 * D.X * t)) =
    D.F_c.atAngle (Real.pi / 2 + 2 * D.X * t)
  apply PiLp.ext; intro i; fin_cases i
  · change -(D.F_c.atAngle (Real.pi / 2 - 2 * D.X * t) 0) =
      D.F_c.atAngle (Real.pi / 2 + 2 * D.X * t) 0
    rw [D.F_c.x, D.F_c.x, D.hc_center, D.hc_r]
    simp only [PiLp.zero_apply, zero_add, one_mul, Real.cos_pi_div_two_sub, Real.cos_add,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  · change D.F_c.atAngle (Real.pi / 2 - 2 * D.X * t) 1 =
      D.F_c.atAngle (Real.pi / 2 + 2 * D.X * t) 1
    rw [D.F_c.y, D.F_c.y, D.hc_center, D.hc_r]
    simp only [PiLp.zero_apply, zero_add, one_mul, Real.sin_pi_div_two_sub, Real.sin_add,
      Real.sin_pi_div_two, Real.cos_pi_div_two]
    ring

theorem leftCentralArcAngle_strictMono (D : RealConfigJointData) {s t : ℝ} (hst : s < t) :
    leftCentralArcAngle D s < leftCentralArcAngle D t := by
  unfold leftCentralArcAngle; nlinarith [D.hX_pos]

theorem leftCentralArcAngle_mem_Icc (D : RealConfigJointData) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    leftCentralArcAngle D t ∈ Icc (D.l .center) (D.r .center) := by
  change Real.pi / 2 + 2 * D.X * t ∈ Icc (Real.pi / 2 - 2 * D.X) (Real.pi / 2 + 2 * D.X)
  constructor <;> nlinarith [D.hX_pos, ht.1, ht.2]

/-! ## 第三部分：对接 `Lean14B` 同圆七类到 `rightTag D` / `leftTag D` / `Barrier T'` -/

/-- 右臂通用第 `j` 层换向圆弧基点接缝定理（同时覆盖偶/奇与任意子域 `dom ⊆ [0, 1]`，直接产出 `rightTag D`）。 -/
theorem switchArc_seam_rightTag (D : RealConfigJointData)
    {K_set : Set P} {h : P → ℝ} (j : ℕ) {dom : Set ℝ} {t_seam : ℝ}
    (hdom : dom ⊆ Icc (0 : ℝ) 1) (ht_seam : t_seam ∈ Icc (0 : ℝ) 1) :
    (∀ t ∈ dom, t ≠ t_seam → rightTag D (switchArc D j t) (switchArc D j t_seam)) ∧
    CellOK K_set (rightTag D) h (switchArc D j '' dom) {switchArc D j t_seam} :=
  seam_of_circleArcTag_right D (idx := .right j) trivial
    (fun t _ => switchArc_eq_atAngle D j t)
    (fun _ ht => switchArcAngle_mem_Icc D j (hdom ht))
    (switchArc_eq_atAngle D j t_seam)
    (switchArcAngle_mem_Icc D j ht_seam)
    (fun _ => rfl)
    (fun _ _ hne heq => hne (switchArcAngle_injective D j heq))

/-- 左臂通用第 `j` 层换向圆弧基点接缝定理（直接产出 `leftTag D`，自动处理左偶翻转与左奇双翻恢复）。 -/
theorem leftSwitchArc_seam_leftTag (D : RealConfigJointData)
    {K_set : Set P} {h : P → ℝ} (j : ℕ) {dom : Set ℝ} {t_seam : ℝ}
    (hdom : dom ⊆ Icc (0 : ℝ) 1) (ht_seam : t_seam ∈ Icc (0 : ℝ) 1) :
    (∀ t ∈ dom, t ≠ t_seam → leftTag D (leftSwitchArc D j t) (leftSwitchArc D j t_seam)) ∧
    CellOK K_set (leftTag D) h (leftSwitchArc D j '' dom) {leftSwitchArc D j t_seam} :=
  seam_of_circleArcTag_left D (idx := .left j) trivial
    (fun t _ => leftSwitchArc_eq_atAngle D j t)
    (fun _ ht => leftSwitchArcAngle_mem_Icc D j (hdom ht))
    (leftSwitchArc_eq_atAngle D j t_seam)
    (leftSwitchArcAngle_mem_Icc D j ht_seam)
    (fun _ => rfl)
    (fun _ _ hne heq => hne (leftSwitchArcAngle_injective D j heq))

/-- **同圆七类（右臂，`rightTag D`）全量包**：`#11, #75, #78, #131, #165, #604, #652`。 -/
theorem seam7_rightTag_all (D : RealConfigJointData) {K_set : Set P} {h : P → ℝ} :
    let dom131 : Set ℝ := Icc (0 : ℝ) (16618139 / 16777216)
    let dom165 : Set ℝ := Icc (0 : ℝ) (11608025 / 16777216)
    let dom604 : Set ℝ := Icc (8309069 / 8388608 : ℝ) 1
    let dom652 : Set ℝ := Icc (0 : ℝ) (11608025 / 16777216)
    -- #11 c × C (.center, t_seam = 1)
    ((∀ t ∈ Icc (0 : ℝ) 1, t ≠ 1 → rightTag D (centralArc D t) (ptC D)) ∧
      CellOK K_set (rightTag D) h (centralArc D '' Icc (0 : ℝ) 1) {ptC D}) ∧
    -- #75 a0 × B (.right 0, even, t_seam = 0)
    ((∀ t ∈ Icc (0 : ℝ) 1, t ≠ 0 → rightTag D (switchArc D 0 t) (ptB D)) ∧
      CellOK K_set (rightTag D) h (switchArc D 0 '' Icc (0 : ℝ) 1) {ptB D}) ∧
    -- #78 a0 × W0 (.right 0, even, t_seam = 1)
    ((∀ t ∈ Icc (0 : ℝ) 1, t ≠ 1 → rightTag D (switchArc D 0 t) (ptW0 D)) ∧
      CellOK K_set (rightTag D) h (switchArc D 0 '' Icc (0 : ℝ) 1) {ptW0 D}) ∧
    -- #131 a1_L0 × U (.right 1, odd flipped, t_seam = 0)
    (ptU D = (D.F (.right 1)).atAngle (D.r (.right 1)) ∧
      (∀ t ∈ dom131, t ≠ 0 → rightTag D (switchArc D 1 t) (ptU D)) ∧
      CellOK K_set (rightTag D) h (switchArc D 1 '' dom131) {ptU D}) ∧
    -- #165 a2_L0 × R0 (.right 2, even, t_seam = 0)
    (ptR0 D = (D.F (.right 2)).atAngle (D.l (.right 2)) ∧
      (∀ t ∈ dom165, t ≠ 0 → rightTag D (switchArc D 2 t) (ptR0 D)) ∧
      CellOK K_set (rightTag D) h (switchArc D 2 '' dom165) {ptR0 D}) ∧
    -- #604 a1_L1 × W1 (.right 1, odd flipped, t_seam = 1)
    (ptW1 D = (D.F (.right 1)).atAngle (D.l (.right 1)) ∧
      (∀ t ∈ dom604, t ≠ 1 → rightTag D (switchArc D 1 t) (ptW1 D)) ∧
      CellOK K_set (rightTag D) h (switchArc D 1 '' dom604) {ptW1 D}) ∧
    -- #652 a3_L1 × R1 (.right 3, odd flipped, t_seam = 0)
    (ptR1 D = (D.F (.right 3)).atAngle (D.r (.right 3)) ∧
      (∀ t ∈ dom652, t ≠ 0 → rightTag D (switchArc D 3 t) (ptR1 D)) ∧
      CellOK K_set (rightTag D) h (switchArc D 3 '' dom652) {ptR1 D}) := by
  intro dom131 dom165 dom604 dom652
  have h11 := seam_of_circleArcTag_right D (K_set := K_set) (h := h) (idx := .center) trivial
    (θ := centralArcAngle D) (dom := Icc 0 1) (t_seam := 1) (base := ptC D)
    (θ_base := centralArcAngle D 1)
    (fun _ _ => rfl) (fun _ ht => centralArcAngle_mem_Icc D ht) rfl
    (centralArcAngle_mem_Icc D ⟨zero_le_one, le_rfl⟩) (fun _ => rfl)
    (fun t ht hne => (centralArcAngle_strictAnti D (lt_of_le_of_ne ht.2 hne)).ne')
  have h75 : (∀ t ∈ Icc (0 : ℝ) 1, t ≠ 0 → rightTag D (switchArc D 0 t) (ptB D)) ∧
      CellOK K_set (rightTag D) h (switchArc D 0 '' Icc (0 : ℝ) 1) {ptB D} := by
    rw [ptB_eq_switch0_zero]
    exact switchArc_seam_rightTag D 0 Subset.rfl ⟨le_rfl, zero_le_one⟩
  have h78 : (∀ t ∈ Icc (0 : ℝ) 1, t ≠ 1 → rightTag D (switchArc D 0 t) (ptW0 D)) ∧
      CellOK K_set (rightTag D) h (switchArc D 0 '' Icc (0 : ℝ) 1) {ptW0 D} := by
    rw [ptW0_eq_switch0_one]
    exact switchArc_seam_rightTag D 0 Subset.rfl ⟨zero_le_one, le_rfl⟩
  have h131_sub : dom131 ⊆ Icc (0 : ℝ) 1 := fun _ ht => ⟨ht.1, ht.2.trans (by norm_num)⟩
  have h131_end : ptU D = (D.F (.right 1)).atAngle (D.r (.right 1)) := by
    rw [ptU_eq_switch1_zero]; exact (odd_switch_endpoints_flipped D (by decide : Odd 1)).1
  have h131 : (∀ t ∈ dom131, t ≠ 0 → rightTag D (switchArc D 1 t) (ptU D)) ∧
      CellOK K_set (rightTag D) h (switchArc D 1 '' dom131) {ptU D} := by
    rw [ptU_eq_switch1_zero]
    exact switchArc_seam_rightTag D 1 h131_sub ⟨le_rfl, zero_le_one⟩
  have h165_sub : dom165 ⊆ Icc (0 : ℝ) 1 := fun _ ht => ⟨ht.1, ht.2.trans (by norm_num)⟩
  have h165_end : ptR0 D = (D.F (.right 2)).atAngle (D.l (.right 2)) := by
    rw [ptR0_eq_switch2_zero]; exact (even_switch_endpoints D (by decide : Even 2)).1
  have h165 : (∀ t ∈ dom165, t ≠ 0 → rightTag D (switchArc D 2 t) (ptR0 D)) ∧
      CellOK K_set (rightTag D) h (switchArc D 2 '' dom165) {ptR0 D} := by
    rw [ptR0_eq_switch2_zero]
    exact switchArc_seam_rightTag D 2 h165_sub ⟨le_rfl, zero_le_one⟩
  have h604_sub : dom604 ⊆ Icc (0 : ℝ) 1 :=
    fun _ ht => ⟨(by norm_num : (0 : ℝ) ≤ 8309069 / 8388608).trans ht.1, ht.2⟩
  have h604_end : ptW1 D = (D.F (.right 1)).atAngle (D.l (.right 1)) := by
    rw [ptW1_eq_switch1_one]; exact (odd_switch_endpoints_flipped D (by decide : Odd 1)).2.1
  have h604 : (∀ t ∈ dom604, t ≠ 1 → rightTag D (switchArc D 1 t) (ptW1 D)) ∧
      CellOK K_set (rightTag D) h (switchArc D 1 '' dom604) {ptW1 D} := by
    rw [ptW1_eq_switch1_one]
    exact switchArc_seam_rightTag D 1 h604_sub ⟨zero_le_one, le_rfl⟩
  have h652_sub : dom652 ⊆ Icc (0 : ℝ) 1 := fun _ ht => ⟨ht.1, ht.2.trans (by norm_num)⟩
  have h652_end : ptR1 D = (D.F (.right 3)).atAngle (D.r (.right 3)) := by
    rw [ptR1_eq_switch3_zero]; exact (odd_switch_endpoints_flipped D (by decide : Odd 3)).1
  have h652 : (∀ t ∈ dom652, t ≠ 0 → rightTag D (switchArc D 3 t) (ptR1 D)) ∧
      CellOK K_set (rightTag D) h (switchArc D 3 '' dom652) {ptR1 D} := by
    rw [ptR1_eq_switch3_zero]
    exact switchArc_seam_rightTag D 3 h652_sub ⟨le_rfl, zero_le_one⟩
  exact ⟨h11, h75, h78, ⟨h131_end, h131⟩, ⟨h165_end, h165⟩, ⟨h604_end, h604⟩, ⟨h652_end, h652⟩⟩

/-- **同圆七类（左臂镜像，`leftTag D`）全量包**：精确反映左偶单翻与左奇双翻恢复。 -/
theorem seam7_leftTag_all (D : RealConfigJointData) {K_set : Set P} {h : P → ℝ} :
    let dom131 : Set ℝ := Icc (0 : ℝ) (16618139 / 16777216)
    let dom165 : Set ℝ := Icc (0 : ℝ) (11608025 / 16777216)
    let dom604 : Set ℝ := Icc (8309069 / 8388608 : ℝ) 1
    let dom652 : Set ℝ := Icc (0 : ℝ) (11608025 / 16777216)
    -- mirror(#11)
    ((∀ t ∈ Icc (0 : ℝ) 1, t ≠ 1 → leftTag D (leftCentralArc D t) (mirrorX (ptC D))) ∧
      CellOK K_set (leftTag D) h (leftCentralArc D '' Icc (0 : ℝ) 1) {mirrorX (ptC D)}) ∧
    -- mirror(#75) (.left 0, even flipped: t=0 ↦ r)
    (mirrorX (ptB D) = (D.F (.left 0)).atAngle (D.r (.left 0)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, t ≠ 0 → leftTag D (leftSwitchArc D 0 t) (mirrorX (ptB D))) ∧
      CellOK K_set (leftTag D) h (leftSwitchArc D 0 '' Icc (0 : ℝ) 1) {mirrorX (ptB D)}) ∧
    -- mirror(#78) (.left 0, even flipped: t=1 ↦ l)
    (mirrorX (ptW0 D) = (D.F (.left 0)).atAngle (D.l (.left 0)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, t ≠ 1 → leftTag D (leftSwitchArc D 0 t) (mirrorX (ptW0 D))) ∧
      CellOK K_set (leftTag D) h (leftSwitchArc D 0 '' Icc (0 : ℝ) 1) {mirrorX (ptW0 D)}) ∧
    -- mirror(#131) (.left 1, odd double-flip restored: t=0 ↦ l)
    (mirrorX (ptU D) = (D.F (.left 1)).atAngle (D.l (.left 1)) ∧
      (∀ t ∈ dom131, t ≠ 0 → leftTag D (leftSwitchArc D 1 t) (mirrorX (ptU D))) ∧
      CellOK K_set (leftTag D) h (leftSwitchArc D 1 '' dom131) {mirrorX (ptU D)}) ∧
    -- mirror(#165) (.left 2, even flipped: t=0 ↦ r)
    (mirrorX (ptR0 D) = (D.F (.left 2)).atAngle (D.r (.left 2)) ∧
      (∀ t ∈ dom165, t ≠ 0 → leftTag D (leftSwitchArc D 2 t) (mirrorX (ptR0 D))) ∧
      CellOK K_set (leftTag D) h (leftSwitchArc D 2 '' dom165) {mirrorX (ptR0 D)}) ∧
    -- mirror(#604) (.left 1, odd double-flip restored: t=1 ↦ r)
    (mirrorX (ptW1 D) = (D.F (.left 1)).atAngle (D.r (.left 1)) ∧
      (∀ t ∈ dom604, t ≠ 1 → leftTag D (leftSwitchArc D 1 t) (mirrorX (ptW1 D))) ∧
      CellOK K_set (leftTag D) h (leftSwitchArc D 1 '' dom604) {mirrorX (ptW1 D)}) ∧
    -- mirror(#652) (.left 3, odd double-flip restored: t=0 ↦ l)
    (mirrorX (ptR1 D) = (D.F (.left 3)).atAngle (D.l (.left 3)) ∧
      (∀ t ∈ dom652, t ≠ 0 → leftTag D (leftSwitchArc D 3 t) (mirrorX (ptR1 D))) ∧
      CellOK K_set (leftTag D) h (leftSwitchArc D 3 '' dom652) {mirrorX (ptR1 D)}) := by
  intro dom131 dom165 dom604 dom652
  have h11 := seam_of_circleArcTag_left D (K_set := K_set) (h := h) (idx := .center) trivial
    (θ := leftCentralArcAngle D) (dom := Icc 0 1) (t_seam := 1) (base := mirrorX (ptC D))
    (θ_base := leftCentralArcAngle D 1)
    (fun t _ => leftCentralArc_eq_atAngle D t)
    (fun _ ht => leftCentralArcAngle_mem_Icc D ht)
    (leftCentralArc_eq_atAngle D 1)
    (leftCentralArcAngle_mem_Icc D ⟨zero_le_one, le_rfl⟩)
    (fun _ => rfl)
    (fun t ht hne => (leftCentralArcAngle_strictMono D (lt_of_le_of_ne ht.2 hne)).ne)
  have hB : mirrorX (ptB D) = leftSwitchArc D 0 0 := by rw [ptB_eq_switch0_zero]; rfl
  have hW0 : mirrorX (ptW0 D) = leftSwitchArc D 0 1 := by rw [ptW0_eq_switch0_one]; rfl
  have hU : mirrorX (ptU D) = leftSwitchArc D 1 0 := by rw [ptU_eq_switch1_zero]; rfl
  have hR0 : mirrorX (ptR0 D) = leftSwitchArc D 2 0 := by rw [ptR0_eq_switch2_zero]; rfl
  have hW1 : mirrorX (ptW1 D) = leftSwitchArc D 1 1 := by rw [ptW1_eq_switch1_one]; rfl
  have hR1 : mirrorX (ptR1 D) = leftSwitchArc D 3 0 := by rw [ptR1_eq_switch3_zero]; rfl
  have h75 := leftSwitchArc_seam_leftTag D (K_set := K_set) (h := h) 0 Subset.rfl ⟨le_rfl, zero_le_one⟩
  have h78 := leftSwitchArc_seam_leftTag D (K_set := K_set) (h := h) 0 Subset.rfl ⟨zero_le_one, le_rfl⟩
  have h131 := leftSwitchArc_seam_leftTag D (K_set := K_set) (h := h) 1 (dom := dom131)
    (fun _ ht => ⟨ht.1, ht.2.trans (by norm_num)⟩) ⟨le_rfl, zero_le_one⟩
  have h165 := leftSwitchArc_seam_leftTag D (K_set := K_set) (h := h) 2 (dom := dom165)
    (fun _ ht => ⟨ht.1, ht.2.trans (by norm_num)⟩) ⟨le_rfl, zero_le_one⟩
  have h604 := leftSwitchArc_seam_leftTag D (K_set := K_set) (h := h) 1 (dom := dom604)
    (fun _ ht => ⟨(by norm_num : (0 : ℝ) ≤ 8309069 / 8388608).trans ht.1, ht.2⟩) ⟨zero_le_one, le_rfl⟩
  have h652 := leftSwitchArc_seam_leftTag D (K_set := K_set) (h := h) 3 (dom := dom652)
    (fun _ ht => ⟨ht.1, ht.2.trans (by norm_num)⟩) ⟨le_rfl, zero_le_one⟩
  refine ⟨h11,
    ⟨by rw [hB]; exact (left_even_switch_endpoints_flipped D (by decide : Even 0)).1, by rw [hB]; exact h75⟩,
    ⟨by rw [hW0]; exact (left_even_switch_endpoints_flipped D (by decide : Even 0)).2.1, by rw [hW0]; exact h78⟩,
    ⟨by rw [hU]; exact (left_odd_switch_endpoints_restored D (by decide : Odd 1)).1, by rw [hU]; exact h131⟩,
    ⟨by rw [hR0]; exact (left_even_switch_endpoints_flipped D (by decide : Even 2)).1, by rw [hR0]; exact h165⟩,
    ⟨by rw [hW1]; exact (left_odd_switch_endpoints_restored D (by decide : Odd 1)).2.1, by rw [hW1]; exact h604⟩,
    ⟨by rw [hR1]; exact (left_odd_switch_endpoints_restored D (by decide : Odd 3)).1, by rw [hR1]; exact h652⟩⟩

/-- **直接调用 `Lean14B` 七个定理的总包**（在同一 `T'` 与 `Spokes` 下取 `tag := Barrier T'`, `htag := id`）。 -/
theorem seam7_lean14b_on_same_T (D : RealConfigJointData)
    {K_set : Set P} {T' : ℕ → Mesh} {h : P → ℝ}
    (hspokes : ∀ idx : RealConfigIdx, Spokes T' (D.F idx) (D.l idx) (D.r idx) (D.apex idx)) :
    let dom131 : Set ℝ := Icc (0 : ℝ) (16618139 / 16777216)
    let dom165 : Set ℝ := Icc (0 : ℝ) (11608025 / 16777216)
    let dom604 : Set ℝ := Icc (8309069 / 8388608 : ℝ) 1
    let dom652 : Set ℝ := Icc (0 : ℝ) (11608025 / 16777216)
    CellOK K_set (Barrier T') h (centralArc D '' Icc (0 : ℝ) 1) {ptC D} ∧
    CellOK K_set (Barrier T') h (switchArc D 0 '' Icc (0 : ℝ) 1) {ptB D} ∧
    CellOK K_set (Barrier T') h (switchArc D 0 '' Icc (0 : ℝ) 1) {ptW0 D} ∧
    CellOK K_set (Barrier T') h (switchArc D 1 '' dom131) {ptU D} ∧
    CellOK K_set (Barrier T') h (switchArc D 2 '' dom165) {ptR0 D} ∧
    CellOK K_set (Barrier T') h (switchArc D 1 '' dom604) {ptW1 D} ∧
    CellOK K_set (Barrier T') h (switchArc D 3 '' dom652) {ptR1 D} :=
  ⟨(pair11_c_C_cellOK D (hspokes .center) (fun _ _ => id)).2,
   (pair75_a0_B_cellOK D (hspokes (.right 0)) (fun _ _ => id)).2,
   (pair78_a0_W0_cellOK D (hspokes (.right 0)) (fun _ _ => id)).2,
   (pair131_a1L0_U_cellOK D (hspokes (.right 1)) (fun _ _ => id)).2.2,
   (pair165_a2L0_R0_cellOK D (hspokes (.right 2)) (fun _ _ => id)).2.2,
   (pair604_a1L1_W1_cellOK D (hspokes (.right 1)) (fun _ _ => id)).2.2,
   (pair652_a3L1_R1_cellOK D (hspokes (.right 3)) (fun _ _ => id)).2.2⟩

/-- `#131` (`a1_L0 × U`) 与 `#604` (`a1_L1 × W1`) 的截断域并集精确覆盖整条 `a1`，
    且两端 `ptU ≠ ptW1`（奇层翻转下分别为 `r` 和 `l`）。 -/
theorem a1_L0_L1_full_cover_rightTag (D : RealConfigJointData) {K_set : Set P} {h : P → ℝ} :
    ptU D ≠ ptW1 D ∧
    (switchArc D 1 '' Icc (0 : ℝ) (16618139 / 16777216)) ∪
      (switchArc D 1 '' Icc (8309069 / 8388608 : ℝ) 1) =
        switchArc D 1 '' Icc (0 : ℝ) 1 ∧
    CellOK K_set (rightTag D) h (switchArc D 1 '' Icc (0 : ℝ) (16618139 / 16777216)) {ptU D} ∧
    CellOK K_set (rightTag D) h (switchArc D 1 '' Icc (8309069 / 8388608 : ℝ) 1) {ptW1 D} := by
  have hs := seam7_rightTag_all D (K_set := K_set) (h := h)
  have hne : ptU D ≠ ptW1 D := by
    rw [ptU_eq_switch1_zero, ptW1_eq_switch1_one]
    have hf := odd_switch_endpoints_flipped D (by decide : Odd 1)
    rw [hf.2.1]; exact hf.2.2.1
  have hun : (switchArc D 1 '' Icc (0 : ℝ) (16618139 / 16777216)) ∪
      (switchArc D 1 '' Icc (8309069 / 8388608 : ℝ) 1) = switchArc D 1 '' Icc (0 : ℝ) 1 := by
    rw [← image_union, a1_L0_L1_dom_cover]
  exact ⟨hne, hun, hs.2.2.2.1.2.2, hs.2.2.2.2.2.1.2.2⟩

/-! ## 第四部分：对接 `EndpointCellOKBridge` 全 18 个共圆格 + 14 条带 + 7 条 1D 边线 -/

/-- **H 组 7 条圆弧局部接缝 (`r12kSpokesLocalSeamInf`) 直连 `R.limitSet`（`tag := rightTag D`）**。 -/
theorem cellOK_circle_seam_rightTag (D : RealConfigJointData)
    {K_set : Set P} {h : P → ℝ} {idx : RealConfigIdx} (hidx : IsRightIdx idx)
    {γ : ℝ → P} {t_lo t_hi θ_base : ℝ} (R : GeoRay)
    (hγ_on : γ '' Icc t_lo t_hi ⊆ (D.F idx).atAngle '' Icc (D.l idx) (D.r idx))
    (hbase_eq : R.base = (D.F idx).atAngle θ_base)
    (hθ_base : θ_base ∈ Icc (D.l idx) (D.r idx))
    (hnat : ∀ t ∈ Icc t_lo t_hi, ∀ l : ℕ, Passed K_set (rightTag D) h (γ t) (R.pt l)) :
    CellOK K_set (rightTag D) h (γ '' Icc t_lo t_hi) R.limitSet :=
  seam_cellOK_limitSet_of_base R
    (cellOK_sameCircleArc_rightTag D hidx hγ_on
      (by rw [singleton_subset_iff, hbase_eq]; exact ⟨θ_base, hθ_base, rfl⟩))
    hnat

/-- **F/G 组 5 条壳层切分圆弧 × 非局部射线 `l = ∞`（弧在左、射线在右：`#366, #737`）**。 -/
theorem cellOK_nonlocal_circle_ray_right_rightTag (D : RealConfigJointData)
    {K_set : Set P} {h : P → ℝ} {idx : RealConfigIdx} (hidx : IsRightIdx idx)
    {γ : ℝ → P} {t_lo t_hi θ_base : ℝ} (R : GeoRay)
    (hγ_on : γ '' Icc t_lo t_hi ⊆ (D.F idx).atAngle '' Icc (D.l idx) (D.r idx))
    (hbase_eq : R.base = (D.F idx).atAngle θ_base)
    (hθ_base : θ_base ∈ Icc (D.l idx) (D.r idx))
    (hpos : ∀ t ∈ Icc t_lo t_hi, ∀ l : ℕ, Passed K_set (rightTag D) h (γ t) (R.pt l)) :
    CellOK K_set (rightTag D) h (γ '' Icc t_lo t_hi) R.limitSet :=
  cellOK_circle_seam_rightTag D hidx R hγ_on hbase_eq hθ_base hpos

/-- **F/G 组 5 条壳层切分圆弧 × 非局部射线 `l = ∞`（射线在左、弧在右：`#459, #503, #804`）**。 -/
theorem cellOK_nonlocal_circle_ray_left_rightTag (D : RealConfigJointData)
    {K_set : Set P} {h : P → ℝ} {idx : RealConfigIdx} (hidx : IsRightIdx idx)
    {γ : ℝ → P} {t_lo t_hi θ_base : ℝ} (R : GeoRay)
    (hγ_on : γ '' Icc t_lo t_hi ⊆ (D.F idx).atAngle '' Icc (D.l idx) (D.r idx))
    (hbase_eq : R.base = (D.F idx).atAngle θ_base)
    (hθ_base : θ_base ∈ Icc (D.l idx) (D.r idx))
    (hpos : ∀ l : ℕ, ∀ t ∈ Icc t_lo t_hi, Passed K_set (rightTag D) h (R.pt l) (γ t)) :
    CellOK K_set (rightTag D) h R.limitSet (γ '' Icc t_lo t_hi) := by
  refine cellOK_of_insert_left ?_ ?_
  · refine cellOK_sameCircleArc_rightTag D hidx ?_ hγ_on
    rw [singleton_subset_iff, hbase_eq]; exact ⟨θ_base, hθ_base, rfl⟩
  · refine cellOK_of_passed ?_
    rintro _ ⟨l, rfl⟩ _ ⟨t, ht, rfl⟩
    exact hpos l t ht

/-- **A/B 组单共圆角点曲线对（`#28 b0×t1`, `#334 b1×t2`）直接接入 `rightTag D`**。 -/
theorem cellOK_cocircular_curve_corner_rightTag (D : RealConfigJointData)
    {K_set : Set P} {h : P → ℝ} {idx : RealConfigIdx} (hidx : IsRightIdx idx)
    {γ₁ γ₂ : ℝ → P} {u_lo u_hi v_lo v_hi u₀ v₀ a c : ℝ}
    (ha : a ∈ Icc (D.l idx) (D.r idx)) (hc : c ∈ Icc (D.l idx) (D.r idx)) (hac : a ≠ c)
    (hγ₁0 : γ₁ u₀ = (D.F idx).atAngle a) (hγ₂0 : γ₂ v₀ = (D.F idx).atAngle c)
    (hoff : ∀ u ∈ Icc u_lo u_hi, ∀ v ∈ Icc v_lo v_hi,
      (u ≠ u₀ ∨ v ≠ v₀) → Passed K_set (rightTag D) h (γ₁ u) (γ₂ v)) :
    CellOK K_set (rightTag D) h (γ₁ '' Icc u_lo u_hi) (γ₂ '' Icc v_lo v_hi) := by
  refine cellOK_of_passed ?_
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  by_cases hcorner : u = u₀ ∧ v = v₀
  · rcases hcorner with ⟨rfl, rfl⟩
    rw [hγ₁0, hγ₂0]
    exact Or.inr (Or.inl (circleArcTag_implies_rightTag D hidx ⟨a, c, ha, hc, hac, rfl, rfl⟩))
  · exact hoff u hu v hv (not_and_or.mp hcorner)

/-- **B 组 `#334` 单换向圆辐条全矩形横截直接接入 `rightTag D`**。 -/
theorem cellOK_cocircular_curve_uniform_cross_rightTag (D : RealConfigJointData)
    {K_set : Set P} {h : P → ℝ} (j : ℕ)
    {γ₁ γ₂ : ℝ → P} {u_lo u_hi v_lo v_hi t : ℝ}
    (ht : t ∈ Ioo (D.l (.right j)) (D.r (.right j)))
    (hcross : ∀ u ∈ Icc u_lo u_hi, ∀ v ∈ Icc v_lo v_hi,
      Crosses (γ₁ u) (γ₂ v) ((D.F (.right j)).atAngle (D.apex (.right j)))
        ((D.F (.right j)).atAngle t)) :
    CellOK K_set (rightTag D) h (γ₁ '' Icc u_lo u_hi) (γ₂ '' Icc v_lo v_hi) := by
  refine cellOK_of_passed ?_
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  exact Or.inr (Or.inl (circleCrossTag_right_implies_rightTag D j ⟨t, ht, hcross u hu v hv⟩))

/-- **E/F 组孤立共圆角点曲线 × 射线（弧在左、射线在右：`#37, #112, #338`）**。 -/
theorem cellOK_cocircular_ray_corner_right_rightTag (D : RealConfigJointData)
    {K_set : Set P} {h : P → ℝ} {idx : RealConfigIdx} (hidx : IsRightIdx idx)
    {γ : ℝ → P} {t_lo t_hi t₀ a c : ℝ} (R : GeoRay)
    (ha : a ∈ Icc (D.l idx) (D.r idx)) (hc : c ∈ Icc (D.l idx) (D.r idx)) (hac : a ≠ c)
    (hγ0 : γ t₀ = (D.F idx).atAngle a) (hbase : R.base = (D.F idx).atAngle c)
    (hnat : ∀ t ∈ Icc t_lo t_hi, ∀ l : ℕ, Passed K_set (rightTag D) h (γ t) (R.pt l))
    (hoff_base : ∀ t ∈ Icc t_lo t_hi, t ≠ t₀ → Passed K_set (rightTag D) h (γ t) R.base) :
    CellOK K_set (rightTag D) h (γ '' Icc t_lo t_hi) R.limitSet := by
  refine cellOK_of_insert_right ?_ ?_
  · refine cellOK_of_passed ?_
    rintro _ ⟨t, ht, rfl⟩ y hy
    rw [mem_singleton_iff] at hy; subst hy
    by_cases hteq : t = t₀
    · subst hteq; rw [hγ0, hbase]
      exact Or.inr (Or.inl (circleArcTag_implies_rightTag D hidx ⟨a, c, ha, hc, hac, rfl, rfl⟩))
    · exact hoff_base t ht hteq
  · refine cellOK_of_passed ?_
    rintro _ ⟨t, ht, rfl⟩ _ ⟨l, rfl⟩
    exact hnat t ht l

/-- **F 组孤立共圆角点射线 × 曲线（射线在左、弧在右：`#460 U×t2`）**。 -/
theorem cellOK_cocircular_ray_corner_left_rightTag (D : RealConfigJointData)
    {K_set : Set P} {h : P → ℝ} {idx : RealConfigIdx} (hidx : IsRightIdx idx)
    {γ : ℝ → P} {t_lo t_hi t₀ a c : ℝ} (R : GeoRay)
    (ha : a ∈ Icc (D.l idx) (D.r idx)) (hc : c ∈ Icc (D.l idx) (D.r idx)) (hac : a ≠ c)
    (hbase : R.base = (D.F idx).atAngle a) (hγ0 : γ t₀ = (D.F idx).atAngle c)
    (hnat : ∀ l : ℕ, ∀ t ∈ Icc t_lo t_hi, Passed K_set (rightTag D) h (R.pt l) (γ t))
    (hoff_base : ∀ t ∈ Icc t_lo t_hi, t ≠ t₀ → Passed K_set (rightTag D) h R.base (γ t)) :
    CellOK K_set (rightTag D) h R.limitSet (γ '' Icc t_lo t_hi) := by
  refine cellOK_of_insert_left ?_ ?_
  · refine cellOK_of_passed ?_
    rintro x hx _ ⟨t, ht, rfl⟩
    rw [mem_singleton_iff] at hx; subst hx
    by_cases hteq : t = t₀
    · subst hteq; rw [hbase, hγ0]
      exact Or.inr (Or.inl (circleArcTag_implies_rightTag D hidx ⟨a, c, ha, hc, hac, rfl, rfl⟩))
    · exact hoff_base t ht hteq
  · refine cellOK_of_passed ?_
    rintro _ ⟨l, rfl⟩ _ ⟨t, ht, rfl⟩
    exact hnat l t ht

/-- **H 组 14 条条带接缝条件桥接**（显式保留 `StripData`/`hnat`/`hfar` 为前提，统一绑定 `tag := rightTag D`）。 -/
theorem cellOK_strip_lower_seam_rightTag (D : RealConfigJointData)
    {K_set : Set P} {h : P → ℝ} {S : StripData} {g_end g_far : ℝ} (R : GeoRay)
    (hend : (g_end = S.lo ∧ g_far = S.hi) ∨ (g_end = S.hi ∧ g_far = S.lo))
    (hbase : R.base = S.rail (-1) g_end)
    (hbot_mem : ∀ g ∈ Icc S.lo S.hi, S.rail (-1) g ∈ K_set)
    (htop_mem : ∀ g ∈ Ioo S.lo S.hi, S.rail 1 g ∈ K_set)
    (hcurv_bot : ∀ g ∈ Ioo S.lo S.hi, S.curvature (-1) g < 0)
    (hnat : ∀ g ∈ Icc S.lo S.hi, ∀ l : ℕ, Passed K_set (rightTag D) h (S.rail (-1) g) (R.pt l))
    (hfar : CellOK K_set (rightTag D) h {S.rail (-1) g_far} {R.base}) :
    CellOK K_set (rightTag D) h (S.rail (-1) '' Icc S.lo S.hi) R.limitSet :=
  cellOK_strip_lower_seam_full R hend hbase hbot_mem htop_mem hcurv_bot hnat hfar

theorem cellOK_strip_upper_seam_guardSegs_rightTag (D : RealConfigJointData)
    {K_set : Set P} {h : P → ℝ} {S : StripData}
    {ΘLo ΘHi bxLo bxHi byLo byHi g_end g_far : ℝ} {b : P}
    {gsegs : List UpperRailGuardSeg} (R : GeoRay)
    (hend : (g_end = S.lo ∧ g_far = S.hi) ∨ (g_end = S.hi ∧ g_far = S.lo))
    (hbase : R.base = S.rail 1 g_end)
    (htop_mem : ∀ g ∈ Icc S.lo S.hi, S.rail 1 g ∈ K_set)
    (hbot_mem : ∀ g ∈ Ioo S.lo S.hi, S.rail (-1) g ∈ K_set)
    (hbD : b ∈ K_set) (hb : b 0 ∈ Icc bxLo bxHi ∧ b 1 ∈ Icc byLo byHi)
    (hvalid : ∀ gseg ∈ gsegs, gseg.Valid ΘLo ΘHi bxLo bxHi byLo byHi)
    (hcov : S.CoveredByGuardSegs gsegs)
    (hspan : ΘHi - ΘLo ≤ 0.643)
    (hnat : ∀ g ∈ Icc S.lo S.hi, ∀ l : ℕ, Passed K_set (rightTag D) h (S.rail 1 g) (R.pt l))
    (hfar : CellOK K_set (rightTag D) h {S.rail 1 g_far} {R.base}) :
    CellOK K_set (rightTag D) h (S.rail 1 '' Icc S.lo S.hi) R.limitSet :=
  cellOK_strip_upper_seam_of_guardSegs R hend hbase htop_mem hbot_mem hbD hb hvalid hcov hspan hnat hfar

/-- **A/B/C 组 7 条 1D 异轨边线条件桥接**（显式保留 `h2d_open`/`hgate`/`hdual` 等前提，统一绑定 `tag := rightTag D`）。 -/
theorem cellOK_bot_bot_1d_edge_rightTag (D : RealConfigJointData)
    {K_set : Set P} {h : P → ℝ} {S : StripData} {γ₂ : ℝ → P} {v_lo v_hi : ℝ}
    (hcoinc : γ₂ v_lo = S.rail 1 S.hi)
    (hbot_mem : ∀ u ∈ Icc S.lo S.hi, S.rail (-1) u ∈ K_set)
    (htop_mem : ∀ u ∈ Ioo S.lo S.hi, S.rail 1 u ∈ K_set)
    (hdiff_neg : ∀ u ∈ Ioo S.lo S.hi, ⟪S.normal (-1) u, S.rail 1 S.hi - S.rail (-1) u⟫ < 0)
    (hgate : |h (S.rail 1 S.hi) - h (S.rail (-1) S.hi)| ≤ dist (S.rail (-1) S.hi) (S.rail 1 S.hi))
    (hdual : CellOK K_set (rightTag D) h {S.rail (-1) S.lo} {S.rail 1 S.hi})
    (h2d_open : ∀ u ∈ Icc S.lo S.hi, ∀ v ∈ Ioc v_lo v_hi, Passed K_set (rightTag D) h (S.rail (-1) u) (γ₂ v)) :
    CellOK K_set (rightTag D) h (S.rail (-1) '' Icc S.lo S.hi) (γ₂ '' Icc v_lo v_hi) :=
  cellOK_bot_bot_1d_strip_edge hcoinc hbot_mem htop_mem hdiff_neg hgate hdual h2d_open

theorem cellOK_top_top_1d_edge_rightTag (D : RealConfigJointData)
    {K_set : Set P} {h : P → ℝ} {S : StripData} {γ₁ : ℝ → P} {u_lo u_hi : ℝ}
    (hcoinc : γ₁ u_hi = S.rail (-1) S.lo)
    (htop_mem : ∀ v ∈ Icc S.lo S.hi, S.rail 1 v ∈ K_set)
    (hbot_mem : ∀ v ∈ Ioo S.lo S.hi, S.rail (-1) v ∈ K_set)
    (hdiff_neg : ∀ v ∈ Ioo S.lo S.hi, ⟪S.normal 1 v, S.rail (-1) S.lo - S.rail 1 v⟫ < 0)
    (hgate : |h (S.rail 1 S.lo) - h (S.rail (-1) S.lo)| ≤ dist (S.rail (-1) S.lo) (S.rail 1 S.lo))
    (hdual : CellOK K_set (rightTag D) h {S.rail (-1) S.lo} {S.rail 1 S.hi})
    (h2d_open : ∀ u ∈ Ico u_lo u_hi, ∀ v ∈ Icc S.lo S.hi, Passed K_set (rightTag D) h (γ₁ u) (S.rail 1 v)) :
    CellOK K_set (rightTag D) h (γ₁ '' Icc u_lo u_hi) (S.rail 1 '' Icc S.lo S.hi) :=
  cellOK_top_top_1d_strip_edge hcoinc htop_mem hbot_mem hdiff_neg hgate hdual h2d_open

/-! ## 第五部分：`MeshBridge.realize_samples` + `R12K` 同一个 `T'` 总装主定理 -/

/-- **核心总装主定理（无 `R : DelaunayRealization` 假设！）**：
    仅从 `RealConfigJointData` 与单层模板采样/角点接触条件出发，利用 `MeshBridge.realize_samples`
    消除 `R : DelaunayRealization D.K A_full`，经 `R12K.joint_real_config_from_template` 产出
    **同一个重剖分网格 `T' : ℕ → Mesh`**，一次性自动给出：
    1. 站点守恒、`⊆ D.K`、双臂极限点归属、`Sample T' D.K`；
    2. 全族 `idx : RealConfigIdx`（中央圆 + 右/左臂全层换向圆）的 `Spokes T'`；
    3. 纯几何 `rightTag D` / `leftTag D` 的 `fan : tag → Barrier T'`、`keep` 与双臂 `mirrorX` 转移；
    4. **全部 7 条 `Lean14B` 同圆接缝**（右臂 `rightTag D` 与直接调用 `Lean14B` 所得 `Barrier T'`，
       以及左臂镜像 `leftTag D`）；
    5. 全族任意同圆弧子集对 `CellOK`（直接放电 `EndpointCellOKBridge` 全部 18 条共圆格的 `tag`/`Spokes` 前提）。 -/
theorem r12k_unified_T_spokes_tag_and_seams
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
      z ∈ simIter D.E D.k 2 '' arcCorners D.F₀ D.l₀ D.r₀ D.apex₀) :
    let A_full := fullConfigSiteApprox A_core A_T0 D.E D.hk0 D.hk1
      D.hT0_max depth hdepth_mono hdepth_lim subdiv hsub_mono minSub hminSub_lim hminSub_le hT0_err_anti
    ∃ T' : ℕ → Mesh,
      (∀ n, (T' n).sites = A_full.sites n) ∧
      (∀ n, ∀ z ∈ (T' n).sites, z ∈ D.K) ∧
      (∀ n, mirrorX D.E ∈ (T' n).sites ∧ D.E ∈ (T' n).sites) ∧
      Sample T' D.K ∧
      (∀ idx : RealConfigIdx, Spokes T' (D.F idx) (D.l idx) (D.r idx) (D.apex idx)) ∧
      (∀ x y, rightTag D x y → Barrier T' x y) ∧
      (∀ x y, leftTag D x y → Barrier T' x y) ∧
      (∀ x ∈ rightPool D, ∀ y ∈ rightPool D, rightTag D x y → rightTag D (D.g.f x) (D.g.f y)) ∧
      (∀ x ∈ leftPool D, ∀ y ∈ leftPool D, leftTag D x y → leftTag D ((gLeft D).f x) ((gLeft D).f y)) ∧
      (∀ x y, rightTag D x y → leftTag D (mirrorX x) (mirrorX y)) ∧
      (∀ x y, leftTag D x y → rightTag D (mirrorX x) (mirrorX y)) ∧
      -- 同圆七类（直接调用 Lean14B 到同一个 T' 的 Barrier T'）
      (∀ {K_set : Set P} {h : P → ℝ},
        let dom131 : Set ℝ := Icc (0 : ℝ) (16618139 / 16777216)
        let dom165 : Set ℝ := Icc (0 : ℝ) (11608025 / 16777216)
        let dom604 : Set ℝ := Icc (8309069 / 8388608 : ℝ) 1
        let dom652 : Set ℝ := Icc (0 : ℝ) (11608025 / 16777216)
        CellOK K_set (Barrier T') h (centralArc D '' Icc (0 : ℝ) 1) {ptC D} ∧
        CellOK K_set (Barrier T') h (switchArc D 0 '' Icc (0 : ℝ) 1) {ptB D} ∧
        CellOK K_set (Barrier T') h (switchArc D 0 '' Icc (0 : ℝ) 1) {ptW0 D} ∧
        CellOK K_set (Barrier T') h (switchArc D 1 '' dom131) {ptU D} ∧
        CellOK K_set (Barrier T') h (switchArc D 2 '' dom165) {ptR0 D} ∧
        CellOK K_set (Barrier T') h (switchArc D 1 '' dom604) {ptW1 D} ∧
        CellOK K_set (Barrier T') h (switchArc D 3 '' dom652) {ptR1 D}) ∧
      -- 全族任意同圆弧子集对 CellOK（覆盖 EndpointCellOKBridge 全部 18 条共圆格的 tag/Spokes 分支）
      (∀ {K_set : Set P} {h : P → ℝ} {idx : RealConfigIdx}, IsRightIdx idx →
        ∀ {A B : Set P},
          A ⊆ (D.F idx).atAngle '' Icc (D.l idx) (D.r idx) →
          B ⊆ (D.F idx).atAngle '' Icc (D.l idx) (D.r idx) →
          CellOK K_set (rightTag D) h A B ∧ CellOK K_set (Barrier T') h A B) ∧
      (∀ {K_set : Set P} {h : P → ℝ} {idx : RealConfigIdx}, IsLeftIdx idx →
        ∀ {A B : Set P},
          A ⊆ (D.F idx).atAngle '' Icc (D.l idx) (D.r idx) →
          B ⊆ (D.F idx).atAngle '' Icc (D.l idx) (D.r idx) →
          CellOK K_set (leftTag D) h A B ∧ CellOK K_set (Barrier T') h A B) := by
  intro A_full
  obtain ⟨R⟩ := DT.realize_samples (K := D.K) A_full
  obtain ⟨T', hsites, hsubK, hends, hsamp, hspokes, _, _, _, _⟩ :=
    D.joint_real_config_from_template A_core A_T0 depth hdepth_mono hdepth_lim
      subdiv hsub_mono minSub hminSub_lim hminSub_le hT0_err_anti d_c hdc_lim hsub_lim
      hCore_sub hCore_onB hT0_sub hT0_onB
      h0_Core_corners h1_Core_corners h1_T0_corners h2_T0_corners R
  refine ⟨T', hsites, hsubK, hends, hsamp, hspokes,
    rightTag_fan_of_spokes D hspokes,
    leftTag_fan_of_spokes D hspokes,
    rightTag_keep D,
    leftTag_keep D,
    rightTag_mirror D,
    leftTag_mirror D,
    ?_, ?_, ?_⟩
  · intro K_set h
    exact seam7_lean14b_on_same_T D hspokes
  · intro K_set h idx hidx A B hA hB
    have hc := cellOK_sameCircleArc_rightTag D (K_set := K_set) (h := h) hidx hA hB
    exact ⟨hc, cellOK_barrier_of_rightTag D hspokes hc⟩
  · intro K_set h idx hidx A B hA hB
    have hc := cellOK_sameCircleArc_leftTag D (K_set := K_set) (h := h) hidx hA hB
    exact ⟨hc, cellOK_barrier_of_leftTag D hspokes hc⟩

/-! ## 第六部分：内核 `decide` 台账核验（18 + 14 + 7 = 39 与奇偶表核验） -/

def nonlocal5Ids : List Nat := [366, 459, 503, 737, 804]
def corner6Ids : List Nat := [28, 334, 37, 112, 338, 460]
def circle18Ids : List Nat := [28, 334, 37, 112, 338, 366, 459, 460, 503, 737, 804, 11, 75, 78, 131, 165, 604, 652]
def strip14Ids : List Nat := [32, 34, 54, 56, 95, 96, 115, 116, 149, 150, 617, 618, 641, 642]
def edge7Ids : List Nat := [27, 49, 90, 348, 378, 719, 749]

/-- 内核核验：`Lean14B.seam7Ids` 与 `reduced39` 中全部 7 条 `r12kSpokesLocalSeamInf` 完全一致。 -/
theorem h_seam7_exact :
    Lean14B.seam7Ids =
      (reduced39.filter (fun e => e.branch == .r12kSpokesLocalSeamInf)).map (fun e => e.pairId) :=
  Lean14B.seam7Ids_eq_reduced39

/-- 内核核验：5 条非局部圆弧×射线 `l = ∞` 与 `reduced39` 完全一致。 -/
theorem h_nonlocal5_exact :
    nonlocal5Ids =
      (reduced39.filter (fun e => e.branch == .r12kSpokesNonLocalRayInf)).map (fun e => e.pairId) := by
  decide

/-- 内核核验：6 条单共圆角点与 `reduced39` 完全一致。 -/
theorem h_corner6_exact :
    corner6Ids =
      (reduced39.filter (fun e => e.branch == .r12kSpokesSingleCorner)).map (fun e => e.pairId) := by
  decide

/-- 内核核验：14 条条带接缝与 `reduced39` 完全一致。 -/
theorem h_strip14_exact :
    strip14Ids =
      (reduced39.filter (fun e => e.branch == .stripSeamSameStripAndDual)).map (fun e => e.pairId) := by
  decide

/-- 内核核验：7 条 1D 异轨边线与 `reduced39` 完全一致。 -/
theorem h_edge7_exact :
    edge7Ids =
      (reduced39.filter (fun e =>
        e.branch == .stripEdgeOppositeRailWithDual ||
        e.branch == .stripEdgeOppositeRailInteriorOnly)).map (fun e => e.pairId) := by
  decide

/-- 内核核验：39 格精确划分为 `18 (7+5+6) + 14 + 7 = 39`，无重复；
    其中 10 条 `bodySetPool` 格（4 圆弧 + 4 条带 + 2 边线）双端均严格 `inPool = true`。 -/
theorem h_partition_39_exact :
    Lean14B.seam7Ids.length = 7 ∧
    nonlocal5Ids.length = 5 ∧
    corner6Ids.length = 6 ∧
    strip14Ids.length = 14 ∧
    edge7Ids.length = 7 ∧
    Lean14B.seam7Ids.length + nonlocal5Ids.length + corner6Ids.length = 18 ∧
    18 + strip14Ids.length + edge7Ids.length = 39 ∧
    (reduced39.filter (fun e =>
      e.scope == .bodySetPool &&
      (e.branch == .r12kSpokesLocalSeamInf ||
       e.branch == .r12kSpokesNonLocalRayInf ||
       e.branch == .r12kSpokesSingleCorner))).map (fun e => e.pairId) = [737, 804, 604, 652] ∧
    (reduced39.filter (fun e =>
      e.scope == .bodySetPool && e.branch == .stripSeamSameStripAndDual)).map (fun e => e.pairId) =
      [617, 618, 641, 642] ∧
    (reduced39.filter (fun e =>
      e.scope == .bodySetPool &&
      (e.branch == .stripEdgeOppositeRailWithDual ||
       e.branch == .stripEdgeOppositeRailInteriorOnly))).map (fun e => e.pairId) = [719, 749] ∧
    (reduced39.filter (fun e => e.scope == .bodySetPool)).all (fun e => e.pair.bothInPool) = true := by
  decide

/-- 内核核验：18 条共圆格对应的层号奇偶与双臂翻转标记（`right`: 偶保序/奇翻转；`left`: 偶翻转/奇双翻恢复）。 -/
def circle18Parity : List (Nat × Nat × Bool) :=
  -- (pair_id, layer j (99 = center), isOddFlipOnRightArm)
  [ (11, 99, false),
    (28, 0, false), (37, 0, false), (75, 0, false), (78, 0, false), (112, 0, false),
    (131, 1, true), (334, 1, true), (338, 1, true), (366, 1, true),
    (459, 1, true), (460, 1, true), (604, 1, true),
    (165, 2, false), (503, 2, false), (737, 2, false),
    (652, 3, true), (804, 3, true) ]

theorem circle18Parity_check :
    circle18Parity.length = 18 ∧
    (circle18Parity.map Prod.fst).Nodup ∧
    circle18Parity.all (fun ⟨_, j, fl⟩ =>
      if j == 99 then !fl else fl == (j % 2 == 1)) = true ∧
    (circle18Parity.filter (fun t => t.2.2)).length = 9 ∧
    (circle18Parity.filter (fun t => !t.2.2)).length = 9 := by
  decide

/-! ## 公理全量审计 (`#print axioms`) -/

#print axioms cellOK_of_tag_mono
#print axioms passed_of_tag_mono
#print axioms cellOK_barrier_of_rightTag
#print axioms cellOK_barrier_of_leftTag
#print axioms circleArcTag_implies_rightTag
#print axioms circleArcTag_implies_leftTag
#print axioms circleCrossTag_right_implies_rightTag
#print axioms circleCrossTag_center_implies_rightTag
#print axioms circleCrossTag_left_implies_leftTag
#print axioms circleCrossTag_center_implies_leftTag
#print axioms seam_of_circleArcTag_right
#print axioms seam_of_circleArcTag_left
#print axioms cellOK_sameCircleArc_rightTag
#print axioms cellOK_sameCircleArc_leftTag
#print axioms left_arc_params_even
#print axioms left_arc_params_odd
#print axioms leftSwitchArc_eq_atAngle_even
#print axioms leftSwitchArc_eq_atAngle_odd
#print axioms leftSwitchArc_eq_atAngle
#print axioms leftSwitchArcAngle_strictAnti_even
#print axioms leftSwitchArcAngle_strictMono_odd
#print axioms leftSwitchArcAngle_injective
#print axioms leftSwitchArcAngle_mem_Icc
#print axioms leftSwitchArcAngle_zero_even
#print axioms leftSwitchArcAngle_one_even
#print axioms leftSwitchArcAngle_zero_odd
#print axioms leftSwitchArcAngle_one_odd
#print axioms left_even_switch_endpoints_flipped
#print axioms left_odd_switch_endpoints_restored
#print axioms switch_parity_2x2_table
#print axioms leftCentralArc_eq_atAngle
#print axioms leftCentralArcAngle_strictMono
#print axioms leftCentralArcAngle_mem_Icc
#print axioms switchArc_seam_rightTag
#print axioms leftSwitchArc_seam_leftTag
#print axioms seam7_rightTag_all
#print axioms seam7_leftTag_all
#print axioms seam7_lean14b_on_same_T
#print axioms a1_L0_L1_full_cover_rightTag
#print axioms cellOK_circle_seam_rightTag
#print axioms cellOK_nonlocal_circle_ray_right_rightTag
#print axioms cellOK_nonlocal_circle_ray_left_rightTag
#print axioms cellOK_cocircular_curve_corner_rightTag
#print axioms cellOK_cocircular_curve_uniform_cross_rightTag
#print axioms cellOK_cocircular_ray_corner_right_rightTag
#print axioms cellOK_cocircular_ray_corner_left_rightTag
#print axioms cellOK_strip_lower_seam_rightTag
#print axioms cellOK_strip_upper_seam_guardSegs_rightTag
#print axioms cellOK_bot_bot_1d_edge_rightTag
#print axioms cellOK_top_top_1d_edge_rightTag
#print axioms r12k_unified_T_spokes_tag_and_seams
#print axioms h_seam7_exact
#print axioms h_nonlocal5_exact
#print axioms h_corner6_exact
#print axioms h_strip14_exact
#print axioms h_edge7_exact
#print axioms h_partition_39_exact
#print axioms circle18Parity_check

end
end Lean15H
end DT
