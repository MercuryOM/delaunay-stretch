import EndpointCellOKBridge

/-!
# Lean14B: 7 个同圆基点接缝的真实参数序、奇偶翻转、两端核验与 `fan_pair → CellOK`

仅聚焦 `CoverageLedger` / `Lean13G.reduced39` 中的 **7 个同圆基点接缝**（全部属于
`PairClass.arcLocalRaySeam` / `EndpointBranch.r12kSpokesLocalSeamInf`）：
- `#11`  (`00`/`front`, `c × C`,      `.center`,  `t ∈ [0, 1]`,                      `t_seam = 1`)
- `#75`  (`00`/`front`, `a0 × B`,     `.right 0`, `t ∈ [0, 1]`,                      `t_seam = 0`)
- `#78`  (`00`/`front`, `a0 × W0`,    `.right 0`, `t ∈ [0, 1]`,                      `t_seam = 1`)
- `#131` (`00`/`front`, `a1_L0 × U`,  `.right 1`, `t ∈ [0, 16618139/16777216]`,      `t_seam = 0`, 奇翻转)
- `#165` (`00`/`front`, `a2_L0 × R0`, `.right 2`, `t ∈ [0, 11608025/16777216]`,      `t_seam = 0`, 偶不变)
- `#604` (`11`/`body`,  `a1_L1 × W1`, `.right 1`, `t ∈ [8309069/8388608, 1]`,        `t_seam = 1`, 奇翻转)
- `#652` (`11`/`body`,  `a3_L1 × R1`, `.right 3`, `t ∈ [0, 11608025/16777216]`,      `t_seam = 0`, 奇翻转)

本模块**不假设**任何 `Barrier`、`Spokes` 或 `CellOK` 结论：从 `D : RealConfigJointData` 的
真实圆弧参数化、已证角序 `realArc_order` 与显式输入的已有 `Spokes T' (D.F idx) ...` 出发，
直接经 `Fans.fan_pair` 导出每条接缝在 `l = ∞` 基点处的逐点结论与 `CoverageLedger.CellOK`
（并保留与 `CoverageLedger` / `reduced39` 的精确 `pair_id` 内核核验）。
-/

open Set Filter Topology Real
open scoped RealInnerProductSpace Classical

namespace DT
namespace Lean14B
noncomputable section

open DT.CoverageLedger
open DT.Lean13G

/-! ## 第一部分：真实圆弧参数化、`realSim` 奇偶翻转与两端核验 -/

/-- 中央圆弧 `c` 的真实角参数（对齐 `fans.py`: `L - 2*X*t`, `L = π/2`）。 -/
def centralArcAngle (D : RealConfigJointData) (t : ℝ) : ℝ :=
  Real.pi / 2 - 2 * D.X * t

/-- 中央圆弧 `c` 的真实曲线参数化。 -/
def centralArc (D : RealConfigJointData) (t : ℝ) : P :=
  D.F_c.atAngle (centralArcAngle D t)

/-- 换向圆弧 `a₀` 参数化（对齐 `fans.py`: `(G - D) + 2*(D - Al)*t`）。 -/
def switch0Angle (D : RealConfigJointData) (t : ℝ) : ℝ :=
  D.l₀ + (D.r₀ - D.l₀) * t

/-- `fans.py` 原始公式 `l₀ = G - D, r₀ = G + D - 2*Al` 与线性插值完全一致。 -/
theorem switch0Angle_eq_fans_py {G Dm Al t : ℝ} :
    (G - Dm) + ((G + Dm - 2 * Al) - (G - Dm)) * t =
      G - Dm + 2 * (Dm - Al) * t := by
  ring

/-- 右臂第 `j` 层换向圆弧 `a_j` 的真实点位（经 `simIter D.E D.k j` 迭代自 `a₀`）。 -/
def switchArc (D : RealConfigJointData) (j : ℕ) (t : ℝ) : P :=
  simIter D.E D.k j (D.F₀.atAngle (switch0Angle D t))

/-- 右臂第 `j` 层换向圆弧 `a_j` 在 `D.F (.right j)` 图卡上的真实角参数（含奇偶翻转）。 -/
def switchArcAngle (D : RealConfigJointData) (j : ℕ) (t : ℝ) : ℝ :=
  if Even j then switch0Angle D t else -switch0Angle D t

/-- 7 条接缝对应的实际基点（`C, B, W0, U, R0, W1, R1`）。 -/
def ptC  (D : RealConfigJointData) : P := centralArc D 1
def ptB  (D : RealConfigJointData) : P := D.F₀.atAngle D.l₀
def ptW0 (D : RealConfigJointData) : P := D.F₀.atAngle D.r₀
def ptU  (D : RealConfigJointData) : P := simIter D.E D.k 1 (ptB D)
def ptR0 (D : RealConfigJointData) : P := simIter D.E D.k 2 (ptB D)
def ptW1 (D : RealConfigJointData) : P := simIter D.E D.k 1 (ptW0 D)
def ptR1 (D : RealConfigJointData) : P := simIter D.E D.k 3 (ptB D)

/-! ### `realSim^j` 的精确奇偶符号与图卡端点公式 -/

lemma realSim_pow_b_even (D : RealConfigJointData) {j : ℕ} (hj : Even j) :
    (D.g.pow j).b = 1 := by
  change ((realSim D.E D.k D.hk0).pow j).b = 1
  rw [realSim_pow_b]
  exact hj.neg_one_pow

lemma realSim_pow_b_odd (D : RealConfigJointData) {j : ℕ} (hj : Odd j) :
    (D.g.pow j).b = -1 := by
  change ((realSim D.E D.k D.hk0).pow j).b = -1
  rw [realSim_pow_b]
  exact hj.neg_one_pow

lemma realSim_pow_a_one (D : RealConfigJointData) (j : ℕ) :
    (D.g.pow j).a = 1 := by
  change ((realSim D.E D.k D.hk0).pow j).a = 1
  exact realSim_pow_a D.E D.hk0 j

theorem right_arc_params_even (D : RealConfigJointData) {j : ℕ} (hj : Even j) :
    D.l (.right j) = D.l₀ ∧
    D.r (.right j) = D.r₀ ∧
    D.apex (.right j) = D.apex₀ := by
  have ha := realSim_pow_a_one D j
  have hb := realSim_pow_b_even D hj
  dsimp [RealConfigJointData.l, RealConfigJointData.r, RealConfigJointData.apex,
    realArcL, realArcR, realArcApex, Similar.mapArcL, Similar.mapArcR, Similar.mapArcApex]
  simp [ha, hb]

theorem right_arc_params_odd (D : RealConfigJointData) {j : ℕ} (hj : Odd j) :
    D.l (.right j) = -D.r₀ ∧
    D.r (.right j) = -D.l₀ ∧
    D.apex (.right j) = 2 * Real.pi - D.apex₀ := by
  have ha := realSim_pow_a_one D j
  have hb := realSim_pow_b_odd D hj
  have hneg : (-1 : ℝ) ≠ 1 := by norm_num
  dsimp [RealConfigJointData.l, RealConfigJointData.r, RealConfigJointData.apex,
    realArcL, realArcR, realArcApex, Similar.mapArcL, Similar.mapArcR, Similar.mapArcApex]
  simp [ha, hb, hneg]

/-- 偶数层：`switchArc D j t = (D.F (.right j)).atAngle (switch0Angle D t)`（保序递增）。 -/
theorem switchArc_eq_atAngle_even (D : RealConfigJointData) {j : ℕ} (hj : Even j) (t : ℝ) :
    switchArc D j t = (D.F (.right j)).atAngle (switch0Angle D t) := by
  have ha := realSim_pow_a_one D j
  have hb := realSim_pow_b_even D hj
  unfold switchArc
  rw [show simIter D.E D.k j = (D.g.pow j).f from (funext (realSim_pow_f D.E D.hk0 j)).symm]
  change (D.g.pow j).f (D.F₀.atAngle (switch0Angle D t)) =
    ((D.g.pow j).mapCircle D.F₀).atAngle (switch0Angle D t)
  simp [Similar.mapCircle, Similar.angleShift, ha, hb]

/-- 奇数层：`switchArc D j t = (D.F (.right j)).atAngle (-switch0Angle D t)`（反序递减）。 -/
theorem switchArc_eq_atAngle_odd (D : RealConfigJointData) {j : ℕ} (hj : Odd j) (t : ℝ) :
    switchArc D j t = (D.F (.right j)).atAngle (-switch0Angle D t) := by
  have ha := realSim_pow_a_one D j
  have hb := realSim_pow_b_odd D hj
  have hneg : (-1 : ℝ) ≠ 1 := by norm_num
  unfold switchArc
  rw [show simIter D.E D.k j = (D.g.pow j).f from (funext (realSim_pow_f D.E D.hk0 j)).symm]
  change (D.g.pow j).f (D.F₀.atAngle (switch0Angle D t)) =
    ((D.g.pow j).mapCircle D.F₀).atAngle (-switch0Angle D t)
  simp [Similar.mapCircle, Similar.angleShift, ha, hb, hneg]

/-- 统一公式：对任意 `j : ℕ` 与 `t : ℝ`，`switchArc D j t = (D.F (.right j)).atAngle (switchArcAngle D j t)`。 -/
theorem switchArc_eq_atAngle (D : RealConfigJointData) (j : ℕ) (t : ℝ) :
    switchArc D j t = (D.F (.right j)).atAngle (switchArcAngle D j t) := by
  by_cases hj : Even j
  · simp [switchArcAngle, hj, switchArc_eq_atAngle_even D hj]
  · have hodd : Odd j := Nat.not_even_iff_odd.mp hj
    simp [switchArcAngle, hj, switchArc_eq_atAngle_odd D hodd]

/-- 角参数严格单调性：偶数层严格递增，奇数层严格递减（奇偶翻转核验）。 -/
theorem switchArcAngle_strictMono_even (D : RealConfigJointData) {j : ℕ} (hj : Even j)
    {s t : ℝ} (hst : s < t) :
    switchArcAngle D j s < switchArcAngle D j t := by
  simp only [switchArcAngle, hj, ↓reduceIte, switch0Angle]
  nlinarith [D.hlr₀]

theorem switchArcAngle_strictAnti_odd (D : RealConfigJointData) {j : ℕ} (hj : Odd j)
    {s t : ℝ} (hst : s < t) :
    switchArcAngle D j t < switchArcAngle D j s := by
  have hne : ¬ Even j := Nat.not_even_iff_odd.mpr hj
  simp only [switchArcAngle, hne, ↓reduceIte, switch0Angle]
  nlinarith [D.hlr₀]

theorem switchArcAngle_injective (D : RealConfigJointData) (j : ℕ) :
    Function.Injective (switchArcAngle D j) := by
  intro s t hst
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · by_cases hj : Even j
    · exact (switchArcAngle_strictMono_even D hj hlt).ne hst
    · exact (switchArcAngle_strictAnti_odd D (Nat.not_even_iff_odd.mp hj) hlt).ne' hst
  · by_cases hj : Even j
    · exact (switchArcAngle_strictMono_even D hj hgt).ne' hst
    · exact (switchArcAngle_strictAnti_odd D (Nat.not_even_iff_odd.mp hj) hgt).ne hst

/-- 任意层 `j : ℕ` 与 `t ∈ [0, 1]` 均落入真实图卡闭角区间 `[D.l (.right j), D.r (.right j)]`。 -/
theorem switchArcAngle_mem_Icc (D : RealConfigJointData) (j : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    switchArcAngle D j t ∈ Icc (D.l (.right j)) (D.r (.right j)) := by
  have h0 : D.l₀ ≤ switch0Angle D t ∧ switch0Angle D t ≤ D.r₀ := by
    unfold switch0Angle
    constructor <;> nlinarith [D.hlr₀, ht.1, ht.2]
  by_cases hj : Even j
  · obtain ⟨hl, hr, _⟩ := right_arc_params_even D hj
    rw [hl, hr]
    simpa [switchArcAngle, hj] using h0
  · have hodd : Odd j := Nat.not_even_iff_odd.mp hj
    obtain ⟨hl, hr, _⟩ := right_arc_params_odd D hodd
    rw [hl, hr]
    simp only [switchArcAngle, hj, ↓reduceIte, mem_Icc]
    exact ⟨by linarith [h0.2], by linarith [h0.1]⟩

/-! ### 两端精确核验（含奇偶翻转互反性与两端不等） -/

theorem switchArcAngle_zero_even (D : RealConfigJointData) {j : ℕ} (hj : Even j) :
    switchArcAngle D j 0 = D.l (.right j) := by
  rw [(right_arc_params_even D hj).1]
  simp [switchArcAngle, hj, switch0Angle]

theorem switchArcAngle_one_even (D : RealConfigJointData) {j : ℕ} (hj : Even j) :
    switchArcAngle D j 1 = D.r (.right j) := by
  rw [(right_arc_params_even D hj).2.1]
  simp [switchArcAngle, hj, switch0Angle]

theorem switchArcAngle_zero_odd (D : RealConfigJointData) {j : ℕ} (hj : Odd j) :
    switchArcAngle D j 0 = D.r (.right j) := by
  have hne : ¬ Even j := Nat.not_even_iff_odd.mpr hj
  rw [(right_arc_params_odd D hj).2.1]
  simp [switchArcAngle, hne, switch0Angle]

theorem switchArcAngle_one_odd (D : RealConfigJointData) {j : ℕ} (hj : Odd j) :
    switchArcAngle D j 1 = D.l (.right j) := by
  have hne : ¬ Even j := Nat.not_even_iff_odd.mpr hj
  rw [(right_arc_params_odd D hj).1]
  simp [switchArcAngle, hne, switch0Angle]

/-- 偶数层两端核验：`t = 0` 对应左端 `l` 且 `≠ r`；`t = 1` 对应右端 `r` 且 `≠ l`。 -/
theorem even_switch_endpoints (D : RealConfigJointData) {j : ℕ} (hj : Even j) :
    switchArc D j 0 = (D.F (.right j)).atAngle (D.l (.right j)) ∧
    switchArc D j 1 = (D.F (.right j)).atAngle (D.r (.right j)) ∧
    switchArc D j 0 ≠ (D.F (.right j)).atAngle (D.r (.right j)) ∧
    switchArc D j 1 ≠ (D.F (.right j)).atAngle (D.l (.right j)) := by
  have hord := realArc_order D.g D.hX_pos D.hX_width D.hlr₀ D.hrd₀ D.hdl₀ (.right j)
  have h0 : switchArc D j 0 = (D.F (.right j)).atAngle (D.l (.right j)) := by
    rw [switchArc_eq_atAngle, switchArcAngle_zero_even D hj]
  have h1 : switchArc D j 1 = (D.F (.right j)).atAngle (D.r (.right j)) := by
    rw [switchArc_eq_atAngle, switchArcAngle_one_even D hj]
  have hne : (D.F (.right j)).atAngle (D.l (.right j)) ≠ (D.F (.right j)).atAngle (D.r (.right j)) :=
    (D.F (.right j)).atAngle_ne_of_lt hord.1 (hord.2.1.trans hord.2.2)
  exact ⟨h0, h1, by rw [h0]; exact hne, by rw [h1]; exact hne.symm⟩

/-- 奇数层两端翻转核验：`t = 0` 翻转至右端 `r` 且 `≠ l`；`t = 1` 翻转至左端 `l` 且 `≠ r`。 -/
theorem odd_switch_endpoints_flipped (D : RealConfigJointData) {j : ℕ} (hj : Odd j) :
    switchArc D j 0 = (D.F (.right j)).atAngle (D.r (.right j)) ∧
    switchArc D j 1 = (D.F (.right j)).atAngle (D.l (.right j)) ∧
    switchArc D j 0 ≠ (D.F (.right j)).atAngle (D.l (.right j)) ∧
    switchArc D j 1 ≠ (D.F (.right j)).atAngle (D.r (.right j)) := by
  have hord := realArc_order D.g D.hX_pos D.hX_width D.hlr₀ D.hrd₀ D.hdl₀ (.right j)
  have h0 : switchArc D j 0 = (D.F (.right j)).atAngle (D.r (.right j)) := by
    rw [switchArc_eq_atAngle, switchArcAngle_zero_odd D hj]
  have h1 : switchArc D j 1 = (D.F (.right j)).atAngle (D.l (.right j)) := by
    rw [switchArc_eq_atAngle, switchArcAngle_one_odd D hj]
  have hne : (D.F (.right j)).atAngle (D.l (.right j)) ≠ (D.F (.right j)).atAngle (D.r (.right j)) :=
    (D.F (.right j)).atAngle_ne_of_lt hord.1 (hord.2.1.trans hord.2.2)
  exact ⟨h0, h1, by rw [h0]; exact hne.symm, by rw [h1]; exact hne⟩

/-- 中央圆弧 `c` 角参数与两端核验：`t = 0 ↦ π/2 ∈ (l, r)`，`t = 1 ↦ π/2 - 2X = l`（递减），且两端互异。 -/
theorem centralArc_eq_cArc (D : RealConfigJointData) (t : ℝ) :
    centralArc D t = cArc D.X t :=
  centralCircle_atAngle_eq_cArc D.F_c D.hc_center D.hc_r D.X t

theorem centralArcAngle_strictAnti (D : RealConfigJointData) {s t : ℝ} (hst : s < t) :
    centralArcAngle D t < centralArcAngle D s := by
  unfold centralArcAngle
  nlinarith [D.hX_pos]

theorem centralArcAngle_mem_Icc (D : RealConfigJointData) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    centralArcAngle D t ∈ Icc (D.l .center) (D.r .center) := by
  change Real.pi / 2 - 2 * D.X * t ∈ Icc (Real.pi / 2 - 2 * D.X) (Real.pi / 2 + 2 * D.X)
  constructor <;> nlinarith [D.hX_pos, ht.1, ht.2]

theorem centralArc_endpoints (D : RealConfigJointData) :
    centralArc D 0 = (D.F .center).atAngle (Real.pi / 2) ∧
    centralArc D 1 = (D.F .center).atAngle (D.l .center) ∧
    centralArc D 0 ≠ centralArc D 1 := by
  have hord := realArc_order D.g D.hX_pos D.hX_width D.hlr₀ D.hrd₀ D.hdl₀ .center
  have h0 : centralArc D 0 = (D.F .center).atAngle (Real.pi / 2) := by
    change D.F_c.atAngle (Real.pi / 2 - 2 * D.X * 0) = D.F_c.atAngle (Real.pi / 2)
    congr 1; ring
  have h1 : centralArc D 1 = (D.F .center).atAngle (D.l .center) := by
    change D.F_c.atAngle (Real.pi / 2 - 2 * D.X * 1) = D.F_c.atAngle (Real.pi / 2 - 2 * D.X)
    congr 1; ring
  have hlt : D.l .center < Real.pi / 2 := by
    change Real.pi / 2 - 2 * D.X < Real.pi / 2; linarith [D.hX_pos]
  have hlt2 : Real.pi / 2 < D.l .center + 2 * Real.pi := by
    change Real.pi / 2 < Real.pi / 2 - 2 * D.X + 2 * Real.pi; linarith [D.hX_width]
  have hne : (D.F .center).atAngle (D.l .center) ≠ (D.F .center).atAngle (Real.pi / 2) :=
    (D.F .center).atAngle_ne_of_lt hlt hlt2
  exact ⟨h0, h1, by rw [h0, h1]; exact hne.symm⟩

/-! ### 7 个基点与各自圆弧端点的精确恒等 -/

theorem ptB_eq_switch0_zero (D : RealConfigJointData) : ptB D = switchArc D 0 0 := by
  simp [ptB, switchArc, switch0Angle, simIter_zero]

theorem ptW0_eq_switch0_one (D : RealConfigJointData) : ptW0 D = switchArc D 0 1 := by
  simp [ptW0, switchArc, switch0Angle, simIter_zero]

theorem ptU_eq_switch1_zero (D : RealConfigJointData) : ptU D = switchArc D 1 0 := by
  simp [ptU, ptB, switchArc, switch0Angle]

theorem ptW1_eq_switch1_one (D : RealConfigJointData) : ptW1 D = switchArc D 1 1 := by
  simp [ptW1, ptW0, switchArc, switch0Angle]

theorem ptR0_eq_switch2_zero (D : RealConfigJointData) : ptR0 D = switchArc D 2 0 := by
  simp [ptR0, ptB, switchArc, switch0Angle]

theorem ptR1_eq_switch3_zero (D : RealConfigJointData) : ptR1 D = switchArc D 3 0 := by
  simp [ptR1, ptB, switchArc, switch0Angle]

/-! ## 第二部分：由真实圆弧参数顺序和已有 `Spokes` 经 `Fans.fan_pair` 导出 `CellOK` 点态结论 -/

/-- 通用核心桥接：若曲线 `γ` 与基点 `base` 通过真实角参数 `θ` 与 `θ_base` 落在图卡
    `D.F idx` 的 `[l, r]` 内，且 `t ∈ dom` 时 `t = t_seam → γ t = base` 与 `t ≠ t_seam → θ t ≠ θ_base`，
    则仅由已有 `Spokes` 经 `Fans.fan_pair` 即可导出：
    1. `∀ t ∈ dom, t ≠ t_seam → Barrier T' (γ t) base`（逐点障碍）；
    2. `∀ t ∈ dom, ∀ s v, Support K_set (γ t) base s v → dist (γ t) base < |h base - h (γ t)| → tag (γ t) base`；
    3. `CellOK K_set tag h (γ '' dom) {base}`。 -/
theorem seam_of_spokes_fan_pair (D : RealConfigJointData)
    {K_set : Set P} {T' : ℕ → Mesh} {tag : P → P → Prop} {h : P → ℝ}
    (idx : RealConfigIdx)
    {γ : ℝ → P} {θ : ℝ → ℝ} {dom : Set ℝ} {t_seam : ℝ} {base : P} {θ_base : ℝ}
    (hsp : Spokes T' (D.F idx) (D.l idx) (D.r idx) (D.apex idx))
    (htag : ∀ x y, Barrier T' x y → tag x y)
    (hγ_eq : ∀ t ∈ dom, γ t = (D.F idx).atAngle (θ t))
    (hθ_mem : ∀ t ∈ dom, θ t ∈ Icc (D.l idx) (D.r idx))
    (hbase_eq : base = (D.F idx).atAngle θ_base)
    (hθb_mem : θ_base ∈ Icc (D.l idx) (D.r idx))
    (hseam_pt : t_seam ∈ dom → γ t_seam = base)
    (hne_angle : ∀ t ∈ dom, t ≠ t_seam → θ t ≠ θ_base) :
    (∀ t ∈ dom, t ≠ t_seam → Barrier T' (γ t) base) ∧
    CellOK K_set tag h (γ '' dom) {base} := by
  have hord := realArc_order D.g D.hX_pos D.hX_width D.hlr₀ D.hrd₀ D.hdl₀ idx
  have hbar : ∀ t ∈ dom, t ≠ t_seam → Barrier T' (γ t) base := by
    intro t ht hne
    rw [hγ_eq t ht, hbase_eq]
    exact fan_pair hsp hord.2.1 hord.2.2 (hθ_mem t ht) hθb_mem (hne_angle t ht hne)
  have hcell : CellOK K_set tag h (γ '' dom) {base} := by
    rintro p ⟨t, ht, rfl⟩ q hq s v _ gap
    rw [mem_singleton_iff] at hq; subst hq
    by_cases hteq : t = t_seam
    · subst hteq
      rw [hseam_pt ht] at gap
      simp at gap
    · exact htag _ _ (hbar t ht hteq)
  exact ⟨hbar, hcell⟩

/-- 通用换向圆弧基点接缝定理（同时覆盖 `j` 偶/奇与 `t_seam ∈ {0, 1}`，以及任意子域 `dom ⊆ [0, 1]`）。 -/
theorem switchArc_seam_of_spokes (D : RealConfigJointData)
    {K_set : Set P} {T' : ℕ → Mesh} {tag : P → P → Prop} {h : P → ℝ}
    (j : ℕ) {dom : Set ℝ} {t_seam : ℝ}
    (hdom : dom ⊆ Icc (0 : ℝ) 1) (ht_seam : t_seam ∈ Icc (0 : ℝ) 1)
    (hsp : Spokes T' (D.F (.right j)) (D.l (.right j)) (D.r (.right j)) (D.apex (.right j)))
    (htag : ∀ x y, Barrier T' x y → tag x y) :
    (∀ t ∈ dom, t ≠ t_seam → Barrier T' (switchArc D j t) (switchArc D j t_seam)) ∧
    CellOK K_set tag h (switchArc D j '' dom) {switchArc D j t_seam} :=
  seam_of_spokes_fan_pair D (.right j) hsp htag
    (fun t _ => switchArc_eq_atAngle D j t)
    (fun _ ht => switchArcAngle_mem_Icc D j (hdom ht))
    (switchArc_eq_atAngle D j t_seam)
    (switchArcAngle_mem_Icc D j ht_seam)
    (fun _ => rfl)
    (fun _ _ hne heq => hne (switchArcAngle_injective D j heq))

/-! ## 第三部分：7 个同圆基点接缝的逐项实例化（保留精确 `pair_id` 与截断域） -/

/-- **`pair_id = 11` (`00`/`front`, `c × C`, `.center`, `t ∈ [0, 1]`, `t_seam = 1`)**：
    - `t = 1`：`centralArc D 1 = ptC D`（同点平凡闭合）；
    - `t ∈ [0, 1)`：`centralArcAngle D t ∈ (l, π/2] ⊆ [l, r]`，经 `fan_pair` 导出 `Barrier T' (centralArc D t) (ptC D)`。 -/
theorem pair11_c_C_cellOK (D : RealConfigJointData)
    {K_set : Set P} {T' : ℕ → Mesh} {tag : P → P → Prop} {h : P → ℝ}
    (hsp : Spokes T' (D.F .center) (D.l .center) (D.r .center) (D.apex .center))
    (htag : ∀ x y, Barrier T' x y → tag x y) :
    (∀ t ∈ Icc (0 : ℝ) 1, t ≠ 1 → Barrier T' (centralArc D t) (ptC D)) ∧
    CellOK K_set tag h (centralArc D '' Icc (0 : ℝ) 1) {ptC D} := by
  refine seam_of_spokes_fan_pair D .center hsp htag
    (fun _ _ => rfl)
    (fun t ht => centralArcAngle_mem_Icc D ht)
    rfl
    (centralArcAngle_mem_Icc D ⟨zero_le_one, le_rfl⟩)
    (fun _ => rfl)
    (fun t ht hne => ?_)
  have hlt : t < 1 := lt_of_le_of_ne ht.2 hne
  exact (centralArcAngle_strictAnti D hlt).ne'

/-- **`pair_id = 75` (`00`/`front`, `a0 × B`, `.right 0`, 偶, `t ∈ [0, 1]`, `t_seam = 0`)**：
    `ptB D = switchArc D 0 0 = (D.F (.right 0)).atAngle (D.l (.right 0))`。 -/
theorem pair75_a0_B_cellOK (D : RealConfigJointData)
    {K_set : Set P} {T' : ℕ → Mesh} {tag : P → P → Prop} {h : P → ℝ}
    (hsp : Spokes T' (D.F (.right 0)) (D.l (.right 0)) (D.r (.right 0)) (D.apex (.right 0)))
    (htag : ∀ x y, Barrier T' x y → tag x y) :
    (∀ t ∈ Icc (0 : ℝ) 1, t ≠ 0 → Barrier T' (switchArc D 0 t) (ptB D)) ∧
    CellOK K_set tag h (switchArc D 0 '' Icc (0 : ℝ) 1) {ptB D} := by
  rw [ptB_eq_switch0_zero]
  exact switchArc_seam_of_spokes D 0 Subset.rfl ⟨le_rfl, zero_le_one⟩ hsp htag

/-- **`pair_id = 78` (`00`/`front`, `a0 × W0`, `.right 0`, 偶, `t ∈ [0, 1]`, `t_seam = 1`)**：
    `ptW0 D = switchArc D 0 1 = (D.F (.right 0)).atAngle (D.r (.right 0))`。 -/
theorem pair78_a0_W0_cellOK (D : RealConfigJointData)
    {K_set : Set P} {T' : ℕ → Mesh} {tag : P → P → Prop} {h : P → ℝ}
    (hsp : Spokes T' (D.F (.right 0)) (D.l (.right 0)) (D.r (.right 0)) (D.apex (.right 0)))
    (htag : ∀ x y, Barrier T' x y → tag x y) :
    (∀ t ∈ Icc (0 : ℝ) 1, t ≠ 1 → Barrier T' (switchArc D 0 t) (ptW0 D)) ∧
    CellOK K_set tag h (switchArc D 0 '' Icc (0 : ℝ) 1) {ptW0 D} := by
  rw [ptW0_eq_switch0_one]
  exact switchArc_seam_of_spokes D 0 Subset.rfl ⟨zero_le_one, le_rfl⟩ hsp htag

/-- **`pair_id = 131` (`00`/`front`, `a1_L0 × U`, `.right 1`, 奇翻转, `t ∈ [0, 16618139/16777216]`, `t_seam = 0`)**：
    奇层翻转下 `ptU D = switchArc D 1 0 = (D.F (.right 1)).atAngle (D.r (.right 1))`（落在右端 `r`）。 -/
theorem pair131_a1L0_U_cellOK (D : RealConfigJointData)
    {K_set : Set P} {T' : ℕ → Mesh} {tag : P → P → Prop} {h : P → ℝ}
    (hsp : Spokes T' (D.F (.right 1)) (D.l (.right 1)) (D.r (.right 1)) (D.apex (.right 1)))
    (htag : ∀ x y, Barrier T' x y → tag x y) :
    let dom131 : Set ℝ := Icc (0 : ℝ) (16618139 / 16777216)
    ptU D = (D.F (.right 1)).atAngle (D.r (.right 1)) ∧
    (∀ t ∈ dom131, t ≠ 0 → Barrier T' (switchArc D 1 t) (ptU D)) ∧
    CellOK K_set tag h (switchArc D 1 '' dom131) {ptU D} := by
  intro dom131
  have hend : ptU D = (D.F (.right 1)).atAngle (D.r (.right 1)) := by
    rw [ptU_eq_switch1_zero]
    exact (odd_switch_endpoints_flipped D (by decide : Odd 1)).1
  have hsub : dom131 ⊆ Icc (0 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans (by norm_num)⟩
  rw [ptU_eq_switch1_zero]
  exact ⟨by rwa [← ptU_eq_switch1_zero],
    switchArc_seam_of_spokes D 1 hsub ⟨le_rfl, zero_le_one⟩ hsp htag⟩

/-- **`pair_id = 165` (`00`/`front`, `a2_L0 × R0`, `.right 2`, 偶, `t ∈ [0, 11608025/16777216]`, `t_seam = 0`)**：
    偶层 `ptR0 D = switchArc D 2 0 = (D.F (.right 2)).atAngle (D.l (.right 2))`（落在左端 `l`）。 -/
theorem pair165_a2L0_R0_cellOK (D : RealConfigJointData)
    {K_set : Set P} {T' : ℕ → Mesh} {tag : P → P → Prop} {h : P → ℝ}
    (hsp : Spokes T' (D.F (.right 2)) (D.l (.right 2)) (D.r (.right 2)) (D.apex (.right 2)))
    (htag : ∀ x y, Barrier T' x y → tag x y) :
    let dom165 : Set ℝ := Icc (0 : ℝ) (11608025 / 16777216)
    ptR0 D = (D.F (.right 2)).atAngle (D.l (.right 2)) ∧
    (∀ t ∈ dom165, t ≠ 0 → Barrier T' (switchArc D 2 t) (ptR0 D)) ∧
    CellOK K_set tag h (switchArc D 2 '' dom165) {ptR0 D} := by
  intro dom165
  have hend : ptR0 D = (D.F (.right 2)).atAngle (D.l (.right 2)) := by
    rw [ptR0_eq_switch2_zero]
    exact (even_switch_endpoints D (by decide : Even 2)).1
  have hsub : dom165 ⊆ Icc (0 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans (by norm_num)⟩
  rw [ptR0_eq_switch2_zero]
  exact ⟨by rwa [← ptR0_eq_switch2_zero],
    switchArc_seam_of_spokes D 2 hsub ⟨le_rfl, zero_le_one⟩ hsp htag⟩

/-- **`pair_id = 604` (`11`/`body`, `a1_L1 × W1`, `.right 1`, 奇翻转, `t ∈ [8309069/8388608, 1]`, `t_seam = 1`)**：
    奇层翻转下 `ptW1 D = switchArc D 1 1 = (D.F (.right 1)).atAngle (D.l (.right 1))`（落在左端 `l`）。 -/
theorem pair604_a1L1_W1_cellOK (D : RealConfigJointData)
    {K_set : Set P} {T' : ℕ → Mesh} {tag : P → P → Prop} {h : P → ℝ}
    (hsp : Spokes T' (D.F (.right 1)) (D.l (.right 1)) (D.r (.right 1)) (D.apex (.right 1)))
    (htag : ∀ x y, Barrier T' x y → tag x y) :
    let dom604 : Set ℝ := Icc (8309069 / 8388608 : ℝ) 1
    ptW1 D = (D.F (.right 1)).atAngle (D.l (.right 1)) ∧
    (∀ t ∈ dom604, t ≠ 1 → Barrier T' (switchArc D 1 t) (ptW1 D)) ∧
    CellOK K_set tag h (switchArc D 1 '' dom604) {ptW1 D} := by
  intro dom604
  have hend : ptW1 D = (D.F (.right 1)).atAngle (D.l (.right 1)) := by
    rw [ptW1_eq_switch1_one]
    exact (odd_switch_endpoints_flipped D (by decide : Odd 1)).2.1
  have hsub : dom604 ⊆ Icc (0 : ℝ) 1 := fun t ht => ⟨(by norm_num : (0 : ℝ) ≤ 8309069 / 8388608).trans ht.1, ht.2⟩
  rw [ptW1_eq_switch1_one]
  exact ⟨by rwa [← ptW1_eq_switch1_one],
    switchArc_seam_of_spokes D 1 hsub ⟨zero_le_one, le_rfl⟩ hsp htag⟩

/-- **`pair_id = 652` (`11`/`body`, `a3_L1 × R1`, `.right 3`, 奇翻转, `t ∈ [0, 11608025/16777216]`, `t_seam = 0`)**：
    奇层翻转下 `ptR1 D = switchArc D 3 0 = (D.F (.right 3)).atAngle (D.r (.right 3))`（落在右端 `r`）。 -/
theorem pair652_a3L1_R1_cellOK (D : RealConfigJointData)
    {K_set : Set P} {T' : ℕ → Mesh} {tag : P → P → Prop} {h : P → ℝ}
    (hsp : Spokes T' (D.F (.right 3)) (D.l (.right 3)) (D.r (.right 3)) (D.apex (.right 3)))
    (htag : ∀ x y, Barrier T' x y → tag x y) :
    let dom652 : Set ℝ := Icc (0 : ℝ) (11608025 / 16777216)
    ptR1 D = (D.F (.right 3)).atAngle (D.r (.right 3)) ∧
    (∀ t ∈ dom652, t ≠ 0 → Barrier T' (switchArc D 3 t) (ptR1 D)) ∧
    CellOK K_set tag h (switchArc D 3 '' dom652) {ptR1 D} := by
  intro dom652
  have hend : ptR1 D = (D.F (.right 3)).atAngle (D.r (.right 3)) := by
    rw [ptR1_eq_switch3_zero]
    exact (odd_switch_endpoints_flipped D (by decide : Odd 3)).1
  have hsub : dom652 ⊆ Icc (0 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans (by norm_num)⟩
  rw [ptR1_eq_switch3_zero]
  exact ⟨by rwa [← ptR1_eq_switch3_zero],
    switchArc_seam_of_spokes D 3 hsub ⟨le_rfl, zero_le_one⟩ hsp htag⟩

/-- `a1_L0`（`#131`）与 `a1_L1`（`#604`）截断域无缝交叠覆盖整个 `[0, 1]`（交叠宽 `2^-24`）。 -/
theorem a1_L0_L1_dom_cover :
    Icc (0 : ℝ) (16618139 / 16777216) ∪ Icc (8309069 / 8388608 : ℝ) 1 = Icc (0 : ℝ) 1 := by
  ext t
  simp only [mem_union, mem_Icc]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, h2.trans (by norm_num)⟩
    · exact ⟨(by norm_num : (0 : ℝ) ≤ 8309069 / 8388608).trans h1, h2⟩
  · rintro ⟨h1, h2⟩
    by_cases h : t ≤ 16618139 / 16777216
    · exact Or.inl ⟨h1, h⟩
    · exact Or.inr ⟨by linarith, h2⟩

/-- **与 `R.limitSet` 的合流引理**：将上述任一基点接缝 `CellOK` 与 `l ∈ ℕ` 处的 `hnat`
    直接合并为 `CellOK K_set tag h (γ '' dom) R.limitSet`（不混淆 `l = ∞` 与 `l ∈ ℕ`）。 -/
theorem seam_cellOK_limitSet_of_base {K_set : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {γ : ℝ → P} {dom : Set ℝ} (R : GeoRay)
    (hbase : CellOK K_set tag h (γ '' dom) {R.base})
    (hnat : ∀ t ∈ dom, ∀ l : ℕ, Passed K_set tag h (γ t) (R.pt l)) :
    CellOK K_set tag h (γ '' dom) R.limitSet :=
  cellOK_of_insert_right hbase <| cellOK_of_passed <| by
    rintro _ ⟨t, ht, rfl⟩ _ ⟨l, rfl⟩
    exact hnat t ht l

/-! ## 第四部分：7 条 `pair_id` 与 `CoverageLedger` / `Lean13G.reduced39` 的内核核验 -/

/-- 7 条同圆基点接缝的完整 `pair_id` 列表。 -/
def seam7Ids : List Nat := [11, 75, 78, 131, 165, 604, 652]

/-- 内核核验：`seam7Ids` 严格等于 `Lean13G.reduced39` 中全部 `r12kSpokesLocalSeamInf` 项的 `pairId`。 -/
theorem seam7Ids_eq_reduced39 :
    seam7Ids =
      (reduced39.filter (fun e => e.branch == .r12kSpokesLocalSeamInf)).map (fun e => e.pairId) := by
  decide

/-- 内核核验：7 条 `pair_id` 无重复，在 `CoverageLedger` 中均存在且分类为 `arcLocalRaySeam`，
    其中 `frontSetK` 5 条（`11, 75, 78, 131, 165`）、`bodySetPool` 2 条（`604, 652`）且后者双端 `inPool = true`。 -/
theorem seam7Ids_ledger_check :
    seam7Ids.length = 7 ∧
    seam7Ids.Nodup ∧
    seam7Ids.all (fun pid =>
      match ledgerLookup pid with
      | some tp => tp.pairClass == .arcLocalRaySeam
      | none => false) = true ∧
    ([604, 652] : List Nat).all (fun pid =>
      match ledgerLookup pid with
      | some tp => (tp.expectedScope == .bodySetPool) && tp.bothInPool
      | none => false) = true := by
  decide

/-! ## 公理审计 (`#print axioms`) -/

#print axioms switch0Angle_eq_fans_py
#print axioms right_arc_params_even
#print axioms right_arc_params_odd
#print axioms switchArc_eq_atAngle_even
#print axioms switchArc_eq_atAngle_odd
#print axioms switchArc_eq_atAngle
#print axioms switchArcAngle_strictMono_even
#print axioms switchArcAngle_strictAnti_odd
#print axioms switchArcAngle_injective
#print axioms switchArcAngle_mem_Icc
#print axioms even_switch_endpoints
#print axioms odd_switch_endpoints_flipped
#print axioms centralArc_eq_cArc
#print axioms centralArcAngle_strictAnti
#print axioms centralArcAngle_mem_Icc
#print axioms centralArc_endpoints
#print axioms seam_of_spokes_fan_pair
#print axioms switchArc_seam_of_spokes
#print axioms pair11_c_C_cellOK
#print axioms pair75_a0_B_cellOK
#print axioms pair78_a0_W0_cellOK
#print axioms pair131_a1L0_U_cellOK
#print axioms pair165_a2L0_R0_cellOK
#print axioms pair604_a1L1_W1_cellOK
#print axioms pair652_a3L1_R1_cellOK
#print axioms a1_L0_L1_dom_cover
#print axioms seam_cellOK_limitSet_of_base
#print axioms seam7Ids_eq_reduced39
#print axioms seam7Ids_ledger_check

end
end Lean14B
end DT
