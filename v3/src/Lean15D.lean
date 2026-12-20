import Strict
import UpperRedTeam

/-!
# Lean15D：严格链（`StrictRun` / `DiskData`）到饱和势函数（`UpperRedTeam.SatDisk`）的单圆几何桥接

本模块针对 `Delaunay.tex` 第 5 节（L216–238, L270–279）、`Lean05/Lean/{Arc,Geometry,Coincident,Restore,Ordinate,Strict}.lean`
与 `UpperRedTeam.lean` 中的 `SatDisk`、`same_sign_interpolation_domain`、`potential_telescope_upper_bound`，
在独立命名空间 `DT.Lean15D` 下完成：

1. **由实际圆盘参数 `DiskData.u, v` 直接定义并导出论文 §5 的门角与几何字段**
   （`phiIn`, `phiOut`, `halfIn`, `halfOut`, `gIn`, `gOut`, `yIn`, `yOut`），
   无任何额外几何假设即证明极坐标表示、门中点、法向正交性、半门长 `r * sin α = toll / 2` 与
   平均轨长 `r * (b - a) = (rail true + rail false) / 2`；
2. **由 `SplitGate` 严格推出非退化角域与符号**：
   `0 < r`、`0 < d.a < π`、`0 < half < π`、`-(π/2) < φ < π/2`、`-(π/2) < g < π/2`、
   `0 < r * sin α * cos g` 与 `|y| < 1`；
3. **首尾虚拟门（`resetLeft` / `resetRight`）的精确角参数、水平位移及单侧极限 `y → ∓1`**（`Filter.Tendsto`）；
4. **`Z_inv` 不变量、`θ = g + sin α` 守恒与单圆 `SatDisk` 构造**：
   证明 `Z_inv = signVal σ * cos d.a`（恒沿圆盘守恒）、同号平衡推出 `g_in + sin b = g_out + sin a`、
   直接放电 `UpperRedTeam.same_sign_interpolation_domain` 全部前提（并覆盖含虚拟门的首末盘开区间 `(a, b)`）；
5. **换号（`+ → -` 与 `- → +`）单圆接触界与 `λ` 高度恒等式**，以及相邻门接缝（`r₁ sin a₁ = r₂ sin b₂`,
   `g₁ = g₂`, `y₁ = y₂`, `a₁ < b₂`, 水平圆心差 `(r₁ cos a₁ - r₂ cos b₂) cos g = d₂.x - d₁.x`）；
6. **负测试与反例**：退化 `r = 0` 不能构造 `SatDisk`；内门反号时 `θ = g + sin α` 严格不守恒。

说明：本模块**不**假设整套 `SatDisk`，**不**假设 `Proposition sat`（平衡饱和标签的存在性），
也**不**涉及外部数值证书 `K` 的单调性 (i)/(ii)/(iii)。
-/

namespace DT.Lean15D

open Real Filter Topology
open scoped RealInnerProductSpace
open DT.Ladder
open DelaunayLean.ExactUpper
open DT.UpperRedTeam

noncomputable section

/-! ## 1. 符号与由 `DiskData` 导出的门角 / 坐标定义 -/

/-- 饱和门符号 `σ : Bool` 对应的实数 `±1`（`true ↦ +1`, `false ↦ -1`）。 -/
def signVal (σ : Bool) : ℝ := if σ then 1 else -1

@[simp] theorem signVal_true : signVal true = 1 := rfl
@[simp] theorem signVal_false : signVal false = -1 := rfl

theorem signVal_sq (σ : Bool) : signVal σ ^ 2 = 1 := by
  cases σ <;> norm_num [signVal]

theorem abs_signVal (σ : Bool) : |signVal σ| = 1 := by
  cases σ <;> norm_num [signVal]

theorem signVal_ne_zero (σ : Bool) : signVal σ ≠ 0 := by
  cases σ <;> norm_num [signVal]

@[simp] theorem cos_signVal_mul (σ : Bool) (φ : ℝ) : cos (signVal σ * φ) = cos φ := by
  cases σ <;> simp [signVal]

@[simp] theorem sin_signVal_mul (σ : Bool) (φ : ℝ) : sin (signVal σ * φ) = signVal σ * sin φ := by
  cases σ <;> simp [signVal]

/-- 门中点 `M = (s true + s false) / 2`。 -/
def gateMid (s : Sites) : P := (1 / 2 : ℝ) • (s true + s false)

/-- 方向角 `φ` 对应的前向单位法向量 `(cos φ, sin φ)`。 -/
def normalOf (φ : ℝ) : P := xy (cos φ) (sin φ)

/-- 与 `normalOf φ` 垂直、指向上方的单位切向量 `(-sin φ, cos φ)`。 -/
def tangentOf (φ : ℝ) : P := xy (-sin φ) (cos φ)

/-- 入口门的前向法向角 `φ_in = (u false - u true) / 2`。 -/
def phiIn {p q : Sites} (d : DiskData p q) : ℝ := (d.u false - d.u true) / 2

/-- 出口门的前向法向角 `φ_out = (v false - v true) / 2`。 -/
def phiOut {p q : Sites} (d : DiskData p q) : ℝ := (d.v false - d.v true) / 2

/-- 入口门半角 `b = (π - u true - u false) / 2`（对应 `SatDisk.b`）。 -/
def halfIn {p q : Sites} (d : DiskData p q) : ℝ := (π - d.u true - d.u false) / 2

/-- 出口门半角 `a = (π - v true - v false) / 2`（对应 `SatDisk.a`）。 -/
def halfOut {p q : Sites} (d : DiskData p q) : ℝ := (π - d.v true - d.v false) / 2

/-- 入口带符号相位 `g_in = σ_in * φ_in`。 -/
def gIn (σ : Bool) {p q : Sites} (d : DiskData p q) : ℝ := signVal σ * phiIn d

/-- 出口带符号相位 `g_out = σ_out * φ_out`。 -/
def gOut (σ : Bool) {p q : Sites} (d : DiskData p q) : ℝ := signVal σ * phiOut d

/-- 论文 §5 的归一化高度（查询轴 `Y = 0`）：`y = σ * (0 - M_y) / (r * sin α * cos φ)`。 -/
def yFromPt (σ : Bool) (M : P) (r α φ : ℝ) : ℝ :=
  -signVal σ * M 1 / (r * sin α * cos φ)

/-- 入口门归一化高度 `y_in`。 -/
def yIn (σ : Bool) {p q : Sites} (d : DiskData p q) : ℝ :=
  yFromPt σ (gateMid p) d.r (halfIn d) (phiIn d)

/-- 出口门归一化高度 `y_out`。 -/
def yOut (σ : Bool) {p q : Sites} (d : DiskData p q) : ℝ :=
  yFromPt σ (gateMid q) d.r (halfOut d) (phiOut d)

/-- 单个圆盘在 `σ_in, σ_out` 下的平衡残差 `r * (φ_out - φ_in) + ℓ_out - ℓ_in`。 -/
def diskBalanceResidual (σ_in σ_out : Bool) {p q : Sites} (d : DiskData p q) : ℝ :=
  d.r * (phiOut d - phiIn d) +
    signVal σ_out * d.r * sin (halfOut d) -
    signVal σ_in * d.r * sin (halfIn d)

/-! ## 2. 由 `DiskData` 直接推导的精确门几何与轨长恒等式 -/

private lemma angle_top_in {p q : Sites} (d : DiskData p q) :
    phiIn d + halfIn d = π / 2 - d.u true := by
  unfold phiIn halfIn; ring

private lemma angle_bot_in {p q : Sites} (d : DiskData p q) :
    phiIn d - halfIn d = -(π / 2) + d.u false := by
  unfold phiIn halfIn; ring

private lemma angle_top_out {p q : Sites} (d : DiskData p q) :
    phiOut d + halfOut d = π / 2 - d.v true := by
  unfold phiOut halfOut; ring

private lemma angle_bot_out {p q : Sites} (d : DiskData p q) :
    phiOut d - halfOut d = -(π / 2) + d.v false := by
  unfold phiOut halfOut; ring

/-- 入口上端点相对于圆心的极坐标表示。 -/
theorem start_top_eq_polar {p q : Sites} (d : DiskData p q) :
    p true - d.ctr = d.r • xy (cos (phiIn d + halfIn d)) (sin (phiIn d + halfIn d)) := by
  rw [d.start true, angle_top_in, cos_pi_div_two_sub, sin_pi_div_two_sub]
  apply PiLp.ext; intro i; fin_cases i
  · simp [xyArc, DiskData.ctr, radian, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  · simp [xyArc, DiskData.ctr, radian, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- 入口下端点相对于圆心的极坐标表示。 -/
theorem start_bot_eq_polar {p q : Sites} (d : DiskData p q) :
    p false - d.ctr = d.r • xy (cos (phiIn d - halfIn d)) (sin (phiIn d - halfIn d)) := by
  have hc : cos (-(π / 2) + d.u false) = sin (d.u false) := by
    rw [show -(π / 2) + d.u false = d.u false - π / 2 by ring, cos_sub_pi_div_two]
  have hs : sin (-(π / 2) + d.u false) = -cos (d.u false) := by
    rw [show -(π / 2) + d.u false = d.u false - π / 2 by ring, sin_sub_pi_div_two]
  rw [d.start false, angle_bot_in, hc, hs]
  apply PiLp.ext; intro i; fin_cases i
  · simp [xyArc, DiskData.ctr, radian, cos_pi_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  · simp [xyArc, DiskData.ctr, radian, cos_pi_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- 出口上端点相对于圆心的极坐标表示。 -/
theorem stop_top_eq_polar {p q : Sites} (d : DiskData p q) :
    q true - d.ctr = d.r • xy (cos (phiOut d + halfOut d)) (sin (phiOut d + halfOut d)) := by
  rw [d.stop true, angle_top_out, cos_pi_div_two_sub, sin_pi_div_two_sub]
  apply PiLp.ext; intro i; fin_cases i
  · simp [xyArc, DiskData.ctr, radian, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  · simp [xyArc, DiskData.ctr, radian, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- 出口下端点相对于圆心的极坐标表示。 -/
theorem stop_bot_eq_polar {p q : Sites} (d : DiskData p q) :
    q false - d.ctr = d.r • xy (cos (phiOut d - halfOut d)) (sin (phiOut d - halfOut d)) := by
  have hc : cos (-(π / 2) + d.v false) = sin (d.v false) := by
    rw [show -(π / 2) + d.v false = d.v false - π / 2 by ring, cos_sub_pi_div_two]
  have hs : sin (-(π / 2) + d.v false) = -cos (d.v false) := by
    rw [show -(π / 2) + d.v false = d.v false - π / 2 by ring, sin_sub_pi_div_two]
  rw [d.stop false, angle_bot_out, hc, hs]
  apply PiLp.ext; intro i; fin_cases i
  · simp [xyArc, DiskData.ctr, radian, cos_pi_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  · simp [xyArc, DiskData.ctr, radian, cos_pi_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- 入口门中点精确公式：`M_in = O + r * cos b * n(φ_in)`。 -/
theorem gateMid_start_eq {p q : Sites} (d : DiskData p q) :
    gateMid p = d.ctr + (d.r * cos (halfIn d)) • normalOf (phiIn d) := by
  have ht := start_top_eq_polar d
  have hb := start_bot_eq_polar d
  apply PiLp.ext; intro i
  have hti := congrArg (fun v : P => v i) ht
  have hbi := congrArg (fun v : P => v i) hb
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hti hbi
  simp only [gateMid, normalOf, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  fin_cases i
  · simp only [Fin.zero_eta, xy0] at hti hbi ⊢
    rw [cos_add] at hti
    rw [cos_sub] at hbi
    linarith
  · simp only [Fin.mk_one, xy1] at hti hbi ⊢
    rw [sin_add] at hti
    rw [sin_sub] at hbi
    linarith

/-- 出口门中点精确公式：`M_out = O + r * cos a * n(φ_out)`。 -/
theorem gateMid_stop_eq {p q : Sites} (d : DiskData p q) :
    gateMid q = d.ctr + (d.r * cos (halfOut d)) • normalOf (phiOut d) := by
  have ht := stop_top_eq_polar d
  have hb := stop_bot_eq_polar d
  apply PiLp.ext; intro i
  have hti := congrArg (fun v : P => v i) ht
  have hbi := congrArg (fun v : P => v i) hb
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hti hbi
  simp only [gateMid, normalOf, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  fin_cases i
  · simp only [Fin.zero_eta, xy0] at hti hbi ⊢
    rw [cos_add] at hti
    rw [cos_sub] at hbi
    linarith
  · simp only [Fin.mk_one, xy1] at hti hbi ⊢
    rw [sin_add] at hti
    rw [sin_sub] at hbi
    linarith

/-- 入口门弦向量：`p true - p false = 2 * r * sin b * t(φ_in)`。 -/
theorem chord_start_eq {p q : Sites} (d : DiskData p q) :
    p true - p false = (2 * d.r * sin (halfIn d)) • tangentOf (phiIn d) := by
  have ht := start_top_eq_polar d
  have hb := start_bot_eq_polar d
  apply PiLp.ext; intro i
  have hti := congrArg (fun v : P => v i) ht
  have hbi := congrArg (fun v : P => v i) hb
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hti hbi ⊢
  fin_cases i
  · simp only [Fin.zero_eta, tangentOf, xy0] at hti hbi ⊢
    rw [cos_add] at hti
    rw [cos_sub] at hbi
    linarith
  · simp only [Fin.mk_one, tangentOf, xy1] at hti hbi ⊢
    rw [sin_add] at hti
    rw [sin_sub] at hbi
    linarith

/-- 出口门弦向量：`q true - q false = 2 * r * sin a * t(φ_out)`。 -/
theorem chord_stop_eq {p q : Sites} (d : DiskData p q) :
    q true - q false = (2 * d.r * sin (halfOut d)) • tangentOf (phiOut d) := by
  have ht := stop_top_eq_polar d
  have hb := stop_bot_eq_polar d
  apply PiLp.ext; intro i
  have hti := congrArg (fun v : P => v i) ht
  have hbi := congrArg (fun v : P => v i) hb
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hti hbi ⊢
  fin_cases i
  · simp only [Fin.zero_eta, tangentOf, xy0] at hti hbi ⊢
    rw [cos_add] at hti
    rw [cos_sub] at hbi
    linarith
  · simp only [Fin.mk_one, tangentOf, xy1] at hti hbi ⊢
    rw [sin_add] at hti
    rw [sin_sub] at hbi
    linarith

/-- 入口门法向与门弦严格正交。 -/
theorem normal_perp_start {p q : Sites} (d : DiskData p q) :
    ⟪p true - p false, normalOf (phiIn d)⟫ = 0 := by
  rw [chord_start_eq, real_inner_smul_left]
  have horth : ⟪tangentOf (phiIn d), normalOf (phiIn d)⟫ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [tangentOf, normalOf]
    ring
  rw [horth, mul_zero]

/-- 出口门法向与门弦严格正交。 -/
theorem normal_perp_stop {p q : Sites} (d : DiskData p q) :
    ⟪q true - q false, normalOf (phiOut d)⟫ = 0 := by
  rw [chord_stop_eq, real_inner_smul_left]
  have horth : ⟪tangentOf (phiOut d), normalOf (phiOut d)⟫ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [tangentOf, normalOf]
    ring
  rw [horth, mul_zero]

/-- 入口门半角范围 `0 ≤ b ≤ π`。 -/
theorem halfIn_mem_Icc {p q : Sites} (d : DiskData p q) :
    0 ≤ halfIn d ∧ halfIn d ≤ π := by
  have ht_lo := d.lo true
  have ht_hi := (d.order true).trans (d.hi true)
  have hf_lo := d.lo false
  have hf_hi := (d.order false).trans (d.hi false)
  simp only [radian, ↓reduceIte, Bool.false_eq_true] at ht_lo ht_hi hf_lo hf_hi
  unfold halfIn
  constructor <;> linarith

/-- 出口门半角范围 `0 ≤ a ≤ π`。 -/
theorem halfOut_mem_Icc {p q : Sites} (d : DiskData p q) :
    0 ≤ halfOut d ∧ halfOut d ≤ π := by
  have ht_lo := (d.lo true).trans (d.order true)
  have ht_hi := d.hi true
  have hf_lo := (d.lo false).trans (d.order false)
  have hf_hi := d.hi false
  simp only [radian, ↓reduceIte, Bool.false_eq_true] at ht_lo ht_hi hf_lo hf_hi
  unfold halfOut
  constructor <;> linarith

/-- 入口半门长精确等于 `r * sin b`。 -/
theorem half_toll_start {p q : Sites} (d : DiskData p q) :
    toll p / 2 = d.r * sin (halfIn d) := by
  have ⟨h0, hpi⟩ := halfIn_mem_Icc d
  have hsn : 0 ≤ sin (halfIn d) := sin_nonneg_of_nonneg_of_le_pi h0 hpi
  have hnn : 0 ≤ 2 * d.r * sin (halfIn d) := mul_nonneg (mul_nonneg (by norm_num) d.hr) hsn
  have hdist : toll p = 2 * d.r * sin (halfIn d) := by
    unfold toll
    rw [dist_eq_norm, chord_start_eq, norm_smul, Real.norm_of_nonneg hnn]
    have htn : ‖tangentOf (phiIn d)‖ = 1 := by
      have hsq : ‖tangentOf (phiIn d)‖ ^ 2 = 1 := by
        rw [norm2]; simp [tangentOf]
        nlinarith [sin_sq_add_cos_sq (phiIn d)]
      exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp (by simpa using hsq)
    rw [htn, mul_one]
  linarith

/-- 出口半门长精确等于 `r * sin a`。 -/
theorem half_toll_stop {p q : Sites} (d : DiskData p q) :
    toll q / 2 = d.r * sin (halfOut d) := by
  have ⟨h0, hpi⟩ := halfOut_mem_Icc d
  have hsn : 0 ≤ sin (halfOut d) := sin_nonneg_of_nonneg_of_le_pi h0 hpi
  have hnn : 0 ≤ 2 * d.r * sin (halfOut d) := mul_nonneg (mul_nonneg (by norm_num) d.hr) hsn
  have hdist : toll q = 2 * d.r * sin (halfOut d) := by
    unfold toll
    rw [dist_eq_norm, chord_stop_eq, norm_smul, Real.norm_of_nonneg hnn]
    have htn : ‖tangentOf (phiOut d)‖ = 1 := by
      have hsq : ‖tangentOf (phiOut d)‖ ^ 2 = 1 := by
        rw [norm2]; simp [tangentOf]
        nlinarith [sin_sq_add_cos_sq (phiOut d)]
      exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp (by simpa using hsq)
    rw [htn, mul_one]
  linarith

/-- 上/下轨长与 `m = b - a`, `d = φ_out - φ_in` 的精确恒等式及单调不等式。 -/
theorem rail_costs_eq_mean_pm_d {p q : Sites} (d : DiskData p q) :
    d.cost.rail true = d.r * ((halfIn d - halfOut d) - (phiOut d - phiIn d)) ∧
    d.cost.rail false = d.r * ((halfIn d - halfOut d) + (phiOut d - phiIn d)) ∧
    (d.cost.rail true + d.cost.rail false) / 2 = d.r * (halfIn d - halfOut d) ∧
    halfOut d ≤ halfIn d ∧
    |phiOut d - phiIn d| ≤ halfIn d - halfOut d := by
  have ht := d.order true
  have hf := d.order false
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [DiskData.cost, halfIn, halfOut, phiIn, phiOut]; ring
  · simp only [DiskData.cost, halfIn, halfOut, phiIn, phiOut]; ring
  · simp only [DiskData.cost, halfIn, halfOut]; ring
  · unfold halfIn halfOut; linarith
  · rw [abs_le]; unfold halfIn halfOut phiIn phiOut; constructor <;> linarith

/-! ## 3. 由 `SplitGate` 推出严格非退化角域、符号与 `|y| < 1` -/

private lemma abs_lt_of_cos_gt {t α : ℝ} (ht : |t| ≤ α) (_hα : α ≤ π) (hc : cos α < cos t) :
    |t| < α := by
  by_contra hge
  push Not at hge
  have heq : |t| = α := le_antisymm ht hge
  have hce : cos t = cos α := by rw [← cos_abs t, heq]
  linarith

/-- 入口门为 `SplitGate` 时的全部严格角域、正性与 `|y_in| < 1` 结论。 -/
theorem split_start_angle_bounds {p q : Sites} (d : DiskData p q) (hp : SplitGate p) (σ : Bool) :
    0 < d.r ∧ 0 < d.a ∧ d.a < π ∧
    |d.u true| < d.a ∧ |d.u false| < π - d.a ∧
    0 < halfIn d ∧ halfIn d < π ∧
    -(π / 2) < phiIn d ∧ phiIn d < π / 2 ∧
    -(π / 2) < gIn σ d ∧ gIn σ d < π / 2 ∧
    0 < d.r * sin (halfIn d) * cos (gIn σ d) ∧
    |yIn σ d| < 1 := by
  have hr : 0 < d.r := by
    rcases d.hr.eq_or_lt with h0 | hlt
    · have hy := hp.1; rw [d.start true] at hy; simp [xyArc, ← h0] at hy
    · exact hlt
  have hct : cos d.a < cos (d.u true) := by
    have hy := hp.1; rw [d.start true] at hy
    simp only [xyArc, xy1, radian, ↓reduceIte, one_mul] at hy
    nlinarith
  have hcf : cos (π - d.a) < cos (d.u false) := by
    have hy := hp.2; rw [d.start false] at hy
    simp only [xyArc, xy1, radian, Bool.false_eq_true, ↓reduceIte] at hy
    nlinarith
  have hut_abs_le : |d.u true| ≤ d.a := by
    have h1 := d.lo true; have h2 := (d.order true).trans (d.hi true)
    simp only [radian, ↓reduceIte] at h1 h2
    exact abs_le.mpr ⟨h1, h2⟩
  have huf_abs_le : |d.u false| ≤ π - d.a := by
    have h1 := d.lo false; have h2 := (d.order false).trans (d.hi false)
    simp only [radian, Bool.false_eq_true] at h1 h2
    exact abs_le.mpr ⟨h1, h2⟩
  have hut_lt : |d.u true| < d.a := abs_lt_of_cos_gt hut_abs_le d.bound hct
  have huf_lt : |d.u false| < π - d.a := abs_lt_of_cos_gt huf_abs_le (by linarith [d.ha]) hcf
  have ha0 : 0 < d.a := lt_of_le_of_lt (abs_nonneg _) hut_lt
  have hapi : d.a < π := by linarith [lt_of_le_of_lt (abs_nonneg _) huf_lt]
  have hsum_abs : |d.u true + d.u false| < π := by
    calc |d.u true + d.u false| ≤ |d.u true| + |d.u false| := abs_add_le _ _
      _ < d.a + (π - d.a) := by linarith
      _ = π := by ring
  have hdiff_abs : |d.u false - d.u true| < π := by
    calc |d.u false - d.u true| ≤ |d.u false| + |d.u true| := abs_sub _ _
      _ < (π - d.a) + d.a := by linarith
      _ = π := by ring
  have hb0 : 0 < halfIn d := by unfold halfIn; linarith [(abs_lt.mp hsum_abs).2]
  have hbpi : halfIn d < π := by unfold halfIn; linarith [(abs_lt.mp hsum_abs).1]
  have hφ_lo : -(π / 2) < phiIn d := by unfold phiIn; linarith [(abs_lt.mp hdiff_abs).1]
  have hφ_hi : phiIn d < π / 2 := by unfold phiIn; linarith [(abs_lt.mp hdiff_abs).2]
  have hg_lo : -(π / 2) < gIn σ d := by
    unfold gIn; cases σ <;> simp [signVal] <;> linarith
  have hg_hi : gIn σ d < π / 2 := by
    unfold gIn; cases σ <;> simp [signVal] <;> linarith
  have hsin_pos : 0 < sin (halfIn d) := sin_pos_of_pos_of_lt_pi hb0 hbpi
  have hcos_pos : 0 < cos (phiIn d) := cos_pos_of_mem_Ioo ⟨hφ_lo, hφ_hi⟩
  have hden_g : 0 < d.r * sin (halfIn d) * cos (gIn σ d) := by
    have : cos (gIn σ d) = cos (phiIn d) := cos_signVal_mul σ (phiIn d)
    rw [this]; positivity
  -- 由 `p true 1 = M_y + r sin b cos φ > 0` 与 `p false 1 = M_y - r sin b cos φ < 0` 证 `|y_in| < 1`
  have hMy_bound : |gateMid p 1| < d.r * sin (halfIn d) * cos (phiIn d) := by
    have hc := congrArg (fun v : P => v 1) (chord_start_eq d)
    simp only [tangentOf, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, xy1] at hc
    have htop : gateMid p 1 + d.r * sin (halfIn d) * cos (phiIn d) = p true 1 := by
      simp only [gateMid, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; linarith
    have hbot : gateMid p 1 - d.r * sin (halfIn d) * cos (phiIn d) = p false 1 := by
      simp only [gateMid, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; linarith
    have hp1 : 0 < (p true).ofLp 1 := hp.1
    have hp2 : (p false).ofLp 1 < 0 := hp.2
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hy_abs : |yIn σ d| < 1 := by
    have hden_p : 0 < d.r * sin (halfIn d) * cos (phiIn d) := by positivity
    unfold yIn yFromPt
    rw [abs_div, abs_mul, abs_neg, abs_signVal, one_mul, abs_of_pos hden_p, div_lt_one hden_p]
    exact hMy_bound
  exact ⟨hr, ha0, hapi, hut_lt, huf_lt, hb0, hbpi, hφ_lo, hφ_hi, hg_lo, hg_hi, hden_g, hy_abs⟩

/-- 出口门为 `SplitGate` 时的全部严格角域、正性与 `|y_out| < 1` 结论。 -/
theorem split_stop_angle_bounds {p q : Sites} (d : DiskData p q) (hq : SplitGate q) (σ : Bool) :
    0 < d.r ∧ 0 < d.a ∧ d.a < π ∧
    |d.v true| < d.a ∧ |d.v false| < π - d.a ∧
    0 < halfOut d ∧ halfOut d < π ∧
    -(π / 2) < phiOut d ∧ phiOut d < π / 2 ∧
    -(π / 2) < gOut σ d ∧ gOut σ d < π / 2 ∧
    0 < d.r * sin (halfOut d) * cos (gOut σ d) ∧
    |yOut σ d| < 1 := by
  have hr : 0 < d.r := by
    rcases d.hr.eq_or_lt with h0 | hlt
    · have hy := hq.1; rw [d.stop true] at hy; simp [xyArc, ← h0] at hy
    · exact hlt
  have hct : cos d.a < cos (d.v true) := by
    have hy := hq.1; rw [d.stop true] at hy
    simp only [xyArc, xy1, radian, ↓reduceIte, one_mul] at hy
    nlinarith
  have hcf : cos (π - d.a) < cos (d.v false) := by
    have hy := hq.2; rw [d.stop false] at hy
    simp only [xyArc, xy1, radian, Bool.false_eq_true, ↓reduceIte] at hy
    nlinarith
  have hvt_abs_le : |d.v true| ≤ d.a := by
    have h1 := (d.lo true).trans (d.order true); have h2 := d.hi true
    simp only [radian, ↓reduceIte] at h1 h2
    exact abs_le.mpr ⟨h1, h2⟩
  have hvf_abs_le : |d.v false| ≤ π - d.a := by
    have h1 := (d.lo false).trans (d.order false); have h2 := d.hi false
    simp only [radian, Bool.false_eq_true] at h1 h2
    exact abs_le.mpr ⟨h1, h2⟩
  have hvt_lt : |d.v true| < d.a := abs_lt_of_cos_gt hvt_abs_le d.bound hct
  have hvf_lt : |d.v false| < π - d.a := abs_lt_of_cos_gt hvf_abs_le (by linarith [d.ha]) hcf
  have ha0 : 0 < d.a := lt_of_le_of_lt (abs_nonneg _) hvt_lt
  have hapi : d.a < π := by linarith [lt_of_le_of_lt (abs_nonneg _) hvf_lt]
  have hsum_abs : |d.v true + d.v false| < π := by
    calc |d.v true + d.v false| ≤ |d.v true| + |d.v false| := abs_add_le _ _
      _ < d.a + (π - d.a) := by linarith
      _ = π := by ring
  have hdiff_abs : |d.v false - d.v true| < π := by
    calc |d.v false - d.v true| ≤ |d.v false| + |d.v true| := abs_sub _ _
      _ < (π - d.a) + d.a := by linarith
      _ = π := by ring
  have ha_out0 : 0 < halfOut d := by unfold halfOut; linarith [(abs_lt.mp hsum_abs).2]
  have ha_outpi : halfOut d < π := by unfold halfOut; linarith [(abs_lt.mp hsum_abs).1]
  have hφ_lo : -(π / 2) < phiOut d := by unfold phiOut; linarith [(abs_lt.mp hdiff_abs).1]
  have hφ_hi : phiOut d < π / 2 := by unfold phiOut; linarith [(abs_lt.mp hdiff_abs).2]
  have hg_lo : -(π / 2) < gOut σ d := by
    unfold gOut; cases σ <;> simp [signVal] <;> linarith
  have hg_hi : gOut σ d < π / 2 := by
    unfold gOut; cases σ <;> simp [signVal] <;> linarith
  have hsin_pos : 0 < sin (halfOut d) := sin_pos_of_pos_of_lt_pi ha_out0 ha_outpi
  have hcos_pos : 0 < cos (phiOut d) := cos_pos_of_mem_Ioo ⟨hφ_lo, hφ_hi⟩
  have hden_g : 0 < d.r * sin (halfOut d) * cos (gOut σ d) := by
    have : cos (gOut σ d) = cos (phiOut d) := cos_signVal_mul σ (phiOut d)
    rw [this]; positivity
  have hMy_bound : |gateMid q 1| < d.r * sin (halfOut d) * cos (phiOut d) := by
    have hc := congrArg (fun v : P => v 1) (chord_stop_eq d)
    simp only [tangentOf, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, xy1] at hc
    have htop : gateMid q 1 + d.r * sin (halfOut d) * cos (phiOut d) = q true 1 := by
      simp only [gateMid, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; linarith
    have hbot : gateMid q 1 - d.r * sin (halfOut d) * cos (phiOut d) = q false 1 := by
      simp only [gateMid, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; linarith
    have hq1 : 0 < (q true).ofLp 1 := hq.1
    have hq2 : (q false).ofLp 1 < 0 := hq.2
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hy_abs : |yOut σ d| < 1 := by
    have hden_p : 0 < d.r * sin (halfOut d) * cos (phiOut d) := by positivity
    unfold yOut yFromPt
    rw [abs_div, abs_mul, abs_neg, abs_signVal, one_mul, abs_of_pos hden_p, div_lt_one hden_p]
    exact hMy_bound
  exact ⟨hr, ha0, hapi, hvt_lt, hvf_lt, ha_out0, ha_outpi, hφ_lo, hφ_hi, hg_lo, hg_hi, hden_g, hy_abs⟩

/-- 若 `p ≠ q`（特别地 `atX p < atX q`），则 `halfOut d < halfIn d` 严格成立。 -/
theorem halfOut_lt_halfIn_of_ne {p q : Sites} (d : DiskData p q) (hne : p ≠ q) :
    halfOut d < halfIn d := by
  have hex : ∃ i : Bool, d.u i < d.v i := by
    by_contra hall
    push Not at hall
    have heq : ∀ i : Bool, d.u i = d.v i := fun i => le_antisymm (d.order i) (hall i)
    apply hne
    funext i
    rw [d.start i, d.stop i, heq i]
  have ht := d.order true
  have hf := d.order false
  rcases hex with ⟨i, hi⟩
  cases i <;> unfold halfOut halfIn <;> linarith

theorem halfOut_lt_halfIn_of_atX_lt {p q : Sites} (d : DiskData p q) (hlt : atX p < atX q) :
    halfOut d < halfIn d :=
  halfOut_lt_halfIn_of_ne d (fun h => by rw [h] at hlt; exact hlt.false)

/-! ## 4. `Z_inv` 不变量、首尾虚拟门精确字段及单侧极限 `y → ∓1` -/

/-- 在任意 `SplitGate` 入口处，`Z_inv b g_in y_in = signVal σ * cos d.a`。 -/
theorem Z_inv_start_eq {p q : Sites} (d : DiskData p q) (hp : SplitGate p) (σ : Bool) :
    Z_inv (halfIn d) (gIn σ d) (yIn σ d) = signVal σ * cos d.a := by
  obtain ⟨hr, _, _, _, _, hb0, hbpi, hφ_lo, hφ_hi, _, _, _, _⟩ := split_start_angle_bounds d hp σ
  have hs_ne : sin (halfIn d) ≠ 0 := (sin_pos_of_pos_of_lt_pi hb0 hbpi).ne'
  have hc_ne : cos (phiIn d) ≠ 0 := (cos_pos_of_mem_Ioo ⟨hφ_lo, hφ_hi⟩).ne'
  have hMy : gateMid p 1 = -d.r * cos d.a + d.r * cos (halfIn d) * sin (phiIn d) := by
    have h := congrArg (fun v : P => v 1) (gateMid_start_eq d)
    simp only [DiskData.ctr, normalOf, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, xy1] at h
    exact h
  unfold Z_inv gIn yIn yFromPt
  rw [sin_signVal_mul, cos_signVal_mul, hMy]
  field_simp [hr.ne', hs_ne, hc_ne]
  ring

/-- 在任意 `SplitGate` 出口处，`Z_inv a g_out y_out = signVal σ * cos d.a`。 -/
theorem Z_inv_stop_eq {p q : Sites} (d : DiskData p q) (hq : SplitGate q) (σ : Bool) :
    Z_inv (halfOut d) (gOut σ d) (yOut σ d) = signVal σ * cos d.a := by
  obtain ⟨hr, _, _, _, _, ha0, hapi, hφ_lo, hφ_hi, _, _, _, _⟩ := split_stop_angle_bounds d hq σ
  have hs_ne : sin (halfOut d) ≠ 0 := (sin_pos_of_pos_of_lt_pi ha0 hapi).ne'
  have hc_ne : cos (phiOut d) ≠ 0 := (cos_pos_of_mem_Ioo ⟨hφ_lo, hφ_hi⟩).ne'
  have hMy : gateMid q 1 = -d.r * cos d.a + d.r * cos (halfOut d) * sin (phiOut d) := by
    have h := congrArg (fun v : P => v 1) (gateMid_stop_eq d)
    simp only [DiskData.ctr, normalOf, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, xy1] at h
    exact h
  unfold Z_inv gOut yOut yFromPt
  rw [sin_signVal_mul, cos_signVal_mul, hMy]
  field_simp [hr.ne', hs_ne, hc_ne]
  ring

/-- 左虚拟门（`d.resetLeft`）的精确角参数、水平位移与 `Z_inv`（极限高度 `y_in = -1`）。 -/
theorem virtual_left_angles {p q : Sites} (d : DiskData p q) (hq : SplitGate q) (σ : Bool) :
    let d0 := d.resetLeft
    0 < d0.r ∧ 0 < d0.a ∧ d0.a < π ∧
    halfIn d0 = π ∧
    phiIn d0 = d.a - π / 2 ∧
    -(π / 2) < phiIn d0 ∧ phiIn d0 < π / 2 ∧
    -(π / 2) < gIn σ d0 ∧ gIn σ d0 < π / 2 ∧
    d0.r * cos (gIn σ d0) = d.x - d.leftX ∧
    sin (gIn σ d0) = -signVal σ * cos d.a ∧
    Z_inv (halfIn d0) (gIn σ d0) (-1) = signVal σ * cos d.a := by
  obtain ⟨hr, ha0, hapi, _⟩ := split_stop_angle_bounds d hq σ
  intro d0
  have hb : halfIn d0 = π := by
    simp only [d0, halfIn, DiskData.resetLeft, radian, ↓reduceIte, Bool.false_eq_true]; ring
  have hφ : phiIn d0 = d.a - π / 2 := by
    simp only [d0, phiIn, DiskData.resetLeft, radian, ↓reduceIte, Bool.false_eq_true]; ring
  have hφ_lo : -(π / 2) < phiIn d0 := by linarith
  have hφ_hi : phiIn d0 < π / 2 := by linarith
  have hg_lo : -(π / 2) < gIn σ d0 := by
    unfold gIn; cases σ <;> simp [signVal] <;> linarith
  have hg_hi : gIn σ d0 < π / 2 := by
    unfold gIn; cases σ <;> simp [signVal] <;> linarith
  have hdx : d0.r * cos (gIn σ d0) = d.x - d.leftX := by
    unfold gIn
    rw [cos_signVal_mul, hφ, cos_sub_pi_div_two]
    simp only [d0, DiskData.resetLeft, DiskData.leftX]; ring
  have hsin : sin (gIn σ d0) = -signVal σ * cos d.a := by
    unfold gIn
    rw [sin_signVal_mul, hφ, sin_sub_pi_div_two]; ring
  have hZ : Z_inv (halfIn d0) (gIn σ d0) (-1) = signVal σ * cos d.a := by
    unfold Z_inv; rw [hb, cos_pi, sin_pi, hsin]; ring
  exact ⟨hr, ha0, hapi, hb, hφ, hφ_lo, hφ_hi, hg_lo, hg_hi, hdx, hsin, hZ⟩

/-- 右虚拟门（`d.resetRight`）的精确角参数、水平位移与 `Z_inv`（极限高度 `y_out = +1`）。 -/
theorem virtual_right_angles {p q : Sites} (d : DiskData p q) (hp : SplitGate p) (σ : Bool) :
    let dN := d.resetRight
    0 < dN.r ∧ 0 < dN.a ∧ dN.a < π ∧
    halfOut dN = 0 ∧
    phiOut dN = π / 2 - d.a ∧
    -(π / 2) < phiOut dN ∧ phiOut dN < π / 2 ∧
    -(π / 2) < gOut σ dN ∧ gOut σ dN < π / 2 ∧
    dN.r * cos (gOut σ dN) = d.rightX - d.x ∧
    sin (gOut σ dN) = signVal σ * cos d.a ∧
    Z_inv (halfOut dN) (gOut σ dN) 1 = signVal σ * cos d.a := by
  obtain ⟨hr, ha0, hapi, _⟩ := split_start_angle_bounds d hp σ
  intro dN
  have ha : halfOut dN = 0 := by
    simp only [dN, halfOut, DiskData.resetRight, radian, ↓reduceIte, Bool.false_eq_true]; ring
  have hφ : phiOut dN = π / 2 - d.a := by
    simp only [dN, phiOut, DiskData.resetRight, radian, ↓reduceIte, Bool.false_eq_true]; ring
  have hφ_lo : -(π / 2) < phiOut dN := by linarith
  have hφ_hi : phiOut dN < π / 2 := by linarith
  have hg_lo : -(π / 2) < gOut σ dN := by
    unfold gOut; cases σ <;> simp [signVal] <;> linarith
  have hg_hi : gOut σ dN < π / 2 := by
    unfold gOut; cases σ <;> simp [signVal] <;> linarith
  have hdx : dN.r * cos (gOut σ dN) = d.rightX - d.x := by
    unfold gOut
    rw [cos_signVal_mul, hφ, cos_pi_div_two_sub]
    simp only [dN, DiskData.resetRight, DiskData.rightX]; ring
  have hsin : sin (gOut σ dN) = signVal σ * cos d.a := by
    unfold gOut
    rw [sin_signVal_mul, hφ, sin_pi_div_two_sub]
  have hZ : Z_inv (halfOut dN) (gOut σ dN) 1 = signVal σ * cos d.a := by
    unfold Z_inv; rw [ha, cos_zero, sin_zero, hsin]; ring
  exact ⟨hr, ha0, hapi, ha, hφ, hφ_lo, hφ_hi, hg_lo, hg_hi, hdx, hsin, hZ⟩

/-- 右虚拟门单侧极限（固定相位 `θ = g₀`, 固定 `Z = sin g₀`, `|g₀| < π/2`）：
    当 `t → 0⁺` 时，`y(t) = (sin g₀ - cos t * sin(g₀ - sin t)) / (sin t * cos(g₀ - sin t)) → +1`。 -/
theorem virtual_right_y_tendsto {g₀ : ℝ} (hg_lo : -(π / 2) < g₀) (hg_hi : g₀ < π / 2) :
    Tendsto
      (fun t => (sin g₀ - cos t * sin (g₀ - sin t)) / (sin t * cos (g₀ - sin t)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds 1) := by
  have hcg : cos g₀ ≠ 0 := (cos_pos_of_mem_Ioo ⟨hg_lo, hg_hi⟩).ne'
  have dg : HasDerivAt (fun t : ℝ => g₀ - sin t) (-1) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) g₀).sub (hasDerivAt_sin 0)
    have heq : (fun x : ℝ => g₀) - sin = fun t => g₀ - sin t := rfl
    rw [heq] at h
    exact h.congr_deriv (by simp)
  have hd_num : HasDerivAt (fun t => sin g₀ - cos t * sin (g₀ - sin t)) (cos g₀) 0 := by
    have ds : HasDerivAt (fun t => sin (g₀ - sin t)) (cos g₀ * (-1)) 0 := by
      simpa using dg.sin
    have dp : HasDerivAt (fun t => cos t * sin (g₀ - sin t)) (-cos g₀) 0 := by
      have h := (hasDerivAt_cos 0).mul ds
      have heq : cos * (fun t => sin (g₀ - sin t)) = fun t => cos t * sin (g₀ - sin t) := rfl
      rw [heq] at h
      exact h.congr_deriv (by simp)
    have h := (hasDerivAt_const (0 : ℝ) (sin g₀)).sub dp
    have heq : (fun x : ℝ => sin g₀) - (fun t => cos t * sin (g₀ - sin t)) =
        fun t => sin g₀ - cos t * sin (g₀ - sin t) := rfl
    rw [heq] at h
    exact h.congr_deriv (by ring)
  have hd_den : HasDerivAt (fun t => sin t * cos (g₀ - sin t)) (cos g₀) 0 := by
    have dc : HasDerivAt (fun t => cos (g₀ - sin t)) (-sin g₀ * (-1)) 0 := by
      simpa using dg.cos
    have h := (hasDerivAt_sin 0).mul dc
    have heq : sin * (fun t => cos (g₀ - sin t)) = fun t => sin t * cos (g₀ - sin t) := rfl
    rw [heq] at h
    exact h.congr_deriv (by simp)
  have ht_num : Tendsto (fun t => (sin g₀ - cos t * sin (g₀ - sin t)) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (cos g₀)) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp hd_num).mono_left
      (nhdsWithin_mono 0 (fun x (hx : x ∈ Set.Ioi (0 : ℝ)) => ne_of_gt hx))
    refine h.congr (fun t => ?_)
    simp [smul_eq_mul, div_eq_inv_mul]
  have ht_den : Tendsto (fun t => (sin t * cos (g₀ - sin t)) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (cos g₀)) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp hd_den).mono_left
      (nhdsWithin_mono 0 (fun x (hx : x ∈ Set.Ioi (0 : ℝ)) => ne_of_gt hx))
    refine h.congr (fun t => ?_)
    simp [smul_eq_mul, div_eq_inv_mul]
  have hdiv : Tendsto
      (fun t => ((sin g₀ - cos t * sin (g₀ - sin t)) / t) / ((sin t * cos (g₀ - sin t)) / t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (cos g₀ / cos g₀)) :=
    ht_num.div ht_den hcg
  rw [div_self hcg] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht_ne : t ≠ 0 := ne_of_gt ht
  field_simp [ht_ne]

/-- 左虚拟门单侧极限（固定相位 `θ = g₀`, 固定 `Z = -sin g₀`, `|g₀| < π/2`）：
    当 `t → π⁻` 时，`y(t) = (-sin g₀ - cos t * sin(g₀ - sin t)) / (sin t * cos(g₀ - sin t)) → -1`。 -/
theorem virtual_left_y_tendsto {g₀ : ℝ} (hg_lo : -(π / 2) < g₀) (hg_hi : g₀ < π / 2) :
    Tendsto
      (fun t => (-sin g₀ - cos t * sin (g₀ - sin t)) / (sin t * cos (g₀ - sin t)))
      (nhdsWithin π (Set.Iio π))
      (nhds (-1)) := by
  have hcg : cos g₀ ≠ 0 := (cos_pos_of_mem_Ioo ⟨hg_lo, hg_hi⟩).ne'
  have dg : HasDerivAt (fun t : ℝ => g₀ - sin t) 1 π := by
    have h := (hasDerivAt_const π g₀).sub (hasDerivAt_sin π)
    have heq : (fun x : ℝ => g₀) - sin = fun t => g₀ - sin t := rfl
    rw [heq] at h
    exact h.congr_deriv (by simp)
  have hd_num : HasDerivAt (fun t => -sin g₀ - cos t * sin (g₀ - sin t)) (cos g₀) π := by
    have ds : HasDerivAt (fun t => sin (g₀ - sin t)) (cos g₀ * 1) π := by
      simpa using dg.sin
    have dp : HasDerivAt (fun t => cos t * sin (g₀ - sin t)) (-cos g₀) π := by
      have h := (hasDerivAt_cos π).mul ds
      have heq : cos * (fun t => sin (g₀ - sin t)) = fun t => cos t * sin (g₀ - sin t) := rfl
      rw [heq] at h
      exact h.congr_deriv (by simp)
    have h := (hasDerivAt_const π (-sin g₀)).sub dp
    have heq : (fun x : ℝ => -sin g₀) - (fun t => cos t * sin (g₀ - sin t)) =
        fun t => -sin g₀ - cos t * sin (g₀ - sin t) := rfl
    rw [heq] at h
    exact h.congr_deriv (by ring)
  have hd_den : HasDerivAt (fun t => sin t * cos (g₀ - sin t)) (-cos g₀) π := by
    have dc : HasDerivAt (fun t => cos (g₀ - sin t)) (-sin g₀ * 1) π := by
      simpa using dg.cos
    have h := (hasDerivAt_sin π).mul dc
    have heq : sin * (fun t => cos (g₀ - sin t)) = fun t => sin t * cos (g₀ - sin t) := rfl
    rw [heq] at h
    exact h.congr_deriv (by simp)
  have ht_num : Tendsto (fun t => (-sin g₀ - cos t * sin (g₀ - sin t)) / (t - π))
      (nhdsWithin π (Set.Iio π)) (nhds (cos g₀)) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hd_num).mono_left
      (nhdsWithin_mono π (fun x (hx : x ∈ Set.Iio π) => ne_of_lt hx))
    refine h.congr (fun t => ?_)
    simp [slope_def_field]
  have ht_den : Tendsto (fun t => (sin t * cos (g₀ - sin t)) / (t - π))
      (nhdsWithin π (Set.Iio π)) (nhds (-cos g₀)) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hd_den).mono_left
      (nhdsWithin_mono π (fun x (hx : x ∈ Set.Iio π) => ne_of_lt hx))
    refine h.congr (fun t => ?_)
    simp [slope_def_field]
  have hdiv : Tendsto
      (fun t => ((-sin g₀ - cos t * sin (g₀ - sin t)) / (t - π)) /
        ((sin t * cos (g₀ - sin t)) / (t - π)))
      (nhdsWithin π (Set.Iio π)) (nhds (cos g₀ / -cos g₀)) :=
    ht_num.div ht_den (neg_ne_zero.mpr hcg)
  have heq : cos g₀ / -cos g₀ = -1 := by field_simp [hcg]
  rw [heq] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hne : t - π ≠ 0 := sub_ne_zero.mpr (ne_of_lt ht)
  field_simp [hne]

/-! ## 5. 平衡方程、同号相位守恒 `θ` 与插值域不变性对接 -/

/-- 由单个非退化圆的平衡方程 `diskBalanceResidual = 0` 导出前向角方程。 -/
theorem balance_phi_eq {σ_in σ_out : Bool} {p q : Sites} (d : DiskData p q)
    (hr : 0 < d.r) (hbal : diskBalanceResidual σ_in σ_out d = 0) :
    phiOut d + signVal σ_out * sin (halfOut d) =
      phiIn d + signVal σ_in * sin (halfIn d) := by
  unfold diskBalanceResidual at hbal
  have hmul : d.r * ((phiOut d + signVal σ_out * sin (halfOut d)) -
      (phiIn d + signVal σ_in * sin (halfIn d))) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hr.ne')

/-- 同号平衡推出 `θ = g + sin α` 严格守恒：`g_in + sin b = g_out + sin a`。 -/
theorem same_sign_theta_eq {σ : Bool} {p q : Sites} (d : DiskData p q)
    (hr : 0 < d.r) (hbal : diskBalanceResidual σ σ d = 0) :
    gIn σ d + sin (halfIn d) = gOut σ d + sin (halfOut d) := by
  have h := balance_phi_eq d hr hbal
  unfold gIn gOut
  cases σ <;> simp only [signVal_true, signVal_false, one_mul, neg_one_mul] at h ⊢ <;> linarith

/-- 内门同号圆盘：从 `DiskData` + `SplitGate p, q` + 同号平衡**直接放电**
    `UpperRedTeam.same_sign_interpolation_domain` 的全部前提，证毕全程 `|g(t)| < π/2` 与 `|y(t)| < 1`。 -/
theorem disk_same_sign_interpolation_domain {σ : Bool} {p q : Sites} (d : DiskData p q)
    (hp : SplitGate p) (hq : SplitGate q)
    (hbal : diskBalanceResidual σ σ d = 0)
    {t : ℝ} (ht_lo : halfOut d ≤ t) (ht_hi : t ≤ halfIn d) :
    let θ := gIn σ d + sin (halfIn d);
    let β := signVal σ * (d.a - π / 2);
    -(π / 2) < θ - sin t ∧ θ - sin t < π / 2 ∧
      |(-sin β - cos t * sin (θ - sin t)) / (sin t * cos (θ - sin t))| < 1 ∧
      -sin β = signVal σ * cos d.a := by
  obtain ⟨hr, ha0, hapi, hut_lt, huf_lt, hb0, hbpi, _⟩ := split_start_angle_bounds d hp σ
  obtain ⟨_, _, _, hvt_lt, hvf_lt, ha_out0, ha_outpi, _⟩ := split_stop_angle_bounds d hq σ
  have hθ_eq : gIn σ d + sin (halfIn d) = gOut σ d + sin (halfOut d) :=
    same_sign_theta_eq d hr hbal
  intro θ β
  have hβ_lo : -(π / 2) < β := by simp only [β]; cases σ <;> simp [signVal] <;> linarith
  have hβ_hi : β < π / 2 := by simp only [β]; cases σ <;> simp [signVal] <;> linarith
  have hnsinβ : -sin β = signVal σ * cos d.a := by
    simp only [β]; rw [sin_signVal_mul, sin_sub_pi_div_two]; ring
  have hg_in_θ : θ - sin (halfIn d) = gIn σ d := by simp only [θ]; ring
  have hg_out_θ : θ - sin (halfOut d) = gOut σ d := by simp only [θ]; linarith
  have hup_a : -β < θ - sin (halfOut d) + halfOut d := by
    rw [hg_out_θ]; unfold gOut
    have hv1 := (abs_lt.mp hvt_lt).2
    have hv2 := (abs_lt.mp hvf_lt).2
    have h1 := angle_top_out d
    have h2 := angle_bot_out d
    cases σ <;> simp only [β, signVal_true, signVal_false, one_mul, neg_one_mul] <;> linarith
  have hup_b : θ - sin (halfIn d) + halfIn d < π + β := by
    rw [hg_in_θ]; unfold gIn
    have hu1 := (abs_lt.mp hut_lt).1
    have hu2 := (abs_lt.mp huf_lt).1
    have h1 := angle_top_in d
    have h2 := angle_bot_in d
    cases σ <;> simp only [β, signVal_true, signVal_false, one_mul, neg_one_mul] <;> linarith
  have hlo_b : -π + β < θ - sin (halfIn d) - halfIn d := by
    rw [hg_in_θ]; unfold gIn
    have hu1 := (abs_lt.mp hut_lt).1
    have hu2 := (abs_lt.mp huf_lt).1
    have h1 := angle_top_in d
    have h2 := angle_bot_in d
    cases σ <;> simp only [β, signVal_true, signVal_false, one_mul, neg_one_mul] <;> linarith
  have hlo_a : θ - sin (halfOut d) - halfOut d < -β := by
    rw [hg_out_θ]; unfold gOut
    have hv1 := (abs_lt.mp hvt_lt).2
    have hv2 := (abs_lt.mp hvf_lt).2
    have h1 := angle_top_out d
    have h2 := angle_bot_out d
    cases σ <;> simp only [β, signVal_true, signVal_false, one_mul, neg_one_mul] <;> linarith
  have hdom := same_sign_interpolation_domain hβ_lo hβ_hi ha_out0 hbpi ht_lo ht_hi
    hup_a hup_b hlo_b hlo_a
  exact ⟨hdom.1, hdom.2.1, hdom.2.2, hnsinβ⟩

/-- 严格单调辅助：`u ↦ u - sin u` 在 `[0, π]` 上严格递增。 -/
private lemma sub_sin_strictMonoOn_Icc : StrictMonoOn (fun u : ℝ => u - sin u) (Set.Icc 0 π) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 π)
  · exact (continuous_id.sub Real.continuous_sin).continuousOn
  · intro u hu
    rw [interior_Icc] at hu
    have hd : HasDerivAt (fun x : ℝ => x - sin x) (1 - cos u) u :=
      (hasDerivAt_id u).sub (hasDerivAt_sin u)
    rw [hd.deriv]
    have hlt : cos u < cos 0 :=
      strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨hu.1.le, hu.2.le⟩ hu.1
    simp only [cos_zero] at hlt
    linarith

/-- 严格单调辅助：`u ↦ u + sin u` 在 `[0, π]` 上严格递增。 -/
private lemma add_sin_strictMonoOn_Icc : StrictMonoOn (fun u : ℝ => u + sin u) (Set.Icc 0 π) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 π)
  · exact (continuous_id.add Real.continuous_sin).continuousOn
  · intro u hu
    rw [interior_Icc] at hu
    have hd : HasDerivAt (fun x : ℝ => x + sin x) (1 + cos u) u :=
      (hasDerivAt_id u).add (hasDerivAt_sin u)
    rw [hd.deriv]
    have hlt : cos π < cos u :=
      strictAntiOn_cos ⟨hu.1.le, hu.2.le⟩ ⟨pi_pos.le, le_rfl⟩ hu.2
    simp only [cos_pi] at hlt
    linarith

/-- 弱门（含首盘 `b = π` 或末盘 `a = 0` 虚拟门）的同号开区间插值域不变性：
    对**所有** `t ∈ (a, b)` 严格有 `-(π/2) < g(t) < π/2` 与 `|y(t)| < 1`。 -/
theorem disk_same_sign_open_interpolation_domain {σ : Bool} {p q : Sites} (d : DiskData p q)
    (hr : 0 < d.r) (ha0 : 0 < d.a) (hapi : d.a < π)
    (hbal : diskBalanceResidual σ σ d = 0)
    {t : ℝ} (ht_lo : halfOut d < t) (ht_hi : t < halfIn d) :
    let θ := gIn σ d + sin (halfIn d);
    let β := signVal σ * (d.a - π / 2);
    -(π / 2) < θ - sin t ∧ θ - sin t < π / 2 ∧
      |(-sin β - cos t * sin (θ - sin t)) / (sin t * cos (θ - sin t))| < 1 := by
  have ⟨ha_out0, ha_outpi⟩ := halfOut_mem_Icc d
  have ⟨hb0, hbpi⟩ := halfIn_mem_Icc d
  have hθ_eq : gIn σ d + sin (halfIn d) = gOut σ d + sin (halfOut d) :=
    same_sign_theta_eq d hr hbal
  intro θ β
  have hβ_lo : -(π / 2) < β := by simp only [β]; cases σ <;> simp [signVal] <;> linarith
  have hβ_hi : β < π / 2 := by simp only [β]; cases σ <;> simp [signVal] <;> linarith
  have ht0 : 0 < t := lt_of_le_of_lt ha_out0 ht_lo
  have htpi : t < π := lt_of_lt_of_le ht_hi hbpi
  have hsub1 : halfOut d - sin (halfOut d) < t - sin t :=
    sub_sin_strictMonoOn_Icc ⟨ha_out0, ha_outpi⟩ ⟨ht0.le, htpi.le⟩ ht_lo
  have hsub2 : t - sin t < halfIn d - sin (halfIn d) :=
    sub_sin_strictMonoOn_Icc ⟨ht0.le, htpi.le⟩ ⟨hb0, hbpi⟩ ht_hi
  have hadd1 : halfOut d + sin (halfOut d) < t + sin t :=
    add_sin_strictMonoOn_Icc ⟨ha_out0, ha_outpi⟩ ⟨ht0.le, htpi.le⟩ ht_lo
  have hadd2 : t + sin t < halfIn d + sin (halfIn d) :=
    add_sin_strictMonoOn_Icc ⟨ht0.le, htpi.le⟩ ⟨hb0, hbpi⟩ ht_hi
  -- 由 `DiskData.lo / order / hi` 得到端点处的弱不等式
  have hu_t1 := d.lo true; have hu_t2 := (d.order true).trans (d.hi true)
  have hu_f1 := d.lo false; have hu_f2 := (d.order false).trans (d.hi false)
  have hv_t1 := (d.lo true).trans (d.order true); have hv_t2 := d.hi true
  have hv_f1 := (d.lo false).trans (d.order false); have hv_f2 := d.hi false
  simp only [radian, ↓reduceIte, Bool.false_eq_true] at hu_t1 hu_t2 hu_f1 hu_f2 hv_t1 hv_t2 hv_f1 hv_f2
  have hg_in_θ : θ - sin (halfIn d) = gIn σ d := by simp only [θ]; ring
  have hg_out_θ : θ - sin (halfOut d) = gOut σ d := by simp only [θ]; linarith
  have hup_a_w : -β ≤ gOut σ d + halfOut d := by
    unfold gOut
    have h1 := angle_top_out d
    have h2 := angle_bot_out d
    cases σ <;> simp only [β, signVal_true, signVal_false, one_mul, neg_one_mul] <;> linarith
  have hup_b_w : gIn σ d + halfIn d ≤ π + β := by
    unfold gIn
    have h1 := angle_top_in d
    have h2 := angle_bot_in d
    cases σ <;> simp only [β, signVal_true, signVal_false, one_mul, neg_one_mul] <;> linarith
  have hlo_b_w : -π + β ≤ gIn σ d - halfIn d := by
    unfold gIn
    have h1 := angle_top_in d
    have h2 := angle_bot_in d
    cases σ <;> simp only [β, signVal_true, signVal_false, one_mul, neg_one_mul] <;> linarith
  have hlo_a_w : gOut σ d - halfOut d ≤ -β := by
    unfold gOut
    have h1 := angle_top_out d
    have h2 := angle_bot_out d
    cases σ <;> simp only [β, signVal_true, signVal_false, one_mul, neg_one_mul] <;> linarith
  have hup_t_lo : -β < θ - sin t + t := by linarith
  have hup_t_hi : θ - sin t + t < π + β := by linarith
  have hlo_t_lo : -π + β < θ - sin t - t := by linarith
  have hlo_t_hi : θ - sin t - t < -β := by linarith
  exact same_sign_interpolation_domain hβ_lo hβ_hi ht0 htpi le_rfl le_rfl
    hup_t_lo hup_t_hi hlo_t_lo hlo_t_hi

/-! ## 6. 换号（`+ → -` 与 `- → +`）单圆接触角与 `λ` 高度恒等式 -/

/-- 正到负换号（`σ_in = true, σ_out = false`）时的精确相位关系、接触角 `α` 与 `a ≤ α < b`。 -/
theorem switch_pos_to_neg_contact {p q : Sites} (d : DiskData p q)
    (hp : SplitGate p) (hq : SplitGate q)
    (hbal : diskBalanceResidual true false d = 0) :
    gOut false d = -gIn true d - (sin (halfIn d) + sin (halfOut d)) ∧
    halfOut d + sin (halfOut d) ≤ halfIn d - sin (halfIn d) ∧
    ∃ α : ℝ, 0 < α ∧ α < halfIn d ∧ halfOut d ≤ α ∧
      α + sin α = halfIn d - sin (halfIn d) ∧
      gOut false d + sin (halfOut d) = (-gIn true d - (halfIn d - α)) + sin α := by
  obtain ⟨hr, _, _, _, _, hb0, hbpi, _⟩ := split_start_angle_bounds d hp true
  obtain ⟨_, _, _, _, _, ha0, hapi, _⟩ := split_stop_angle_bounds d hq false
  have hφ := balance_phi_eq d hr hbal
  simp only [signVal_true, signVal_false, one_mul, neg_one_mul] at hφ
  have hg : gOut false d = -gIn true d - (sin (halfIn d) + sin (halfOut d)) := by
    unfold gOut gIn; simp only [signVal_true, signVal_false, one_mul, neg_one_mul]; linarith
  have hrail := (rail_costs_eq_mean_pm_d d).1
  have hnn : 0 ≤ d.cost.rail true := mul_nonneg d.hr (sub_nonneg.mpr (d.order true))
  have hdiff_le : phiOut d - phiIn d ≤ halfIn d - halfOut d := by
    nlinarith
  have hineq : halfOut d + sin (halfOut d) ≤ halfIn d - sin (halfIn d) := by linarith
  have hsin_b_pos : 0 < sin (halfIn d) := sin_pos_of_pos_of_lt_pi hb0 hbpi
  have hsin_a_pos : 0 < sin (halfOut d) := sin_pos_of_pos_of_lt_pi ha0 hapi
  have htarget_pos : 0 < halfIn d - sin (halfIn d) := by linarith
  have htarget_lt : halfIn d - sin (halfIn d) < halfIn d + sin (halfIn d) := by linarith
  have hcont : ContinuousOn (fun u : ℝ => u + sin u) (Set.Icc 0 (halfIn d)) :=
    (continuous_id.add Real.continuous_sin).continuousOn
  have hmem : halfIn d - sin (halfIn d) ∈ Set.Icc ((0 : ℝ) + sin 0) (halfIn d + sin (halfIn d)) := by
    simp only [sin_zero, add_zero]
    exact ⟨htarget_pos.le, htarget_lt.le⟩
  obtain ⟨α, hα_mem, hα_eq⟩ := intermediate_value_Icc hb0.le hcont hmem
  have hα_pos : 0 < α := by
    rcases hα_mem.1.eq_or_lt with h0 | hlt
    · dsimp only at hα_eq
      rw [← h0, sin_zero, add_zero] at hα_eq; linarith
    · exact hlt
  have hα_lt_b : α < halfIn d := by
    rcases hα_mem.2.eq_or_lt with heq | hlt
    · rw [heq] at hα_eq; linarith
    · exact hlt
  have ha_le_α : halfOut d ≤ α := by
    by_contra hlt; push Not at hlt
    have hst := add_sin_strictMonoOn_Icc ⟨hα_mem.1, hα_mem.2.trans hbpi.le⟩
      ⟨ha0.le, hapi.le⟩ hlt
    linarith
  have hshift : gOut false d + sin (halfOut d) = (-gIn true d - (halfIn d - α)) + sin α := by
    linarith
  exact ⟨hg, hineq, α, hα_pos, hα_lt_b, ha_le_α, hα_eq, hshift⟩

/-- 正到负接触处（`a + sin a = b - sin b`）的 `Z_inv` 反号与 `λ` 高度恒等式（论文 §5.2 L277）。 -/
theorem switch_pos_to_neg_contact_lambda {p q : Sites} (d : DiskData p q)
    (hp : SplitGate p) (hq : SplitGate q)
    (hbal : diskBalanceResidual true false d = 0)
    (hcontact : halfOut d + sin (halfOut d) = halfIn d - sin (halfIn d)) :
    Z_inv (halfIn d) (gIn true d) (yIn true d) +
      Z_inv (halfOut d) (gOut false d) (yOut false d) = 0 ∧
    gOut false d = -gIn true d - (halfIn d - halfOut d) ∧
    sin (halfIn d) * cos (gIn true d) * (1 - yIn true d) =
      sin (halfOut d) * cos (gOut false d) * (1 + yOut false d) ∧
    sin (halfIn d) * cos (gIn true d) * (1 - yIn true d) = p true 1 / d.r ∧
    0 < sin (halfIn d) * cos (gIn true d) * (1 - yIn true d) := by
  obtain ⟨hr, _, _, _, _, hb0, hbpi, _, _, _, _, _, _⟩ := split_start_angle_bounds d hp true
  obtain ⟨_, _, _, _, _, ha0, hapi, _, _, _, _, _, _⟩ := split_stop_angle_bounds d hq false
  have hZ1 := Z_inv_start_eq d hp true
  have hZ2 := Z_inv_stop_eq d hq false
  simp only [signVal_true, signVal_false, one_mul, neg_one_mul] at hZ1 hZ2
  have hZsum : Z_inv (halfIn d) (gIn true d) (yIn true d) +
      Z_inv (halfOut d) (gOut false d) (yOut false d) = 0 := by linarith
  have hφ := balance_phi_eq d hr hbal
  simp only [signVal_true, signVal_false, one_mul, neg_one_mul] at hφ
  have hg : gOut false d = -gIn true d - (halfIn d - halfOut d) := by
    unfold gOut gIn; simp only [signVal_true, signVal_false, one_mul, neg_one_mul]; linarith
  have hlam1 : sin (halfIn d) * cos (gIn true d) * (1 - yIn true d) =
      sin (gIn true d + halfIn d) - cos d.a := by
    unfold Z_inv at hZ1; rw [sin_add]; linarith
  have hlam2 : sin (halfOut d) * cos (gOut false d) * (1 + yOut false d) =
      sin (halfOut d - gOut false d) - cos d.a := by
    unfold Z_inv at hZ2; rw [sin_sub]; linarith
  have hang : halfOut d - gOut false d = gIn true d + halfIn d := by linarith
  have hlam_eq : sin (halfIn d) * cos (gIn true d) * (1 - yIn true d) =
      sin (halfOut d) * cos (gOut false d) * (1 + yOut false d) := by
    rw [hlam1, hlam2, hang]
  have hpt_eq : sin (gIn true d + halfIn d) - cos d.a = p true 1 / d.r := by
    have h1 := d.start true
    have hy : p true 1 = d.r * (cos (d.u true) - cos d.a) := by
      rw [h1]; simp [xyArc, radian]
    have hs : sin (gIn true d + halfIn d) = cos (d.u true) := by
      unfold gIn; rw [signVal_true, one_mul, angle_top_in, sin_pi_div_two_sub]
    rw [hs, hy]; field_simp [hr.ne']
  have hpos : 0 < sin (halfIn d) * cos (gIn true d) * (1 - yIn true d) := by
    rw [hlam1, hpt_eq]; exact div_pos hp.1 hr
  exact ⟨hZsum, hg, hlam_eq, by rw [hlam1, hpt_eq], hpos⟩

/-- 负到正换号（`σ_in = false, σ_out = true`）对称结论：相位关系、接触角 `α` 与 `a ≤ α < b`。 -/
theorem switch_neg_to_pos_contact {p q : Sites} (d : DiskData p q)
    (hp : SplitGate p) (hq : SplitGate q)
    (hbal : diskBalanceResidual false true d = 0) :
    gOut true d = -gIn false d - (sin (halfIn d) + sin (halfOut d)) ∧
    halfOut d + sin (halfOut d) ≤ halfIn d - sin (halfIn d) ∧
    ∃ α : ℝ, 0 < α ∧ α < halfIn d ∧ halfOut d ≤ α ∧
      α + sin α = halfIn d - sin (halfIn d) ∧
      gOut true d + sin (halfOut d) = (-gIn false d - (halfIn d - α)) + sin α := by
  obtain ⟨hr, _, _, _, _, hb0, hbpi, _⟩ := split_start_angle_bounds d hp false
  obtain ⟨_, _, _, _, _, ha0, hapi, _⟩ := split_stop_angle_bounds d hq true
  have hφ := balance_phi_eq d hr hbal
  simp only [signVal_true, signVal_false, one_mul, neg_one_mul] at hφ
  have hg : gOut true d = -gIn false d - (sin (halfIn d) + sin (halfOut d)) := by
    unfold gOut gIn; simp only [signVal_true, signVal_false, one_mul, neg_one_mul]; linarith
  have hrail := (rail_costs_eq_mean_pm_d d).2.1
  have hnn : 0 ≤ d.cost.rail false := mul_nonneg d.hr (sub_nonneg.mpr (d.order false))
  have hdiff_le : -(halfIn d - halfOut d) ≤ phiOut d - phiIn d := by nlinarith
  have hineq : halfOut d + sin (halfOut d) ≤ halfIn d - sin (halfIn d) := by linarith
  have hsin_b_pos : 0 < sin (halfIn d) := sin_pos_of_pos_of_lt_pi hb0 hbpi
  have hsin_a_pos : 0 < sin (halfOut d) := sin_pos_of_pos_of_lt_pi ha0 hapi
  have htarget_pos : 0 < halfIn d - sin (halfIn d) := by linarith
  have htarget_lt : halfIn d - sin (halfIn d) < halfIn d + sin (halfIn d) := by linarith
  have hcont : ContinuousOn (fun u : ℝ => u + sin u) (Set.Icc 0 (halfIn d)) :=
    (continuous_id.add Real.continuous_sin).continuousOn
  have hmem : halfIn d - sin (halfIn d) ∈ Set.Icc ((0 : ℝ) + sin 0) (halfIn d + sin (halfIn d)) := by
    simp only [sin_zero, add_zero]
    exact ⟨htarget_pos.le, htarget_lt.le⟩
  obtain ⟨α, hα_mem, hα_eq⟩ := intermediate_value_Icc hb0.le hcont hmem
  have hα_pos : 0 < α := by
    rcases hα_mem.1.eq_or_lt with h0 | hlt
    · dsimp only at hα_eq
      rw [← h0, sin_zero, add_zero] at hα_eq; linarith
    · exact hlt
  have hα_lt_b : α < halfIn d := by
    rcases hα_mem.2.eq_or_lt with heq | hlt
    · rw [heq] at hα_eq; linarith
    · exact hlt
  have ha_le_α : halfOut d ≤ α := by
    by_contra hlt; push Not at hlt
    have hst := add_sin_strictMonoOn_Icc ⟨hα_mem.1, hα_mem.2.trans hbpi.le⟩
      ⟨ha0.le, hapi.le⟩ hlt
    linarith
  exact ⟨hg, hineq, α, hα_pos, hα_lt_b, ha_le_α, hα_eq, by linarith⟩

/-- 负到正接触处（`a + sin a = b - sin b`）的对称 `Z_inv` 反号与 `λ` 高度恒等式。 -/
theorem switch_neg_to_pos_contact_lambda {p q : Sites} (d : DiskData p q)
    (hp : SplitGate p) (hq : SplitGate q)
    (hbal : diskBalanceResidual false true d = 0)
    (hcontact : halfOut d + sin (halfOut d) = halfIn d - sin (halfIn d)) :
    Z_inv (halfIn d) (gIn false d) (yIn false d) +
      Z_inv (halfOut d) (gOut true d) (yOut true d) = 0 ∧
    gOut true d = -gIn false d - (halfIn d - halfOut d) ∧
    sin (halfIn d) * cos (gIn false d) * (1 - yIn false d) =
      sin (halfOut d) * cos (gOut true d) * (1 + yOut true d) ∧
    sin (halfIn d) * cos (gIn false d) * (1 - yIn false d) = -(p false 1) / d.r ∧
    0 < sin (halfIn d) * cos (gIn false d) * (1 - yIn false d) := by
  obtain ⟨hr, _⟩ := split_start_angle_bounds d hp false
  have hZ1 := Z_inv_start_eq d hp false
  have hZ2 := Z_inv_stop_eq d hq true
  simp only [signVal_true, signVal_false, one_mul, neg_one_mul] at hZ1 hZ2
  have hZsum : Z_inv (halfIn d) (gIn false d) (yIn false d) +
      Z_inv (halfOut d) (gOut true d) (yOut true d) = 0 := by linarith
  have hφ := balance_phi_eq d hr hbal
  simp only [signVal_true, signVal_false, one_mul, neg_one_mul] at hφ
  have hg : gOut true d = -gIn false d - (halfIn d - halfOut d) := by
    unfold gOut gIn; simp only [signVal_true, signVal_false, one_mul, neg_one_mul]; linarith
  have hlam1 : sin (halfIn d) * cos (gIn false d) * (1 - yIn false d) =
      sin (gIn false d + halfIn d) + cos d.a := by
    unfold Z_inv at hZ1; rw [sin_add]; linarith
  have hlam2 : sin (halfOut d) * cos (gOut true d) * (1 + yOut true d) =
      sin (halfOut d - gOut true d) + cos d.a := by
    unfold Z_inv at hZ2; rw [sin_sub]; linarith
  have hang : halfOut d - gOut true d = gIn false d + halfIn d := by linarith
  have hlam_eq : sin (halfIn d) * cos (gIn false d) * (1 - yIn false d) =
      sin (halfOut d) * cos (gOut true d) * (1 + yOut true d) := by
    rw [hlam1, hlam2, hang]
  have hpt_eq : sin (gIn false d + halfIn d) + cos d.a = -(p false 1) / d.r := by
    have h1 := d.start false
    have hy : p false 1 = -d.r * (cos (d.u false) - cos (π - d.a)) := by
      rw [h1]; simp [xyArc, radian]
    have hs : sin (gIn false d + halfIn d) = cos (d.u false) := by
      have harg : gIn false d + halfIn d = π / 2 - d.u false := by
        unfold halfIn gIn phiIn; simp [signVal]; ring
      rw [harg, sin_pi_div_two_sub]
    rw [hs, hy, cos_pi_sub]; field_simp [hr.ne']; ring
  have hpos : 0 < sin (halfIn d) * cos (gIn false d) * (1 - yIn false d) := by
    rw [hlam1, hpt_eq]; exact div_pos (neg_pos.mpr hp.2) hr
  exact ⟨hZsum, hg, hlam_eq, by rw [hlam1, hpt_eq], hpos⟩

/-! ## 7. 单个非退化圆的 `UpperRedTeam.SatDisk` 构造与全部几何字段定理 -/

/-- 内门非退化圆盘（两端均为 `SplitGate`）到 `UpperRedTeam.SatDisk` 的自然构造。 -/
def satDiskInterior (σ_in σ_out : Bool) {p q : Sites} (d : DiskData p q)
    (hq : SplitGate q) : SatDisk where
  r := d.r
  b := halfIn d
  a := halfOut d
  g_in := gIn σ_in d
  g_out := gOut σ_out d
  y_in := yIn σ_in d
  y_out := yOut σ_out d
  hr := (split_stop_angle_bounds d hq σ_out).1

/-- 首盘（左虚拟门 `resetLeft`，出口为 `SplitGate`）到 `UpperRedTeam.SatDisk` 的构造（`y_in = -1`）。 -/
def satDiskFirst (σ : Bool) {p q : Sites} (d : DiskData p q)
    (hq : SplitGate q) : SatDisk where
  r := d.resetLeft.r
  b := halfIn d.resetLeft
  a := halfOut d.resetLeft
  g_in := gIn σ d.resetLeft
  g_out := gOut σ d.resetLeft
  y_in := -1
  y_out := yOut σ d.resetLeft
  hr := (split_stop_angle_bounds d hq σ).1

/-- 末盘（入口为 `SplitGate`，右虚拟门 `resetRight`）到 `UpperRedTeam.SatDisk` 的构造（`y_out = +1`）。 -/
def satDiskLast (σ : Bool) {p q : Sites} (d : DiskData p q)
    (hp : SplitGate p) : SatDisk where
  r := d.resetRight.r
  b := halfIn d.resetRight
  a := halfOut d.resetRight
  g_in := gIn σ d.resetRight
  g_out := gOut σ d.resetRight
  y_in := yIn σ d.resetRight
  y_out := 1
  hr := (split_start_angle_bounds d hp σ).1

/-- **主定理（内门单圆 `SatDisk` 几何字段全证）**：
    由 `DiskData p q`、`SplitGate p`、`SplitGate q` 与 `p ≠ q` 直接推出 `satDiskInterior` 的全部几何与角域字段，
    包括 `0 < a < b < π`、`-(π/2) < g_in, g_out < π/2`、`|y_in|, |y_out| < 1`、半门长、平均轨长与 `Z_inv`。 -/
theorem satDiskInterior_fields (σ_in σ_out : Bool) {p q : Sites} (d : DiskData p q)
    (hp : SplitGate p) (hq : SplitGate q) (hne : p ≠ q) :
    let s := satDiskInterior σ_in σ_out d hq
    0 < s.r ∧ 0 < s.a ∧ s.a < s.b ∧ s.b < π ∧
    -(π / 2) < s.g_in ∧ s.g_in < π / 2 ∧
    -(π / 2) < s.g_out ∧ s.g_out < π / 2 ∧
    |s.y_in| < 1 ∧ |s.y_out| < 1 ∧
    s.r * sin s.b = toll p / 2 ∧
    s.r * sin s.a = toll q / 2 ∧
    s.r * (s.b - s.a) = (d.cost.rail true + d.cost.rail false) / 2 ∧
    Z_inv s.b s.g_in s.y_in = signVal σ_in * cos d.a ∧
    Z_inv s.a s.g_out s.y_out = signVal σ_out * cos d.a := by
  have hb := split_start_angle_bounds d hp σ_in
  have ha := split_stop_angle_bounds d hq σ_out
  refine ⟨hb.1, ha.2.2.2.2.2.1, halfOut_lt_halfIn_of_ne d hne, hb.2.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.1,
    ha.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.2.2.2.2.2.2, ha.2.2.2.2.2.2.2.2.2.2.2.2,
    (half_toll_start d).symm, (half_toll_stop d).symm,
    (rail_costs_eq_mean_pm_d d).2.2.1.symm,
    Z_inv_start_eq d hp σ_in, Z_inv_stop_eq d hq σ_out⟩

/-- **主定理（首盘含左虚拟门 `SatDisk` 几何字段全证）**：
    匹配 `StrictRun.first` 的全部条件（`SplitGate q` 与 `d.leftX < atX q`）。 -/
theorem satDiskFirst_fields (σ : Bool) {p q : Sites} (d : DiskData p q)
    (hq : SplitGate q) (_hlt : d.leftX < atX q) :
    let s := satDiskFirst σ d hq
    0 < s.r ∧ s.b = π ∧ 0 < s.a ∧ s.a < π ∧
    -(π / 2) < s.g_in ∧ s.g_in < π / 2 ∧
    -(π / 2) < s.g_out ∧ s.g_out < π / 2 ∧
    s.y_in = -1 ∧ |s.y_out| < 1 ∧
    s.r * cos s.g_in = d.x - d.leftX ∧
    s.r * sin s.a = toll q / 2 ∧
    s.r * (s.b - s.a) = (d.resetLeft.cost.rail true + d.resetLeft.cost.rail false) / 2 ∧
    Z_inv s.b s.g_in s.y_in = signVal σ * cos d.a ∧
    Z_inv s.a s.g_out s.y_out = signVal σ * cos d.a := by
  have hv := virtual_left_angles d hq σ
  have ha := split_stop_angle_bounds d.resetLeft hq σ
  refine ⟨hv.1, hv.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1,
    hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.1,
    ha.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.1,
    rfl, ha.2.2.2.2.2.2.2.2.2.2.2.2,
    hv.2.2.2.2.2.2.2.2.2.1, (half_toll_stop d.resetLeft).symm,
    (rail_costs_eq_mean_pm_d d.resetLeft).2.2.1.symm,
    hv.2.2.2.2.2.2.2.2.2.2.2, Z_inv_stop_eq d.resetLeft hq σ⟩

/-- **主定理（末盘含右虚拟门 `SatDisk` 几何字段全证）**：
    匹配 `StrictTail.last` 的全部条件（`SplitGate p` 与 `atX p < d.rightX`）。 -/
theorem satDiskLast_fields (σ : Bool) {p q : Sites} (d : DiskData p q)
    (hp : SplitGate p) (_hlt : atX p < d.rightX) :
    let s := satDiskLast σ d hp
    0 < s.r ∧ s.a = 0 ∧ 0 < s.b ∧ s.b < π ∧
    -(π / 2) < s.g_in ∧ s.g_in < π / 2 ∧
    -(π / 2) < s.g_out ∧ s.g_out < π / 2 ∧
    |s.y_in| < 1 ∧ s.y_out = 1 ∧
    s.r * cos s.g_out = d.rightX - d.x ∧
    s.r * sin s.b = toll p / 2 ∧
    s.r * (s.b - s.a) = (d.resetRight.cost.rail true + d.resetRight.cost.rail false) / 2 ∧
    Z_inv s.b s.g_in s.y_in = signVal σ * cos d.a ∧
    Z_inv s.a s.g_out s.y_out = signVal σ * cos d.a := by
  have hv := virtual_right_angles d hp σ
  have hb := split_start_angle_bounds d.resetRight hp σ
  refine ⟨hv.1, hv.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.1,
    hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.2.2.2.2.2.2, rfl,
    hv.2.2.2.2.2.2.2.2.2.1, (half_toll_start d.resetRight).symm,
    (rail_costs_eq_mean_pm_d d.resetRight).2.2.1.symm,
    Z_inv_start_eq d.resetRight hp σ, hv.2.2.2.2.2.2.2.2.2.2.2⟩

/-! ## 8. 相邻门接缝（对接 `potential_telescope_upper_bound` 的 `hgate` 与 `dx_mid`） -/

/-- 相邻两个圆盘共享 `SplitGate q` 且 `d₁.x < d₂.x` 时，自动导出接缝全部几何条件与 `a₁ < b₂`。 -/
theorem gate_seam_match (σ : Bool) {p q z : Sites} (d₁ : DiskData p q) (d₂ : DiskData q z)
    (hq : SplitGate q) (hx : d₁.x < d₂.x) :
    d₁.r * sin (halfOut d₁) = d₂.r * sin (halfIn d₂) ∧
    0 < d₁.r * sin (halfOut d₁) ∧
    phiOut d₁ = phiIn d₂ ∧
    gOut σ d₁ = gIn σ d₂ ∧
    yOut σ d₁ = yIn σ d₂ ∧
    (d₁.r * cos (halfOut d₁) - d₂.r * cos (halfIn d₂)) * cos (gOut σ d₁) = d₂.x - d₁.x ∧
    halfOut d₁ < halfIn d₂ := by
  have b1 := split_stop_angle_bounds d₁ hq σ
  have b2 := split_start_angle_bounds d₂ hq σ
  have hs1 : d₁.r * sin (halfOut d₁) = toll q / 2 := (half_toll_stop d₁).symm
  have hs2 : d₂.r * sin (halfIn d₂) = toll q / 2 := (half_toll_start d₂).symm
  have hsin_eq : d₁.r * sin (halfOut d₁) = d₂.r * sin (halfIn d₂) := hs1.trans hs2.symm
  have hsin_pos : 0 < d₁.r * sin (halfOut d₁) :=
    mul_pos b1.1 (sin_pos_of_pos_of_lt_pi b1.2.2.2.2.2.1 b1.2.2.2.2.2.2.1)
  have hch : (2 * d₁.r * sin (halfOut d₁)) • tangentOf (phiOut d₁) =
      (2 * d₂.r * sin (halfIn d₂)) • tangentOf (phiIn d₂) :=
    (chord_stop_eq d₁).symm.trans (chord_start_eq d₂)
  rw [mul_assoc 2, mul_assoc 2, ← hsin_eq] at hch
  have htan : tangentOf (phiOut d₁) = tangentOf (phiIn d₂) :=
    smul_right_injective P (by linarith) hch
  have hsinφ : sin (phiOut d₁) = sin (phiIn d₂) := by
    have h := congrArg (fun v : P => v 0) htan; simp [tangentOf] at h; linarith
  have hφ_eq : phiOut d₁ = phiIn d₂ :=
    strictMonoOn_sin.injOn ⟨b1.2.2.2.2.2.2.2.1.le, b1.2.2.2.2.2.2.2.2.1.le⟩
      ⟨b2.2.2.2.2.2.2.2.1.le, b2.2.2.2.2.2.2.2.2.1.le⟩ hsinφ
  have hg_eq : gOut σ d₁ = gIn σ d₂ := by unfold gOut gIn; rw [hφ_eq]
  have hy_eq : yOut σ d₁ = yIn σ d₂ := by
    unfold yOut yIn yFromPt; rw [hsin_eq, hφ_eq]
  have hdx : (d₁.r * cos (halfOut d₁) - d₂.r * cos (halfIn d₂)) * cos (gOut σ d₁) = d₂.x - d₁.x := by
    have hm1 := congrArg (fun v : P => v 0) (gateMid_stop_eq d₁)
    have hm2 := congrArg (fun v : P => v 0) (gateMid_start_eq d₂)
    simp only [DiskData.ctr, normalOf, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, xy0] at hm1 hm2
    unfold gOut; rw [cos_signVal_mul, ← hφ_eq] at *
    linarith
  have hcosφ_pos : 0 < cos (phiOut d₁) :=
    cos_pos_of_mem_Ioo ⟨b1.2.2.2.2.2.2.2.1, b1.2.2.2.2.2.2.2.2.1⟩
  have hrcos_gt : d₂.r * cos (halfIn d₂) < d₁.r * cos (halfOut d₁) := by
    have hdx' : (d₁.r * cos (halfOut d₁) - d₂.r * cos (halfIn d₂)) * cos (phiOut d₁) = d₂.x - d₁.x := by
      unfold gOut at hdx; rwa [cos_signVal_mul] at hdx
    nlinarith
  have hsin_diff_pos : 0 < sin (halfIn d₂ - halfOut d₁) := by
    have h1 : d₁.r * d₂.r * sin (halfIn d₂ - halfOut d₁) =
        (d₁.r * cos (halfOut d₁)) * (d₂.r * sin (halfIn d₂)) -
        (d₂.r * cos (halfIn d₂)) * (d₁.r * sin (halfOut d₁)) := by
      rw [sin_sub]; ring
    have h2 : 0 < (d₁.r * cos (halfOut d₁)) * (d₂.r * sin (halfIn d₂)) -
        (d₂.r * cos (halfIn d₂)) * (d₁.r * sin (halfOut d₁)) := by
      rw [← hsin_eq]; nlinarith
    have hrr : 0 < d₁.r * d₂.r := mul_pos b1.1 b2.1
    nlinarith
  have ha_lt_b : halfOut d₁ < halfIn d₂ := by
    by_contra hge; push Not at hge
    have hnp : sin (halfIn d₂ - halfOut d₁) ≤ 0 := by
      have h1 : 0 ≤ sin (halfOut d₁ - halfIn d₂) :=
        sin_nonneg_of_nonneg_of_le_pi (by linarith)
          (by linarith [b1.2.2.2.2.2.2.1, b2.2.2.2.2.2.1])
      rw [show halfIn d₂ - halfOut d₁ = -(halfOut d₁ - halfIn d₂) by ring, sin_neg]
      linarith
    linarith
  exact ⟨hsin_eq, hsin_pos, hφ_eq, hg_eq, hy_eq, hdx, ha_lt_b⟩

/-- 直接对接 `StrictRun` 构造子：从任意 `StrictRun L ss R` 提取其首盘（同条输入链 `ss` 的首项 `step₀`），
    并给出绑定到同一圆盘 `d` 的 `SatDisk` 几何字段。 -/
theorem strictRun_first_has_satDisk {L R : ℝ} {ss : List Step} (h : StrictRun L ss R) (σ : Bool) :
    ∃ (step₀ : Step) (rest : List Step) (s : SatDisk),
      ss = step₀ :: rest ∧
      0 < s.r ∧ s.b = π ∧ 0 < s.a ∧ s.a < π ∧
      -(π / 2) < s.g_in ∧ s.g_in < π / 2 ∧
      -(π / 2) < s.g_out ∧ s.g_out < π / 2 ∧
      s.y_in = -1 ∧ |s.y_out| < 1 ∧
      s.r * (s.b - s.a) = (step₀.rail true + step₀.rail false) / 2 := by
  cases h with
  | first d hq hlt _ =>
    have hf := satDiskFirst_fields σ d hq hlt
    exact ⟨d.resetLeft.cost, _, satDiskFirst σ d hq, rfl,
      hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1,
      hf.2.2.2.2.1, hf.2.2.2.2.2.1,
      hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1,
      hf.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.1,
      hf.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-! ## 9. 负测试与边界反例 -/

/-- 反例 1：若允许退化圆盘 `r = 0`（脱离 `SplitGate`），则不存在满足 `s.r = d.r` 的 `SatDisk`（违反 `SatDisk.hr : 0 < r`）。 -/
theorem counterexample_degenerate_zero_radius_no_satDisk :
    ∃ (p q : Sites) (d : DiskData p q), d.r = 0 ∧ ¬ ∃ s : SatDisk, s.r = d.r := by
  let p : Sites := pole 0
  let d : DiskData p p := {
    x := 0, r := 0, a := 0, hr := le_rfl, ha := le_rfl, bound := pi_pos.le,
    u := fun _ => 0, v := fun _ => 0,
    lo := fun i => by cases i <;> simp [radian, pi_pos.le],
    order := fun _ => le_rfl,
    hi := fun i => by cases i <;> simp [radian, pi_pos.le],
    start := fun i => by simp [p, pole, xyArc],
    stop := fun i => by simp [p, pole, xyArc]
  }
  refine ⟨p, p, d, rfl, ?_⟩
  rintro ⟨s, hs⟩
  have hpos := s.hr
  linarith

/-- 反例 2：非退化内门圆盘若发生换号（`σ_in = true, σ_out = false`）并保持平衡，
    则同号相位不变量 `g_in + sin b = g_out + sin a` **严格失效**。 -/
theorem counterexample_sign_switch_breaks_theta :
    ∃ (p q : Sites) (d : DiskData p q),
      SplitGate p ∧ SplitGate q ∧
      diskBalanceResidual true false d = 0 ∧
      gIn true d + sin (halfIn d) ≠ gOut false d + sin (halfOut d) := by
  -- 显式构造：`r = 1, x = 0, d.a = 1/5`, `b = π/2, φ_in = 0` (`u_t = u_f = 0`),
  -- 出口上接触 `v_t = 0`, `a ∈ (1/5, 3/10)` 满足 `a + sin a = π/2 - 1` (`v_f = π - 2a`)。
  -- 核对：`0 < d.a = 0.2 < π`, `π - d.a = π - 0.2 > π - 0.4 > π - 2a = v_f > 0`,
  -- 且 `g_in + sin b = 1 > -1 = g_out + sin a`!
  let target : ℝ := π / 2 - 1
  have hlo : (1 / 5 : ℝ) + sin (1 / 5) ≤ target := by
    have hs : sin (1 / 5 : ℝ) ≤ 1 / 5 := (Real.sin_lt (by norm_num)).le
    dsimp [target]; linarith [Real.pi_gt_d2]
  have hhi : target ≤ (3 / 10 : ℝ) + sin (3 / 10) := by
    have hs : (3 / 10 : ℝ) - (3 / 10) ^ 3 / 6 ≤ sin (3 / 10) :=
      (Real.sin_gt_sub_cube (by norm_num)).le
    dsimp [target]; linarith [Real.pi_lt_d2]
  have hcont : ContinuousOn (fun u : ℝ => u + sin u) (Set.Icc (1 / 5) (3 / 10)) :=
    (continuous_id.add Real.continuous_sin).continuousOn
  obtain ⟨a, ha_mem, ha_eq⟩ := intermediate_value_Icc (by norm_num : (1 / 5 : ℝ) ≤ 3 / 10) hcont
    ⟨hlo, hhi⟩
  have ha_lo : (1 / 5 : ℝ) ≤ a := ha_mem.1
  have ha_hi : a ≤ 3 / 10 := ha_mem.2
  have hda_pos : (0 : ℝ) < 1 / 5 := by norm_num
  have hda_lt_pi : (1 / 5 : ℝ) < π := by linarith [Real.pi_gt_three]
  let vf : ℝ := π - 2 * a
  have hvf_pos : 0 < vf := by dsimp [vf]; linarith [Real.pi_gt_three]
  have hvf_lt : vf < π - 1 / 5 := by dsimp [vf]; linarith
  let p : Sites := fun i => xyArc 0 1 (1 / 5) i 0
  let q : Sites := fun i => xyArc 0 1 (1 / 5) i (if i then 0 else vf)
  let d : DiskData p q := {
    x := 0, r := 1, a := 1 / 5,
    hr := by norm_num, ha := by norm_num, bound := hda_lt_pi.le,
    u := fun _ => 0,
    v := fun i => if i then 0 else vf,
    lo := fun i => by cases i; simp [radian]; linarith; simp [radian],
    order := fun i => by cases i <;> simp [hvf_pos.le],
    hi := fun i => by cases i; simp [radian]; linarith; simp [radian],
    start := fun _ => rfl,
    stop := fun _ => rfl
  }
  have hp_split : SplitGate p := by
    constructor
    · change 0 < 1 * 1 * (cos 0 - cos (1 / 5))
      rw [one_mul, one_mul]
      have := strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨hda_pos.le, hda_lt_pi.le⟩ hda_pos
      linarith
    · change -1 * 1 * (cos 0 - cos (π - 1 / 5)) < 0
      have := strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩
        ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ (show (0 : ℝ) < π - 1 / 5 by linarith [pi_pos])
      linarith
  have hq_split : SplitGate q := by
    constructor
    · change 0 < 1 * 1 * (cos 0 - cos (1 / 5))
      rw [one_mul, one_mul]
      have := strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨hda_pos.le, hda_lt_pi.le⟩ hda_pos
      linarith
    · change -1 * 1 * (cos vf - cos (π - 1 / 5)) < 0
      have := strictAntiOn_cos ⟨hvf_pos.le, by linarith⟩
        ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hvf_lt
      linarith
  have hhalf_in : halfIn d = π / 2 := by simp [halfIn, d]
  have hhalf_out : halfOut d = a := by simp [halfOut, d, vf]
  have hphi_in : phiIn d = 0 := by simp [phiIn, d]
  have hphi_out : phiOut d = π / 2 - a := by simp [phiOut, d, vf]; ring
  have hbal : diskBalanceResidual true false d = 0 := by
    unfold diskBalanceResidual
    rw [hhalf_in, hhalf_out, hphi_in, hphi_out, sin_pi_div_two]
    simp only [d, signVal_true, signVal_false, one_mul, neg_one_mul]
    dsimp [target] at ha_eq
    linarith
  have hneq : gIn true d + sin (halfIn d) ≠ gOut false d + sin (halfOut d) := by
    unfold gIn gOut
    rw [hhalf_in, hhalf_out, hphi_in, hphi_out, sin_pi_div_two]
    simp only [signVal_true, signVal_false, one_mul, neg_one_mul]
    dsimp [target] at ha_eq
    linarith
  exact ⟨p, q, d, hp_split, hq_split, hbal, hneq⟩

/-! ## 10. 公理审计（全部仅允许标准公理 `[propext, Classical.choice, Quot.sound]`） -/

#print axioms start_top_eq_polar
#print axioms start_bot_eq_polar
#print axioms stop_top_eq_polar
#print axioms stop_bot_eq_polar
#print axioms gateMid_start_eq
#print axioms gateMid_stop_eq
#print axioms chord_start_eq
#print axioms chord_stop_eq
#print axioms normal_perp_start
#print axioms normal_perp_stop
#print axioms half_toll_start
#print axioms half_toll_stop
#print axioms rail_costs_eq_mean_pm_d
#print axioms split_start_angle_bounds
#print axioms split_stop_angle_bounds
#print axioms halfOut_lt_halfIn_of_atX_lt
#print axioms Z_inv_start_eq
#print axioms Z_inv_stop_eq
#print axioms virtual_left_angles
#print axioms virtual_right_angles
#print axioms virtual_right_y_tendsto
#print axioms virtual_left_y_tendsto
#print axioms balance_phi_eq
#print axioms same_sign_theta_eq
#print axioms disk_same_sign_interpolation_domain
#print axioms disk_same_sign_open_interpolation_domain
#print axioms switch_pos_to_neg_contact
#print axioms switch_pos_to_neg_contact_lambda
#print axioms switch_neg_to_pos_contact
#print axioms switch_neg_to_pos_contact_lambda
#print axioms satDiskInterior_fields
#print axioms satDiskFirst_fields
#print axioms satDiskLast_fields
#print axioms gate_seam_match
#print axioms strictRun_first_has_satDisk
#print axioms counterexample_degenerate_zero_radius_no_satDisk
#print axioms counterexample_sign_switch_breaks_theta

end

end DT.Lean15D
