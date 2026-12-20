import StripSweep21
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.IntermediateValue

/-!
# Lean9C / Lean10E: 同条带捷径（Same-Strip Shortcut）与同轨道端点延拓形式化

本模块在不重复 `Normal.lean`、`Sag.lean`、`Sweep.lean` 与 `Pull.lean` 已证结论的前提下，
从底层的三角界与显式条带微分方程出发，严格消除 `Sweep` 中的导数等式与导数符号假设，
同时覆盖正向与逆向参数顺序、上轨与下轨的同轨与异轨配对，并进一步衔接 `NormalAt`、
`ArcData`、`Outer`、`Bracket`、`bracket_stop` 与相似/镜像复制条带。

Lean10E 扩展（同轨道端点）：
- 通过闭区间 `[lo, hi]` 直接参数化单调性弦界（下轨 `< 0`，上轨 `< (5/4)‖q-p‖² < 2‖q-p‖²`，
  不再需要弧长反函数 `L`）以及内点 `ArcData` 的连续性与 `25/16 < 2` 严格余量极限延拓，
  同时消除 `strip_stop_lower_rail` 与 `strip_stop_upper_rail` 中 `q` 必须为内点的限制
  （`g_p ∈ (lo, hi)`，`g_q ∈ [lo, hi]`）；并结合 `support_swap` 覆盖全部至少含一内点的相异点对。
- 严格隔离双端点情形 `{lo, hi}`：通过 `same_rail_pair_dichotomy` 精确切分剩余双端点，
  以 `*_of_normalAt` 显式标明双端点缺口，并由 `dual_endpoint_support_counterexample`
  形式化证明在不具 `NormalAt` 时仅靠下轨负法向界与 `sweep_lower` 无法排除双端点支撑。
-/

open Set Filter Topology Real
open scoped RealInnerProductSpace

namespace DT
noncomputable section

/-! ## 1. 三角界：从 `x ∈ (0.55, 0.89)` 与 `|Δ| < 0.46` 推出 `sin(arcsin x ± Δ) > 0` 及法线角余弦正性 -/

/-- 若 `0.55 < x < 0.89`，则 `0.55 < arcsin x < π / 2`。 -/
theorem arcsin_bounds_of_strip {x : ℝ} (hx_lo : 0.55 < x) (hx_hi : x < 0.89) :
    0.55 < Real.arcsin x ∧ Real.arcsin x < π / 2 := by
  have hpi : (2 : ℝ) ≤ π := Real.two_le_pi
  have hsin_eq : Real.sin (Real.arcsin x) = x :=
    Real.sin_arcsin (by linarith) (by linarith)
  constructor
  · by_contra hle
    push Not at hle
    have hmem1 : Real.arcsin x ∈ Icc (-(π / 2)) (π / 2) :=
      ⟨Real.neg_pi_div_two_le_arcsin x, Real.arcsin_le_pi_div_two x⟩
    have hmem2 : (0.55 : ℝ) ∈ Icc (-(π / 2)) (π / 2) := ⟨by linarith, by linarith⟩
    have hmono : Real.sin (Real.arcsin x) ≤ Real.sin 0.55 :=
      Real.strictMonoOn_sin.monotoneOn hmem1 hmem2 hle
    have hsin_le : Real.sin 0.55 ≤ 0.55 := Real.sin_le (by norm_num)
    linarith
  · have hle : Real.arcsin x ≤ π / 2 := Real.arcsin_le_pi_div_two x
    refine lt_of_le_of_ne hle ?_
    intro heq
    have h1 : x = 1 := by
      rw [← hsin_eq, heq, Real.sin_pi_div_two]
    linarith

/-- 核心三角正性：由 `x ∈ (0.55, 0.89)` 与 `|Δ| < 0.46` 严格推出 `sin (arcsin x + Δ) > 0`。 -/
theorem sin_arcsin_add_pos {x Δ : ℝ}
    (hx_lo : 0.55 < x) (hx_hi : x < 0.89) (hΔ : |Δ| < 0.46) :
    0 < Real.sin (Real.arcsin x + Δ) := by
  have hpi : (2 : ℝ) ≤ π := Real.two_le_pi
  obtain ⟨ha_lo, ha_hi⟩ := arcsin_bounds_of_strip hx_lo hx_hi
  obtain ⟨hΔ_lo, hΔ_hi⟩ := abs_lt.mp hΔ
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

/-- 核心三角正性（减号形式）：由 `x ∈ (0.55, 0.89)` 与 `|Δ| < 0.46` 严格推出 `sin (arcsin x - Δ) > 0`。 -/
theorem sin_arcsin_sub_pos {x Δ : ℝ}
    (hx_lo : 0.55 < x) (hx_hi : x < 0.89) (hΔ : |Δ| < 0.46) :
    0 < Real.sin (Real.arcsin x - Δ) := by
  simpa [sub_eq_add_neg] using
    sin_arcsin_add_pos hx_lo hx_hi (by simpa [abs_neg] using hΔ)

/-- 同时给出 `sin (arcsin x + Δ) > 0` 与 `sin (arcsin x - Δ) > 0`。 -/
theorem sin_arcsin_pm_pos {x Δ : ℝ}
    (hx_lo : 0.55 < x) (hx_hi : x < 0.89) (hΔ : |Δ| < 0.46) :
    0 < Real.sin (Real.arcsin x + Δ) ∧ 0 < Real.sin (Real.arcsin x - Δ) :=
  ⟨sin_arcsin_add_pos hx_lo hx_hi hΔ, sin_arcsin_sub_pos hx_lo hx_hi hΔ⟩

/-- 统一符号版：对任意 `σ^2 = 1`（即 `σ = ±1`），`sin (arcsin x + σ * Δ) > 0`。 -/
theorem sin_arcsin_sign_mul_pos {x Δ σ : ℝ}
    (hx_lo : 0.55 < x) (hx_hi : x < 0.89) (hΔ : |Δ| < 0.46) (hσ : σ ^ 2 = 1) :
    0 < Real.sin (Real.arcsin x + σ * Δ) := by
  have hσ_abs : |σ| = 1 := by
    have hsq : |σ| ^ 2 = 1 := by rw [sq_abs, hσ]
    nlinarith [abs_nonneg σ]
  exact sin_arcsin_add_pos hx_lo hx_hi (by rw [abs_mul, hσ_abs, one_mul]; exact hΔ)

/-- 同轨法线角范围估计：由 `x₁, x₂ ∈ (0.55, 0.89)` 与 `|g₁ - g₂| < 0.46`
    严格推出法线角差绝对值 `< π / 2`，因而两法线夹角余弦严格为正（无需额外数值假设）。 -/
theorem abs_normal_angle_sub_lt_pi_div_two {x₁ x₂ g₁ g₂ σ : ℝ}
    (hx₁_lo : 0.55 < x₁) (hx₁_hi : x₁ < 0.89)
    (hx₂_lo : 0.55 < x₂) (hx₂_hi : x₂ < 0.89)
    (hg : |g₁ - g₂| < 0.46) (hσ : σ ^ 2 = 1) :
    |(g₁ + σ * Real.arcsin x₁) - (g₂ + σ * Real.arcsin x₂)| < π / 2 := by
  obtain ⟨ha₁_lo, ha₁_hi⟩ := arcsin_bounds_of_strip hx₁_lo hx₁_hi
  obtain ⟨ha₂_lo, ha₂_hi⟩ := arcsin_bounds_of_strip hx₂_lo hx₂_hi
  have hσ_abs : |σ| = 1 := by
    have hsq : |σ| ^ 2 = 1 := by rw [sq_abs, hσ]
    nlinarith [abs_nonneg σ]
  have hdiff_a : |Real.arcsin x₁ - Real.arcsin x₂| < π / 2 - 0.55 :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  have hrew : (g₁ + σ * Real.arcsin x₁) - (g₂ + σ * Real.arcsin x₂) =
      (g₁ - g₂) + σ * (Real.arcsin x₁ - Real.arcsin x₂) := by ring
  rw [hrew]
  calc
    |(g₁ - g₂) + σ * (Real.arcsin x₁ - Real.arcsin x₂)|
        ≤ |g₁ - g₂| + |σ * (Real.arcsin x₁ - Real.arcsin x₂)| := abs_add_le _ _
    _ = |g₁ - g₂| + |Real.arcsin x₁ - Real.arcsin x₂| := by rw [abs_mul, hσ_abs, one_mul]
    _ < 0.46 + (π / 2 - 0.55) := add_lt_add hg hdiff_a
    _ < π / 2 := by linarith

/-- 同轨法线夹角余弦严格为正。 -/
theorem cos_normal_angle_sub_pos {x₁ x₂ g₁ g₂ σ : ℝ}
    (hx₁_lo : 0.55 < x₁) (hx₁_hi : x₁ < 0.89)
    (hx₂_lo : 0.55 < x₂) (hx₂_hi : x₂ < 0.89)
    (hg : |g₁ - g₂| < 0.46) (hσ : σ ^ 2 = 1) :
    0 < Real.cos ((g₁ + σ * Real.arcsin x₁) - (g₂ + σ * Real.arcsin x₂)) := by
  have hlt := abs_normal_angle_sub_lt_pi_div_two hx₁_lo hx₁_hi hx₂_lo hx₂_hi hg hσ
  exact Real.cos_pos_of_mem_Ioo (abs_lt.mp hlt)

/-! ## 2. 平面基向量、单位方向 `eVec`、90° 旋转 `rot90` 与具体切向投影恒等式 -/

/-- 平面标准基向量 `e₀ = (1, 0)`、`e₁ = (0, 1)`。 -/
def e0 : P := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0)
def e1 : P := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (0 : ℝ) else 1)

/-- 以线性组合构造平面向量，便于直接使用标量乘法求导法则。 -/
def linVec2 (a b : ℝ) : P := a • e0 + b • e1

@[simp] theorem linVec2_zero (a b : ℝ) : linVec2 a b 0 = a := by
  simp [linVec2, e0, e1]

@[simp] theorem linVec2_one (a b : ℝ) : linVec2 a b 1 = b := by
  simp [linVec2, e0, e1]

theorem linVec2_eta (v : P) : linVec2 (v 0) (v 1) = v := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp

/-- 平面单位方向向量 `e(θ) = (cos θ, sin θ)`。 -/
def eVec (θ : ℝ) : P := linVec2 (Real.cos θ) (Real.sin θ)

/-- 平面逆时针 90° 旋转 `J(v) = (-v₁, v₀)`（复数乘 `i`）。 -/
def rot90 (v : P) : P := linVec2 (-v 1) (v 0)

@[simp] theorem eVec_zero (θ : ℝ) : eVec θ 0 = Real.cos θ := linVec2_zero _ _
@[simp] theorem eVec_one (θ : ℝ) : eVec θ 1 = Real.sin θ := linVec2_one _ _
@[simp] theorem rot90_zero (v : P) : rot90 v 0 = -v 1 := linVec2_zero _ _
@[simp] theorem rot90_one (v : P) : rot90 v 1 = v 0 := linVec2_one _ _

theorem norm_sq_eVec (θ : ℝ) : ‖eVec θ‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, dot2]
  simp only [eVec_zero, eVec_one]
  simpa [sq] using Real.cos_sq_add_sin_sq θ

theorem norm_eVec (θ : ℝ) : ‖eVec θ‖ = 1 := by
  have hsq : ‖eVec θ‖ ^ 2 = 1 := norm_sq_eVec θ
  nlinarith [norm_nonneg (eVec θ)]

theorem eVec_ne_zero (θ : ℝ) : eVec θ ≠ 0 := by
  intro h
  have h1 := norm_eVec θ
  rw [h, norm_zero] at h1
  norm_num at h1

theorem norm_rot90 (v : P) : ‖rot90 v‖ = ‖v‖ := by
  have hsq : ‖rot90 v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, dot2, dot2]
    simp only [rot90_zero, rot90_one]
    ring
  nlinarith [norm_nonneg (rot90 v), norm_nonneg v]

theorem inner_eVec_eVec (α β : ℝ) : ⟪eVec α, eVec β⟫ = Real.cos (α - β) := by
  rw [dot2]
  simp only [eVec_zero, eVec_one, Real.cos_sub]

theorem inner_rot90_eVec (α β : ℝ) : ⟪rot90 (eVec α), eVec β⟫ = -Real.sin (α - β) := by
  rw [dot2]
  simp only [rot90_zero, rot90_one, eVec_zero, eVec_one, Real.sin_sub]
  ring

theorem inner_rot90_rot90 (u v : P) : ⟪rot90 u, rot90 v⟫ = ⟪u, v⟫ := by
  rw [dot2, dot2]
  simp only [rot90_zero, rot90_one]
  ring

theorem hasDerivAt_eVec (θ : ℝ) : HasDerivAt eVec (rot90 (eVec θ)) θ := by
  have h : HasDerivAt (fun t => Real.cos t • e0 + Real.sin t • e1)
      ((-Real.sin θ) • e0 + Real.cos θ • e1) θ :=
    ((Real.hasDerivAt_cos θ).smul_const e0).add ((Real.hasDerivAt_sin θ).smul_const e1)
  have heq : (-Real.sin θ) • e0 + Real.cos θ • e1 = rot90 (eVec θ) := by
    apply PiLp.ext
    intro i
    fin_cases i
    · change ((-Real.sin θ) • e0 + Real.cos θ • e1) 0 = rot90 (eVec θ) 0
      simp [e0, e1]
    · change ((-Real.sin θ) • e0 + Real.cos θ • e1) 1 = rot90 (eVec θ) 1
      simp [e0, e1]
  rw [← heq]
  exact h

/-- `e(g)` 在旋转正交标架 `{e(g + σ a), J(e(g + σ a))}` 下的精确分解：
    `e(g) = cos a • e(g + σ a) - (σ * sin a) • J(e(g + σ a))`。 -/
theorem eVec_decomp (g a σ : ℝ) (hσ : σ ^ 2 = 1) :
    eVec g = Real.cos a • eVec (g + σ * a) - (σ * Real.sin a) • rot90 (eVec (g + σ * a)) := by
  have h1 : σ = 1 ∨ σ = -1 := by
    rcases mul_eq_zero.mp (show (σ - 1) * (σ + 1) = 0 by nlinarith) with h | h
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  apply PiLp.ext
  intro i
  fin_cases i
  · change eVec g 0 = (Real.cos a • eVec (g + σ * a) - (σ * Real.sin a) • rot90 (eVec (g + σ * a))) 0
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, eVec_zero, rot90_zero, eVec_one]
    rcases h1 with rfl | rfl
    · have hcos : Real.cos g = Real.cos ((g + 1 * a) - a) := by congr 1; ring
      rw [hcos, Real.cos_sub]; ring
    · have hcos : Real.cos g = Real.cos ((g + (-1) * a) + a) := by congr 1; ring
      rw [hcos, Real.cos_add]; ring
  · change eVec g 1 = (Real.cos a • eVec (g + σ * a) - (σ * Real.sin a) • rot90 (eVec (g + σ * a))) 1
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, eVec_one, rot90_one, eVec_zero]
    rcases h1 with rfl | rfl
    · have hsin : Real.sin g = Real.sin ((g + 1 * a) - a) := by congr 1; ring
      rw [hsin, Real.sin_sub]; ring
    · have hsin : Real.sin g = Real.sin ((g + (-1) * a) + a) := by congr 1; ring
      rw [hsin, Real.sin_add]; ring

/-- 具体轨道单位切向：`τ_σ(g, x) = (-σ) • J(e(g + σ arcsin x))`。
    上轨 `σ = 1` 时为 `-i e(g + a)`；下轨 `σ = -1` 时为 `+i e(g - a)`。 -/
def railTangent (σ g x : ℝ) : P := (-σ) • rot90 (eVec (g + σ * Real.arcsin x))

/-- 具体切向投影精确恒等式：
    轨道单位切向 `τ_σ(s, x)` 与任意前进轴 `e(g₀)` 的内积严格等于 `sin (arcsin x + σ * (s - g₀))`。 -/
theorem inner_railTangent_eVec (σ s g₀ x : ℝ) (hσ : σ ^ 2 = 1) :
    ⟪railTangent σ s x, eVec g₀⟫ = Real.sin (Real.arcsin x + σ * (s - g₀)) := by
  rw [railTangent, real_inner_smul_left, inner_rot90_eVec]
  have h1 : σ = 1 ∨ σ = -1 := by
    rcases mul_eq_zero.mp (show (σ - 1) * (σ + 1) = 0 by nlinarith) with h | h
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  rcases h1 with rfl | rfl
  · simp only [one_mul, neg_mul, mul_neg, neg_neg]
    congr 1; ring
  · simp only [neg_neg, one_mul, neg_mul]
    rw [← Real.sin_neg]
    congr 1; ring

/-- 由具体切向投影恒等式与三角正性直接推出切向在任意前进轴上的投影严格为正。 -/
theorem inner_railTangent_eVec_pos {σ s g₀ x : ℝ}
    (hx_lo : 0.55 < x) (hx_hi : x < 0.89) (hg : |s - g₀| < 0.46) (hσ : σ ^ 2 = 1) :
    0 < ⟪railTangent σ s x, eVec g₀⟫ := by
  rw [inner_railTangent_eVec σ s g₀ x hσ]
  exact sin_arcsin_sign_mul_pos hx_lo hx_hi hg hσ

/-! ## 3. 显式条带微分模型 `StripData`、轨道求导、投影单调性与圆幂导数消除 -/

/-- 同条带显式微分几何数据（对应论文第 6 节方程 (320)-(325)）：
    仅包含参数区间 `[lo, hi]`、宽度 `< 0.46`、以及 `x, r, O` 满足的 ODE 与基本正性范围，
    不假设任何圆幂导数符号、`Sweep` 条件或法向条件。 -/
structure StripData where
  lo : ℝ
  hi : ℝ
  O : ℝ → P
  r : ℝ → ℝ
  x : ℝ → ℝ
  x' : ℝ → ℝ
  width_lt : hi - lo < 0.46
  hx_lo : ∀ g ∈ Icc lo hi, 0.55 < x g
  hx_hi : ∀ g ∈ Icc lo hi, x g < 0.89
  hr_pos : ∀ g ∈ Icc lo hi, 0 < r g
  hxp_pos : ∀ g ∈ Icc lo hi, 0 < 1 + x' g
  hd_x : ∀ g ∈ Icc lo hi, HasDerivAt x (x' g) g
  hd_r : ∀ g ∈ Icc lo hi, HasDerivAt r (-(r g * (1 + x' g) / x g)) g
  hd_O : ∀ g ∈ Icc lo hi,
    HasDerivAt O ((r g * (1 + x' g) / (x g * Real.sqrt (1 - x g ^ 2))) • eVec g) g

namespace StripData

variable (S : StripData)

/-- 余弦辅助量 `c(g) = √(1 - x(g)²)`。 -/
def c (g : ℝ) : ℝ := Real.sqrt (1 - S.x g ^ 2)

/-- 半张角 `a(g) = arcsin(x(g))`。 -/
def angle (g : ℝ) : ℝ := Real.arcsin (S.x g)

/-- 外法线角 `θ_σ(g) = g + σ * a(g)`。 -/
def normalAngle (σ g : ℝ) : ℝ := g + σ * S.angle g

/-- 外法向量 `n_σ(g) = e(g + σ * a(g))`。 -/
def normal (σ g : ℝ) : P := eVec (S.normalAngle σ g)

/-- 轨道点 `p_σ(g) = O(g) + r(g) • n_σ(g)`（`σ = 1` 上轨，`σ = -1` 下轨）。 -/
def rail (σ g : ℝ) : P := S.O g + S.r g • S.normal σ g

/-- 轨道单位切向 `τ_σ(g) = (-σ) • J(n_σ(g))`。 -/
def tangent (σ g : ℝ) : P := railTangent σ g (S.x g)

/-- 轨道速率 `v_σ(g) = r(g) * (1 / c(g) - σ)`。 -/
def speed (σ g : ℝ) : ℝ := S.r g * (1 / S.c g - σ)

/-- 圆心前进速率标量 `s_O(g) = r(g) * (1 + x'(g)) / (x(g) * c(g))`。 -/
def centerSpeed (g : ℝ) : ℝ := S.r g * (1 + S.x' g) / (S.x g * S.c g)

/-- 半径导数公式 `r'(g) = -r(g) * (1 + x'(g)) / x(g)`。 -/
def rDeriv (g : ℝ) : ℝ := -(S.r g * (1 + S.x' g) / S.x g)

/-- 圆心速度向量 `O'(g) = s_O(g) • e(g)`。 -/
def centerDeriv (g : ℝ) : P := S.centerSpeed g • eVec g

/-- 轨道带号曲率 `κ_σ(g) = σ * (c(g) + σ * x'(g)) / (r(g) * (1 - σ * c(g)))`。 -/
def curvature (σ g : ℝ) : ℝ :=
  σ * (S.c g + σ * S.x' g) / (S.r g * (1 - σ * S.c g))

theorem x_pos {g : ℝ} (hg : g ∈ Icc S.lo S.hi) : 0 < S.x g := by
  linarith [S.hx_lo g hg]

theorem one_sub_x_sq_pos {g : ℝ} (hg : g ∈ Icc S.lo S.hi) : 0 < 1 - S.x g ^ 2 := by
  have h1 := S.hx_lo g hg
  have h2 := S.hx_hi g hg
  nlinarith

theorem c_pos {g : ℝ} (hg : g ∈ Icc S.lo S.hi) : 0 < S.c g :=
  Real.sqrt_pos.mpr (S.one_sub_x_sq_pos hg)

theorem c_lt_one {g : ℝ} (hg : g ∈ Icc S.lo S.hi) : S.c g < 1 := by
  have hx := S.x_pos hg
  have hsq : 1 - S.x g ^ 2 < 1 ^ 2 := by nlinarith
  exact (Real.sqrt_lt' (by norm_num)).mpr hsq

theorem c_sq {g : ℝ} (hg : g ∈ Icc S.lo S.hi) : S.c g ^ 2 = 1 - S.x g ^ 2 :=
  Real.sq_sqrt (S.one_sub_x_sq_pos hg).le

theorem sin_angle {g : ℝ} (hg : g ∈ Icc S.lo S.hi) : Real.sin (S.angle g) = S.x g :=
  Real.sin_arcsin (by linarith [S.hx_lo g hg]) (by linarith [S.hx_hi g hg])

theorem cos_angle {g : ℝ} (_hg : g ∈ Icc S.lo S.hi) : Real.cos (S.angle g) = S.c g :=
  Real.cos_arcsin (S.x g)

theorem speed_pos {σ g : ℝ} (hσ : σ ^ 2 = 1) (hg : g ∈ Icc S.lo S.hi) :
    0 < S.speed σ g := by
  have hr := S.hr_pos g hg
  have hc0 := S.c_pos hg
  have hc1 := S.c_lt_one hg
  have hinv : 1 < 1 / S.c g := (one_lt_div hc0).mpr hc1
  have hσ_le : σ ≤ 1 := by nlinarith
  exact mul_pos hr (by linarith)

theorem centerSpeed_pos {g : ℝ} (hg : g ∈ Icc S.lo S.hi) : 0 < S.centerSpeed g := by
  unfold centerSpeed
  exact div_pos (mul_pos (S.hr_pos g hg) (S.hxp_pos g hg)) (mul_pos (S.x_pos hg) (S.c_pos hg))

theorem abs_sub_lt_width {g₁ g₂ : ℝ}
    (hg₁ : g₁ ∈ Icc S.lo S.hi) (hg₂ : g₂ ∈ Icc S.lo S.hi) :
    |g₁ - g₂| < 0.46 := by
  have hle : |g₁ - g₂| ≤ S.hi - S.lo :=
    abs_le.mpr ⟨by linarith [hg₁.1, hg₂.2], by linarith [hg₁.2, hg₂.1]⟩
  exact lt_of_le_of_lt hle S.width_lt

theorem hasDerivAt_angle {g : ℝ} (hg : g ∈ Icc S.lo S.hi) :
    HasDerivAt S.angle (S.x' g / S.c g) g := by
  have h1 := S.hx_lo g hg
  have h2 := S.hx_hi g hg
  have hda : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - S.x g ^ 2)) (S.x g) :=
    Real.hasDerivAt_arcsin (by linarith) (by linarith)
  have hcomp := hda.comp g (S.hd_x g hg)
  have hval : 1 / Real.sqrt (1 - S.x g ^ 2) * S.x' g = S.x' g / S.c g := by
    unfold c; ring
  rw [hval] at hcomp
  exact hcomp

theorem hasDerivAt_normalAngle {σ g : ℝ} (hg : g ∈ Icc S.lo S.hi) :
    HasDerivAt (S.normalAngle σ) (1 + σ * (S.x' g / S.c g)) g := by
  exact (hasDerivAt_id' g).add ((S.hasDerivAt_angle hg).const_mul σ)

theorem hasDerivAt_normal {σ g : ℝ} (hg : g ∈ Icc S.lo S.hi) :
    HasDerivAt (S.normal σ) ((1 + σ * (S.x' g / S.c g)) • rot90 (S.normal σ g)) g := by
  exact (hasDerivAt_eVec (S.normalAngle σ g)).scomp g (S.hasDerivAt_normalAngle hg)

/-- 从 ODE 直接推出轨道精确导数 `p_σ'(g) = v_σ(g) • τ_σ(g)`，法向分量精确相消为零。 -/
theorem hasDerivAt_rail {σ g : ℝ} (hσ : σ ^ 2 = 1) (hg : g ∈ Icc S.lo S.hi) :
    HasDerivAt (S.rail σ) (S.speed σ g • S.tangent σ g) g := by
  have hO := S.hd_O g hg
  have hr := S.hd_r g hg
  have hn := S.hasDerivAt_normal (σ := σ) hg
  have hsum : HasDerivAt (S.rail σ)
      ((S.r g * (1 + S.x' g) / (S.x g * S.c g)) • eVec g +
        (S.r g • ((1 + σ * (S.x' g / S.c g)) • rot90 (S.normal σ g)) +
          (-(S.r g * (1 + S.x' g) / S.x g)) • S.normal σ g)) g :=
    hO.add (hr.smul hn)
  have hdecomp : eVec g = S.c g • S.normal σ g - (σ * S.x g) • rot90 (S.normal σ g) := by
    have h := eVec_decomp g (S.angle g) σ hσ
    rw [S.cos_angle hg, S.sin_angle hg] at h
    exact h
  have hx0 : S.x g ≠ 0 := (S.x_pos hg).ne'
  have hc0 : S.c g ≠ 0 := (S.c_pos hg).ne'
  have hσ_cases : σ = 1 ∨ σ = -1 := by
    rcases mul_eq_zero.mp (show (σ - 1) * (σ + 1) = 0 by nlinarith) with h | h
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  have hcoeff_n :
      S.r g * (1 + S.x' g) / (S.x g * S.c g) * S.c g + -(S.r g * (1 + S.x' g) / S.x g) = 0 := by
    field_simp [hx0, hc0]; ring
  have hcoeff_t :
      -(S.r g * (1 + S.x' g) / (S.x g * S.c g) * (σ * S.x g)) +
        S.r g * (1 + σ * (S.x' g / S.c g)) =
      -(σ * S.speed σ g) := by
    unfold speed
    rcases hσ_cases with rfl | rfl <;> field_simp [hx0, hc0] <;> ring
  have hderiv_eq :
      (S.r g * (1 + S.x' g) / (S.x g * S.c g)) • eVec g +
        (S.r g • ((1 + σ * (S.x' g / S.c g)) • rot90 (S.normal σ g)) +
          (-(S.r g * (1 + S.x' g) / S.x g)) • S.normal σ g) =
      S.speed σ g • S.tangent σ g := by
    rw [hdecomp, smul_sub, smul_smul, smul_smul, smul_smul]
    have hrhs :
        (S.r g * (1 + S.x' g) / (S.x g * S.c g) * S.c g) • S.normal σ g -
          (S.r g * (1 + S.x' g) / (S.x g * S.c g) * (σ * S.x g)) • rot90 (S.normal σ g) +
          ((S.r g * (1 + σ * (S.x' g / S.c g))) • rot90 (S.normal σ g) +
            (-(S.r g * (1 + S.x' g) / S.x g)) • S.normal σ g) =
        (S.r g * (1 + S.x' g) / (S.x g * S.c g) * S.c g + -(S.r g * (1 + S.x' g) / S.x g)) •
            S.normal σ g +
          (-(S.r g * (1 + S.x' g) / (S.x g * S.c g) * (σ * S.x g)) +
            S.r g * (1 + σ * (S.x' g / S.c g))) • rot90 (S.normal σ g) := by
      module
    rw [hrhs, hcoeff_n, zero_smul, zero_add, hcoeff_t]
    unfold tangent railTangent normal normalAngle angle
    module
  rw [hderiv_eq] at hsum
  exact hsum

/-- 消除 `Sweep` 中的圆幂导数等式假设：对任意 `g ∈ [lo, hi]` 与 `σ = ±1`，
    `⟪O(g) - p_σ(g), O'(g)⟫ = r(g) * r'(g)` 精确成立。 -/
theorem inner_center_sub_rail_deriv {σ g : ℝ} (hσ : σ ^ 2 = 1) (hg : g ∈ Icc S.lo S.hi) :
    ⟪S.O g - S.rail σ g, S.centerDeriv g⟫ = S.r g * S.rDeriv g := by
  have hsub : S.O g - S.rail σ g = (-S.r g) • S.normal σ g := by
    unfold rail; module
  rw [hsub, centerDeriv, real_inner_smul_left, real_inner_smul_right]
  have hdot : ⟪S.normal σ g, eVec g⟫ = S.c g := by
    rw [normal, inner_eVec_eVec]
    have h1 : σ = 1 ∨ σ = -1 := by
      rcases mul_eq_zero.mp (show (σ - 1) * (σ + 1) = 0 by nlinarith) with h | h
      · exact .inl (by linarith)
      · exact .inr (by linarith)
    rcases h1 with rfl | rfl
    · have harg : S.normalAngle 1 g - g = S.angle g := by unfold normalAngle; ring
      rw [harg, S.cos_angle hg]
    · have harg : S.normalAngle (-1) g - g = -S.angle g := by unfold normalAngle; ring
      rw [harg, Real.cos_neg, S.cos_angle hg]
  rw [hdot]
  have hc0 : S.c g ≠ 0 := (S.c_pos hg).ne'
  have hx0 : S.x g ≠ 0 := (S.x_pos hg).ne'
  unfold centerSpeed rDeriv
  field_simp [hx0, hc0]

/-- 轨道点到圆心距离平方恒等于 `r(g)²`。 -/
theorem norm_sq_center_sub_rail {σ g : ℝ} :
    ‖S.O g - S.rail σ g‖ ^ 2 = (S.r g) ^ 2 := by
  have hsub : S.O g - S.rail σ g = (-S.r g) • S.normal σ g := by
    unfold rail; module
  rw [hsub, norm_smul, Real.norm_eq_abs, normal, norm_eVec, mul_one, sq_abs, neg_sq]

/-- 同门两点严格相异（距离为 `2 r(g) x(g) > 0`）。 -/
theorem rail_gate_ne {σ g : ℝ} (hσ : σ ^ 2 = 1) (hg : g ∈ Icc S.lo S.hi) :
    S.rail σ g ≠ S.rail (-σ) g := by
  intro heq
  have hsub : S.rail σ g - S.rail (-σ) g = 0 := sub_eq_zero.mpr heq
  have hdot : ⟪S.rail σ g - S.rail (-σ) g, rot90 (eVec g)⟫ = 0 := by
    rw [hsub, inner_zero_left]
  have hcalc : ⟪S.rail σ g - S.rail (-σ) g, rot90 (eVec g)⟫ = 2 * σ * S.r g * S.x g := by
    have hdiff : S.rail σ g - S.rail (-σ) g =
        S.r g • (S.normal σ g - S.normal (-σ) g) := by
      unfold rail; module
    rw [hdiff, real_inner_smul_left, inner_sub_left]
    have h1 (τ : ℝ) (hτ : τ ^ 2 = 1) : ⟪S.normal τ g, rot90 (eVec g)⟫ = τ * S.x g := by
      rw [real_inner_comm, normal, inner_rot90_eVec]
      have hcase : τ = 1 ∨ τ = -1 := by
        rcases mul_eq_zero.mp (show (τ - 1) * (τ + 1) = 0 by nlinarith) with h | h
        · exact .inl (by linarith)
        · exact .inr (by linarith)
      rcases hcase with rfl | rfl
      · have harg : g - S.normalAngle 1 g = -S.angle g := by unfold normalAngle; ring
        rw [harg, Real.sin_neg, neg_neg, S.sin_angle hg, one_mul]
      · have harg : g - S.normalAngle (-1) g = S.angle g := by unfold normalAngle; ring
        rw [harg, S.sin_angle hg]; ring
    rw [h1 σ hσ, h1 (-σ) (by simpa [neg_sq] using hσ)]
    ring
  rw [hcalc] at hdot
  have hσ_ne : σ ≠ 0 := by intro hz; rw [hz] at hσ; norm_num at hσ
  have hnz : 2 * σ * S.r g * S.x g ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hσ_ne) (S.hr_pos g hg).ne')
      (S.x_pos hg).ne'
  exact hnz hdot

/-- 沿任意前进轴 `e(g₀)` 的轨道投影导数严格为正。 -/
theorem hasDerivAt_rail_proj_pos {σ s g₀ : ℝ} (hσ : σ ^ 2 = 1)
    (hs : s ∈ Icc S.lo S.hi) (hg₀ : g₀ ∈ Icc S.lo S.hi) :
    HasDerivAt (fun u => ⟪S.rail σ u, eVec g₀⟫)
      (S.speed σ s * Real.sin (S.angle s + σ * (s - g₀))) s ∧
    0 < S.speed σ s * Real.sin (S.angle s + σ * (s - g₀)) := by
  have hd : HasDerivAt (fun u => ⟪S.rail σ u, eVec g₀⟫)
      ⟪S.speed σ s • S.tangent σ s, eVec g₀⟫ s := by
    have h := (S.hasDerivAt_rail hσ hs).inner ℝ (hasDerivAt_const s (eVec g₀))
    simpa [inner_zero_right, add_zero] using h
  rw [real_inner_smul_left, tangent, inner_railTangent_eVec σ s g₀ (S.x s) hσ] at hd
  refine ⟨hd, mul_pos (S.speed_pos hσ hs) ?_⟩
  exact sin_arcsin_sign_mul_pos (S.hx_lo s hs) (S.hx_hi s hs) (S.abs_sub_lt_width hs hg₀) hσ

/-- 沿任意前进轴 `e(g₀)` 的轨道投影在整段 `[lo, hi]` 上严格递增。 -/
theorem rail_proj_strictMonoOn {σ g₀ : ℝ} (hσ : σ ^ 2 = 1) (hg₀ : g₀ ∈ Icc S.lo S.hi) :
    StrictMonoOn (fun u => ⟪S.rail σ u, eVec g₀⟫) (Icc S.lo S.hi) := by
  have hcont : ContinuousOn (fun u => ⟪S.rail σ u, eVec g₀⟫) (Icc S.lo S.hi) :=
    fun s hs => (S.hasDerivAt_rail_proj_pos hσ hs hg₀).1.continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Icc S.lo S.hi) hcont ?_
  rw [interior_Icc]
  intro s hs
  obtain ⟨hd, hpos⟩ := S.hasDerivAt_rail_proj_pos hσ (Ioo_subset_Icc_self hs) hg₀
  rw [hd.deriv]
  exact hpos

/-- 由投影严格单调直接推出同轨不同参数点必不重合（`p ≠ q` 无需另行假设）。 -/
theorem rail_ne_of_ne {σ g₁ g₂ : ℝ} (hσ : σ ^ 2 = 1)
    (hg₁ : g₁ ∈ Icc S.lo S.hi) (hg₂ : g₂ ∈ Icc S.lo S.hi) (hne : g₁ ≠ g₂) :
    S.rail σ g₁ ≠ S.rail σ g₂ := by
  intro heq
  have hproj : ⟪S.rail σ g₁, eVec g₁⟫ = ⟪S.rail σ g₂, eVec g₁⟫ := by rw [heq]
  exact hne ((S.rail_proj_strictMonoOn hσ hg₁).injOn hg₁ hg₂ hproj)

/-- 正向（`g_q < g`）：`⟪p_σ(g) - p_σ(g_q), O'(g)⟫ > 0`。 -/
theorem inner_rail_sub_centerDeriv_pos_fwd {σ g_q g : ℝ} (hσ : σ ^ 2 = 1)
    (hq : g_q ∈ Icc S.lo S.hi) (hg : g ∈ Icc S.lo S.hi) (hlt : g_q < g) :
    0 < ⟪S.rail σ g - S.rail σ g_q, S.centerDeriv g⟫ := by
  have hmono := S.rail_proj_strictMonoOn hσ hg hq hg hlt
  have hproj : 0 < ⟪S.rail σ g - S.rail σ g_q, eVec g⟫ := by
    rw [inner_sub_left]; linarith
  rw [centerDeriv, real_inner_smul_right]
  exact mul_pos (S.centerSpeed_pos hg) hproj

/-- 逆向（`g < g_q`）：两个因子同换向，故 `⟪p_σ(g) - p_σ(g_q), (-1) • O'(g)⟫ > 0`。 -/
theorem inner_rail_sub_centerDeriv_pos_rev {σ g_q g : ℝ} (hσ : σ ^ 2 = 1)
    (hq : g_q ∈ Icc S.lo S.hi) (hg : g ∈ Icc S.lo S.hi) (hlt : g < g_q) :
    0 < ⟪S.rail σ g - S.rail σ g_q, (-1 : ℝ) • S.centerDeriv g⟫ := by
  have hmono := S.rail_proj_strictMonoOn hσ hg hg hq hlt
  have hproj : ⟪S.rail σ g - S.rail σ g_q, eVec g⟫ < 0 := by
    rw [inner_sub_left]; linarith
  rw [centerDeriv, smul_smul, real_inner_smul_right]
  have hcs := S.centerSpeed_pos hg
  nlinarith

/-! ## 4. 接入 `Sweep`（正向、逆向与统一版）、`sweep_lower` 及 `NormalAt` -/

/-- 正向构造 `Sweep`（`g_q < g_p`），同时覆盖同轨与异轨（任意 `σ_p, σ_q = ±1`），
    完全消除导数等式与导数正号假设。 -/
theorem strip_sweep_fwd {σ_p σ_q g_p g_q : ℝ}
    (hσp : σ_p ^ 2 = 1) (hσq : σ_q ^ 2 = 1)
    (hp : g_p ∈ Icc S.lo S.hi) (hq : g_q ∈ Icc S.lo S.hi) (hlt : g_q < g_p) :
    Sweep (S.rail σ_p g_p) (S.rail σ_q g_q) (S.normal σ_p g_p) (S.rail (-σ_p) g_p) := by
  let d : ℝ := g_p - g_q
  let γ : ℝ → ℝ := fun t => g_q + t
  have hd : 0 < d := sub_pos.mpr hlt
  have hγ0 : γ 0 = g_q := by simp [γ]
  have hγd : γ d = g_p := by simp [γ, d]
  have hγ_mem : ∀ t ∈ Icc 0 d, γ t ∈ Icc S.lo S.hi := by
    intro t ht
    exact ⟨by linarith [hq.1, ht.1], by linarith [hp.2, ht.2]⟩
  refine ⟨d, fun t => S.O (γ t), fun t => S.r (γ t), hd, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hγ0] using S.norm_sq_center_sub_rail (σ := σ_q) (g := g_q)
  · simpa [hγd] using S.hr_pos g_p hp
  · simp [hγd, rail]
  · simpa [hγd] using S.norm_sq_center_sub_rail (σ := σ_p) (g := g_p)
  · simpa [hγd] using S.norm_sq_center_sub_rail (σ := -σ_p) (g := g_p)
  · exact S.rail_gate_ne hσp hp
  · intro t ht
    have hgt : γ t ∈ Icc S.lo S.hi := hγ_mem t ht
    have hdγ : HasDerivAt γ 1 t := by
      have h : HasDerivAt (fun u : ℝ => g_q + u) (0 + 1) t :=
        (hasDerivAt_const t g_q).add (hasDerivAt_id' t)
      simpa [γ] using h
    refine ⟨S.centerDeriv (γ t), S.rDeriv (γ t), S.rail σ_q (γ t), ?_, ?_, ?_, ?_⟩
    · have h := (S.hd_O (γ t) hgt).scomp t hdγ
      simpa [Function.comp_def, centerDeriv, centerSpeed, c, one_smul] using h
    · have h := (S.hd_r (γ t) hgt).comp t hdγ
      simpa [Function.comp_def, rDeriv, mul_one] using h
    · exact S.inner_center_sub_rail_deriv hσq hgt
    · intro ht_pos
      exact S.inner_rail_sub_centerDeriv_pos_fwd hσq hq hgt (by dsimp [γ]; linarith)

/-- 逆向构造 `Sweep`（`g_p < g_q`），通过参数反向 `γ(t) = g_q - t` 让速度与位移同换向，
    同样同时覆盖同轨与异轨（任意 `σ_p, σ_q = ±1`），完全消除导数假设。 -/
theorem strip_sweep_rev {σ_p σ_q g_p g_q : ℝ}
    (hσp : σ_p ^ 2 = 1) (hσq : σ_q ^ 2 = 1)
    (hp : g_p ∈ Icc S.lo S.hi) (hq : g_q ∈ Icc S.lo S.hi) (hlt : g_p < g_q) :
    Sweep (S.rail σ_p g_p) (S.rail σ_q g_q) (S.normal σ_p g_p) (S.rail (-σ_p) g_p) := by
  let d : ℝ := g_q - g_p
  let γ : ℝ → ℝ := fun t => g_q - t
  have hd : 0 < d := sub_pos.mpr hlt
  have hγ0 : γ 0 = g_q := by simp [γ]
  have hγd : γ d = g_p := by simp [γ, d]
  have hγ_mem : ∀ t ∈ Icc 0 d, γ t ∈ Icc S.lo S.hi := by
    intro t ht
    exact ⟨by linarith [hp.1, ht.2], by linarith [hq.2, ht.1]⟩
  refine ⟨d, fun t => S.O (γ t), fun t => S.r (γ t), hd, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hγ0] using S.norm_sq_center_sub_rail (σ := σ_q) (g := g_q)
  · simpa [hγd] using S.hr_pos g_p hp
  · simp [hγd, rail]
  · simpa [hγd] using S.norm_sq_center_sub_rail (σ := σ_p) (g := g_p)
  · simpa [hγd] using S.norm_sq_center_sub_rail (σ := -σ_p) (g := g_p)
  · exact S.rail_gate_ne hσp hp
  · intro t ht
    have hgt : γ t ∈ Icc S.lo S.hi := hγ_mem t ht
    have hdγ : HasDerivAt γ (-1) t := by
      have h : HasDerivAt (fun u : ℝ => g_q - u) (0 - 1) t :=
        (hasDerivAt_const t g_q).sub (hasDerivAt_id' t)
      simpa [γ] using h
    refine ⟨(-1 : ℝ) • S.centerDeriv (γ t), -(S.rDeriv (γ t)), S.rail σ_q (γ t), ?_, ?_, ?_, ?_⟩
    · have h := (S.hd_O (γ t) hgt).scomp t hdγ
      simpa [Function.comp_def, centerDeriv, centerSpeed, c] using h
    · have h := (S.hd_r (γ t) hgt).comp t hdγ
      simpa [Function.comp_def, rDeriv] using h
    · rw [real_inner_smul_right, S.inner_center_sub_rail_deriv hσq hgt]
      ring
    · intro ht_pos
      exact S.inner_rail_sub_centerDeriv_pos_rev hσq hq hgt (by dsimp [γ]; linarith)

/-- 统一同条带 `Sweep` 定理：只要 `g_p ≠ g_q`，自动覆盖正向与逆向、同轨与异轨的全部 8 种情形。 -/
theorem strip_sweep {σ_p σ_q g_p g_q : ℝ}
    (hσp : σ_p ^ 2 = 1) (hσq : σ_q ^ 2 = 1)
    (hp : g_p ∈ Icc S.lo S.hi) (hq : g_q ∈ Icc S.lo S.hi) (hne : g_p ≠ g_q) :
    Sweep (S.rail σ_p g_p) (S.rail σ_q g_q) (S.normal σ_p g_p) (S.rail (-σ_p) g_p) := by
  rcases hne.lt_or_gt with hlt | hgt
  · exact S.strip_sweep_rev hσp hσq hp hq hlt
  · exact S.strip_sweep_fwd hσp hσq hp hq hgt

/-- 直接接入已证 `Sweep.sweep_lower`，得到下侧严格比较不等式（不重复其证明）。 -/
theorem strip_sweep_lower {σ_p σ_q g_p g_q : ℝ}
    (hσp : σ_p ^ 2 = 1) (hσq : σ_q ^ 2 = 1)
    (hp : g_p ∈ Icc S.lo S.hi) (hq : g_q ∈ Icc S.lo S.hi) (hne : g_p ≠ g_q) :
    ⟪S.normal σ_p g_p, S.rail (-σ_p) g_p - S.rail σ_p g_p⟫ *
        ‖S.rail σ_q g_q - S.rail σ_p g_p‖ ^ 2 <
    ⟪S.normal σ_p g_p, S.rail σ_q g_q - S.rail σ_p g_p⟫ *
        ‖S.rail (-σ_p) g_p - S.rail σ_p g_p‖ ^ 2 :=
  sweep_lower (S.strip_sweep hσp hσq hp hq hne)

/-- 通用重参数化引理：若曲线在 `g₀` 处导数为 `λ • J(n)`（`λ ≠ 0, n ≠ 0`）且局部落在 `K` 中，
    则由线性重参数（自动处理缩放与反向）推出 `NormalAt K (f g₀) n`。 -/
theorem normalAt_of_curve {K : Set P} {f : ℝ → P} {n : P} {g₀ lam : ℝ}
    (hn : n ≠ 0) (hlam : lam ≠ 0)
    (hd : HasDerivAt f (lam • rot90 n) g₀)
    (hmem : ∀ᶠ g in 𝓝 g₀, f g ∈ K) :
    NormalAt K (f g₀) n := by
  refine ⟨hn, rot90 n, ?_, rot90_zero n, rot90_one n⟩
  let φ : ℝ → ℝ := fun u => g₀ + lam⁻¹ * u
  refine ⟨fun u => f (φ u), 0, by simp [φ], ?_, ?_⟩
  · have hdφ : HasDerivAt φ lam⁻¹ (0 : ℝ) := by
      have h : HasDerivAt (fun u : ℝ => g₀ + lam⁻¹ * u) (0 + lam⁻¹ * 1) (0 : ℝ) :=
        (hasDerivAt_const (0 : ℝ) g₀).add ((hasDerivAt_id' (0 : ℝ)).const_mul lam⁻¹)
      simpa [φ] using h
    have hcomp := (show HasDerivAt f (lam • rot90 n) (φ 0) by simpa [φ] using hd).scomp (0 : ℝ) hdφ
    have hsmul : lam⁻¹ • (lam • rot90 n) = rot90 n := by
      rw [smul_smul, inv_mul_cancel₀ hlam, one_smul]
    simpa [Function.comp_def, hsmul] using hcomp
  · have hcont : ContinuousAt φ 0 := by
      dsimp [φ]; fun_prop
    have hval : φ 0 = g₀ := by simp [φ]
    exact hcont.tendsto.eventually (by simpa [hval] using hmem)

/-- 从 `StripData` 与轨道内点成员条件直接推出 `NormalAt K (S.rail σ_p g_p) (S.normal σ_p g_p)`。 -/
theorem normalAt_rail {K : Set P} {σ_p g_p : ℝ}
    (hσp : σ_p ^ 2 = 1) (hp : g_p ∈ Icc S.lo S.hi)
    (hmem : ∀ᶠ g in 𝓝 g_p, S.rail σ_p g ∈ K) :
    NormalAt K (S.rail σ_p g_p) (S.normal σ_p g_p) := by
  have hd : HasDerivAt (S.rail σ_p)
      ((-(σ_p * S.speed σ_p g_p)) • rot90 (S.normal σ_p g_p)) g_p := by
    have h := S.hasDerivAt_rail hσp hp
    have heq : S.speed σ_p g_p • S.tangent σ_p g_p =
        (-(σ_p * S.speed σ_p g_p)) • rot90 (S.normal σ_p g_p) := by
      unfold tangent railTangent normal normalAngle angle
      rw [smul_smul]
      congr 1; ring
    simpa [heq] using h
  have hσ_ne : σ_p ≠ 0 := by intro hz; rw [hz] at hσp; norm_num at hσp
  have hlam : -(σ_p * S.speed σ_p g_p) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero hσ_ne (S.speed_pos hσp hp).ne')
  exact normalAt_of_curve (eVec_ne_zero _) hlam hd hmem

/-! ## 5. 弧长反函数构造与上侧见证（异轨、同下轨、同上轨）全链路接入 `Outer` / `Bracket` / `Similar` -/

/-- 若光滑标量函数 `L` 在开区间 `(lo, hi)` 上处处有严格正导数 `v g > 0`，
    则对任意 `g_p, g_q ∈ (lo, hi)`（`g_p ≠ g_q`），存在带方向 `ε = ±1` 的弧长参数反函数 `γ : ℝ → ℝ`
    定义在包含 `[0, d]` 的邻域上，满足 `γ 0 = g_p`、`γ d = g_q`、`γ'(s) = ε / v(γ s)`。 -/
theorem exists_arclength_inv {lo hi g_p g_q : ℝ} {L v : ℝ → ℝ}
    (hp : g_p ∈ Ioo lo hi) (hq : g_q ∈ Ioo lo hi) (hne : g_p ≠ g_q)
    (hL : ∀ g ∈ Ioo lo hi, HasDerivAt L (v g) g)
    (hv : ∀ g ∈ Ioo lo hi, 0 < v g) :
    ∃ (d ε : ℝ) (γ : ℝ → ℝ),
      0 < d ∧ ε ^ 2 = 1 ∧ γ 0 = g_p ∧ γ d = g_q ∧
      ∀ s ∈ Icc 0 d, γ s ∈ Ioo lo hi ∧ HasDerivAt γ (ε / v (γ s)) s := by
  classical
  have hL_cont : ContinuousOn L (Ioo lo hi) :=
    fun g hg => (hL g hg).continuousAt.continuousWithinAt
  have hL_mono : StrictMonoOn L (Ioo lo hi) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo lo hi) hL_cont ?_
    rw [interior_Ioo]
    intro g hg
    rw [(hL g hg).deriv]
    exact hv g hg
  -- 统一用带号偏移函数 `f(g) = ε * (L g - L g_p)`，它在 `(lo, hi)` 上满足 `f g_p = 0, f g_q = d > 0`
  let ε : ℝ := if g_p < g_q then 1 else -1
  have hε_sq : ε ^ 2 = 1 := by
    by_cases hlt : g_p < g_q <;> simp [ε, hlt]
  let f : ℝ → ℝ := fun g => ε * (L g - L g_p)
  let d : ℝ := f g_q
  have hf0 : f g_p = 0 := by simp [f]
  have hd_pos : 0 < d := by
    by_cases hlt : g_p < g_q
    · have h := hL_mono hp hq hlt
      simp only [d, f, ε, ite_eq_left hlt, one_mul]; linarith
    · have hgt : g_q < g_p := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      have h := hL_mono hq hp hgt
      simp only [d, f, ε, ite_eq_right hlt]; linarith
  have hf_deriv : ∀ g ∈ Ioo lo hi, HasDerivAt f (ε * v g) g := by
    intro g hg
    simpa [f] using ((hL g hg).sub_const (L g_p)).const_mul ε
  have hf_cont : ContinuousOn f (Ioo lo hi) :=
    fun g hg => (hf_deriv g hg).continuousAt.continuousWithinAt
  -- 选紧闭子区间 `[a, b] ⊂ (lo, hi)` 严格包住 `g_p, g_q`
  let a : ℝ := (lo + min g_p g_q) / 2
  let b : ℝ := (max g_p g_q + hi) / 2
  have ha_lo : lo < a := by
    have : lo < min g_p g_q := lt_min hp.1 hq.1
    dsimp [a]; linarith
  have ha_le_p : a < g_p := by
    have : min g_p g_q ≤ g_p := min_le_left _ _
    have : lo < min g_p g_q := lt_min hp.1 hq.1
    dsimp [a]; linarith
  have ha_le_q : a < g_q := by
    have : min g_p g_q ≤ g_q := min_le_right _ _
    have : lo < min g_p g_q := lt_min hp.1 hq.1
    dsimp [a]; linarith
  have hb_hi : b < hi := by
    have : max g_p g_q < hi := max_lt hp.2 hq.2
    dsimp [b]; linarith
  have hp_lt_b : g_p < b := by
    have : g_p ≤ max g_p g_q := le_max_left _ _
    have : max g_p g_q < hi := max_lt hp.2 hq.2
    dsimp [b]; linarith
  have hq_lt_b : g_q < b := by
    have : g_q ≤ max g_p g_q := le_max_right _ _
    have : max g_p g_q < hi := max_lt hp.2 hq.2
    dsimp [b]; linarith
  have hab_sub : Icc a b ⊆ Ioo lo hi := fun g hg => ⟨lt_of_lt_of_le ha_lo hg.1, lt_of_le_of_lt hg.2 hb_hi⟩
  -- 在 `(lo, hi)` 上按 `ε` 方向单调（正单调或反单调），故在 `(lo, hi)` 上单射
  have hf_inj : InjOn f (Ioo lo hi) := by
    intro x hx y hy hxy
    have hLxy : L x = L y := by
      have hsub : ε * (L x - L y) = 0 := by
        dsimp [f] at hxy; linarith
      have hε0 : ε ≠ 0 := by intro hz; rw [hz] at hε_sq; norm_num at hε_sq
      have := (mul_eq_zero.mp hsub).resolve_left hε0
      linarith
    exact hL_mono.injOn hx hy hLxy
  -- 构造满足 `f (γ s) = s` 的区间逆映射（用 `Classical.choose`）
  let U : Set ℝ := if g_p < g_q then Ioo (f a) (f b) else Ioo (f b) (f a)
  have hU_open : IsOpen U := by
    by_cases hlt : g_p < g_q <;> simp [U, hlt, isOpen_Ioo]
  have hIcc_sub_U : Icc 0 d ⊆ U := by
    intro s hs
    by_cases hlt : g_p < g_q
    · simp only [U, ite_eq_left hlt]
      have h1 : f a < f g_p := by
        have := hL_mono (hab_sub ⟨le_rfl, by linarith⟩) hp ha_le_p
        simp only [f, ε, ite_eq_left hlt, one_mul]; linarith
      have h2 : f g_q < f b := by
        have := hL_mono hq (hab_sub ⟨by linarith, le_rfl⟩) hq_lt_b
        simp only [f, ε, ite_eq_left hlt, one_mul]; linarith
      exact ⟨by linarith [hf0, hs.1], by linarith [hs.2]⟩
    · simp only [U, ite_eq_right hlt]
      have h1 : f b < f g_p := by
        have := hL_mono hp (hab_sub ⟨by linarith, le_rfl⟩) hp_lt_b
        simp only [f, ε, ite_eq_right hlt]; linarith
      have h2 : f g_q < f a := by
        have := hL_mono (hab_sub ⟨le_rfl, by linarith⟩) hq ha_le_q
        simp only [f, ε, ite_eq_right hlt]; linarith
      exact ⟨by linarith [hf0, hs.1], by linarith [hs.2]⟩
  have hsurj : ∀ y ∈ U, ∃ g ∈ Icc a b, f g = y := by
    intro y hy
    by_cases hlt : g_p < g_q
    · simp only [U, ite_eq_left hlt] at hy
      have him := intermediate_value_Icc (by linarith : a ≤ b) (hf_cont.mono hab_sub)
      exact him ⟨hy.1.le, hy.2.le⟩
    · simp only [U, ite_eq_right hlt] at hy
      have him := intermediate_value_Icc' (by linarith : a ≤ b) (hf_cont.mono hab_sub)
      exact him ⟨hy.1.le, hy.2.le⟩
  let γ : ℝ → ℝ := fun y => if h : y ∈ U then Classical.choose (hsurj y h) else g_p
  have hγ_spec : ∀ y ∈ U, γ y ∈ Icc a b ∧ f (γ y) = y := by
    intro y hy
    simpa [γ, dite_eq_left hy] using Classical.choose_spec (hsurj y hy)
  have hγ_eq_of_f : ∀ y ∈ U, ∀ g ∈ Ioo lo hi, f g = y → γ y = g := by
    intro y hy g hg hfg
    obtain ⟨hmem, hfγ⟩ := hγ_spec y hy
    exact hf_inj (hab_sub hmem) hg (hfγ.trans hfg.symm)
  have hγ0 : γ 0 = g_p := hγ_eq_of_f 0 (hIcc_sub_U ⟨le_rfl, hd_pos.le⟩) g_p hp hf0
  have hγd : γ d = g_q := hγ_eq_of_f d (hIcc_sub_U ⟨hd_pos.le, le_rfl⟩) g_q hq rfl
  -- 在任意 `s ∈ U` 处，由单调性与开区间映射推出 `ContinuousAt γ s`
  have hγ_cont : ∀ s ∈ U, ContinuousAt γ s := by
    intro s hs
    rw [Metric.continuousAt_iff]
    intro η hη
    obtain ⟨hmem, hfs⟩ := hγ_spec s hs
    have hγs : γ s ∈ Ioo lo hi := hab_sub hmem
    let δ : ℝ := min (η / 2) (min (γ s - lo) (hi - γ s) / 2)
    have hδ_pos : 0 < δ := by
      have h1 : 0 < γ s - lo := sub_pos.mpr hγs.1
      have h2 : 0 < hi - γ s := sub_pos.mpr hγs.2
      exact lt_min (by linarith) (by positivity)
    have hg1_mem : γ s - δ ∈ Ioo lo hi := by
      have hδ1 : δ ≤ (γ s - lo) / 2 := (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
      exact ⟨by linarith [hγs.1], by linarith [hγs.2]⟩
    have hg2_mem : γ s + δ ∈ Ioo lo hi := by
      have hδ2 : δ ≤ (hi - γ s) / 2 := (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
      exact ⟨by linarith [hγs.1], by linarith [hγs.2]⟩
    have hballU : ∃ ρ > 0, Metric.ball s ρ ⊆ U := Metric.isOpen_iff.mp hU_open s hs
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := hballU
    by_cases hlt : g_p < g_q
    · have hf1 : f (γ s - δ) < s := by
        have hltL := hL_mono hg1_mem hγs (by linarith)
        have hltf : f (γ s - δ) < f (γ s) := by
          simp only [f, ε, ite_eq_left hlt, one_mul]; linarith
        rwa [hfs] at hltf
      have hf2 : s < f (γ s + δ) := by
        have hltL := hL_mono hγs hg2_mem (by linarith)
        have hltf : f (γ s) < f (γ s + δ) := by
          simp only [f, ε, ite_eq_left hlt, one_mul]; linarith
        rwa [hfs] at hltf
      let r : ℝ := min ρ (min (s - f (γ s - δ)) (f (γ s + δ) - s))
      have hr_pos : 0 < r := lt_min hρ_pos (lt_min (sub_pos.mpr hf1) (sub_pos.mpr hf2))
      refine ⟨r, hr_pos, fun y hy => ?_⟩
      have hyU : y ∈ U := hρ_sub (lt_of_lt_of_le hy (min_le_left _ _))
      have hy_lo : f (γ s - δ) < y := by
        have h1 : |y - s| < s - f (γ s - δ) := by
          rw [← Real.dist_eq]; exact lt_of_lt_of_le hy ((min_le_right _ _).trans (min_le_left _ _))
        linarith [(abs_lt.mp h1).1]
      have hy_hi : y < f (γ s + δ) := by
        have h2 : |y - s| < f (γ s + δ) - s := by
          rw [← Real.dist_eq]; exact lt_of_lt_of_le hy ((min_le_right _ _).trans (min_le_right _ _))
        linarith [(abs_lt.mp h2).2]
      obtain ⟨hymem, hfy⟩ := hγ_spec y hyU
      have hγy : γ y ∈ Ioo lo hi := hab_sub hymem
      have hlow : γ s - δ < γ y := by
        by_contra hbad; push Not at hbad
        have hle := hL_mono.monotoneOn hγy hg1_mem hbad
        have : f (γ y) ≤ f (γ s - δ) := by simp only [f, ε, ite_eq_left hlt, one_mul]; linarith
        linarith
      have hhigh : γ y < γ s + δ := by
        by_contra hbad; push Not at hbad
        have hle := hL_mono.monotoneOn hg2_mem hγy hbad
        have : f (γ s + δ) ≤ f (γ y) := by simp only [f, ε, ite_eq_left hlt, one_mul]; linarith
        linarith
      rw [Real.dist_eq]
      have hδ_lt : δ < η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      exact lt_trans (abs_lt.mpr ⟨by linarith, by linarith⟩) hδ_lt
    · have hf1 : s < f (γ s - δ) := by
        have hltL := hL_mono hg1_mem hγs (by linarith)
        have hltf : f (γ s) < f (γ s - δ) := by
          simp only [f, ε, ite_eq_right hlt]; linarith
        rwa [hfs] at hltf
      have hf2 : f (γ s + δ) < s := by
        have hltL := hL_mono hγs hg2_mem (by linarith)
        have hltf : f (γ s + δ) < f (γ s) := by
          simp only [f, ε, ite_eq_right hlt]; linarith
        rwa [hfs] at hltf
      let r : ℝ := min ρ (min (f (γ s - δ) - s) (s - f (γ s + δ)))
      have hr_pos : 0 < r := lt_min hρ_pos (lt_min (sub_pos.mpr hf1) (sub_pos.mpr hf2))
      refine ⟨r, hr_pos, fun y hy => ?_⟩
      have hyU : y ∈ U := hρ_sub (lt_of_lt_of_le hy (min_le_left _ _))
      have hy_lo : f (γ s + δ) < y := by
        have h2 : |y - s| < s - f (γ s + δ) := by
          rw [← Real.dist_eq]; exact lt_of_lt_of_le hy ((min_le_right _ _).trans (min_le_right _ _))
        linarith [(abs_lt.mp h2).1]
      have hy_hi : y < f (γ s - δ) := by
        have h1 : |y - s| < f (γ s - δ) - s := by
          rw [← Real.dist_eq]; exact lt_of_lt_of_le hy ((min_le_right _ _).trans (min_le_left _ _))
        linarith [(abs_lt.mp h1).2]
      obtain ⟨hymem, hfy⟩ := hγ_spec y hyU
      have hγy : γ y ∈ Ioo lo hi := hab_sub hymem
      have hlow : γ s - δ < γ y := by
        by_contra hbad; push Not at hbad
        have hle := hL_mono.monotoneOn hγy hg1_mem hbad
        have : f (γ s - δ) ≤ f (γ y) := by simp only [f, ε, ite_eq_right hlt]; linarith
        linarith
      have hhigh : γ y < γ s + δ := by
        by_contra hbad; push Not at hbad
        have hle := hL_mono.monotoneOn hg2_mem hγy hbad
        have : f (γ y) ≤ f (γ s + δ) := by simp only [f, ε, ite_eq_right hlt]; linarith
        linarith
      rw [Real.dist_eq]
      have hδ_lt : δ < η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      exact lt_trans (abs_lt.mpr ⟨by linarith, by linarith⟩) hδ_lt
  refine ⟨d, ε, γ, hd_pos, hε_sq, hγ0, hγd, ?_⟩
  intro s hs
  have hsU : s ∈ U := hIcc_sub_U hs
  have hγs : γ s ∈ Ioo lo hi := hab_sub (hγ_spec s hsU).1
  refine ⟨hγs, ?_⟩
  have hε0 : ε ≠ 0 := by intro hz; rw [hz] at hε_sq; norm_num at hε_sq
  have hinv_eq : (ε * v (γ s))⁻¹ = ε / v (γ s) := by
    have hv0 : v (γ s) ≠ 0 := (hv (γ s) hγs).ne'
    field_simp [hε0, hv0]
    nlinarith [hε_sq]
  have hleft : ∀ᶠ y in 𝓝 s, f (γ y) = y := by
    filter_upwards [hU_open.mem_nhds hsU] with y hy
    exact (hγ_spec y hy).2
  have hder := HasDerivAt.of_local_left_inverse (hγ_cont s hsU) (hf_deriv (γ s) hγs)
    (mul_ne_zero hε0 (hv (γ s) hγs).ne') hleft
  simpa [hinv_eq] using hder

/-- 通用同轨弧长二次微分公式：沿弧长反函数 `γ`（正向或逆向），
    记 `y(s) = ⟪n_0, p_σ(γ s) - p_σ(g_p)⟫`，则：
    - `y'(s) = u(s) = ε * ⟪n_0, τ_σ(γ s)⟫`
    - `u'(s) = κ_σ(γ s) * cos(θ_σ(γ s) - θ_σ(g_p))`（正向与逆向 `ε² = 1` 自动相消！）
    - `x_proj(s) = ⟪ε • τ_σ(g_p), p_σ(γ s) - p_σ(g_p)⟫` 满足 `x_proj'(s) = cos(θ_σ(γ s) - θ_σ(g_p))`。 -/
theorem hasDerivAt_arclength_profile {σ g_p d ε : ℝ} {γ : ℝ → ℝ}
    (hσ : σ ^ 2 = 1) (hε : ε ^ 2 = 1)
    (hγ : ∀ s ∈ Icc 0 d, γ s ∈ Icc S.lo S.hi ∧ HasDerivAt γ (ε / S.speed σ (γ s)) s) :
    ∀ s ∈ Icc 0 d,
      HasDerivAt (fun t => ⟪S.normal σ g_p, S.rail σ (γ t) - S.rail σ g_p⟫)
        (ε * ⟪S.normal σ g_p, S.tangent σ (γ s)⟫) s ∧
      HasDerivAt (fun t => ε * ⟪S.normal σ g_p, S.tangent σ (γ t)⟫)
        (S.curvature σ (γ s) * Real.cos (S.normalAngle σ (γ s) - S.normalAngle σ g_p)) s ∧
      HasDerivAt (fun t => ⟪ε • S.tangent σ g_p, S.rail σ (γ t) - S.rail σ g_p⟫)
        (Real.cos (S.normalAngle σ (γ s) - S.normalAngle σ g_p)) s := by
  intro s hs
  obtain ⟨hγs, hdγ⟩ := hγ s hs
  have hv0 : S.speed σ (γ s) ≠ 0 := (S.speed_pos hσ hγs).ne'
  have hd_rail_γ : HasDerivAt (fun t => S.rail σ (γ t)) (ε • S.tangent σ (γ s)) s := by
    have hcomp := (S.hasDerivAt_rail hσ hγs).scomp s hdγ
    have hsmul : (ε / S.speed σ (γ s)) • (S.speed σ (γ s) • S.tangent σ (γ s)) =
        ε • S.tangent σ (γ s) := by
      rw [smul_smul, div_mul_cancel₀ _ hv0]
    simpa [Function.comp_def, hsmul] using hcomp
  refine ⟨?_, ?_, ?_⟩
  · have h := (hasDerivAt_const s (S.normal σ g_p)).inner ℝ (hd_rail_γ.sub_const (S.rail σ g_p))
    simpa [inner_zero_left, zero_add, real_inner_smul_right] using h
  · -- 先将 `⟪n_0, τ_σ(g)⟫` 化为 `σ * sin(θ_σ(g) - θ_σ(g_p))`
    have hid : ∀ g, ⟪S.normal σ g_p, S.tangent σ g⟫ =
        σ * Real.sin (S.normalAngle σ g - S.normalAngle σ g_p) := by
      intro g
      rw [real_inner_comm, tangent, railTangent, real_inner_smul_left, normal, inner_rot90_eVec]
      have harg : g + σ * Real.arcsin (S.x g) = S.normalAngle σ g := rfl
      rw [harg]; ring
    have hfun : (fun t => ε * ⟪S.normal σ g_p, S.tangent σ (γ t)⟫) =
        fun t => (ε * σ) * Real.sin (S.normalAngle σ (γ t) - S.normalAngle σ g_p) := by
      funext t; rw [hid (γ t)]; ring
    rw [hfun]
    have hd_θ : HasDerivAt (fun t => S.normalAngle σ (γ t) - S.normalAngle σ g_p)
        ((1 + σ * (S.x' (γ s) / S.c (γ s))) * (ε / S.speed σ (γ s))) s := by
      have hcomp := (S.hasDerivAt_normalAngle (σ := σ) hγs).comp s hdγ
      simpa [Function.comp_def] using hcomp.sub_const (S.normalAngle σ g_p)
    have hd_sin := (Real.hasDerivAt_sin (S.normalAngle σ (γ s) - S.normalAngle σ g_p)).comp s hd_θ
    have hd_mul := hd_sin.const_mul (ε * σ)
    have hc0 : S.c (γ s) ≠ 0 := (S.c_pos hγs).ne'
    have hr0 : S.r (γ s) ≠ 0 := (S.hr_pos (γ s) hγs).ne'
    have h1sc : 1 - σ * S.c (γ s) ≠ 0 := by
      have hc_lt : S.c (γ s) < 1 := S.c_lt_one hγs
      have hc_pos : 0 < S.c (γ s) := S.c_pos hγs
      have h1 : σ = 1 ∨ σ = -1 := by
        rcases mul_eq_zero.mp (show (σ - 1) * (σ + 1) = 0 by nlinarith) with h | h
        · exact .inl (by linarith)
        · exact .inr (by linarith)
      rcases h1 with rfl | rfl <;> linarith
    have hder_eq :
        ε * σ * (Real.cos (S.normalAngle σ (γ s) - S.normalAngle σ g_p) *
          ((1 + σ * (S.x' (γ s) / S.c (γ s))) * (ε / S.speed σ (γ s)))) =
        S.curvature σ (γ s) * Real.cos (S.normalAngle σ (γ s) - S.normalAngle σ g_p) := by
      unfold curvature speed
      have hsp_eq : S.r (γ s) * (1 / S.c (γ s) - σ) =
          S.r (γ s) * (1 - σ * S.c (γ s)) / S.c (γ s) := by
        field_simp [hc0]
      rw [hsp_eq]
      have hε_cases : ε = 1 ∨ ε = -1 := by
        rcases mul_eq_zero.mp (show (ε - 1) * (ε + 1) = 0 by nlinarith) with h | h
        · exact .inl (by linarith)
        · exact .inr (by linarith)
      rcases hε_cases with rfl | rfl <;> field_simp [hc0, hr0, h1sc]
    rw [hder_eq] at hd_mul
    exact hd_mul
  · have h := (hasDerivAt_const s (ε • S.tangent σ g_p)).inner ℝ (hd_rail_γ.sub_const (S.rail σ g_p))
    have hdot : ⟪ε • S.tangent σ g_p, ε • S.tangent σ (γ s)⟫ =
        Real.cos (S.normalAngle σ (γ s) - S.normalAngle σ g_p) := by
      rw [real_inner_smul_left, real_inner_smul_right, tangent, tangent, railTangent, railTangent,
        real_inner_smul_left, real_inner_smul_right, inner_rot90_rot90, inner_eVec_eVec]
      have hneg : Real.cos (S.normalAngle σ g_p - S.normalAngle σ (γ s)) =
          Real.cos (S.normalAngle σ (γ s) - S.normalAngle σ g_p) := by
        rw [← Real.cos_neg]; congr 1; ring
      change ε * (ε * (-σ * (-σ * Real.cos (S.normalAngle σ g_p - S.normalAngle σ (γ s))))) = _
      rw [hneg]
      calc
        ε * (ε * (-σ * (-σ * Real.cos (S.normalAngle σ (γ s) - S.normalAngle σ g_p))))
            = (ε ^ 2) * (σ ^ 2) * Real.cos (S.normalAngle σ (γ s) - S.normalAngle σ g_p) := by ring
        _ = Real.cos (S.normalAngle σ (γ s) - S.normalAngle σ g_p) := by rw [hε, hσ]; ring
    simpa [inner_zero_left, zero_add, hdot] using h

/-- 同条带**异轨**完整 `Bracket` 与排除定理（覆盖正向与逆向）：
    只需异轨半空间不等式 `⟪n_p, q - p⟫ < 0` 与 `p` 为轨道内点、同门对偶点在 `K` 中。 -/
theorem strip_bracket_diff_rail {K : Set P} {σ_p σ_q g_p g_q : ℝ}
    (hσp : σ_p ^ 2 = 1) (hσq : σ_q ^ 2 = 1)
    (hp : g_p ∈ Icc S.lo S.hi) (hq : g_q ∈ Icc S.lo S.hi) (hne : g_p ≠ g_q)
    (hmem : ∀ᶠ g in 𝓝 g_p, S.rail σ_p g ∈ K)
    (hmate : S.rail (-σ_p) g_p ∈ K)
    (hneg : ⟪S.normal σ_p g_p, S.rail σ_q g_q - S.rail σ_p g_p⟫ < 0) :
    Bracket K (S.rail σ_p g_p) (S.rail σ_q g_q) :=
  strip_bracket (S.normalAt_rail hσp hp hmem)
    ⟨S.rail (-σ_p) g_p, hmate, S.strip_sweep hσp hσq hp hq hne⟩
    (.inl hneg)

/-! ### 5.1 闭区间连续性与直接参数化弦界（同时覆盖 `g_p, g_q ∈ [lo, hi]`，无需弧长反函数 `L`） -/

/-- 轨道映射在闭区间 `[lo, hi]` 的每一点处连续（包含左右端点）。 -/
theorem rail_continuousAt {σ g : ℝ} (hσ : σ ^ 2 = 1) (hg : g ∈ Icc S.lo S.hi) :
    ContinuousAt (S.rail σ) g :=
  (S.hasDerivAt_rail hσ hg).continuousAt

/-- 轨道映射在整个闭区间 `[lo, hi]` 上连续。 -/
theorem rail_continuousOn {σ : ℝ} (hσ : σ ^ 2 = 1) :
    ContinuousOn (S.rail σ) (Icc S.lo S.hi) :=
  fun _ hg => (S.rail_continuousAt hσ hg).continuousWithinAt

/-- 内积恒等式：`⟪n_σ(g_p), τ_σ(g)⟫ = σ * sin(θ_σ(g) - θ_σ(g_p))`。 -/
theorem inner_normal_tangent {σ g_p g : ℝ} :
    ⟪S.normal σ g_p, S.tangent σ g⟫ =
      σ * Real.sin (S.normalAngle σ g - S.normalAngle σ g_p) := by
  rw [real_inner_comm, tangent, railTangent, real_inner_smul_left, normal, inner_rot90_eVec]
  have harg : g + σ * Real.arcsin (S.x g) = S.normalAngle σ g := rfl
  rw [harg]
  ring

/-- 切向内积恒等式：`⟪τ_σ(g_p), τ_σ(g)⟫ = cos(θ_σ(g) - θ_σ(g_p))`。 -/
theorem inner_tangent_tangent {σ g_p g : ℝ} (hσ : σ ^ 2 = 1) :
    ⟪S.tangent σ g_p, S.tangent σ g⟫ =
      Real.cos (S.normalAngle σ g - S.normalAngle σ g_p) := by
  rw [tangent, tangent, railTangent, railTangent,
    real_inner_smul_left, real_inner_smul_right, inner_rot90_rot90, inner_eVec_eVec]
  have hneg : Real.cos (S.normalAngle σ g_p - S.normalAngle σ g) =
      Real.cos (S.normalAngle σ g - S.normalAngle σ g_p) := by
    rw [← Real.cos_neg]; congr 1; ring
  change -σ * (-σ * Real.cos (S.normalAngle σ g_p - S.normalAngle σ g)) = _
  rw [hneg]
  calc
    -σ * (-σ * Real.cos (S.normalAngle σ g - S.normalAngle σ g_p))
        = (σ ^ 2) * Real.cos (S.normalAngle σ g - S.normalAngle σ g_p) := by ring
    _ = Real.cos (S.normalAngle σ g - S.normalAngle σ g_p) := by rw [hσ, one_mul]

/-- 外法线角导数与带号曲率、速率的精确代数恒等式：
    `θ_σ'(g) = 1 + σ * (x'(g) / c(g)) = σ * κ_σ(g) * v_σ(g)`。 -/
theorem normalAngle_deriv_eq_curvature_mul_speed {σ g : ℝ}
    (hσ : σ ^ 2 = 1) (hg : g ∈ Icc S.lo S.hi) :
    1 + σ * (S.x' g / S.c g) = σ * S.curvature σ g * S.speed σ g := by
  have hc0 : S.c g ≠ 0 := (S.c_pos hg).ne'
  have hr0 : S.r g ≠ 0 := (S.hr_pos g hg).ne'
  have hc_lt : S.c g < 1 := S.c_lt_one hg
  have hc_pos : 0 < S.c g := S.c_pos hg
  have h1sc : 1 - σ * S.c g ≠ 0 := by
    have hcases : σ = 1 ∨ σ = -1 := by
      rcases mul_eq_zero.mp (show (σ - 1) * (σ + 1) = 0 by nlinarith) with h | h
      · exact .inl (by linarith)
      · exact .inr (by linarith)
    rcases hcases with rfl | rfl <;> linarith
  unfold curvature speed
  have hcases : σ = 1 ∨ σ = -1 := by
    rcases mul_eq_zero.mp (show (σ - 1) * (σ + 1) = 0 by nlinarith) with h | h
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  rcases hcases with rfl | rfl
  · have h1m : 1 - S.c g ≠ 0 := by linarith
    field_simp [hc0, hr0, h1m]
  · have h1p : 1 + S.c g ≠ 0 := by linarith
    have h1p' : 1 - -S.c g ≠ 0 := by linarith
    field_simp [hc0, hr0, h1sc, h1p, h1p']

/-- 同下轨（`σ = -1`）外法线角在闭区间 `[lo, hi]` 上严格递增（仅需开区间 `(lo, hi)` 上 `κ_{-1} < 0`）。 -/
theorem normalAngle_lower_strictMonoOn
    (hcurv : ∀ g ∈ Ioo S.lo S.hi, S.curvature (-1) g < 0) :
    StrictMonoOn (S.normalAngle (-1)) (Icc S.lo S.hi) := by
  have hσ : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have hcont : ContinuousOn (S.normalAngle (-1)) (Icc S.lo S.hi) :=
    fun g hg => (S.hasDerivAt_normalAngle (σ := -1) hg).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Icc S.lo S.hi) hcont ?_
  rw [interior_Icc]
  intro g hg
  have hg_icc : g ∈ Icc S.lo S.hi := Ioo_subset_Icc_self hg
  rw [(S.hasDerivAt_normalAngle (σ := -1) hg_icc).deriv]
  rw [S.normalAngle_deriv_eq_curvature_mul_speed hσ hg_icc]
  have hk : S.curvature (-1) g < 0 := hcurv g hg
  have hv : 0 < S.speed (-1) g := S.speed_pos hσ hg_icc
  nlinarith

/-- 同下轨闭区间严格负法向投影：对**任意** `g_p, g_q ∈ [lo, hi]` 且 `g_p ≠ g_q`
    （包含单端点与双端点情形），仅由开区间 `(lo, hi)` 上 `κ_{-1} < 0` 直接推出
    `⟪n_{-1}(g_p), p_{-1}(g_q) - p_{-1}(g_p)⟫ < 0`，无需弧长反函数 `L`。 -/
theorem lower_rail_inner_normal_neg {g_p g_q : ℝ}
    (hp : g_p ∈ Icc S.lo S.hi) (hq : g_q ∈ Icc S.lo S.hi) (hne : g_p ≠ g_q)
    (hcurv : ∀ g ∈ Ioo S.lo S.hi, S.curvature (-1) g < 0) :
    ⟪S.normal (-1) g_p, S.rail (-1) g_q - S.rail (-1) g_p⟫ < 0 := by
  have hσ : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have hmono_θ : StrictMonoOn (S.normalAngle (-1)) (Icc S.lo S.hi) :=
    S.normalAngle_lower_strictMonoOn hcurv
  let y : ℝ → ℝ := fun g => ⟪S.normal (-1) g_p, S.rail (-1) g - S.rail (-1) g_p⟫
  have hy_p : y g_p = 0 := by simp [y]
  have hy_deriv : ∀ g ∈ Icc S.lo S.hi,
      HasDerivAt y
        (-(S.speed (-1) g * Real.sin (S.normalAngle (-1) g - S.normalAngle (-1) g_p))) g := by
    intro g hg
    have h := (hasDerivAt_const g (S.normal (-1) g_p)).inner ℝ
      ((S.hasDerivAt_rail hσ hg).sub_const (S.rail (-1) g_p))
    have hval : ⟪S.normal (-1) g_p, S.speed (-1) g • S.tangent (-1) g⟫ =
        -(S.speed (-1) g * Real.sin (S.normalAngle (-1) g - S.normalAngle (-1) g_p)) := by
      rw [real_inner_smul_right, S.inner_normal_tangent]
      ring
    simpa [y, inner_zero_left, zero_add, hval] using h
  have hy_cont : ContinuousOn y (Icc S.lo S.hi) :=
    fun g hg => (hy_deriv g hg).continuousAt.continuousWithinAt
  have hpi : (0 : ℝ) < π := Real.pi_pos
  rcases hne.lt_or_gt with hlt | hgt
  · have hsub : Icc g_p g_q ⊆ Icc S.lo S.hi :=
      fun g hg => ⟨hp.1.trans hg.1, hg.2.trans hq.2⟩
    have hanti : StrictAntiOn y (Icc g_p g_q) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc g_p g_q) (hy_cont.mono hsub) ?_
      rw [interior_Icc]
      intro g hg
      have hg_icc : g ∈ Icc S.lo S.hi := hsub (Ioo_subset_Icc_self hg)
      rw [(hy_deriv g hg_icc).deriv]
      have hθ_pos : 0 < S.normalAngle (-1) g - S.normalAngle (-1) g_p :=
        sub_pos.mpr (hmono_θ hp hg_icc hg.1)
      have hθ_lt : S.normalAngle (-1) g - S.normalAngle (-1) g_p < π / 2 :=
        (abs_lt.mp (abs_normal_angle_sub_lt_pi_div_two
          (S.hx_lo _ hg_icc) (S.hx_hi _ hg_icc) (S.hx_lo _ hp) (S.hx_hi _ hp)
          (S.abs_sub_lt_width hg_icc hp) hσ)).2
      have hsin : 0 < Real.sin (S.normalAngle (-1) g - S.normalAngle (-1) g_p) :=
        Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith)
      have hv : 0 < S.speed (-1) g := S.speed_pos hσ hg_icc
      nlinarith
    have hres := hanti (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt
    simpa [y, hy_p] using hres
  · have hsub : Icc g_q g_p ⊆ Icc S.lo S.hi :=
      fun g hg => ⟨hq.1.trans hg.1, hg.2.trans hp.2⟩
    have hmono : StrictMonoOn y (Icc g_q g_p) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc g_q g_p) (hy_cont.mono hsub) ?_
      rw [interior_Icc]
      intro g hg
      have hg_icc : g ∈ Icc S.lo S.hi := hsub (Ioo_subset_Icc_self hg)
      rw [(hy_deriv g hg_icc).deriv]
      have hθ_pos : 0 < S.normalAngle (-1) g_p - S.normalAngle (-1) g :=
        sub_pos.mpr (hmono_θ hg_icc hp hg.2)
      have hθ_lt : S.normalAngle (-1) g_p - S.normalAngle (-1) g < π / 2 :=
        (abs_lt.mp (abs_normal_angle_sub_lt_pi_div_two
          (S.hx_lo _ hp) (S.hx_hi _ hp) (S.hx_lo _ hg_icc) (S.hx_hi _ hg_icc)
          (S.abs_sub_lt_width hp hg_icc) hσ)).2
      have hsin_pos : 0 < Real.sin (S.normalAngle (-1) g_p - S.normalAngle (-1) g) :=
        Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith)
      have hsin_eq : -Real.sin (S.normalAngle (-1) g - S.normalAngle (-1) g_p) =
          Real.sin (S.normalAngle (-1) g_p - S.normalAngle (-1) g) := by
        rw [← Real.sin_neg]; congr 1; ring
      have hv : 0 < S.speed (-1) g := S.speed_pos hσ hg_icc
      have hmul : 0 < S.speed (-1) g * (-Real.sin (S.normalAngle (-1) g - S.normalAngle (-1) g_p)) := by
        rw [hsin_eq]; exact mul_pos hv hsin_pos
      linarith
    have hres := hmono (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le) hgt
    simpa [y, hy_p] using hres

/-- 同上轨闭区间严格弦界（直接参数化延拓，常数 `5/4 < 2`，无需弧长反函数 `L`）：
    对**任意** `g_p, g_q ∈ [lo, hi]` 且 `g_p ≠ g_q`（包含单端点与双端点情形），
    仅由开区间 `(lo, hi)` 上 `κ_1 < 2` 与 `cos(θ_1(g) - θ_1(g_p)) > 0.8`，直接证出
    `⟪n_1(g_p), p_1(g_q) - p_1(g_p)⟫ < (5 / 4) * ‖p_1(g_q) - p_1(g_p)‖²`。 -/
theorem upper_rail_chord_bound {g_p g_q : ℝ}
    (hp : g_p ∈ Icc S.lo S.hi) (hq : g_q ∈ Icc S.lo S.hi) (hne : g_p ≠ g_q)
    (hcurv : ∀ g ∈ Ioo S.lo S.hi, S.curvature 1 g < 2)
    (hcos : ∀ g ∈ Ioo S.lo S.hi, 0.8 < Real.cos (S.normalAngle 1 g - S.normalAngle 1 g_p)) :
    ⟪S.normal 1 g_p, S.rail 1 g_q - S.rail 1 g_p⟫ <
      (5 / 4 : ℝ) * ‖S.rail 1 g_q - S.rail 1 g_p‖ ^ 2 := by
  have hσ : (1 : ℝ) ^ 2 = 1 := by norm_num
  let ε : ℝ := if g_p < g_q then 1 else -1
  have hε_sq : ε ^ 2 = 1 := by
    by_cases hlt : g_p < g_q <;> simp [ε, hlt]
  let d : ℝ := |g_q - g_p|
  have hd_pos : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  let γ : ℝ → ℝ := fun t => g_p + ε * t
  have hγ0 : γ 0 = g_p := by simp [γ]
  have hγd : γ d = g_q := by
    by_cases hlt : g_p < g_q
    · have habs : |g_q - g_p| = g_q - g_p := abs_of_pos (sub_pos.mpr hlt)
      simp only [γ, d, ε, ite_eq_left hlt, habs]; ring
    · have hgt : g_q < g_p := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      have habs : |g_q - g_p| = g_p - g_q := by
        rw [abs_of_neg (sub_neg.mpr hgt)]; ring
      simp only [γ, d, ε, ite_eq_right hlt, habs]; ring
  have hγ_icc : ∀ t ∈ Icc 0 d, γ t ∈ Icc S.lo S.hi := by
    intro t ht
    by_cases hlt : g_p < g_q
    · have habs : d = g_q - g_p := abs_of_pos (sub_pos.mpr hlt)
      simp only [γ, ε, ite_eq_left hlt, one_mul]
      exact ⟨by linarith [hp.1, ht.1], by linarith [hq.2, ht.2, habs]⟩
    · have hgt : g_q < g_p := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      have habs : d = g_p - g_q := by
        dsimp [d]; rw [abs_of_neg (sub_neg.mpr hgt)]; ring
      simp only [γ, ε, ite_eq_right hlt]
      exact ⟨by linarith [hq.1, ht.2, habs], by linarith [hp.2, ht.1]⟩
  have hγ_ioo : ∀ t ∈ Ioo 0 d, γ t ∈ Ioo S.lo S.hi := by
    intro t ht
    by_cases hlt : g_p < g_q
    · have habs : d = g_q - g_p := abs_of_pos (sub_pos.mpr hlt)
      simp only [γ, ε, ite_eq_left hlt, one_mul]
      exact ⟨by linarith [hp.1, ht.1], by linarith [hq.2, ht.2, habs]⟩
    · have hgt : g_q < g_p := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      have habs : d = g_p - g_q := by
        dsimp [d]; rw [abs_of_neg (sub_neg.mpr hgt)]; ring
      simp only [γ, ε, ite_eq_right hlt]
      exact ⟨by linarith [hq.1, ht.2, habs], by linarith [hp.2, ht.1]⟩
  have hdγ : ∀ t : ℝ, HasDerivAt γ ε t := by
    intro t
    have h : HasDerivAt (fun u : ℝ => g_p + ε * u) (0 + ε * 1) t :=
      (hasDerivAt_const t g_p).add ((hasDerivAt_id' t).const_mul ε)
    simpa [γ] using h
  let Y : ℝ → ℝ := fun t => ⟪S.normal 1 g_p, S.rail 1 (γ t) - S.rail 1 g_p⟫
  let W : ℝ → ℝ := fun t => ε * ⟪S.normal 1 g_p, S.tangent 1 (γ t)⟫
  let X : ℝ → ℝ := fun t => ⟪ε • S.tangent 1 g_p, S.rail 1 (γ t) - S.rail 1 g_p⟫
  have hY0 : Y 0 = 0 := by simp [Y, hγ0]
  have hW0 : W 0 = 0 := by
    simp only [W, hγ0, S.inner_normal_tangent, sub_self, Real.sin_zero, mul_zero]
  have hX0 : X 0 = 0 := by simp [X, hγ0]
  have hd_rail_γ : ∀ t ∈ Icc 0 d,
      HasDerivAt (fun u => S.rail 1 (γ u)) ((ε * S.speed 1 (γ t)) • S.tangent 1 (γ t)) t := by
    intro t ht
    have hcomp := (S.hasDerivAt_rail hσ (hγ_icc t ht)).scomp t (hdγ t)
    simpa [Function.comp_def, smul_smul] using hcomp
  have hdY : ∀ t ∈ Icc 0 d, HasDerivAt Y (S.speed 1 (γ t) * W t) t := by
    intro t ht
    have h := (hasDerivAt_const t (S.normal 1 g_p)).inner ℝ
      ((hd_rail_γ t ht).sub_const (S.rail 1 g_p))
    have hval : ⟪S.normal 1 g_p, (ε * S.speed 1 (γ t)) • S.tangent 1 (γ t)⟫ =
        S.speed 1 (γ t) * W t := by
      rw [real_inner_smul_right]; dsimp [W]; ring
    simpa [Y, inner_zero_left, zero_add, hval] using h
  have hdW : ∀ t ∈ Icc 0 d,
      HasDerivAt W
        (S.curvature 1 (γ t) * S.speed 1 (γ t) *
          Real.cos (S.normalAngle 1 (γ t) - S.normalAngle 1 g_p)) t := by
    intro t ht
    have hfun : W = fun u => ε * Real.sin (S.normalAngle 1 (γ u) - S.normalAngle 1 g_p) := by
      funext u; simp [W, S.inner_normal_tangent]
    rw [hfun]
    have hθ := ((S.hasDerivAt_normalAngle (σ := 1) (hγ_icc t ht)).comp t (hdγ t)).sub_const
      (S.normalAngle 1 g_p)
    have hsin := (Real.hasDerivAt_sin (S.normalAngle 1 (γ t) - S.normalAngle 1 g_p)).comp t hθ
    have hmul := hsin.const_mul ε
    have hder_eq :
        ε * (Real.cos (S.normalAngle 1 (γ t) - S.normalAngle 1 g_p) *
          ((1 + 1 * (S.x' (γ t) / S.c (γ t))) * ε)) =
        S.curvature 1 (γ t) * S.speed 1 (γ t) *
          Real.cos (S.normalAngle 1 (γ t) - S.normalAngle 1 g_p) := by
      have hid := S.normalAngle_deriv_eq_curvature_mul_speed hσ (hγ_icc t ht)
      rw [hid]
      calc
        ε * (Real.cos (S.normalAngle 1 (γ t) - S.normalAngle 1 g_p) *
            (1 * S.curvature 1 (γ t) * S.speed 1 (γ t) * ε))
            = (ε ^ 2) * (S.curvature 1 (γ t) * S.speed 1 (γ t) *
                Real.cos (S.normalAngle 1 (γ t) - S.normalAngle 1 g_p)) := by ring
        _ = S.curvature 1 (γ t) * S.speed 1 (γ t) *
              Real.cos (S.normalAngle 1 (γ t) - S.normalAngle 1 g_p) := by
          rw [hε_sq, one_mul]
    rw [hder_eq] at hmul
    simpa [Function.comp_def] using hmul
  have hdX : ∀ t ∈ Icc 0 d,
      HasDerivAt X
        (S.speed 1 (γ t) * Real.cos (S.normalAngle 1 (γ t) - S.normalAngle 1 g_p)) t := by
    intro t ht
    have h := (hasDerivAt_const t (ε • S.tangent 1 g_p)).inner ℝ
      ((hd_rail_γ t ht).sub_const (S.rail 1 g_p))
    have hval : ⟪ε • S.tangent 1 g_p, (ε * S.speed 1 (γ t)) • S.tangent 1 (γ t)⟫ =
        S.speed 1 (γ t) * Real.cos (S.normalAngle 1 (γ t) - S.normalAngle 1 g_p) := by
      rw [real_inner_smul_left, real_inner_smul_right, S.inner_tangent_tangent hσ]
      calc
        ε * (ε * S.speed 1 (γ t) * Real.cos (S.normalAngle 1 (γ t) - S.normalAngle 1 g_p))
            = (ε ^ 2) * (S.speed 1 (γ t) *
                Real.cos (S.normalAngle 1 (γ t) - S.normalAngle 1 g_p)) := by ring
        _ = S.speed 1 (γ t) * Real.cos (S.normalAngle 1 (γ t) - S.normalAngle 1 g_p) := by
          rw [hε_sq, one_mul]
    simpa [X, inner_zero_left, zero_add, hval] using h
  -- 第 1 步：`X` 在 `[0, d]` 严格递增，故 `t ∈ (0, d]` 时 `X t > 0`
  have hX_mono : StrictMonoOn X (Icc 0 d) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 d)
      (fun t ht => (hdX t ht).continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]
    intro t ht
    rw [(hdX t (Ioo_subset_Icc_self ht)).deriv]
    have hv : 0 < S.speed 1 (γ t) := S.speed_pos hσ (hγ_icc t (Ioo_subset_Icc_self ht))
    have hc : 0 < Real.cos (S.normalAngle 1 (γ t) - S.normalAngle 1 g_p) := by
      linarith [hcos (γ t) (hγ_ioo t ht)]
    exact mul_pos hv hc
  have hX_pos : ∀ t ∈ Ioc 0 d, 0 < X t := by
    intro t ht
    have := hX_mono (left_mem_Icc.mpr hd_pos.le) ⟨ht.1.le, ht.2⟩ ht.1
    linarith [hX0]
  -- 第 2 步：`2 * X - W` 在 `[0, d]` 严格递增，故 `t ∈ (0, d]` 时 `W t < 2 * X t`
  have hf1_mono : StrictMonoOn (fun t => 2 * X t - W t) (Icc 0 d) := by
    have hd1 : ∀ t ∈ Icc 0 d, HasDerivAt (fun u => 2 * X u - W u)
        ((2 - S.curvature 1 (γ t)) * S.speed 1 (γ t) *
          Real.cos (S.normalAngle 1 (γ t) - S.normalAngle 1 g_p)) t := by
      intro t ht
      have h := ((hdX t ht).const_mul 2).sub (hdW t ht)
      have heq : 2 * (S.speed 1 (γ t) * Real.cos (S.normalAngle 1 (γ t) - S.normalAngle 1 g_p)) -
          S.curvature 1 (γ t) * S.speed 1 (γ t) *
            Real.cos (S.normalAngle 1 (γ t) - S.normalAngle 1 g_p) =
          (2 - S.curvature 1 (γ t)) * S.speed 1 (γ t) *
            Real.cos (S.normalAngle 1 (γ t) - S.normalAngle 1 g_p) := by ring
      rw [heq] at h
      exact h
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 d)
      (fun t ht => (hd1 t ht).continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]
    intro t ht
    rw [(hd1 t (Ioo_subset_Icc_self ht)).deriv]
    have h2k : 0 < 2 - S.curvature 1 (γ t) := sub_pos.mpr (hcurv (γ t) (hγ_ioo t ht))
    have hv : 0 < S.speed 1 (γ t) := S.speed_pos hσ (hγ_icc t (Ioo_subset_Icc_self ht))
    have hc : 0 < Real.cos (S.normalAngle 1 (γ t) - S.normalAngle 1 g_p) := by
      linarith [hcos (γ t) (hγ_ioo t ht)]
    exact mul_pos (mul_pos h2k hv) hc
  have hW_lt : ∀ t ∈ Ioc 0 d, W t < 2 * X t := by
    intro t ht
    have h := hf1_mono (left_mem_Icc.mpr hd_pos.le) ⟨ht.1.le, ht.2⟩ ht.1
    dsimp only at h
    linarith [hX0, hW0]
  -- 第 3 步：`(5/4) * X² - Y` 在 `[0, d]` 严格递增，故 `Y d < (5/4) * (X d)²`
  have hf2_mono : StrictMonoOn (fun t => (5 / 4 : ℝ) * (X t) ^ 2 - Y t) (Icc 0 d) := by
    have hd2 : ∀ t ∈ Icc 0 d, HasDerivAt (fun u => (5 / 4 : ℝ) * (X u) ^ 2 - Y u)
        (S.speed 1 (γ t) *
          ((5 / 2 : ℝ) * X t * Real.cos (S.normalAngle 1 (γ t) - S.normalAngle 1 g_p) - W t)) t := by
      intro t ht
      have hsq : HasDerivAt (fun u => (X u) ^ 2)
          (2 * X t * (S.speed 1 (γ t) * Real.cos (S.normalAngle 1 (γ t) - S.normalAngle 1 g_p))) t := by
        have hp2 := (hdX t ht).pow 2
        have hder : ((2 : ℕ) : ℝ) * X t ^ (2 - 1) *
            (S.speed 1 (γ t) * Real.cos (S.normalAngle 1 (γ t) - S.normalAngle 1 g_p)) =
            2 * X t * (S.speed 1 (γ t) * Real.cos (S.normalAngle 1 (γ t) - S.normalAngle 1 g_p)) := by
          norm_num
        rw [hder] at hp2
        exact hp2
      have h := (hsq.const_mul (5 / 4 : ℝ)).sub (hdY t ht)
      have heq : (5 / 4 : ℝ) * (2 * X t *
            (S.speed 1 (γ t) * Real.cos (S.normalAngle 1 (γ t) - S.normalAngle 1 g_p))) -
          S.speed 1 (γ t) * W t =
          S.speed 1 (γ t) *
            ((5 / 2 : ℝ) * X t * Real.cos (S.normalAngle 1 (γ t) - S.normalAngle 1 g_p) - W t) := by
        ring
      rw [heq] at h
      exact h
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 d)
      (fun t ht => (hd2 t ht).continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]
    intro t ht
    rw [(hd2 t (Ioo_subset_Icc_self ht)).deriv]
    have hv : 0 < S.speed 1 (γ t) := S.speed_pos hσ (hγ_icc t (Ioo_subset_Icc_self ht))
    have hXt : 0 < X t := hX_pos t ⟨ht.1, ht.2.le⟩
    have hWt : W t < 2 * X t := hW_lt t ⟨ht.1, ht.2.le⟩
    have hc : 0.8 < Real.cos (S.normalAngle 1 (γ t) - S.normalAngle 1 g_p) := hcos (γ t) (hγ_ioo t ht)
    have hinner : 0 < (5 / 2 : ℝ) * X t *
        Real.cos (S.normalAngle 1 (γ t) - S.normalAngle 1 g_p) - W t := by
      nlinarith
    exact mul_pos hv hinner
  have hYd : Y d < (5 / 4 : ℝ) * (X d) ^ 2 := by
    have h := hf2_mono (left_mem_Icc.mpr hd_pos.le) (right_mem_Icc.mpr hd_pos.le) hd_pos
    dsimp only at h
    rw [hX0, hY0] at h
    norm_num at h
    linarith
  -- 第 4 步：`0 < X d ≤ ‖p_1(g_q) - p_1(g_p)‖` 推出 `(X d)² ≤ ‖p_1(g_q) - p_1(g_p)‖²`
  have hXd_pos : 0 < X d := hX_pos d ⟨hd_pos, le_rfl⟩
  have hXd_le : X d ≤ ‖S.rail 1 g_q - S.rail 1 g_p‖ := by
    dsimp only [X]
    rw [hγd]
    have hnorm : ‖ε • S.tangent 1 g_p‖ = 1 := by
      rw [norm_smul, tangent, railTangent, norm_smul, norm_rot90, norm_eVec,
        Real.norm_eq_abs, Real.norm_eq_abs]
      have hε_abs : |ε| = 1 := by
        have : |ε| ^ 2 = 1 := by rw [sq_abs, hε_sq]
        nlinarith [abs_nonneg ε]
      simp [hε_abs]
    calc
      ⟪ε • S.tangent 1 g_p, S.rail 1 g_q - S.rail 1 g_p⟫
          ≤ ‖ε • S.tangent 1 g_p‖ * ‖S.rail 1 g_q - S.rail 1 g_p‖ := real_inner_le_norm _ _
      _ = ‖S.rail 1 g_q - S.rail 1 g_p‖ := by rw [hnorm, one_mul]
  have hXsq : (X d) ^ 2 ≤ ‖S.rail 1 g_q - S.rail 1 g_p‖ ^ 2 := by
    nlinarith
  have hY_eq : Y d = ⟪S.normal 1 g_p, S.rail 1 g_q - S.rail 1 g_p⟫ := by
    simp [Y, hγd]
  rw [← hY_eq]
  linarith

/-- 同上轨闭区间严格弦界（常数 `2` 推论，对所有 `g_p, g_q ∈ [lo, hi]` 且 `g_p ≠ g_q` 成立）。 -/
theorem upper_rail_chord_bound_two {g_p g_q : ℝ}
    (hp : g_p ∈ Icc S.lo S.hi) (hq : g_q ∈ Icc S.lo S.hi) (hne : g_p ≠ g_q)
    (hcurv : ∀ g ∈ Ioo S.lo S.hi, S.curvature 1 g < 2)
    (hcos : ∀ g ∈ Ioo S.lo S.hi, 0.8 < Real.cos (S.normalAngle 1 g - S.normalAngle 1 g_p)) :
    ⟪S.normal 1 g_p, S.rail 1 g_q - S.rail 1 g_p⟫ <
      2 * ‖S.rail 1 g_q - S.rail 1 g_p‖ ^ 2 := by
  have h1 := S.upper_rail_chord_bound hp hq hne hcurv hcos
  have hne_pt : S.rail 1 g_q ≠ S.rail 1 g_p :=
    (S.rail_ne_of_ne (by norm_num) hp hq hne).symm
  have hpos : 0 < ‖S.rail 1 g_q - S.rail 1 g_p‖ ^ 2 :=
    pow_pos (norm_sub_pos_iff.mpr hne_pt) 2
  linarith

/-! ### 5.2 连续性与严格余量延拓（从内点 `ArcData` 到端点 `g_q ∈ [lo, hi]`） -/

/-- `ArcData p q n 1` 蕴含带严格余量的弦界 `⟪n, q - p⟫ < (25/16) * ‖q - p‖²`（因 `0.8² = 16/25`，
    与阈值 `2` 之间存在正余量 `7/16 * ‖q - p‖²`）。 -/
theorem arcData_one_chord_bound {p q n : P} (h : ArcData p q n 1) :
    ⟪n, q - p⟫ < (25 / 16 : ℝ) * ‖q - p‖ ^ 2 := by
  obtain ⟨d, y, u, pos, y0, u0, E, D, V, X⟩ := h
  obtain ⟨x, x0, xq, dx⟩ := X.resolve_left one_ne_zero
  have hsag : y d < 1 * d ^ 2 := sag pos y0 u0 D V
  have hlow : 0.8 * d < ‖q - p‖ := (length_proj pos x0 dx).trans_le xq
  have hsq : (0.8 * d) ^ 2 < ‖q - p‖ ^ 2 := by nlinarith
  rw [← E]
  nlinarith

/-- 连续性 + 严格余量延拓：若对所有内点 `g ∈ (lo, hi)`（`g ≠ g_p`）都有 `ArcData p (p_1(g)) n 1`，
    则沿内部逼近序列 `u_n → g_q` 取极限得非严格界 `⟪n, q - p⟫ ≤ (25/16) * ‖q - p‖²`，
    再利用 `g_p ≠ g_q` 给出 `‖q - p‖² > 0` 与 `25/16 < 2` 的严格余量，恢复端点处**严格**不等式
    `⟪n, q - p⟫ < 2 * ‖q - p‖²`。 -/
theorem upper_rail_chord_bound_of_interior_arcData {g_p g_q : ℝ}
    (hp : g_p ∈ Ioo S.lo S.hi) (hq : g_q ∈ Icc S.lo S.hi) (hne : g_p ≠ g_q)
    (harc : ∀ g ∈ Ioo S.lo S.hi, g ≠ g_p →
      ArcData (S.rail 1 g_p) (S.rail 1 g) (S.normal 1 g_p) 1) :
    ⟪S.normal 1 g_p, S.rail 1 g_q - S.rail 1 g_p⟫ <
      2 * ‖S.rail 1 g_q - S.rail 1 g_p‖ ^ 2 := by
  have hσ : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hp_icc : g_p ∈ Icc S.lo S.hi := Ioo_subset_Icc_self hp
  let u : ℕ → ℝ := fun n => g_q + (g_p - g_q) / ((n : ℝ) + 2)
  have hu_mem : ∀ n : ℕ, u n ∈ Ioo S.lo S.hi := by
    intro n
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have ht_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have ht_lt1 : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one hn_pos]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hu_eq : u n = (1 - 1 / ((n : ℝ) + 2)) * g_q + (1 / ((n : ℝ) + 2)) * g_p := by
      dsimp [u]; ring
    rw [hu_eq]
    constructor
    · nlinarith [hq.1, hp.1]
    · nlinarith [hq.2, hp.2]
  have hu_ne : ∀ n : ℕ, u n ≠ g_p := by
    intro n heq
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hdiff : u n - g_p = (g_q - g_p) * (1 - 1 / ((n : ℝ) + 2)) := by
      dsimp [u]; field_simp [hn_pos.ne']; ring
    have hzero : (g_q - g_p) * (1 - 1 / ((n : ℝ) + 2)) = 0 := by
      rw [← hdiff, heq, sub_self]
    have h1 : g_q - g_p ≠ 0 := sub_ne_zero.mpr hne.symm
    have h2 : 1 - 1 / ((n : ℝ) + 2) ≠ 0 := by
      have : 1 / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one hn_pos]; linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith
    exact mul_ne_zero h1 h2 hzero
  have hu_tendsto : Tendsto u atTop (𝓝 g_q) := by
    have hdiv : Tendsto (fun n : ℕ => (g_p - g_q) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [u] using tendsto_const_nhds.add hdiv
  have hrail_tendsto : Tendsto (fun n => S.rail 1 (u n)) atTop (𝓝 (S.rail 1 g_q)) :=
    (S.rail_continuousAt hσ hq).tendsto.comp hu_tendsto
  have hlhs_tendsto :
      Tendsto (fun n => ⟪S.normal 1 g_p, S.rail 1 (u n) - S.rail 1 g_p⟫)
        atTop (𝓝 ⟪S.normal 1 g_p, S.rail 1 g_q - S.rail 1 g_p⟫) :=
    tendsto_const_nhds.inner (hrail_tendsto.sub tendsto_const_nhds)
  have hrhs_tendsto :
      Tendsto (fun n => (25 / 16 : ℝ) * ‖S.rail 1 (u n) - S.rail 1 g_p‖ ^ 2)
        atTop (𝓝 ((25 / 16 : ℝ) * ‖S.rail 1 g_q - S.rail 1 g_p‖ ^ 2)) :=
    ((hrail_tendsto.sub tendsto_const_nhds).norm.pow 2).const_mul (25 / 16 : ℝ)
  have hle_seq : ∀ n : ℕ,
      ⟪S.normal 1 g_p, S.rail 1 (u n) - S.rail 1 g_p⟫ ≤
        (25 / 16 : ℝ) * ‖S.rail 1 (u n) - S.rail 1 g_p‖ ^ 2 :=
    fun n => (arcData_one_chord_bound (harc (u n) (hu_mem n) (hu_ne n))).le
  have hlim :
      ⟪S.normal 1 g_p, S.rail 1 g_q - S.rail 1 g_p⟫ ≤
        (25 / 16 : ℝ) * ‖S.rail 1 g_q - S.rail 1 g_p‖ ^ 2 :=
    le_of_tendsto_of_tendsto hlhs_tendsto hrhs_tendsto (Eventually.of_forall hle_seq)
  have hne_pt : S.rail 1 g_q ≠ S.rail 1 g_p := (S.rail_ne_of_ne hσ hp_icc hq hne).symm
  have hpos : 0 < ‖S.rail 1 g_q - S.rail 1 g_p‖ ^ 2 :=
    pow_pos (norm_sub_pos_iff.mpr hne_pt) 2
  linarith

/-! ### 5.3 内点 `ArcData` 与端点延拓后的同轨 `Bracket` / `strip_stop` 定理 -/

/-- 同条带**同下轨**（`σ = -1`）内点情形由负曲率 `κ_{-1} < 0` 构造 `ArcData p q n 0`（保留原接口）。 -/
theorem strip_arcData_lower {g_p g_q : ℝ} {L : ℝ → ℝ}
    (hp : g_p ∈ Ioo S.lo S.hi) (hq : g_q ∈ Ioo S.lo S.hi) (hne : g_p ≠ g_q)
    (hL : ∀ g ∈ Ioo S.lo S.hi, HasDerivAt L (S.speed (-1) g) g)
    (hcurv : ∀ g ∈ Ioo S.lo S.hi, S.curvature (-1) g < 0) :
    ArcData (S.rail (-1) g_p) (S.rail (-1) g_q) (S.normal (-1) g_p) 0 := by
  have hσ : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have hv : ∀ g ∈ Ioo S.lo S.hi, 0 < S.speed (-1) g :=
    fun g hg => S.speed_pos hσ (Ioo_subset_Icc_self hg)
  obtain ⟨d, ε, γ, hd_pos, hε, hγ0, hγd, hγ⟩ :=
    exists_arclength_inv hp hq hne hL hv
  have hγ_icc : ∀ s ∈ Icc 0 d, γ s ∈ Icc S.lo S.hi ∧ HasDerivAt γ (ε / S.speed (-1) (γ s)) s :=
    fun s hs => ⟨Ioo_subset_Icc_self (hγ s hs).1, (hγ s hs).2⟩
  have hprof := S.hasDerivAt_arclength_profile (g_p := g_p) hσ hε hγ_icc
  refine ⟨d,
    fun s => ⟪S.normal (-1) g_p, S.rail (-1) (γ s) - S.rail (-1) g_p⟫,
    fun s => ε * ⟪S.normal (-1) g_p, S.tangent (-1) (γ s)⟫,
    hd_pos, ?_, ?_, ?_, ?_, ?_, .inl rfl⟩
  · simp [hγ0]
  · dsimp only
    rw [hγ0, tangent, railTangent, real_inner_smul_right, real_inner_comm, normal, inner_rot90_eVec]
    have harg : g_p + -1 * Real.arcsin (S.x g_p) - S.normalAngle (-1) g_p = 0 := by
      unfold normalAngle angle; ring
    rw [harg, Real.sin_zero]; ring
  · simp [hγd]
  · intro s hs; exact (hprof s hs).1
  · intro s hs
    refine ⟨S.curvature (-1) (γ s) * Real.cos (S.normalAngle (-1) (γ s) - S.normalAngle (-1) g_p),
      (hprof s hs).2.1, ?_⟩
    have hγs_ioo := (hγ s hs).1
    have hγs := Ioo_subset_Icc_self hγs_ioo
    have hp_icc := Ioo_subset_Icc_self hp
    have hcos : 0 < Real.cos (S.normalAngle (-1) (γ s) - S.normalAngle (-1) g_p) :=
      cos_normal_angle_sub_pos (S.hx_lo _ hγs) (S.hx_hi _ hγs)
        (S.hx_lo _ hp_icc) (S.hx_hi _ hp_icc) (S.abs_sub_lt_width hγs hp_icc) hσ
    have hk : S.curvature (-1) (γ s) < 0 := hcurv (γ s) hγs_ioo
    have hmul : S.curvature (-1) (γ s) * Real.cos (S.normalAngle (-1) (γ s) - S.normalAngle (-1) g_p) < 0 :=
      mul_neg_of_neg_of_pos hk hcos
    linarith

/-- 同条带**同上轨**（`σ = 1`）内点情形由曲率 `< 2` 与法线余弦 `> 0.8` 构造 `ArcData p q n 1`（保留原接口）。 -/
theorem strip_arcData_upper {g_p g_q : ℝ} {L : ℝ → ℝ}
    (hp : g_p ∈ Ioo S.lo S.hi) (hq : g_q ∈ Ioo S.lo S.hi) (hne : g_p ≠ g_q)
    (hL : ∀ g ∈ Ioo S.lo S.hi, HasDerivAt L (S.speed 1 g) g)
    (hcurv : ∀ g ∈ Ioo S.lo S.hi, S.curvature 1 g < 2)
    (hcos : ∀ g ∈ Ioo S.lo S.hi, 0.8 < Real.cos (S.normalAngle 1 g - S.normalAngle 1 g_p)) :
    ArcData (S.rail 1 g_p) (S.rail 1 g_q) (S.normal 1 g_p) 1 := by
  have hσ : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hv : ∀ g ∈ Ioo S.lo S.hi, 0 < S.speed 1 g :=
    fun g hg => S.speed_pos hσ (Ioo_subset_Icc_self hg)
  obtain ⟨d, ε, γ, hd_pos, hε, hγ0, hγd, hγ⟩ :=
    exists_arclength_inv hp hq hne hL hv
  have hγ_icc : ∀ s ∈ Icc 0 d, γ s ∈ Icc S.lo S.hi ∧ HasDerivAt γ (ε / S.speed 1 (γ s)) s :=
    fun s hs => ⟨Ioo_subset_Icc_self (hγ s hs).1, (hγ s hs).2⟩
  have hprof := S.hasDerivAt_arclength_profile (g_p := g_p) hσ hε hγ_icc
  refine ⟨d,
    fun s => ⟪S.normal 1 g_p, S.rail 1 (γ s) - S.rail 1 g_p⟫,
    fun s => ε * ⟪S.normal 1 g_p, S.tangent 1 (γ s)⟫,
    hd_pos, ?_, ?_, ?_, ?_, ?_, .inr ?_⟩
  · simp [hγ0]
  · dsimp only
    rw [hγ0, tangent, railTangent, real_inner_smul_right, real_inner_comm, normal, inner_rot90_eVec]
    have harg : g_p + 1 * Real.arcsin (S.x g_p) - S.normalAngle 1 g_p = 0 := by
      unfold normalAngle angle; ring
    rw [harg, Real.sin_zero]; ring
  · simp [hγd]
  · intro s hs; exact (hprof s hs).1
  · intro s hs
    refine ⟨S.curvature 1 (γ s) * Real.cos (S.normalAngle 1 (γ s) - S.normalAngle 1 g_p),
      (hprof s hs).2.1, ?_⟩
    have hγs := (hγ s hs).1
    have hk := hcurv (γ s) hγs
    have hc_lo := hcos (γ s) hγs
    have hc_le : Real.cos (S.normalAngle 1 (γ s) - S.normalAngle 1 g_p) ≤ 1 := Real.cos_le_one _
    have hc_pos : 0 < Real.cos (S.normalAngle 1 (γ s) - S.normalAngle 1 g_p) := by linarith
    rcases le_or_gt 0 (S.curvature 1 (γ s)) with hkn | hkn
    · calc
        S.curvature 1 (γ s) * Real.cos (S.normalAngle 1 (γ s) - S.normalAngle 1 g_p)
            ≤ S.curvature 1 (γ s) * 1 := mul_le_mul_of_nonneg_left hc_le hkn
        _ < 2 * 1 := by linarith
    · have : S.curvature 1 (γ s) * Real.cos (S.normalAngle 1 (γ s) - S.normalAngle 1 g_p) < 0 :=
        mul_neg_of_neg_of_pos hkn hc_pos
      linarith
  · refine ⟨fun s => ⟪ε • S.tangent 1 g_p, S.rail 1 (γ s) - S.rail 1 g_p⟫, ?_, ?_, ?_⟩
    · simp [hγ0]
    · dsimp only
      rw [hγd]
      have hnorm : ‖ε • S.tangent 1 g_p‖ = 1 := by
        rw [norm_smul, tangent, railTangent, norm_smul, norm_rot90, norm_eVec,
          Real.norm_eq_abs, Real.norm_eq_abs]
        have hε_abs : |ε| = 1 := by
          have : |ε| ^ 2 = 1 := by rw [sq_abs, hε]
          nlinarith [abs_nonneg ε]
        simp [hε_abs]
      calc
        ⟪ε • S.tangent 1 g_p, S.rail 1 g_q - S.rail 1 g_p⟫
            ≤ ‖ε • S.tangent 1 g_p‖ * ‖S.rail 1 g_q - S.rail 1 g_p‖ := real_inner_le_norm _ _
        _ = ‖S.rail 1 g_q - S.rail 1 g_p‖ := by rw [hnorm, one_mul]
    · intro s hs
      exact ⟨Real.cos (S.normalAngle 1 (γ s) - S.normalAngle 1 g_p),
        (hprof s hs).2.2, hcos (γ s) (hγ s hs).1⟩

/-- 同条带**同下轨**条件 `Bracket`（允许 `g_p, g_q ∈ [lo, hi]` 任意相异点，
    显式以 `NormalAt` 为前提，不假设端点具备 `NormalAt`）。 -/
theorem strip_bracket_lower_rail_of_normalAt {K : Set P} {g_p g_q : ℝ}
    (hp : g_p ∈ Icc S.lo S.hi) (hq : g_q ∈ Icc S.lo S.hi) (hne : g_p ≠ g_q)
    (hnorm : NormalAt K (S.rail (-1) g_p) (S.normal (-1) g_p))
    (hmate : S.rail 1 g_p ∈ K)
    (hcurv : ∀ g ∈ Ioo S.lo S.hi, S.curvature (-1) g < 0) :
    Bracket K (S.rail (-1) g_p) (S.rail (-1) g_q) := by
  have hσ : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have hmate' : S.rail (-(-1 : ℝ)) g_p ∈ K := by simpa using hmate
  exact strip_bracket hnorm
    ⟨S.rail (-(-1 : ℝ)) g_p, hmate', S.strip_sweep hσ hσ hp hq hne⟩
    (.inl (S.lower_rail_inner_normal_neg hp hq hne hcurv))

/-- 同条带**同下轨**完整 `Bracket` 定理（已消除 `q` 必须内点的限制：`g_p ∈ (lo, hi)`，`g_q ∈ [lo, hi]`，
    且不再需要弧长反函数 `L`）。 -/
theorem strip_bracket_lower_rail {K : Set P} {g_p g_q : ℝ}
    (hp : g_p ∈ Ioo S.lo S.hi) (hq : g_q ∈ Icc S.lo S.hi) (hne : g_p ≠ g_q)
    (hmem : ∀ᶠ g in 𝓝 g_p, S.rail (-1) g ∈ K)
    (hmate : S.rail 1 g_p ∈ K)
    (hcurv : ∀ g ∈ Ioo S.lo S.hi, S.curvature (-1) g < 0) :
    Bracket K (S.rail (-1) g_p) (S.rail (-1) g_q) :=
  S.strip_bracket_lower_rail_of_normalAt (Ioo_subset_Icc_self hp) hq hne
    (S.normalAt_rail (by norm_num) (Ioo_subset_Icc_self hp) hmem) hmate hcurv

/-- 通用上轨 `Bracket` 组装辅助：由 `NormalAt`、`Sweep`、闭区间严格弦界 `< 2‖q-p‖²` 与上侧保护点 `b ∈ K`
    直接推出 `Bracket K (p_1(g_p)) (p_1(g_q))`。 -/
theorem strip_bracket_upper_rail_of_chord_bound {K : Set P} {g_p g_q : ℝ}
    (hp : g_p ∈ Icc S.lo S.hi) (hq : g_q ∈ Icc S.lo S.hi) (hne : g_p ≠ g_q)
    (hnorm : NormalAt K (S.rail 1 g_p) (S.normal 1 g_p))
    (hmate : S.rail (-1) g_p ∈ K)
    (hbd : ⟪S.normal 1 g_p, S.rail 1 g_q - S.rail 1 g_p⟫ <
      2 * ‖S.rail 1 g_q - S.rail 1 g_p‖ ^ 2)
    (hguard : ∃ b ∈ K, 2 * ‖b - S.rail 1 g_p‖ ^ 2 < ⟪S.normal 1 g_p, b - S.rail 1 g_p⟫) :
    Bracket K (S.rail 1 g_p) (S.rail 1 g_q) := by
  have hσ : (1 : ℝ) ^ 2 = 1 := by norm_num
  obtain ⟨b, hb, H⟩ := hguard
  have hne_pt : S.rail 1 g_q ≠ S.rail 1 g_p := (S.rail_ne_of_ne hσ hp hq hne).symm
  have hz : 0 < ‖S.rail 1 g_q - S.rail 1 g_p‖ ^ 2 :=
    pow_pos (norm_sub_pos_iff.mpr hne_pt) 2
  refine ⟨S.normal 1 g_p, hnorm, .inr ⟨b, hb, ?_⟩,
    .inr ⟨S.rail (-1) g_p, hmate, S.strip_sweep_lower hσ hσ hp hq hne⟩⟩
  linarith only [mul_lt_mul_of_pos_left H hz,
    mul_le_mul_of_nonneg_right hbd.le (sq_nonneg ‖b - S.rail 1 g_p‖)]

/-- 同条带**同上轨**条件 `Bracket`（允许 `g_p, g_q ∈ [lo, hi]` 任意相异点，
    显式以 `NormalAt` 为前提，不假设端点具备 `NormalAt`）。 -/
theorem strip_bracket_upper_rail_of_normalAt {K : Set P} {g_p g_q : ℝ}
    (hp : g_p ∈ Icc S.lo S.hi) (hq : g_q ∈ Icc S.lo S.hi) (hne : g_p ≠ g_q)
    (hnorm : NormalAt K (S.rail 1 g_p) (S.normal 1 g_p))
    (hmate : S.rail (-1) g_p ∈ K)
    (hcurv : ∀ g ∈ Ioo S.lo S.hi, S.curvature 1 g < 2)
    (hcos : ∀ g ∈ Ioo S.lo S.hi, 0.8 < Real.cos (S.normalAngle 1 g - S.normalAngle 1 g_p))
    (hguard : ∃ b ∈ K, 2 * ‖b - S.rail 1 g_p‖ ^ 2 < ⟪S.normal 1 g_p, b - S.rail 1 g_p⟫) :
    Bracket K (S.rail 1 g_p) (S.rail 1 g_q) :=
  S.strip_bracket_upper_rail_of_chord_bound hp hq hne hnorm hmate
    (S.upper_rail_chord_bound_two hp hq hne hcurv hcos) hguard

/-- 同条带**同上轨**完整 `Bracket` 定理（已消除 `q` 必须内点的限制：`g_p ∈ (lo, hi)`，`g_q ∈ [lo, hi]`，
    且不再需要弧长反函数 `L`）。 -/
theorem strip_bracket_upper_rail {K : Set P} {g_p g_q : ℝ}
    (hp : g_p ∈ Ioo S.lo S.hi) (hq : g_q ∈ Icc S.lo S.hi) (hne : g_p ≠ g_q)
    (hmem : ∀ᶠ g in 𝓝 g_p, S.rail 1 g ∈ K)
    (hmate : S.rail (-1) g_p ∈ K)
    (hcurv : ∀ g ∈ Ioo S.lo S.hi, S.curvature 1 g < 2)
    (hcos : ∀ g ∈ Ioo S.lo S.hi, 0.8 < Real.cos (S.normalAngle 1 g - S.normalAngle 1 g_p))
    (hguard : ∃ b ∈ K, 2 * ‖b - S.rail 1 g_p‖ ^ 2 < ⟪S.normal 1 g_p, b - S.rail 1 g_p⟫) :
    Bracket K (S.rail 1 g_p) (S.rail 1 g_q) :=
  S.strip_bracket_upper_rail_of_normalAt (Ioo_subset_Icc_self hp) hq hne
    (S.normalAt_rail (by norm_num) (Ioo_subset_Icc_self hp) hmem) hmate hcurv hcos hguard

/-- 同条带**异轨**直接排除支撑（无需额外假设 `p ≠ q`）。 -/
theorem strip_stop_diff_rail {K : Set P} {σ_p σ_q g_p g_q s : ℝ} {v : P}
    (hσp : σ_p ^ 2 = 1) (hσq : σ_q ^ 2 = 1)
    (hp : g_p ∈ Icc S.lo S.hi) (hq : g_q ∈ Icc S.lo S.hi) (hne : g_p ≠ g_q)
    (hmem : ∀ᶠ g in 𝓝 g_p, S.rail σ_p g ∈ K)
    (hmate : S.rail (-σ_p) g_p ∈ K)
    (hneg : ⟪S.normal σ_p g_p, S.rail σ_q g_q - S.rail σ_p g_p⟫ < 0)
    (hsupp : Support K (S.rail σ_p g_p) (S.rail σ_q g_q) s v) : False := by
  have hpq : S.rail σ_p g_p ≠ S.rail σ_q g_q := by
    intro heq
    rw [heq, sub_self, inner_zero_right] at hneg
    exact lt_irrefl 0 hneg
  exact bracket_stop hsupp hpq (S.strip_bracket_diff_rail hσp hσq hp hq hne hmem hmate hneg)

/-- 同条带**异轨**由整段闭轨道属 `K` 推出排除支撑（`g_p ∈ (lo, hi)`，`g_q ∈ [lo, hi]`）。 -/
theorem strip_stop_diff_rail_of_rail_mem {K : Set P} {σ_p σ_q g_p g_q s : ℝ} {v : P}
    (hσp : σ_p ^ 2 = 1) (hσq : σ_q ^ 2 = 1)
    (hp : g_p ∈ Ioo S.lo S.hi) (hq : g_q ∈ Icc S.lo S.hi) (hne : g_p ≠ g_q)
    (hrail : ∀ g ∈ Icc S.lo S.hi, S.rail σ_p g ∈ K)
    (hmate : S.rail (-σ_p) g_p ∈ K)
    (hneg : ⟪S.normal σ_p g_p, S.rail σ_q g_q - S.rail σ_p g_p⟫ < 0)
    (hsupp : Support K (S.rail σ_p g_p) (S.rail σ_q g_q) s v) : False := by
  have hmem : ∀ᶠ g in 𝓝 g_p, S.rail σ_p g ∈ K :=
    Filter.mem_of_superset (Ioo_mem_nhds hp.1 hp.2) fun g hg => hrail g (Ioo_subset_Icc_self hg)
  exact S.strip_stop_diff_rail hσp hσq (Ioo_subset_Icc_self hp) hq hne hmem hmate hneg hsupp

/-- 同条带**同下轨**条件排除（允许 `g_p, g_q ∈ [lo, hi]` 含双端点，显式以 `NormalAt` 为前提）。 -/
theorem strip_stop_lower_rail_of_normalAt {K : Set P} {g_p g_q s : ℝ} {v : P}
    (hp : g_p ∈ Icc S.lo S.hi) (hq : g_q ∈ Icc S.lo S.hi) (hne : g_p ≠ g_q)
    (hnorm : NormalAt K (S.rail (-1) g_p) (S.normal (-1) g_p))
    (hmate : S.rail 1 g_p ∈ K)
    (hcurv : ∀ g ∈ Ioo S.lo S.hi, S.curvature (-1) g < 0)
    (hsupp : Support K (S.rail (-1) g_p) (S.rail (-1) g_q) s v) : False :=
  bracket_stop hsupp (S.rail_ne_of_ne (by norm_num) hp hq hne)
    (S.strip_bracket_lower_rail_of_normalAt hp hq hne hnorm hmate hcurv)

/-- 同条带**同下轨**直接排除支撑（已消除 `q` 必须内点的限制：`g_p ∈ (lo, hi)`，`g_q ∈ [lo, hi]`；
    覆盖正向与逆向，无需 `p ≠ q` 与弧长反函数 `L`）。 -/
theorem strip_stop_lower_rail {K : Set P} {g_p g_q s : ℝ} {v : P}
    (hp : g_p ∈ Ioo S.lo S.hi) (hq : g_q ∈ Icc S.lo S.hi) (hne : g_p ≠ g_q)
    (hmem : ∀ᶠ g in 𝓝 g_p, S.rail (-1) g ∈ K)
    (hmate : S.rail 1 g_p ∈ K)
    (hcurv : ∀ g ∈ Ioo S.lo S.hi, S.curvature (-1) g < 0)
    (hsupp : Support K (S.rail (-1) g_p) (S.rail (-1) g_q) s v) : False :=
  bracket_stop hsupp
    (S.rail_ne_of_ne (by norm_num) (Ioo_subset_Icc_self hp) hq hne)
    (S.strip_bracket_lower_rail hp hq hne hmem hmate hcurv)

/-- 同条带**同下轨**由闭轨道属 `K` 直接排除支撑（`g_p ∈ (lo, hi)`，`g_q ∈ [lo, hi]`）。 -/
theorem strip_stop_lower_rail_of_rail_mem {K : Set P} {g_p g_q s : ℝ} {v : P}
    (hp : g_p ∈ Ioo S.lo S.hi) (hq : g_q ∈ Icc S.lo S.hi) (hne : g_p ≠ g_q)
    (hrail : ∀ g ∈ Icc S.lo S.hi, S.rail (-1) g ∈ K)
    (hmate : S.rail 1 g_p ∈ K)
    (hcurv : ∀ g ∈ Ioo S.lo S.hi, S.curvature (-1) g < 0)
    (hsupp : Support K (S.rail (-1) g_p) (S.rail (-1) g_q) s v) : False := by
  have hmem : ∀ᶠ g in 𝓝 g_p, S.rail (-1) g ∈ K :=
    Filter.mem_of_superset (Ioo_mem_nhds hp.1 hp.2) fun g hg => hrail g (Ioo_subset_Icc_self hg)
  exact S.strip_stop_lower_rail hp hq hne hmem hmate hcurv hsupp

/-- 同条带**同下轨**对称排除：只要 `g_p, g_q ∈ [lo, hi]` 相异且**至少一点为内点**
    （覆盖全部内点-内点、内点-端点、端点-内点情形），则不能构成支撑。 -/
theorem strip_stop_lower_rail_any_interior {K : Set P} {g_p g_q s : ℝ} {v : P}
    (hp : g_p ∈ Icc S.lo S.hi) (hq : g_q ∈ Icc S.lo S.hi) (hne : g_p ≠ g_q)
    (hint : g_p ∈ Ioo S.lo S.hi ∨ g_q ∈ Ioo S.lo S.hi)
    (hrail : ∀ g ∈ Icc S.lo S.hi, S.rail (-1) g ∈ K)
    (hmates : ∀ g ∈ Ioo S.lo S.hi, S.rail 1 g ∈ K)
    (hcurv : ∀ g ∈ Ioo S.lo S.hi, S.curvature (-1) g < 0)
    (hsupp : Support K (S.rail (-1) g_p) (S.rail (-1) g_q) s v) : False := by
  rcases hint with hp_ioo | hq_ioo
  · exact S.strip_stop_lower_rail_of_rail_mem hp_ioo hq hne hrail (hmates g_p hp_ioo) hcurv hsupp
  · exact S.strip_stop_lower_rail_of_rail_mem hq_ioo hp hne.symm hrail (hmates g_q hq_ioo) hcurv
      (support_swap hsupp)

/-- 同条带**同上轨**条件排除（允许 `g_p, g_q ∈ [lo, hi]` 含双端点，显式以 `NormalAt` 为前提）。 -/
theorem strip_stop_upper_rail_of_normalAt {K : Set P} {g_p g_q s : ℝ} {v : P}
    (hp : g_p ∈ Icc S.lo S.hi) (hq : g_q ∈ Icc S.lo S.hi) (hne : g_p ≠ g_q)
    (hnorm : NormalAt K (S.rail 1 g_p) (S.normal 1 g_p))
    (hmate : S.rail (-1) g_p ∈ K)
    (hcurv : ∀ g ∈ Ioo S.lo S.hi, S.curvature 1 g < 2)
    (hcos : ∀ g ∈ Ioo S.lo S.hi, 0.8 < Real.cos (S.normalAngle 1 g - S.normalAngle 1 g_p))
    (hguard : ∃ b ∈ K, 2 * ‖b - S.rail 1 g_p‖ ^ 2 < ⟪S.normal 1 g_p, b - S.rail 1 g_p⟫)
    (hsupp : Support K (S.rail 1 g_p) (S.rail 1 g_q) s v) : False :=
  bracket_stop hsupp (S.rail_ne_of_ne (by norm_num) hp hq hne)
    (S.strip_bracket_upper_rail_of_normalAt hp hq hne hnorm hmate hcurv hcos hguard)

/-- 同条带**同上轨**直接排除支撑（已消除 `q` 必须内点的限制：`g_p ∈ (lo, hi)`，`g_q ∈ [lo, hi]`；
    覆盖正向与逆向，无需 `p ≠ q` 与弧长反函数 `L`）。 -/
theorem strip_stop_upper_rail {K : Set P} {g_p g_q s : ℝ} {v : P}
    (hp : g_p ∈ Ioo S.lo S.hi) (hq : g_q ∈ Icc S.lo S.hi) (hne : g_p ≠ g_q)
    (hmem : ∀ᶠ g in 𝓝 g_p, S.rail 1 g ∈ K)
    (hmate : S.rail (-1) g_p ∈ K)
    (hcurv : ∀ g ∈ Ioo S.lo S.hi, S.curvature 1 g < 2)
    (hcos : ∀ g ∈ Ioo S.lo S.hi, 0.8 < Real.cos (S.normalAngle 1 g - S.normalAngle 1 g_p))
    (hguard : ∃ b ∈ K, 2 * ‖b - S.rail 1 g_p‖ ^ 2 < ⟪S.normal 1 g_p, b - S.rail 1 g_p⟫)
    (hsupp : Support K (S.rail 1 g_p) (S.rail 1 g_q) s v) : False :=
  bracket_stop hsupp
    (S.rail_ne_of_ne (by norm_num) (Ioo_subset_Icc_self hp) hq hne)
    (S.strip_bracket_upper_rail hp hq hne hmem hmate hcurv hcos hguard)

/-- 同条带**同上轨**经由内点 `ArcData` + 连续性与 `25/16 < 2` 严格余量延拓排除支撑
    （验证“连续性 + 严格余量”路线同样消除 `q` 必须内点的限制）。 -/
theorem strip_stop_upper_rail_of_interior_arcData {K : Set P} {g_p g_q s : ℝ} {v : P}
    (hp : g_p ∈ Ioo S.lo S.hi) (hq : g_q ∈ Icc S.lo S.hi) (hne : g_p ≠ g_q)
    (hmem : ∀ᶠ g in 𝓝 g_p, S.rail 1 g ∈ K)
    (hmate : S.rail (-1) g_p ∈ K)
    (harc : ∀ g ∈ Ioo S.lo S.hi, g ≠ g_p →
      ArcData (S.rail 1 g_p) (S.rail 1 g) (S.normal 1 g_p) 1)
    (hguard : ∃ b ∈ K, 2 * ‖b - S.rail 1 g_p‖ ^ 2 < ⟪S.normal 1 g_p, b - S.rail 1 g_p⟫)
    (hsupp : Support K (S.rail 1 g_p) (S.rail 1 g_q) s v) : False :=
  bracket_stop hsupp
    (S.rail_ne_of_ne (by norm_num) (Ioo_subset_Icc_self hp) hq hne)
    (S.strip_bracket_upper_rail_of_chord_bound (Ioo_subset_Icc_self hp) hq hne
      (S.normalAt_rail (by norm_num) (Ioo_subset_Icc_self hp) hmem) hmate
      (S.upper_rail_chord_bound_of_interior_arcData hp hq hne harc) hguard)

/-- 同条带**同上轨**由闭轨道属 `K` 直接排除支撑（`g_p ∈ (lo, hi)`，`g_q ∈ [lo, hi]`）。 -/
theorem strip_stop_upper_rail_of_rail_mem {K : Set P} {g_p g_q s : ℝ} {v : P}
    (hp : g_p ∈ Ioo S.lo S.hi) (hq : g_q ∈ Icc S.lo S.hi) (hne : g_p ≠ g_q)
    (hrail : ∀ g ∈ Icc S.lo S.hi, S.rail 1 g ∈ K)
    (hmate : S.rail (-1) g_p ∈ K)
    (hcurv : ∀ g ∈ Ioo S.lo S.hi, S.curvature 1 g < 2)
    (hcos : ∀ g ∈ Ioo S.lo S.hi, 0.8 < Real.cos (S.normalAngle 1 g - S.normalAngle 1 g_p))
    (hguard : ∃ b ∈ K, 2 * ‖b - S.rail 1 g_p‖ ^ 2 < ⟪S.normal 1 g_p, b - S.rail 1 g_p⟫)
    (hsupp : Support K (S.rail 1 g_p) (S.rail 1 g_q) s v) : False := by
  have hmem : ∀ᶠ g in 𝓝 g_p, S.rail 1 g ∈ K :=
    Filter.mem_of_superset (Ioo_mem_nhds hp.1 hp.2) fun g hg => hrail g (Ioo_subset_Icc_self hg)
  exact S.strip_stop_upper_rail hp hq hne hmem hmate hcurv hcos hguard hsupp

/-- 同条带**同上轨**对称排除：只要 `g_p, g_q ∈ [lo, hi]` 相异且**至少一点为内点**
    （覆盖全部内点-内点、内点-端点、端点-内点情形），则不能构成支撑。 -/
theorem strip_stop_upper_rail_any_interior {K : Set P} {g_p g_q s : ℝ} {v : P}
    (hp : g_p ∈ Icc S.lo S.hi) (hq : g_q ∈ Icc S.lo S.hi) (hne : g_p ≠ g_q)
    (hint : g_p ∈ Ioo S.lo S.hi ∨ g_q ∈ Ioo S.lo S.hi)
    (hrail : ∀ g ∈ Icc S.lo S.hi, S.rail 1 g ∈ K)
    (hmates : ∀ g ∈ Ioo S.lo S.hi, S.rail (-1) g ∈ K)
    (hcurv : ∀ g ∈ Ioo S.lo S.hi, S.curvature 1 g < 2)
    (hcos : ∀ g₁ ∈ Ioo S.lo S.hi, ∀ g₂ ∈ Ioo S.lo S.hi,
      0.8 < Real.cos (S.normalAngle 1 g₁ - S.normalAngle 1 g₂))
    (hguards : ∀ g ∈ Ioo S.lo S.hi,
      ∃ b ∈ K, 2 * ‖b - S.rail 1 g‖ ^ 2 < ⟪S.normal 1 g, b - S.rail 1 g⟫)
    (hsupp : Support K (S.rail 1 g_p) (S.rail 1 g_q) s v) : False := by
  rcases hint with hp_ioo | hq_ioo
  · exact S.strip_stop_upper_rail_of_rail_mem hp_ioo hq hne hrail (hmates g_p hp_ioo)
      hcurv (fun g hg => hcos g hg g_p hp_ioo) (hguards g_p hp_ioo) hsupp
  · exact S.strip_stop_upper_rail_of_rail_mem hq_ioo hp hne.symm hrail (hmates g_q hq_ioo)
      hcurv (fun g hg => hcos g hg g_q hq_ioo) (hguards g_q hq_ioo) (support_swap hsupp)

/-! ### 5.4 双端点二分隔离与边界反例（绝不假设双端点结论） -/

/-- 闭区间 `[lo, hi]` 上任意相异参数对 `(g_p, g_q)` 的精确二分：
    要么至少一点为内点（已由 `strip_stop_*_any_interior` 无条件排除），
    要么为双端点对 `(lo, hi)` 或 `(hi, lo)`（需外部 `NormalAt` 或独立 `Four`/`Cross` 见证另证）。 -/
theorem same_rail_pair_dichotomy {g_p g_q : ℝ}
    (hp : g_p ∈ Icc S.lo S.hi) (hq : g_q ∈ Icc S.lo S.hi) (hne : g_p ≠ g_q) :
    (g_p ∈ Ioo S.lo S.hi ∨ g_q ∈ Ioo S.lo S.hi) ∨
      ((g_p = S.lo ∧ g_q = S.hi) ∨ (g_p = S.hi ∧ g_q = S.lo)) := by
  by_cases hp_ioo : g_p ∈ Ioo S.lo S.hi
  · exact .inl (.inl hp_ioo)
  · by_cases hq_ioo : g_q ∈ Ioo S.lo S.hi
    · exact .inl (.inr hq_ioo)
    · right
      have hp_end : g_p = S.lo ∨ g_p = S.hi := by
        rcases hp.1.eq_or_lt with h1 | h1
        · exact .inl h1.symm
        · rcases hp.2.eq_or_lt with h2 | h2
          · exact .inr h2
          · exact (hp_ioo ⟨h1, h2⟩).elim
      have hq_end : g_q = S.lo ∨ g_q = S.hi := by
        rcases hq.1.eq_or_lt with h1 | h1
        · exact .inl h1.symm
        · rcases hq.2.eq_or_lt with h2 | h2
          · exact .inr h2
          · exact (hq_ioo ⟨h1, h2⟩).elim
      rcases hp_end with rfl | rfl <;> rcases hq_end with rfl | rfl
      · exact (hne rfl).elim
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨rfl, rfl⟩
      · exact (hne rfl).elim

end StripData

/-- 双端点不可省略 `NormalAt` 的显式几何反例：
    取严格负曲率闭抛物弧 `A = {(t, -t²) | t ∈ [0, 1]}`，端点 `p = (0, 0), q = (1, -1)`，
    法向 `n = (0, 1)`，以及位于切圆 `x² + (y + 1/2)² = 1/4` 上的对偶点 `a = (2/5, -1/5)`。
    尽管下轨外侧不等式 `⟪n, q - p⟫ < 0` 与 `sweep_lower` 内侧不等式
    `⟪n, a - p⟫ * ‖q - p‖² < ⟪n, q - p⟫ * ‖a - p‖²` 均严格成立，
    但因 `p, q` 均为闭弧端点而缺乏 `NormalAt`，在 `K = A ∪ {a}` 上仍存在合法支撑线
    `Support (A ∪ {a}) p q 0 v`。 -/
theorem dual_endpoint_support_counterexample :
    let A : Set P := { z : P | ∃ t ∈ Icc (0 : ℝ) 1, z = linVec2 t (-(t ^ 2)) }
    let p : P := linVec2 0 0
    let q : P := linVec2 1 (-1)
    let n : P := linVec2 0 1
    let a : P := linVec2 (2 / 5) (-(1 / 5))
    ⟪n, q - p⟫ < 0 ∧
    ⟪n, a - p⟫ * ‖q - p‖ ^ 2 < ⟪n, q - p⟫ * ‖a - p‖ ^ 2 ∧
    ∃ s v, Support (A ∪ {a}) p q s v := by
  dsimp only
  let A : Set P := { z : P | ∃ t ∈ Icc (0 : ℝ) 1, z = linVec2 t (-(t ^ 2)) }
  let p : P := linVec2 0 0
  let q : P := linVec2 1 (-1)
  let n : P := linVec2 0 1
  let a : P := linVec2 (2 / 5) (-(1 / 5))
  have hnq : ⟪n, q - p⟫ = -1 := by
    rw [dot2]
    simp [n, q, p]
  have hna : ⟪n, a - p⟫ = -(1 / 5 : ℝ) := by
    rw [dot2]
    simp [n, a, p]
  have hqnorm : ‖q - p‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, dot2]
    simp [q, p]
    norm_num
  have hanorm : ‖a - p‖ ^ 2 = 1 / 5 := by
    rw [← real_inner_self_eq_norm_sq, dot2]
    simp [a, p]
    norm_num
  refine ⟨by linarith, by rw [hna, hqnorm, hnq, hanorm]; norm_num, ?_⟩
  let v : P := linVec2 (-(1 / Real.sqrt 2)) (-(1 / Real.sqrt 2))
  have hsq2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hv_norm_sq : ‖v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, dot2]
    simp only [v, linVec2_zero, linVec2_one]
    have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hsq2_pos.ne']
    nlinarith
  have hv_norm : ‖v‖ = 1 := by
    nlinarith [norm_nonneg v]
  have hval_eq : ∀ z : P, val 0 v z = (2 / Real.sqrt 2) * (z 0 + z 1) := by
    intro z
    unfold val
    rw [zero_mul, zero_sub, dot2]
    simp only [v, linVec2_zero, linVec2_one]
    ring
  refine ⟨0, v, le_rfl, by simp [hv_norm], ?_, ?_⟩
  · rw [hval_eq p, hval_eq q]
    simp [p, q]
  · intro z hz
    rw [hval_eq p, hval_eq z]
    have hp0 : p 0 + p 1 = 0 := by simp [p]
    rw [hp0, mul_zero]
    have hcoeff : (0 : ℝ) ≤ 2 / Real.sqrt 2 := by positivity
    rcases hz with ⟨t, ht, rfl⟩ | rfl
    · simp only [linVec2_zero, linVec2_one]
      have hpoly : 0 ≤ t + -(t ^ 2) := by nlinarith [ht.1, ht.2]
      exact mul_nonneg hcoeff hpoly
    · simp only [linVec2_zero, linVec2_one]
      have hpos : (0 : ℝ) ≤ 2 / 5 + -(1 / 5 : ℝ) := by norm_num
      exact mul_nonneg hcoeff hpos

/-- 相似与镜像拷贝下的同条带排除：若基础集合 `A` 上已证 `Bracket A p q`（例如上述同条带定理），
    则对任意相似/镜像映射 `g : Similar`（将 `A` 映入 `K`），像点 `g.f p, g.f q` 不能共存于 `K` 的支撑圆/线。 -/
theorem strip_copy_stop (g : Similar) {A K : Set P} {p q v : P} {s : ℝ}
    (sub : ∀ x ∈ A, g.f x ∈ K) (hne : p ≠ q)
    (hbr : Bracket A p q) (hsupp : Support K (g.f p) (g.f q) s v) : False := by
  obtain ⟨b, w, hA⟩ := pull g sub hsupp
  exact bracket_stop hA hne hbr

/-! ## 6. 公理审计 -/

#print axioms arcsin_bounds_of_strip
#print axioms sin_arcsin_add_pos
#print axioms sin_arcsin_sub_pos
#print axioms sin_arcsin_pm_pos
#print axioms cos_normal_angle_sub_pos
#print axioms inner_railTangent_eVec
#print axioms inner_railTangent_eVec_pos
#print axioms StripData.hasDerivAt_rail
#print axioms StripData.inner_center_sub_rail_deriv
#print axioms StripData.rail_proj_strictMonoOn
#print axioms StripData.rail_ne_of_ne
#print axioms StripData.inner_rail_sub_centerDeriv_pos_fwd
#print axioms StripData.inner_rail_sub_centerDeriv_pos_rev
#print axioms StripData.strip_sweep_fwd
#print axioms StripData.strip_sweep_rev
#print axioms StripData.strip_sweep
#print axioms StripData.strip_sweep_lower
#print axioms StripData.normalAt_rail
#print axioms StripData.strip_bracket_diff_rail
#print axioms StripData.rail_continuousAt
#print axioms StripData.rail_continuousOn
#print axioms StripData.inner_normal_tangent
#print axioms StripData.inner_tangent_tangent
#print axioms StripData.normalAngle_deriv_eq_curvature_mul_speed
#print axioms StripData.normalAngle_lower_strictMonoOn
#print axioms StripData.lower_rail_inner_normal_neg
#print axioms StripData.upper_rail_chord_bound
#print axioms StripData.upper_rail_chord_bound_two
#print axioms StripData.arcData_one_chord_bound
#print axioms StripData.upper_rail_chord_bound_of_interior_arcData
#print axioms StripData.strip_arcData_lower
#print axioms StripData.strip_arcData_upper
#print axioms StripData.strip_bracket_lower_rail_of_normalAt
#print axioms StripData.strip_bracket_lower_rail
#print axioms StripData.strip_bracket_upper_rail_of_chord_bound
#print axioms StripData.strip_bracket_upper_rail_of_normalAt
#print axioms StripData.strip_bracket_upper_rail
#print axioms StripData.strip_stop_diff_rail
#print axioms StripData.strip_stop_diff_rail_of_rail_mem
#print axioms StripData.strip_stop_lower_rail_of_normalAt
#print axioms StripData.strip_stop_lower_rail
#print axioms StripData.strip_stop_lower_rail_of_rail_mem
#print axioms StripData.strip_stop_lower_rail_any_interior
#print axioms StripData.strip_stop_upper_rail_of_normalAt
#print axioms StripData.strip_stop_upper_rail
#print axioms StripData.strip_stop_upper_rail_of_interior_arcData
#print axioms StripData.strip_stop_upper_rail_of_rail_mem
#print axioms StripData.strip_stop_upper_rail_any_interior
#print axioms StripData.same_rail_pair_dichotomy
#print axioms dual_endpoint_support_counterexample
#print axioms strip_copy_stop

end
end DT

