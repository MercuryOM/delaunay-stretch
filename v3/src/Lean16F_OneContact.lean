import DelaunayLean.Section4
import Lean15K_Variation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Lean16F：修订稿 §4.1 混合接触（单侧接触）完整补块与 `Section4` 总装 (`DT.Lean16F`)

对照 `outputs/Lean14/Delaunay-revised.tex` §4.1（L134–148），严格复用
`DelaunayLean.Section4`（`section4_Mpp_pos`, `sin_sub_mul_cos_pos`）与
`DT.Lean15K`（`B_pos_of_mem_Ioo_pi`, `section4_1_Mpp_pos_obtuse`,
`section4_1_geom_identities`, `section4_1_stationarity`, `meanCostFn`,
`hasDerivAt_meanCost_m`, `dist2`, `rot2`, `hasDerivAt_dist2_horiz`,
`hasDerivAt_dist2_horiz_second`），**不重复 K 组已证定理**，补齐以下缺口：

1. **一维解析前提与端点排除**：
   - `H_fn_pos_all`：证明在全部合法几何域 `0 < a, 0 < m, a + m < π` 上 `H_fn a m > 0`；
   - `meanCostFn_pos_homog`、`hasDerivAt_meanCost_m_general`：一般 `k > 0` 下的 `∂M/∂m = k * H_fn a m > 0`；
   - `first_disk_zero_rail_not_slack` / `last_disk_zero_rail_not_slack`：排除首末盘作为松弛门旁的接触盘（由 `m < sin m` 矛盾），从而确立 `0 < u < π`、`h = r sin u > 0`、`0 < α`；
   - `f_lt_cos_a_acute`、`Delta_pos_of_stat_acute`：在 `0 < a, 0 < m, a + m < π/2` 上自动证 `f < cos a` 与驻点处 `Δ > 0`；
   - `Mpp_obtuse_neg_without_Delta_pos`：构造见证证明若缺 `Δ > 0`，钝角分支 `M''` 表达式可为负。

2. **固定 `(h, R, θ)` 时的显式函数 `r(m)`、`M(m)` 及其一、二阶导数**：
   - 定义 `x_fn`, `r_fn`, `M_fn`, `Delta_fn`, `cosu_fn`, `sinu_fn`, `Mp_fn`, `Mpp_fn`；
   - `hasDerivAt_x_fn`, `hasDerivAt_r_fn`, `hasDerivAt_M_fn`：直接求导得 `M' = r - m Δ cos u / s`；
   - `hasDerivAt_Mp_fn`：直接求导得 `M'' = m Δ² sin²u / (r s²) - 2 B Δ cos u / s`；
   - `section4_1_funcs_at_geom`：在基点 `m₀` 处核验与几何量 `(r, Δ, cos u, sin u, M', M'')` 完全重合；
   - `hasDerivAt_M_fn_first_disk`、`hasDerivAt_Mp_fn_first_disk`：显式核验退化端点 `h = 0 (u = π)` 处 `M' = r + m Δ / s > r` 且 `M'' = 2 B Δ / s > 0`；
   - `section4_1_Mpp_pos_u_eq_pi_div_two`：显式核验 `u = π/2` 边界处 `M'' = m Δ² / (r s²) > 0`。

3. **几何区间条件与微扰保持性**：
   - 定义 `u_fn = arccos ∘ cosu_fn`、`a_fn = u_fn - id`、`b_fn = θ - ·`；
   - `section4_1_geom_invariants`：对任意 `m ∈ (0, π)`（只要 `h > 0`）证明 `0 < r_fn`, `0 < u_fn < π`, `r_fn * sin u_fn = h`, `r_fn * cos u_fn = x_fn`, `r_fn * sin a_fn = R * sin b_fn`, `r_fn * cos a_fn - R * cos b_fn = Δ_fn`, `r_fn² - R² = Δ_fn (2 r_fn cos a_fn - Δ_fn)`；
   - `section4_1_local_feasibility`：在 `m₀` 的足够小邻域内保持 `m ∈ (0, π)`、`b_fn ∈ (0, π)`、`u_fn ∈ (0, π)`、`a_fn ∈ (0, π)`、`Δ_fn > 0` 以及松弛门不等式 `|ℓ_in - M_fn m| < R sin b_fn`。

4. **全分支 `M'' > 0` 总装与真实二维单侧接触变分排除**：
   - `section4_1_Mpp_pos_all`：联合 `DelaunayLean.Section4.section4_Mpp_pos`（`a + m < π/2`）与 `DT.Lean15K.section4_1_Mpp_pos_obtuse`（`π/2 ≤ a + m < π`），在全部 `0 < a, 0 < m, a + m < π` 上给出 `M'' > 0`；
   - `hasDerivAt_meanCost_localInverse`：由 `HasStrictDerivAt.localInverse` 在局部构造固定 `(h, k)` 下 `M(h, k, m_L(t)) = M(h, k, m₀) - t` 的光滑反函数 `m_L`（`m_L'(0) = -1 / H`）；
   - `OneContactGeom`：真实二维几何与平衡链数据包（**不假设** `Δ > 0`、`H > 0`、`M' = R` 或 `M'' ≤ 0`——全部导出）；
   - `one_contact_ell_stationarity_deriv`：从显式 `m_L(t)` 与二维旋转后缀端点证 `D_ell'(0) = -α / H + Y`；
   - `one_contact_m_first_and_second_deriv`：从显式 `r_fn`, `M_fn` 与固定右圆心 `O_R` 旋转后缀端点证 `Φ_m'(0) = (1 + ρ Y) (M' - R)`，且在 `M' = R` 时证 `Φ_m''(0) = (1 + ρ Y) M''`；
   - `one_contact_local_max_impossible`：调用 `DT.Lean15K.section4_1_stationarity` 与 `section4_1_Mpp_pos_all`（底层接入 `DelaunayLean.Section4.section4_Mpp_pos`）直接导出 `False`！
-/

namespace DT.Lean16F

open Real Filter Topology
open DelaunayLean.Section6
open DelaunayLean.Section4
open DT.Lean15K

/-! ## 一、`H > 0`、一般 `k > 0` 缩放、首末盘排除与符号/端点核查 -/

/-- 在全部合法几何域 `0 < a, 0 < m, a + m < π` 上，`H_fn a m = (1 - cos a * f(a, m)) / sin a > 0`。 -/
theorem H_fn_pos_all {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (ham : a + m < π) :
    0 < DT.UpperRedTeam.H_fn a m := by
  unfold DT.UpperRedTeam.H_fn f_fn
  have hsa : 0 < sin a := sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hsm : 0 < sin m := sin_pos_of_pos_of_lt_pi hm (by linarith)
  have hm2_pos : 0 < m / 2 := by linarith
  have hm2_lt : m / 2 < π / 2 := by linarith
  have hcm2 : 0 < cos (m / 2) := cos_pos_of_mem_Ioo ⟨by linarith, hm2_lt⟩
  have hprod : cos a * cos (a + m) ≤ cos (m / 2) ^ 2 := by
    have h1 : cos a * cos (a + m) = (cos m + cos (2 * a + m)) / 2 := by
      rw [show 2 * a + m = (a + m) + a by ring, Real.cos_add (a + m) a,
          show m = (a + m) - a by ring, Real.cos_sub (a + m) a]
      ring
    have h2 : cos (2 * a + m) ≤ 1 := cos_le_one _
    have h3 : (cos m + 1) / 2 = cos (m / 2) ^ 2 := by
      have := Real.cos_two_mul (m / 2)
      rw [show 2 * (m / 2) = m by ring] at this
      linarith
    linarith
  have hsin_m : sin m = 2 * sin (m / 2) * cos (m / 2) := by
    have := Real.sin_two_mul (m / 2)
    rwa [show 2 * (m / 2) = m by ring] at this
  have htan : 0 < sin (m / 2) - (m / 2) * cos (m / 2) :=
    sin_sub_mul_cos_pos hm2_pos hm2_lt
  have hnum1 : m * cos (m / 2) ^ 2 < sin m := by
    rw [hsin_m]
    nlinarith
  have hnum : 0 < sin m - m * (cos a * cos (a + m)) := by
    nlinarith [mul_le_mul_of_nonneg_left hprod hm.le]
  have hrew : (1 - cos a * (m * cos (a + m) / sin m)) / sin a =
      (sin m - m * (cos a * cos (a + m))) / (sin a * sin m) := by
    field_simp [hsa.ne', hsm.ne']
  rw [hrew]
  exact div_pos hnum (mul_pos hsa hsm)

/-- `meanCostFn` 的正一次齐次性：`M(k * h, k * k', m) = k * M(h, k', m)`（`k > 0`）。 -/
lemma meanCostFn_pos_homog {k h k' m : ℝ} (hk : 0 < k) :
    meanCostFn (k * h) (k * k') m = k * meanCostFn h k' m := by
  unfold meanCostFn radFn
  have hsq : (k * h) ^ 2 + (k * k') ^ 2 - 2 * (k * h) * (k * k') * cos m =
      k ^ 2 * (h ^ 2 + k' ^ 2 - 2 * h * k' * cos m) := by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk.le]
  ring

/-- 一般 `k > 0` 处 `∂M/∂m = k * H_fn a m`（复用 `DT.Lean15K.hasDerivAt_meanCost_m`）。 -/
theorem hasDerivAt_meanCost_m_general {a m k : ℝ}
    (ha : 0 < a) (hm : 0 < m) (ham : a + m < π) (hk : 0 < k) :
    let h := k * sin (a + m) / sin a
    HasDerivAt (fun t => meanCostFn h k t) (k * DT.UpperRedTeam.H_fn a m) m := by
  intro h
  have h1 := hasDerivAt_meanCost_m ha hm ham
  have h2 := h1.const_mul k
  have heq : (fun t => k * meanCostFn (sin (a + m) / sin a) 1 t) =
      (fun t => meanCostFn h k t) := by
    funext t
    have := (meanCostFn_pos_homog (k := k) (h := sin (a + m) / sin a) (k' := 1) (m := t) hk).symm
    simpa [h, mul_div_assoc] using this
  rwa [heq] at h2

/-- 一般 `k > 0` 处 `meanCostFn h k` 在 `m` 处有严格正导数 `k * H_fn a m > 0`。 -/
theorem hasStrictDerivAt_meanCost_m_general {a m k : ℝ}
    (ha : 0 < a) (hm : 0 < m) (ham : a + m < π) (hk : 0 < k) :
    let h := k * sin (a + m) / sin a
    HasStrictDerivAt (fun t => meanCostFn h k t) (k * DT.UpperRedTeam.H_fn a m) m := by
  intro h
  have hsa : 0 < sin a := sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hsm : 0 < sin m := sin_pos_of_pos_of_lt_pi hm (by linarith)
  have hpos : 0 < h ^ 2 + k ^ 2 - 2 * h * k * cos m := by
    have hs : h ^ 2 + k ^ 2 - 2 * h * k * cos m =
        k ^ 2 * ((sin (a + m) / sin a) ^ 2 + 1 ^ 2 - 2 * (sin (a + m) / sin a) * 1 * cos m) := by
      simp only [h]; ring
    rw [hs, radSq_at_geom hsa.ne']
    positivity
  have hder_eq : meanCost_m_fn h k m = k * DT.UpperRedTeam.H_fn a m := by
    have hd1 := hasDerivAt_meanCostFn_m hm (by linarith) hpos
    have hd2 := hasDerivAt_meanCost_m_general ha hm ham hk
    exact hd1.unique hd2
  -- 直接用 HasStrictDerivAt 构造（与 hasDerivAt_meanCostFn_m 同一组合链）
  unfold meanCostFn radFn
  let g : ℝ → ℝ := fun t => h ^ 2 + k ^ 2 - 2 * h * k * cos t
  have hg : HasStrictDerivAt g (2 * h * k * sin m) m := by
    have h1 := hasStrictDerivAt_const m (h ^ 2 + k ^ 2)
    have h2 := (hasStrictDerivAt_cos m).const_mul (2 * h * k)
    convert h1.sub h2 using 1; ring
  have hrt : HasStrictDerivAt (fun t => Real.sqrt (g t))
      ((2 * h * k * sin m) / (2 * Real.sqrt (g m))) m := by
    have hcomp := (Real.hasStrictDerivAt_sqrt hpos.ne').comp m hg
    have hval : 1 / (2 * Real.sqrt (g m)) * (2 * h * k * sin m) =
        2 * h * k * sin m / (2 * Real.sqrt (g m)) := by ring
    exact (hval ▸ hcomp)
  have hdiv := hrt.div (hasStrictDerivAt_sin m) hsm.ne'
  have hmul := hdiv.mul (hasStrictDerivAt_id m)
  have hd_val : ((2 * h * k * sin m / (2 * Real.sqrt (g m)) * sin m - √(g m) * cos m) /
        sin m ^ 2) * id m + ((fun t => √(g t)) / sin) m * 1 = meanCost_m_fn h k m := by
    have hrt_pos : 0 < Real.sqrt (g m) := Real.sqrt_pos.mpr hpos
    have hsq : Real.sqrt (g m) ^ 2 = g m := Real.sq_sqrt hpos.le
    unfold meanCost_m_fn rad_m_fn radFn
    change _ = Real.sqrt (g m) / sin m + m * ((h * k - (Real.sqrt (g m) / sin m) ^ 2 * cos m) /
      (Real.sqrt (g m) / sin m * sin m))
    simp only [id, Pi.div_apply]
    field_simp [hsm.ne', hrt_pos.ne']
    ring
  rw [hd_val, hder_eq] at hmul
  exact hmul

/-- 排除首盘作为松弛门旁的零轨接触盘：若 `ℓ₀ = 0, b₁ = π, m₁ = π - a₁, |ℓ₁| < k₁ = r₁ sin a₁`，
    则平衡 `r₁ m₁ = |ℓ₁|` 导致 `m₁ < sin m₁`，矛盾。 -/
theorem first_disk_zero_rail_not_slack {r₁ a₁ ℓ₁ : ℝ}
    (hr₁ : 0 < r₁) (_ha₁_0 : 0 < a₁) (ha₁_pi : a₁ < π)
    (hbal : r₁ * (π - a₁) = |ℓ₁|)
    (hslack : |ℓ₁| < r₁ * sin a₁) : False := by
  have hm0 : 0 < π - a₁ := by linarith
  have hsin_eq : sin a₁ = sin (π - a₁) := (Real.sin_pi_sub a₁).symm
  rw [hsin_eq] at hslack
  have hlt : π - a₁ < sin (π - a₁) := by
    nlinarith
  linarith [Real.sin_lt hm0]

/-- 对称排除末盘作为松弛门旁的零轨接触盘（`a_N = 0, m_N = b_N, |ℓ_{N-1}| < r_N sin b_N`）。 -/
theorem last_disk_zero_rail_not_slack {rN bN ℓ : ℝ}
    (hrN : 0 < rN) (hbN_0 : 0 < bN)
    (hbal : rN * bN = |ℓ|)
    (hslack : |ℓ| < rN * sin bN) : False := by
  have hlt : bN < sin bN := by nlinarith
  linarith [Real.sin_lt hbN_0]

/-- 锐角域 `0 < a, 0 < m, a + m < π/2` 上恒有 `0 < f(a, m) < 1` 且 `f(a, m) < cos a`。 -/
theorem f_bounds_acute {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (ham : a + m < π / 2) :
    0 < f_fn a m ∧ f_fn a m < 1 ∧ f_fn a m < cos a := by
  have hsm : 0 < sin m := sin_pos_of_pos_of_lt_pi hm (by linarith)
  have hsa : 0 < sin a := sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hca : 0 < cos a := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcu : 0 < cos (a + m) := cos_pos_of_mem_Ioo ⟨by linarith, ham⟩
  have hcm_sub : 0 < sin m - m * cos m := sin_sub_mul_cos_pos hm (by linarith)
  have hf_pos : 0 < f_fn a m := by
    unfold f_fn; positivity
  have hf_lt_ca : f_fn a m < cos a := by
    unfold f_fn
    rw [div_lt_iff₀ hsm, Real.cos_add]
    have h1 : 0 < cos a * (sin m - m * cos m) := mul_pos hca hcm_sub
    have h2 : 0 < m * sin a * sin m := by positivity
    linarith
  have hf_lt1 : f_fn a m < 1 := lt_of_lt_of_le hf_lt_ca (cos_le_one a)
  exact ⟨hf_pos, hf_lt1, hf_lt_ca⟩

/-- 锐角域 `a + m < π/2` 且满足驻点 `r - R = Δ * f` 与 `r² - R² = Δ * (2 r cos a - Δ)` 时，
    只要 `Δ ≠ 0`（即两圆心不重合），必自动推出 `Δ > 0`！ -/
theorem Delta_pos_of_stat_acute {a m r R Δ : ℝ}
    (ha : 0 < a) (hm : 0 < m) (ham : a + m < π / 2)
    (hr : 0 < r) (hΔ_ne : Δ ≠ 0)
    (hstat : r - R = Δ * f_fn a m)
    (hgeom : r ^ 2 - R ^ 2 = Δ * (2 * r * cos a - Δ)) :
    0 < Δ := by
  obtain ⟨hf_pos, hf_lt1, hf_lt_ca⟩ := f_bounds_acute ha hm ham
  have h1f2 : 0 < 1 - f_fn a m ^ 2 := by nlinarith
  have hR : R = r - Δ * f_fn a m := by linarith
  have h1 : Δ * (2 * r * f_fn a m - Δ * f_fn a m ^ 2) = Δ * (2 * r * cos a - Δ) := by
    have : r ^ 2 - R ^ 2 = Δ * (2 * r * f_fn a m - Δ * f_fn a m ^ 2) := by rw [hR]; ring
    linarith
  have h2 : 2 * r * f_fn a m - Δ * f_fn a m ^ 2 = 2 * r * cos a - Δ :=
    mul_left_cancel₀ hΔ_ne h1
  have h3 : Δ * (1 - f_fn a m ^ 2) = 2 * r * (cos a - f_fn a m) := by linarith
  have hrhs : 0 < 2 * r * (cos a - f_fn a m) := by
    have : 0 < cos a - f_fn a m := by linarith
    positivity
  nlinarith

/-- 符号审计反例：若缺失 `Δ > 0`，钝角分支 `cos u < 0` 下 `M''` 表达式**可以严格为负**。
    取 `a = π/4, m = π/2`（故 `u = 3π/4, sin m = 1, B = 1, cos u = -√2/2, sin²u = 1/2`）、
    `r = 1, Δ = -1/10`。 -/
theorem Mpp_obtuse_neg_without_Delta_pos :
    let a := π / 4
    let m := π / 2
    let u := a + m
    let s := sin m
    let B := 1 - m * (cos m / s)
    let r : ℝ := 1
    let Δ : ℝ := -(1 / 10)
    0 < a ∧ 0 < m ∧ u < π ∧ cos u < 0 ∧
      m * Δ ^ 2 * sin u ^ 2 / (r * s ^ 2) - 2 * B * Δ * cos u / s < 0 := by
  intro a m u s B r Δ
  have ha : 0 < a := by positivity
  have hm : 0 < m := by positivity
  have hu_lt : u < π := by dsimp [u, a, m]; linarith [pi_pos]
  have hs : s = 1 := by simp [s, m]
  have hc : cos m = 0 := by simp [m]
  have hB : B = 1 := by simp [B, hc, hs]
  have hcu : cos u = -(Real.sqrt 2 / 2) := by
    have : u = π - π / 4 := by dsimp [u, a, m]; ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hsu2 : sin u ^ 2 = 1 / 2 := by
    have : u = π - π / 4 := by dsimp [u, a, m]; ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_four]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hcu_neg : cos u < 0 := by
    rw [hcu]; have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num); linarith
  refine ⟨ha, hm, hu_lt, hcu_neg, ?_⟩
  rw [hs, hB, hsu2, hcu]
  have hpi : π < 4 := pi_lt_four
  have hsq2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  dsimp [m, r, Δ]
  nlinarith

/-! ## 二、固定 `(h, R, θ)` 的显式函数 `r(m)`, `M(m)` 及其一、二阶导数 -/

/-- `x(m) = r(m) cos u(m) = (h - R sin θ) cot m + R cos θ` -/
noncomputable def x_fn (h R θ m : ℝ) : ℝ :=
  (h - R * sin θ) * (cos m / sin m) + R * cos θ

/-- `r(m) = √(h² + x(m)²)` -/
noncomputable def r_fn (h R θ m : ℝ) : ℝ :=
  Real.sqrt (h ^ 2 + (x_fn h R θ m) ^ 2)

/-- `M(m) = r(m) * m` -/
noncomputable def M_fn (h R θ m : ℝ) : ℝ :=
  r_fn h R θ m * m

/-- `Δ(m) = (h - R sin θ) / sin m` -/
noncomputable def Delta_fn (h R θ m : ℝ) : ℝ :=
  (h - R * sin θ) / sin m

/-- `cos u(m) = x(m) / r(m)` -/
noncomputable def cosu_fn (h R θ m : ℝ) : ℝ :=
  x_fn h R θ m / r_fn h R θ m

/-- `sin u(m) = h / r(m)` -/
noncomputable def sinu_fn (h R θ m : ℝ) : ℝ :=
  h / r_fn h R θ m

/-- `M'(m) = r(m) - m Δ(m) cos u(m) / sin m` -/
noncomputable def Mp_fn (h R θ m : ℝ) : ℝ :=
  r_fn h R θ m - m * Delta_fn h R θ m * cosu_fn h R θ m / sin m

/-- `M''(m) = m Δ(m)² sin²u(m) / (r(m) sin²m) - 2 B(m) Δ(m) cos u(m) / sin m` -/
noncomputable def Mpp_fn (h R θ m : ℝ) : ℝ :=
  m * (Delta_fn h R θ m) ^ 2 * (sinu_fn h R θ m) ^ 2 / (r_fn h R θ m * sin m ^ 2) -
    2 * (1 - m * (cos m / sin m)) * Delta_fn h R θ m * cosu_fn h R θ m / sin m

lemma r_fn_pos {h R θ m : ℝ} (hh : 0 < h) : 0 < r_fn h R θ m := by
  unfold r_fn
  exact Real.sqrt_pos.mpr (by positivity)

lemma r_fn_sq (h R θ m : ℝ) :
    (r_fn h R θ m) ^ 2 = h ^ 2 + (x_fn h R θ m) ^ 2 := by
  unfold r_fn
  exact Real.sq_sqrt (by positivity)

lemma cosu_sq_add_sinu_sq {h R θ m : ℝ} (hh : 0 < h) :
    (cosu_fn h R θ m) ^ 2 + (sinu_fn h R θ m) ^ 2 = 1 := by
  unfold cosu_fn sinu_fn
  have hr : 0 < r_fn h R θ m := r_fn_pos hh
  have hrsq := r_fn_sq h R θ m
  field_simp [hr.ne']
  linarith

/-- `x'(m) = -Δ(m) / sin m` -/
lemma hasDerivAt_x_fn {h R θ m : ℝ} (hm0 : 0 < m) (hm1 : m < π) :
    HasDerivAt (x_fn h R θ) (-(Delta_fn h R θ m) / sin m) m := by
  unfold x_fn Delta_fn
  have hsm : 0 < sin m := sin_pos_of_pos_of_lt_pi hm0 hm1
  have hcot : HasDerivAt (fun t => cos t / sin t) (-(1 / sin m ^ 2)) m := by
    have hd := (hasDerivAt_cos m).div (hasDerivAt_sin m) hsm.ne'
    have hsc := Real.sin_sq_add_cos_sq m
    convert hd using 1
    field_simp [hsm.ne']
    linarith
  have hd := (hcot.const_mul (h - R * sin θ)).add_const (R * cos θ)
  convert hd using 1
  field_simp [hsm.ne']

/-- `r'(m) = -Δ(m) cos u(m) / sin m` -/
lemma hasDerivAt_r_fn {h R θ m : ℝ} (hh : 0 < h) (hm0 : 0 < m) (hm1 : m < π) :
    HasDerivAt (r_fn h R θ) (-(Delta_fn h R θ m) * cosu_fn h R θ m / sin m) m := by
  have hsm : 0 < sin m := sin_pos_of_pos_of_lt_pi hm0 hm1
  have hr : 0 < r_fn h R θ m := r_fn_pos hh
  have hx := hasDerivAt_x_fn (h := h) (R := R) (θ := θ) hm0 hm1
  have hq : HasDerivAt (fun t => h ^ 2 + (x_fn h R θ t) ^ 2)
      (2 * x_fn h R θ m * (-(Delta_fn h R θ m) / sin m)) m := by
    have h1 := (hx.pow 2).const_add (h ^ 2)
    convert h1 using 1; ring
  have hq_pos : h ^ 2 + (x_fn h R θ m) ^ 2 ≠ 0 := by positivity
  have hrt : HasDerivAt (r_fn h R θ)
      (2 * x_fn h R θ m * (-(Delta_fn h R θ m) / sin m) / (2 * r_fn h R θ m)) m :=
    hq.sqrt hq_pos
  convert hrt using 1
  unfold cosu_fn
  field_simp [hsm.ne', hr.ne']

/-- `M'(m) = r(m) - m Δ(m) cos u(m) / sin m`（从显式 `r(m)` 直接求导）。 -/
theorem hasDerivAt_M_fn {h R θ m : ℝ} (hh : 0 < h) (hm0 : 0 < m) (hm1 : m < π) :
    HasDerivAt (M_fn h R θ) (Mp_fn h R θ m) m := by
  unfold M_fn Mp_fn
  have hr := hasDerivAt_r_fn (h := h) (R := R) (θ := θ) hh hm0 hm1
  have hd := hr.mul (hasDerivAt_id m)
  have hfeq : (fun t => r_fn h R θ t * t) = r_fn h R θ * id := rfl
  rw [hfeq]
  convert hd using 1
  simp only [id]
  ring

/-- `M''(m) = m Δ(m)² sin²u(m) / (r(m) sin²m) - 2 B(m) Δ(m) cos u(m) / sin m`
    （直接对 `Mp_fn` 求导得到，无额外代数跳跃）。 -/
theorem hasDerivAt_Mp_fn {h R θ m : ℝ} (hh : 0 < h) (hm0 : 0 < m) (hm1 : m < π) :
    HasDerivAt (Mp_fn h R θ) (Mpp_fn h R θ m) m := by
  have hsm : 0 < sin m := sin_pos_of_pos_of_lt_pi hm0 hm1
  have hr_pos : 0 < r_fn h R θ m := r_fn_pos hh
  set c₀ := h - R * sin θ with hc₀
  set x := x_fn h R θ m with hx_def
  set r := r_fn h R θ m with hr_def
  set s := sin m with hs_def
  set c := cos m with hc_def
  have hrew : Mp_fn h R θ = fun t => r_fn h R θ t - (t * c₀) * x_fn h R θ t / (r_fn h R θ t * sin t ^ 2) := by
    funext t
    unfold Mp_fn Delta_fn cosu_fn
    rw [← hc₀]
    ring
  rw [hrew]
  have hr_d := hasDerivAt_r_fn (h := h) (R := R) (θ := θ) hh hm0 hm1
  have hx_d := hasDerivAt_x_fn (h := h) (R := R) (θ := θ) hm0 hm1
  have hnum_d : HasDerivAt (fun t => (t * c₀) * x_fn h R θ t)
      (c₀ * x + (m * c₀) * (-(Delta_fn h R θ m) / s)) m := by
    have ht : HasDerivAt (fun t => t * c₀) c₀ m := by
      simpa using (hasDerivAt_id m).mul_const c₀
    exact ht.mul hx_d
  have hden_d : HasDerivAt (fun t => r_fn h R θ t * sin t ^ 2)
      ((-(Delta_fn h R θ m) * cosu_fn h R θ m / s) * s ^ 2 + r * (2 * s * c)) m := by
    have hsin2 : HasDerivAt (fun t => sin t ^ 2) (2 * s * c) m := by
      convert (hasDerivAt_sin m).pow 2 using 1; simp [s, c]
    exact hr_d.mul hsin2
  have hden_ne : r * s ^ 2 ≠ 0 := by positivity
  have hq_d := hnum_d.div hden_d hden_ne
  have htot := hr_d.sub hq_d
  convert htot using 1
  unfold Mpp_fn Delta_fn cosu_fn sinu_fn
  have hsc_u : x ^ 2 + h ^ 2 = r ^ 2 := by
    have := r_fn_sq h R θ m
    rw [← hr_def, ← hx_def] at this; linarith
  have hc₀_eq : h - R * sin θ = c₀ := rfl
  rw [hc₀_eq, ← hx_def, ← hr_def, ← hs_def, ← hc_def]
  have hs_ne : s ≠ 0 := hsm.ne'
  have hr_ne : r ≠ 0 := hr_pos.ne'
  field_simp [hs_ne, hr_ne]
  have hsub : h ^ 2 = r ^ 2 - x ^ 2 := by linarith
  rw [hsub]
  ring

/-- 退化端点 `h = 0`（首盘 `u = π`）且 `x(m) < 0` 时：`r(m) = -x(m)`，
    `M'(m) = r(m) + m Δ(m) / sin m > r(m)`，`M''(m) = 2 B(m) Δ(m) / sin m`。 -/
theorem section4_1_first_disk_derivs {R θ m : ℝ}
    (hm0 : 0 < m) (hm1 : m < π)
    (hx_neg : x_fn 0 R θ m < 0) :
    HasDerivAt (M_fn 0 R θ)
      (r_fn 0 R θ m + m * Delta_fn 0 R θ m / sin m) m ∧
    HasDerivAt (Mp_fn 0 R θ)
      (2 * (1 - m * (cos m / sin m)) * Delta_fn 0 R θ m / sin m) m := by
  have hsm : 0 < sin m := sin_pos_of_pos_of_lt_pi hm0 hm1
  have hx_d := hasDerivAt_x_fn (h := 0) (R := R) (θ := θ) hm0 hm1
  have hx_ev : ∀ᶠ t in 𝓝 m, x_fn 0 R θ t < 0 :=
    hx_d.continuousAt.eventually (gt_mem_nhds hx_neg)
  have hr_eq_ev : ∀ᶠ t in 𝓝 m, r_fn 0 R θ t = -x_fn 0 R θ t := by
    filter_upwards [hx_ev] with t ht
    unfold r_fn
    rw [show (0 : ℝ) ^ 2 + (x_fn 0 R θ t) ^ 2 = (-x_fn 0 R θ t) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith)
  have hM_ev : ∀ᶠ t in 𝓝 m, M_fn 0 R θ t = (-x_fn 0 R θ t) * t := by
    filter_upwards [hr_eq_ev] with t ht
    unfold M_fn; rw [ht]
  have hM_d : HasDerivAt (M_fn 0 R θ) (r_fn 0 R θ m + m * Delta_fn 0 R θ m / sin m) m := by
    have hd := (hx_d.neg).mul (hasDerivAt_id m)
    have hd' := hd.congr_of_eventuallyEq hM_ev
    convert hd' using 1
    have hr0 : r_fn 0 R θ m = -x_fn 0 R θ m := hr_eq_ev.self_of_nhds
    rw [hr0]
    simp only [id, Pi.neg_apply]
    ring
  have hIoo : ∀ᶠ t in 𝓝 m, t ∈ Set.Ioo 0 π := Ioo_mem_nhds hm0 hm1
  have hMp_ev' : ∀ᶠ t in 𝓝 m, Mp_fn 0 R θ t = -x_fn 0 R θ t + t * (-(R * sin θ) / sin t ^ 2) := by
    filter_upwards [hx_ev, hr_eq_ev, hIoo] with t htx htr htI
    unfold Mp_fn cosu_fn Delta_fn
    rw [htr]
    have ht_ne : x_fn 0 R θ t ≠ 0 := htx.ne
    have hs_ne : sin t ≠ 0 := (sin_pos_of_pos_of_lt_pi htI.1 htI.2).ne'
    field_simp [ht_ne, hs_ne]
    ring
  have hMp_d : HasDerivAt (Mp_fn 0 R θ)
      (2 * (1 - m * (cos m / sin m)) * Delta_fn 0 R θ m / sin m) m := by
    have hs2_d : HasDerivAt (fun t => sin t ^ 2) (2 * sin m * cos m) m := by
      convert (hasDerivAt_sin m).pow 2 using 1; ring
    have hq_d : HasDerivAt (fun t => -(R * sin θ) / sin t ^ 2)
        ((0 * sin m ^ 2 - (-(R * sin θ)) * (2 * sin m * cos m)) / (sin m ^ 2) ^ 2) m :=
      (hasDerivAt_const m (-(R * sin θ))).div hs2_d (by positivity)
    have hd := hx_d.neg.add ((hasDerivAt_id m).mul hq_d)
    have hd' := hd.congr_of_eventuallyEq hMp_ev'
    convert hd' using 1
    unfold Delta_fn
    dsimp only [id]
    field_simp [hsm.ne']
    ring
  exact ⟨hM_d, hMp_d⟩

/-- 在几何基点 `m₀` 处，`x_fn, r_fn, Delta_fn, cosu_fn, sinu_fn, Mp_fn, Mpp_fn` 与论文公式完全一致
    （复用 `DT.Lean15K.section4_1_geom_identities`）。 -/
theorem section4_1_funcs_at_geom {a m₀ b r R Δ : ℝ}
    (ha : 0 < a) (hm0 : 0 < m₀) (ham : a + m₀ < π) (hr : 0 < r)
    (hk : r * sin a = R * sin b)
    (hΔ : Δ = r * cos a - R * cos b) :
    let h := r * sin (a + m₀)
    let θ := m₀ + b
    let u := a + m₀
    let s := sin m₀
    let B := 1 - m₀ * (cos m₀ / s)
    x_fn h R θ m₀ = r * cos u ∧
    r_fn h R θ m₀ = r ∧
    Delta_fn h R θ m₀ = Δ ∧
    cosu_fn h R θ m₀ = cos u ∧
    sinu_fn h R θ m₀ = sin u ∧
    Mp_fn h R θ m₀ = r - m₀ * Δ * cos u / s ∧
    Mpp_fn h R θ m₀ = m₀ * Δ ^ 2 * sin u ^ 2 / (r * s ^ 2) - 2 * B * Δ * cos u / s := by
  intro h θ u s B
  have hs : 0 < s := sin_pos_of_pos_of_lt_pi hm0 (by linarith)
  obtain ⟨h1, h2, _⟩ := section4_1_geom_identities (a := a) (m := m₀) (b := b) (r := r) (R := R) (Δ := Δ)
    hm0 (by linarith) hk hΔ
  have hDelta : Delta_fn h R θ m₀ = Δ := by
    unfold Delta_fn
    dsimp only [h, θ, s] at h1 hs ⊢
    rw [h1]
    exact mul_div_cancel_right₀ Δ hs.ne'
  have hx : x_fn h R θ m₀ = r * cos u := by
    unfold x_fn
    dsimp only [h, θ, u, s] at h1 hs ⊢
    rw [h1]
    have hmul : Δ * sin m₀ * (cos m₀ / sin m₀) = Δ * cos m₀ := by
      rw [← mul_div_assoc, mul_right_comm, mul_div_cancel_right₀ _ hs.ne']
    rw [hmul, hΔ]
    rw [Real.cos_add m₀ b, Real.cos_add a m₀]
    linear_combination sin m₀ * hk
  have hr_eq : r_fn h R θ m₀ = r := by
    unfold r_fn
    rw [hx]
    have hsq : h ^ 2 + (r * cos u) ^ 2 = r ^ 2 := by
      dsimp only [h, u]
      have hsc := Real.sin_sq_add_cos_sq (a + m₀)
      linear_combination r ^ 2 * hsc
    rw [hsq, Real.sqrt_sq hr.le]
  have hcosu : cosu_fn h R θ m₀ = cos u := by
    unfold cosu_fn; rw [hx, hr_eq]; field_simp [hr.ne']
  have hsinu : sinu_fn h R θ m₀ = sin u := by
    unfold sinu_fn; rw [hr_eq]; simp only [h, u]; field_simp [hr.ne']
  have hMp : Mp_fn h R θ m₀ = r - m₀ * Δ * cos u / s := by
    unfold Mp_fn; rw [hr_eq, hDelta, hcosu]
  have hMpp : Mpp_fn h R θ m₀ = m₀ * Δ ^ 2 * sin u ^ 2 / (r * s ^ 2) - 2 * B * Δ * cos u / s := by
    unfold Mpp_fn; rw [hr_eq, hDelta, hcosu, hsinu]
  exact ⟨hx, hr_eq, hDelta, hcosu, hsinu, hMp, hMpp⟩

/-! ## 三、几何区间不变量与微扰局部可行性 -/

/-- 由 `cos u(m) = x(m)/r(m)` 还原的入射半角 `u(m) ∈ (0, π)` -/
noncomputable def u_fn (h R θ m : ℝ) : ℝ :=
  Real.arccos (cosu_fn h R θ m)

/-- 随 `m` 同步演化的中门出射半角 `a(m) = u(m) - m` -/
noncomputable def a_fn (h R θ m : ℝ) : ℝ :=
  u_fn h R θ m - m

/-- 随 `m` 同步演化的右盘入射半角 `b(m) = θ - m` -/
def b_fn (θ m : ℝ) : ℝ := θ - m

/-- 对任意 `m ∈ (0, π)`（只要 `h > 0`），`u_fn, a_fn, b_fn, r_fn, Delta_fn` 严格满足
    修订稿 §4.1 的全部几何恒等式（`h = r sin u`、`k = r sin a = R sin b`、`Δ = r cos a - R cos b`、
    `r² - R² = Δ (2 r cos a - Δ)`）。 -/
theorem section4_1_geom_invariants {h R θ m : ℝ} (hh : 0 < h) (hm0 : 0 < m) (hm1 : m < π) :
    let r := r_fn h R θ m
    let u := u_fn h R θ m
    let a := a_fn h R θ m
    let b := b_fn θ m
    let Δ := Delta_fn h R θ m
    0 < r ∧
    0 < u ∧ u < π ∧
    r * sin u = h ∧
    r * cos u = x_fn h R θ m ∧
    r * sin a = R * sin b ∧
    r * cos a - R * cos b = Δ ∧
    r ^ 2 - R ^ 2 = Δ * (2 * r * cos a - Δ) := by
  intro r u a b Δ
  have hr : 0 < r := r_fn_pos hh
  have hsm : 0 < sin m := sin_pos_of_pos_of_lt_pi hm0 hm1
  have hsc : (cosu_fn h R θ m) ^ 2 + (sinu_fn h R θ m) ^ 2 = 1 := cosu_sq_add_sinu_sq hh
  have hsinu_pos : 0 < sinu_fn h R θ m := div_pos hh hr
  have hcos_lt : cosu_fn h R θ m < 1 := by nlinarith
  have hcos_gt : -1 < cosu_fn h R θ m := by nlinarith
  have hcos_u : cos u = cosu_fn h R θ m := Real.cos_arccos hcos_gt.le hcos_lt.le
  have hsin_u : sin u = sinu_fn h R θ m := by
    unfold u u_fn
    rw [Real.sin_arccos]
    have h1 : 1 - (cosu_fn h R θ m) ^ 2 = (sinu_fn h R θ m) ^ 2 := by linarith
    rw [h1, Real.sqrt_sq hsinu_pos.le]
  have hu0 : 0 < u := Real.arccos_pos.mpr hcos_lt
  have hu1 : u < π := Real.arccos_lt_pi.mpr hcos_gt
  have hrsinu : r * sin u = h := by
    rw [hsin_u]; unfold sinu_fn
    exact mul_div_cancel₀ h hr.ne'
  have hrcosu : r * cos u = x_fn h R θ m := by
    rw [hcos_u]; unfold cosu_fn
    exact mul_div_cancel₀ (x_fn h R θ m) hr.ne'
  have hΔs : Δ * sin m = h - R * sin θ := by
    unfold Δ Delta_fn; field_simp [hsm.ne']
  have hxs : x_fn h R θ m * sin m = (h - R * sin θ) * cos m + R * cos θ * sin m := by
    unfold x_fn; field_simp [hsm.ne']
  have hk_eq : r * sin a = R * sin b := by
    have : r * sin a = r * (sin u * cos m - cos u * sin m) := by
      simp only [a, a_fn]; rw [Real.sin_sub]
    rw [this]
    have hmul : r * (sin u * cos m - cos u * sin m) = h * cos m - x_fn h R θ m * sin m := by
      calc r * (sin u * cos m - cos u * sin m)
          = (r * sin u) * cos m - (r * cos u) * sin m := by ring
        _ = h * cos m - x_fn h R θ m * sin m := by rw [hrsinu, hrcosu]
    rw [hmul, hxs]
    simp only [b, b_fn]; rw [Real.sin_sub]
    ring
  have hΔ_eq : r * cos a - R * cos b = Δ := by
    have h1 : r * cos a = r * (cos u * cos m + sin u * sin m) := by
      simp only [a, a_fn]; rw [Real.cos_sub]
    have h2 : r * (cos u * cos m + sin u * sin m) = x_fn h R θ m * cos m + h * sin m := by
      calc r * (cos u * cos m + sin u * sin m)
          = (r * cos u) * cos m + (r * sin u) * sin m := by ring
        _ = x_fn h R θ m * cos m + h * sin m := by rw [hrcosu, hrsinu]
    have h3 : (r * cos a - R * cos b) * sin m = Δ * sin m := by
      rw [h1, h2, hΔs]
      simp only [b, b_fn]; rw [Real.cos_sub]
      have hscm := Real.sin_sq_add_cos_sq m
      calc (x_fn h R θ m * cos m + h * sin m - R * (cos θ * cos m + sin θ * sin m)) * sin m
          = (x_fn h R θ m * sin m) * cos m + (h - R * sin θ) * sin m ^ 2 - R * cos θ * cos m * sin m := by ring
        _ = ((h - R * sin θ) * cos m + R * cos θ * sin m) * cos m +
              (h - R * sin θ) * sin m ^ 2 - R * cos θ * cos m * sin m := by rw [hxs]
        _ = (h - R * sin θ) * (cos m ^ 2 + sin m ^ 2) := by ring
        _ = h - R * sin θ := by rw [show cos m ^ 2 + sin m ^ 2 = 1 by linarith]; ring
    exact mul_right_cancel₀ hsm.ne' h3
  have hsq_eq : r ^ 2 - R ^ 2 = Δ * (2 * r * cos a - Δ) := by
    exact (section4_1_geom_identities (a := a) (m := m) (b := b) (r := r) (R := R) (Δ := Δ)
      hm0 hm1 hk_eq hΔ_eq.symm).2.2
  exact ⟨hr, hu0, hu1, hrsinu, hrcosu, hk_eq, hΔ_eq, hsq_eq⟩

/-- 几何区间局部保持性：在 `m₀` 的足够小邻域内，`m`, `b(m)`, `u(m)`, `a(m)` 全部保持在 `(0, π)` 内，
    `r(m) > 0`, `Δ(m) > 0`，且若中门在 `m₀` 处严格松弛 `|ℓ_in - M(m₀)| < R sin b₀`，
    则微扰后仍严格松弛。 -/
theorem section4_1_local_feasibility {a₀ m₀ b₀ r R Δ ℓ_in : ℝ}
    (ha₀ : 0 < a₀) (hm₀ : 0 < m₀) (ham₀ : a₀ + m₀ < π)
    (hb₀_0 : 0 < b₀) (hb₀_pi : b₀ < π)
    (hr : 0 < r) (_hR : 0 < R) (hΔ_pos : 0 < Δ)
    (hk : r * sin a₀ = R * sin b₀)
    (hΔ : Δ = r * cos a₀ - R * cos b₀)
    (hslack : |ℓ_in - r * m₀| < R * sin b₀) :
    let h := r * sin (a₀ + m₀)
    let θ := m₀ + b₀
    ∀ᶠ m in 𝓝 m₀,
      m ∈ Set.Ioo 0 π ∧
      b_fn θ m ∈ Set.Ioo 0 π ∧
      u_fn h R θ m ∈ Set.Ioo 0 π ∧
      a_fn h R θ m ∈ Set.Ioo 0 π ∧
      0 < r_fn h R θ m ∧
      0 < Delta_fn h R θ m ∧
      |ℓ_in - M_fn h R θ m| < R * sin (b_fn θ m) := by
  intro h θ
  have hh : 0 < h := mul_pos hr (sin_pos_of_pos_of_lt_pi (by linarith) ham₀)
  have hm₀_pi : m₀ < π := by linarith
  have hsm₀ : 0 < sin m₀ := sin_pos_of_pos_of_lt_pi hm₀ hm₀_pi
  have hfuncs := section4_1_funcs_at_geom ha₀ hm₀ ham₀ hr hk hΔ
  have hcosu₀ : cosu_fn h R θ m₀ = cos (a₀ + m₀) := hfuncs.2.2.2.1
  have hr₀ : r_fn h R θ m₀ = r := hfuncs.2.1
  have hu₀ : u_fn h R θ m₀ = a₀ + m₀ := by
    unfold u_fn; rw [hcosu₀]
    exact Real.arccos_cos (by linarith) ham₀.le
  have ha_at : a_fn h R θ m₀ = a₀ := by
    unfold a_fn; rw [hu₀]; ring
  have hM₀ : M_fn h R θ m₀ = r * m₀ := by
    unfold M_fn; rw [hr₀]
  have hb_at : b_fn θ m₀ = b₀ := by
    unfold b_fn; simp only [θ]; ring
  have hcont_r : ContinuousAt (r_fn h R θ) m₀ :=
    (hasDerivAt_r_fn (h := h) (R := R) (θ := θ) hh hm₀ hm₀_pi).continuousAt
  have hcont_x : ContinuousAt (x_fn h R θ) m₀ :=
    (hasDerivAt_x_fn (h := h) (R := R) (θ := θ) hm₀ hm₀_pi).continuousAt
  have hcont_cosu : ContinuousAt (cosu_fn h R θ) m₀ :=
    hcont_x.div hcont_r (r_fn_pos hh).ne'
  have hcont_a : ContinuousAt (a_fn h R θ) m₀ :=
    (Real.continuous_arccos.continuousAt.comp hcont_cosu).sub continuousAt_id
  have hcont_b : ContinuousAt (b_fn θ) m₀ :=
    continuousAt_const.sub continuousAt_id
  have hcont_M : ContinuousAt (M_fn h R θ) m₀ :=
    (hasDerivAt_M_fn (h := h) (R := R) (θ := θ) hh hm₀ hm₀_pi).continuousAt
  have hcont_slack : ContinuousAt (fun m => R * sin (b_fn θ m) - |ℓ_in - M_fn h R θ m|) m₀ :=
    (continuousAt_const.mul (Real.continuous_sin.continuousAt.comp hcont_b)).sub
      (continuousAt_const.sub hcont_M).abs
  have hslack_pos : 0 < R * sin (b_fn θ m₀) - |ℓ_in - M_fn h R θ m₀| := by
    rw [hb_at, hM₀]; linarith
  have hc₀_pos : 0 < h - R * sin θ := by
    have := (section4_1_geom_identities (a := a₀) (m := m₀) (b := b₀) (r := r) (R := R) (Δ := Δ)
      hm₀ hm₀_pi hk hΔ).1
    rw [this]; exact mul_pos hΔ_pos hsm₀
  filter_upwards
    [Ioo_mem_nhds hm₀ hm₀_pi,
     hcont_b.eventually (Ioo_mem_nhds (by rw [hb_at]; exact hb₀_0) (by rw [hb_at]; exact hb₀_pi)),
     hcont_a.eventually (Ioo_mem_nhds (by rw [ha_at]; exact ha₀) (by rw [ha_at]; exact show a₀ < π by linarith)),
     hcont_slack.eventually (lt_mem_nhds hslack_pos)]
    with m hmI hbI haI hsI
  have hinv := section4_1_geom_invariants (h := h) (R := R) (θ := θ) hh hmI.1 hmI.2
  have hΔm_pos : 0 < Delta_fn h R θ m :=
    div_pos hc₀_pos (sin_pos_of_pos_of_lt_pi hmI.1 hmI.2)
  exact ⟨hmI, hbI, ⟨hinv.2.1, hinv.2.2.1⟩, haI, hinv.1, hΔm_pos, by linarith⟩

/-! ## 四、全分支 `M'' > 0`（接入 `DelaunayLean.Section4`）与二维单侧接触矛盾 -/

/-- `u = π/2` 边界处的显式正性：`M'' = m Δ² / (r sin²m) > 0`。 -/
theorem section4_1_Mpp_pos_u_eq_pi_div_two {a m r Δ : ℝ}
    (hm : 0 < m) (hm_pi : m < π) (hu : a + m = π / 2)
    (hr : 0 < r) (hΔ : 0 < Δ) :
    let u := a + m
    let s := sin m
    let B := 1 - m * (cos m / s)
    m * Δ ^ 2 * sin u ^ 2 / (r * s ^ 2) - 2 * B * Δ * cos u / s =
      m * Δ ^ 2 / (r * s ^ 2) ∧
    0 < m * Δ ^ 2 * sin u ^ 2 / (r * s ^ 2) - 2 * B * Δ * cos u / s := by
  intro u s B
  have hs : 0 < s := sin_pos_of_pos_of_lt_pi hm hm_pi
  have hsu : sin u = 1 := by simp [u, hu]
  have hcu : cos u = 0 := by simp [u, hu]
  have heq : m * Δ ^ 2 * sin u ^ 2 / (r * s ^ 2) - 2 * B * Δ * cos u / s =
      m * Δ ^ 2 / (r * s ^ 2) := by
    rw [hsu, hcu]; ring
  exact ⟨heq, by rw [heq]; positivity⟩

/-- §4.1 全分支 `M'' > 0`（总装定理）：
    - `a + m < π/2` 调用 **`DelaunayLean.Section4.section4_Mpp_pos`**；
    - `π/2 ≤ a + m < π` 调用 **`DT.Lean15K.section4_1_Mpp_pos_obtuse`**。 -/
theorem section4_1_Mpp_pos_all {a m b r R Δ : ℝ}
    (ha : 0 < a) (hm : 0 < m) (ham : a + m < π)
    (hr : 0 < r) (hΔ : 0 < Δ)
    (hk : r * sin a = R * sin b)
    (hΔ_eq : Δ = r * cos a - R * cos b)
    (hstat : r - m * Δ * cos (a + m) / sin m = R) :
    let u := a + m
    let s := sin m
    let B := 1 - m * (cos m / s)
    0 < m * Δ ^ 2 * sin u ^ 2 / (r * s ^ 2) - 2 * B * Δ * cos u / s := by
  intro u s B
  by_cases hlt : a + m < π / 2
  · have hstat' : r - R = Δ * (m * cos (a + m) / sin m) := by
      have : m * Δ * cos (a + m) / sin m = Δ * (m * cos (a + m) / sin m) := by ring
      linarith
    have hgeom : r ^ 2 - R ^ 2 = Δ * (2 * r * cos a - Δ) :=
      (section4_1_geom_identities (a := a) (m := m) (b := b) (r := r) (R := R) (Δ := Δ)
        hm (by linarith) hk hΔ_eq).2.2
    have hres := DelaunayLean.Section4.section4_Mpp_pos ha hm hlt hr hΔ hstat' hgeom
    dsimp only [u, s, B] at hres ⊢
    convert hres using 2
    ring
  · push Not at hlt
    have hcu : cos (a + m) ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hlt (by linarith)
    have hres := DT.Lean15K.section4_1_Mpp_pos_obtuse ha hm ham hr hΔ hcu
    simpa only [u, s, B] using hres

/-- 由 `HasStrictDerivAt` 构造固定 `(h, k)` 下 `M(h, k, m_L(t)) = M(h, k, m₀) - t` 的局部光滑反函数 `m_L`
    （不作为假设传入！）。 -/
theorem hasDerivAt_meanCost_localInverse {a m₀ k : ℝ}
    (ha : 0 < a) (hm₀ : 0 < m₀) (ham : a + m₀ < π) (hk : 0 < k) :
    let h := k * sin (a + m₀) / sin a
    let H := k * DT.UpperRedTeam.H_fn a m₀
    ∃ mL : ℝ → ℝ,
      mL 0 = m₀ ∧
      HasDerivAt mL (-(1 / H)) 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), meanCostFn h k (mL t) = meanCostFn h k m₀ - t := by
  intro h H
  have hH : 0 < H := mul_pos hk (H_fn_pos_all ha hm₀ ham)
  have hs : HasStrictDerivAt (fun t => meanCostFn h k t) H m₀ :=
    hasStrictDerivAt_meanCost_m_general ha hm₀ ham hk
  let inv := hs.localInverse (fun t => meanCostFn h k t) H m₀ hH.ne'
  have hinv_0 : inv (meanCostFn h k m₀) = m₀ := by
    have hleft := hs.eventually_left_inverse hH.ne'
    exact hleft.self_of_nhds
  have hinv_d : HasDerivAt inv H⁻¹ (meanCostFn h k m₀) :=
    (hs.to_localInverse hH.ne').hasDerivAt
  have hinv_right : ∀ᶠ y in 𝓝 (meanCostFn h k m₀), meanCostFn h k (inv y) = y :=
    hs.eventually_right_inverse hH.ne'
  let mL : ℝ → ℝ := fun t => inv (meanCostFn h k m₀ - t)
  refine ⟨mL, ?_, ?_, ?_⟩
  · simp [mL, hinv_0]
  · have hsub : HasDerivAt (fun t : ℝ => meanCostFn h k m₀ - t) (-1) 0 := by
      have h0 : HasDerivAt (fun _ : ℝ => meanCostFn h k m₀) 0 0 := hasDerivAt_const 0 _
      have hi : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id 0
      have hs := h0.sub hi
      have hfeq : (fun t : ℝ => meanCostFn h k m₀ - t) = (fun _ => meanCostFn h k m₀) - fun t => t := rfl
      rw [hfeq]
      rwa [show (0 : ℝ) - 1 = -1 by ring] at hs
    have hinv_d' : HasDerivAt inv H⁻¹ (meanCostFn h k m₀ - 0) := by
      rwa [sub_zero]
    have hc : HasDerivAt mL (H⁻¹ * (-1)) 0 := hinv_d'.comp (0 : ℝ) hsub
    have hval : H⁻¹ * (-1) = -(1 / H) := by field_simp [hH.ne']
    rwa [hval] at hc
  · have hsub_cont : ContinuousAt (fun t : ℝ => meanCostFn h k m₀ - t) 0 :=
      continuousAt_const.sub continuousAt_id
    have hmap : Tendsto (fun t : ℝ => meanCostFn h k m₀ - t) (𝓝 0) (𝓝 (meanCostFn h k m₀)) := by
      simpa using hsub_cont.tendsto
    exact hmap.eventually hinv_right

/-- 局部极大处的二阶必要条件：`f'(0) = 0` 且 `f''(0)` 存在 ⟹ `f''(0) ≤ 0`。 -/
lemma second_deriv_nonpos_of_isLocalMax' {f : ℝ → ℝ} {f'' : ℝ}
    (hf1 : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f t)
    (hf'0 : deriv f 0 = 0)
    (hf2 : HasDerivAt (deriv f) f'' 0)
    (hmax : IsLocalMax f 0) : f'' ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hslope : Tendsto (fun t : ℝ => t⁻¹ * (deriv f t - deriv f 0)) (𝓝[>] 0) (𝓝 f'') := by
    have h := hf2.tendsto_slope_zero_right
    exact h.congr (fun t => by simp [smul_eq_mul])
  have hgt : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ * (deriv f t - deriv f 0) :=
    hslope.eventually (lt_mem_nhds hpos)
  have hmax_ev : ∀ᶠ t in 𝓝 (0 : ℝ), f t ≤ f 0 := hmax
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.eventually_nhds_iff.mp (hf1.and hmax_ev)
  obtain ⟨δ₂, hδ₂, hsub₂⟩ := Metric.mem_nhdsWithin_iff.mp hgt
  set δ := min δ₁ δ₂ / 2 with hδ_def
  have hδ_pos : 0 < δ := by positivity
  have hdiff_on : ∀ t ∈ Set.Icc (0 : ℝ) δ, DifferentiableAt ℝ f t := by
    intro t ht
    refine (hsub₁ ?_).1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    have : δ < δ₁ := by rw [hδ_def]; linarith [min_le_left δ₁ δ₂]
    linarith [ht.2]
  have hf_le : f δ ≤ f 0 := by
    refine (hsub₁ ?_).2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ_pos.le]
    have : δ < δ₁ := by rw [hδ_def]; linarith [min_le_left δ₁ δ₂]
    linarith
  have hcont : ContinuousOn f (Set.Icc 0 δ) :=
    fun t ht => (hdiff_on t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hcI, hslope_eq⟩ := exists_deriv_eq_slope f hδ_pos hcont
    (fun t ht => (hdiff_on t ⟨ht.1.le, ht.2.le⟩).differentiableWithinAt)
  have hderiv_c_pos : 0 < deriv f c := by
    have hc_dist : dist c 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hcI.1]
      have : δ < δ₂ := by rw [hδ_def]; linarith [min_le_right δ₁ δ₂]
      linarith [hcI.2]
    have hsp : 0 < c⁻¹ * (deriv f c - deriv f 0) := hsub₂ ⟨hc_dist, hcI.1⟩
    rw [hf'0, sub_zero] at hsp
    have : 0 < c * (c⁻¹ * deriv f c) := mul_pos hcI.1 hsp
    rwa [← mul_assoc, mul_inv_cancel₀ hcI.1.ne', one_mul] at this
  have hle : (f δ - f 0) / (δ - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith

/-- 单侧接触（左盘上轨为零、右盘普通邻盘）的实际二维几何数据包。
    **不含** `Δ > 0`、`H > 0`、`1 + ρ Y > 0`、`M' = R` 或 `M'' ≤ 0` 作为假设字段，全部由几何与变分推导！ -/
structure OneContactGeom (ρ : ℝ) where
  D : ℝ
  φ : ℝ
  a : ℝ
  m : ℝ
  b : ℝ
  r : ℝ
  R : ℝ
  P : ℝ × ℝ
  O_R : ℝ × ℝ
  O_L : ℝ × ℝ
  hρ : 0 < ρ
  hD : 0 < D
  hφ_lo : -(π / 2) < φ
  hφ_hi : φ < π / 2
  ha : 0 < a
  hm : 0 < m
  ham : a + m < π
  hb0 : 0 < b
  hb_pi : b < π
  hr : 0 < r
  hR : 0 < R
  hα_pos : 0 < P.2
  hk_eq : r * sin a = R * sin b
  hcenter_vec : O_R = (O_L.1 + (r * cos a - R * cos b) * cos φ,
                       O_L.2 + (r * cos a - R * cos b) * sin φ)
  hO_lt : O_L.1 < O_R.1

namespace OneContactGeom

variable {ρ : ℝ} (G : OneContactGeom ρ)

noncomputable def Δ : ℝ := G.r * cos G.a - G.R * cos G.b
noncomputable def h : ℝ := G.r * sin (G.a + G.m)
noncomputable def k : ℝ := G.r * sin G.a
noncomputable def θ : ℝ := G.m + G.b
noncomputable def Y : ℝ := G.O_R.2 / G.R
noncomputable def H : ℝ := G.k * DT.UpperRedTeam.H_fn G.a G.m

lemma Δ_pos : 0 < G.Δ := by
  have hx : G.O_R.1 = G.O_L.1 + G.Δ * cos G.φ := congrArg Prod.fst G.hcenter_vec
  have hc : 0 < cos G.φ := cos_pos_of_mem_Ioo ⟨G.hφ_lo, G.hφ_hi⟩
  nlinarith [G.hO_lt]

lemma k_pos : 0 < G.k :=
  mul_pos G.hr (sin_pos_of_pos_of_lt_pi G.ha (by linarith [G.hm, G.ham]))

lemma h_pos : 0 < G.h :=
  mul_pos G.hr (sin_pos_of_pos_of_lt_pi (by linarith [G.ha, G.hm]) G.ham)

lemma H_pos : 0 < G.H :=
  mul_pos G.k_pos (H_fn_pos_all G.ha G.hm G.ham)

lemma h_eq_k_form : G.h = G.k * sin (G.a + G.m) / sin G.a := by
  unfold h k
  have hsa : 0 < sin G.a := sin_pos_of_pos_of_lt_pi G.ha (by linarith [G.hm, G.ham])
  field_simp [hsa.ne']

/-- 显式 `ℓ`-变分反函数 `m_L(t)`（由 `hasDerivAt_meanCost_localInverse` 构造） -/
noncomputable def mL_fn (t : ℝ) : ℝ :=
  Classical.choose (hasDerivAt_meanCost_localInverse G.ha G.hm G.ham G.k_pos) t

/-- 显式 `ℓ`-变分目标函数 `Φ_ell(t)`：中门与右盘绕共享点 `P` 旋转 `m_L(t) - m`，
    右后缀再绕 `O_R(t)` 旋转 `t / R`。 -/
noncomputable def Φ_ell_fn (t : ℝ) : ℝ :=
  let ψ := G.mL_fn t - G.m
  let ORt := (G.P.1 + (rot2 ψ (G.O_R.1 - G.P.1, G.O_R.2 - G.P.2)).1,
              G.P.2 + (rot2 ψ (G.O_R.1 - G.P.1, G.O_R.2 - G.P.2)).2)
  let e := (ORt.1 + (rot2 (ψ + t / G.R) (G.D - G.O_R.1, -G.O_R.2)).1,
            ORt.2 + (rot2 (ψ + t / G.R) (G.D - G.O_R.1, -G.O_R.2)).2)
  (meanCostFn G.h G.k G.m - t) - ρ * dist2 (0, 0) e

lemma mL_fn_spec :
    G.mL_fn 0 = G.m ∧
    HasDerivAt G.mL_fn (-(1 / G.H)) 0 ∧
    ∀ᶠ t in 𝓝 (0 : ℝ), meanCostFn G.h G.k (G.mL_fn t) = meanCostFn G.h G.k G.m - t := by
  have hs := Classical.choose_spec (hasDerivAt_meanCost_localInverse G.ha G.hm G.ham G.k_pos)
  have hh_eq : G.k * sin (G.a + G.m) / sin G.a = G.h := G.h_eq_k_form.symm
  change G.mL_fn 0 = G.m ∧
    HasDerivAt G.mL_fn (-(1 / (G.k * DT.UpperRedTeam.H_fn G.a G.m))) 0 ∧
    ∀ᶠ t in 𝓝 (0 : ℝ), meanCostFn (G.k * sin (G.a + G.m) / sin G.a) G.k (G.mL_fn t) =
      meanCostFn (G.k * sin (G.a + G.m) / sin G.a) G.k G.m - t at hs
  rw [hh_eq] at hs
  exact hs

/-- 显式 `ℓ`-变分曲线的一阶导数：`Φ_ell'(0) = -1 - ρ * (-α / H + Y)`。 -/
theorem ell_variation_hasDerivAt :
    HasDerivAt G.Φ_ell_fn (-1 - ρ * (-(G.P.2 / G.H) + G.Y)) 0 := by
  obtain ⟨hmL0, hmLd, _⟩ := G.mL_fn_spec
  let ψ : ℝ → ℝ := fun t => G.mL_fn t - G.m
  have hψ0 : ψ 0 = 0 := by simp [ψ, hmL0]
  have hψd : HasDerivAt ψ (-(1 / G.H)) 0 := by
    simpa [ψ] using hmLd.sub_const G.m
  let ω : ℝ → ℝ := fun t => ψ t + t / G.R
  have hω0 : ω 0 = 0 := by simp [ω, hψ0]
  have hωd : HasDerivAt ω (-(1 / G.H) + 1 / G.R) 0 := by
    have ht : HasDerivAt (fun t : ℝ => t / G.R) (1 / G.R) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).div_const G.R
    exact hψd.add ht
  let ORt : ℝ → ℝ × ℝ := fun t =>
    (G.P.1 + (rot2 (ψ t) (G.O_R.1 - G.P.1, G.O_R.2 - G.P.2)).1,
     G.P.2 + (rot2 (ψ t) (G.O_R.1 - G.P.1, G.O_R.2 - G.P.2)).2)
  let e : ℝ → ℝ × ℝ := fun t =>
    ((ORt t).1 + (rot2 (ω t) (G.D - G.O_R.1, -G.O_R.2)).1,
     (ORt t).2 + (rot2 (ω t) (G.D - G.O_R.1, -G.O_R.2)).2)
  have hOR0 : ORt 0 = G.O_R := by
    simp [ORt, hψ0, rot2_zero]
  have he0 : e 0 = (G.D, 0) := by
    simp [e, hOR0, hω0, rot2_zero]
  have hOR1 : HasDerivAt (fun t => (ORt t).1) ((G.O_R.2 - G.P.2) / G.H) 0 := by
    have hd := hasDerivAt_const_add_rot2_fst G.P.1 (G.O_R.1 - G.P.1, G.O_R.2 - G.P.2) hψd
    convert hd using 1
    simp only [hψ0, Real.sin_zero, Real.cos_zero]
    ring
  have hOR2 : HasDerivAt (fun t => (ORt t).2) (-(G.O_R.1 - G.P.1) / G.H) 0 := by
    have hd := hasDerivAt_const_add_rot2_snd G.P.2 (G.O_R.1 - G.P.1, G.O_R.2 - G.P.2) hψd
    convert hd using 1
    simp only [hψ0, Real.sin_zero, Real.cos_zero]
    ring
  have he1 : HasDerivAt (fun t => (e t).1) (-(G.P.2 / G.H) + G.Y) 0 := by
    have hd := hOR1.add ((hasDerivAt_rot2_fst (G.D - G.O_R.1, -G.O_R.2) (ω 0)).comp 0 hωd)
    have hfeq : (fun t => (e t).1) = (fun t => (ORt t).1) + (fun t => (rot2 t (G.D - G.O_R.1, -G.O_R.2)).1) ∘ ω := rfl
    rw [hfeq]
    have hval : (G.O_R.2 - G.P.2) / G.H +
        (-sin (ω 0) * (G.D - G.O_R.1, -G.O_R.2).1 - cos (ω 0) * (G.D - G.O_R.1, -G.O_R.2).2) *
          (-(1 / G.H) + 1 / G.R) = -(G.P.2 / G.H) + G.Y := by
      rw [hω0, Real.sin_zero, Real.cos_zero]
      unfold Y
      field_simp [G.H_pos.ne', G.hR.ne']
      ring
    rwa [hval] at hd
  have he2 : HasDerivAt (fun t => (e t).2)
      (-(G.O_R.1 - G.P.1) / G.H + (G.D - G.O_R.1) * (-(1 / G.H) + 1 / G.R)) 0 := by
    have hd := hOR2.add ((hasDerivAt_rot2_snd (G.D - G.O_R.1, -G.O_R.2) (ω 0)).comp 0 hωd)
    have hfeq : (fun t => (e t).2) = (fun t => (ORt t).2) + (fun t => (rot2 t (G.D - G.O_R.1, -G.O_R.2)).2) ∘ ω := rfl
    rw [hfeq]
    have hval : -(G.O_R.1 - G.P.1) / G.H +
        (cos (ω 0) * (G.D - G.O_R.1, -G.O_R.2).1 - sin (ω 0) * (G.D - G.O_R.1, -G.O_R.2).2) *
          (-(1 / G.H) + 1 / G.R) =
        -(G.O_R.1 - G.P.1) / G.H + (G.D - G.O_R.1) * (-(1 / G.H) + 1 / G.R) := by
      rw [hω0, Real.sin_zero, Real.cos_zero]
      ring
    rwa [hval] at hd
  have hD_d : HasDerivAt (fun t => dist2 (0, 0) (e t)) (-(G.P.2 / G.H) + G.Y) 0 := by
    have := hasDerivAt_dist2_horiz (s := fun _ => (0, 0)) (e := e)
      G.hD rfl he0 (hasDerivAt_const 0 0) (hasDerivAt_const 0 0) he1 he2
    simpa using this
  have hS_d : HasDerivAt (fun t => meanCostFn G.h G.k G.m - t) (-1) 0 := by
    have h0 : HasDerivAt (fun _ : ℝ => meanCostFn G.h G.k G.m) 0 0 := hasDerivAt_const 0 _
    have hi : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id 0
    have hs := h0.sub hi
    have hfeq : (fun t : ℝ => meanCostFn G.h G.k G.m - t) = (fun _ => meanCostFn G.h G.k G.m) - fun t => t := rfl
    rw [hfeq]
    rwa [show (0 : ℝ) - 1 = -1 by ring] at hs
  exact hS_d.sub (hD_d.const_mul ρ)

/-- 显式 `m`-变分目标函数 `Φ_m(t)`（固定 `h, R, θ, O_R`，右后缀绕 `O_R` 旋转 `ω(t) = t - (M(m+t) - M(m))/R`）。 -/
noncomputable def Φ_m_fn (t : ℝ) : ℝ :=
  let m' := G.m + t
  let ω := t - (M_fn G.h G.R G.θ m' - M_fn G.h G.R G.θ G.m) / G.R
  let e := (G.O_R.1 + (rot2 ω (G.D - G.O_R.1, -G.O_R.2)).1,
            G.O_R.2 + (rot2 ω (G.D - G.O_R.1, -G.O_R.2)).2)
  (M_fn G.h G.R G.θ m' - G.R * t) - ρ * dist2 (0, 0) e

/-- 显式 `m`-变分的一阶导数：`Φ_m'(0) = (1 + ρ Y) (M'(m) - R)`（从真实二维旋转端点导出）。 -/
theorem Φ_m_first_deriv :
    HasDerivAt G.Φ_m_fn ((1 + ρ * G.Y) * (Mp_fn G.h G.R G.θ G.m - G.R)) 0 := by
  let ω : ℝ → ℝ := fun t => t - (M_fn G.h G.R G.θ (G.m + t) - M_fn G.h G.R G.θ G.m) / G.R
  let e : ℝ → ℝ × ℝ := fun t =>
    (G.O_R.1 + (rot2 (ω t) (G.D - G.O_R.1, -G.O_R.2)).1,
     G.O_R.2 + (rot2 (ω t) (G.D - G.O_R.1, -G.O_R.2)).2)
  have hM_d : HasDerivAt (fun t => M_fn G.h G.R G.θ (G.m + t)) (Mp_fn G.h G.R G.θ G.m) 0 := by
    have hd : HasDerivAt (M_fn G.h G.R G.θ) (Mp_fn G.h G.R G.θ (G.m + 0)) (G.m + 0) := by
      simpa using hasDerivAt_M_fn (h := G.h) (R := G.R) (θ := G.θ) G.h_pos G.hm (by linarith [G.ha, G.ham])
    have hshift : HasDerivAt (fun t : ℝ => G.m + t) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add G.m
    have hcomp := hd.comp (0 : ℝ) hshift
    have hfeq : (fun t : ℝ => M_fn G.h G.R G.θ (G.m + t)) = M_fn G.h G.R G.θ ∘ (fun t => G.m + t) := rfl
    rw [hfeq]
    simpa using hcomp
  have hω0 : ω 0 = 0 := by simp [ω]
  have hωd : HasDerivAt ω (1 - Mp_fn G.h G.R G.θ G.m / G.R) 0 := by
    have h1 := (hM_d.sub_const (M_fn G.h G.R G.θ G.m)).div_const G.R
    exact (hasDerivAt_id (0 : ℝ)).sub h1
  have he0 : e 0 = (G.D, 0) := by simp [e, hω0, rot2_zero]
  have he1 : HasDerivAt (fun t => (e t).1) (-G.Y * (Mp_fn G.h G.R G.θ G.m - G.R)) 0 := by
    have hd := hasDerivAt_const_add_rot2_fst G.O_R.1 (G.D - G.O_R.1, -G.O_R.2) hωd
    convert hd using 1
    simp only [hω0, Real.sin_zero, Real.cos_zero, Y]
    field_simp [G.hR.ne']
    ring
  have he2 : HasDerivAt (fun t => (e t).2) ((G.D - G.O_R.1) * (1 - Mp_fn G.h G.R G.θ G.m / G.R)) 0 := by
    have hd := hasDerivAt_const_add_rot2_snd G.O_R.2 (G.D - G.O_R.1, -G.O_R.2) hωd
    convert hd using 1
    simp only [hω0, Real.sin_zero, Real.cos_zero]
    ring
  have hD_d : HasDerivAt (fun t => dist2 (0, 0) (e t)) (-G.Y * (Mp_fn G.h G.R G.θ G.m - G.R)) 0 := by
    have := hasDerivAt_dist2_horiz (s := fun _ => (0, 0)) (e := e)
      G.hD rfl he0 (hasDerivAt_const 0 0) (hasDerivAt_const 0 0) he1 he2
    simpa using this
  have hS_d : HasDerivAt (fun t => M_fn G.h G.R G.θ (G.m + t) - G.R * t)
      (Mp_fn G.h G.R G.θ G.m - G.R) 0 := by
    have hRt : HasDerivAt (fun t => G.R * t) G.R 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul G.R
    exact hM_d.sub hRt
  have htot := hS_d.sub (hD_d.const_mul ρ)
  have hfn : G.Φ_m_fn = (fun t => (M_fn G.h G.R G.θ (G.m + t) - G.R * t) - ρ * dist2 (0, 0) (e t)) := rfl
  rw [hfn]
  convert htot using 1
  ring

/-- 在驻点 `M'(m) = R` 处，显式 `m`-变分的二阶导数为 `Φ_m''(0) = (1 + ρ Y) * M''(m)`
    （直接从真实二维旋转端点与 `hasDerivAt_M_fn`、`hasDerivAt_Mp_fn` 推导，并检查可导邻域）。 -/
theorem Φ_m_second_deriv_at_stat (hstat : Mp_fn G.h G.R G.θ G.m = G.R) :
    (∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ G.Φ_m_fn t) ∧
    HasDerivAt (deriv G.Φ_m_fn) ((1 + ρ * G.Y) * Mpp_fn G.h G.R G.θ G.m) 0 := by
  let ω : ℝ → ℝ := fun t => t - (M_fn G.h G.R G.θ (G.m + t) - M_fn G.h G.R G.θ G.m) / G.R
  let ω' : ℝ → ℝ := fun t => 1 - Mp_fn G.h G.R G.θ (G.m + t) / G.R
  let e : ℝ → ℝ × ℝ := fun t =>
    (G.O_R.1 + (rot2 (ω t) (G.D - G.O_R.1, -G.O_R.2)).1,
     G.O_R.2 + (rot2 (ω t) (G.D - G.O_R.1, -G.O_R.2)).2)
  let dx : ℝ → ℝ := fun t => (e t).1
  let dy : ℝ → ℝ := fun t => (e t).2
  let Q : ℝ → ℝ := fun t => dx t ^ 2 + dy t ^ 2
  have hm_pi : G.m < π := by linarith [G.ha, G.ham]
  have hIoo : ∀ᶠ t in 𝓝 (0 : ℝ), G.m + t ∈ Set.Ioo 0 π := by
    have hc : ContinuousAt (fun t : ℝ => G.m + t) 0 := continuousAt_const.add continuousAt_id
    have hmem : Set.Ioo 0 π ∈ 𝓝 (G.m + 0) := by
      rw [add_zero]; exact Ioo_mem_nhds G.hm hm_pi
    exact hc.eventually hmem
  have hω_d : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt ω (ω' t) t := by
    filter_upwards [hIoo] with t ht
    have hsh : HasDerivAt (fun u : ℝ => G.m + u) 1 t :=
      (hasDerivAt_id t).const_add G.m
    have hM := (hasDerivAt_M_fn (h := G.h) (R := G.R) (θ := G.θ) G.h_pos ht.1 ht.2).comp t hsh
    have h1 := (hM.sub_const (M_fn G.h G.R G.θ G.m)).div_const G.R
    have hsub : HasDerivAt (fun u => u - (M_fn G.h G.R G.θ (G.m + u) - M_fn G.h G.R G.θ G.m) / G.R)
        (1 - Mp_fn G.h G.R G.θ (G.m + t) * 1 / G.R) t :=
      (hasDerivAt_id t).sub h1
    simpa [ω, ω'] using hsub
  have hω0 : ω 0 = 0 := by simp [ω]
  have hω'0 : ω' 0 = 0 := by simp [ω', hstat, div_self G.hR.ne']
  have he0 : e 0 = (G.D, 0) := by simp [e, hω0, rot2_zero]
  have hQ0 : Q 0 = G.D ^ 2 := by simp [Q, dx, dy, he0]
  have hQ0_pos : 0 < Q 0 := by rw [hQ0]; exact sq_pos_of_pos G.hD
  have hdx_d : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt dx
      ((-sin (ω t) * (G.D - G.O_R.1) - cos (ω t) * (-G.O_R.2)) * ω' t) t := by
    filter_upwards [hω_d] with t ht
    exact hasDerivAt_const_add_rot2_fst G.O_R.1 (G.D - G.O_R.1, -G.O_R.2) ht
  have hdy_d : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt dy
      ((cos (ω t) * (G.D - G.O_R.1) - sin (ω t) * (-G.O_R.2)) * ω' t) t := by
    filter_upwards [hω_d] with t ht
    exact hasDerivAt_const_add_rot2_snd G.O_R.2 (G.D - G.O_R.1, -G.O_R.2) ht
  have hQ_pos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < Q t := by
    have hc_dx := (hdx_d.self_of_nhds).continuousAt
    have hc_dy := (hdy_d.self_of_nhds).continuousAt
    have hc_Q : ContinuousAt Q 0 := (hc_dx.pow 2).add (hc_dy.pow 2)
    exact hc_Q.eventually (lt_mem_nhds hQ0_pos)
  let dx' : ℝ → ℝ := fun t => (-sin (ω t) * (G.D - G.O_R.1) - cos (ω t) * (-G.O_R.2)) * ω' t
  let dy' : ℝ → ℝ := fun t => (cos (ω t) * (G.D - G.O_R.1) - sin (ω t) * (-G.O_R.2)) * ω' t
  let Φ' : ℝ → ℝ := fun t =>
    (Mp_fn G.h G.R G.θ (G.m + t) - G.R) - ρ * ((dx t * dx' t + dy t * dy' t) / Real.sqrt (Q t))
  have hΦ_d_ev : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt G.Φ_m_fn (Φ' t) t := by
    filter_upwards [hIoo, hdx_d, hdy_d, hQ_pos] with t ht hxd hyd hQt
    have hsh : HasDerivAt (fun u : ℝ => G.m + u) 1 t :=
      (hasDerivAt_id t).const_add G.m
    have hM := (hasDerivAt_M_fn (h := G.h) (R := G.R) (θ := G.θ) G.h_pos ht.1 ht.2).comp t hsh
    have hS : HasDerivAt (fun u => M_fn G.h G.R G.θ (G.m + u) - G.R * u)
        (Mp_fn G.h G.R G.θ (G.m + t) - G.R) t := by
      have hRt : HasDerivAt (fun u => G.R * u) G.R t := by
        simpa using (hasDerivAt_id t).const_mul G.R
      have hsub := hM.sub hRt
      have hfeq : (fun u => M_fn G.h G.R G.θ (G.m + u) - G.R * u) =
          (M_fn G.h G.R G.θ ∘ HAdd.hAdd G.m) - fun u => G.R * u := rfl
      rw [hfeq]
      convert hsub using 1
      ring
    have hQ_d : HasDerivAt Q (2 * dx t * dx' t + 2 * dy t * dy' t) t := by
      convert (hxd.pow 2).add (hyd.pow 2) using 1; ring
    have hD : HasDerivAt (fun u => dist2 (0, 0) (e u))
        ((dx t * dx' t + dy t * dy' t) / Real.sqrt (Q t)) t := by
      have hrt := hQ_d.sqrt hQt.ne'
      have heq : (fun u => dist2 (0, 0) (e u)) = (fun u => Real.sqrt (Q u)) := by
        funext u; unfold dist2; simp [Q, dx, dy]
      rw [heq]
      convert hrt using 1
      ring
    exact hS.sub (hD.const_mul ρ)
  have hdiff_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ G.Φ_m_fn t := by
    filter_upwards [hΦ_d_ev] with t ht
    exact ht.differentiableAt
  have hderiv_ev : ∀ᶠ t in 𝓝 (0 : ℝ), deriv G.Φ_m_fn t = Φ' t := by
    filter_upwards [hΦ_d_ev] with t ht
    exact ht.deriv
  have hω'_d : HasDerivAt ω' (-(Mpp_fn G.h G.R G.θ G.m / G.R)) 0 := by
    have hsh : HasDerivAt (fun u : ℝ => G.m + u) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add G.m
    have hMp0 : HasDerivAt (Mp_fn G.h G.R G.θ) (Mpp_fn G.h G.R G.θ (G.m + 0)) (G.m + 0) := by
      simpa using hasDerivAt_Mp_fn (h := G.h) (R := G.R) (θ := G.θ) G.h_pos G.hm hm_pi
    have hMp := hMp0.comp 0 hsh
    have h1 : HasDerivAt (fun u => Mp_fn G.h G.R G.θ (G.m + u) / G.R)
        (Mpp_fn G.h G.R G.θ G.m / G.R) 0 := by
      simpa using hMp.div_const G.R
    have hsub := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1
    have hfeq : ω' = (fun _ => (1 : ℝ)) - fun u => Mp_fn G.h G.R G.θ (G.m + u) / G.R := rfl
    rw [hfeq]
    simpa using hsub
  have hdx'_d : HasDerivAt dx' (-G.Y * Mpp_fn G.h G.R G.θ G.m) 0 := by
    let fac : ℝ → ℝ := fun t => -sin (ω t) * (G.D - G.O_R.1) - cos (ω t) * (-G.O_R.2)
    have hfac_d : HasDerivAt fac ((-cos (ω 0) * (G.D - G.O_R.1) + sin (ω 0) * (-G.O_R.2)) * ω' 0) 0 := by
      have h1 := ((hasDerivAt_sin (ω 0)).comp 0 hω_d.self_of_nhds).neg.mul_const (G.D - G.O_R.1)
      have h2 := ((hasDerivAt_cos (ω 0)).comp 0 hω_d.self_of_nhds).mul_const (-G.O_R.2)
      have hsub := h1.sub h2
      have hfeq : fac = (fun y => -sin (ω y) * (G.D - G.O_R.1) - cos (ω y) * (-G.O_R.2)) := rfl
      rw [show (-cos (ω 0) * (G.D - G.O_R.1) + sin (ω 0) * (-G.O_R.2)) * ω' 0 =
        -(cos (ω 0) * ω' 0) * (G.D - G.O_R.1) - -sin (ω 0) * ω' 0 * (-G.O_R.2) by ring]
      exact hsub
    have hd := hfac_d.mul hω'_d
    convert hd using 1
    simp only [fac, hω0, hω'0, Real.sin_zero, Real.cos_zero, Y]
    field_simp [G.hR.ne']
    ring
  have hdy'_d : HasDerivAt dy' (-(G.D - G.O_R.1) * (Mpp_fn G.h G.R G.θ G.m / G.R)) 0 := by
    let fac : ℝ → ℝ := fun t => cos (ω t) * (G.D - G.O_R.1) - sin (ω t) * (-G.O_R.2)
    have hfac_d : HasDerivAt fac ((-sin (ω 0) * (G.D - G.O_R.1) - cos (ω 0) * (-G.O_R.2)) * ω' 0) 0 := by
      have h1 := ((hasDerivAt_cos (ω 0)).comp 0 hω_d.self_of_nhds).mul_const (G.D - G.O_R.1)
      have h2 := ((hasDerivAt_sin (ω 0)).comp 0 hω_d.self_of_nhds).mul_const (-G.O_R.2)
      have hsub := h1.sub h2
      rw [show (-sin (ω 0) * (G.D - G.O_R.1) - cos (ω 0) * (-G.O_R.2)) * ω' 0 =
        -sin (ω 0) * ω' 0 * (G.D - G.O_R.1) - cos (ω 0) * ω' 0 * (-G.O_R.2) by ring]
      exact hsub
    have hd := hfac_d.mul hω'_d
    convert hd using 1
    simp only [fac, hω0, hω'0, Real.sin_zero, Real.cos_zero]
    ring
  have hdx'0 : dx' 0 = 0 := by simp [dx', hω'0]
  have hdy'0 : dy' 0 = 0 := by simp [dy', hω'0]
  have hdx0 : dx 0 = G.D := by simp [dx, he0]
  have hdy0 : dy 0 = 0 := by simp [dy, he0]
  have hrt0 : Real.sqrt (Q 0) = G.D := by rw [hQ0, Real.sqrt_sq G.hD.le]
  have hnum_d : HasDerivAt (fun t => dx t * dx' t + dy t * dy' t)
      (G.D * (-G.Y * Mpp_fn G.h G.R G.θ G.m)) 0 := by
    have h1 := (hdx_d.self_of_nhds).mul hdx'_d
    have h2 := (hdy_d.self_of_nhds).mul hdy'_d
    convert h1.add h2 using 1
    simp only [hdx0, hdy0, hdx'0, hdy'0, hω'0]
    ring
  have hQ0_d : HasDerivAt Q (2 * dx 0 * dx' 0 + 2 * dy 0 * dy' 0) 0 := by
    convert ((hdx_d.self_of_nhds).pow 2).add ((hdy_d.self_of_nhds).pow 2) using 1; ring
  have hrt_d := hQ0_d.sqrt hQ0_pos.ne'
  have hdiv_d := hnum_d.div hrt_d (by rw [hrt0]; exact G.hD.ne')
  have hD2_d : HasDerivAt (fun t => (dx t * dx' t + dy t * dy' t) / Real.sqrt (Q t))
      (-G.Y * Mpp_fn G.h G.R G.θ G.m) 0 := by
    convert hdiv_d using 1
    rw [hdx0, hdy0, hdx'0, hdy'0, hrt0]
    field_simp [G.hD.ne']
    ring
  have hS2_d : HasDerivAt (fun t => Mp_fn G.h G.R G.θ (G.m + t) - G.R)
      (Mpp_fn G.h G.R G.θ G.m) 0 := by
    have hsh : HasDerivAt (fun u : ℝ => G.m + u) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add G.m
    have hMp0 : HasDerivAt (Mp_fn G.h G.R G.θ) (Mpp_fn G.h G.R G.θ (G.m + 0)) (G.m + 0) := by
      simpa using hasDerivAt_Mp_fn (h := G.h) (R := G.R) (θ := G.θ) G.h_pos G.hm hm_pi
    have hMp := hMp0.comp 0 hsh
    simpa using hMp.sub_const G.R
  have hΦ'_d : HasDerivAt Φ' ((1 + ρ * G.Y) * Mpp_fn G.h G.R G.θ G.m) 0 := by
    convert hS2_d.sub (hD2_d.const_mul ρ) using 1
    ring
  exact ⟨hdiff_ev, hΦ'_d.congr_of_eventuallyEq hderiv_ev⟩

/-- **修订稿 §4.1 端到端主定理**：
    对任意真实二维单侧接触几何 `G : OneContactGeom ρ`，只要 `Φ_ell`（显式反函数 `m_L`）
    与 `Φ_m_fn`（显式 `r_fn, M_fn`）在 `0` 处取局部极大，则立即推出 `False`！
    （复用 `DT.Lean15K.section4_1_stationarity`、`section4_1_Mpp_pos_all` 与 `DelaunayLean.Section4.section4_Mpp_pos`。） -/
theorem one_contact_local_max_impossible
    (hmax_ell : IsLocalMax G.Φ_ell_fn 0)
    (hmax_m : IsLocalMax G.Φ_m_fn 0) : False := by
  have hΦ_ell_d := G.ell_variation_hasDerivAt
  have hΦ_m_d := G.Φ_m_first_deriv
  obtain ⟨_, hpos, hM_stat⟩ := DT.Lean15K.section4_1_stationarity
    G.hρ G.hα_pos G.H_pos hΦ_ell_d hmax_ell hΦ_m_d hmax_m
  have hM_eq_R : Mp_fn G.h G.R G.θ G.m = G.R := by linarith
  obtain ⟨hdiff_ev, hΦ2_d⟩ := G.Φ_m_second_deriv_at_stat hM_eq_R
  have hΦ'0 : deriv G.Φ_m_fn 0 = 0 := by
    rw [hΦ_m_d.deriv, hM_eq_R]; ring
  have hΦ2_le : (1 + ρ * G.Y) * Mpp_fn G.h G.R G.θ G.m ≤ 0 :=
    second_deriv_nonpos_of_isLocalMax' hdiff_ev hΦ'0 hΦ2_d hmax_m
  have hMpp_le : Mpp_fn G.h G.R G.θ G.m ≤ 0 := by
    nlinarith
  have hfuncs := section4_1_funcs_at_geom G.ha G.hm G.ham G.hr G.hk_eq rfl
  have hMp_eq : Mp_fn G.h G.R G.θ G.m = G.r - G.m * G.Δ * cos (G.a + G.m) / sin G.m :=
    hfuncs.2.2.2.2.2.1
  have hMpp_eq : Mpp_fn G.h G.R G.θ G.m =
      G.m * G.Δ ^ 2 * sin (G.a + G.m) ^ 2 / (G.r * sin G.m ^ 2) -
        2 * (1 - G.m * (cos G.m / sin G.m)) * G.Δ * cos (G.a + G.m) / sin G.m :=
    hfuncs.2.2.2.2.2.2
  have hMp_val : G.r - G.m * G.Δ * cos (G.a + G.m) / sin G.m = G.R := by
    rw [← hMp_eq]; exact hM_eq_R
  have hMpp_pos : 0 < Mpp_fn G.h G.R G.θ G.m := by
    rw [hMpp_eq]
    exact section4_1_Mpp_pos_all G.ha G.hm G.ham G.hr G.Δ_pos G.hk_eq rfl hMp_val
  linarith

end OneContactGeom

/-! ## 五、`#print axioms` 全量审计 -/

#print axioms H_fn_pos_all
#print axioms meanCostFn_pos_homog
#print axioms hasDerivAt_meanCost_m_general
#print axioms hasStrictDerivAt_meanCost_m_general
#print axioms first_disk_zero_rail_not_slack
#print axioms last_disk_zero_rail_not_slack
#print axioms f_bounds_acute
#print axioms Delta_pos_of_stat_acute
#print axioms Mpp_obtuse_neg_without_Delta_pos
#print axioms hasDerivAt_x_fn
#print axioms hasDerivAt_r_fn
#print axioms hasDerivAt_M_fn
#print axioms hasDerivAt_Mp_fn
#print axioms section4_1_first_disk_derivs
#print axioms section4_1_funcs_at_geom
#print axioms section4_1_geom_invariants
#print axioms section4_1_local_feasibility
#print axioms section4_1_Mpp_pos_u_eq_pi_div_two
#print axioms section4_1_Mpp_pos_all
#print axioms hasDerivAt_meanCost_localInverse
#print axioms OneContactGeom.Δ_pos
#print axioms OneContactGeom.H_pos
#print axioms OneContactGeom.ell_variation_hasDerivAt
#print axioms OneContactGeom.Φ_m_first_deriv
#print axioms OneContactGeom.Φ_m_second_deriv_at_stat
#print axioms OneContactGeom.one_contact_local_max_impossible

end DT.Lean16F
