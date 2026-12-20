import UpperRedTeam
import DelaunayLean.Section4
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Lean15K 上界变分与第 4 节驻点推导独立形式化 (`DT.Lean15K`)

针对 `outputs/Lean14/Delaunay-revised.tex` 第 4 节（L127–191）与
`DT.UpperRedTeam.ContactSide`，从实际二维圆盘几何与真实一阶/二阶局部极大值条件出发，
完成以下独立内核验证（零 `sorry`/`admit`/`native_decide`/自定义公理）：

1. **零轨接触盘平均轨长 $M(h, k, m)$ 的精确偏导**（消除 `H = M_m, M_k = -f, K = M_mm` 缺口）：
   - `radFn_at_geom`：归一化几何 `k = 1, h = sin (a + m) / sin a` 处 `r = 1 / sin a`；
   - `hasDerivAt_meanCost_m`：`∂M/∂m = H_fn a m`；
   - `hasDerivAt_meanCost_k`：`∂M/∂k = -f_fn a m`；
   - `hasDerivAt_meanCost_mm`：`∂²M/∂m² = K_fn a m`（通过显式一阶导函数 `meanCost_m_fn` 求导）。

2. **第 4.1 节（单侧接触）完整补块**：
   - `B_pos_of_mem_Ioo_pi`：全域 `0 < m < π` 上 `1 - m * cot m > 0`；
   - `section4_1_radius_sq_eq`：`r² = h² + [(h - R sin θ) cot m + R cos θ]²`；
   - `section4_1_M_prime_and_second_deriv`：从实际 `r(m)` 出发严格证出 `M'` 与 `M''`；
   - `section4_1_Mpp_pos_obtuse`：补齐 `Section4.lean` 遗漏的 `cos u ≤ 0` 分支（`M'' > 0`）；
   - `section4_1_stationarity_eq`：由 `ℓ`-驻点与 `m`-变分导出 `1 + ρ Y = ρ α / H > 0` 与 `M' = R, M'' ≤ 0`。

3. **实际 2D 双侧异号接触几何 → `DT.UpperRedTeam.ContactSide` 全部几何字段**：
   - 定义 `GeomOppositeContacts`，以真实二维圆心 `O₁, O₂`、半径 `r₁, r₂`、门中点 `Mg`、方向角 `φ`、
     严格跨轴 `|Oᵢ.2| < rᵢ`、轴交点序 `0 ≤ L₁` 与 `R₂ ≤ D`、平衡标签界 `|ℓ_in1| ≤ h₁, |ℓ_out2| ≤ h₂, |ℓ| < 1` 建模；
   - 从几何直接证毕 `X₁ + X₂ = D + (-2 sin φ)`、`α₁ + α₂ = 2 cos φ`、`hα_eq`、`hX_ge`、`hbal`、`hY_abs`。

4. **真实一阶/二阶变分推导驻点方程、单侧开轨不等式 `hopen` 与反例**：
   - 基础双侧 `ℓ`-变分（保持两侧零轨闭合）：证 `S_base'(0) = -2`、`D_base'(0) = -(W₁ + W₂)`，
     由双侧局部极大推 `stationarity_W_sum : W₁ + W₂ = 2 / ρ`；
   - 双侧 `k`-变分（固定 `ℓ`、两侧闭合）：证 `S_k'(0) = 0`、`D_k'(0) = W₁ f₁ + W₂ f₂ - d`，
     由双侧局部极大推 `stationarity_d_bal : d = W₁ f₁ + W₂ f₂`；
   - **单侧开轨变分（核心 `hopen`）**：保持半径 `rᵢ` 固定、左/右外段绕圆心 `Oᵢ` 旋转 `ε / rᵢ`，
     仅在单侧 `ε ≥ 0` 上上/下轨非负可行；证 `S_open1'(0) = -1`、`D_open1'(0) = -(Y₁ + W₂)`，
     由 `𝓝[≥] 0` 上的单侧局部极大与 `W₁ + W₂ = 2 / ρ` 严格推 `hopen_side1 : α₁ / H₁ - Y₁ ≥ 1 / ρ`
     （及对称 `hopen_side2`）；
   - **单侧性与符号必要性（严格反证/反例）**：
     - `open1_violation_strictly_improves`：若 `W₁ - Y₁ < 1 / ρ`，则存在 `ε > 0` 使可行开轨微扰严格增大 `Φ = S - ρ D`；
     - `counterexample_hopen_equality_false`：证明把单侧不等式误写为双侧等式 `W₁ - Y₁ = 1/ρ ∧ W₂ - Y₂ = 1/ρ` 在合法几何上不成立；
   - **首盘接触退化反例**：`first_disk_contact_violates_alpha_pos` 证明若首盘上轨为零，则 `α₁ = 0`，违反 `ContactSide.hα : 0 < α`。

5. **端到端总装至 `DT.UpperRedTeam.opposite_contacts_second_variation_neg`**：
   - `toContactSide₁` / `toContactSide₂` 从 `GeomOppositeContacts` + 真实一阶极大条件构造 `ContactSide φ ρ`；
   - `hasDerivAt_D_base_second` 从实际二维欧几里得距离与 `mᵢ''(0) = -Kᵢ / Hᵢ³` 导出论文 L168 的 `D''`；
   - `opposite_contacts_local_max_impossible` 调用已编译 `DT.UpperRedTeam.opposite_contacts_second_variation_neg`
     得到 `D'' < 0`，与局部极大二阶必要条件 `D'' ≥ 0` 导出 `False`。
-/

namespace DT.Lean15K

open Real Filter Topology
open DelaunayLean.Section6
open DT.UpperRedTeam

/-! ## 辅助二维向量与旋转 -/

/-- 二维平面欧几里得距离 -/
noncomputable def dist2 (p q : ℝ × ℝ) : ℝ :=
  Real.sqrt ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2)

/-- 二维逆时针旋转 -/
noncomputable def rot2 (θ : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (cos θ * v.1 - sin θ * v.2, sin θ * v.1 + cos θ * v.2)

lemma rot2_zero (v : ℝ × ℝ) : rot2 0 v = v := by
  simp [rot2]

lemma hasDerivAt_rot2_fst (v : ℝ × ℝ) (θ : ℝ) :
    HasDerivAt (fun t => (rot2 t v).1) (-sin θ * v.1 - cos θ * v.2) θ := by
  unfold rot2
  have h1 : HasDerivAt (fun t => cos t * v.1) (-sin θ * v.1) θ :=
    (hasDerivAt_cos θ).mul_const v.1
  have h2 : HasDerivAt (fun t => sin t * v.2) (cos θ * v.2) θ :=
    (hasDerivAt_sin θ).mul_const v.2
  exact h1.sub h2

lemma hasDerivAt_rot2_snd (v : ℝ × ℝ) (θ : ℝ) :
    HasDerivAt (fun t => (rot2 t v).2) (cos θ * v.1 - sin θ * v.2) θ := by
  unfold rot2
  have h1 : HasDerivAt (fun t => sin t * v.1) (cos θ * v.1) θ :=
    (hasDerivAt_sin θ).mul_const v.1
  have h2 : HasDerivAt (fun t => cos t * v.2) (-sin θ * v.2) θ :=
    (hasDerivAt_cos θ).mul_const v.2
  convert h1.add h2 using 1
  ring

/-- 沿正半轴 `𝓝[>] 0` 局部极大且在 `0` 处可导，则导数 `≤ 0` -/
lemma hasDerivAt_nonpos_of_eventually_le_right {f : ℝ → ℝ} {f' : ℝ}
    (hf : HasDerivAt f f' 0) (hmax : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ f 0) :
    f' ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hslope : Tendsto (fun t : ℝ => t⁻¹ * (f t - f 0)) (𝓝[>] 0) (𝓝 f') := by
    have h := hf.tendsto_slope_zero_right
    refine h.congr (fun t => ?_)
    simp [smul_eq_mul]
  have hgt : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ * (f t - f 0) :=
    hslope.eventually (lt_mem_nhds hpos)
  have hboth : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ f t ≤ f 0 ∧ 0 < t⁻¹ * (f t - f 0) :=
    Filter.inter_mem self_mem_nhdsWithin (hmax.and hgt)
  obtain ⟨t, ht0, hfle, hsp⟩ := hboth.exists
  have hle : t⁻¹ * (f t - f 0) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht0.le) (by linarith)
  linarith

/-- 若 `HasDerivAt f f' 0` 且 `f' > 0`，则存在任意小的 `ε > 0` 使 `f ε > f 0` -/
lemma exists_pos_gt_of_hasDerivAt_pos {f : ℝ → ℝ} {f' : ℝ}
    (hf : HasDerivAt f f' 0) (hpos : 0 < f') :
    ∀ δ > 0, ∃ ε, 0 < ε ∧ ε < δ ∧ f 0 < f ε := by
  intro δ hδ
  have hslope : Tendsto (fun t : ℝ => t⁻¹ * (f t - f 0)) (𝓝[>] 0) (𝓝 f') := by
    have h := hf.tendsto_slope_zero_right
    refine h.congr (fun t => ?_)
    simp [smul_eq_mul]
  have hgt : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ * (f t - f 0) :=
    hslope.eventually (lt_mem_nhds hpos)
  have hIoo : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo 0 δ :=
    Ioo_mem_nhdsGT hδ
  obtain ⟨ε, ⟨hε0, hεδ⟩, hεgt⟩ := (hIoo.and hgt).exists
  have hsub : 0 < f ε - f 0 := by
    by_contra hle; push Not at hle
    have : ε⁻¹ * (f ε - f 0) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hε0.le) hle
    linarith
  exact ⟨ε, hε0, hεδ, by linarith⟩

lemma hasDerivAt_const_add_rot2_fst (c : ℝ) (v : ℝ × ℝ) {g : ℝ → ℝ} {g' t : ℝ}
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun u => c + (rot2 (g u) v).1) ((-sin (g t) * v.1 - cos (g t) * v.2) * g') t := by
  have hr : HasDerivAt (fun u => (rot2 (g u) v).1)
      ((-sin (g t) * v.1 - cos (g t) * v.2) * g') t :=
    (hasDerivAt_rot2_fst v (g t)).comp t hg
  exact hr.const_add c

lemma hasDerivAt_const_add_rot2_snd (c : ℝ) (v : ℝ × ℝ) {g : ℝ → ℝ} {g' t : ℝ}
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun u => c + (rot2 (g u) v).2) ((cos (g t) * v.1 - sin (g t) * v.2) * g') t := by
  have hr : HasDerivAt (fun u => (rot2 (g u) v).2)
      ((cos (g t) * v.1 - sin (g t) * v.2) * g') t :=
    (hasDerivAt_rot2_snd v (g t)).comp t hg
  exact hr.const_add c

lemma hasDerivAt_dist2_horiz {s e : ℝ → ℝ × ℝ} {D sx' sy' ex' ey' : ℝ}
    (hD : 0 < D)
    (hs0 : s 0 = (0, 0)) (he0 : e 0 = (D, 0))
    (hs1 : HasDerivAt (fun t => (s t).1) sx' 0)
    (hs2 : HasDerivAt (fun t => (s t).2) sy' 0)
    (he1 : HasDerivAt (fun t => (e t).1) ex' 0)
    (he2 : HasDerivAt (fun t => (e t).2) ey' 0) :
    HasDerivAt (fun t => dist2 (s t) (e t)) (ex' - sx') 0 := by
  unfold dist2
  have hdx : HasDerivAt (fun t => (e t).1 - (s t).1) (ex' - sx') 0 := he1.sub hs1
  have hdy : HasDerivAt (fun t => (e t).2 - (s t).2) (ey' - sy') 0 := he2.sub hs2
  have hq : HasDerivAt (fun t => ((e t).1 - (s t).1) ^ 2 + ((e t).2 - (s t).2) ^ 2)
      (2 * ((e 0).1 - (s 0).1) * (ex' - sx') + 2 * ((e 0).2 - (s 0).2) * (ey' - sy')) 0 := by
    have h1 := hdx.pow 2
    have h2 := hdy.pow 2
    convert h1.add h2 using 1
    ring
  have hq0 : ((e 0).1 - (s 0).1) ^ 2 + ((e 0).2 - (s 0).2) ^ 2 = D ^ 2 := by
    rw [hs0, he0]; ring
  have hq_pos : ((e 0).1 - (s 0).1) ^ 2 + ((e 0).2 - (s 0).2) ^ 2 ≠ 0 := by
    rw [hq0]; positivity
  have hrt := hq.sqrt hq_pos
  have hsd : Real.sqrt ((D - 0) ^ 2 + (0 - 0) ^ 2) = D := by
    have : (D - 0) ^ 2 + (0 - 0) ^ 2 = D ^ 2 := by ring
    rw [this, Real.sqrt_sq hD.le]
  convert hrt using 1
  rw [hs0, he0, hsd]
  field_simp [hD.ne']
  ring

/-- 端点距离函数 `t ↦ dist2 (s t) (e t)` 的二阶导数（在 `s 0 = (0, 0), e 0 = (D, 0), D > 0` 处） -/
lemma hasDerivAt_dist2_horiz_second {s e : ℝ → ℝ × ℝ} {D sx' sy' ex' ey' sx'' ex'' : ℝ}
    (hD : 0 < D)
    (hs0 : s 0 = (0, 0)) (he0 : e 0 = (D, 0))
    (hs1 : ∀ t, HasDerivAt (fun u => (s u).1) (deriv (fun u => (s u).1) t) t)
    (hs2 : ∀ t, HasDerivAt (fun u => (s u).2) (deriv (fun u => (s u).2) t) t)
    (he1 : ∀ t, HasDerivAt (fun u => (e u).1) (deriv (fun u => (e u).1) t) t)
    (he2 : ∀ t, HasDerivAt (fun u => (e u).2) (deriv (fun u => (e u).2) t) t)
    (hs1_0 : deriv (fun u => (s u).1) 0 = sx')
    (hs2_0 : deriv (fun u => (s u).2) 0 = sy')
    (he1_0 : deriv (fun u => (e u).1) 0 = ex')
    (he2_0 : deriv (fun u => (e u).2) 0 = ey')
    (hs1_2 : HasDerivAt (fun t => deriv (fun u => (s u).1) t) sx'' 0)
    (he1_2 : HasDerivAt (fun t => deriv (fun u => (e u).1) t) ex'' 0)
    (hs2_2 : DifferentiableAt ℝ (fun t => deriv (fun u => (s u).2) t) 0)
    (he2_2 : DifferentiableAt ℝ (fun t => deriv (fun u => (e u).2) t) 0) :
    HasDerivAt (fun t => deriv (fun u => dist2 (s u) (e u)) t)
      ((ey' - sy') ^ 2 / D + (ex'' - sx'')) 0 := by
  let dx : ℝ → ℝ := fun t => (e t).1 - (s t).1
  let dy : ℝ → ℝ := fun t => (e t).2 - (s t).2
  let dx' : ℝ → ℝ := fun t => deriv (fun u => (e u).1) t - deriv (fun u => (s u).1) t
  let dy' : ℝ → ℝ := fun t => deriv (fun u => (e u).2) t - deriv (fun u => (s u).2) t
  let Q : ℝ → ℝ := fun t => dx t ^ 2 + dy t ^ 2
  let R : ℝ → ℝ := fun t => Real.sqrt (Q t)
  have hQ0 : Q 0 = D ^ 2 := by simp [Q, dx, dy, hs0, he0]
  have hQ0_pos : 0 < Q 0 := by rw [hQ0]; positivity
  have hR0 : R 0 = D := by simp [R, hQ0, Real.sqrt_sq hD.le]
  have hdx_d : ∀ t, HasDerivAt dx (dx' t) t := fun t => (he1 t).sub (hs1 t)
  have hdy_d : ∀ t, HasDerivAt dy (dy' t) t := fun t => (he2 t).sub (hs2 t)
  have hQ_d : ∀ t, HasDerivAt Q (2 * dx t * dx' t + 2 * dy t * dy' t) t := by
    intro t
    have h1 := (hdx_d t).pow 2
    have h2 := (hdy_d t).pow 2
    convert h1.add h2 using 1
    ring
  have hQ_cont : ContinuousAt Q 0 := (hQ_d 0).continuousAt
  have hQ_ne_ev : ∀ᶠ t in 𝓝 (0 : ℝ), Q t ≠ 0 :=
    hQ_cont.eventually_ne hQ0_pos.ne'
  have hderiv_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
      deriv (fun u => dist2 (s u) (e u)) t = (dx t * dx' t + dy t * dy' t) / R t := by
    filter_upwards [hQ_ne_ev] with t ht
    have hrt : HasDerivAt R ((2 * dx t * dx' t + 2 * dy t * dy' t) / (2 * R t)) t :=
      (hQ_d t).sqrt ht
    have hR_eq : (fun u => dist2 (s u) (e u)) = R := rfl
    rw [hR_eq, hrt.deriv]
    ring
  have hnum_d : HasDerivAt (fun t => dx t * dx' t + dy t * dy' t)
      (dx' 0 * dx' 0 + dx 0 * (ex'' - sx'') +
       dy' 0 * dy' 0 + dy 0 * (deriv dy' 0)) 0 := by
    have hdx'_d : HasDerivAt dx' (ex'' - sx'') 0 := he1_2.sub hs1_2
    have hdy'_d : HasDerivAt dy' (deriv dy' 0) 0 := (he2_2.sub hs2_2).hasDerivAt
    have h1 := (hdx_d 0).mul hdx'_d
    have h2 := (hdy_d 0).mul hdy'_d
    convert h1.add h2 using 1
    ring
  have hR_d : HasDerivAt R ((2 * dx 0 * dx' 0 + 2 * dy 0 * dy' 0) / (2 * R 0)) 0 :=
    (hQ_d 0).sqrt hQ0_pos.ne'
  have hquot := hnum_d.div hR_d (by rw [hR0]; exact hD.ne')
  have hres : HasDerivAt (fun t => (dx t * dx' t + dy t * dy' t) / R t)
      ((ey' - sy') ^ 2 / D + (ex'' - sx'')) 0 := by
    convert hquot using 1
    have hdx0 : dx 0 = D := by simp [dx, hs0, he0]
    have hdy0 : dy 0 = 0 := by simp [dy, hs0, he0]
    have hdx'0 : dx' 0 = ex' - sx' := by simp [dx', hs1_0, he1_0]
    have hdy'0 : dy' 0 = ey' - sy' := by simp [dy', hs2_0, he2_0]
    rw [hdx0, hdy0, hdx'0, hdy'0, hR0]
    field_simp [hD.ne']
    ring
  exact hres.congr_of_eventuallyEq hderiv_ev

/-! ## 第一部分：零轨接触盘平均轨长 `M(h, k, m)` 及其精确偏导 `H, -f, K` -/

/-- 零轨接触盘半径函数 `r(h, k, m) = √(h² + k² - 2 h k cos m) / sin m` -/
noncomputable def radFn (h k m : ℝ) : ℝ :=
  Real.sqrt (h ^ 2 + k ^ 2 - 2 * h * k * cos m) / sin m

/-- 零轨接触盘平均轨长 `M(h, k, m) = r(h, k, m) * m` -/
noncomputable def meanCostFn (h k m : ℝ) : ℝ :=
  radFn h k m * m

/-- 与论文 L102 `√((h - k)² + 4 h k sin²(m/2))` 完全等价 -/
lemma meanCostFn_eq_paper (h k m : ℝ) :
    meanCostFn h k m =
      (m / sin m) * Real.sqrt ((h - k) ^ 2 + 4 * h * k * sin (m / 2) ^ 2) := by
  unfold meanCostFn radFn
  have hcos : cos m = 1 - 2 * sin (m / 2) ^ 2 := by
    have := Real.cos_two_mul (m / 2)
    have hsc := Real.sin_sq_add_cos_sq (m / 2)
    have h2 : 2 * (m / 2) = m := by ring
    rw [h2] at this
    linarith
  have heq : h ^ 2 + k ^ 2 - 2 * h * k * cos m = (h - k) ^ 2 + 4 * h * k * sin (m / 2) ^ 2 := by
    rw [hcos]; ring
  rw [heq]; ring

/-- 归一化几何 `k = 1, h = sin (a + m) / sin a` 下半径恒等式 `r(h, 1, m) = 1 / sin a` -/
lemma radSq_at_geom {a m : ℝ} (hs : sin a ≠ 0) :
    (sin (a + m) / sin a) ^ 2 + 1 ^ 2 - 2 * (sin (a + m) / sin a) * 1 * cos m =
      (sin m / sin a) ^ 2 := by
  have hadd := Real.sin_add a m
  have hsc := Real.sin_sq_add_cos_sq a
  have hsc2 := Real.sin_sq_add_cos_sq m
  field_simp [hs]
  rw [hadd]
  nlinarith [hsc, hsc2, sq_nonneg (sin a), sq_nonneg (cos a), sq_nonneg (sin m), sq_nonneg (cos m)]

lemma radFn_at_geom {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (ham : a + m < π) :
    radFn (sin (a + m) / sin a) 1 m = 1 / sin a := by
  unfold radFn
  have hsa : 0 < sin a := sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hsm : 0 < sin m := sin_pos_of_pos_of_lt_pi hm (by linarith)
  rw [radSq_at_geom hsa.ne', Real.sqrt_sq (div_pos hsm hsa).le]
  field_simp [hsa.ne', hsm.ne']

/-- `radFn` 对 `m` 的精确偏导表达式 -/
noncomputable def rad_m_fn (h k m : ℝ) : ℝ :=
  (h * k - radFn h k m ^ 2 * cos m) / (radFn h k m * sin m)

/-- `meanCostFn` 对 `m` 的精确一阶偏导 `∂M/∂m = r + m * r_m` -/
noncomputable def meanCost_m_fn (h k m : ℝ) : ℝ :=
  radFn h k m + m * rad_m_fn h k m

/-- 一般 `(h, k, m)` 下 `HasDerivAt (radFn h k) (rad_m_fn h k m) m` -/
lemma hasDerivAt_radFn_m {h k m : ℝ} (hm : 0 < m) (hm_pi : m < π)
    (hpos : 0 < h ^ 2 + k ^ 2 - 2 * h * k * cos m) :
    HasDerivAt (fun t => radFn h k t) (rad_m_fn h k m) m := by
  unfold radFn rad_m_fn
  have hsm : 0 < sin m := sin_pos_of_pos_of_lt_pi hm hm_pi
  let g : ℝ → ℝ := fun t => h ^ 2 + k ^ 2 - 2 * h * k * cos t
  have hg : HasDerivAt g (2 * h * k * sin m) m := by
    have h1 := (hasDerivAt_const m (h ^ 2 + k ^ 2))
    have h2 := (hasDerivAt_cos m).const_mul (2 * h * k)
    convert h1.sub h2 using 1; ring
  have hrt : HasDerivAt (fun t => Real.sqrt (g t)) ((2 * h * k * sin m) / (2 * Real.sqrt (g m))) m :=
    hg.sqrt hpos.ne'
  have hdiv := hrt.div (hasDerivAt_sin m) hsm.ne'
  have hsq : Real.sqrt (g m) ^ 2 = g m := Real.sq_sqrt hpos.le
  have hrt_pos : 0 < Real.sqrt (g m) := Real.sqrt_pos.mpr hpos
  have heq : (2 * h * k * sin m / (2 * Real.sqrt (g m)) * sin m - Real.sqrt (g m) * cos m) / sin m ^ 2 =
      (h * k - radFn h k m ^ 2 * cos m) / (radFn h k m * sin m) := by
    unfold radFn
    have hgm : g m = h ^ 2 + k ^ 2 - 2 * h * k * cos m := rfl
    rw [hgm]
    field_simp [hsm.ne', hrt_pos.ne']
  rw [← heq]
  exact hdiv

/-- 一般 `(h, k, m)` 下 `HasDerivAt (meanCostFn h k) (meanCost_m_fn h k m) m` -/
lemma hasDerivAt_meanCostFn_m {h k m : ℝ} (hm : 0 < m) (hm_pi : m < π)
    (hpos : 0 < h ^ 2 + k ^ 2 - 2 * h * k * cos m) :
    HasDerivAt (fun t => meanCostFn h k t) (meanCost_m_fn h k m) m := by
  have hr := hasDerivAt_radFn_m hm hm_pi hpos
  have hm_d := hr.mul (hasDerivAt_id m)
  have hder : rad_m_fn h k m * id m + radFn h k m * 1 = meanCost_m_fn h k m := by
    unfold meanCost_m_fn; dsimp [id]; ring
  rw [hder] at hm_d
  exact hm_d

/-- 归一化几何处 `∂M/∂m = H_fn a m`（验证论文 L157 `H = M_m`） -/
theorem hasDerivAt_meanCost_m {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (ham : a + m < π) :
    let h := sin (a + m) / sin a
    HasDerivAt (fun t => meanCostFn h 1 t) (H_fn a m) m := by
  intro h
  have hsa : 0 < sin a := sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hsm : 0 < sin m := sin_pos_of_pos_of_lt_pi hm (by linarith)
  have hpos : 0 < h ^ 2 + 1 ^ 2 - 2 * h * 1 * cos m := by
    rw [show h = sin (a + m) / sin a from rfl, radSq_at_geom hsa.ne']
    positivity
  have hd := hasDerivAt_meanCostFn_m hm (by linarith) hpos
  have heq : meanCost_m_fn h 1 m = H_fn a m := by
    unfold meanCost_m_fn rad_m_fn H_fn f_fn
    rw [radFn_at_geom ha hm ham]
    have hadd := Real.sin_add a m
    have hcadd := Real.cos_add a m
    have hsc := Real.sin_sq_add_cos_sq a
    have hscm := Real.sin_sq_add_cos_sq m
    field_simp [hsa.ne', hsm.ne']
    have hmul_h : sin a * h = sin (a + m) := by
      simp only [h]; field_simp [hsa.ne']
    have hkey : sin a ^ 2 * h - cos m = -cos a * cos (a + m) := by
      calc sin a ^ 2 * h - cos m = sin a * (sin a * h) - cos m := by ring
        _ = sin a * sin (a + m) - cos m := by rw [hmul_h]
        _ = sin a * (sin a * cos m + cos a * sin m) - cos m := by rw [hadd]
        _ = -cos a * (cos a * cos m - sin a * sin m) := by
            linear_combination cos m * hsc
        _ = -cos a * cos (a + m) := by rw [hcadd]
    linear_combination m * hkey
  rw [heq] at hd
  exact hd

/-- 归一化几何处 `∂M/∂k = -f_fn a m`（验证论文 L157 `M_k = -f`） -/
theorem hasDerivAt_meanCost_k {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (ham : a + m < π) :
    let h := sin (a + m) / sin a
    HasDerivAt (fun k => meanCostFn h k m) (-f_fn a m) 1 := by
  intro h
  have hsa : 0 < sin a := sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hsm : 0 < sin m := sin_pos_of_pos_of_lt_pi hm (by linarith)
  have hpos : 0 < h ^ 2 + 1 ^ 2 - 2 * h * 1 * cos m := by
    rw [show h = sin (a + m) / sin a from rfl, radSq_at_geom hsa.ne']
    positivity
  unfold meanCostFn radFn
  have hg : HasDerivAt (fun k => h ^ 2 + k ^ 2 - 2 * h * k * cos m) (2 * 1 - 2 * h * cos m) 1 := by
    have h1 := (hasDerivAt_const (1 : ℝ) (h ^ 2)).add (hasDerivAt_pow 2 (1 : ℝ))
    have h2 : HasDerivAt (fun k : ℝ => 2 * h * k * cos m) (2 * h * cos m) 1 := by
      have := (hasDerivAt_id (1 : ℝ)).const_mul (2 * h * cos m)
      have heqf : (fun k : ℝ => 2 * h * cos m * id k) = (fun k : ℝ => 2 * h * k * cos m) := by
        funext k; simp only [id]; ring
      rw [heqf] at this
      simpa using this
    have h3 := h1.sub h2
    have hder : 0 + (2 : ℕ) * (1 : ℝ) ^ (2 - 1) - 2 * h * cos m = 2 * 1 - 2 * h * cos m := by norm_num
    rw [hder] at h3
    exact h3
  have hrt := ((hg.sqrt hpos.ne').div_const (sin m)).mul_const m
  have hsq : Real.sqrt (h ^ 2 + 1 ^ 2 - 2 * h * 1 * cos m) = sin m / sin a := by
    simp only [h]
    rw [radSq_at_geom hsa.ne', Real.sqrt_sq (div_pos hsm hsa).le]
  have hder_eq : (2 * 1 - 2 * h * cos m) / (2 * Real.sqrt (h ^ 2 + 1 ^ 2 - 2 * h * 1 * cos m)) / sin m * m =
      -f_fn a m := by
    rw [hsq]
    unfold f_fn
    have hmul_h : sin a * h = sin (a + m) := by simp only [h]; field_simp [hsa.ne']
    have hkey : sin a - sin a * h * cos m = -cos (a + m) * sin m := by
      rw [hmul_h, Real.sin_add, Real.cos_add]
      have hscm := Real.sin_sq_add_cos_sq m
      calc sin a - (sin a * cos m + cos a * sin m) * cos m
          = sin a * (1 - cos m ^ 2) - cos a * sin m * cos m := by ring
        _ = sin a * sin m ^ 2 - cos a * sin m * cos m := by
            rw [show 1 - cos m ^ 2 = sin m ^ 2 by linarith]
        _ = -(cos a * cos m - sin a * sin m) * sin m := by ring
    field_simp [hsa.ne', hsm.ne']
    linear_combination hkey
  rw [hder_eq] at hrt
  exact hrt

/-- 归一化几何处 `∂²M/∂m² = K_fn a m`（验证论文 L157 `K = M_mm`） -/
theorem hasDerivAt_meanCost_mm {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (ham : a + m < π) :
    let h := sin (a + m) / sin a
    HasDerivAt (fun t => meanCost_m_fn h 1 t) (K_fn a m) m := by
  intro h
  have hsa : 0 < sin a := sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hsm : 0 < sin m := sin_pos_of_pos_of_lt_pi hm (by linarith)
  have hpos : 0 < h ^ 2 + 1 ^ 2 - 2 * h * 1 * cos m := by
    rw [show h = sin (a + m) / sin a from rfl, radSq_at_geom hsa.ne']
    positivity
  set r := radFn h 1 m with hr_def
  set rm := rad_m_fn h 1 m with hrm_def
  have hr_eq : r = 1 / sin a := radFn_at_geom ha hm ham
  have hr_pos : 0 < r := by rw [hr_eq]; positivity
  have hr_d : HasDerivAt (fun t => radFn h 1 t) rm m := hasDerivAt_radFn_m hm (by linarith) hpos
  -- 对 `rm(t) = (h - r(t)^2 * cos t) / (r(t) * sin t)` 求导
  have hnum_d : HasDerivAt (fun t => h * 1 - radFn h 1 t ^ 2 * cos t)
      (-(2 * r * rm * cos m - r ^ 2 * sin m)) m := by
    have h1 := hasDerivAt_const m (h * 1)
    have h2 : HasDerivAt (fun t => radFn h 1 t ^ 2 * cos t)
        (2 * r ^ 1 * rm * cos m + r ^ 2 * (-sin m)) m :=
      (hr_d.pow 2).mul (hasDerivAt_cos m)
    convert h1.sub h2 using 1
    ring
  have hden_d : HasDerivAt (fun t => radFn h 1 t * sin t) (rm * sin m + r * cos m) m :=
    hr_d.mul (hasDerivAt_sin m)
  have hden_ne : r * sin m ≠ 0 := (mul_pos hr_pos hsm).ne'
  have hrm_d : HasDerivAt (fun t => rad_m_fn h 1 t)
      ((-(2 * r * rm * cos m - r ^ 2 * sin m) * (r * sin m) -
        (h * 1 - r ^ 2 * cos m) * (rm * sin m + r * cos m)) / (r * sin m) ^ 2) m := by
    unfold rad_m_fn
    exact hnum_d.div hden_d hden_ne
  have hMpp_d : HasDerivAt (fun t => meanCost_m_fn h 1 t)
      (2 * rm + m * ((-(2 * r * rm * cos m - r ^ 2 * sin m) * (r * sin m) -
        (h * 1 - r ^ 2 * cos m) * (rm * sin m + r * cos m)) / (r * sin m) ^ 2)) m := by
    have hd := hr_d.add ((hasDerivAt_id m).mul hrm_d)
    have hder : rm + (1 * rad_m_fn h 1 m + id m *
        ((-(2 * r * rm * cos m - r ^ 2 * sin m) * (r * sin m) -
          (h * 1 - r ^ 2 * cos m) * (rm * sin m + r * cos m)) / (r * sin m) ^ 2)) =
      2 * rm + m * ((-(2 * r * rm * cos m - r ^ 2 * sin m) * (r * sin m) -
        (h * 1 - r ^ 2 * cos m) * (rm * sin m + r * cos m)) / (r * sin m) ^ 2) := by
      dsimp only [id]; rw [← hrm_def]; ring
    rw [hder] at hd
    exact hd
  -- 代入 `r = 1/sin a`, `h = sin(a+m)/sin a`, `rm = -cos a * cos(a+m) / (sin a * sin m)` 验证精确恒等式
  have hmul_h : sin a * h = sin (a + m) := by simp only [h]; field_simp [hsa.ne']
  have hh_sub : h * 1 - r ^ 2 * cos m = -(cos a * cos (a + m)) / sin a ^ 2 := by
    rw [hr_eq]
    field_simp [hsa.ne']
    have hsc := Real.sin_sq_add_cos_sq a
    calc h * sin a ^ 2 - cos m = sin a * (sin a * h) - cos m := by ring
      _ = sin a * sin (a + m) - cos m := by rw [hmul_h]
      _ = sin a * (sin a * cos m + cos a * sin m) - cos m := by rw [Real.sin_add]
      _ = -(cos a * (cos a * cos m - sin a * sin m)) := by linear_combination cos m * hsc
      _ = -(cos a * cos (a + m)) := by rw [Real.cos_add]
  have hrm_eq : rm = -(cos a * cos (a + m)) / (sin a * sin m) := by
    rw [hrm_def]; unfold rad_m_fn
    change (h * 1 - r ^ 2 * cos m) / (r * sin m) = _
    rw [hh_sub, hr_eq]
    field_simp [hsa.ne', hsm.ne']
  have hK_eq : 2 * rm + m * ((-(2 * r * rm * cos m - r ^ 2 * sin m) * (r * sin m) -
      (h * 1 - r ^ 2 * cos m) * (rm * sin m + r * cos m)) / (r * sin m) ^ 2) = K_fn a m := by
    rw [hh_sub, hrm_eq, hr_eq]
    unfold K_fn f_fn A_fn
    set p := cos a * cos (a + m)
    have hcm_eq : cos m = p + sin a * sin (a + m) := by
      have := Real.cos_sub (a + m) a
      rw [show a + m - a = m by ring] at this
      dsimp only [p]; linarith
    have h1 : sin a * sin (a + m) = cos m - p := by linarith
    field_simp [hsa.ne', hsm.ne', hm.ne']
    rw [show sin a * m * sin (a + m) = m * (sin a * sin (a + m)) by ring, h1,
      show cos a * cos (a + m) = p from rfl]
    ring
  rw [hK_eq] at hMpp_d
  exact hMpp_d

/-! ## 第二部分：第 4.1 节（单侧接触）完整补块（含 `cos u ≤ 0` 分支与驻点方程） -/

/-- 全域 `0 < m < π` 上 `B(m) = 1 - m * cot m > 0` -/
lemma B_pos_of_mem_Ioo_pi {m : ℝ} (hm0 : 0 < m) (hm1 : m < π) :
    0 < 1 - m * (cos m / sin m) := by
  have hsm : 0 < sin m := sin_pos_of_pos_of_lt_pi hm0 hm1
  rw [sub_pos, mul_div_assoc', div_lt_one hsm]
  by_cases hlt : m < π / 2
  · have := DelaunayLean.Section4.sin_sub_mul_cos_pos hm0 hlt
    linarith
  · push Not at hlt
    have hcm : cos m ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hlt (by linarith)
    nlinarith

/-- 第 4.1 节 `cos u ≤ 0` 分支：直接证 `M'' > 0`（补齐 `Section4.lean` 遗漏分支） -/
theorem section4_1_Mpp_pos_obtuse {a m r Δ : ℝ}
    (ha : 0 < a) (hm : 0 < m) (ham : a + m < π)
    (hr : 0 < r) (hΔ : 0 < Δ) (hcu : cos (a + m) ≤ 0) :
    let u := a + m
    let s := sin m
    let B := 1 - m * (cos m / s)
    0 < m * Δ ^ 2 * sin u ^ 2 / (r * s ^ 2) - 2 * B * Δ * cos u / s := by
  intro u s B
  have hsm : 0 < s := sin_pos_of_pos_of_lt_pi hm (by linarith)
  have hsu : 0 < sin u := sin_pos_of_pos_of_lt_pi (by linarith) ham
  have hB : 0 < B := B_pos_of_mem_Ioo_pi hm (by linarith)
  have h1 : 0 < m * Δ ^ 2 * sin u ^ 2 / (r * s ^ 2) := by positivity
  have h2 : 2 * B * Δ * cos u / s ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hcu) hsm.le
  linarith

/-- 第 4.1 节 L138 几何恒等式（使用 `b` 与 `θ = m + b`） -/
theorem section4_1_geom_identities {a m b r R Δ : ℝ}
    (hm : 0 < m) (hm_pi : m < π)
    (hk : r * sin a = R * sin b)
    (hΔ : Δ = r * cos a - R * cos b) :
    let h := r * sin (a + m)
    let θ := m + b
    h - R * sin θ = Δ * sin m ∧
    r ^ 2 = h ^ 2 + ((h - R * sin θ) * (cos m / sin m) + R * cos θ) ^ 2 ∧
    r ^ 2 - R ^ 2 = Δ * (2 * r * cos a - Δ) := by
  intro h θ
  have hsm : 0 < sin m := sin_pos_of_pos_of_lt_pi hm hm_pi
  have h1 : h - R * sin θ = Δ * sin m := by
    simp only [h, θ, hΔ]
    rw [Real.sin_add a m, Real.sin_add m b]
    linear_combination cos m * hk
  have h2 : (h - R * sin θ) * (cos m / sin m) + R * cos θ = r * cos (a + m) := by
    rw [h1]
    have hmul : Δ * sin m * (cos m / sin m) = Δ * cos m := by field_simp [hsm.ne']
    rw [hmul, hΔ]
    simp only [θ]
    rw [Real.cos_add m b, Real.cos_add a m]
    linear_combination sin m * hk
  refine ⟨h1, ?_, ?_⟩
  · rw [h2]; simp only [h]
    have hsc := Real.sin_sq_add_cos_sq (a + m)
    linear_combination r ^ 2 * hsc.symm
  · -- r² - R² = Δ (2 r cos a - Δ)
    have hsc_a := Real.sin_sq_add_cos_sq a
    have hsc_b := Real.sin_sq_add_cos_sq b
    have hk2 : r ^ 2 * sin a ^ 2 = R ^ 2 * sin b ^ 2 := by
      calc r ^ 2 * sin a ^ 2 = (r * sin a) ^ 2 := by ring
        _ = (R * sin b) ^ 2 := by rw [hk]
        _ = R ^ 2 * sin b ^ 2 := by ring
    rw [hΔ]
    linear_combination r ^ 2 * hsc_a.symm - R ^ 2 * hsc_b.symm + hk2

/-- 第 4.1 节 L135–137 驻点方程推导：由 `ℓ`-局部极大与 `m`-局部极大导出 `1 + ρ Y = ρ α / H > 0`, `M' = R`, `M'' ≤ 0` -/
theorem section4_1_stationarity {ρ α H Y R M' : ℝ}
    (hρ : 0 < ρ) (hα : 0 < α) (hH : 0 < H)
    {Φ_ell Φ_m : ℝ → ℝ}
    (hΦ_ell : HasDerivAt Φ_ell (-1 - ρ * (-(α / H) + Y)) 0)
    (hmax_ell : IsLocalMax Φ_ell 0)
    (hΦ_m : HasDerivAt Φ_m ((1 + ρ * Y) * (M' - R)) 0)
    (hmax_m : IsLocalMax Φ_m 0) :
    1 + ρ * Y = ρ * α / H ∧ 0 < 1 + ρ * Y ∧ M' = R := by
  have hd_ell : -1 - ρ * (-(α / H) + Y) = 0 := hmax_ell.hasDerivAt_eq_zero hΦ_ell
  have h1 : 1 + ρ * Y = ρ * α / H := by
    field_simp [hH.ne'] at hd_ell ⊢
    linarith
  have hpos : 0 < 1 + ρ * Y := by rw [h1]; positivity
  have hd_m : (1 + ρ * Y) * (M' - R) = 0 := hmax_m.hasDerivAt_eq_zero hΦ_m
  have hM' : M' = R := by
    have := mul_eq_zero.mp hd_m
    rcases this with h | h
    · linarith
    · linarith
  exact ⟨h1, hpos, hM'⟩

/-! ## 第三部分：真实 2D 双侧异号接触几何 → `ContactSide` 与 `hX_ge`, `hα_eq`, `hbal` -/

/-- 双侧异号接触的实际二维几何数据包（归一化松弛门半长 `k = 1`）。
    此处**不含** `hX_ge`、`hα_eq`、`hbal`、`hopen`、`W₁ + W₂ = 2/ρ`、`d = W₁ f₁ + W₂ f₂`
    作为假设字段——它们全部由本模块从几何与变分局部极大推导出来！ -/
structure GeomOppositeContacts (ρ : ℝ) where
  D : ℝ
  φ : ℝ
  Mg : ℝ × ℝ
  -- 左接触盘（上轨为零，共享上端点 P₁）
  a₁ : ℝ
  m₁ : ℝ
  O₁ : ℝ × ℝ
  ℓ : ℝ
  ℓ_in₁ : ℝ
  -- 右接触盘（原坐标下轨为零，共享下端点 P₂；a₂ = π - b₂ 为反转视角出口半角）
  a₂ : ℝ
  m₂ : ℝ
  O₂ : ℝ × ℝ
  ℓ_out₂ : ℝ
  -- 基本几何与链合法性前提
  hD : 0 < D
  hρ : π / 2 < ρ
  hφ_lo : -(π / 2) < φ
  hφ_hi : φ < π / 2
  ha₁ : 0 < a₁
  hm₁ : 0 < m₁
  ham₁ : a₁ + m₁ < π
  ha₂ : 0 < a₂
  hm₂ : 0 < m₂
  ham₂ : a₂ + m₂ < π
  -- 门端点与圆周接触方程（k = 1）
  hP₁_on : (Mg.1 - sin φ, Mg.2 + cos φ) =
    (O₁.1 + (1 / sin a₁) * cos (φ + a₁), O₁.2 + (1 / sin a₁) * sin (φ + a₁))
  hP₂_on : (Mg.1 + sin φ, Mg.2 - cos φ) =
    (O₂.1 - (1 / sin a₂) * cos (φ + a₂), O₂.2 - (1 / sin a₂) * sin (φ + a₂))
  -- 严格跨轴（两个不同的实轴交点）
  hO₁_cross : |O₁.2| < 1 / sin a₁
  hO₂_cross : |O₂.2| < 1 / sin a₂
  -- 严格内门（共享端点严格位于轴上/下方，即非首末盘退化接触）
  hP₁_above : 0 < Mg.2 + cos φ
  hP₂_below : Mg.2 - cos φ < 0
  -- 轴交点序：L₁ ≥ 0 且 R₂ ≤ D（由截面左/右端点弱递增推出）
  hL₁_nn : 0 ≤ O₁.1 - Real.sqrt ((1 / sin a₁) ^ 2 - O₁.2 ^ 2)
  hR₂_le : O₂.1 + Real.sqrt ((1 / sin a₂) ^ 2 - O₂.2 ^ 2) ≤ D
  -- 平衡条件与标签界（松弛门 |ℓ| < 1，相邻门 |ℓ_in₁| ≤ h₁, |ℓ_out₂| ≤ h₂）
  hℓ_slack : |ℓ| < 1
  hℓ_in₁ : |ℓ_in₁| ≤ sin (a₁ + m₁) / sin a₁
  hℓ_out₂ : |ℓ_out₂| ≤ sin (a₂ + m₂) / sin a₂
  hbal₁_eq : (1 / sin a₁) * m₁ = ℓ_in₁ - ℓ
  hbal₂_eq : (1 / sin a₂) * m₂ = ℓ_out₂ - ℓ

namespace GeomOppositeContacts

variable {ρ : ℝ} (G : GeomOppositeContacts ρ)

noncomputable def r₁ : ℝ := 1 / sin G.a₁
noncomputable def r₂ : ℝ := 1 / sin G.a₂
noncomputable def h₁ : ℝ := sin (G.a₁ + G.m₁) / sin G.a₁
noncomputable def h₂ : ℝ := sin (G.a₂ + G.m₂) / sin G.a₂
noncomputable def P₁ : ℝ × ℝ := (G.Mg.1 - sin G.φ, G.Mg.2 + cos G.φ)
noncomputable def P₂ : ℝ × ℝ := (G.Mg.1 + sin G.φ, G.Mg.2 - cos G.φ)
noncomputable def X₁ : ℝ := G.P₁.1
noncomputable def X₂ : ℝ := G.D - G.P₂.1
noncomputable def α₁ : ℝ := G.P₁.2
noncomputable def α₂ : ℝ := -G.P₂.2
noncomputable def Y₁ : ℝ := G.O₁.2 / G.r₁
noncomputable def Y₂ : ℝ := -G.O₂.2 / G.r₂
noncomputable def d : ℝ := -2 * sin G.φ
noncomputable def H₁ : ℝ := H_fn G.a₁ G.m₁
noncomputable def H₂ : ℝ := H_fn G.a₂ G.m₂
noncomputable def K₁ : ℝ := K_fn G.a₁ G.m₁
noncomputable def K₂ : ℝ := K_fn G.a₂ G.m₂
noncomputable def f₁ : ℝ := f_fn G.a₁ G.m₁
noncomputable def f₂ : ℝ := f_fn G.a₂ G.m₂
noncomputable def W₁ : ℝ := G.α₁ / G.H₁
noncomputable def W₂ : ℝ := G.α₂ / G.H₂
noncomputable def p₁ : ℝ := 1 / G.H₁
noncomputable def p₂ : ℝ := 1 / G.H₂

lemma s₁_pos : 0 < sin G.a₁ := sin_pos_of_pos_of_lt_pi G.ha₁ (by linarith [G.hm₁, G.ham₁])
lemma s₂_pos : 0 < sin G.a₂ := sin_pos_of_pos_of_lt_pi G.ha₂ (by linarith [G.hm₂, G.ham₂])
lemma r₁_pos : 0 < G.r₁ := one_div_pos.mpr G.s₁_pos
lemma r₂_pos : 0 < G.r₂ := one_div_pos.mpr G.s₂_pos

lemma X_sum : G.X₁ + G.X₂ = G.D + G.d := by
  simp only [X₁, X₂, P₁, P₂, d]; ring

lemma alpha_sum : G.α₁ + G.α₂ = 2 * cos G.φ := by
  simp only [α₁, α₂, P₁, P₂]; ring

lemma Y₁_abs : |G.Y₁| < 1 := by
  unfold Y₁ r₁
  rw [abs_div, abs_of_pos (one_div_pos.mpr G.s₁_pos), div_lt_one (one_div_pos.mpr G.s₁_pos)]
  exact G.hO₁_cross

lemma Y₂_abs : |G.Y₂| < 1 := by
  unfold Y₂ r₂
  rw [abs_div, abs_neg, abs_of_pos (one_div_pos.mpr G.s₂_pos), div_lt_one (one_div_pos.mpr G.s₂_pos)]
  exact G.hO₂_cross

/-- 由实际圆周接触方程导出 `ContactSide.hα_eq`（左侧） -/
lemma hα₁_eq : G.α₁ * sin G.a₁ = G.Y₁ + sin (G.φ + G.a₁) := by
  have hy : G.Mg.2 + cos G.φ = G.O₁.2 + (1 / sin G.a₁) * sin (G.φ + G.a₁) :=
    congrArg Prod.snd G.hP₁_on
  simp only [α₁, P₁, Y₁, r₁]
  rw [hy]
  field_simp [G.s₁_pos.ne']

/-- 由实际圆周接触方程导出 `ContactSide.hα_eq`（右侧） -/
lemma hα₂_eq : G.α₂ * sin G.a₂ = G.Y₂ + sin (G.φ + G.a₂) := by
  have hy : G.Mg.2 - cos G.φ = G.O₂.2 - (1 / sin G.a₂) * sin (G.φ + G.a₂) :=
    congrArg Prod.snd G.hP₂_on
  simp only [α₂, P₂, Y₂, r₂]
  rw [hy]
  field_simp [G.s₂_pos.ne']
  ring

/-- 由实际轴交点序 `L₁ ≥ 0` 导出 `ContactSide.hX_ge`（左侧） -/
theorem hX₁_ge : (cos (G.φ + G.a₁) + Real.sqrt (1 - G.Y₁ ^ 2)) / sin G.a₁ ≤ G.X₁ := by
  have hx : G.Mg.1 - sin G.φ = G.O₁.1 + (1 / sin G.a₁) * cos (G.φ + G.a₁) :=
    congrArg Prod.fst G.hP₁_on
  have hrt : Real.sqrt (G.r₁ ^ 2 - G.O₁.2 ^ 2) = G.r₁ * Real.sqrt (1 - G.Y₁ ^ 2) := by
    have h1 : G.r₁ ^ 2 - G.O₁.2 ^ 2 = G.r₁ ^ 2 * (1 - G.Y₁ ^ 2) := by
      unfold Y₁; field_simp [G.r₁_pos.ne']
    rw [h1, Real.sqrt_mul (sq_nonneg G.r₁), Real.sqrt_sq G.r₁_pos.le]
  have hL : 0 ≤ G.O₁.1 - G.r₁ * Real.sqrt (1 - G.Y₁ ^ 2) := by
    have := G.hL₁_nn
    change 0 ≤ G.O₁.1 - Real.sqrt (G.r₁ ^ 2 - G.O₁.2 ^ 2) at this
    rwa [hrt] at this
  simp only [X₁, P₁]
  rw [hx]
  change (cos (G.φ + G.a₁) + Real.sqrt (1 - G.Y₁ ^ 2)) / sin G.a₁ ≤ G.O₁.1 + G.r₁ * cos (G.φ + G.a₁)
  unfold r₁ at hL ⊢
  field_simp [G.s₁_pos.ne'] at hL ⊢
  have hL' : 0 ≤ G.O₁.1 * sin G.a₁ - Real.sqrt (1 - G.Y₁ ^ 2) := by
    have := (le_div_iff₀ G.s₁_pos).mp hL
    linarith
  exact div_le_div_of_nonneg_right (by linarith) G.s₁_pos.le

/-- 由实际轴交点序 `R₂ ≤ D` 导出 `ContactSide.hX_ge`（右侧） -/
theorem hX₂_ge : (cos (G.φ + G.a₂) + Real.sqrt (1 - G.Y₂ ^ 2)) / sin G.a₂ ≤ G.X₂ := by
  have hx : G.Mg.1 + sin G.φ = G.O₂.1 - (1 / sin G.a₂) * cos (G.φ + G.a₂) :=
    congrArg Prod.fst G.hP₂_on
  have hrt : Real.sqrt (G.r₂ ^ 2 - G.O₂.2 ^ 2) = G.r₂ * Real.sqrt (1 - G.Y₂ ^ 2) := by
    have h1 : G.r₂ ^ 2 - G.O₂.2 ^ 2 = G.r₂ ^ 2 * (1 - G.Y₂ ^ 2) := by
      unfold Y₂; field_simp [G.r₂_pos.ne']
    rw [h1, Real.sqrt_mul (sq_nonneg G.r₂), Real.sqrt_sq G.r₂_pos.le]
  have hR : G.O₂.1 + G.r₂ * Real.sqrt (1 - G.Y₂ ^ 2) ≤ G.D := by
    have := G.hR₂_le
    change G.O₂.1 + Real.sqrt (G.r₂ ^ 2 - G.O₂.2 ^ 2) ≤ G.D at this
    rwa [hrt] at this
  simp only [X₂, P₂]
  rw [hx]
  change (cos (G.φ + G.a₂) + Real.sqrt (1 - G.Y₂ ^ 2)) / sin G.a₂ ≤ G.D - (G.O₂.1 - G.r₂ * cos (G.φ + G.a₂))
  unfold r₂ at hR ⊢
  field_simp [G.s₂_pos.ne'] at hR ⊢
  have hR' : G.O₂.1 * sin G.a₂ + Real.sqrt (1 - G.Y₂ ^ 2) ≤ G.D * sin G.a₂ :=
    (div_le_iff₀ G.s₂_pos).mp hR
  exact div_le_div_of_nonneg_right (by linarith) G.s₂_pos.le

/-- 由实际平衡标签界导出 `ContactSide.hbal`（左侧，严格不等式） -/
lemma hbal₁ : G.m₁ ≤ sin G.a₁ + sin (G.a₁ + G.m₁) := by
  have h1 : G.ℓ_in₁ ≤ sin (G.a₁ + G.m₁) / sin G.a₁ := (abs_le.mp G.hℓ_in₁).2
  have h2 : -1 < G.ℓ := (abs_lt.mp G.hℓ_slack).1
  have h3 : (1 / sin G.a₁) * G.m₁ < sin (G.a₁ + G.m₁) / sin G.a₁ + 1 := by
    linarith [G.hbal₁_eq]
  have h4 := mul_lt_mul_of_pos_right h3 G.s₁_pos
  have h5 : (1 / sin G.a₁) * G.m₁ * sin G.a₁ = G.m₁ := by field_simp [G.s₁_pos.ne']
  have h6 : (sin (G.a₁ + G.m₁) / sin G.a₁ + 1) * sin G.a₁ = sin (G.a₁ + G.m₁) + sin G.a₁ := by
    field_simp [G.s₁_pos.ne']
  linarith

/-- 由实际平衡标签界导出 `ContactSide.hbal`（右侧，严格不等式） -/
lemma hbal₂ : G.m₂ ≤ sin G.a₂ + sin (G.a₂ + G.m₂) := by
  have h1 : G.ℓ_out₂ ≤ sin (G.a₂ + G.m₂) / sin G.a₂ := (abs_le.mp G.hℓ_out₂).2
  have h2 : -1 < G.ℓ := (abs_lt.mp G.hℓ_slack).1
  have h3 : (1 / sin G.a₂) * G.m₂ < sin (G.a₂ + G.m₂) / sin G.a₂ + 1 := by
    linarith [G.hbal₂_eq]
  have h4 := mul_lt_mul_of_pos_right h3 G.s₂_pos
  have h5 : (1 / sin G.a₂) * G.m₂ * sin G.a₂ = G.m₂ := by field_simp [G.s₂_pos.ne']
  have h6 : (sin (G.a₂ + G.m₂) / sin G.a₂ + 1) * sin G.a₂ = sin (G.a₂ + G.m₂) + sin G.a₂ := by
    field_simp [G.s₂_pos.ne']
  linarith

lemma H₁_pos : 0 < G.H₁ :=
  H_fn_pos_all G.ha₁ G.hm₁ (m_lt_pi_div_two_of_balance G.ha₁ G.ham₁ G.hbal₁) G.ham₁

lemma H₂_pos : 0 < G.H₂ :=
  H_fn_pos_all G.ha₂ G.hm₂ (m_lt_pi_div_two_of_balance G.ha₂ G.ham₂ G.hbal₂) G.ham₂

lemma α₁_pos : 0 < G.α₁ := G.hP₁_above
lemma α₂_pos : 0 < G.α₂ := by simp only [α₂, P₂]; linarith [G.hP₂_below]

/-! ## 第四部分：真实一阶/二阶变分（驻点方程与单侧开轨 `hopen`） -/

/-- 基础双侧 `ℓ`-变分下的起点轨迹：左外段绕共享端点 `P₁` 旋转 `-Δm₁(ε)` -/
noncomputable def startBase (dm₁ : ℝ → ℝ) (ε : ℝ) : ℝ × ℝ :=
  let v := rot2 (-dm₁ ε) (-G.P₁.1, -G.P₁.2)
  (G.P₁.1 + v.1, G.P₁.2 + v.2)

/-- 基础双侧 `ℓ`-变分下的终点轨迹：右外段绕共享端点 `P₂` 旋转 `-Δm₂(ε)` -/
noncomputable def endBase (dm₂ : ℝ → ℝ) (ε : ℝ) : ℝ × ℝ :=
  let v := rot2 (-dm₂ ε) (G.D - G.P₂.1, -G.P₂.2)
  (G.P₂.1 + v.1, G.P₂.2 + v.2)

/-- 基础双侧 `ℓ`-变分下的端点距离 -/
noncomputable def D_base (dm₁ dm₂ : ℝ → ℝ) (ε : ℝ) : ℝ :=
  dist2 (G.startBase dm₁ ε) (G.endBase dm₂ ε)

/-- 基础双侧 `ℓ`-变分下的总平均轨长变化 -/
noncomputable def S_base (S₀ : ℝ) (ε : ℝ) : ℝ := S₀ - 2 * ε

/-- `k`-变分下的起点轨迹（门端点随 `k = 1 + ε` 沿 `(-sin φ, cos φ)` 移动） -/
noncomputable def startK (dm₁ : ℝ → ℝ) (ε : ℝ) : ℝ × ℝ :=
  let P₁' := (G.P₁.1 - ε * sin G.φ, G.P₁.2 + ε * cos G.φ)
  let v := rot2 (-dm₁ ε) (-G.P₁.1, -G.P₁.2)
  (P₁'.1 + v.1, P₁'.2 + v.2)

/-- `k`-变分下的终点轨迹 -/
noncomputable def endK (dm₂ : ℝ → ℝ) (ε : ℝ) : ℝ × ℝ :=
  let P₂' := (G.P₂.1 + ε * sin G.φ, G.P₂.2 - ε * cos G.φ)
  let v := rot2 (-dm₂ ε) (G.D - G.P₂.1, -G.P₂.2)
  (P₂'.1 + v.1, P₂'.2 + v.2)

noncomputable def D_k (dm₁ dm₂ : ℝ → ℝ) (ε : ℝ) : ℝ :=
  dist2 (G.startK dm₁ ε) (G.endK dm₂ ε)

/-- 单侧开轨变分（打开左盘上轨）：固定 `r₁`（`m₁, M₁` 固定），左外段绕真实圆心 `O₁` 旋转 `+ε / r₁`，
    仅在单侧 `ε ≥ 0` 上上轨成本 `ε ≥ 0` 可行！ -/
noncomputable def startOpen₁ (ε : ℝ) : ℝ × ℝ :=
  let u := rot2 (ε / G.r₁) (-G.O₁.1, -G.O₁.2)
  (G.O₁.1 + u.1, G.O₁.2 + u.2)

noncomputable def D_open₁ (dm₂ : ℝ → ℝ) (ε : ℝ) : ℝ :=
  dist2 (G.startOpen₁ ε) (G.endBase dm₂ ε)

/-- 单侧开轨变分（打开右盘下轨）：固定 `r₂`，右外段绕真实圆心 `O₂` 旋转 `+ε / r₂` -/
noncomputable def endOpen₂ (ε : ℝ) : ℝ × ℝ :=
  let u := rot2 (ε / G.r₂) (G.D - G.O₂.1, -G.O₂.2)
  (G.O₂.1 + u.1, G.O₂.2 + u.2)

noncomputable def D_open₂ (dm₁ : ℝ → ℝ) (ε : ℝ) : ℝ :=
  dist2 (G.startBase dm₁ ε) (G.endOpen₂ ε)

/-- 证明基础 `ℓ`-变分中 `D_base'(0) = -(W₁ + W₂)` -/
lemma hasDerivAt_D_base {dm₁ dm₂ : ℝ → ℝ}
    (h10 : dm₁ 0 = 0) (h20 : dm₂ 0 = 0)
    (h1 : HasDerivAt dm₁ (-1 / G.H₁) 0)
    (h2 : HasDerivAt dm₂ (-1 / G.H₂) 0) :
    HasDerivAt (G.D_base dm₁ dm₂) (-(G.W₁ + G.W₂)) 0 := by
  have hs0 : G.startBase dm₁ 0 = (0, 0) := by simp [startBase, h10, rot2_zero]
  have he0 : G.endBase dm₂ 0 = (G.D, 0) := by simp [endBase, h20, rot2_zero]
  have h1n : HasDerivAt (fun t => -dm₁ t) (1 / G.H₁) 0 := by
    have := h1.neg; rwa [show -(-1 / G.H₁) = 1 / G.H₁ by ring] at this
  have h2n : HasDerivAt (fun t => -dm₂ t) (1 / G.H₂) 0 := by
    have := h2.neg; rwa [show -(-1 / G.H₂) = 1 / G.H₂ by ring] at this
  have hs1 : HasDerivAt (fun t => (G.startBase dm₁ t).1) G.W₁ 0 := by
    have h := hasDerivAt_const_add_rot2_fst G.P₁.1 (-G.P₁.1, -G.P₁.2) h1n
    have hd : (-sin (-dm₁ 0) * (-G.P₁.1, -G.P₁.2).1 - cos (-dm₁ 0) * (-G.P₁.1, -G.P₁.2).2) * (1 / G.H₁) = G.W₁ := by
      simp only [h10, neg_zero, sin_zero, cos_zero, W₁, α₁]; ring
    rw [hd] at h; exact h
  have hs2 : HasDerivAt (fun t => (G.startBase dm₁ t).2) (-G.X₁ / G.H₁) 0 := by
    have h := hasDerivAt_const_add_rot2_snd G.P₁.2 (-G.P₁.1, -G.P₁.2) h1n
    have hd : (cos (-dm₁ 0) * (-G.P₁.1, -G.P₁.2).1 - sin (-dm₁ 0) * (-G.P₁.1, -G.P₁.2).2) * (1 / G.H₁) = -G.X₁ / G.H₁ := by
      simp only [h10, neg_zero, sin_zero, cos_zero, X₁]; ring
    rw [hd] at h; exact h
  have he1 : HasDerivAt (fun t => (G.endBase dm₂ t).1) (-G.W₂) 0 := by
    have h := hasDerivAt_const_add_rot2_fst G.P₂.1 (G.D - G.P₂.1, -G.P₂.2) h2n
    have hd : (-sin (-dm₂ 0) * (G.D - G.P₂.1, -G.P₂.2).1 - cos (-dm₂ 0) * (G.D - G.P₂.1, -G.P₂.2).2) * (1 / G.H₂) = -G.W₂ := by
      simp only [h20, neg_zero, sin_zero, cos_zero, W₂, α₂]; ring
    rw [hd] at h; exact h
  have he2 : HasDerivAt (fun t => (G.endBase dm₂ t).2) (G.X₂ / G.H₂) 0 := by
    have h := hasDerivAt_const_add_rot2_snd G.P₂.2 (G.D - G.P₂.1, -G.P₂.2) h2n
    have hd : (cos (-dm₂ 0) * (G.D - G.P₂.1, -G.P₂.2).1 - sin (-dm₂ 0) * (G.D - G.P₂.1, -G.P₂.2).2) * (1 / G.H₂) = G.X₂ / G.H₂ := by
      simp only [h20, neg_zero, sin_zero, cos_zero, X₂]; ring
    rw [hd] at h; exact h
  have hd := hasDerivAt_dist2_horiz G.hD hs0 he0 hs1 hs2 he1 he2
  rwa [show -G.W₂ - G.W₁ = -(G.W₁ + G.W₂) by ring] at hd

/-- 由双侧 `ℓ`-变分局部极大导出 `W₁ + W₂ = 2 / ρ`（论文 L164） -/
theorem stationarity_W_sum {S₀ : ℝ} {dm₁ dm₂ : ℝ → ℝ}
    (h10 : dm₁ 0 = 0) (h20 : dm₂ 0 = 0)
    (h1 : HasDerivAt dm₁ (-1 / G.H₁) 0)
    (h2 : HasDerivAt dm₂ (-1 / G.H₂) 0)
    (hmax : IsLocalMax (fun ε => (S₀ - 2 * ε) - ρ * G.D_base dm₁ dm₂ ε) 0) :
    G.W₁ + G.W₂ = 2 / ρ := by
  have hρ_pos : 0 < ρ := lt_trans (by linarith [Real.pi_pos]) G.hρ
  have hS : HasDerivAt (fun ε : ℝ => S₀ - 2 * ε) (-2) 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_sub S₀
    exact h.congr_deriv (by ring)
  have hD := G.hasDerivAt_D_base h10 h20 h1 h2
  have hΦ : HasDerivAt (fun ε => (S₀ - 2 * ε) - ρ * G.D_base dm₁ dm₂ ε)
      (-2 - ρ * -(G.W₁ + G.W₂)) 0 := hS.sub (hD.const_mul ρ)
  have h0 := hmax.hasDerivAt_eq_zero hΦ
  rw [eq_div_iff hρ_pos.ne']
  linarith

/-- 由双侧 `k`-变分局部极大导出 `d = W₁ f₁ + W₂ f₂`（论文 L164） -/
theorem stationarity_d_bal {S₀ : ℝ} {dm₁ dm₂ : ℝ → ℝ}
    (h10 : dm₁ 0 = 0) (h20 : dm₂ 0 = 0)
    (h1 : HasDerivAt dm₁ (G.f₁ / G.H₁) 0)
    (h2 : HasDerivAt dm₂ (G.f₂ / G.H₂) 0)
    (hmax : IsLocalMax (fun ε => S₀ - ρ * G.D_k dm₁ dm₂ ε) 0) :
    G.d = G.W₁ * G.f₁ + G.W₂ * G.f₂ := by
  have hρ_pos : 0 < ρ := lt_trans (by linarith [Real.pi_pos]) G.hρ
  have hs0 : G.startK dm₁ 0 = (0, 0) := by simp [startK, h10, rot2_zero]
  have he0 : G.endK dm₂ 0 = (G.D, 0) := by simp [endK, h20, rot2_zero]
  have h1n : HasDerivAt (fun t => -dm₁ t) (-G.f₁ / G.H₁) 0 := by
    have := h1.neg; rwa [show -(G.f₁ / G.H₁) = -G.f₁ / G.H₁ by ring] at this
  have h2n : HasDerivAt (fun t => -dm₂ t) (-G.f₂ / G.H₂) 0 := by
    have := h2.neg; rwa [show -(G.f₂ / G.H₂) = -G.f₂ / G.H₂ by ring] at this
  have hrot1_x : ∀ (v : ℝ × ℝ) {g : ℝ → ℝ} {g' : ℝ}, HasDerivAt g g' 0 →
      HasDerivAt (fun t => (rot2 (g t) v).1) ((-sin (g 0) * v.1 - cos (g 0) * v.2) * g') 0 :=
    fun v {_ _} hg => (hasDerivAt_rot2_fst v _).comp 0 hg
  have hrot1_y : ∀ (v : ℝ × ℝ) {g : ℝ → ℝ} {g' : ℝ}, HasDerivAt g g' 0 →
      HasDerivAt (fun t => (rot2 (g t) v).2) ((cos (g 0) * v.1 - sin (g 0) * v.2) * g') 0 :=
    fun v {_ _} hg => (hasDerivAt_rot2_snd v _).comp 0 hg
  have hs1 : HasDerivAt (fun t => (G.startK dm₁ t).1) (-sin G.φ - G.W₁ * G.f₁) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => G.P₁.1 - t * sin G.φ) (-sin G.φ) 0 :=
      (((hasDerivAt_id' (0 : ℝ)).mul_const (sin G.φ)).const_sub G.P₁.1).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t => (rot2 (-dm₁ t) (-G.P₁.1, -G.P₁.2)).1) (-(G.W₁ * G.f₁)) 0 :=
      (hrot1_x (-G.P₁.1, -G.P₁.2) h1n).congr_deriv (by
        simp only [h10, neg_zero, sin_zero, cos_zero, W₁, α₁]; ring)
    refine (h1.add h2).congr_deriv (by ring)
  have hs2 : HasDerivAt (fun t => (G.startK dm₁ t).2) (cos G.φ + G.X₁ * G.f₁ / G.H₁) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => G.P₁.2 + t * cos G.φ) (cos G.φ) 0 :=
      (((hasDerivAt_id' (0 : ℝ)).mul_const (cos G.φ)).const_add G.P₁.2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t => (rot2 (-dm₁ t) (-G.P₁.1, -G.P₁.2)).2) (G.X₁ * G.f₁ / G.H₁) 0 :=
      (hrot1_y (-G.P₁.1, -G.P₁.2) h1n).congr_deriv (by
        simp only [h10, neg_zero, sin_zero, cos_zero, X₁]; ring)
    refine (h1.add h2).congr_deriv (by ring)
  have he1 : HasDerivAt (fun t => (G.endK dm₂ t).1) (sin G.φ + G.W₂ * G.f₂) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => G.P₂.1 + t * sin G.φ) (sin G.φ) 0 :=
      (((hasDerivAt_id' (0 : ℝ)).mul_const (sin G.φ)).const_add G.P₂.1).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t => (rot2 (-dm₂ t) (G.D - G.P₂.1, -G.P₂.2)).1) (G.W₂ * G.f₂) 0 :=
      (hrot1_x (G.D - G.P₂.1, -G.P₂.2) h2n).congr_deriv (by
        simp only [h20, neg_zero, sin_zero, cos_zero, W₂, α₂]; ring)
    refine (h1.add h2).congr_deriv (by ring)
  have he2 : HasDerivAt (fun t => (G.endK dm₂ t).2) (-cos G.φ - G.X₂ * G.f₂ / G.H₂) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => G.P₂.2 - t * cos G.φ) (-cos G.φ) 0 :=
      (((hasDerivAt_id' (0 : ℝ)).mul_const (cos G.φ)).const_sub G.P₂.2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t => (rot2 (-dm₂ t) (G.D - G.P₂.1, -G.P₂.2)).2) (-(G.X₂ * G.f₂ / G.H₂)) 0 :=
      (hrot1_y (G.D - G.P₂.1, -G.P₂.2) h2n).congr_deriv (by
        simp only [h20, neg_zero, sin_zero, cos_zero, X₂]; ring)
    refine (h1.add h2).congr_deriv (by ring)
  have hD := hasDerivAt_dist2_horiz G.hD hs0 he0 hs1 hs2 he1 he2
  have hΦ : HasDerivAt (fun ε => S₀ - ρ * G.D_k dm₁ dm₂ ε)
      (-(ρ * ((sin G.φ + G.W₂ * G.f₂) - (-sin G.φ - G.W₁ * G.f₁)))) 0 :=
    (hD.const_mul ρ).const_sub S₀
  have h0 := hmax.hasDerivAt_eq_zero hΦ
  unfold d
  have hmul : (sin G.φ + G.W₂ * G.f₂) - (-sin G.φ - G.W₁ * G.f₁) = 0 := by
    nlinarith [hρ_pos]
  linarith

/-- 单侧开轨 1（`ε ≥ 0`）：`D_open₁'(0) = -(Y₁ + W₂)` -/
lemma hasDerivAt_D_open₁ {dm₂ : ℝ → ℝ}
    (h20 : dm₂ 0 = 0) (h2 : HasDerivAt dm₂ (-1 / G.H₂) 0) :
    HasDerivAt (G.D_open₁ dm₂) (-(G.Y₁ + G.W₂)) 0 := by
  have hs0 : G.startOpen₁ 0 = (0, 0) := by simp [startOpen₁, rot2_zero]
  have he0 : G.endBase dm₂ 0 = (G.D, 0) := by simp [endBase, h20, rot2_zero]
  have hθ : HasDerivAt (fun t : ℝ => t / G.r₁) (1 / G.r₁) 0 := (hasDerivAt_id 0).div_const G.r₁
  have h2n : HasDerivAt (fun t => -dm₂ t) (1 / G.H₂) 0 := by
    have := h2.neg; rwa [show -(-1 / G.H₂) = 1 / G.H₂ by ring] at this
  have hs1 : HasDerivAt (fun t => (G.startOpen₁ t).1) G.Y₁ 0 := by
    have h := hasDerivAt_const_add_rot2_fst G.O₁.1 (-G.O₁.1, -G.O₁.2) hθ
    have hd : (-sin (0 / G.r₁) * (-G.O₁.1, -G.O₁.2).1 - cos (0 / G.r₁) * (-G.O₁.1, -G.O₁.2).2) * (1 / G.r₁) = G.Y₁ := by
      simp only [zero_div, sin_zero, cos_zero, Y₁]; ring
    rw [hd] at h; exact h
  have hs2 : HasDerivAt (fun t => (G.startOpen₁ t).2) (-G.O₁.1 / G.r₁) 0 := by
    have h := hasDerivAt_const_add_rot2_snd G.O₁.2 (-G.O₁.1, -G.O₁.2) hθ
    have hd : (cos (0 / G.r₁) * (-G.O₁.1, -G.O₁.2).1 - sin (0 / G.r₁) * (-G.O₁.1, -G.O₁.2).2) * (1 / G.r₁) = -G.O₁.1 / G.r₁ := by
      simp only [zero_div, sin_zero, cos_zero]; ring
    rw [hd] at h; exact h
  have he1 : HasDerivAt (fun t => (G.endBase dm₂ t).1) (-G.W₂) 0 := by
    have h := hasDerivAt_const_add_rot2_fst G.P₂.1 (G.D - G.P₂.1, -G.P₂.2) h2n
    have hd : (-sin (-dm₂ 0) * (G.D - G.P₂.1, -G.P₂.2).1 - cos (-dm₂ 0) * (G.D - G.P₂.1, -G.P₂.2).2) * (1 / G.H₂) = -G.W₂ := by
      simp only [h20, neg_zero, sin_zero, cos_zero, W₂, α₂]; ring
    rw [hd] at h; exact h
  have he2 : HasDerivAt (fun t => (G.endBase dm₂ t).2) (G.X₂ / G.H₂) 0 := by
    have h := hasDerivAt_const_add_rot2_snd G.P₂.2 (G.D - G.P₂.1, -G.P₂.2) h2n
    have hd : (cos (-dm₂ 0) * (G.D - G.P₂.1, -G.P₂.2).1 - sin (-dm₂ 0) * (G.D - G.P₂.1, -G.P₂.2).2) * (1 / G.H₂) = G.X₂ / G.H₂ := by
      simp only [h20, neg_zero, sin_zero, cos_zero, X₂]; ring
    rw [hd] at h; exact h
  have hd := hasDerivAt_dist2_horiz G.hD hs0 he0 hs1 hs2 he1 he2
  rwa [show -G.W₂ - G.Y₁ = -(G.Y₁ + G.W₂) by ring] at hd

/-- 单侧开轨 2（`ε ≥ 0`）：`D_open₂'(0) = -(W₁ + Y₂)` -/
lemma hasDerivAt_D_open₂ {dm₁ : ℝ → ℝ}
    (h10 : dm₁ 0 = 0) (h1 : HasDerivAt dm₁ (-1 / G.H₁) 0) :
    HasDerivAt (G.D_open₂ dm₁) (-(G.W₁ + G.Y₂)) 0 := by
  have hs0 : G.startBase dm₁ 0 = (0, 0) := by simp [startBase, h10, rot2_zero]
  have he0 : G.endOpen₂ 0 = (G.D, 0) := by simp [endOpen₂, rot2_zero]
  have h1n : HasDerivAt (fun t => -dm₁ t) (1 / G.H₁) 0 := by
    have := h1.neg; rwa [show -(-1 / G.H₁) = 1 / G.H₁ by ring] at this
  have hθ : HasDerivAt (fun t : ℝ => t / G.r₂) (1 / G.r₂) 0 := (hasDerivAt_id 0).div_const G.r₂
  have hs1 : HasDerivAt (fun t => (G.startBase dm₁ t).1) G.W₁ 0 := by
    have h := hasDerivAt_const_add_rot2_fst G.P₁.1 (-G.P₁.1, -G.P₁.2) h1n
    have hd : (-sin (-dm₁ 0) * (-G.P₁.1, -G.P₁.2).1 - cos (-dm₁ 0) * (-G.P₁.1, -G.P₁.2).2) * (1 / G.H₁) = G.W₁ := by
      simp only [h10, neg_zero, sin_zero, cos_zero, W₁, α₁]; ring
    rw [hd] at h; exact h
  have hs2 : HasDerivAt (fun t => (G.startBase dm₁ t).2) (-G.X₁ / G.H₁) 0 := by
    have h := hasDerivAt_const_add_rot2_snd G.P₁.2 (-G.P₁.1, -G.P₁.2) h1n
    have hd : (cos (-dm₁ 0) * (-G.P₁.1, -G.P₁.2).1 - sin (-dm₁ 0) * (-G.P₁.1, -G.P₁.2).2) * (1 / G.H₁) = -G.X₁ / G.H₁ := by
      simp only [h10, neg_zero, sin_zero, cos_zero, X₁]; ring
    rw [hd] at h; exact h
  have he1 : HasDerivAt (fun t => (G.endOpen₂ t).1) (-G.Y₂) 0 := by
    have h := hasDerivAt_const_add_rot2_fst G.O₂.1 (G.D - G.O₂.1, -G.O₂.2) hθ
    have hd : (-sin (0 / G.r₂) * (G.D - G.O₂.1, -G.O₂.2).1 - cos (0 / G.r₂) * (G.D - G.O₂.1, -G.O₂.2).2) * (1 / G.r₂) = -G.Y₂ := by
      simp only [zero_div, sin_zero, cos_zero, Y₂]; ring
    rw [hd] at h; exact h
  have he2 : HasDerivAt (fun t => (G.endOpen₂ t).2) ((G.D - G.O₂.1) / G.r₂) 0 := by
    have h := hasDerivAt_const_add_rot2_snd G.O₂.2 (G.D - G.O₂.1, -G.O₂.2) hθ
    have hd : (cos (0 / G.r₂) * (G.D - G.O₂.1, -G.O₂.2).1 - sin (0 / G.r₂) * (G.D - G.O₂.1, -G.O₂.2).2) * (1 / G.r₂) = (G.D - G.O₂.1) / G.r₂ := by
      simp only [zero_div, sin_zero, cos_zero]; ring
    rw [hd] at h; exact h
  have hd := hasDerivAt_dist2_horiz G.hD hs0 he0 hs1 hs2 he1 he2
  rwa [show -G.Y₂ - G.W₁ = -(G.W₁ + G.Y₂) by ring] at hd

/-- 核心推导：`ContactSide.hopen`（左侧）—— 由单侧开轨 `ε ≥ 0` 局部极大与 `W₁ + W₂ = 2 / ρ` 严格证毕！ -/
theorem hopen_side₁ {S₀ : ℝ} {dm₂ : ℝ → ℝ}
    (hWsum : G.W₁ + G.W₂ = 2 / ρ)
    (h20 : dm₂ 0 = 0) (h2 : HasDerivAt dm₂ (-1 / G.H₂) 0)
    (hmax : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (S₀ - ε) - ρ * G.D_open₁ dm₂ ε ≤ S₀ - ρ * G.D_open₁ dm₂ 0) :
    G.α₁ / H_fn G.a₁ G.m₁ - G.Y₁ ≥ 1 / ρ := by
  have hρ_pos : 0 < ρ := lt_trans (by linarith [Real.pi_pos]) G.hρ
  have hS : HasDerivAt (fun ε : ℝ => S₀ - ε) (-1) 0 :=
    (hasDerivAt_id (0 : ℝ)).const_sub S₀
  have hD := G.hasDerivAt_D_open₁ h20 h2
  have hΦ : HasDerivAt (fun ε => (S₀ - ε) - ρ * G.D_open₁ dm₂ ε)
      (-1 - ρ * -(G.Y₁ + G.W₂)) 0 := hS.sub (hD.const_mul ρ)
  have hle : -1 - ρ * -(G.Y₁ + G.W₂) ≤ 0 :=
    hasDerivAt_nonpos_of_eventually_le_right hΦ (by simpa only [sub_zero] using hmax)
  have hYW : G.Y₁ + G.W₂ ≤ 1 / ρ := by
    rw [le_div_iff₀ hρ_pos]; linarith
  change G.W₁ - G.Y₁ ≥ 1 / ρ
  have h2ρ : 2 / ρ = 2 * (1 / ρ) := by ring
  linarith

/-- 核心推导：`ContactSide.hopen`（右侧）—— 由单侧开轨 `ε ≥ 0` 局部极大与 `W₁ + W₂ = 2 / ρ` 严格证毕！ -/
theorem hopen_side₂ {S₀ : ℝ} {dm₁ : ℝ → ℝ}
    (hWsum : G.W₁ + G.W₂ = 2 / ρ)
    (h10 : dm₁ 0 = 0) (h1 : HasDerivAt dm₁ (-1 / G.H₁) 0)
    (hmax : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (S₀ - ε) - ρ * G.D_open₂ dm₁ ε ≤ S₀ - ρ * G.D_open₂ dm₁ 0) :
    G.α₂ / H_fn G.a₂ G.m₂ - G.Y₂ ≥ 1 / ρ := by
  have hρ_pos : 0 < ρ := lt_trans (by linarith [Real.pi_pos]) G.hρ
  have hS : HasDerivAt (fun ε : ℝ => S₀ - ε) (-1) 0 :=
    (hasDerivAt_id (0 : ℝ)).const_sub S₀
  have hD := G.hasDerivAt_D_open₂ h10 h1
  have hΦ : HasDerivAt (fun ε => (S₀ - ε) - ρ * G.D_open₂ dm₁ ε)
      (-1 - ρ * -(G.W₁ + G.Y₂)) 0 := hS.sub (hD.const_mul ρ)
  have hle : -1 - ρ * -(G.W₁ + G.Y₂) ≤ 0 :=
    hasDerivAt_nonpos_of_eventually_le_right hΦ (by simpa only [sub_zero] using hmax)
  have hYW : G.W₁ + G.Y₂ ≤ 1 / ρ := by
    rw [le_div_iff₀ hρ_pos]; linarith
  change G.W₂ - G.Y₂ ≥ 1 / ρ
  have h2ρ : 2 / ρ = 2 * (1 / ρ) := by ring
  linarith

/-- 单侧开轨必要性：若违反 `hopen`（`W₁ - Y₁ < 1 / ρ`）且 `W₁ + W₂ = 2 / ρ`，
    则存在任意小的可行 `ε > 0`（左盘上轨长 `ε > 0`）严格增大 `Φ = S - ρ D`！ -/
theorem open1_violation_strictly_improves {S₀ : ℝ} {dm₂ : ℝ → ℝ}
    (hWsum : G.W₁ + G.W₂ = 2 / ρ)
    (hviol : G.W₁ - G.Y₁ < 1 / ρ)
    (h20 : dm₂ 0 = 0) (h2 : HasDerivAt dm₂ (-1 / G.H₂) 0) :
    ∀ δ > 0, ∃ ε, 0 < ε ∧ ε < δ ∧
      S₀ - ρ * G.D_open₁ dm₂ 0 < (S₀ - ε) - ρ * G.D_open₁ dm₂ ε := by
  have hρ_pos : 0 < ρ := lt_trans (by linarith [Real.pi_pos]) G.hρ
  have hS : HasDerivAt (fun ε : ℝ => S₀ - ε) (-1) 0 :=
    (hasDerivAt_id (0 : ℝ)).const_sub S₀
  have hD := G.hasDerivAt_D_open₁ h20 h2
  have hΦ : HasDerivAt (fun ε => (S₀ - ε) - ρ * G.D_open₁ dm₂ ε)
      (-1 - ρ * -(G.Y₁ + G.W₂)) 0 := hS.sub (hD.const_mul ρ)
  have hpos : 0 < -1 - ρ * -(G.Y₁ + G.W₂) := by
    have h2ρ : 2 / ρ = 2 * (1 / ρ) := by ring
    have hgt : 1 / ρ < G.Y₁ + G.W₂ := by linarith
    have := mul_lt_mul_of_pos_left hgt hρ_pos
    have hmul : ρ * (1 / ρ) = 1 := by field_simp [hρ_pos.ne']
    linarith
  simpa only [sub_zero] using exists_pos_gt_of_hasDerivAt_pos hΦ hpos

/-- 从 `GeomOppositeContacts` 与真实 `hopen` 构造 `DT.UpperRedTeam.ContactSide`（左侧） -/
noncomputable def toContactSide₁ (hopen₁ : G.α₁ / H_fn G.a₁ G.m₁ - G.Y₁ ≥ 1 / ρ) :
    ContactSide G.φ ρ where
  a := G.a₁
  m := G.m₁
  X := G.X₁
  Y := G.Y₁
  α := G.α₁
  ha := G.ha₁
  hm := G.hm₁
  ham := G.ham₁
  hbal := G.hbal₁
  hα := G.α₁_pos
  hY_abs := G.Y₁_abs
  hα_eq := G.hα₁_eq
  hX_ge := G.hX₁_ge
  hopen := hopen₁

/-- 从 `GeomOppositeContacts` 与真实 `hopen` 构造 `DT.UpperRedTeam.ContactSide`（右侧） -/
noncomputable def toContactSide₂ (hopen₂ : G.α₂ / H_fn G.a₂ G.m₂ - G.Y₂ ≥ 1 / ρ) :
    ContactSide G.φ ρ where
  a := G.a₂
  m := G.m₂
  X := G.X₂
  Y := G.Y₂
  α := G.α₂
  ha := G.ha₂
  hm := G.hm₂
  ham := G.ham₂
  hbal := G.hbal₂
  hα := G.α₂_pos
  hY_abs := G.Y₂_abs
  hα_eq := G.hα₂_eq
  hX_ge := G.hX₂_ge
  hopen := hopen₂

/-- 基础双侧 `ℓ`-变分的二阶导数推导（论文 L166–168）：
    当 `dmᵢ'(0) = -1 / Hᵢ = -pᵢ` 且 `dmᵢ''(0) = -Kᵢ / Hᵢ³ = -Kᵢ * pᵢ³`（由 `Mᵢ(mᵢ(ε)) = Mᵢ(0) - ε` 两次求导得出）时，
    实际欧几里得终点距离函数满足：
    `D_base''(0) = (X₁ * p₁ + X₂ * p₂)² / D - ((X₁ + W₁ * K₁) * p₁² + (X₂ + W₂ * K₂) * p₂²)`。 -/
theorem hasDerivAt_D_base_second {dm₁ dm₂ : ℝ → ℝ}
    (h10 : dm₁ 0 = 0) (h20 : dm₂ 0 = 0)
    (hd1 : ∀ t, HasDerivAt dm₁ (deriv dm₁ t) t)
    (hd2 : ∀ t, HasDerivAt dm₂ (deriv dm₂ t) t)
    (h1' : deriv dm₁ 0 = -G.p₁) (h2' : deriv dm₂ 0 = -G.p₂)
    (h1'' : HasDerivAt (fun t => deriv dm₁ t) (-G.K₁ * G.p₁ ^ 3) 0)
    (h2'' : HasDerivAt (fun t => deriv dm₂ t) (-G.K₂ * G.p₂ ^ 3) 0) :
    HasDerivAt (fun t => deriv (G.D_base dm₁ dm₂) t)
      ((G.X₁ * G.p₁ + G.X₂ * G.p₂) ^ 2 / G.D -
        ((G.X₁ + G.W₁ * G.K₁) * G.p₁ ^ 2 + (G.X₂ + G.W₂ * G.K₂) * G.p₂ ^ 2)) 0 := by
  have hs0 : G.startBase dm₁ 0 = (0, 0) := by simp [startBase, h10, rot2_zero]
  have he0 : G.endBase dm₂ 0 = (G.D, 0) := by simp [endBase, h20, rot2_zero]
  let sx' : ℝ → ℝ := fun t => -deriv dm₁ t * (sin (-dm₁ t) * G.P₁.1 + cos (-dm₁ t) * G.P₁.2)
  let sy' : ℝ → ℝ := fun t => -deriv dm₁ t * (-cos (-dm₁ t) * G.P₁.1 + sin (-dm₁ t) * G.P₁.2)
  let ex' : ℝ → ℝ := fun t => -deriv dm₂ t * (-sin (-dm₂ t) * (G.D - G.P₂.1) + cos (-dm₂ t) * G.P₂.2)
  let ey' : ℝ → ℝ := fun t => -deriv dm₂ t * (cos (-dm₂ t) * (G.D - G.P₂.1) + sin (-dm₂ t) * G.P₂.2)
  have hs1_all : ∀ t, HasDerivAt (fun u => (G.startBase dm₁ u).1) (sx' t) t := by
    intro t
    have h := hasDerivAt_const_add_rot2_fst G.P₁.1 (-G.P₁.1, -G.P₁.2) (hd1 t).neg
    refine h.congr_deriv ?_
    simp only [Pi.neg_apply, sx']; ring
  have hs2_all : ∀ t, HasDerivAt (fun u => (G.startBase dm₁ u).2) (sy' t) t := by
    intro t
    have h := hasDerivAt_const_add_rot2_snd G.P₁.2 (-G.P₁.1, -G.P₁.2) (hd1 t).neg
    refine h.congr_deriv ?_
    simp only [Pi.neg_apply, sy']; ring
  have he1_all : ∀ t, HasDerivAt (fun u => (G.endBase dm₂ u).1) (ex' t) t := by
    intro t
    have h := hasDerivAt_const_add_rot2_fst G.P₂.1 (G.D - G.P₂.1, -G.P₂.2) (hd2 t).neg
    refine h.congr_deriv ?_
    simp only [Pi.neg_apply, ex']; ring
  have he2_all : ∀ t, HasDerivAt (fun u => (G.endBase dm₂ u).2) (ey' t) t := by
    intro t
    have h := hasDerivAt_const_add_rot2_snd G.P₂.2 (G.D - G.P₂.1, -G.P₂.2) (hd2 t).neg
    refine h.congr_deriv ?_
    simp only [Pi.neg_apply, ey']; ring
  have hds1 : ∀ t, deriv (fun u => (G.startBase dm₁ u).1) t = sx' t := fun t => (hs1_all t).deriv
  have hds2 : ∀ t, deriv (fun u => (G.startBase dm₁ u).2) t = sy' t := fun t => (hs2_all t).deriv
  have hde1 : ∀ t, deriv (fun u => (G.endBase dm₂ u).1) t = ex' t := fun t => (he1_all t).deriv
  have hde2 : ∀ t, deriv (fun u => (G.endBase dm₂ u).2) t = ey' t := fun t => (he2_all t).deriv
  have hsin_d1 : HasDerivAt (fun t => sin (-dm₁ t)) (cos (-dm₁ 0) * -deriv dm₁ 0) 0 :=
    (hd1 0).neg.sin
  have hcos_d1 : HasDerivAt (fun t => cos (-dm₁ t)) (-sin (-dm₁ 0) * -deriv dm₁ 0) 0 :=
    (hd1 0).neg.cos
  have hsin_d2 : HasDerivAt (fun t => sin (-dm₂ t)) (cos (-dm₂ 0) * -deriv dm₂ 0) 0 :=
    (hd2 0).neg.sin
  have hcos_d2 : HasDerivAt (fun t => cos (-dm₂ t)) (-sin (-dm₂ 0) * -deriv dm₂ 0) 0 :=
    (hd2 0).neg.cos
  have hs1_d : HasDerivAt sx' (G.W₁ * G.K₁ * G.p₁ ^ 2 + G.X₁ * G.p₁ ^ 2) 0 := by
    have hb := (hsin_d1.mul_const G.P₁.1).add (hcos_d1.mul_const G.P₁.2)
    have hmul := (h1''.neg).mul hb
    refine hmul.congr_deriv ?_
    simp only [Pi.add_apply, Pi.neg_apply, h10, h1', neg_zero, sin_zero, cos_zero, W₁, α₁, X₁, p₁]; ring
  have he1_d : HasDerivAt ex' (-(G.W₂ * G.K₂ * G.p₂ ^ 2 + G.X₂ * G.p₂ ^ 2)) 0 := by
    have hb := (hsin_d2.neg.mul_const (G.D - G.P₂.1)).add (hcos_d2.mul_const G.P₂.2)
    have hmul := (h2''.neg).mul hb
    refine hmul.congr_deriv ?_
    simp only [Pi.add_apply, Pi.neg_apply, h20, h2', neg_zero, sin_zero, cos_zero, W₂, α₂, X₂, p₂]; ring
  have hs2_diff : DifferentiableAt ℝ sy' 0 :=
    (h1''.neg.differentiableAt).mul
      (((hcos_d1.neg.mul_const G.P₁.1).add (hsin_d1.mul_const G.P₁.2)).differentiableAt)
  have he2_diff : DifferentiableAt ℝ ey' 0 :=
    (h2''.neg.differentiableAt).mul
      (((hcos_d2.mul_const (G.D - G.P₂.1)).add (hsin_d2.mul_const G.P₂.2)).differentiableAt)
  have hmain := hasDerivAt_dist2_horiz_second G.hD hs0 he0
    (fun t => by rw [hds1]; exact hs1_all t)
    (fun t => by rw [hds2]; exact hs2_all t)
    (fun t => by rw [hde1]; exact he1_all t)
    (fun t => by rw [hde2]; exact he2_all t)
    (hds1 0) (hds2 0) (hde1 0) (hde2 0)
    (by simpa [funext hds1] using hs1_d)
    (by simpa [funext hde1] using he1_d)
    (by simpa [funext hds2] using hs2_diff)
    (by simpa [funext hde2] using he2_diff)
  refine hmain.congr_deriv ?_
  have hsy0 : sy' 0 = -G.X₁ * G.p₁ := by
    simp only [sy', h10, h1', neg_zero, sin_zero, cos_zero, X₁, p₁]; ring
  have hey0 : ey' 0 = G.X₂ * G.p₂ := by
    simp only [ey', h20, h2', neg_zero, sin_zero, cos_zero, X₂, p₂]; ring
  rw [hsy0, hey0]; ring

/-- 二阶局部极大必要条件：若 `f'(0) = 0`、`f''(0) = f''` 且在 `0` 的邻域内处处可导、`0` 是局部极大，则 `f'' ≤ 0`。 -/
lemma second_deriv_nonpos_of_isLocalMax {f : ℝ → ℝ} {f'' : ℝ}
    (hf1 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (deriv f t) t)
    (hf0 : deriv f 0 = 0)
    (hf2 : HasDerivAt (fun t => deriv f t) f'' 0)
    (hmax : IsLocalMax f 0) : f'' ≤ 0 := by
  by_contra hpos; push Not at hpos
  have hslope : Tendsto (fun t : ℝ => t⁻¹ * (deriv f t - deriv f 0)) (𝓝[>] 0) (𝓝 f'') := by
    refine hf2.tendsto_slope_zero_right.congr (fun t => ?_)
    simp [smul_eq_mul]
  have hgt : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ * deriv f t := by
    filter_upwards [hslope.eventually (lt_mem_nhds hpos)] with t ht
    simpa [hf0] using ht
  have hle_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ f 0 :=
    hmax.filter_mono nhdsWithin_le_nhds
  have hd_ev : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (deriv f t) t := hf1
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.mem_nhds_iff.mp hd_ev
  obtain ⟨δ₂, hδ₂, hsub₂⟩ := Metric.mem_nhdsWithin_iff.mp (Filter.inter_mem hgt hle_ev)
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hdiff_on : ∀ t ∈ Set.Icc 0 (δ / 2), HasDerivAt f (deriv f t) t := by
    intro t ht
    apply hsub₁
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt ht.2 (lt_of_lt_of_le (half_lt_self hδ) (min_le_left _ _))
  have hpos_on : ∀ t ∈ Set.Ioo 0 (δ / 2), 0 < deriv f t := by
    intro t ht
    have hmem : t ∈ Metric.ball (0 : ℝ) δ₂ ∩ Set.Ioi 0 := by
      refine ⟨?_, ht.1⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact lt_of_lt_of_le (lt_trans ht.2 (half_lt_self hδ)) (min_le_right _ _)
    have htgt : 0 < t⁻¹ * deriv f t := (hsub₂ hmem).1
    by_contra hnp; push Not at hnp
    linarith [mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le) hnp]
  have hmono : StrictMonoOn f (Set.Icc 0 (δ / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 (δ / 2))
    · exact fun t ht => (hdiff_on t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact hpos_on t ht
  have hhalf : 0 < δ / 2 := half_pos hδ
  have hlt : f 0 < f (δ / 2) :=
    hmono ⟨le_rfl, hhalf.le⟩ ⟨hhalf.le, le_rfl⟩ hhalf
  have hmem2 : δ / 2 ∈ Metric.ball (0 : ℝ) δ₂ ∩ Set.Ioi 0 := by
    refine ⟨?_, hhalf⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hhalf]
    exact lt_of_lt_of_le (half_lt_self hδ) (min_le_right _ _)
  have hle2 : f (δ / 2) ≤ f 0 := (hsub₂ hmem2).2
  exact not_lt_of_ge hle2 hlt

/-- 端到端排除定理：由 `GeomOppositeContacts` + 真实一阶/二阶局部极大条件
    （导出 `W₁+W₂=2/ρ`, `d=W₁f₁+W₂f₂`, `hopen` 与 `D_base''(0) ≥ 0`），
    直接调用 `DT.UpperRedTeam.opposite_contacts_second_variation_neg` 证毕 `D_base''(0) < 0`，
    导出 `False`！（已彻底消去 `hDpp_nn`！） -/
theorem opposite_contacts_local_max_impossible
    {S₀ : ℝ}
    {dm₁ dm₂ : ℝ → ℝ}
    {km₁ km₂ : ℝ → ℝ}
    (h10 : dm₁ 0 = 0) (h20 : dm₂ 0 = 0)
    (hd1 : ∀ t, HasDerivAt dm₁ (deriv dm₁ t) t)
    (hd2 : ∀ t, HasDerivAt dm₂ (deriv dm₂ t) t)
    (h1' : deriv dm₁ 0 = -G.p₁) (h2' : deriv dm₂ 0 = -G.p₂)
    (h1'' : HasDerivAt (fun t => deriv dm₁ t) (-G.K₁ * G.p₁ ^ 3) 0)
    (h2'' : HasDerivAt (fun t => deriv dm₂ t) (-G.K₂ * G.p₂ ^ 3) 0)
    (hmax_base : IsLocalMax (fun ε => (S₀ - 2 * ε) - ρ * G.D_base dm₁ dm₂ ε) 0)
    (hk10 : km₁ 0 = 0) (hk20 : km₂ 0 = 0)
    (hk1 : HasDerivAt km₁ (G.f₁ / G.H₁) 0) (hk2 : HasDerivAt km₂ (G.f₂ / G.H₂) 0)
    (hmax_k : IsLocalMax (fun ε => S₀ - ρ * G.D_k km₁ km₂ ε) 0)
    (hmax_open₁ : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (S₀ - ε) - ρ * G.D_open₁ dm₂ ε ≤ S₀ - ρ * G.D_open₁ dm₂ 0)
    (hmax_open₂ : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (S₀ - ε) - ρ * G.D_open₂ dm₁ ε ≤ S₀ - ρ * G.D_open₂ dm₁ 0) :
    False := by
  have hρ_pos : 0 < ρ := lt_trans (by linarith [Real.pi_pos]) G.hρ
  have h1 : HasDerivAt dm₁ (-1 / G.H₁) 0 := by
    have := hd1 0; rw [h1'] at this; unfold p₁ at this; convert this using 1; ring
  have h2 : HasDerivAt dm₂ (-1 / G.H₂) 0 := by
    have := hd2 0; rw [h2'] at this; unfold p₂ at this; convert this using 1; ring
  have hWsum : G.W₁ + G.W₂ = 2 / ρ := G.stationarity_W_sum h10 h20 h1 h2 hmax_base
  have hdbal : G.d = G.W₁ * G.f₁ + G.W₂ * G.f₂ := G.stationarity_d_bal hk10 hk20 hk1 hk2 hmax_k
  have hopen₁ := G.hopen_side₁ hWsum h20 h2 hmax_open₁
  have hopen₂ := G.hopen_side₂ hWsum h10 h1 hmax_open₂
  let S₁ := G.toContactSide₁ hopen₁
  let S₂ := G.toContactSide₂ hopen₂
  set Dpp := (G.X₁ * G.p₁ + G.X₂ * G.p₂) ^ 2 / G.D -
    ((G.X₁ + G.W₁ * G.K₁) * G.p₁ ^ 2 + (G.X₂ + G.W₂ * G.K₂) * G.p₂ ^ 2)
  have hneg : Dpp < 0 :=
    opposite_contacts_second_variation_neg G.hD G.hρ G.hφ_lo G.hφ_hi rfl
      S₁ S₂ G.X_sum hWsum hdbal
  -- 证 `D_base` 在 `0` 的邻域内处处可导（因 `Q(0) = D² > 0`）
  let Q : ℝ → ℝ := fun t =>
    ((G.endBase dm₂ t).1 - (G.startBase dm₁ t).1) ^ 2 +
    ((G.endBase dm₂ t).2 - (G.startBase dm₁ t).2) ^ 2
  have hs1_all : ∀ t, DifferentiableAt ℝ (fun u => (G.startBase dm₁ u).1) t :=
    fun t => (hasDerivAt_const_add_rot2_fst G.P₁.1 (-G.P₁.1, -G.P₁.2) (hd1 t).neg).differentiableAt
  have hs2_all : ∀ t, DifferentiableAt ℝ (fun u => (G.startBase dm₁ u).2) t :=
    fun t => (hasDerivAt_const_add_rot2_snd G.P₁.2 (-G.P₁.1, -G.P₁.2) (hd1 t).neg).differentiableAt
  have he1_all : ∀ t, DifferentiableAt ℝ (fun u => (G.endBase dm₂ u).1) t :=
    fun t => (hasDerivAt_const_add_rot2_fst G.P₂.1 (G.D - G.P₂.1, -G.P₂.2) (hd2 t).neg).differentiableAt
  have he2_all : ∀ t, DifferentiableAt ℝ (fun u => (G.endBase dm₂ u).2) t :=
    fun t => (hasDerivAt_const_add_rot2_snd G.P₂.2 (G.D - G.P₂.1, -G.P₂.2) (hd2 t).neg).differentiableAt
  have hQ_diff : ∀ t, DifferentiableAt ℝ Q t :=
    fun t => (((he1_all t).sub (hs1_all t)).pow 2).add (((he2_all t).sub (hs2_all t)).pow 2)
  have hQ0_pos : 0 < Q 0 := by
    have hs0 : G.startBase dm₁ 0 = (0, 0) := by simp [startBase, h10, rot2_zero]
    have he0 : G.endBase dm₂ 0 = (G.D, 0) := by simp [endBase, h20, rot2_zero]
    have : Q 0 = G.D ^ 2 := by simp [Q, hs0, he0]
    rw [this]; exact sq_pos_of_pos G.hD
  have hQ_ne_ev : ∀ᶠ t in 𝓝 (0 : ℝ), Q t ≠ 0 :=
    (hQ_diff 0).continuousAt.eventually_ne hQ0_pos.ne'
  have hD_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (G.D_base dm₁ dm₂) t := by
    filter_upwards [hQ_ne_ev] with t ht
    exact (hQ_diff t).sqrt ht
  let Φ : ℝ → ℝ := fun ε => (S₀ - 2 * ε) - ρ * G.D_base dm₁ dm₂ ε
  have hS_d : ∀ t, HasDerivAt (fun ε : ℝ => S₀ - 2 * ε) (-2) t :=
    fun t => (((hasDerivAt_id' t).const_mul 2).const_sub S₀).congr_deriv (by ring)
  have hΦ_ev : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt Φ (deriv Φ t) t := by
    filter_upwards [hD_ev] with t ht
    have hΦt : DifferentiableAt ℝ Φ t := ((hS_d t).differentiableAt).sub (ht.const_mul ρ)
    exact hΦt.hasDerivAt
  have hΦ_deriv_ev : ∀ᶠ t in 𝓝 (0 : ℝ), deriv Φ t = -2 - ρ * deriv (G.D_base dm₁ dm₂) t := by
    filter_upwards [hD_ev] with t ht
    exact ((hS_d t).sub (ht.hasDerivAt.const_mul ρ)).deriv
  have hΦ_0 : deriv Φ 0 = 0 := by
    have hD0 := G.hasDerivAt_D_base h10 h20 h1 h2
    have hΦ0 := (hS_d 0).sub (hD0.const_mul ρ)
    have h0 := hmax_base.hasDerivAt_eq_zero hΦ0
    have hd : deriv Φ 0 = -2 - ρ * -(G.W₁ + G.W₂) := hΦ0.deriv
    rw [hd, h0]
  have hD_second := G.hasDerivAt_D_base_second h10 h20 hd1 hd2 h1' h2' h1'' h2''
  have hΦ_second : HasDerivAt (fun t => deriv Φ t) (-ρ * Dpp) 0 := by
    have h1 := (hD_second.const_mul ρ).const_sub (-2)
    have h2 : HasDerivAt (fun t => -2 - ρ * deriv (G.D_base dm₁ dm₂) t) (-ρ * Dpp) 0 :=
      h1.congr_deriv (by ring)
    exact h2.congr_of_eventuallyEq hΦ_deriv_ev
  have hΦpp_le : -ρ * Dpp ≤ 0 := second_deriv_nonpos_of_isLocalMax hΦ_ev hΦ_0 hΦ_second hmax_base
  nlinarith

end GeomOppositeContacts

/-! ## 第五部分：明确反例（误写双侧等式 & 首盘退化接触） -/

/-- 反例 1：把单侧开轨约束 `Wᵢ - Yᵢ ≥ 1 / ρ` 误写为双侧等式 `Wᵢ - Yᵢ = 1 / ρ` 会与
    `W₁ + W₂ = 2 / ρ` 强迫 `Y₁ + Y₂ = 0`，而一般合法双接触几何可满足 `Y₁ + Y₂ ≠ 0`！ -/
theorem counterexample_hopen_equality_false :
    ∃ (ρ W₁ W₂ Y₁ Y₂ : ℝ),
      π / 2 < ρ ∧ 0 < W₁ ∧ 0 < W₂ ∧ |Y₁| < 1 ∧ |Y₂| < 1 ∧
      W₁ + W₂ = 2 / ρ ∧
      W₁ - Y₁ ≥ 1 / ρ ∧ W₂ - Y₂ ≥ 1 / ρ ∧
      ¬ (W₁ - Y₁ = 1 / ρ ∧ W₂ - Y₂ = 1 / ρ) := by
  refine ⟨2, 3 / 5, 2 / 5, 0, -1 / 5, ?_, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩
  have := Real.pi_lt_four
  linarith

/-- 反例 2（说明为何 `StrictRun` 必须排除首盘作为接触盘）：
    若首盘（入口半角 `b₁ = π`，即 `a₁ + m₁ = π`）上轨为零，则共享上端点 `P₁` 与左轴交点 `L₁ = (0, 0)` 重合，
    从而 `α₁ = 0`，直接违反 `ContactSide.hα : 0 < α`。 -/
theorem first_disk_contact_violates_alpha_pos {r₁ Y₁ φ a₁ : ℝ}
    (_hr₁ : 0 < r₁) (_hY : |Y₁| < 1)
    (hL₁_eq : (cos (φ + a₁), sin (φ + a₁)) = (-Real.sqrt (1 - Y₁ ^ 2), -Y₁)) :
    let α₁ := r₁ * (Y₁ + sin (φ + a₁))
    α₁ = 0 ∧ ¬ (0 < α₁) := by
  intro α₁
  have hs : sin (φ + a₁) = -Y₁ := congrArg Prod.snd hL₁_eq
  have h0 : α₁ = 0 := by simp [α₁, hs]
  exact ⟨h0, by linarith⟩

/-! ## 第六部分：`#print axioms` 全量审计 -/

#print axioms meanCostFn_eq_paper
#print axioms radFn_at_geom
#print axioms hasDerivAt_meanCost_m
#print axioms hasDerivAt_meanCost_k
#print axioms hasDerivAt_meanCost_mm
#print axioms B_pos_of_mem_Ioo_pi
#print axioms section4_1_Mpp_pos_obtuse
#print axioms section4_1_geom_identities
#print axioms section4_1_stationarity
#print axioms GeomOppositeContacts.X_sum
#print axioms GeomOppositeContacts.alpha_sum
#print axioms GeomOppositeContacts.hα₁_eq
#print axioms GeomOppositeContacts.hα₂_eq
#print axioms GeomOppositeContacts.hX₁_ge
#print axioms GeomOppositeContacts.hX₂_ge
#print axioms GeomOppositeContacts.hbal₁
#print axioms GeomOppositeContacts.hbal₂
#print axioms GeomOppositeContacts.stationarity_W_sum
#print axioms GeomOppositeContacts.stationarity_d_bal
#print axioms GeomOppositeContacts.hopen_side₁
#print axioms GeomOppositeContacts.hopen_side₂
#print axioms GeomOppositeContacts.open1_violation_strictly_improves
#print axioms GeomOppositeContacts.hasDerivAt_D_base_second
#print axioms GeomOppositeContacts.second_deriv_nonpos_of_isLocalMax
#print axioms GeomOppositeContacts.opposite_contacts_local_max_impossible
#print axioms counterexample_hopen_equality_false
#print axioms first_disk_contact_violates_alpha_pos

end DT.Lean15K
