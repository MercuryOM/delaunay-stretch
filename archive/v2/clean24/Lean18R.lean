import TurnBase

/-!
# Lean18R：结构稿 §3 普通-普通不饱和门（双中心旋转、严格负二阶导与有限差分）

对照上游与上一轮实际模块查漏结果：
- `outputs/Lean17/Pivot.lean`：仅处理单圆心旋转 `rotSq` 与单盘 `ordinary_impossible`。
- `outputs/Lean17/SmallTurn.lean`：仅处理单圆心参数化 `eventual_pair` / `eventual_single`。
- `outputs/Lean17/Fit.lean`：`no_pair` 仅处理单步 `swapArc s i (±δ)`，未覆盖双普通盘间的双步平衡微扰。
- `outputs/Lean17/LocalEdit.lean`：`unbalanced_slack` / `slack_edit` 仅针对非平衡松弛轨（`price ≠ total`），未覆盖平衡链上的不饱和门（`price = total` 且 `|ℓ| < gate`）。
- `outputs/Lean14/Curvature.lean`：仅处理相反侧接触的加权 Cauchy 不等式（§5），未覆盖 §3 普通-普通双中心公式 `D'' = (x/r + z/R)²/D - x/r² - z/R² < 0`。
- `outputs/Lean17/Lean17E.lean`、`Lean17F.lean`：聚焦 §5 相反侧接触链级实现与统一目标函数 `Φ_opp`。
- `outputs/Lean17/Lean16F_OneContact.lean`：`second_deriv_nonpos_of_isLocalMax'` 给出局部极大处 `f'' ≤ 0`，未给出有限差分形式 `f'' < 0 → ∀ᶠ ε, ε ≠ 0 → f ε + f (-ε) < 2 * f 0` 及双步 `total`/`price` 不变性。

本模块（命名空间 `DT.Lean18R`）零 `sorry`/`axiom`/`native_decide`/额外公理，严格完成：
1. **一般二阶导负号到有限差分严格不等式**：
   - `finite_diff_lt_of_second_deriv_neg`：若 `f` 在 `0` 邻域可微、`HasDerivAt (deriv f) f'' 0` 且 `f'' < 0`，则对充分小非零 `ε`，`f ε + f (-ε) < 2 * f 0`。
   - `not_isLocalMax_of_second_deriv_pos`：对称推出若 `f'' > 0` 则 `¬ IsLocalMax f 0`。
2. **真实两中心旋转几何、精确一二阶导与 Cauchy 严格负性**：
   - `leftEnd`, `rightEnd`, `twoVec`, `twoDist`：直接基于 `DT.Lean17E.rotAround` 与 `DT.Lean15K.dist2`，使用真实两中心 `O₁, O₂`、半径 `r, R`、端距 `D` 与转角 `ε/r, ε/R`。
   - `hasDerivAt_twoDist_zero`：`D'(0) = O₂.2 / R - O₁.2 / r`。
   - `hasDerivAt_deriv_twoDist_zero`：`D''(0) = (x/r + z/R)²/D - x/r² - z/R²`（`x = O₁.1, z = D - O₂.1`），`y₁, y₂` 精确抵消。
   - `cauchy_gap_pos` 与 `cauchy_second_deriv_neg`：由精确恒等式 `D(x/r²+z/R²) - (x/r+z/R)² = (D-x-z)(x/r²+z/R²) + xz(1/r-1/R)² > 0` 证 `D''(0) < 0`。
   - `tendsto_twoDist_second_diff`：直接证明对称二阶差商 `(D(ε)+D(-ε)-2D)/ε² → D''(0)`（无需 Taylor 展开）。
   - `twoDist_finite_diff_lt`：推出对充分小非零 `ε`，`D(ε) + D(-ε) < 2D`。
3. **连接到真实 `DiskData` / `Raw` / `Step` 两步轨长变化与不饱和门矛盾**：
   - `rotAround_point` 与 `good_raw_of_disk`：将旋转直接作用在 `TurnBase.point` 与 `DiskData` 上。
   - `two_ordinary_raw_ev`：固定中门 `pm` 与两中心，对充分小 `ε` 给出左右两盘的 `Raw` 与精确 `charge`（`swapArc d₁.cost false ε` 与 `swapArc d₂.cost true ε`）。
   - `editTwo`, `total_editTwo`, `price_editTwo`, `price_editTwo_ev`：证明两轨平均总长恒不变，且平衡不饱和门附近 `price` 恒不变。
   - `balanced_tight_at`：从 `StrictRun` 与 `price = total` 推导出每步两轨到达值均紧（未裁剪）。
   - `no_two_step_pair` 与 `ordinary_ordinary_unsaturated_contradiction`：接到缩放判据 `Fits` 与极值条件导出矛盾。
-/

namespace DT.Lean18R

open Real Filter Topology
open DT.Ladder DT.Lean15K DT.Lean17E DT.Penalty DT.Turn

noncomputable section

/-! ## 第一部分：一般微积分与对称二阶有限差分引理 -/

/-- 若 `f` 在 `0` 的邻域内可微、在 `0` 处二阶导存在且 `f'' < 0`，
则对所有充分小的非零 `ε`，`f ε + f (-ε) < 2 * f 0`。 -/
theorem finite_diff_lt_of_second_deriv_neg {f : ℝ → ℝ} {f'' : ℝ}
    (hf1 : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f t)
    (hf2 : HasDerivAt (deriv f) f'' 0)
    (hneg : f'' < 0) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ε ≠ 0 → f ε + f (-ε) < 2 * f 0 := by
  let g : ℝ → ℝ := fun t => f t + f (-t) - 2 * f 0
  have hg_even : ∀ t, g (-t) = g t := fun t => by simp [g]; ring
  have hg0 : g 0 = 0 := by simp [g]; ring
  have hneg_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f (-t) :=
    (continuous_neg.continuousAt (x := (0 : ℝ))).eventually (by simpa using hf1)
  have hg_deriv : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (deriv f t - deriv f (-t)) t := by
    filter_upwards [hf1, hneg_ev] with t ht hnt
    have h1 : HasDerivAt f (deriv f t) t := ht.hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => f (-s)) (-deriv f (-t)) t := by
      have hn : HasDerivAt (fun s : ℝ => -s) (-1 : ℝ) t := hasDerivAt_neg t
      have hc : HasDerivAt (f ∘ fun s : ℝ => -s) (deriv f (-t) * (-1)) t := hnt.hasDerivAt.comp t hn
      refine (hc.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    have h3 : HasDerivAt (fun s => f s + f (-s) - 2 * f 0) (deriv f t + (-deriv f (-t))) t :=
      (h1.add h2).sub_const (2 * f 0)
    simpa [g, sub_eq_add_neg] using h3
  have hg'_at_0 : HasDerivAt (fun t => deriv f t - deriv f (-t)) (2 * f'') 0 := by
    have h1 : HasDerivAt (deriv f) f'' 0 := hf2
    have h2 : HasDerivAt (fun t : ℝ => deriv f (-t)) (-f'') (0 : ℝ) := by
      have hn : HasDerivAt (fun t : ℝ => -t) (-1 : ℝ) (0 : ℝ) := hasDerivAt_neg (0 : ℝ)
      have h0 : HasDerivAt (deriv f) f'' (-(0 : ℝ)) := by simpa [neg_zero] using hf2
      have hc : HasDerivAt (deriv f ∘ fun t : ℝ => -t) (f'' * (-1)) (0 : ℝ) := h0.comp (0 : ℝ) hn
      refine (hc.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    convert h1.sub h2 using 1
    ring
  have hslope : Tendsto (fun t : ℝ => t⁻¹ * (deriv f t - deriv f (-t))) (𝓝[>] 0) (𝓝 (2 * f'')) := by
    have h := hg'_at_0.tendsto_slope_zero_right
    exact h.congr (fun t => by simp [smul_eq_mul])
  have hg'_neg : ∀ᶠ t in 𝓝[>] (0 : ℝ), deriv f t - deriv f (-t) < 0 := by
    have hq : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * (deriv f t - deriv f (-t)) < 0 :=
      hslope.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hq, self_mem_nhdsWithin] with t ht htpos
    have hmul : 0 < t := htpos
    have : t * (t⁻¹ * (deriv f t - deriv f (-t))) < t * 0 := mul_lt_mul_of_pos_left ht hmul
    field_simp [hmul.ne'] at this
    linarith
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.eventually_nhds_iff.mp hg_deriv
  obtain ⟨δ₂, hδ₂, hsub₂⟩ := Metric.mem_nhdsWithin_iff.mp hg'_neg
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hpos_side : ∀ t, 0 < t → t < δ → g t < 0 := by
    intro t htpos htlt
    have hcont : ContinuousOn g (Set.Icc 0 t) := by
      intro s hs
      have hdist : dist s 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
        exact lt_of_le_of_lt hs.2 (lt_of_lt_of_le htlt (min_le_left _ _))
      exact (hsub₁ hdist).continuousAt.continuousWithinAt
    have hdiff : ∀ s ∈ Set.Ioo 0 t, HasDerivAt g (deriv f s - deriv f (-s)) s := by
      intro s hs
      have hdist : dist s 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
        exact lt_trans hs.2 (lt_of_lt_of_le htlt (min_le_left _ _))
      exact hsub₁ hdist
    have hneg_s : ∀ s ∈ Set.Ioo 0 t, deriv f s - deriv f (-s) < 0 := by
      intro s hs
      refine hsub₂ ⟨?_, hs.1⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]
      exact lt_trans hs.2 (lt_of_lt_of_le htlt (min_le_right _ _))
    obtain ⟨c, hc, hslope_eq⟩ := exists_hasDerivAt_eq_slope g (fun s => deriv f s - deriv f (-s))
      htpos hcont hdiff
    have hc_neg : deriv f c - deriv f (-c) < 0 := hneg_s c hc
    rw [hg0, sub_zero, sub_zero] at hslope_eq
    have : g t = t * (deriv f c - deriv f (-c)) := by
      rw [hslope_eq]; field_simp [htpos.ne']
    rw [this]
    exact mul_neg_of_pos_of_neg htpos hc_neg
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with ε hε hne
  have habs : |ε| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hε
  have hlt : g ε < 0 := by
    rcases lt_or_gt_of_ne hne with hn | hp
    · rw [← hg_even ε]
      exact hpos_side (-ε) (neg_pos.mpr hn) (by rwa [abs_of_neg hn] at habs)
    · exact hpos_side ε hp (by rwa [abs_of_pos hp] at habs)
  simp only [g] at hlt
  linarith

/-- 对称形式：若 `f''(0) > 0`，则对充分小非零 `ε` 有 `2 * f 0 < f ε + f (-ε)`，且 `¬ IsLocalMax f 0`。 -/
theorem finite_diff_gt_of_second_deriv_pos {f : ℝ → ℝ} {f'' : ℝ}
    (hf1 : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f t)
    (hf2 : HasDerivAt (deriv f) f'' 0)
    (hpos : 0 < f'') :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ε ≠ 0 → 2 * f 0 < f ε + f (-ε) := by
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun s => -f s) t :=
    hf1.mono fun t ht => ht.neg
  have h2 : HasDerivAt (deriv (fun s => -f s)) (-f'') 0 := by
    have heq : deriv (fun s => -f s) = fun s => -deriv f s := by
      funext s; exact deriv.neg
    rw [heq]
    exact hf2.neg
  have h := finite_diff_lt_of_second_deriv_neg h1 h2 (neg_neg_of_pos hpos)
  filter_upwards [h] with ε hε hne
  linarith [hε hne]

theorem not_isLocalMax_of_second_deriv_pos {f : ℝ → ℝ} {f'' : ℝ}
    (hf1 : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f t)
    (hf2 : HasDerivAt (deriv f) f'' 0)
    (hpos : 0 < f'') :
    ¬ IsLocalMax f 0 := by
  intro hmax
  have hgt := finite_diff_gt_of_second_deriv_pos hf1 hf2 hpos
  have hle_pos : ∀ᶠ ε in 𝓝 (0 : ℝ), f ε ≤ f 0 := hmax
  have hle_neg : ∀ᶠ ε in 𝓝 (0 : ℝ), f (-ε) ≤ f 0 :=
    (continuous_neg.tendsto (0 : ℝ)).eventually (by rw [neg_zero]; exact hle_pos)
  have hev : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), False := by
    filter_upwards [nhdsWithin_le_nhds hgt, nhdsWithin_le_nhds hle_pos,
      nhdsWithin_le_nhds hle_neg, self_mem_nhdsWithin] with ε hg hp hm hne
    linarith [hg hne]
  exact (Filter.Eventually.exists hev).elim fun _ h => h

/-! ## 第二部分：真实两中心旋转几何、一二阶导与 Cauchy 严格负性 -/

/-- 左外片端点：将 `(0, 0)` 绕左圆心 `O₁` 逆时针旋转 `θ₁`。 -/
def leftEnd (O₁ : V) (θ₁ : ℝ) : V := rotAround O₁ θ₁ (0, 0)

/-- 右外片端点：将 `(D, 0)` 绕右圆心 `O₂` 逆时针旋转 `θ₂`。 -/
def rightEnd (D : ℝ) (O₂ : V) (θ₂ : ℝ) : V := rotAround O₂ θ₂ (D, 0)

/-- 随标签增量 `ε` 变化的两端相对向量（左心转 `ε/r`，右心转 `ε/R`）。 -/
def twoVec (O₁ O₂ : V) (D r R ε : ℝ) : V :=
  let u := leftEnd O₁ (ε / r)
  let v := rightEnd D O₂ (ε / R)
  (v.1 - u.1, v.2 - u.2)

/-- 两中心转动后的真实欧氏端距 `D(ε)`。 -/
def twoDist (O₁ O₂ : V) (D r R ε : ℝ) : ℝ :=
  dist2 (leftEnd O₁ (ε / r)) (rightEnd D O₂ (ε / R))

lemma twoVec_fst (O₁ O₂ : V) (D r R ε : ℝ) :
    (twoVec O₁ O₂ D r R ε).1 =
      D - O₁.1 * (1 - cos (ε / r)) - (D - O₂.1) * (1 - cos (ε / R))
        + O₂.2 * sin (ε / R) - O₁.2 * sin (ε / r) := by
  simp only [twoVec, leftEnd, rightEnd, rotAround, rot2]
  ring

lemma twoVec_snd (O₁ O₂ : V) (D r R ε : ℝ) :
    (twoVec O₁ O₂ D r R ε).2 =
      O₁.1 * sin (ε / r) + (D - O₂.1) * sin (ε / R)
        + O₂.2 * (1 - cos (ε / R)) - O₁.2 * (1 - cos (ε / r)) := by
  simp only [twoVec, leftEnd, rightEnd, rotAround, rot2]
  ring

lemma twoDist_eq_sqrt (O₁ O₂ : V) (D r R ε : ℝ) :
    twoDist O₁ O₂ D r R ε =
      Real.sqrt ((twoVec O₁ O₂ D r R ε).1 ^ 2 + (twoVec O₁ O₂ D r R ε).2 ^ 2) := rfl

lemma twoDist_sq (O₁ O₂ : V) (D r R ε : ℝ) :
    twoDist O₁ O₂ D r R ε ^ 2 =
      (twoVec O₁ O₂ D r R ε).1 ^ 2 + (twoVec O₁ O₂ D r R ε).2 ^ 2 :=
  dist2_sq _ _

lemma twoVec_zero (O₁ O₂ : V) (D r R : ℝ) :
    twoVec O₁ O₂ D r R 0 = (D, 0) := by
  apply Prod.ext
  · simp [twoVec_fst]
  · simp [twoVec_snd]

lemma twoDist_zero (O₁ O₂ : V) {D : ℝ} (hD : 0 < D) (r R : ℝ) :
    twoDist O₁ O₂ D r R 0 = D := by
  rw [twoDist_eq_sqrt, twoVec_zero]
  simp [Real.sqrt_sq hD.le]

lemma continuous_twoVec_fst (O₁ O₂ : V) (D r R : ℝ) :
    Continuous (fun ε => (twoVec O₁ O₂ D r R ε).1) := by
  have heq : (fun ε => (twoVec O₁ O₂ D r R ε).1) = fun ε =>
      D - O₁.1 * (1 - cos (ε / r)) - (D - O₂.1) * (1 - cos (ε / R))
        + O₂.2 * sin (ε / R) - O₁.2 * sin (ε / r) := funext (twoVec_fst O₁ O₂ D r R)
  rw [heq]; fun_prop

lemma continuous_twoVec_snd (O₁ O₂ : V) (D r R : ℝ) :
    Continuous (fun ε => (twoVec O₁ O₂ D r R ε).2) := by
  have heq : (fun ε => (twoVec O₁ O₂ D r R ε).2) = fun ε =>
      O₁.1 * sin (ε / r) + (D - O₂.1) * sin (ε / R)
        + O₂.2 * (1 - cos (ε / R)) - O₁.2 * (1 - cos (ε / r)) := funext (twoVec_snd O₁ O₂ D r R)
  rw [heq]; fun_prop

lemma continuous_twoDist (O₁ O₂ : V) (D r R : ℝ) :
    Continuous (twoDist O₁ O₂ D r R) := by
  unfold twoDist dist2
  have h1 := continuous_twoVec_fst O₁ O₂ D r R
  have h2 := continuous_twoVec_snd O₁ O₂ D r R
  change Continuous (fun ε => Real.sqrt ((twoVec O₁ O₂ D r R ε).1 ^ 2 + (twoVec O₁ O₂ D r R ε).2 ^ 2))
  fun_prop

/-- `w₁(ε)` 的一阶显式导数。 -/
def w1p (O₁ O₂ : V) (D r R ε : ℝ) : ℝ :=
  -(O₁.1 / r) * sin (ε / r) - ((D - O₂.1) / R) * sin (ε / R)
    + (O₂.2 / R) * cos (ε / R) - (O₁.2 / r) * cos (ε / r)

/-- `w₂(ε)` 的一阶显式导数。 -/
def w2p (O₁ O₂ : V) (D r R ε : ℝ) : ℝ :=
  (O₁.1 / r) * cos (ε / r) + ((D - O₂.1) / R) * cos (ε / R)
    + (O₂.2 / R) * sin (ε / R) - (O₁.2 / r) * sin (ε / r)

lemma hasDerivAt_lin_div (c ε : ℝ) : HasDerivAt (fun t : ℝ => t / c) (1 / c) ε := by
  simpa using (hasDerivAt_id ε).div_const c

lemma hasDerivAt_cos_div (c ε : ℝ) :
    HasDerivAt (fun t : ℝ => cos (t / c)) (-sin (ε / c) * (1 / c)) ε := by
  have hc : HasDerivAt (cos ∘ fun t : ℝ => t / c) (-sin (ε / c) * (1 / c)) ε :=
    (Real.hasDerivAt_cos (ε / c)).comp ε (hasDerivAt_lin_div c ε)
  exact hc

lemma hasDerivAt_sin_div (c ε : ℝ) :
    HasDerivAt (fun t : ℝ => sin (t / c)) (cos (ε / c) * (1 / c)) ε := by
  have hs : HasDerivAt (sin ∘ fun t : ℝ => t / c) (cos (ε / c) * (1 / c)) ε :=
    (Real.hasDerivAt_sin (ε / c)).comp ε (hasDerivAt_lin_div c ε)
  exact hs

lemma hasDerivAt_twoVec_fst (O₁ O₂ : V) (D r R ε : ℝ) :
    HasDerivAt (fun t => (twoVec O₁ O₂ D r R t).1) (w1p O₁ O₂ D r R ε) ε := by
  have heq : (fun t => (twoVec O₁ O₂ D r R t).1) = fun t =>
      D - O₁.1 * (1 - cos (t / r)) - (D - O₂.1) * (1 - cos (t / R))
        + O₂.2 * sin (t / R) - O₁.2 * sin (t / r) := funext (twoVec_fst O₁ O₂ D r R)
  rw [heq]
  have hcr := hasDerivAt_cos_div r ε
  have hcR := hasDerivAt_cos_div R ε
  have hsr := hasDerivAt_sin_div r ε
  have hsR := hasDerivAt_sin_div R ε
  have h1 := ((hasDerivAt_const ε D).sub ((hasDerivAt_const ε 1 |>.sub hcr).const_mul O₁.1))
  have h2 := ((hasDerivAt_const ε 1 |>.sub hcR).const_mul (D - O₂.1))
  have h3 := hsR.const_mul O₂.2
  have h4 := hsr.const_mul O₁.2
  convert ((h1.sub h2).add h3).sub h4 using 1
  unfold w1p; ring

lemma hasDerivAt_twoVec_snd (O₁ O₂ : V) (D r R ε : ℝ) :
    HasDerivAt (fun t => (twoVec O₁ O₂ D r R t).2) (w2p O₁ O₂ D r R ε) ε := by
  have heq : (fun t => (twoVec O₁ O₂ D r R t).2) = fun t =>
      O₁.1 * sin (t / r) + (D - O₂.1) * sin (t / R)
        + O₂.2 * (1 - cos (t / R)) - O₁.2 * (1 - cos (t / r)) := funext (twoVec_snd O₁ O₂ D r R)
  rw [heq]
  have hcr := hasDerivAt_cos_div r ε
  have hcR := hasDerivAt_cos_div R ε
  have hsr := hasDerivAt_sin_div r ε
  have hsR := hasDerivAt_sin_div R ε
  have h1 := hsr.const_mul O₁.1
  have h2 := hsR.const_mul (D - O₂.1)
  have h3 := ((hasDerivAt_const ε 1 |>.sub hcR).const_mul O₂.2)
  have h4 := ((hasDerivAt_const ε 1 |>.sub hcr).const_mul O₁.2)
  convert ((h1.add h2).add h3).sub h4 using 1
  unfold w2p; ring

lemma hasDerivAt_w1p_zero (O₁ O₂ : V) (D r R : ℝ) :
    HasDerivAt (w1p O₁ O₂ D r R) (-(O₁.1 / r ^ 2) - (D - O₂.1) / R ^ 2) 0 := by
  unfold w1p
  have hsr := hasDerivAt_sin_div r 0
  have hsR := hasDerivAt_sin_div R 0
  have hcr := hasDerivAt_cos_div r 0
  have hcR := hasDerivAt_cos_div R 0
  convert (((hsr.const_mul (-(O₁.1 / r))).sub (hsR.const_mul ((D - O₂.1) / R))).add
    (hcR.const_mul (O₂.2 / R))).sub (hcr.const_mul (O₁.2 / r)) using 1
  simp only [zero_div, sin_zero, cos_zero]
  ring

lemma hasDerivAt_w2p_zero (O₁ O₂ : V) (D r R : ℝ) :
    HasDerivAt (w2p O₁ O₂ D r R) (O₂.2 / R ^ 2 - O₁.2 / r ^ 2) 0 := by
  unfold w2p
  have hsr := hasDerivAt_sin_div r 0
  have hsR := hasDerivAt_sin_div R 0
  have hcr := hasDerivAt_cos_div r 0
  have hcR := hasDerivAt_cos_div R 0
  convert (((hcr.const_mul (O₁.1 / r)).add (hcR.const_mul ((D - O₂.1) / R))).add
    (hsR.const_mul (O₂.2 / R))).sub (hsr.const_mul (O₁.2 / r)) using 1
  simp only [zero_div, sin_zero, cos_zero]
  ring

/-- 当 `twoDist ε > 0` 时的一阶导数显式公式。 -/
lemma hasDerivAt_twoDist_of_pos (O₁ O₂ : V) (D r R ε : ℝ)
    (hpos : 0 < twoDist O₁ O₂ D r R ε) :
    HasDerivAt (twoDist O₁ O₂ D r R)
      (((twoVec O₁ O₂ D r R ε).1 * w1p O₁ O₂ D r R ε
        + (twoVec O₁ O₂ D r R ε).2 * w2p O₁ O₂ D r R ε) / twoDist O₁ O₂ D r R ε) ε := by
  have hw1 := hasDerivAt_twoVec_fst O₁ O₂ D r R ε
  have hw2 := hasDerivAt_twoVec_snd O₁ O₂ D r R ε
  have hsq : HasDerivAt (fun t => (twoVec O₁ O₂ D r R t).1 ^ 2 + (twoVec O₁ O₂ D r R t).2 ^ 2)
      (2 * (twoVec O₁ O₂ D r R ε).1 * w1p O₁ O₂ D r R ε
        + 2 * (twoVec O₁ O₂ D r R ε).2 * w2p O₁ O₂ D r R ε) ε := by
    convert (hw1.pow 2).add (hw2.pow 2) using 1; ring
  have hne : (twoVec O₁ O₂ D r R ε).1 ^ 2 + (twoVec O₁ O₂ D r R ε).2 ^ 2 ≠ 0 := by
    rw [← twoDist_sq]; positivity
  have hrt := hsq.sqrt hne
  change HasDerivAt (fun t => Real.sqrt ((twoVec O₁ O₂ D r R t).1 ^ 2 + (twoVec O₁ O₂ D r R t).2 ^ 2)) _ ε
  convert hrt using 1
  rw [twoDist_eq_sqrt]
  have hrpos : 0 < Real.sqrt ((twoVec O₁ O₂ D r R ε).1 ^ 2 + (twoVec O₁ O₂ D r R ε).2 ^ 2) := hpos
  field_simp [hrpos.ne']

lemma twoDist_pos_ev (O₁ O₂ : V) {D : ℝ} (hD : 0 < D) (r R : ℝ) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < twoDist O₁ O₂ D r R ε :=
  (continuous_twoDist O₁ O₂ D r R).continuousAt.eventually
    (lt_mem_nhds (by rwa [twoDist_zero O₁ O₂ hD r R]))

/-- 在 `ε = 0` 处的一阶导数：`D'(0) = O₂.2 / R - O₁.2 / r`。 -/
theorem hasDerivAt_twoDist_zero (O₁ O₂ : V) {D : ℝ} (hD : 0 < D) (r R : ℝ) :
    HasDerivAt (twoDist O₁ O₂ D r R) (O₂.2 / R - O₁.2 / r) 0 := by
  have h := hasDerivAt_twoDist_of_pos O₁ O₂ D r R 0 (by rwa [twoDist_zero O₁ O₂ hD r R])
  convert h using 1
  rw [twoVec_zero, twoDist_zero O₁ O₂ hD r R]
  simp only [w1p, w2p, zero_div, sin_zero, cos_zero]
  field_simp [hD.ne']
  ring

/-- 结构稿 §3 核心二阶导公式：`D''(0) = (x/r + z/R)²/D - x/r² - z/R²`（`x = O₁.1, z = D - O₂.1`）。 -/
theorem hasDerivAt_deriv_twoDist_zero (O₁ O₂ : V) {D : ℝ} (hD : 0 < D) (r R : ℝ) :
    HasDerivAt (deriv (twoDist O₁ O₂ D r R))
      ((O₁.1 / r + (D - O₂.1) / R) ^ 2 / D - O₁.1 / r ^ 2 - (D - O₂.1) / R ^ 2) 0 := by
  let num : ℝ → ℝ := fun ε =>
    (twoVec O₁ O₂ D r R ε).1 * w1p O₁ O₂ D r R ε
      + (twoVec O₁ O₂ D r R ε).2 * w2p O₁ O₂ D r R ε
  let den : ℝ → ℝ := twoDist O₁ O₂ D r R
  have hev : deriv (twoDist O₁ O₂ D r R) =ᶠ[𝓝 (0 : ℝ)] fun ε => num ε / den ε := by
    filter_upwards [twoDist_pos_ev O₁ O₂ hD r R] with ε hpos
    exact (hasDerivAt_twoDist_of_pos O₁ O₂ D r R ε hpos).deriv
  have hnum0 : num 0 = D * (O₂.2 / R - O₁.2 / r) := by
    simp only [num, twoVec_zero, w1p, w2p, zero_div, sin_zero, cos_zero]
    ring
  have hden0 : den 0 = D := twoDist_zero O₁ O₂ hD r R
  have hnum_d : HasDerivAt num
      ((O₂.2 / R - O₁.2 / r) ^ 2 + D * (-(O₁.1 / r ^ 2) - (D - O₂.1) / R ^ 2)
        + (O₁.1 / r + (D - O₂.1) / R) ^ 2) 0 := by
    have ht1 := (hasDerivAt_twoVec_fst O₁ O₂ D r R 0).mul (hasDerivAt_w1p_zero O₁ O₂ D r R)
    have ht2 := (hasDerivAt_twoVec_snd O₁ O₂ D r R 0).mul (hasDerivAt_w2p_zero O₁ O₂ D r R)
    convert ht1.add ht2 using 1
    rw [twoVec_zero]
    simp only [w1p, w2p, zero_div, sin_zero, cos_zero]
    ring
  have hden_d : HasDerivAt den (O₂.2 / R - O₁.2 / r) 0 := hasDerivAt_twoDist_zero O₁ O₂ hD r R
  have hquot : HasDerivAt (fun ε => num ε / den ε) _ 0 :=
    hnum_d.div hden_d (by rw [hden0]; exact hD.ne')
  refine (hquot.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hnum0, hden0]
  field_simp [hD.ne']
  ring

/-- 精确严格 Cauchy 差恒等式：`D(x/r² + z/R²) - (x/r + z/R)² > 0`。 -/
theorem cauchy_gap_pos {x z D r R : ℝ}
    (hx : 0 < x) (hz : 0 < z) (hxz : x + z < D) (hr : 0 < r) (hR : 0 < R) :
    0 < D * (x / r ^ 2 + z / R ^ 2) - (x / r + z / R) ^ 2 := by
  have id : D * (x / r ^ 2 + z / R ^ 2) - (x / r + z / R) ^ 2 =
      (D - x - z) * (x / r ^ 2 + z / R ^ 2) + x * z * (1 / r - 1 / R) ^ 2 := by ring
  rw [id]
  have h1 : 0 < D - x - z := by linarith
  have h2 : 0 < x / r ^ 2 + z / R ^ 2 := by positivity
  have h3 : 0 ≤ x * z * (1 / r - 1 / R) ^ 2 := by positivity
  linarith [mul_pos h1 h2]

/-- 结构稿 §3 严格负二阶导数不等式。 -/
theorem cauchy_second_deriv_neg {x z D r R : ℝ}
    (hx : 0 < x) (hz : 0 < z) (hxz : x + z < D) (hr : 0 < r) (hR : 0 < R) :
    (x / r + z / R) ^ 2 / D - x / r ^ 2 - z / R ^ 2 < 0 := by
  have hD : 0 < D := by linarith
  have hgap := cauchy_gap_pos hx hz hxz hr hR
  have heq : (x / r + z / R) ^ 2 / D - x / r ^ 2 - z / R ^ 2 =
      -(D * (x / r ^ 2 + z / R ^ 2) - (x / r + z / R) ^ 2) / D := by
    field_simp [hD.ne']; ring
  rw [heq]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hgap) hD

/-- 对真实两中心 `O₁, O₂`（`0 < O₁.1 < O₂.1 < D`）直接给出 `D''(0) < 0`。 -/
theorem twoDist_second_deriv_neg (O₁ O₂ : V) {D r R : ℝ}
    (hx1 : 0 < O₁.1) (hord : O₁.1 < O₂.1) (hx2 : O₂.1 < D)
    (hr : 0 < r) (hR : 0 < R) :
    HasDerivAt (deriv (twoDist O₁ O₂ D r R))
      ((O₁.1 / r + (D - O₂.1) / R) ^ 2 / D - O₁.1 / r ^ 2 - (D - O₂.1) / R ^ 2) 0
    ∧ (O₁.1 / r + (D - O₂.1) / R) ^ 2 / D - O₁.1 / r ^ 2 - (D - O₂.1) / R ^ 2 < 0 := by
  have hD : 0 < D := by linarith
  exact ⟨hasDerivAt_deriv_twoDist_zero O₁ O₂ hD r R,
    cauchy_second_deriv_neg hx1 (sub_pos.mpr hord_sub) (by linarith) hr hR⟩
where
  hord_sub : O₂.1 < D := hx2

/-- 直接计算对称二阶差商极限（不依赖 Taylor 展开）。 -/
theorem tendsto_twoDist_second_diff (O₁ O₂ : V) {D : ℝ} (hD : 0 < D) (r R : ℝ) :
    Tendsto
      (fun ε : ℝ => (twoDist O₁ O₂ D r R ε + twoDist O₁ O₂ D r R (-ε) - 2 * D) / ε ^ 2)
      (𝓝[≠] 0)
      (𝓝 ((O₁.1 / r + (D - O₂.1) / R) ^ 2 / D - O₁.1 / r ^ 2 - (D - O₂.1) / R ^ 2)) := by
  let x := O₁.1
  let z := D - O₂.1
  let y1 := O₁.2
  let y2 := O₂.2
  let f := twoDist O₁ O₂ D r R
  have hd0 : HasDerivAt f (y2 / R - y1 / r) 0 := hasDerivAt_twoDist_zero O₁ O₂ hD r R
  have hslope_p : Tendsto (fun ε : ℝ => (f ε - D) / ε) (𝓝[≠] 0) (𝓝 (y2 / R - y1 / r)) := by
    have h := hd0.tendsto_slope_zero
    refine h.congr (fun ε => ?_)
    simp [f, twoDist_zero O₁ O₂ hD r R, smul_eq_mul, div_eq_inv_mul]
  have hslope_m : Tendsto (fun ε : ℝ => (f (-ε) - D) / ε) (𝓝[≠] 0) (𝓝 (-(y2 / R - y1 / r))) := by
    have hneg_t : Tendsto (fun ε : ℝ => -ε) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact neg_ne_zero.mpr hε
    have hc := (hslope_p.comp hneg_t).neg
    refine hc.congr (fun ε => ?_)
    simp only [Function.comp_apply]
    ring
  have hcos_lim (c : ℝ) : Tendsto (fun ε : ℝ => (1 - cos (ε / c)) / ε ^ 2) (𝓝[≠] 0) (𝓝 (1 / (2 * c ^ 2))) := by
    by_cases hc : c = 0
    · subst hc; simp
    have hs : Tendsto (fun t : ℝ => sin t / t) (𝓝[≠] 0) (𝓝 1) := by
      have h := (Real.hasDerivAt_sin 0).tendsto_slope_zero
      rw [Real.cos_zero] at h
      refine h.congr (fun t => ?_)
      simp [smul_eq_mul, div_eq_inv_mul]
    have hdiv : Tendsto (fun ε : ℝ => ε / (2 * c)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using ((continuous_id.div_const (2 * c)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact div_ne_zero hε (mul_ne_zero two_ne_zero hc)
    have hlim : Tendsto (fun ε : ℝ => (1 / (2 * c ^ 2)) * (sin (ε / (2 * c)) / (ε / (2 * c))) ^ 2)
        (𝓝[≠] 0) (𝓝 (1 / (2 * c ^ 2))) := by
      have h0 := ((hs.comp hdiv).pow 2).const_mul (1 / (2 * c ^ 2))
      simpa only [Function.comp_apply, one_pow, mul_one] using h0
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have htrig : 1 - cos (ε / c) = 2 * sin (ε / (2 * c)) ^ 2 := by
      have h2 := Real.cos_two_mul' (ε / (2 * c))
      have hsc := Real.sin_sq_add_cos_sq (ε / (2 * c))
      rw [show 2 * (ε / (2 * c)) = ε / c by field_simp [hc]] at h2
      linarith
    rw [htrig]
    field_simp [hε, hc]
  have hsin_div_lim (c : ℝ) : Tendsto (fun ε : ℝ => sin (ε / c) / ε) (𝓝[≠] 0) (𝓝 (1 / c)) := by
    by_cases hc : c = 0
    · subst hc; simp
    have hs := hasDerivAt_sin_div c 0
    rw [zero_div, cos_zero, one_mul] at hs
    refine hs.tendsto_slope_zero.congr (fun ε => ?_)
    simp [smul_eq_mul, div_eq_inv_mul]
  have hsq_lim : Tendsto (fun ε : ℝ => (f ε ^ 2 + f (-ε) ^ 2 - 2 * D ^ 2) / ε ^ 2) (𝓝[≠] 0)
      (𝓝 (2 * (y2 / R - y1 / r) ^ 2 + 2 * (x / r + z / R) ^ 2 - 2 * D * (x / r ^ 2 + z / R ^ 2))) := by
    let w1 := fun ε => (twoVec O₁ O₂ D r R ε).1
    let w2 := fun ε => (twoVec O₁ O₂ D r R ε).2
    have h_a : Tendsto (fun ε : ℝ => (w1 ε + w1 (-ε) - 2 * D) / ε ^ 2) (𝓝[≠] 0)
        (𝓝 (-(x / r ^ 2 + z / R ^ 2))) := by
      have h := ((hcos_lim r).const_mul (-2 * x)).add ((hcos_lim R).const_mul (-2 * z))
      have hval : (-2 * x) * (1 / (2 * r ^ 2)) + (-2 * z) * (1 / (2 * R ^ 2)) =
          -(x / r ^ 2 + z / R ^ 2) := by
        by_cases hr : r = 0 <;> by_cases hR : R = 0 <;> simp_all <;> ring
      rw [hval] at h
      refine h.congr (fun ε => ?_)
      simp only [w1, twoVec_fst, x, z, neg_div, cos_neg, sin_neg]
      ring
    have h_b : Tendsto (fun ε : ℝ => (w1 ε + w1 (-ε) + 2 * D) / 4) (𝓝[≠] 0) (𝓝 D) := by
      have hc : Continuous (fun ε : ℝ => (w1 ε + w1 (-ε) + 2 * D) / 4) := by
        have := continuous_twoVec_fst O₁ O₂ D r R; fun_prop
      have ht : Tendsto (fun ε : ℝ => (w1 ε + w1 (-ε) + 2 * D) / 4) (𝓝[≠] 0)
          (𝓝 ((w1 0 + w1 (-0) + 2 * D) / 4)) := (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have h0 : (w1 0 + w1 (-0) + 2 * D) / 4 = D := by simp [w1, twoVec_zero]; ring
      rwa [h0] at ht
    have h_c : Tendsto (fun ε : ℝ => ((w1 ε - w1 (-ε)) / (2 * ε)) ^ 2) (𝓝[≠] 0)
        (𝓝 ((y2 / R - y1 / r) ^ 2)) := by
      have h := (((hsin_div_lim R).const_mul y2).sub ((hsin_div_lim r).const_mul y1)).pow 2
      have hval : (y2 * (1 / R) - y1 * (1 / r)) ^ 2 = (y2 / R - y1 / r) ^ 2 := by ring
      rw [hval] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      simp only [w1, twoVec_fst, y1, y2, neg_div, cos_neg, sin_neg]
      field_simp [hε]; ring
    have h_d : Tendsto (fun ε : ℝ => ((w2 ε + w2 (-ε)) / (2 * ε)) ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      have hlim (c : ℝ) : Tendsto (fun ε : ℝ => (1 - cos (ε / c)) / ε) (𝓝[≠] 0) (𝓝 0) := by
        have h1 := ((hcos_lim c).mul (tendsto_id.mono_left nhdsWithin_le_nhds))
        have : (1 / (2 * c ^ 2)) * (0 : ℝ) = 0 := mul_zero _
        rw [this] at h1
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε hε
        dsimp only [id_eq]
        field_simp [hε]
      have h := (((hlim R).const_mul y2).sub ((hlim r).const_mul y1)).pow 2
      simp only [mul_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      simp only [w2, twoVec_snd, y1, y2, neg_div, cos_neg, sin_neg]
      field_simp [hε]; ring
    have h_e : Tendsto (fun ε : ℝ => ((w2 ε - w2 (-ε)) / (2 * ε)) ^ 2) (𝓝[≠] 0)
        (𝓝 ((x / r + z / R) ^ 2)) := by
      have h := (((hsin_div_lim r).const_mul x).add ((hsin_div_lim R).const_mul z)).pow 2
      have hval : (x * (1 / r) + z * (1 / R)) ^ 2 = (x / r + z / R) ^ 2 := by ring
      rw [hval] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      simp only [w2, twoVec_snd, x, z, neg_div, cos_neg, sin_neg]
      field_simp [hε]; ring
    have hcomb := (((h_a.mul h_b).const_mul 2).add (h_c.const_mul 2)).add
      ((h_d.const_mul 2).add (h_e.const_mul 2))
    have hval : 2 * (-(x / r ^ 2 + z / R ^ 2) * D) + 2 * (y2 / R - y1 / r) ^ 2
        + (2 * 0 + 2 * (x / r + z / R) ^ 2) =
        2 * (y2 / R - y1 / r) ^ 2 + 2 * (x / r + z / R) ^ 2 - 2 * D * (x / r ^ 2 + z / R ^ 2) := by ring
    rw [hval] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    change _ = (twoDist O₁ O₂ D r R ε ^ 2 + twoDist O₁ O₂ D r R (-ε) ^ 2 - 2 * D ^ 2) / ε ^ 2
    rw [twoDist_sq, twoDist_sq]
    change _ = (w1 ε ^ 2 + w2 ε ^ 2 + (w1 (-ε) ^ 2 + w2 (-ε) ^ 2) - 2 * D ^ 2) / ε ^ 2
    field_simp [hε]; ring
  have hfinal := (hsq_lim.div_const (2 * D)).sub (((hslope_p.pow 2).add (hslope_m.pow 2)).div_const (2 * D))
  have hval : (2 * (y2 / R - y1 / r) ^ 2 + 2 * (x / r + z / R) ^ 2 - 2 * D * (x / r ^ 2 + z / R ^ 2)) / (2 * D)
      - ((y2 / R - y1 / r) ^ 2 + (-(y2 / R - y1 / r)) ^ 2) / (2 * D) =
      (x / r + z / R) ^ 2 / D - x / r ^ 2 - z / R ^ 2 := by
    field_simp [hD.ne']; ring
  rw [hval] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change _ = (f ε + f (-ε) - 2 * D) / ε ^ 2
  field_simp [hD.ne', hε]; ring

/-- 核心有限差分结论：对真实两中心 `O₁, O₂`（`0 < O₁.1 < O₂.1 < D`），
所有充分小的非零 `ε` 满足 `D(ε) + D(-ε) < 2D`。 -/
theorem twoDist_finite_diff_lt (O₁ O₂ : V) {D r R : ℝ}
    (hx1 : 0 < O₁.1) (hord : O₁.1 < O₂.1) (hx2 : O₂.1 < D)
    (hr : 0 < r) (hR : 0 < R) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ε ≠ 0 → twoDist O₁ O₂ D r R ε + twoDist O₁ O₂ D r R (-ε) < 2 * D := by
  have hD : 0 < D := by linarith
  have hf1 : ∀ᶠ ε in 𝓝 (0 : ℝ), DifferentiableAt ℝ (twoDist O₁ O₂ D r R) ε :=
    (twoDist_pos_ev O₁ O₂ hD r R).mono fun ε hpos =>
      (hasDerivAt_twoDist_of_pos O₁ O₂ D r R ε hpos).differentiableAt
  obtain ⟨hf2, hneg⟩ := twoDist_second_deriv_neg O₁ O₂ hx1 hord hx2 hr hR
  have h := finite_diff_lt_of_second_deriv_neg hf1 hf2 hneg
  rwa [twoDist_zero O₁ O₂ hD r R] at h

/-- 平衡得分函数 `F(ε) = S - ρ * D(ε)`（`S` 常数、`ρ > 0`）在 `0` 处不可能局部最大。 -/
theorem not_isLocalMax_balanced_score (O₁ O₂ : V) {D r R S ρ : ℝ}
    (hx1 : 0 < O₁.1) (hord : O₁.1 < O₂.1) (hx2 : O₂.1 < D)
    (hr : 0 < r) (hR : 0 < R) (hρ : 0 < ρ) :
    ¬ IsLocalMax (fun ε => S - ρ * twoDist O₁ O₂ D r R ε) 0 := by
  have hD : 0 < D := by linarith
  have hlt := twoDist_finite_diff_lt O₁ O₂ hx1 hord hx2 hr hR
  intro hmax
  have hle_pos : ∀ᶠ ε in 𝓝 (0 : ℝ), S - ρ * twoDist O₁ O₂ D r R ε ≤ S - ρ * D := by
    have h0 : S - ρ * twoDist O₁ O₂ D r R 0 = S - ρ * D := by rw [twoDist_zero O₁ O₂ hD r R]
    exact hmax.mono fun ε hε => by linarith [hε, h0]
  have hle_neg : ∀ᶠ ε in 𝓝 (0 : ℝ), S - ρ * twoDist O₁ O₂ D r R (-ε) ≤ S - ρ * D :=
    (continuous_neg.tendsto (0 : ℝ)).eventually (by rw [neg_zero]; exact hle_pos)
  have hev : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), False := by
    filter_upwards [nhdsWithin_le_nhds hlt, nhdsWithin_le_nhds hle_pos,
      nhdsWithin_le_nhds hle_neg, self_mem_nhdsWithin] with ε hsum hp hm hne
    have h1 := mul_lt_mul_of_pos_left (hsum hne) hρ
    linarith
  exact (Filter.Eventually.exists hev).elim fun _ h => h

/-! ## 第三部分：连接到真实 `DiskData` / `Raw` / `Step` 两步轨长变化 -/

/-- 绕圆心逆时针旋转 `θ` 作用在 `TurnBase.point` 上恰为上轨角减 `θ`、下轨角加 `θ`。 -/
lemma rotAround_point (o : V) (r : ℝ) (i : Bool) (u θ : ℝ) :
    rotAround o θ (point o r i u) = point o r i (u + if i then -θ else θ) := by
  cases i
  · simp only [rotAround, rot2, point, Bool.false_eq_true, ↓reduceIte, Real.sin_add, Real.cos_add]
    apply Prod.ext <;> ring
  · simp only [rotAround, rot2, point, ↓reduceIte, sub_eq_add_neg, Real.sin_add, Real.cos_add,
      Real.sin_neg, Real.cos_neg]
    apply Prod.ext <;> ring

lemma ofP_xyArc_eq_point {p q : Sites} (d : DiskData p q) (i : Bool) (t : ℝ) :
    ofP (xyArc d.x d.r d.a i t) = point (center d) d.r i t := by
  cases i <;> simp [ofP, xyArc, xy, point, center, radian, Real.cos_pi_sub] <;> ring

/-- 任意 `Good` 的真实 `DiskData` 自动满足 `TurnBase.Raw`。 -/
lemma good_raw_of_disk {p q : Sites} (d : DiskData p q) (g : Good d) :
    Raw p q (center d) d.r d.u d.v where
  hr := g.1
  cut := by
    have hcos : |cos d.a| < 1 := by
      have h1 : -1 < cos d.a := by
        have := Real.strictAntiOn_cos ⟨g.2.1.le, g.2.2.le⟩ ⟨Real.pi_pos.le, le_refl π⟩ g.2.2
        simpa [Real.cos_pi] using this
      have h2 : cos d.a < 1 := by
        have := Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨g.2.1.le, g.2.2.le⟩ g.2.1
        simpa [Real.cos_zero] using this
      exact abs_lt.mpr ⟨h1, h2⟩
    simp only [center, abs_mul, abs_neg, abs_of_pos g.1]
    have := mul_lt_mul_of_pos_left hcos g.1
    linarith
  left := fun i => by
    have hr_lt : radian d.a i < π := by
      cases i <;> simp [radian] <;> linarith [g.2.1, g.2.2]
    exact ⟨by linarith [d.lo i, hr_lt], by linarith [d.order i, d.hi i, hr_lt]⟩
  right := fun i => by
    have hr_lt : radian d.a i < π := by
      cases i <;> simp [radian] <;> linarith [g.2.1, g.2.2]
    exact ⟨by linarith [d.lo i, d.order i, hr_lt], by linarith [d.hi i, hr_lt]⟩
  ord := d.order
  src := fun i => by rw [d.start i]; exact ofP_xyArc_eq_point d i (d.u i)
  dst := fun i => by rw [d.stop i]; exact ofP_xyArc_eq_point d i (d.v i)

/-- 左盘固定右门 `pm`、右盘固定左门 `pm`，分别绕真实两圆心转 `ε/r`、`ε/R`：
在 `0` 邻域内同时保持 `Raw` 并精确实现 `swapArc d₁.cost false ε` 与 `swapArc d₂.cost true ε`。 -/
theorem two_ordinary_raw_ev {p₁ pm p₂ : Sites} (d₁ : DiskData p₁ pm) (d₂ : DiskData pm p₂)
    (g₁ : Good d₁) (g₂ : Good d₂)
    (pos₁ : ∀ i, 0 < d₁.cost.rail i) (pos₂ : ∀ i, 0 < d₂.cost.rail i) :
    ∀ᶠ ε in 𝓝 (0 : ℝ),
      let u₁ : Pair := fun i => d₁.u i + if i then -(ε / d₁.r) else ε / d₁.r
      let v₂ : Pair := fun i => d₂.v i + if i then -(ε / d₂.r) else ε / d₂.r
      Raw (spin (center d₁) (ε / d₁.r) p₁) pm (center d₁) d₁.r u₁ d₁.v
      ∧ charge (swapArc d₁.cost false ε) d₁.r u₁ d₁.v
      ∧ Raw pm (spin (center d₂) (ε / d₂.r) p₂) (center d₂) d₂.r d₂.u v₂
      ∧ charge (swapArc d₂.cost true ε) d₂.r d₂.u v₂ := by
  have r₁ := good_raw_of_disk d₁ g₁
  have r₂ := good_raw_of_disk d₂ g₂
  have hu₁_lt : ∀ i, d₁.u i < d₁.v i := fun i => by
    have h : 0 < d₁.r * (d₁.v i - d₁.u i) := pos₁ i
    nlinarith [g₁.1]
  have hu₂_lt : ∀ i, d₂.u i < d₂.v i := fun i => by
    have h : 0 < d₂.r * (d₂.v i - d₂.u i) := pos₂ i
    nlinarith [g₂.1]
  have hmem₁ : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i, d₁.u i + (if i then -(ε / d₁.r) else ε / d₁.r) ∈ Set.Ioo (-π) π
      ∧ d₁.u i + (if i then -(ε / d₁.r) else ε / d₁.r) ≤ d₁.v i := by
    have h (i : Bool) : ∀ᶠ ε in 𝓝 (0 : ℝ),
        d₁.u i + (if i then -(ε / d₁.r) else ε / d₁.r) ∈ Set.Ioo (-π) π
        ∧ d₁.u i + (if i then -(ε / d₁.r) else ε / d₁.r) ≤ d₁.v i := by
      cases i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hc : Continuous (fun ε : ℝ => d₁.u false + ε / d₁.r) := by fun_prop
        have h1 := hc.continuousAt.eventually (gt_mem_nhds (show d₁.u false + 0 / d₁.r < π by simpa using (r₁.left false).2))
        have h2 := hc.continuousAt.eventually (lt_mem_nhds (show -π < d₁.u false + 0 / d₁.r by simpa using (r₁.left false).1))
        have h3 := hc.continuousAt.eventually (gt_mem_nhds (show d₁.u false + 0 / d₁.r < d₁.v false by simpa using hu₁_lt false))
        filter_upwards [h1, h2, h3] with ε a b c
        exact ⟨⟨b, a⟩, c.le⟩
      · simp only [↓reduceIte]
        have hc : Continuous (fun ε : ℝ => d₁.u true + -(ε / d₁.r)) := by fun_prop
        have h1 := hc.continuousAt.eventually (gt_mem_nhds (show d₁.u true + -(0 / d₁.r) < π by simpa using (r₁.left true).2))
        have h2 := hc.continuousAt.eventually (lt_mem_nhds (show -π < d₁.u true + -(0 / d₁.r) by simpa using (r₁.left true).1))
        have h3 := hc.continuousAt.eventually (gt_mem_nhds (show d₁.u true + -(0 / d₁.r) < d₁.v true by simpa using hu₁_lt true))
        filter_upwards [h1, h2, h3] with ε a b c
        exact ⟨⟨b, a⟩, c.le⟩
    filter_upwards [h true, h false] with ε ht hf i
    cases i <;> assumption
  have hmem₂ : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i, d₂.v i + (if i then -(ε / d₂.r) else ε / d₂.r) ∈ Set.Ioo (-π) π
      ∧ d₂.u i ≤ d₂.v i + (if i then -(ε / d₂.r) else ε / d₂.r) := by
    have h (i : Bool) : ∀ᶠ ε in 𝓝 (0 : ℝ),
        d₂.v i + (if i then -(ε / d₂.r) else ε / d₂.r) ∈ Set.Ioo (-π) π
        ∧ d₂.u i ≤ d₂.v i + (if i then -(ε / d₂.r) else ε / d₂.r) := by
      cases i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hc : Continuous (fun ε : ℝ => d₂.v false + ε / d₂.r) := by fun_prop
        have h1 := hc.continuousAt.eventually (gt_mem_nhds (show d₂.v false + 0 / d₂.r < π by simpa using (r₂.right false).2))
        have h2 := hc.continuousAt.eventually (lt_mem_nhds (show -π < d₂.v false + 0 / d₂.r by simpa using (r₂.right false).1))
        have h3 := hc.continuousAt.eventually (lt_mem_nhds (show d₂.u false < d₂.v false + 0 / d₂.r by simpa using hu₂_lt false))
        filter_upwards [h1, h2, h3] with ε a b c
        exact ⟨⟨b, a⟩, c.le⟩
      · simp only [↓reduceIte]
        have hc : Continuous (fun ε : ℝ => d₂.v true + -(ε / d₂.r)) := by fun_prop
        have h1 := hc.continuousAt.eventually (gt_mem_nhds (show d₂.v true + -(0 / d₂.r) < π by simpa using (r₂.right true).2))
        have h2 := hc.continuousAt.eventually (lt_mem_nhds (show -π < d₂.v true + -(0 / d₂.r) by simpa using (r₂.right true).1))
        have h3 := hc.continuousAt.eventually (lt_mem_nhds (show d₂.u true < d₂.v true + -(0 / d₂.r) by simpa using hu₂_lt true))
        filter_upwards [h1, h2, h3] with ε a b c
        exact ⟨⟨b, a⟩, c.le⟩
    filter_upwards [h true, h false] with ε ht hf i
    cases i <;> assumption
  filter_upwards [hmem₁, hmem₂] with ε h1 h2
  refine ⟨⟨r₁.hr, r₁.cut, fun i => (h1 i).1, r₁.right, fun i => (h1 i).2, ?_, r₁.dst⟩,
          ?_,
          ⟨r₂.hr, r₂.cut, r₂.left, fun i => (h2 i).1, fun i => (h2 i).2, r₂.src, ?_⟩,
          ?_⟩
  · intro i
    simp only [spin, ofP_toP, r₁.src i, rotAround_point]
  · intro i
    cases i <;> simp [swapArc, DiskData.cost] <;> field_simp [g₁.1.ne'] <;> ring
  · intro i
    simp only [spin, ofP_toP, r₂.dst i, rotAround_point]
  · intro i
    cases i <;> simp [swapArc, DiskData.cost] <;> field_simp [g₂.1.ne'] <;> ring

/-- 针对相邻两普通步 `s₁, s₂` 的两步平衡微扰（中门 `ℓ ↦ ℓ + ε`）。 -/
def editTwo (xs : List Step) (s₁ s₂ : Step) (ys : List Step) (ε : ℝ) : List Step :=
  xs ++ swapArc s₁ false ε :: swapArc s₂ true ε :: ys

/-- 两步平衡微扰精确保持两轨平均总长 `total`。 -/
theorem total_editTwo (xs : List Step) (s₁ s₂ : Step) (ys : List Step) (ε : ℝ) :
    total (editTwo xs s₁ s₂ ys ε) = total (xs ++ s₁ :: s₂ :: ys) := by
  simp only [editTwo, total, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
    swapArc, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  ring

/-- 若第一步到达值紧且新中门半差仍在门长内，两步平衡微扰精确保持 `price`（第二步自动抵消 `±ε`）。 -/
theorem price_editTwo (xs : List Step) (s₁ s₂ : Step) (ys : List Step) (ε : ℝ)
    (ht₁ : ∀ i, advance s₁ (finish xs (flat 0)) i = finish xs (flat 0) i + s₁.rail i)
    (hgate : |advance s₁ (finish xs (flat 0)) true - advance s₁ (finish xs (flat 0)) false + 2 * ε| ≤ s₁.gate) :
    price (editTwo xs s₁ s₂ ys ε) = price (xs ++ s₁ :: s₂ :: ys) := by
  let a := finish xs (flat 0)
  let b := advance s₁ a
  have ⟨hgl, hgr⟩ := abs_le.mp hgate
  have hadv1 : advance (swapArc s₁ false ε) a = fun i => b i + if i then ε else -ε := by
    funext i
    cases i
    · simp only [advance, swapArc, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Bool.not_false]
      have h1 : a false + (s₁.rail false - ε) = b false - ε := by linarith [ht₁ false]
      have h2 : a true + (s₁.rail true + ε) + s₁.gate = b true + ε + s₁.gate := by linarith [ht₁ true]
      rw [h1, h2, min_eq_left (by linarith)]
      ring
    · simp only [advance, swapArc, Bool.true_eq_false, ↓reduceIte, Bool.not_true]
      have h1 : a true + (s₁.rail true + ε) = b true + ε := by linarith [ht₁ true]
      have h2 : a false + (s₁.rail false - ε) + s₁.gate = b false - ε + s₁.gate := by linarith [ht₁ false]
      rw [h1, h2, min_eq_left (by linarith)]
  have hadv2 : advance (swapArc s₂ true ε) (advance (swapArc s₁ false ε) a) = advance s₂ b := by
    rw [hadv1]
    funext i
    cases i
    · simp only [advance, swapArc, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      have h1 : b false + -ε + (s₂.rail false + ε) = b false + s₂.rail false := by ring
      have h2 : b true + ε + (s₂.rail true - ε) + s₂.gate = b true + s₂.rail true + s₂.gate := by ring
      rw [h1, h2]
    · simp only [advance, swapArc, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
      have h1 : b true + ε + (s₂.rail true - ε) = b true + s₂.rail true := by ring
      have h2 : b false + -ε + (s₂.rail false + ε) + s₂.gate = b false + s₂.rail false + s₂.gate := by ring
      rw [h1, h2]
  unfold price editTwo
  rw [paste, paste]
  change min (finish ys (advance (swapArc s₂ true ε) (advance (swapArc s₁ false ε) a)) true)
    (finish ys (advance (swapArc s₂ true ε) (advance (swapArc s₁ false ε) a)) false) =
    min (finish ys (advance s₂ b) true) (finish ys (advance s₂ b) false)
  rw [hadv2]

/-- 若中门严格不饱和 `|b true - b false| < s₁.gate`，则在 `0` 的双侧邻域内同时保持 `price` 和 `total`。 -/
theorem price_editTwo_ev (xs : List Step) (s₁ s₂ : Step) (ys : List Step)
    (ht₁ : ∀ i, advance s₁ (finish xs (flat 0)) i = finish xs (flat 0) i + s₁.rail i)
    (hunsat : |advance s₁ (finish xs (flat 0)) true - advance s₁ (finish xs (flat 0)) false| < s₁.gate) :
    ∀ᶠ ε in 𝓝 (0 : ℝ),
      price (editTwo xs s₁ s₂ ys ε) = price (xs ++ s₁ :: s₂ :: ys)
      ∧ total (editTwo xs s₁ s₂ ys ε) = total (xs ++ s₁ :: s₂ :: ys) := by
  have hc : Continuous (fun ε : ℝ =>
      |advance s₁ (finish xs (flat 0)) true - advance s₁ (finish xs (flat 0)) false + 2 * ε|) := by
    fun_prop
  have hlt0 : |advance s₁ (finish xs (flat 0)) true - advance s₁ (finish xs (flat 0)) false + 2 * 0| < s₁.gate := by
    simpa using hunsat
  have hev := hc.continuousAt.eventually (gt_mem_nhds hlt0)
  filter_upwards [hev] with ε hε
  exact ⟨price_editTwo xs s₁ s₂ ys ε ht₁ hε.le, total_editTwo xs s₁ s₂ ys ε⟩

/-- 辅助：`finish zs a true + finish zs a false ≤ a true + a false + 2 * total zs`。 -/
lemma finish_sum_le (zs : List Step) (a : Pair) :
    finish zs a true + finish zs a false ≤ a true + a false + 2 * total zs := by
  induction zs generalizing a with
  | nil => simp [finish, total]
  | cons s ss ih =>
    have h1 : advance s a true ≤ a true + s.rail true := min_le_left _ _
    have h2 : advance s a false ≤ a false + s.rail false := min_le_left _ _
    have h := ih (advance s a)
    change finish ss (advance s a) true + finish ss (advance s a) false ≤
      a true + a false + 2 * ((s.rail true + s.rail false) / 2 + total ss)
    linarith

/-- 从 `StrictRun` 与平衡条件 `price = total` 导出任意步骤的两轨到达值均紧。 -/
theorem balanced_tight_at {l v : ℝ} {xs ys : List Step} {s : Step}
    (hrun : StrictRun l (xs ++ s :: ys) v)
    (hbal : price (xs ++ s :: ys) = total (xs ++ s :: ys)) :
    ∀ i, advance s (finish xs (flat 0)) i = finish xs (flat 0) i + s.rail i := by
  intro i
  apply le_antisymm (min_le_left _ _)
  by_contra hlt
  push Not at hlt
  have hsum_eq : finish (xs ++ s :: ys) (flat 0) true + finish (xs ++ s :: ys) (flat 0) false =
      2 * total (xs ++ s :: ys) := by
    have hf := flat_end hrun
    unfold price at hbal
    rw [hf, min_self] at hbal
    linarith
  have hle_pre := finish_sum_le xs (flat 0)
  have hle_post := finish_sum_le ys (advance s (finish xs (flat 0)))
  have hdrop : advance s (finish xs (flat 0)) true + advance s (finish xs (flat 0)) false <
      finish xs (flat 0) true + finish xs (flat 0) false + (s.rail true + s.rail false) := by
    change advance s (finish xs (flat 0)) i < finish xs (flat 0) i + s.rail i at hlt
    cases i
    · linarith [show advance s (finish xs (flat 0)) true ≤ finish xs (flat 0) true + s.rail true from min_le_left _ _]
    · linarith [show advance s (finish xs (flat 0)) false ≤ finish xs (flat 0) false + s.rail false from min_le_left _ _]
  have htot : total (xs ++ s :: ys) = total xs + (s.rail true + s.rail false) / 2 + total ys := by
    simp only [total, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    ring
  have hfin : finish (xs ++ s :: ys) (flat 0) = finish ys (advance s (finish xs (flat 0))) := by
    rw [paste]; rfl
  simp only [flat] at hle_pre
  rw [hfin] at hsum_eq
  linarith

/-- 对称于 `Fit.no_pair` 的双步平衡版本：原链端距 `D > 0` 且在单位链中取得得分比极大值，
若 `editTwo` 在 `±ε` 处均保持 `price`（`total` 自动不变）且分别可缩放到 `dp, dm`，则 `2 * D ≤ dp + dm`。 -/
theorem no_two_step_pair {xs ys : List Step} {s₁ s₂ : Step} {D ε e dp dm : ℝ}
    (_hD : 0 < D)
    (mx : ∀ us, StrictRun 0 us 1 → us.length = (xs ++ s₁ :: s₂ :: ys).length →
      D * DT.Penalty.score e us ≤ DT.Penalty.score e (xs ++ s₁ :: s₂ :: ys))
    (hq : 0 < DT.Penalty.score e (xs ++ s₁ :: s₂ :: ys))
    (hp_pos : price (editTwo xs s₁ s₂ ys ε) = price (xs ++ s₁ :: s₂ :: ys))
    (hp_neg : price (editTwo xs s₁ s₂ ys (-ε)) = price (xs ++ s₁ :: s₂ :: ys))
    (plus : Fits (editTwo xs s₁ s₂ ys ε) dp)
    (minus : Fits (editTwo xs s₁ s₂ ys (-ε)) dm) :
    2 * D ≤ dp + dm := by
  have cmp (δ d : ℝ) (hp : price (editTwo xs s₁ s₂ ys δ) = price (xs ++ s₁ :: s₂ :: ys))
      (hf : Fits (editTwo xs s₁ s₂ ys δ) d) :
      D * DT.Penalty.score e (xs ++ s₁ :: s₂ :: ys) ≤ d * DT.Penalty.score e (xs ++ s₁ :: s₂ :: ys) := by
    obtain ⟨hd, us, hu, eq⟩ := hf
    have hlen : us.length = (xs ++ s₁ :: s₂ :: ys).length := by
      have := congrArg List.length eq
      simpa [editTwo] using this
    have hsc : DT.Penalty.score e (editTwo xs s₁ s₂ ys δ) = DT.Penalty.score e (xs ++ s₁ :: s₂ :: ys) := by
      unfold DT.Penalty.score
      rw [hp, total_editTwo]
    have h1 : DT.Penalty.score e (xs ++ s₁ :: s₂ :: ys) = d * DT.Penalty.score e us := by
      rw [← hsc, ← eq, scaled_score us hd.le]
    have h2 : D * (d * DT.Penalty.score e us) ≤ d * DT.Penalty.score e (xs ++ s₁ :: s₂ :: ys) := by
      have hm := mul_le_mul_of_nonneg_left (mx us hu hlen) hd.le
      linarith
    rw [← h1] at h2
    exact h2
  have a := cmp ε dp hp_pos plus
  have b := cmp (-ε) dm hp_neg minus
  exact le_of_mul_le_mul_right (by linarith : (2 * D) * DT.Penalty.score e (xs ++ s₁ :: s₂ :: ys) ≤
    (dp + dm) * DT.Penalty.score e (xs ++ s₁ :: s₂ :: ys)) hq

/-- §3 普通-普通不饱和门端到端排除定理（接到真实两中心、双步 `editTwo`、平衡紧性与 `Fits`）。 -/
theorem ordinary_ordinary_unsaturated_contradiction
    {p₁ pm p₂ : Sites} (d₁ : DiskData p₁ pm) (d₂ : DiskData pm p₂)
    {xs ys : List Step} {D e : ℝ}
    (hD : 0 < D) (hx1 : 0 < d₁.x) (hord : d₁.x < d₂.x) (hx2 : d₂.x < D)
    (g₁ : Good d₁) (g₂ : Good d₂)
    (hrun : StrictRun 0 (xs ++ d₁.cost :: d₂.cost :: ys) D)
    (hbal : price (xs ++ d₁.cost :: d₂.cost :: ys) = total (xs ++ d₁.cost :: d₂.cost :: ys))
    (hunsat : |advance d₁.cost (finish xs (flat 0)) true - advance d₁.cost (finish xs (flat 0)) false| < d₁.cost.gate)
    (mx : ∀ us, StrictRun 0 us 1 → us.length = (xs ++ d₁.cost :: d₂.cost :: ys).length →
      D * DT.Penalty.score e us ≤ DT.Penalty.score e (xs ++ d₁.cost :: d₂.cost :: ys))
    (hq : 0 < DT.Penalty.score e (xs ++ d₁.cost :: d₂.cost :: ys))
    (hfit : ∀ᶠ ε in 𝓝 (0 : ℝ),
      Fits (editTwo xs d₁.cost d₂.cost ys ε) (twoDist (center d₁) (center d₂) D d₁.r d₂.r ε)) :
    False := by
  have ht₁ := balanced_tight_at hrun hbal
  have hp_ev := price_editTwo_ev xs d₁.cost d₂.cost ys ht₁ hunsat
  have hp_neg_ev : ∀ᶠ ε in 𝓝 (0 : ℝ),
      price (editTwo xs d₁.cost d₂.cost ys (-ε)) = price (xs ++ d₁.cost :: d₂.cost :: ys) :=
    (continuous_neg.tendsto (0 : ℝ)).eventually (by rw [neg_zero]; exact hp_ev.mono fun _ h => h.1)
  have hfit_neg_ev : ∀ᶠ ε in 𝓝 (0 : ℝ),
      Fits (editTwo xs d₁.cost d₂.cost ys (-ε)) (twoDist (center d₁) (center d₂) D d₁.r d₂.r (-ε)) :=
    (continuous_neg.tendsto (0 : ℝ)).eventually (by rw [neg_zero]; exact hfit)
  have hd_lt := twoDist_finite_diff_lt (center d₁) (center d₂) hx1 hord hx2 g₁.1 g₂.1
  have hev : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), False := by
    filter_upwards [nhdsWithin_le_nhds hp_ev, nhdsWithin_le_nhds hp_neg_ev,
      nhdsWithin_le_nhds hfit, nhdsWithin_le_nhds hfit_neg_ev,
      nhdsWithin_le_nhds hd_lt, self_mem_nhdsWithin] with ε hpp hpm hfp hfm hlt hne
    have hge := no_two_step_pair hD mx hq hpp.1 hpm hfp hfm
    linarith [hlt hne]
  exact (Filter.Eventually.exists hev).elim fun _ h => h

#print axioms finite_diff_lt_of_second_deriv_neg
#print axioms hasDerivAt_twoDist_zero
#print axioms hasDerivAt_deriv_twoDist_zero
#print axioms cauchy_gap_pos
#print axioms cauchy_second_deriv_neg
#print axioms twoDist_second_deriv_neg
#print axioms tendsto_twoDist_second_diff
#print axioms twoDist_finite_diff_lt
#print axioms not_isLocalMax_balanced_score
#print axioms good_raw_of_disk
#print axioms two_ordinary_raw_ev
#print axioms total_editTwo
#print axioms price_editTwo_ev
#print axioms balanced_tight_at
#print axioms no_two_step_pair
#print axioms ordinary_ordinary_unsaturated_contradiction

end
end DT.Lean18R
