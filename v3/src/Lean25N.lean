import Lean23Q

open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23Q
open scoped RealInnerProductSpace Classical

namespace DT.Lean25N
noncomputable section

/-! # Lean25N：`p.turn` 对 `p.rw0` 的完整闭合（`W = p.pool`，无额外前提）

本模块独立验证 Round 25 **N 组**任务，对任意 `p : Plan` 完整证明：
`theorem tiles_turn_rw0 (p : Plan) : Tiles p.built p.pool p.turn p.rw0`

证明结构：
1. **初等三角与 `coeffW0` 严格有理界**：自包含 Taylor 不等式与 `coeffW0` 的统一/分段界（尾段 `l ≥ 39` 常数 `0.03732465121249752`）。
2. **`p.turn` 与 `p.rw0` 的无条件参数包围与几何恒等式**：经 `p.bounds (DT.Radial21.realized p)` 与 `Lean20D.ideal_domains p.ideal` 导出 `p.low, p.high, α = p.high + 0.054, μ = p.m / p.R, τ₀ = 0.381308 * μ` 的紧有理包围，以及单位圆坐标下的精确距离与阻挡比值恒等式。
3. **锚点 `q = p.exitSite`（`t = 0`）**：`turn_vs_exitSite`——直接利用同圆 `p.built.F (.right 0) = p.face` 的 `circleArcTag`。
4. **端点 `x = p.botSite`（`θ = p.low`）**：`botSite_vs_rw0`——对所有 `l : ℕ`，以 `p.W, switchArcPt p.O p.R 0 ∈ p.pool` 通过精确的 `Four p.pool` 阻挡（利用三点共圆使 `inc` 退化为 `turn * (‖q‖² - R²)`）。
5. **全部 `l ≥ 1`（含全部无穷尾部 `l ≥ 39`）**：`turn_vs_rw0_ge1`——统一阈值 `r₀ = 1.0865`（无 `interval_cases`、无有限/尾部切分）：
   - `s = 0`：锚点标签 `≤` 距离；
   - `0 < s ≤ 1.0865 * τ`：标签差 `≤` 弦长（`l = 1` 负差情形单独 3 行闭合）；
   - `1.0865 * τ < s ≤ 0.04`：前驱保护点 `q_{l-1} ∈ p.pool` 经 `Lean23Q.turn_no_support_of_witness_ratio` 严格阻挡；
   - `0.04 < s < p.high - p.low`：外法向内积严格为负，经 `Lean23Q.turn_no_support_neg_pool` 排除。
   并单独暴露尾段推论 `turn_vs_rw0_tail`（`l ≥ 39`）。
6. **首点 `l = 0`**：`turn_vs_rw0_l0`——
   - `s = 0`：锚点标签 `≤` 距离；
   - `0 < s ≤ 0.001109`：标签差 `≤` 弦长；
   - `0.001109 < s ≤ 0.04`：以真实挡点 `p.extra 1 ∈ p.pool` 经 `μ` 因子精确抵消后的比值不等式与 `Lean23Q.turn_no_support_of_witness_ratio` 严格阻挡；
   - `0.04 < s < p.high - p.low`：外法向内积严格为负。
7. **总定理**：`tiles_turn_rw0 (p : Plan) : Tiles p.built p.pool p.turn p.rw0`。
-/

/-! ## 1. 初等三角、向量与 `coeffW0` 有理界 -/

private lemma v0 (x y : ℝ) : vec2 x y 0 = x := by simp [vec2]
private lemma v1 (x y : ℝ) : vec2 x y 1 = y := by simp [vec2]

private lemma sin_ge_sub_cube {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ sin x := by
  let f : ℝ → ℝ := fun t => sin t - (t - t ^ 3 / 6)
  let f' : ℝ → ℝ := fun t => cos t - (1 - t ^ 2 / 2)
  have hf_deriv : ∀ t, HasDerivAt f (f' t) t := fun t => by
    have h1 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6) (1 - t ^ 2 / 2) t := by
      have hp : HasDerivAt (fun u : ℝ => u ^ 3 / 6) (3 * t ^ 2 / 6) t := by
        simpa using (hasDerivAt_pow 3 t).div_const (6 : ℝ)
      have hs := (hasDerivAt_id t).sub hp
      exact hs.congr_deriv (by ring)
    exact (Real.hasDerivAt_sin t).sub h1
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hf_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt)
      (fun t _ => by
        rw [(hf_deriv t).deriv]
        have := Real.one_sub_sq_div_two_le_cos (x := t)
        unfold f'; linarith)
  have h0 : f 0 ≤ f x := hmono (by simp) hx hx
  simp only [f, sin_zero] at h0; linarith

private lemma cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f : ℝ → ℝ := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - cos t
  let f' : ℝ → ℝ := fun t => -(t - t ^ 3 / 6) + sin t
  have hf_deriv : ∀ t, HasDerivAt f (f' t) t := fun t => by
    have h1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24) (-(t - t ^ 3 / 6)) t := by
      have h2 := ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const (2 : ℝ))).add
        ((hasDerivAt_pow 4 t).div_const (24 : ℝ))
      exact h2.congr_deriv (by norm_num; ring)
    have h3 := h1.sub (Real.hasDerivAt_cos t)
    exact h3.congr_deriv (by unfold f'; ring)
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hf_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hf_deriv t).deriv]
        have := sin_ge_sub_cube (show 0 ≤ t from (interior_Ici (a := (0 : ℝ)) ▸ ht).le)
        unfold f'; linarith)
  have h0 : f 0 ≤ f x := hmono (by simp) hx hx
  simp only [f, cos_zero] at h0; linarith

private lemma sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f : ℝ → ℝ := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - sin t
  let f' : ℝ → ℝ := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - cos t
  have hf_deriv : ∀ t, HasDerivAt f (f' t) t := fun t => by
    have h1 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6 + u ^ 5 / 120) (1 - t ^ 2 / 2 + t ^ 4 / 24) t := by
      have h2 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6) (1 - t ^ 2 / 2) t := by
        have hp : HasDerivAt (fun u : ℝ => u ^ 3 / 6) (3 * t ^ 2 / 6) t := by
          simpa using (hasDerivAt_pow 3 t).div_const (6 : ℝ)
        exact ((hasDerivAt_id t).sub hp).congr_deriv (by ring)
      have h3 : HasDerivAt (fun u : ℝ => u ^ 5 / 120) (5 * t ^ 4 / 120) t := by
        simpa using (hasDerivAt_pow 5 t).div_const (120 : ℝ)
      exact (h2.add h3).congr_deriv (by ring)
    exact h1.sub (Real.hasDerivAt_sin t)
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hf_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hf_deriv t).deriv]
        have := cos_le_taylor4 (show 0 ≤ t from (interior_Ici (a := (0 : ℝ)) ▸ ht).le)
        unfold f'; linarith)
  have h0 : f 0 ≤ f x := hmono (by simp) hx hx
  simp only [f, sin_zero] at h0; linarith

private lemma cos_ge_taylor6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ cos x := by
  let f : ℝ → ℝ := fun t => cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)
  let f' : ℝ → ℝ := fun t => -sin t + (t - t ^ 3 / 6 + t ^ 5 / 120)
  have hf_deriv : ∀ t, HasDerivAt f (f' t) t := fun t => by
    have h1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720)
        (-(t - t ^ 3 / 6 + t ^ 5 / 120)) t := by
      have h2 := (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const (2 : ℝ))).add
        ((hasDerivAt_pow 4 t).div_const (24 : ℝ))).sub ((hasDerivAt_pow 6 t).div_const (720 : ℝ))
      exact h2.congr_deriv (by norm_num; ring)
    have h3 := (Real.hasDerivAt_cos t).sub h1
    exact h3.congr_deriv (by unfold f'; ring)
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hf_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hf_deriv t).deriv]
        have := sin_le_taylor5 (show 0 ≤ t from (interior_Ici (a := (0 : ℝ)) ▸ ht).le)
        unfold f'; linarith)
  have h0 : f 0 ≤ f x := hmono (by simp) hx hx
  simp only [f, cos_zero] at h0; linarith

private lemma one_sub_cos_ge {s : ℝ} (hs : 0 ≤ s) :
    s ^ 2 / 2 - s ^ 4 / 24 ≤ 1 - cos s := by
  linarith [cos_le_taylor4 hs]

private lemma inner_unitVec_unitVec (a b : ℝ) :
    ⟪unitVec a, unitVec b⟫ = cos (a - b) := by
  rw [dot2]
  simp only [unitVec, v0, v1, Real.cos_sub]

private lemma norm_unitVec_sq (a : ℝ) : ‖unitVec a‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, inner_unitVec_unitVec, sub_self, cos_zero]

private lemma norm_unitVec_sub_sq (a b : ℝ) :
    ‖unitVec a - unitVec b‖ ^ 2 = 2 - 2 * cos (a - b) := by
  rw [norm_sub_sq_real, norm_unitVec_sq, norm_unitVec_sq, inner_unitVec_unitVec]
  ring

private lemma list_getD_le_of_forall {l : List ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ x ∈ l, x ≤ b) (n : ℕ) : l.getD n 0 ≤ b := by
  induction l generalizing n with
  | nil => simpa using hb
  | cons a t ih =>
    cases n with
    | zero => exact h a (by simp)
    | succ k => exact ih (fun x hx => h x (by simp [hx])) k

private lemma list_getD_ge_of_forall {l : List ℝ} {b : ℝ} (hb : b ≤ 0)
    (h : ∀ x ∈ l, b ≤ x) (n : ℕ) : b ≤ l.getD n 0 := by
  induction l generalizing n with
  | nil => simpa using hb
  | cons a t ih =>
    cases n with
    | zero => exact h a (by simp)
    | succ k => exact ih (fun x hx => h x (by simp [hx])) k

lemma coeffW0_zero : coeffW0 0 = (-0.19917340968779884 : ℝ) := by
  unfold coeffW0; norm_num

lemma coeffW0_one : coeffW0 1 = (-0.055093320351248906 : ℝ) := by
  unfold coeffW0; norm_num

lemma coeffW0_tail_eq {n : ℕ} (hn : 39 ≤ n) :
    coeffW0 n = (0.03732465121249752 : ℝ) := by
  have hm : min n 45 ∈ Icc 39 45 := ⟨by omega, by omega⟩
  unfold coeffW0
  have := hm.1; have := hm.2
  interval_cases h : min n 45 <;> norm_num

lemma coeffW0_le_max (n : ℕ) : coeffW0 n ≤ (0.047937 : ℝ) := by
  unfold coeffW0
  exact list_getD_le_of_forall (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num) _

lemma coeffW0_ge_neg02 (n : ℕ) : (-0.2 : ℝ) ≤ coeffW0 n := by
  unfold coeffW0
  exact list_getD_ge_of_forall (by norm_num) (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num) _

lemma coeffW0_ge_zero_of_ge2 {n : ℕ} (hn : 2 ≤ n) : 0 ≤ coeffW0 n := by
  by_cases h45 : n ≤ 45
  · unfold coeffW0; rw [min_eq_left h45]
    interval_cases n <;> norm_num
  · rw [coeffW0_tail_eq (by omega)]; norm_num

lemma coeffW0_abs_le_one (n : ℕ) : |coeffW0 n| ≤ 1 := by
  rw [abs_le]
  exact ⟨by linarith [coeffW0_ge_neg02 n], by linarith [coeffW0_le_max n]⟩

lemma coeffW0_ge_of_ge1 {n : ℕ} (hn : 1 ≤ n) : (-0.0551 : ℝ) ≤ coeffW0 n := by
  rcases hn.eq_or_lt with rfl | h2
  · rw [coeffW0_one]; norm_num
  · linarith [coeffW0_ge_zero_of_ge2 h2]

/-! ## 2. 几何恒等式、`p.pool` 成员与无条件参数包围 -/

private lemma switchArcPt_high_eq_W (p : Plan) :
    switchArcPt p.O p.R p.high = p.W := by
  unfold switchArcPt Plan.W Plan.high Plan.O Plan.R Plan.H Plan.α
  unfold swW swO swR switchExit
  rfl

private lemma switchArcLabel_high_eq_hw (p : Plan) :
    switchArcLabel (p.v p.G) p.R p.G p.B p.high = p.hw := by
  unfold switchArcLabel Plan.hw switchExitLabel Plan.high Plan.H
  have hH : hOf p.G p.B = -p.G - p.B + switchA p.B := p.pars.hH_eq
  rw [hH]; unfold Plan.α; ring

private lemma switchArcLabel_sub_hw (p : Plan) (s : ℝ) :
    switchArcLabel (p.v p.G) p.R p.G p.B (p.high - s) = p.hw - p.R * s := by
  have hh := switchArcLabel_high_eq_hw p
  unfold switchArcLabel at hh ⊢
  linarith

private lemma rw0_guard_mem_pool (p : Plan) (l : ℕ) :
    (guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l).1 ∈ p.pool := by
  apply T0_subset_pool p
  refine ⟨guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l, ?_, rfl⟩
  exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr ⟨l, rfl⟩))))

private lemma extra_mem_pool (p : Plan) (i : Fin 6) :
    (p.extra i).1 ∈ p.pool := by
  apply T0_subset_pool p
  refine ⟨p.extra i, ?_, rfl⟩
  exact Or.inr (Or.inr ⟨i, rfl⟩)

private lemma turn_pt_mem_pool (p : Plan) {θ : ℝ} (hθ : θ ∈ Icc p.low p.high) :
    switchArcPt p.O p.R θ ∈ p.pool := by
  apply T0_subset_pool p
  refine ⟨(switchArcPt p.O p.R θ, switchArcLabel (p.v p.G) p.R p.G p.B θ), ?_, rfl⟩
  exact Or.inl (Or.inl (Or.inl ⟨θ, hθ, rfl⟩))

private lemma m_pos (p : Plan) : 0 < p.m := by
  have hb := p.bounds (DT.Radial21.realized p)
  linarith [hb.ml]

private lemma plan_turn_bounds (p : Plan) :
    let ang := p.high + 0.054
    let μ := p.m / p.R
    let τ0 := 0.381308 * μ
    (-0.996160817 : ℝ) ≤ p.low ∧ p.low ≤ (-0.996160765 : ℝ) ∧
    (0.369628959 : ℝ) ≤ p.high ∧ p.high ≤ (0.369629018 : ℝ) ∧
    (0.423628959 : ℝ) ≤ ang ∧ ang ≤ (0.423629018 : ℝ) ∧
    (0.9116031 : ℝ) ≤ cos ang ∧ cos ang ≤ (0.9116033 : ℝ) ∧
    (0.4110712 : ℝ) ≤ sin ang ∧ sin ang ≤ (0.4110715 : ℝ) ∧
    (0.001282429 : ℝ) ≤ μ ∧ μ ≤ (0.001282515 : ℝ) ∧
    (0.000489000 : ℝ) ≤ τ0 ∧ τ0 ≤ (0.000489034 : ℝ) := by
  have d := DT.Lean20D.ideal_domains p.ideal
  have hb := p.bounds (DT.Radial21.realized p)
  have hG : (-283907638 : ℝ) / 10 ^ 9 ≤ p.G ∧ p.G ≤ (-283907612 : ℝ) / 10 ^ 9 := by
    have h := d.1; unfold gTIv Iv.mem GGZ RTIGHTZ SR S at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hB : (712253153 : ℝ) / 10 ^ 9 ≤ p.B ∧ p.B ≤ (712253179 : ℝ) / 10 ^ 9 := by
    have h := d.2.1; unfold bTIv Iv.mem BBZ RTIGHTZ SR S at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hα : (29358274 : ℝ) / 10 ^ 9 ≤ p.α ∧ p.α ≤ (29358279 : ℝ) / 10 ^ 9 := by
    have h := d.2.2.1; unfold aTIv Iv.mem SR S at h; norm_num at h
    exact ⟨by change (29358274 : ℝ) / 10 ^ 9 ≤ switchA p.B; linarith only [h.1],
      by change switchA p.B ≤ (29358279 : ℝ) / 10 ^ 9; linarith only [h.2]⟩
  have hH : (-398987292 : ℝ) / 10 ^ 9 ≤ p.H ∧ p.H ≤ (-398987238 : ℝ) / 10 ^ 9 := by
    have h := d.2.2.2.1; unfold hTIv Iv.mem SR S at h; norm_num at h
    exact ⟨by change (-398987292 : ℝ) / 10 ^ 9 ≤ hOf p.G p.B; linarith only [h.1],
      by change hOf p.G p.B ≤ (-398987238 : ℝ) / 10 ^ 9; linarith only [h.2]⟩
  have hlow_lo : (-0.996160817 : ℝ) ≤ p.low := by unfold Plan.low; linarith
  have hlow_hi : p.low ≤ (-0.996160765 : ℝ) := by unfold Plan.low; linarith
  have hhigh_lo : (0.369628959 : ℝ) ≤ p.high := by unfold Plan.high; linarith
  have hhigh_hi : p.high ≤ (0.369629018 : ℝ) := by unfold Plan.high; linarith
  have hang_lo : (0.423628959 : ℝ) ≤ p.high + 0.054 := by linarith
  have hang_hi : p.high + 0.054 ≤ (0.423629018 : ℝ) := by linarith
  have hcos_box : DT.Lean20D.QBox.mem ⟨9116031 / 10 ^ 7, 9116033 / 10 ^ 7⟩ (cos (p.high + 0.054)) :=
    DT.Lean20D.cos_mem_of_pos_Icc ⟨hang_lo, hang_hi⟩ (by norm_num) (by linarith [pi_gt_three])
      (by unfold DT.Lean18N.cosLo10'; norm_num)
      (by unfold DT.Lean18N.cosHi12' DT.Lean18N.cosLo10'; norm_num)
  have hsin_box : DT.Lean20D.QBox.mem ⟨4110712 / 10 ^ 7, 4110715 / 10 ^ 7⟩ (sin (p.high + 0.054)) :=
    DT.Lean20D.sin_mem_of_pos_Icc ⟨hang_lo, hang_hi⟩ (by norm_num) (by linarith [pi_gt_three])
      (by unfold DT.Lean18N.sinHi11'; norm_num)
      (by unfold DT.Lean18N.sinLo11'; norm_num)
  have hcos_lo : (0.9116031 : ℝ) ≤ cos (p.high + 0.054) := by
    have h := hcos_box.1; push_cast at h; linarith only [h]
  have hcos_hi : cos (p.high + 0.054) ≤ (0.9116033 : ℝ) := by
    have h := hcos_box.2; push_cast at h; linarith only [h]
  have hsin_lo : (0.4110712 : ℝ) ≤ sin (p.high + 0.054) := by
    have h := hsin_box.1; push_cast at h; linarith only [h]
  have hsin_hi : sin (p.high + 0.054) ≤ (0.4110715 : ℝ) := by
    have h := hsin_box.2; push_cast at h; linarith only [h]
  have hm := hb.mm
  have hr := hb.rr
  norm_num [DT.Lean20D.QBox.mem, DT.Lean20D.mBox, DT.Lean20D.rStarBox] at hm hr
  have hR_pos := p.rpos
  have hmu_lo : (0.001282429 : ℝ) ≤ p.m / p.R := (le_div_iff₀ hR_pos).mpr (by linarith)
  have hmu_hi : p.m / p.R ≤ (0.001282515 : ℝ) := (div_le_iff₀ hR_pos).mpr (by linarith)
  exact ⟨hlow_lo, hlow_hi, hhigh_lo, hhigh_hi, hang_lo, hang_hi, hcos_lo, hcos_hi,
    hsin_lo, hsin_hi, hmu_lo, hmu_hi, by linarith, by linarith⟩

/-- 守护点 `q_l` 在以 `p.O` 为圆心、半径 `p.R` 的圆周尺度下的位置展开与距离平方恒等式。 -/
private lemma guard_pt_eq (p : Plan) (l : ℕ) :
    let t := 0.381308 * p.m * ((1.18 : ℝ) ^ l)⁻¹
    (guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l).1 =
      p.W + t • unitVec (-0.054) := rfl

private lemma guard_norm_sq_sub_R_sq (p : Plan) (l : ℕ) :
    let τ := 0.381308 * (p.m / p.R) * ((1.18 : ℝ) ^ l)⁻¹
    let q := (guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l).1
    dist p.O q ^ 2 - p.R ^ 2 = p.R ^ 2 * (2 * τ * cos (p.high + 0.054) + τ ^ 2) := by
  intro τ q
  have hR_pos := p.rpos
  have hq_vec : q - p.O = p.R • (unitVec p.high + τ • unitVec (-0.054)) := by
    have hW := switchArcPt_high_eq_W p
    have hg := guard_pt_eq p l
    change (guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l).1 - p.O = _
    rw [hg, ← hW]; unfold switchArcPt
    have ht : p.R * τ = 0.381308 * p.m * ((1.18 : ℝ) ^ l)⁻¹ := by
      unfold τ; field_simp [hR_pos.ne']
    rw [smul_add, smul_smul, ht]; abel
  rw [dist_comm, dist_eq_norm, hq_vec, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mul_pow]
  have hns : ‖unitVec p.high + τ • unitVec (-0.054)‖ ^ 2 =
      1 + 2 * τ * cos (p.high + 0.054) + τ ^ 2 := by
    rw [norm_add_sq_real, norm_unitVec_sq, real_inner_smul_right, inner_unitVec_unitVec,
      norm_smul, Real.norm_eq_abs, mul_pow, norm_unitVec_sq, sq_abs,
      show p.high - (-0.054 : ℝ) = p.high + 0.054 by ring]
    ring
  rw [hns]; ring

private lemma guard_strict_outside (p : Plan) (l : ℕ) :
    p.R < dist p.O (guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l).1 := by
  have hb := plan_turn_bounds p
  have hτ_pos : 0 < 0.381308 * (p.m / p.R) * ((1.18 : ℝ) ^ l)⁻¹ := by
    have hR := p.rpos; have hm := m_pos p; positivity
  have hcos_pos : 0 < cos (p.high + 0.054) := by linarith [hb.2.2.2.2.2.2.1]
  have hsq : p.R ^ 2 < dist p.O (guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l).1 ^ 2 := by
    have heq := guard_norm_sq_sub_R_sq p l
    dsimp only at heq
    have hpos : 0 < p.R ^ 2 * (2 * (0.381308 * (p.m / p.R) * ((1.18 : ℝ) ^ l)⁻¹) *
        cos (p.high + 0.054) + (0.381308 * (p.m / p.R) * ((1.18 : ℝ) ^ l)⁻¹) ^ 2) := by
      have : 0 < p.R ^ 2 := sq_pos_of_pos p.rpos
      have hmid : 0 < 2 * (0.381308 * (p.m / p.R) * ((1.18 : ℝ) ^ l)⁻¹) *
          cos (p.high + 0.054) + (0.381308 * (p.m / p.R) * ((1.18 : ℝ) ^ l)⁻¹) ^ 2 := by
        nlinarith only [hτ_pos, hcos_pos]
      exact mul_pos this hmid
    linarith
  nlinarith [dist_nonneg (x := p.O) (y := (guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l).1), p.rpos]

private lemma guard_inner_eq (p : Plan) (s : ℝ) (l : ℕ) :
    let τ := 0.381308 * (p.m / p.R) * ((1.18 : ℝ) ^ l)⁻¹
    let pt := switchArcPt p.O p.R (p.high - s)
    let q := (guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l).1
    ⟪pt - p.O, q - pt⟫ = p.R ^ 2 * ((cos s - 1) + τ * cos (p.high + 0.054 - s)) := by
  intro τ pt q
  have hR_pos := p.rpos
  have hp_vec : pt - p.O = p.R • unitVec (p.high - s) := by
    unfold pt switchArcPt; abel
  have hq_vec : q - pt = p.R • ((unitVec p.high - unitVec (p.high - s)) + τ • unitVec (-0.054)) := by
    have hW := switchArcPt_high_eq_W p
    have hg := guard_pt_eq p l
    change (guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l).1 - switchArcPt p.O p.R (p.high - s) = _
    rw [hg, ← hW]; unfold switchArcPt
    have ht : p.R * τ = 0.381308 * p.m * ((1.18 : ℝ) ^ l)⁻¹ := by
      unfold τ; field_simp [hR_pos.ne']
    rw [smul_add, smul_sub, smul_smul, ht]; abel
  rw [hp_vec, hq_vec, real_inner_smul_left, real_inner_smul_right,
    inner_add_right, inner_sub_right, real_inner_smul_right,
    inner_unitVec_unitVec, inner_unitVec_unitVec, inner_unitVec_unitVec,
    show p.high - s - p.high = -s by ring, cos_neg, sub_self, cos_zero,
    show p.high - s - (-0.054 : ℝ) = p.high + 0.054 - s by ring]
  ring

private lemma guard_dist_sq_eq (p : Plan) (s : ℝ) (l : ℕ) :
    let τ := 0.381308 * (p.m / p.R) * ((1.18 : ℝ) ^ l)⁻¹
    let pt := switchArcPt p.O p.R (p.high - s)
    let q := (guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l).1
    dist pt q ^ 2 =
      p.R ^ 2 * (2 * (1 - cos s) + 2 * τ * (cos (p.high + 0.054) - cos (p.high + 0.054 - s)) + τ ^ 2) := by
  intro τ pt q
  have hR_pos := p.rpos
  have hvec : q - pt = p.R • ((unitVec p.high - unitVec (p.high - s)) + τ • unitVec (-0.054)) := by
    have hW := switchArcPt_high_eq_W p
    have hg := guard_pt_eq p l
    change (guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l).1 - switchArcPt p.O p.R (p.high - s) = _
    rw [hg, ← hW]; unfold switchArcPt
    have ht : p.R * τ = 0.381308 * p.m * ((1.18 : ℝ) ^ l)⁻¹ := by
      unfold τ; field_simp [hR_pos.ne']
    rw [smul_add, smul_sub, smul_smul, ht]; abel
  rw [dist_comm, dist_eq_norm, hvec, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mul_pow]
  have hns : ‖(unitVec p.high - unitVec (p.high - s)) + τ • unitVec (-0.054)‖ ^ 2 =
      2 * (1 - cos s) + 2 * τ * (cos (p.high + 0.054) - cos (p.high + 0.054 - s)) + τ ^ 2 := by
    rw [norm_add_sq_real, norm_unitVec_sub_sq, real_inner_smul_right, inner_sub_left,
      inner_unitVec_unitVec, inner_unitVec_unitVec,
      norm_smul, Real.norm_eq_abs, mul_pow, norm_unitVec_sq, sq_abs,
      show p.high - (p.high - s) = s by ring,
      show p.high - (-0.054 : ℝ) = p.high + 0.054 by ring,
      show p.high - s - (-0.054 : ℝ) = p.high + 0.054 - s by ring]
    ring
  rw [hns]

/-- 大弧长区（`0.04 ≤ s ≤ p.high - p.low`）外法向内积严格为负，直接对所有 `l : ℕ` 排支撑。 -/
private lemma guard_no_support_large_s (p : Plan) (l : ℕ) {s : ℝ}
    (hs_lo : (0.04 : ℝ) ≤ s) (hs_hi : s < p.high - p.low) {v : P} {a : ℝ} :
    ¬ Support p.pool (switchArcPt p.O p.R (p.high - s))
        (guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l).1 a v := by
  have hb := plan_turn_bounds p
  have hθ : p.high - s ∈ Ioo p.low p.high := ⟨by linarith, by linarith⟩
  have hτ_le : 0.381308 * (p.m / p.R) * ((1.18 : ℝ) ^ l)⁻¹ ≤ (0.00049 : ℝ) := by
    have h1 : (1 : ℝ) ≤ (1.18 : ℝ) ^ l := one_le_pow₀ (by norm_num)
    have h2 : ((1.18 : ℝ) ^ l)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    have hτ0_nn : 0 ≤ 0.381308 * (p.m / p.R) := by linarith [hb.2.2.2.2.2.2.2.2.2.2.2.2.1]
    calc 0.381308 * (p.m / p.R) * ((1.18 : ℝ) ^ l)⁻¹
        ≤ 0.381308 * (p.m / p.R) * 1 := mul_le_mul_of_nonneg_left h2 hτ0_nn
      _ ≤ 0.00049 := by linarith [hb.2.2.2.2.2.2.2.2.2.2.2.2.2]
  have hcos_dec : cos s ≤ cos 0.04 :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨by norm_num, by linarith [pi_gt_three]⟩
      ⟨by linarith, by linarith [hb.1, hb.2.2.2.1, pi_gt_three]⟩ hs_lo
  have hcos04 : cos (0.04 : ℝ) ≤ 1 - (0.04 : ℝ) ^ 2 / 2 + (0.04 : ℝ) ^ 4 / 24 :=
    cos_le_taylor4 (by norm_num)
  have hneg : ⟪(guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l).1 -
      switchArcPt p.O p.R (p.high - s),
      switchArcPt p.O p.R (p.high - s) - p.O⟫ < 0 := by
    rw [real_inner_comm, guard_inner_eq p s l]
    have hR2 : 0 < p.R ^ 2 := sq_pos_of_pos p.rpos
    have hcos_le1 : cos (p.high + 0.054 - s) ≤ 1 := Real.cos_le_one _
    have hτ_nn : 0 ≤ 0.381308 * (p.m / p.R) * ((1.18 : ℝ) ^ l)⁻¹ := by
      have hR := p.rpos; have hm := m_pos p; positivity
    have hin : (cos s - 1) + 0.381308 * (p.m / p.R) * ((1.18 : ℝ) ^ l)⁻¹ *
        cos (p.high + 0.054 - s) < 0 := by nlinarith
    exact mul_neg_of_pos_of_neg hR2 hin
  exact turn_no_support_neg_pool p hθ (guard_strict_outside p l) hneg

/-! ## 3. 锚点 `q = p.exitSite`（`t = 0`）与角点 `x = p.botSite`（`θ = p.low`） -/

/-- `p.turn` 对 `p.exitSite`（`t = 0`）：直接由同圆 `p.built.F (.right 0) = p.face` 的 `circleArcTag` 闭合。 -/
theorem turn_vs_exitSite (p : Plan) :
    ∀ x ∈ p.turn, Agrees p.built p.pool x p.exitSite := by
  rintro _ ⟨θ, hθ, rfl⟩ s v _ hlt
  have hθ_lt : θ < p.high := by
    rcases hθ.2.eq_or_lt with rfl | h
    · exfalso
      have hp := switchArcPt_high_eq_W p
      have hl := switchArcLabel_high_eq_hw p
      simp only [Plan.exitSite, hp, hl, dist_self, sub_self, abs_zero] at hlt
      exact lt_irrefl 0 hlt
    · exact h
  have hW_eq : p.exitSite.1 = switchArcPt p.O p.R p.high := (switchArcPt_high_eq_W p).symm
  have hne : switchArcPt p.O p.R θ ≠ p.exitSite.1 := by
    intro heq
    rw [hW_eq] at heq
    have hinj := switchArcPt_injOn p.rpos (show p.high - p.low < 2 * π by linarith [p.corners.2.2, p.corners.2.1])
      hθ ⟨p.corners.1.le, le_rfl⟩ heq
    linarith
  have harc : (p.built.F (.right 0)).atAngle '' Icc (p.built.l (.right 0)) (p.built.r (.right 0)) =
      p.face.atAngle '' Icc p.low p.high := by
    have h := realConfig_arc_Icc_right p.built 0
    have he : simIter p.built.E p.built.k 0 '' (p.built.F₀.atAngle '' Icc p.built.l₀ p.built.r₀) =
        p.face.atAngle '' Icc p.low p.high := by
      have hid : simIter p.built.E p.built.k 0 = id := by funext z; exact simIter_zero _ _ z
      rw [hid, Set.image_id]; rfl
    exact h.trans he
  have hp_mem : switchArcPt p.O p.R θ ∈ (p.built.F (.right 0)).atAngle '' Icc (p.built.l (.right 0)) (p.built.r (.right 0)) := by
    rw [harc]; exact ⟨θ, hθ, DT.Lean15G.switchCircleChart_atAngle p.O p.rpos θ⟩
  have hq_mem : p.exitSite.1 ∈ (p.built.F (.right 0)).atAngle '' Icc (p.built.l (.right 0)) (p.built.r (.right 0)) := by
    rw [harc, hW_eq]; exact ⟨p.high, ⟨p.corners.1.le, le_rfl⟩, DT.Lean15G.switchCircleChart_atAngle p.O p.rpos p.high⟩
  obtain ⟨a, ha, hae⟩ := hp_mem
  obtain ⟨c, hc, hce⟩ := hq_mem
  have hac : a ≠ c := by
    intro e; apply hne; rw [← hae, ← hce, e]
  exact ⟨hne, Or.inr (Or.inr (Or.inl ⟨0, a, c, ha, hc, hac, hae.symm, hce.symm⟩))⟩

/-- 换向圆底端点 `p.botSite`（`θ = p.low`）对整条 `p.rw0`：
    - `t = 0`：调用 `turn_vs_exitSite`；
    - `l : ℕ`：以 `a = p.W, b = switchArcPt p.O p.R 0 ∈ p.pool` 给出精确 `Four p.pool` 阻挡。 -/
theorem botSite_vs_rw0 (p : Plan) :
    ∀ y ∈ p.rw0,
      Agrees p.built p.pool (switchArcPt p.O p.R p.low, switchArcLabel (p.v p.G) p.R p.G p.B p.low) y := by
  have hb := plan_turn_bounds p
  have hlow_lt0 : p.low < 0 := by linarith [hb.2.1]
  have h0_lt_high : 0 < p.high := by linarith [hb.2.2.1]
  have hlow_mem : p.low ∈ Icc p.low p.high := ⟨le_rfl, p.corners.1.le⟩
  have h0_mem : (0 : ℝ) ∈ Icc p.low p.high := ⟨hlow_lt0.le, h0_lt_high.le⟩
  have hhigh_mem : p.high ∈ Icc p.low p.high := ⟨p.corners.1.le, le_rfl⟩
  intro y hy
  have hy' : y = p.exitSite ∨
      ∃ l : ℕ, guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l = y := hy
  rcases hy' with rfl | ⟨l, rfl⟩
  · exact turn_vs_exitSite p _ ⟨p.low, hlow_mem, rfl⟩
  · intro s v hsup _
    exfalso
    apply excludes_four hsup
    let pt := switchArcPt p.O p.R p.low
    let a := p.W
    let b := switchArcPt p.O p.R 0
    let q := (guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l).1
    let τ := 0.381308 * (p.m / p.R) * ((1.18 : ℝ) ^ l)⁻¹
    have hR_pos := p.rpos
    have hR2 : 0 < p.R ^ 2 := sq_pos_of_pos hR_pos
    have hτ_pos : 0 < τ := by unfold τ; have := m_pos p; positivity
    have hτ_le : τ ≤ (0.00049 : ℝ) := by
      have h1 : (1 : ℝ) ≤ (1.18 : ℝ) ^ l := one_le_pow₀ (by norm_num)
      have h2 : ((1.18 : ℝ) ^ l)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
      have hτ0_nn : 0 ≤ 0.381308 * (p.m / p.R) := by linarith [hb.2.2.2.2.2.2.2.2.2.2.2.2.1]
      calc τ = 0.381308 * (p.m / p.R) * ((1.18 : ℝ) ^ l)⁻¹ := rfl
        _ ≤ 0.381308 * (p.m / p.R) * 1 := mul_le_mul_of_nonneg_left h2 hτ0_nn
        _ ≤ 0.00049 := by linarith [hb.2.2.2.2.2.2.2.2.2.2.2.2.2]
    have ha_mem : a ∈ p.pool := by
      have := turn_pt_mem_pool p hhigh_mem
      rwa [switchArcPt_high_eq_W p] at this
    have hb_mem : b ∈ p.pool := turn_pt_mem_pool p h0_mem
    have hturn_shift : ∀ x y z : P, turn x y z = turn (x - p.O) (y - p.O) (z - p.O) := by
      intro x y z; simp only [turn, PiLp.sub_apply]; ring
    have hturn_scale : ∀ x y z : P,
        turn (p.R • x) (p.R • y) (p.R • z) = p.R ^ 2 * turn x y z := by
      intro x y z; simp only [turn, PiLp.smul_apply, smul_eq_mul]; ring
    have hinc_shift : ∀ x y z w : P,
        inc x y z w = inc (x - p.O) (y - p.O) (z - p.O) (w - p.O) := by
      intro x y z w
      have hn : ∀ u : P, ‖u‖ ^ 2 - ‖x‖ ^ 2 =
          (‖u - p.O‖ ^ 2 - ‖x - p.O‖ ^ 2) + 2 * ⟪p.O, u - x⟫ := fun u => by
        have : u = (u - p.O) + p.O := by abel
        have h1 : ‖u‖ ^ 2 = ‖u - p.O‖ ^ 2 + 2 * ⟪u - p.O, p.O⟫ + ‖p.O‖ ^ 2 := by
          conv_lhs => rw [this]
          exact norm_add_sq_real _ _
        have h2 : ‖x‖ ^ 2 = ‖x - p.O‖ ^ 2 + 2 * ⟪x - p.O, p.O⟫ + ‖p.O‖ ^ 2 := by
          conv_lhs => rw [show x = (x - p.O) + p.O by abel]
          exact norm_add_sq_real _ _
        have h3 : ⟪u - p.O, p.O⟫ - ⟪x - p.O, p.O⟫ = ⟪p.O, u - x⟫ := by
          rw [real_inner_comm p.O (u - p.O), real_inner_comm p.O (x - p.O), ← inner_sub_right]
          congr 1; abel
        linarith
      unfold inc
      rw [hn w, hn z, hn y, hturn_shift x y z, hturn_shift x y w, hturn_shift x z w]
      have hlin : turn (x - p.O) (y - p.O) (z - p.O) * ⟪p.O, w - x⟫ -
          turn (x - p.O) (y - p.O) (w - p.O) * ⟪p.O, z - x⟫ +
          turn (x - p.O) (z - p.O) (w - p.O) * ⟪p.O, y - x⟫ = 0 := by
        simp only [turn, dot2, PiLp.sub_apply]; ring
      linarith
    have hpt_O : pt - p.O = p.R • unitVec p.low := by unfold pt switchArcPt; abel
    have ha_O : a - p.O = p.R • unitVec p.high := by
      have := switchArcPt_high_eq_W p; unfold a; rw [← this]; unfold switchArcPt; abel
    have hb_O : b - p.O = p.R • unitVec 0 := by unfold b switchArcPt; abel
    have hq_O : q - p.O = p.R • (unitVec p.high + τ • unitVec (-0.054)) := by
      have hW := switchArcPt_high_eq_W p
      have hg := guard_pt_eq p l
      change (guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l).1 - p.O = _
      rw [hg, ← hW]; unfold switchArcPt
      have ht : p.R * τ = 0.381308 * p.m * ((1.18 : ℝ) ^ l)⁻¹ := by
        unfold τ; field_simp [hR_pos.ne']
      rw [smul_add, smul_smul, ht]; abel
    -- 三角函数紧界
    have hcosL_box : DT.Lean20D.QBox.mem ⟨5435 / 10 ^ 4, 5436 / 10 ^ 4⟩ (cos p.low) :=
      DT.Lean20D.cos_mem_of_neg_Icc ⟨hb.1, hb.2.1⟩ (by linarith [pi_gt_three]) (by norm_num)
        (by unfold DT.Lean18N.cosLo10'; norm_num)
        (by unfold DT.Lean18N.cosHi12' DT.Lean18N.cosLo10'; norm_num)
    have hsinL_box : DT.Lean20D.QBox.mem ⟨-8395 / 10 ^ 4, -8393 / 10 ^ 4⟩ (sin p.low) :=
      DT.Lean20D.sin_mem_of_neg_Icc ⟨hb.1, hb.2.1⟩ (by linarith [pi_gt_three]) (by norm_num)
        (by unfold DT.Lean18N.sinLo11'; norm_num)
        (by unfold DT.Lean18N.sinHi11'; norm_num)
    have hcosH_box : DT.Lean20D.QBox.mem ⟨9324 / 10 ^ 4, 9325 / 10 ^ 4⟩ (cos p.high) :=
      DT.Lean20D.cos_mem_of_pos_Icc ⟨hb.2.2.1, hb.2.2.2.1⟩ (by norm_num) (by linarith [pi_gt_three])
        (by unfold DT.Lean18N.cosLo10'; norm_num)
        (by unfold DT.Lean18N.cosHi12' DT.Lean18N.cosLo10'; norm_num)
    have hsinH_box : DT.Lean20D.QBox.mem ⟨3612 / 10 ^ 4, 3613 / 10 ^ 4⟩ (sin p.high) :=
      DT.Lean20D.sin_mem_of_pos_Icc ⟨hb.2.2.1, hb.2.2.2.1⟩ (by norm_num) (by linarith [pi_gt_three])
        (by unfold DT.Lean18N.sinHi11'; norm_num)
        (by unfold DT.Lean18N.sinLo11'; norm_num)
    have hcL_lo : (0.5435 : ℝ) ≤ cos p.low := by have h := hcosL_box.1; push_cast at h; linarith only [h]
    have hcL_hi : cos p.low ≤ (0.5436 : ℝ) := by have h := hcosL_box.2; push_cast at h; linarith only [h]
    have hsL_lo : (-0.8395 : ℝ) ≤ sin p.low := by have h := hsinL_box.1; push_cast at h; linarith only [h]
    have hsL_hi : sin p.low ≤ (-0.8393 : ℝ) := by have h := hsinL_box.2; push_cast at h; linarith only [h]
    have hcH_lo : (0.9324 : ℝ) ≤ cos p.high := by have h := hcosH_box.1; push_cast at h; linarith only [h]
    have hcH_hi : cos p.high ≤ (0.9325 : ℝ) := by have h := hcosH_box.2; push_cast at h; linarith only [h]
    have hsH_lo : (0.3612 : ℝ) ≤ sin p.high := by have h := hsinH_box.1; push_cast at h; linarith only [h]
    have hsH_hi : sin p.high ≤ (0.3613 : ℝ) := by have h := hsinH_box.2; push_cast at h; linarith only [h]
    have hcd_lo : (0.9985 : ℝ) ≤ cos (-0.054 : ℝ) := by
      rw [cos_neg]; linarith [Real.one_sub_sq_div_two_le_cos (x := (0.054 : ℝ))]
    have hcd_hi : cos (-0.054 : ℝ) ≤ 1 := Real.cos_le_one _
    have hsd_lo : (-0.054 : ℝ) ≤ sin (-0.054 : ℝ) := by
      rw [sin_neg]; linarith [Real.sin_le (by norm_num : (0 : ℝ) ≤ 0.054)]
    have hsd_hi : sin (-0.054 : ℝ) ≤ (-0.0539 : ℝ) := by
      rw [sin_neg]; linarith [sin_ge_sub_cube (by norm_num : (0 : ℝ) ≤ 0.054)]
    refine ⟨a, ha_mem, b, hb_mem, ?_, ?_, ?_⟩
    · -- 0 < turn pt q a
      rw [hturn_shift pt q a, hpt_O, hq_O, ha_O, hturn_scale]
      have heq : turn (unitVec p.low) (unitVec p.high + τ • unitVec (-0.054)) (unitVec p.high) =
          τ * (cos (-0.054) * (sin p.high - sin p.low) - sin (-0.054) * (cos p.high - cos p.low)) := by
        simp only [turn, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitVec, v0, v1]
        ring
      rw [heq]
      have hpos : 0 < cos (-0.054) * (sin p.high - sin p.low) - sin (-0.054) * (cos p.high - cos p.low) := by
        nlinarith only [hcd_lo, hcd_hi, hsd_lo, hsd_hi, hsH_lo, hsL_hi, hcH_lo, hcH_hi, hcL_lo, hcL_hi]
      exact mul_pos hR2 (mul_pos hτ_pos hpos)
    · -- turn pt q b < 0
      rw [hturn_shift pt q b, hpt_O, hq_O, hb_O, hturn_scale]
      have heq : turn (unitVec p.low) (unitVec p.high + τ • unitVec (-0.054)) (unitVec 0) =
          ((cos p.high - cos p.low) * (-sin p.low) - (sin p.high - sin p.low) * (1 - cos p.low)) +
          τ * (cos (-0.054) * (-sin p.low) - sin (-0.054) * (1 - cos p.low)) := by
        simp only [turn, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitVec, v0, v1,
          cos_zero, sin_zero]
        ring
      rw [heq]
      have hneg : ((cos p.high - cos p.low) * (-sin p.low) - (sin p.high - sin p.low) * (1 - cos p.low)) +
          τ * (cos (-0.054) * (-sin p.low) - sin (-0.054) * (1 - cos p.low)) < 0 := by
        have ht0 : (cos p.high - cos p.low) * (-sin p.low) - (sin p.high - sin p.low) * (1 - cos p.low) < -0.2 := by
          nlinarith only [hcH_hi, hcL_lo, hcL_hi, hsH_lo, hsL_lo, hsL_hi]
        have ht1 : cos (-0.054) * (-sin p.low) - sin (-0.054) * (1 - cos p.low) < 1 := by
          have ha : cos (-0.054) * (-sin p.low) ≤ 1 * 0.8395 :=
            mul_le_mul hcd_hi (by linarith only [hsL_lo]) (by linarith only [hsL_hi]) (by norm_num)
          have hb : (-sin (-0.054)) * (1 - cos p.low) ≤ 0.054 * (1 - 0.5435) :=
            mul_le_mul (by linarith only [hsd_lo]) (by linarith only [hcL_lo])
              (by linarith only [hcL_hi]) (by norm_num)
          linarith only [ha, hb]
        nlinarith only [ht0, ht1, hτ_pos, hτ_le]
      exact mul_neg_of_pos_of_neg hR2 hneg
    · -- inc pt q a b < 0（三点共圆使前两项精确归零！）
      rw [hinc_shift pt q a b, hpt_O, hq_O, ha_O, hb_O]
      have hna : ‖p.R • unitVec p.high‖ ^ 2 - ‖p.R • unitVec p.low‖ ^ 2 = 0 := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mul_pow, norm_unitVec_sq]; ring
      have hnb : ‖p.R • unitVec 0‖ ^ 2 - ‖p.R • unitVec p.low‖ ^ 2 = 0 := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mul_pow, norm_unitVec_sq]; ring
      have hnq : 0 < ‖p.R • (unitVec p.high + τ • unitVec (-0.054))‖ ^ 2 -
          ‖p.R • unitVec p.low‖ ^ 2 := by
        have hsq := guard_norm_sq_sub_R_sq p l
        dsimp only at hsq
        rw [dist_comm, dist_eq_norm, hq_O] at hsq
        have hp_n : ‖p.R • unitVec p.low‖ ^ 2 = p.R ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mul_pow, norm_unitVec_sq, mul_one]
        rw [hp_n, hsq]
        have hcos_pos : 0 < cos (p.high + 0.054) := by linarith [hb.2.2.2.2.2.2.1]
        have hmid : 0 < 2 * τ * cos (p.high + 0.054) + τ ^ 2 := by nlinarith only [hτ_pos, hcos_pos]
        exact mul_pos hR2 hmid
      have htab : turn (unitVec p.low) (unitVec p.high) (unitVec 0) < 0 := by
        simp only [turn, unitVec, v0, v1, cos_zero, sin_zero]
        nlinarith only [hsH_lo, hsL_lo, hsL_hi, hcH_hi, hcL_lo, hcL_hi]
      unfold inc
      rw [hna, hnb, mul_zero, mul_zero, sub_self, zero_add, hturn_scale]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hR2 htab) hnq

/-! ## 4. 全部 `l ≥ 1`（含全部无穷尾部 `l ≥ 39`）：统一阈值 `r₀ = 1.0865` -/

/-- 对任意 `l ≥ 1`，`p.turn` 全段（含两端点）对 `guard ... l` 成立 `Agrees`（`W = p.pool`）。
    统一取 `r₀ = 1.0865`，无需有限段/尾段切分，也无需 `interval_cases`。 -/
theorem turn_vs_rw0_ge1 (p : Plan) {l : ℕ} (hl : 1 ≤ l) :
    ∀ x ∈ p.turn,
      Agrees p.built p.pool x (guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l) := by
  have hb := plan_turn_bounds p
  obtain ⟨_, _, _, _, _, _, hc_lo, hc_hi, hs_lo, hsin_α_hi, _, _, hτ0_lo, hτ0_hi⟩ := hb
  let τ := 0.381308 * (p.m / p.R) * ((1.18 : ℝ) ^ l)⁻¹
  let σ := coeffW0 l
  let α := p.high + 0.054
  have hR_pos := p.rpos
  have hR2 : 0 < p.R ^ 2 := sq_pos_of_pos hR_pos
  have hτ_pos : 0 < τ := by unfold τ; have := m_pos p; positivity
  have hτ_hi : τ ≤ (0.0004145 : ℝ) := by
    have h1 : (1.18 : ℝ) ≤ (1.18 : ℝ) ^ l := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 1.18) hl
      simpa using this
    have h2 : ((1.18 : ℝ) ^ l)⁻¹ ≤ (1.18 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
    have hτ0_nn : 0 ≤ 0.381308 * (p.m / p.R) := by linarith
    calc τ = 0.381308 * (p.m / p.R) * ((1.18 : ℝ) ^ l)⁻¹ := rfl
      _ ≤ 0.381308 * (p.m / p.R) * (1.18 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left h2 hτ0_nn
      _ ≤ 0.0004145 := by nlinarith
  have hσ_hi : σ ≤ (0.047937 : ℝ) := coeffW0_le_max l
  have hσ_lo : (-0.0551 : ℝ) ≤ σ := coeffW0_ge_of_ge1 hl
  rintro _ ⟨θ, hθ, rfl⟩
  let s := p.high - θ
  have hs_nn : 0 ≤ s := by unfold s; linarith [hθ.2]
  have hs_hi : s ≤ p.high - p.low := by unfold s; linarith [hθ.1]
  have hθ_eq : θ = p.high - s := by unfold s; ring
  rw [hθ_eq]
  rcases hs_nn.eq_or_lt with hs0 | hs_pos
  · -- s = 0：锚点 p.exitSite
    dsimp only
    have hpt0 : switchArcPt p.O p.R (p.high - s) = p.W := by
      rw [← hs0, sub_zero, switchArcPt_high_eq_W p]
    have hlab0 : switchArcLabel (p.v p.G) p.R p.G p.B (p.high - s) = p.hw := by
      rw [← hs0, sub_zero, switchArcLabel_high_eq_hw p]
    rw [hpt0, hlab0]
    intro a v _ hlt
    exfalso
    have hg := guard_pt_eq p l
    have hdist : dist p.W (guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l).1 =
        0.381308 * p.m * ((1.18 : ℝ) ^ l)⁻¹ := by
      rw [hg, dist_eq_norm, show p.W - (p.W + (0.381308 * p.m * ((1.18 : ℝ) ^ l)⁻¹) • unitVec (-0.054)) =
        -((0.381308 * p.m * ((1.18 : ℝ) ^ l)⁻¹) • unitVec (-0.054)) by abel,
        norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by have := m_pos p; positivity)]
      have hnu : ‖unitVec (-0.054 : ℝ)‖ = 1 := by
        nlinarith [norm_unitVec_sq (-0.054 : ℝ), norm_nonneg (unitVec (-0.054 : ℝ))]
      rw [hnu, mul_one]
    have hlab : |(guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l).2 - p.hw| =
        (0.381308 * p.m * ((1.18 : ℝ) ^ l)⁻¹) * |σ| := by
      change |(p.hw + 0.381308 * p.m * ((1.18 : ℝ) ^ l)⁻¹ * σ) - p.hw| = _
      rw [add_sub_cancel_left, abs_mul, abs_of_pos (by have := m_pos p; positivity)]
    rw [hdist, hlab] at hlt
    have hle : (0.381308 * p.m * ((1.18 : ℝ) ^ l)⁻¹) * |σ| ≤
        0.381308 * p.m * ((1.18 : ℝ) ^ l)⁻¹ := by
      have ht_pos : 0 < 0.381308 * p.m * ((1.18 : ℝ) ^ l)⁻¹ := by have := m_pos p; positivity
      nlinarith [coeffW0_abs_le_one l]
    linarith
  rcases hs_hi.eq_or_lt with hsend | hs_lt
  · -- s = p.high - p.low：底端点 p.botSite
    have hlow_eq : p.high - s = p.low := by linarith
    rw [hlow_eq]
    exact botSite_vs_rw0 p _ (Or.inr ⟨l, rfl⟩)
  -- 现在是严格内点 θ = p.high - s ∈ Ioo p.low p.high
  have hθ_oo : p.high - s ∈ Ioo p.low p.high := ⟨by linarith, by linarith⟩
  rcases le_total s ((1.0865 : ℝ) * τ) with hsmall | hlarge
  · -- 小尺度 s ≤ 1.0865 * τ：直接证 |Δh| ≤ dist
    intro a v _ hlt
    exfalso
    have hc_α_nn : 0 ≤ cos α := by change 0 ≤ cos (p.high + 0.054); linarith [hc_lo]
    have hs_α_nn : 0 ≤ sin α := by change 0 ≤ sin (p.high + 0.054); linarith [hs_lo]
    have hs_α_hi : sin α ≤ (0.4110715 : ℝ) := hsin_α_hi
    have hdh : (guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l).2 -
        switchArcLabel (p.v p.G) p.R p.G p.B (p.high - s) = p.R * (s + σ * τ) := by
      rw [switchArcLabel_sub_hw p s]
      change (p.hw + 0.381308 * p.m * ((1.18 : ℝ) ^ l)⁻¹ * σ) - (p.hw - p.R * s) = p.R * (s + σ * τ)
      unfold τ; field_simp [hR_pos.ne']; ring
    have hdsq := guard_dist_sq_eq p s l
    dsimp only at hdsq
    have hs_0001 : s ≤ (0.0005 : ℝ) := by nlinarith only [hsmall, hτ_hi]
    have habs_le : |s + σ * τ| ^ 2 ≤
        2 * (1 - cos s) + 2 * τ * (cos α - cos (α - s)) + τ ^ 2 := by
      have hA : s ^ 2 - s ^ 4 / 12 ≤ 2 * (1 - cos s) := by linarith [one_sub_cos_ge hs_pos.le]
      have hcos_sub_hi : cos (α - s) ≤ cos α + sin α * s := by
        rw [Real.cos_sub]
        have h1 : cos α * cos s ≤ cos α * 1 := mul_le_mul_of_nonneg_left (Real.cos_le_one s) hc_α_nn
        have h2 : sin α * sin s ≤ sin α * s := mul_le_mul_of_nonneg_left (Real.sin_le hs_pos.le) hs_α_nn
        linarith
      have hB : 2 * τ * (-sin α * s) ≤ 2 * τ * (cos α - cos (α - s)) := by
        nlinarith only [hcos_sub_hi, hτ_pos]
      have hs4_le : s ^ 4 / 12 ≤ (0.0005 : ℝ) ^ 2 / 12 * s ^ 2 := by
        have h1 : s ^ 2 ≤ (0.0005 : ℝ) ^ 2 := pow_le_pow_left₀ hs_pos.le hs_0001 2
        nlinarith only [h1, sq_nonneg s]
      have hbase : s ^ 2 - (0.0005 : ℝ) ^ 2 / 12 * s ^ 2 - 2 * sin α * τ * s + τ ^ 2 ≤
          2 * (1 - cos s) + 2 * τ * (cos α - cos (α - s)) + τ ^ 2 := by linarith
      rw [sq_abs]
      rcases le_total 0 (s + σ * τ) with hpos | hneg
      · have hσ_ub : (s + σ * τ) ^ 2 ≤ (s + 0.047937 * τ) ^ 2 := by
          have hle : s + σ * τ ≤ s + 0.047937 * τ := by nlinarith only [hσ_hi, hτ_pos]
          exact pow_le_pow_left₀ hpos hle 2
        have hs2_le : s ^ 2 ≤ (1.0865 : ℝ) ^ 2 * τ ^ 2 := by
          nlinarith only [hs_pos, hsmall]
        have hs_t : τ * s ≤ 1.0865 * τ ^ 2 := by
          nlinarith only [hsmall, hτ_pos]
        have hcoef : (0 : ℝ) ≤ (1 - (0.047937 : ℝ) ^ 2) -
            2 * (0.047937 + 0.4110715) * 1.0865 - (0.0005 : ℝ) ^ 2 / 12 * 1.0865 ^ 2 := by norm_num
        have hquad : (0 : ℝ) ≤ (1 - (0.047937 : ℝ) ^ 2) * τ ^ 2 -
            2 * (0.047937 + 0.4110715) * τ * s - (0.0005 : ℝ) ^ 2 / 12 * s ^ 2 := by
          nlinarith only [hs2_le, hs_t, hcoef, sq_nonneg τ]
        have hsin_mul : 2 * sin α * τ * s ≤ 2 * 0.4110715 * τ * s := by
          have h := mul_le_mul_of_nonneg_right (show 2 * sin α ≤ 2 * 0.4110715 by linarith only [hs_α_hi])
            (mul_nonneg hτ_pos.le hs_pos.le)
          linarith only [h]
        nlinarith only [hσ_ub, hquad, hbase, hsin_mul]
      · -- 负差情形（仅可能发生在 l = 1）：0 ≤ -(s + σ*τ) ≤ 0.0551*τ
        have hneg_le : -(s + σ * τ) ≤ 0.0551 * τ := by nlinarith only [hσ_lo, hs_pos, hτ_pos]
        have hsq_neg : (s + σ * τ) ^ 2 ≤ (0.0551 : ℝ) ^ 2 * τ ^ 2 := by
          have := pow_le_pow_left₀ (by linarith) hneg_le 2
          linarith only [this]
        have hs_t : τ * s ≤ 0.0551 * τ ^ 2 := by nlinarith only [hneg, hσ_lo, hτ_pos]
        have hcoef : (0 : ℝ) ≤ (1 - (0.0551 : ℝ) ^ 2) - 2 * 0.4110715 * 0.0551 := by norm_num
        have hquad : (0 : ℝ) ≤ (1 - (0.0551 : ℝ) ^ 2) * τ ^ 2 -
            2 * 0.4110715 * τ * s + (1 - (0.0005 : ℝ) ^ 2 / 12) * s ^ 2 := by
          nlinarith only [hs_t, hcoef, sq_nonneg τ, sq_nonneg s]
        have hsin_mul : 2 * sin α * τ * s ≤ 2 * 0.4110715 * τ * s := by
          have h := mul_le_mul_of_nonneg_right (show 2 * sin α ≤ 2 * 0.4110715 by linarith only [hs_α_hi])
            (mul_nonneg hτ_pos.le hs_pos.le)
          linarith only [h]
        nlinarith only [hsq_neg, hquad, hbase, hsin_mul]
    have hsq_le : |(guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l).2 -
        switchArcLabel (p.v p.G) p.R p.G p.B (p.high - s)| ^ 2 ≤
        dist (switchArcPt p.O p.R (p.high - s))
          (guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l).1 ^ 2 := by
      rw [hdh, abs_mul, abs_of_pos hR_pos, mul_pow, hdsq]
      exact mul_le_mul_of_nonneg_left habs_le hR2.le
    dsimp only at hlt
    nlinarith only [hsq_le, hlt,
      dist_nonneg (x := switchArcPt p.O p.R (p.high - s))
        (y := (guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l).1),
      abs_nonneg ((guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l).2 -
        switchArcLabel (p.v p.G) p.R p.G p.B (p.high - s))]
  · -- 大尺度 s ≥ 1.0865 * τ
    rcases le_total (0.04 : ℝ) s with hs04 | hs04
    · intro a v hsup _
      exact False.elim (guard_no_support_large_s p l hs04 hs_lt hsup)
    · -- 中间带 1.0865 * τ ≤ s ≤ 0.04：前驱保护点 q_{l-1} ∈ p.pool 阻挡
      intro a v hsup _
      have hl1 : l - 1 + 1 = l := Nat.sub_add_cancel hl
      let z := (guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 (l - 1)).1
      have hτ_prev : 0.381308 * (p.m / p.R) * ((1.18 : ℝ) ^ (l - 1))⁻¹ = 1.18 * τ := by
        unfold τ
        have hpow : (1.18 : ℝ) ^ l = (1.18 : ℝ) ^ (l - 1) * 1.18 := by
          conv_lhs => rw [← hl1, pow_succ]
        rw [hpow, mul_inv]; field_simp
      have hq2 := guard_norm_sq_sub_R_sq p l
      have hz2 := guard_norm_sq_sub_R_sq p (l - 1)
      have hpq := guard_inner_eq p s l
      have hpz := guard_inner_eq p s (l - 1)
      change dist p.O z ^ 2 - p.R ^ 2 = _ at hz2
      change ⟪switchArcPt p.O p.R (p.high - s) - p.O, z - switchArcPt p.O p.R (p.high - s)⟫ = _ at hpz
      rw [hτ_prev] at hz2 hpz
      have hdiff_id :
          (dist p.O (guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l).1 ^ 2 - p.R ^ 2) *
            ⟪switchArcPt p.O p.R (p.high - s) - p.O, z - switchArcPt p.O p.R (p.high - s)⟫ -
          ⟪switchArcPt p.O p.R (p.high - s) - p.O,
            (guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l).1 - switchArcPt p.O p.R (p.high - s)⟫ *
            (dist p.O z ^ 2 - p.R ^ 2) =
          p.R ^ 4 * ((0.18 : ℝ) * τ * ((2 * cos α + 2.18 * τ) * (1 - cos s) -
            1.18 * τ ^ 2 * cos (α - s))) := by
        rw [hq2, hz2, hpq, hpz]; ring
      have hcos_sub_hi : cos (α - s) ≤ cos α + sin α * s := by
        have hc_α_nn : 0 ≤ cos α := by change 0 ≤ cos (p.high + 0.054); linarith [hc_lo]
        have hs_α_nn : 0 ≤ sin α := by change 0 ≤ sin (p.high + 0.054); linarith [hs_lo]
        rw [Real.cos_sub]
        have h1 : cos α * cos s ≤ cos α * 1 := mul_le_mul_of_nonneg_left (Real.cos_le_one s) hc_α_nn
        have h2 : sin α * sin s ≤ sin α * s := mul_le_mul_of_nonneg_left (Real.sin_le hs_pos.le) hs_α_nn
        linarith
      have h1mc : (0.4999 : ℝ) * s ^ 2 ≤ 1 - cos s := by
        have h1 := one_sub_cos_ge hs_pos.le
        have h2 : s ^ 2 ≤ (0.04 : ℝ) ^ 2 := pow_le_pow_left₀ hs_pos.le hs04 2
        nlinarith only [h1, h2, sq_nonneg s]
      have hcore_pos : 0 < (2 * cos α + 2.18 * τ) * (1 - cos s) - 1.18 * τ ^ 2 * cos (α - s) := by
        have hc_α_lo : (0.9116031 : ℝ) ≤ cos α := hc_lo
        have hs_α_hi : sin α ≤ (0.4110715 : ℝ) := hsin_α_hi
        have h1 : (2 * cos α + 2.18 * τ) * ((0.4999 : ℝ) * s ^ 2) ≤
            (2 * cos α + 2.18 * τ) * (1 - cos s) := by
          have : 0 ≤ 2 * cos α + 2.18 * τ := by linarith only [hc_α_lo, hτ_pos]
          exact mul_le_mul_of_nonneg_left h1mc this
        have h2 : 1.18 * τ ^ 2 * cos (α - s) ≤ 1.18 * τ ^ 2 * (cos α + sin α * s) :=
          mul_le_mul_of_nonneg_left hcos_sub_hi (by positivity)
        have hs2_ge : (1.0865 : ℝ) ^ 2 * τ ^ 2 ≤ s ^ 2 := by
          have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1.0865 * τ) hlarge 2
          simpa [mul_pow] using this
        have ht1 : 0 < (2 * (0.4999 : ℝ) * (1.0865 : ℝ) ^ 2 - 1.18) * cos α * τ ^ 2 := by
          have hcoef : (0 : ℝ) < 2 * 0.4999 * 1.0865 ^ 2 - 1.18 := by norm_num
          exact mul_pos (mul_pos hcoef (by linarith only [hc_α_lo])) (sq_pos_of_pos hτ_pos)
        have ht2 : 0 ≤ (2 * (0.4999 : ℝ) * 1.0865 - 1.18 * sin α) * τ ^ 2 * s := by
          have hcoef : (0 : ℝ) ≤ 2 * 0.4999 * 1.0865 - 1.18 * sin α := by linarith only [hs_α_hi]
          exact mul_nonneg (mul_nonneg hcoef (sq_nonneg τ)) hs_pos.le
        have hterm1 : (2 * 0.4999 * 1.0865 ^ 2) * cos α * τ ^ 2 ≤ (2 * cos α) * (0.4999 * s ^ 2) := by
          have h := mul_le_mul_of_nonneg_left hs2_ge (show 0 ≤ 2 * 0.4999 * cos α by linarith only [hc_α_lo])
          linarith only [h]
        have hterm2 : (2 * 0.4999 * 1.0865) * τ ^ 2 * s ≤ (2.18 * τ) * (0.4999 * s ^ 2) := by
          have hst : 1.0865 * τ * s ≤ s ^ 2 := by
            have := mul_le_mul_of_nonneg_right hlarge hs_pos.le
            linarith only [this]
          have h := mul_le_mul_of_nonneg_left hst (show 0 ≤ 2.18 * 0.4999 * τ by linarith only [hτ_pos])
          have h' : (2 * 0.4999 * 1.0865) * τ ^ 2 * s ≤ (2.18 * 0.4999 * 1.0865) * τ ^ 2 * s := by
            have hn : 0 ≤ τ ^ 2 * s := mul_nonneg (sq_nonneg τ) hs_pos.le
            nlinarith only [hn]
          linarith only [h, h']
        linarith only [h1, h2, ht1, ht2, hterm1, hterm2]
      have hratio : ⟪switchArcPt p.O p.R (p.high - s) - p.O,
            (guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l).1 - switchArcPt p.O p.R (p.high - s)⟫ *
            (dist p.O z ^ 2 - p.R ^ 2) <
          (dist p.O (guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l).1 ^ 2 - p.R ^ 2) *
            ⟪switchArcPt p.O p.R (p.high - s) - p.O, z - switchArcPt p.O p.R (p.high - s)⟫ := by
        have hpos : 0 < p.R ^ 4 * ((0.18 : ℝ) * τ * ((2 * cos α + 2.18 * τ) * (1 - cos s) -
            1.18 * τ ^ 2 * cos (α - s))) := by positivity
        linarith
      exact False.elim (turn_no_support_of_witness_ratio p ((arc_subset_T0 p).trans (T0_subset_pool p))
        hθ_oo (guard_strict_outside p l) (rw0_guard_mem_pool p (l - 1)) hratio hsup)

/-- 无穷尾部推论（`l ≥ 39`）：包含同时逼近公共端点 `W` 的全部尾项。 -/
theorem turn_vs_rw0_tail (p : Plan) {l : ℕ} (hl : 39 ≤ l) :
    ∀ x ∈ p.turn,
      Agrees p.built p.pool x (guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l) :=
  turn_vs_rw0_ge1 p (by omega)

/-! ## 5. 首点 `l = 0`：`p.extra 1 ∈ p.pool` 精确抵消阻挡 -/

/-- `l = 0` 中间带 `0.001108 ≤ s ≤ 0.04`：真实挡点 `p.extra 1 ∈ p.pool` 经 `μ` 因子精确抵消阻挡。 -/
private lemma l0_extra1_blocked (p : Plan) {s : ℝ}
    (hs_lo_b : (0.001108 : ℝ) ≤ s) (hs_hi_b : s ≤ (0.04 : ℝ))
    (hθ_oo : p.high - s ∈ Ioo p.low p.high) {a : ℝ} {v : P}
    (hsup : Support p.pool (switchArcPt p.O p.R (p.high - s))
        (guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 0).1 a v) : False := by
  have hb := plan_turn_bounds p
  obtain ⟨_, _, hhigh_lo, hhigh_hi, _, _, hc_lo, hc_hi, _, hsin_α_hi, hμ_lo, hμ_hi, _, _⟩ := hb
  let μ := p.m / p.R
  let c0 : ℝ := 0.381308
  let τ := c0 * μ
  let α := p.high + 0.054
  have hR_pos := p.rpos
  have hμ_pos : 0 < μ := by linarith
  have hs_pos : 0 < s := by linarith
  have hτ_eq : 0.381308 * (p.m / p.R) * ((1.18 : ℝ) ^ 0)⁻¹ = τ := by unfold τ c0 μ; norm_num
  let exx : ℝ := 1.962016
  let exy : ℝ := -0.124644
  let exsq : ℝ := exx ^ 2 + exy ^ 2
  let exr : ℝ := exx * cos p.high + exy * sin p.high
  let exi : ℝ := -exx * sin p.high + exy * cos p.high
  let z := (p.extra 1).1
  have hz_eq : z = p.W + p.m • vec2 exx exy := by
    unfold z Plan.extra extraZ; simp only [Fin.val_one, exx, exy]; norm_num
  have hvec_z : z - p.O = p.R • (unitVec p.high + μ • vec2 exx exy) := by
    rw [hz_eq, ← switchArcPt_high_eq_W p]; unfold switchArcPt
    have hm_eq : p.R * μ = p.m := by unfold μ; field_simp [hR_pos.ne']
    rw [smul_add, smul_smul, hm_eq]; abel
  have hinner_ex : ⟪unitVec p.high, vec2 exx exy⟫ = exr := by
    rw [dot2]; simp only [unitVec, v0, v1, exr]; ring
  have hinner_ex_s : ⟪unitVec (p.high - s), vec2 exx exy⟫ = exr * cos s - exi * sin s := by
    rw [dot2]; simp only [unitVec, v0, v1, exr, exi, Real.cos_sub, Real.sin_sub]; ring
  have hnorm_ex_sq : ‖vec2 exx exy‖ ^ 2 = exsq := by
    rw [← real_inner_self_eq_norm_sq, dot2]; simp only [v0, v1, exsq]; ring
  have hz2 : dist p.O z ^ 2 - p.R ^ 2 = p.R ^ 2 * (2 * μ * exr + μ ^ 2 * exsq) := by
    rw [dist_comm, dist_eq_norm, hvec_z, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mul_pow]
    rw [norm_add_sq_real, norm_unitVec_sq, real_inner_smul_right, hinner_ex,
      norm_smul, Real.norm_eq_abs, mul_pow, hnorm_ex_sq, sq_abs]
    ring
  have hpz : ⟪switchArcPt p.O p.R (p.high - s) - p.O, z - switchArcPt p.O p.R (p.high - s)⟫ =
      p.R ^ 2 * ((cos s - 1) + μ * (exr * cos s - exi * sin s)) := by
    have hp_vec : switchArcPt p.O p.R (p.high - s) - p.O = p.R • unitVec (p.high - s) := by
      unfold switchArcPt; abel
    have hqz : z - switchArcPt p.O p.R (p.high - s) =
        p.R • ((unitVec p.high - unitVec (p.high - s)) + μ • vec2 exx exy) := by
      rw [hz_eq, ← switchArcPt_high_eq_W p]; unfold switchArcPt
      have hm_eq : p.R * μ = p.m := by unfold μ; field_simp [hR_pos.ne']
      rw [smul_add, smul_sub, smul_smul, hm_eq]; abel
    rw [hp_vec, hqz, real_inner_smul_left, real_inner_smul_right,
      inner_add_right, inner_sub_right, real_inner_smul_right,
      inner_unitVec_unitVec, inner_unitVec_unitVec, hinner_ex_s,
      show p.high - s - p.high = -s by ring, cos_neg, sub_self, cos_zero]
    ring
  have hq2 := guard_norm_sq_sub_R_sq p 0
  have hpq := guard_inner_eq p s 0
  rw [hτ_eq] at hq2 hpq
  let C_ex := μ ^ 3 * c0 * (c0 * exr - exsq * cos α)
  let A_ex := (2 * μ * exr + μ ^ 2 * exsq) - (2 * τ * cos α + τ ^ 2) - C_ex
  let B_ex := μ ^ 2 * c0 * (2 * (exx * sin (-0.054) - exy * cos (-0.054)) +
    μ * (c0 * (-exi) - exsq * sin α))
  have htrig_B : cos α * (-exi) - exr * sin α = exx * sin (-0.054) - exy * cos (-0.054) := by
    unfold α exr exi
    rw [show p.high + 0.054 = p.high - (-0.054 : ℝ) by ring, Real.cos_sub, Real.sin_sub]
    have hcs : cos p.high ^ 2 + sin p.high ^ 2 = 1 := Real.cos_sq_add_sin_sq p.high
    calc (cos p.high * cos (-0.054) + sin p.high * sin (-0.054)) * -(-exx * sin p.high + exy * cos p.high) -
          (exx * cos p.high + exy * sin p.high) * (sin p.high * cos (-0.054) - cos p.high * sin (-0.054))
        = (cos p.high ^ 2 + sin p.high ^ 2) * (exx * sin (-0.054) - exy * cos (-0.054)) := by ring
      _ = exx * sin (-0.054) - exy * cos (-0.054) := by rw [hcs, one_mul]
  have hdiff_id :
      (dist p.O (guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 0).1 ^ 2 - p.R ^ 2) *
        ⟪switchArcPt p.O p.R (p.high - s) - p.O, z - switchArcPt p.O p.R (p.high - s)⟫ -
      ⟪switchArcPt p.O p.R (p.high - s) - p.O,
        (guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 0).1 - switchArcPt p.O p.R (p.high - s)⟫ *
        (dist p.O z ^ 2 - p.R ^ 2) =
      p.R ^ 4 * (A_ex * (1 - cos s) + B_ex * sin s + C_ex) := by
    rw [hq2, hz2, hpq, hpz]
    rw [Real.cos_sub α s]
    unfold A_ex B_ex C_ex τ
    rw [← htrig_B]
    ring
  have hcosH_box : DT.Lean20D.QBox.mem ⟨93246143 / 10 ^ 8, 93246146 / 10 ^ 8⟩ (cos p.high) :=
    DT.Lean20D.cos_mem_of_pos_Icc ⟨hhigh_lo, hhigh_hi⟩ (by norm_num) (by linarith [pi_gt_three])
      (by unfold DT.Lean18N.cosLo10'; norm_num)
      (by unfold DT.Lean18N.cosHi12' DT.Lean18N.cosLo10'; norm_num)
  have hsinH_box : DT.Lean20D.QBox.mem ⟨36126947 / 10 ^ 8, 36126954 / 10 ^ 8⟩ (sin p.high) :=
    DT.Lean20D.sin_mem_of_pos_Icc ⟨hhigh_lo, hhigh_hi⟩ (by norm_num) (by linarith [pi_gt_three])
      (by unfold DT.Lean18N.sinHi11'; norm_num)
      (by unfold DT.Lean18N.sinLo11'; norm_num)
  have hcH_lo : (0.93246143 : ℝ) ≤ cos p.high := by have h := hcosH_box.1; push_cast at h; linarith only [h]
  have hcH_hi : cos p.high ≤ (0.93246146 : ℝ) := by have h := hcosH_box.2; push_cast at h; linarith only [h]
  have hsH_lo : (0.36126947 : ℝ) ≤ sin p.high := by have h := hsinH_box.1; push_cast at h; linarith only [h]
  have hsH_hi : sin p.high ≤ (0.36126954 : ℝ) := by have h := hsinH_box.2; push_cast at h; linarith only [h]
  have hexr_lo : (1.7844741 : ℝ) ≤ exr := by unfold exr exx exy; linarith only [hcH_lo, hsH_hi]
  have hexr_hi : exr ≤ (1.7844743 : ℝ) := by unfold exr exx exy; linarith only [hcH_hi, hsH_lo]
  have hnexi_lo : (0.8250421 : ℝ) ≤ -exi := by unfold exi exx exy; linarith only [hsH_lo, hcH_lo]
  have hcd_lo : (0.998542 : ℝ) ≤ cos (-0.054 : ℝ) := by
    rw [cos_neg]
    have hnum : (0.998542 : ℝ) ≤ 1 - (0.054 : ℝ) ^ 2 / 2 + (0.054 : ℝ) ^ 4 / 24 - (0.054 : ℝ) ^ 6 / 720 := by
      norm_num
    linarith only [hnum, cos_ge_taylor6 (by norm_num : (0 : ℝ) ≤ 0.054)]
  have hsd_lo : (-0.053974 : ℝ) ≤ sin (-0.054 : ℝ) := by
    rw [sin_neg]
    have hnum : (0.054 : ℝ) - (0.054 : ℝ) ^ 3 / 6 + (0.054 : ℝ) ^ 5 / 120 ≤ (0.053974 : ℝ) := by
      norm_num
    linarith only [hnum, sin_le_taylor5 (by norm_num : (0 : ℝ) ≤ 0.054)]
  have hc_α_lo : (0.9116031 : ℝ) ≤ cos α := hc_lo
  have hc_α_hi : cos α ≤ (0.9116033 : ℝ) := hc_hi
  have hs_α_hi : sin α ≤ (0.4110715 : ℝ) := hsin_α_hi
  have hC_lo : (-2.287e-9 : ℝ) ≤ C_ex := by
    unfold C_ex c0 exsq exx exy
    have h1 : (-2.843 : ℝ) ≤ 0.381308 * exr - (1.962016 ^ 2 + (-0.124644) ^ 2) * cos α := by
      linarith only [hexr_lo, hc_α_hi]
    have hμ3 : μ ^ 3 ≤ (0.001282515 : ℝ) ^ 3 := pow_le_pow_left₀ hμ_pos.le hμ_hi 3
    have hpos3 : 0 ≤ μ ^ 3 * (0.381308 : ℝ) := mul_nonneg (pow_nonneg hμ_pos.le 3) (by norm_num)
    have ha := mul_le_mul_of_nonneg_left h1 hpos3
    have hb := mul_le_mul_of_nonneg_right hμ3 (by norm_num : (0 : ℝ) ≤ (0.381308 : ℝ) * (2.843 : ℝ))
    have hnum : (-2.287e-9 : ℝ) ≤ -((0.001282515 : ℝ) ^ 3 * (0.381308 * 2.843)) := by norm_num
    linarith only [ha, hb, hnum]
  have hA_lo : (0.0036914 : ℝ) ≤ A_ex := by
    unfold A_ex τ c0 exsq exx exy
    have hC_np : C_ex ≤ 0 := by
      unfold C_ex c0 exsq exx exy
      have hneg : 0.381308 * exr - (1.962016 ^ 2 + (-0.124644) ^ 2) * cos α ≤ 0 := by
        linarith only [hexr_hi, hc_α_lo]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (pow_nonneg hμ_pos.le 3) (by norm_num)) hneg
    have h1 : (2.87374 : ℝ) ≤ 2 * exr - 2 * 0.381308 * cos α := by linarith only [hexr_lo, hc_α_hi]
    have hμ2 : (0.001282429 : ℝ) ^ 2 ≤ μ ^ 2 := pow_le_pow_left₀ (by norm_num) hμ_lo 2
    have hterm1 : (0.001282429 : ℝ) * 2.87374 ≤ μ * (2 * exr - 2 * 0.381308 * cos α) :=
      mul_le_mul hμ_lo h1 (by norm_num) hμ_pos.le
    have hterm2 : (0.001282429 : ℝ) ^ 2 * (1.962016 ^ 2 + (-0.124644) ^ 2 - 0.381308 ^ 2) ≤
        μ ^ 2 * (1.962016 ^ 2 + (-0.124644) ^ 2 - 0.381308 ^ 2) :=
      mul_le_mul_of_nonneg_right hμ2 (by norm_num)
    have hnum : (0.0036914 : ℝ) ≤ (0.001282429 : ℝ) * 2.87374 +
        (0.001282429 : ℝ) ^ 2 * (1.962016 ^ 2 + (-0.124644) ^ 2 - 0.381308 ^ 2) := by norm_num
    linarith only [hterm1, hterm2, hC_np, hnum]
  have hB_lo : (2.225e-8 : ℝ) ≤ B_ex := by
    unfold B_ex c0 exsq exx exy
    have h1 : (0.018564 : ℝ) ≤ 1.962016 * sin (-0.054) - (-0.124644) * cos (-0.054) := by
      linarith only [hsd_lo, hcd_lo]
    have h2 : (-1.275 : ℝ) ≤ 0.381308 * (-exi) - (1.962016 ^ 2 + (-0.124644) ^ 2) * sin α := by
      linarith only [hnexi_lo, hs_α_hi]
    have hμ2 : (0.001282429 : ℝ) ^ 2 ≤ μ ^ 2 := pow_le_pow_left₀ (by norm_num) hμ_lo 2
    have hm2 := mul_le_mul_of_nonneg_left h2 hμ_pos.le
    have hm3 := mul_le_mul_of_nonneg_right hμ_hi (by norm_num : (0 : ℝ) ≤ 1.275)
    have hinner : (0.03549 : ℝ) ≤ 2 * (1.962016 * sin (-0.054) - (-0.124644) * cos (-0.054)) +
        μ * (0.381308 * (-exi) - (1.962016 ^ 2 + (-0.124644) ^ 2) * sin α) := by
      linarith only [h1, hm2, hm3]
    have hb := mul_le_mul_of_nonneg_right hμ2 (by norm_num : (0 : ℝ) ≤ 0.381308 * 0.03549)
    have hb2 := mul_le_mul_of_nonneg_left hinner (mul_nonneg (sq_nonneg μ) (by norm_num : (0 : ℝ) ≤ 0.381308))
    have hnum : (2.225e-8 : ℝ) ≤ (0.001282429 : ℝ) ^ 2 * (0.381308 * 0.03549) := by norm_num
    linarith only [hb, hb2, hnum]
  have h1mc : (0.001108 : ℝ) ^ 2 / 2 - (0.04 : ℝ) ^ 2 / 24 * (0.001108 : ℝ) ^ 2 ≤ 1 - cos s := by
    have h1 := one_sub_cos_ge hs_pos.le
    have h2 : s ^ 2 ≤ (0.04 : ℝ) ^ 2 := pow_le_pow_left₀ hs_pos.le hs_hi_b 2
    have h3 : (0.001108 : ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by norm_num) hs_lo_b 2
    have h4 : s ^ 4 / 24 ≤ (0.04 : ℝ) ^ 2 / 24 * s ^ 2 := by
      have := mul_le_mul_of_nonneg_right h2 (sq_nonneg s)
      linarith only [this]
    have h5 : (1 / 2 - (0.04 : ℝ) ^ 2 / 24) * (0.001108 : ℝ) ^ 2 ≤
        (1 / 2 - (0.04 : ℝ) ^ 2 / 24) * s ^ 2 :=
      mul_le_mul_of_nonneg_left h3 (by norm_num)
    linarith only [h1, h4, h5]
  have hsin_lb : (0.001108 : ℝ) - (0.04 : ℝ) ^ 2 / 6 * (0.001108 : ℝ) ≤ sin s := by
    have h1 := sin_ge_sub_cube hs_pos.le
    have h2 : s ^ 2 ≤ (0.04 : ℝ) ^ 2 := pow_le_pow_left₀ hs_pos.le hs_hi_b 2
    have h3 : s ^ 3 / 6 ≤ (0.04 : ℝ) ^ 2 / 6 * s := by
      have := mul_le_mul_of_nonneg_right h2 hs_pos.le
      linarith only [this]
    have h4 : (1 - (0.04 : ℝ) ^ 2 / 6) * (0.001108 : ℝ) ≤ (1 - (0.04 : ℝ) ^ 2 / 6) * s :=
      mul_le_mul_of_nonneg_left hs_lo_b (by norm_num)
    linarith only [h1, h3, h4]
  have hcore_pos : 0 < A_ex * (1 - cos s) + B_ex * sin s + C_ex := by
    have h1 := mul_le_mul hA_lo h1mc (by norm_num) (by linarith only [hA_lo])
    have h2 := mul_le_mul hB_lo hsin_lb (by norm_num) (by linarith only [hB_lo])
    have hnum : (0 : ℝ) < (0.0036914 : ℝ) * ((0.001108 : ℝ) ^ 2 / 2 - (0.04 : ℝ) ^ 2 / 24 * (0.001108 : ℝ) ^ 2) +
        (2.225e-8 : ℝ) * ((0.001108 : ℝ) - (0.04 : ℝ) ^ 2 / 6 * (0.001108 : ℝ)) + (-2.287e-9 : ℝ) := by
      norm_num
    exact lt_of_lt_of_le hnum (add_le_add (add_le_add h1 h2) hC_lo)
  have hratio : ⟪switchArcPt p.O p.R (p.high - s) - p.O,
        (guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 0).1 - switchArcPt p.O p.R (p.high - s)⟫ *
        (dist p.O z ^ 2 - p.R ^ 2) <
      (dist p.O (guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 0).1 ^ 2 - p.R ^ 2) *
        ⟪switchArcPt p.O p.R (p.high - s) - p.O, z - switchArcPt p.O p.R (p.high - s)⟫ := by
    have hpos : 0 < p.R ^ 4 * (A_ex * (1 - cos s) + B_ex * sin s + C_ex) :=
      mul_pos (pow_pos hR_pos 4) hcore_pos
    linarith only [hdiff_id, hpos]
  exact turn_no_support_of_witness_ratio p ((arc_subset_T0 p).trans (T0_subset_pool p))
    hθ_oo (guard_strict_outside p 0) (extra_mem_pool p 1) hratio hsup

/-- `p.turn` 全段（含两端点）对 `guard ... 0` 成立 `Agrees`（`W = p.pool`）：
    - `s = 0`：锚点标签 `≤` 距离；
    - `0 < s ≤ 0.001108`：直接证 `|Δh| ≤ dist`；
    - `0.001108 < s ≤ 0.04`：真实挡点 `p.extra 1 ∈ p.pool`（利用 `μ` 因子精确抵消 `O(μ²)` 主项）；
    - `0.04 < s < p.high - p.low`：外法向内积严格为负；
    - `s = p.high - p.low`：`botSite_vs_rw0`。 -/
theorem turn_vs_rw0_l0 (p : Plan) :
    ∀ x ∈ p.turn,
      Agrees p.built p.pool x (guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 0) := by
  have hb := plan_turn_bounds p
  obtain ⟨_, _, _, _, _, _, hc_lo, _, hs_lo, hsin_α_hi, _, _, hτ0_lo, _⟩ := hb
  let μ := p.m / p.R
  let c0 : ℝ := 0.381308
  let τ := c0 * μ
  let σ : ℝ := -0.19917340968779884
  let α := p.high + 0.054
  have hR_pos := p.rpos
  have hR2 : 0 < p.R ^ 2 := sq_pos_of_pos hR_pos
  have hτ_eq : 0.381308 * (p.m / p.R) * ((1.18 : ℝ) ^ 0)⁻¹ = τ := by unfold τ c0 μ; norm_num
  have hσ_eq : coeffW0 0 = σ := coeffW0_zero
  have hτ_pos : 0 < τ := by linarith
  rintro _ ⟨θ, hθ, rfl⟩
  let s := p.high - θ
  have hs_nn : 0 ≤ s := by unfold s; linarith [hθ.2]
  have hs_hi : s ≤ p.high - p.low := by unfold s; linarith [hθ.1]
  have hθ_eq : θ = p.high - s := by unfold s; ring
  rw [hθ_eq]
  rcases hs_nn.eq_or_lt with hs0 | hs_pos
  · dsimp only
    have hpt0 : switchArcPt p.O p.R (p.high - s) = p.W := by
      rw [← hs0, sub_zero, switchArcPt_high_eq_W p]
    have hlab0 : switchArcLabel (p.v p.G) p.R p.G p.B (p.high - s) = p.hw := by
      rw [← hs0, sub_zero, switchArcLabel_high_eq_hw p]
    rw [hpt0, hlab0]
    intro a v _ hlt
    exfalso
    have hg := guard_pt_eq p 0
    have hdist : dist p.W (guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 0).1 = 0.381308 * p.m := by
      rw [hg, dist_eq_norm, show ((1.18 : ℝ) ^ 0)⁻¹ = 1 by norm_num, mul_one,
        show p.W - (p.W + (0.381308 * p.m) • unitVec (-0.054)) =
          -((0.381308 * p.m) • unitVec (-0.054)) by abel,
        norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by have := m_pos p; positivity)]
      have hnu : ‖unitVec (-0.054 : ℝ)‖ = 1 := by
        nlinarith [norm_unitVec_sq (-0.054 : ℝ), norm_nonneg (unitVec (-0.054 : ℝ))]
      rw [hnu, mul_one]
    have hlab : |(guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 0).2 - p.hw| =
        0.381308 * p.m * |σ| := by
      change |(p.hw + 0.381308 * p.m * ((1.18 : ℝ) ^ 0)⁻¹ * coeffW0 0) - p.hw| = _
      rw [hσ_eq, show ((1.18 : ℝ) ^ 0)⁻¹ = 1 by norm_num, mul_one,
        add_sub_cancel_left, abs_mul, abs_of_pos (by have := m_pos p; positivity)]
    rw [hdist, hlab] at hlt
    have h1 : |σ| ≤ 1 := by unfold σ; norm_num
    nlinarith [m_pos p]
  rcases hs_hi.eq_or_lt with hsend | hs_lt
  · have hlow_eq : p.high - s = p.low := by linarith
    rw [hlow_eq]
    exact botSite_vs_rw0 p _ (Or.inr ⟨0, rfl⟩)
  have hθ_oo : p.high - s ∈ Ioo p.low p.high := ⟨by linarith, by linarith⟩
  rcases le_total s (0.001108 : ℝ) with hsmall | hlarge
  · intro a v _ hlt
    exfalso
    have hc_α_nn : 0 ≤ cos α := by change 0 ≤ cos (p.high + 0.054); linarith [hc_lo]
    have hs_α_nn : 0 ≤ sin α := by change 0 ≤ sin (p.high + 0.054); linarith [hs_lo]
    have hs_α_hi : sin α ≤ (0.4110715 : ℝ) := hsin_α_hi
    have hdh : (guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 0).2 -
        switchArcLabel (p.v p.G) p.R p.G p.B (p.high - s) = p.R * (s + σ * τ) := by
      rw [switchArcLabel_sub_hw p s]
      change (p.hw + 0.381308 * p.m * ((1.18 : ℝ) ^ 0)⁻¹ * coeffW0 0) - (p.hw - p.R * s) = p.R * (s + σ * τ)
      rw [hσ_eq, show ((1.18 : ℝ) ^ 0)⁻¹ = 1 by norm_num, mul_one]
      unfold τ c0 μ; field_simp [hR_pos.ne']; ring
    have hdsq := guard_dist_sq_eq p s 0
    dsimp only at hdsq
    rw [hτ_eq] at hdsq
    have hA : s ^ 2 - s ^ 4 / 12 ≤ 2 * (1 - cos s) := by linarith [one_sub_cos_ge hs_pos.le]
    have hcos_sub_hi : cos (α - s) ≤ cos α + sin α * s := by
      rw [Real.cos_sub]
      have h1 : cos α * cos s ≤ cos α * 1 := mul_le_mul_of_nonneg_left (Real.cos_le_one s) hc_α_nn
      have h2 : sin α * sin s ≤ sin α * s := mul_le_mul_of_nonneg_left (Real.sin_le hs_pos.le) hs_α_nn
      linarith
    have hB : 2 * τ * (-sin α * s) ≤ 2 * τ * (cos α - cos (α - s)) := by
      nlinarith only [hcos_sub_hi, hτ_pos]
    have hs4_le : s ^ 4 / 12 ≤ (0.001108 : ℝ) ^ 2 / 12 * s ^ 2 := by
      have h1 : s ^ 2 ≤ (0.001108 : ℝ) ^ 2 := pow_le_pow_left₀ hs_pos.le hsmall 2
      nlinarith only [h1, sq_nonneg s]
    have habs_le : |s + σ * τ| ^ 2 ≤
        2 * (1 - cos s) + 2 * τ * (cos α - cos (α - s)) + τ ^ 2 := by
      rw [sq_abs]
      have hbase : s ^ 2 - (0.001108 : ℝ) ^ 2 / 12 * s ^ 2 - 2 * sin α * τ * s + τ ^ 2 ≤
          2 * (1 - cos s) + 2 * τ * (cos α - cos (α - s)) + τ ^ 2 := by linarith
      have hτ_lo : (0.000489000 : ℝ) ≤ τ := hτ0_lo
      have hst : τ * s ≤ (0.001108 : ℝ) / (0.000489000 : ℝ) * τ ^ 2 := by
        have h1 : s ≤ (0.001108 : ℝ) / (0.000489000 : ℝ) * τ := by
          have : (0.001108 : ℝ) ≤ (0.001108 : ℝ) / (0.000489000 : ℝ) * τ := by
            have := mul_le_mul_of_nonneg_left hτ_lo (by norm_num : (0 : ℝ) ≤ (0.001108 : ℝ) / (0.000489000 : ℝ))
            linarith only [this, (by norm_num : (0.001108 : ℝ) / (0.000489000 : ℝ) * 0.000489000 = 0.001108)]
          linarith only [hsmall, this]
        exact mul_le_mul_of_nonneg_left h1 hτ_pos.le |> fun h => by linarith only [h]
      have hs2 : s ^ 2 ≤ ((0.001108 : ℝ) / (0.000489000 : ℝ)) ^ 2 * τ ^ 2 := by
        have h1 : s ≤ (0.001108 : ℝ) / (0.000489000 : ℝ) * τ := by
          have := mul_le_mul_of_nonneg_left hτ_lo (by norm_num : (0 : ℝ) ≤ (0.001108 : ℝ) / (0.000489000 : ℝ))
          linarith only [hsmall, this, (by norm_num : (0.001108 : ℝ) / (0.000489000 : ℝ) * 0.000489000 = 0.001108)]
        have := pow_le_pow_left₀ hs_pos.le h1 2
        simpa [mul_pow] using this
      have hcoef : (0 : ℝ) ≤ (1 - σ ^ 2) -
          2 * (σ + 0.4110715) * ((0.001108 : ℝ) / (0.000489000 : ℝ)) -
          (0.001108 : ℝ) ^ 2 / 12 * ((0.001108 : ℝ) / (0.000489000 : ℝ)) ^ 2 := by
        unfold σ; norm_num
      have hdiff_ge : (0 : ℝ) ≤ (1 - σ ^ 2) * τ ^ 2 - 2 * (σ + 0.4110715) * τ * s -
          (0.001108 : ℝ) ^ 2 / 12 * s ^ 2 := by
        have hσp : 0 ≤ σ + 0.4110715 := by unfold σ; norm_num
        have h1 : 2 * (σ + 0.4110715) * (τ * s) ≤
            2 * (σ + 0.4110715) * ((0.001108 : ℝ) / (0.000489000 : ℝ) * τ ^ 2) :=
          mul_le_mul_of_nonneg_left hst (by linarith only [hσp])
        have h2 : (0.001108 : ℝ) ^ 2 / 12 * s ^ 2 ≤
            (0.001108 : ℝ) ^ 2 / 12 * (((0.001108 : ℝ) / (0.000489000 : ℝ)) ^ 2 * τ ^ 2) :=
          mul_le_mul_of_nonneg_left hs2 (by norm_num)
        have h3 : 0 ≤ ((1 - σ ^ 2) - 2 * (σ + 0.4110715) * ((0.001108 : ℝ) / (0.000489000 : ℝ)) -
            (0.001108 : ℝ) ^ 2 / 12 * ((0.001108 : ℝ) / (0.000489000 : ℝ)) ^ 2) * τ ^ 2 :=
          mul_nonneg hcoef (sq_nonneg τ)
        linarith only [h1, h2, h3]
      have hsin_mul : 2 * sin α * τ * s ≤ 2 * 0.4110715 * τ * s := by
        have h := mul_le_mul_of_nonneg_right (show 2 * sin α ≤ 2 * 0.4110715 by linarith only [hs_α_hi])
          (mul_nonneg hτ_pos.le hs_pos.le)
        linarith only [h]
      have hbase' : s ^ 2 - (0.001108 : ℝ) ^ 2 / 12 * s ^ 2 - 2 * 0.4110715 * τ * s + τ ^ 2 ≤
          2 * (1 - cos s) + 2 * τ * (cos α - cos (α - s)) + τ ^ 2 := by
        linarith only [hbase, hsin_mul]
      have hring : (s + σ * τ) ^ 2 +
          ((1 - σ ^ 2) * τ ^ 2 - 2 * (σ + 0.4110715) * τ * s - (0.001108 : ℝ) ^ 2 / 12 * s ^ 2) =
          s ^ 2 - (0.001108 : ℝ) ^ 2 / 12 * s ^ 2 - 2 * 0.4110715 * τ * s + τ ^ 2 := by ring
      have hsum : (s + σ * τ) ^ 2 ≤ s ^ 2 - (0.001108 : ℝ) ^ 2 / 12 * s ^ 2 -
          2 * 0.4110715 * τ * s + τ ^ 2 := by linarith only [hdiff_ge, hring]
      exact hsum.trans hbase'
    have hsq_le : |(guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 0).2 -
        switchArcLabel (p.v p.G) p.R p.G p.B (p.high - s)| ^ 2 ≤
        dist (switchArcPt p.O p.R (p.high - s))
          (guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 0).1 ^ 2 := by
      rw [hdh, abs_mul, abs_of_pos hR_pos, mul_pow, hdsq]
      exact mul_le_mul_of_nonneg_left habs_le hR2.le
    dsimp only at hlt
    nlinarith only [hsq_le, hlt,
      dist_nonneg (x := switchArcPt p.O p.R (p.high - s))
        (y := (guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 0).1),
      abs_nonneg ((guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 0).2 -
        switchArcLabel (p.v p.G) p.R p.G p.B (p.high - s))]
  · rcases le_total (0.04 : ℝ) s with hs04 | hs04
    · intro a v hsup _
      exact False.elim (guard_no_support_large_s p 0 hs04 hs_lt hsup)
    · intro a v hsup _
      exact False.elim (l0_extra1_blocked p hlarge hs04 hθ_oo hsup)

/-! ## 6. 总定理：`Tiles p.built p.pool p.turn p.rw0`（无任何额外前提） -/

/-- **N 组主定理**：对任意 `p : Plan`，在地面集 `p.pool` 上，`p.turn` 与保护射线 `p.rw0`
    全域（含锚点 `p.exitSite`、角点 `p.botSite`、首点 `l = 0`、全部 `l ≥ 1` 与无穷尾部）成立 `Tiles`。 -/
theorem tiles_turn_rw0 (p : Plan) : Tiles p.built p.pool p.turn p.rw0 := by
  intro x hx y hy
  have hy' : y = p.exitSite ∨
      ∃ l : ℕ, guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l = y := hy
  rcases hy' with rfl | ⟨l, rfl⟩
  · exact turn_vs_exitSite p x hx
  · cases l with
    | zero => exact turn_vs_rw0_l0 p x hx
    | succ k => exact turn_vs_rw0_ge1 p (Nat.succ_pos k) x hx

#print axioms turn_vs_exitSite
#print axioms botSite_vs_rw0
#print axioms turn_vs_rw0_tail
#print axioms turn_vs_rw0_ge1
#print axioms turn_vs_rw0_l0
#print axioms tiles_turn_rw0

end
end DT.Lean25N
