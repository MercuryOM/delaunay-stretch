import Lean23F
import Lean23J
import Lean23R
import Lean24H

open Real Set Filter Topology DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23R DT.Lean23F DT.Lean23J DT.Lean24H
open scoped RealInnerProductSpace Classical

namespace DT.Lean25O
noncomputable section

/-! # Lean25O：换向圆弧 `p.turn` 与同起点保护射线 `p.rb`（并复用至 `p.ru`、`p.rr0`）

本模块完整闭合（均无 `p.Bounds` 假设，零占位符、零外加公理、零跳过内核设置）：
1. `tiles_turn_rb : Tiles p.built p.built.K p.turn p.rb`
2. `tiles_rep1_turn_ru : Tiles p.built p.built.K (p.rep 1 '' p.turn) p.ru`
3. `tiles_rep2_turn_rr0_pool : Tiles p.built p.pool (p.rep 2 '' p.turn) p.rr0`
4. `tiles_rep2_turn_rr0 : Tiles p.built p.built.K (p.rep 2 '' p.turn) p.rr0`
5. `tiles_all_B_rays`：上述三条的合取。

方法要点：
- **统一单位圆归一化**：经 `simIter` 回拉并缩放 `p.R⁻¹ • (· - p.O)`，三种情形全部化归为同一单位圆弧 `u ↦ unitVec (p.low + u)`（`u ∈ [0, Φ]`）与同起点射线 `unitVec p.low + t • unitVec (-0.938)`。
- **全部 `l ≥ 1`（包含前 38 项斜率不同部分与无穷尾部 `l ≥ 39`）**：无需分表，仅在 **`s = 1.5 * t`** 处二分：
  - `s ≤ 1.5 * t`：直接满足 `|s - σ l * t| ≤ dist`（因 `0.059 ≤ σ l ≤ 0.37` 且 `sin α < 0.059`）；
  - `s ≥ 1.5 * t`：前驱守卫 `q_{l-1}` 经 `Lean23R.circle_no_support_of_prev_guard` 严格阻挡。
- **公共锚点 `t = 0`**：由 `Lean23F.circleArcTag_rep_turn` 给出同圆弧标签。
- **公共锚点 `s = 0`**：由 `Lean23R.abs_label_le_dist_at_anchor` 与 `|σ l| ≤ 0.38` 闭合。
- **右端点 `s = Φ`（`exitSite`）**：由共圆三点 `W, mid, T` 的 `Four` 判据一次性闭合全部 `t ∈ (0, 0.07]`（因 `inc W q mid T = turn W mid T * (‖q‖² - 1) < 0`）。
- **首点 `l = 0`**：
  - `p.rb`：`s ∈ [0, 0.375]` 满足 `|Δh| ≤ dist`；`s ∈ (0.375, Φ)` 满足 `⟪p, q₀ - p⟫ < 0`。
  - `p.ru`：`s ∈ [0, 0.205]` 满足 `|Δh| ≤ dist`；`s ∈ (0.205, Φ)` 满足 `⟪p, q₀ - p⟫ < 0`。
  - `p.rr0`：`s ∈ [0, 0.105]` 满足 `|Δh| ≤ dist`；`s ∈ [0.105, 0.205]` 由真实挡点 `p.extra 0 ∈ p.pool` 阻挡；`s ∈ (0.205, Φ)` 满足 `⟪p, q₀ - p⟫ < 0`。
-/

/-! ## 1. 初等三角与向量恒等式 -/

private lemma sin_ge_sub_cube {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ sin x := by
  have hmono : MonotoneOn (fun t : ℝ => sin t - (t - t ^ 3 / 6)) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · intro t _
      exact ((hasDerivAt_sin t).sub
        ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6))).differentiableAt.differentiableWithinAt
    · intro t _
      have hd : HasDerivAt (fun u : ℝ => sin u - (u - u ^ 3 / 6))
          (cos t - (1 - 3 * t ^ 2 / 6)) t :=
        ((hasDerivAt_sin t).sub
          ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv (by ring)
      rw [hd.deriv]
      linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
  have h := hmono (show (0 : ℝ) ∈ Ici 0 by simp) hx hx
  simp only [sin_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_zero] at h
  linarith

private lemma cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hmono : MonotoneOn (fun t : ℝ => 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · intro t _
      exact ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub (hasDerivAt_cos t)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hd : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24 - cos u)
          (sin t - (t - t ^ 3 / 6)) t :=
        ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub (hasDerivAt_cos t)).congr_deriv (by ring)
      rw [hd.deriv]
      linarith [sin_ge_sub_cube (show 0 ≤ t from mem_Ici.mp (interior_subset ht))]
  have h := hmono (show (0 : ℝ) ∈ Ici 0 by simp) hx hx
  simp only [cos_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0),
    zero_div, sub_zero, add_zero] at h
  linarith

private lemma sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have hmono : MonotoneOn (fun t : ℝ => t - t ^ 3 / 6 + t ^ 5 / 120 - sin t) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · intro t _
      exact ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub (hasDerivAt_sin t)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hd : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6 + u ^ 5 / 120 - sin u)
          (1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t) t :=
        ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub (hasDerivAt_sin t)).congr_deriv (by ring)
      rw [hd.deriv]
      linarith [cos_le_taylor4 (show 0 ≤ t from mem_Ici.mp (interior_subset ht))]
  have h := hmono (show (0 : ℝ) ∈ Ici 0 by simp) hx hx
  simp only [sin_zero, zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 5 ≠ 0),
    zero_div, sub_zero, add_zero] at h
  linarith

private lemma four_sin_half_sq_ge {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2) :
    s ^ 2 - s ^ 4 / 12 ≤ 4 * sin (s / 2) ^ 2 := by
  have hu : 0 ≤ s / 2 := by linarith
  have h1 := sin_ge_sub_cube hu
  have hsq_le : (s / 2) ^ 2 ≤ 1 := by nlinarith
  have hpos : 0 ≤ s / 2 - (s / 2) ^ 3 / 6 := by nlinarith
  have hsq : (s / 2 - (s / 2) ^ 3 / 6) ^ 2 ≤ sin (s / 2) ^ 2 := by nlinarith
  nlinarith [sq_nonneg (s ^ 3)]

private lemma inner_unitVec_unitVec (a b : ℝ) :
    ⟪unitVec a, unitVec b⟫ = cos (a - b) := by
  rw [dot2]
  change cos a * cos b + sin a * sin b = cos (a - b)
  rw [cos_sub]

private lemma norm_unitVec_sub_unitVec_sq (a b : ℝ) :
    dist (unitVec a) (unitVec b) ^ 2 = 4 * sin ((a - b) / 2) ^ 2 := by
  rw [dist_eq_norm, norm_sub_sq_real, norm_unitVec, norm_unitVec, inner_unitVec_unitVec]
  have hcos : cos (a - b) = 1 - 2 * sin ((a - b) / 2) ^ 2 := by
    have := Real.cos_two_mul ((a - b) / 2)
    have hsc := Real.sin_sq_add_cos_sq ((a - b) / 2)
    rw [show 2 * ((a - b) / 2) = a - b by ring] at this
    linarith
  linarith

private lemma unit_circle_dist_sq_eq (low θd s t : ℝ) :
    let α := θd - low
    dist (unitVec (low + s)) (unitVec low + t • unitVec θd) ^ 2 =
      4 * sin (s / 2) ^ 2 + 2 * t * (cos α - cos (s - α)) + t ^ 2 := by
  intro α
  have hA : dist (unitVec low) (unitVec (low + s)) ^ 2 = 4 * sin (s / 2) ^ 2 := by
    rw [norm_unitVec_sub_unitVec_sq, show (low - (low + s)) / 2 = -(s / 2) by ring, sin_neg, neg_sq]
  have hB : ⟪unitVec low - unitVec (low + s), unitVec θd⟫ = cos α - cos (s - α) := by
    rw [inner_sub_left, inner_unitVec_unitVec, inner_unitVec_unitVec]
    rw [show low - θd = -α by unfold α; ring, cos_neg,
        show low + s - θd = s - α by unfold α; ring]
  rw [dist_comm, dist_eq_norm,
    show (unitVec low + t • unitVec θd) - unitVec (low + s) =
      (unitVec low - unitVec (low + s)) + t • unitVec θd by module,
    norm_add_sq_real, norm_smul, Real.norm_eq_abs, norm_unitVec, mul_one, sq_abs,
    real_inner_smul_right, ← dist_eq_norm, hA, hB]
  ring

private lemma unit_circle_inner_eq (low θd s t : ℝ) :
    let α := θd - low
    ⟪unitVec (low + s), (unitVec low + t • unitVec θd) - unitVec (low + s)⟫ =
      t * cos (s - α) - (1 - cos s) := by
  intro α
  rw [inner_sub_right, inner_add_right, real_inner_smul_right,
    inner_unitVec_unitVec, inner_unitVec_unitVec, inner_unitVec_unitVec]
  rw [show low + s - low = s by ring,
      show low + s - θd = s - α by unfold α; ring,
      sub_self, cos_zero]
  ring

private lemma unit_circle_q_out {low θd t : ℝ} (ht : 0 < t)
    (hca : 0 < cos (θd - low)) :
    1 < ‖unitVec low + t • unitVec θd‖ := by
  have hsq : ‖unitVec low + t • unitVec θd‖ ^ 2 =
      1 + 2 * t * cos (θd - low) + t ^ 2 := by
    rw [norm_add_sq_real, norm_unitVec, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
      norm_unitVec, mul_one, real_inner_smul_right, inner_unitVec_unitVec,
      show low - θd = -(θd - low) by ring, cos_neg]
    ring
  nlinarith [norm_nonneg (unitVec low + t • unitVec θd)]

private lemma turn_unitVec_prod (a b c : ℝ) :
    turn (unitVec a) (unitVec b) (unitVec c) =
      4 * sin ((b - a) / 2) * sin ((c - b) / 2) * sin ((c - a) / 2) := by
  have h1 : turn (unitVec a) (unitVec b) (unitVec c) =
      sin (b - a) + sin (c - b) + sin (a - c) := by
    unfold turn
    change (cos b - cos a) * (sin c - sin a) - (sin b - sin a) * (cos c - cos a) = _
    rw [sin_sub b a, sin_sub c b, sin_sub a c]
    ring
  rw [h1]
  let u := (b - a) / 2
  let v := (c - b) / 2
  have hba : b - a = 2 * u := by unfold u; ring
  have hcb : c - b = 2 * v := by unfold v; ring
  have hac : a - c = -(2 * (u + v)) := by unfold u v; ring
  have hca : (c - a) / 2 = u + v := by unfold u v; ring
  rw [hba, hcb, hac, hca, sin_neg, Real.sin_two_mul u, Real.sin_two_mul v,
      Real.sin_two_mul (u + v), Real.sin_add u v, Real.cos_add u v]
  have hsu := Real.sin_sq_add_cos_sq u
  have hsv := Real.sin_sq_add_cos_sq v
  rw [show 2 * sin u * cos u + 2 * sin v * cos v +
        -(2 * (sin u * cos v + cos u * sin v) * (cos u * cos v - sin u * sin v)) =
      2 * sin u * cos u * (1 - cos v ^ 2 + sin v ^ 2) +
        2 * sin v * cos v * (1 - cos u ^ 2 + sin u ^ 2) by ring,
      show 1 - cos v ^ 2 + sin v ^ 2 = 2 * sin v ^ 2 by linarith,
      show 1 - cos u ^ 2 + sin u ^ 2 = 2 * sin u ^ 2 by linarith,
      show 2 * u / 2 = u by ring, show 2 * v / 2 = v by ring]
  ring

/-! ## 2. 单位圆弧支撑法向、前驱阻挡、右端点 `Four` 与 `l = 0` 通用模板 -/

private lemma unit_arc_support_normal_collinear {K : Set P} {low Φ s a : ℝ} {q v : P}
    (hs : s ∈ Ioo (0 : ℝ) Φ)
    (harc : ∀ u ∈ Icc (0 : ℝ) Φ, unitVec (low + u) ∈ K)
    (hsup : Support K (unitVec (low + s)) q a v) :
    v - a • unitVec (low + s) =
      ⟪v - a • unitVec (low + s), unitVec (low + s)⟫ • unitVec (low + s) := by
  let γ : ℝ → P := fun u => unitVec (low + u)
  let τ : P := normalVec (low + s)
  have hγ_deriv : HasDerivAt γ τ s := by
    have h1 : HasDerivAt (fun u : ℝ => low + u) 1 s := (hasDerivAt_id s).const_add low
    have h2 : HasDerivAt unitVec (normalVec (low + s)) (low + s) := hasDerivAt_unitVec (low + s)
    exact (h2.scomp s h1).congr_deriv (by simp [τ])
  have hγ_mem : ∀ᶠ u in 𝓝 s, γ u ∈ K :=
    Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2) fun u hu => harc u (Ioo_subset_Icc_self hu)
  have hperp : ⟪v - a • γ s, τ⟫ = 0 := support_normal_perp_tangent hsup hγ_deriv hγ_mem
  have hντ : ⟪γ s, τ⟫ = 0 := by
    rw [dot2]
    change cos (low + s) * (-sin (low + s)) + sin (low + s) * cos (low + s) = 0
    ring
  have hτ_norm : ‖τ‖ = 1 := by
    have h := norm2 τ
    have h0 : τ 0 = -sin (low + s) := rfl
    have h1 : τ 1 = cos (low + s) := rfl
    rw [h0, h1] at h
    nlinarith [Real.sin_sq_add_cos_sq (low + s), norm_nonneg τ]
  exact eq_smul_of_perp_unit (norm_unitVec _) hτ_norm hντ hperp

private lemma unit_arc_B_ne_pt {low Φ s : ℝ} (hs : s ∈ Ioo (0 : ℝ) Φ) (hΦ : Φ < 2 * π) :
    unitVec low ≠ unitVec (low + s) := by
  intro heq
  have hd := norm_unitVec_sub_unitVec_sq low (low + s)
  rw [heq, dist_self, zero_pow (by norm_num : 2 ≠ 0),
    show (low - (low + s)) / 2 = -(s / 2) by ring, sin_neg, neg_sq] at hd
  have hsp : 0 < sin (s / 2) :=
    sin_pos_of_pos_of_lt_pi (by linarith [hs.1]) (by linarith [hs.2])
  nlinarith

/-- **核心通用定理（全部 `l ≥ 1` 无分表一次性闭合）**。 -/
theorem unit_arc_ray_ge1_Ico {K : Set P} {low Φ θd w : ℝ} {σ : ℕ → ℝ} {l : ℕ}
    (hαlo : (0.057 : ℝ) ≤ θd - low) (hαhi : θd - low ≤ (0.059 : ℝ))
    (hΦpos : 0 < Φ) (hΦhi : Φ ≤ (1.4 : ℝ))
    (hwpos : 0 < w) (hwhi : w ≤ (0.07 : ℝ))
    (hl : 1 ≤ l) (hσlo : (0.059 : ℝ) ≤ σ l) (hσhi : σ l ≤ (0.37 : ℝ))
    (harc : ∀ u ∈ Icc (0 : ℝ) Φ, unitVec (low + u) ∈ K)
    (hprev : unitVec low + (w * ((1.18 : ℝ) ^ (l - 1))⁻¹) • unitVec θd ∈ K)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) Φ) :
    let t := w * ((1.18 : ℝ) ^ l)⁻¹
    |s - σ l * t| ≤ dist (unitVec (low + s)) (unitVec low + t • unitVec θd) ∨
      ∀ a v, ¬ Support K (unitVec (low + s)) (unitVec low + t • unitVec θd) a v := by
  intro t
  set α := θd - low
  have ht_pos : 0 < t := by unfold t; positivity
  have ht_le : t ≤ (0.06 : ℝ) := by
    have hpow : (1.18 : ℝ) ≤ (1.18 : ℝ) ^ l := by
      have h1 : (1.18 : ℝ) ^ 1 ≤ (1.18 : ℝ) ^ l := pow_le_pow_right₀ (by norm_num) hl
      simpa using h1
    have hinv : ((1.18 : ℝ) ^ l)⁻¹ ≤ (1.18 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hpow
    calc t = w * ((1.18 : ℝ) ^ l)⁻¹ := rfl
      _ ≤ 0.07 * (1.18 : ℝ)⁻¹ := mul_le_mul hwhi hinv (by positivity) (by norm_num)
      _ ≤ 0.06 := by norm_num
  have hca_lo : (0.998 : ℝ) < cos α := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := α)
    have hsq : α ^ 2 ≤ (0.059 : ℝ) ^ 2 := by nlinarith
    linarith
  have hsa_hi : sin α ≤ (0.059 : ℝ) := (Real.sin_le (by linarith)).trans hαhi
  rcases hs.1.eq_or_lt with hs0 | hs_pos
  · left
    rw [← hs0, add_zero, zero_sub, abs_neg]
    have h := abs_label_le_dist_at_anchor (P₀ := unitVec low) (d := unitVec θd)
      (hP := 0) (σ := σ l) (t := t) (norm_unitVec θd) ht_pos.le
      (by rw [abs_of_nonneg (by linarith)]; linarith)
    simpa using h
  rcases le_total s ((1.5 : ℝ) * t) with hsmall | hlarge
  · left
    have hsq : (s - σ l * t) ^ 2 ≤
        dist (unitVec (low + s)) (unitVec low + t • unitVec θd) ^ 2 := by
      rw [unit_circle_dist_sq_eq low θd s t]
      have hA_lo : s ^ 2 - s ^ 4 / 12 ≤ 4 * sin (s / 2) ^ 2 :=
        four_sin_half_sq_ge hs_pos.le (by linarith)
      have hB_lo : -(0.059 : ℝ) * s ≤ cos α - cos (s - α) := by
        rw [show s - α = -(α - s) by ring, cos_neg, Real.cos_sub α s]
        have hcs : cos s ≤ 1 := Real.cos_le_one s
        have hss : sin s ≤ s := Real.sin_le hs_pos.le
        have hsn : 0 ≤ sin s := sin_nonneg_of_nonneg_of_le_pi hs_pos.le (by linarith [pi_gt_three])
        have h1 : 0 ≤ cos α * (1 - cos s) := mul_nonneg (by linarith) (by linarith)
        have h2 : sin α * sin s ≤ 0.059 * s := mul_le_mul hsa_hi hss hsn (by norm_num)
        linarith
      have hB2 : 2 * t * (-(0.059 : ℝ) * s) ≤ 2 * t * (cos α - cos (s - α)) :=
        mul_le_mul_of_nonneg_left hB_lo (by linarith)
      have hdiff : (1 - (σ l) ^ 2) * t ^ 2 + 2 * (σ l - 0.059) * t * s - s ^ 4 / 12 ≤
          (4 * sin (s / 2) ^ 2 + 2 * t * (cos α - cos (s - α)) + t ^ 2) -
            (s - σ l * t) ^ 2 := by
        linarith
      have hs4 : s ^ 4 ≤ ((1.5 : ℝ) * t) ^ 4 := by
        have h2 : s ^ 2 ≤ ((1.5 : ℝ) * t) ^ 2 := by nlinarith
        nlinarith [sq_nonneg s, sq_nonneg ((1.5 : ℝ) * t)]
      have hsig2 : (σ l) ^ 2 ≤ (0.37 : ℝ) ^ 2 := by nlinarith
      have ht2_le : t ^ 2 ≤ (0.06 : ℝ) ^ 2 := by nlinarith
      have hterm2 : 0 ≤ 2 * (σ l - 0.059) * t * s :=
        mul_nonneg (mul_nonneg (by linarith) ht_pos.le) hs_pos.le
      nlinarith [sq_nonneg t]
    nlinarith [sq_abs (s - σ l * t), abs_nonneg (s - σ l * t),
      dist_nonneg (x := unitVec (low + s)) (y := unitVec low + t • unitVec θd)]
  · right
    intro a v hsup
    have hs_ioo : s ∈ Ioo (0 : ℝ) Φ := ⟨hs_pos, hs.2⟩
    have hn_eq := unit_arc_support_normal_collinear hs_ioo harc hsup
    have hB_mem : unitVec low ∈ K := by simpa using harc 0 ⟨le_rfl, hΦpos.le⟩
    have hprev_eq : unitVec low + ((1.18 : ℝ) * t) • unitVec θd =
        unitVec low + (w * ((1.18 : ℝ) ^ (l - 1))⁻¹) • unitVec θd := by
      congr 2; unfold t
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
      change (1.18 : ℝ) * (w * ((1.18 : ℝ) ^ (k + 1))⁻¹) = w * ((1.18 : ℝ) ^ k)⁻¹
      rw [pow_succ']; field_simp
    have hprev_mem : unitVec low + ((1.18 : ℝ) * t) • unitVec θd ∈ K := by
      rw [hprev_eq]; exact hprev
    have hA : dist (unitVec low) (unitVec (low + s)) ^ 2 = 4 * sin (s / 2) ^ 2 := by
      rw [norm_unitVec_sub_unitVec_sq, show (low - (low + s)) / 2 = -(s / 2) by ring, sin_neg, neg_sq]
    have hF : ⟪unitVec (low + s), unitVec θd⟫ = cos (s - α) := by
      rw [inner_unitVec_unitVec]; congr 1; unfold α; ring
    have hCd : ⟪unitVec low, unitVec θd⟫ = cos α := by
      rw [inner_unitVec_unitVec, show low - θd = -α by unfold α; ring, cos_neg]
    apply circle_no_support_of_prev_guard hsup (norm_unitVec _) (norm_unitVec _) (norm_unitVec _)
      (unit_circle_q_out ht_pos (by linarith)) hB_mem (norm_unitVec _)
      (unit_arc_B_ne_pt hs_ioo (by linarith [pi_gt_three])) hprev_mem hn_eq ht_pos (by norm_num)
    rw [hA, hF, hCd]
    have hA_lo : s ^ 2 - s ^ 4 / 12 ≤ 4 * sin (s / 2) ^ 2 :=
      four_sin_half_sq_ge hs_pos.le (by linarith [hs.2])
    have hs2_le : s ^ 2 ≤ (1.4 : ℝ) ^ 2 := by nlinarith [hs_pos, hs.2, hΦhi]
    have hA_s2 : (0.83 : ℝ) * s ^ 2 ≤ 4 * sin (s / 2) ^ 2 := by nlinarith [sq_nonneg s]
    have hF_le : cos (s - α) ≤ 1 := Real.cos_le_one _
    have ht_s : t ≤ (2 / 3 : ℝ) * s := by linarith
    have ht2_s2 : t ^ 2 ≤ (4 / 9 : ℝ) * s ^ 2 := by nlinarith
    have hlhs : (1.18 : ℝ) * cos (s - α) * t ^ 2 ≤ (1.18 : ℝ) * (4 / 9 : ℝ) * s ^ 2 := by
      nlinarith [sq_nonneg t]
    have hrhs : (0.998 : ℝ) * (0.83 : ℝ) * s ^ 2 ≤
        ((1.18 + 1) / 2) * (4 * sin (s / 2) ^ 2) * t + (4 * sin (s / 2) ^ 2) * cos α := by
      nlinarith [sq_nonneg s]
    nlinarith [sq_pos_of_pos hs_pos]

/-- **右端点 `s = Φ`（`exitSite`）通用 `Four` 阻挡定理**：
    因 `W = unitVec high`、`mid = unitVec ((low + high)/2)`、`T = unitVec tip` 均在单位圆上，
    故 `inc W q mid T = turn W mid T * (‖q‖² - 1) < 0` 对所有 `t ∈ (0, 0.07]` 无条件成立。 -/
theorem unit_arc_right_end_four {K : Set P} {low high tip θd t : ℝ}
    (hlow_lo : (-0.997 : ℝ) ≤ low) (hlow_hi : low ≤ (-0.995 : ℝ))
    (hhigh_lo : (0.368 : ℝ) ≤ high) (hhigh_hi : high ≤ (0.371 : ℝ))
    (htip_lo : (0.427 : ℝ) ≤ tip) (htip_hi : tip ≤ (0.430 : ℝ))
    (hαlo : (0.057 : ℝ) ≤ θd - low) (hαhi : θd - low ≤ (0.059 : ℝ))
    (ht_pos : 0 < t) (ht_hi : t ≤ (0.07 : ℝ))
    (hmid_mem : unitVec ((low + high) / 2) ∈ K)
    (hT_mem : unitVec tip ∈ K) :
    Four K (unitVec high) (unitVec low + t • unitVec θd) := by
  let W := unitVec high
  let mid := unitVec ((low + high) / 2)
  let T := unitVec tip
  let q := unitVec low + t • unitVec θd
  have hturn_lin : ∀ ψ : ℝ, turn W q (unitVec ψ) =
      turn W (unitVec low) (unitVec ψ) + t * (sin (ψ - θd) - sin (high - θd)) := by
    intro ψ
    have hd_eq : cos θd * (sin ψ - sin high) - sin θd * (cos ψ - cos high) =
        sin (ψ - θd) - sin (high - θd) := by
      rw [Real.sin_sub ψ θd, Real.sin_sub high θd]; ring
    unfold turn
    change (cos low + t * cos θd - cos high) * (sin ψ - sin high) -
        (sin low + t * sin θd - sin high) * (cos ψ - cos high) =
      ((cos low - cos high) * (sin ψ - sin high) -
        (sin low - sin high) * (cos ψ - cos high)) +
      t * (sin (ψ - θd) - sin (high - θd))
    linarith [congrArg (t * ·) hd_eq]
  have hca_lo : (0.998 : ℝ) < cos (θd - low) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := θd - low)
    have hsq : (θd - low) ^ 2 ≤ (0.059 : ℝ) ^ 2 := by nlinarith
    linarith
  -- 1) turn W q mid > 0
  have hta : 0 < turn W q mid := by
    change 0 < turn W q (unitVec ((low + high) / 2))
    rw [hturn_lin, turn_unitVec_prod]
    have h1l : (0.6 : ℝ) < sin ((high - low) / 2) := by
      have hge := sin_ge_sub_cube (x := (high - low) / 2) (by linarith)
      have hsq : ((high - low) / 2) ^ 2 ≤ (0.684 : ℝ) ^ 2 := by nlinarith
      have hcu : ((high - low) / 2) ^ 3 ≤ (0.684 : ℝ) ^ 3 := by nlinarith
      linarith
    have h2l : (0.32 : ℝ) < sin (((low + high) / 2 - low) / 2) := by
      have hge := sin_ge_sub_cube (x := ((low + high) / 2 - low) / 2) (by linarith)
      have hsq : (((low + high) / 2 - low) / 2) ^ 2 ≤ (0.342 : ℝ) ^ 2 := by nlinarith
      have hcu : (((low + high) / 2 - low) / 2) ^ 3 ≤ (0.342 : ℝ) ^ 3 := by nlinarith
      linarith
    have h3l : (0.32 : ℝ) < sin ((high - (low + high) / 2) / 2) := by
      have hge := sin_ge_sub_cube (x := (high - (low + high) / 2) / 2) (by linarith)
      have hsq : ((high - (low + high) / 2) / 2) ^ 2 ≤ (0.342 : ℝ) ^ 2 := by nlinarith
      have hcu : ((high - (low + high) / 2) / 2) ^ 3 ≤ (0.342 : ℝ) ^ 3 := by nlinarith
      linarith
    have hbase : (0.24 : ℝ) <
        4 * sin ((low - high) / 2) * sin (((low + high) / 2 - low) / 2) *
          sin (((low + high) / 2 - high) / 2) := by
      rw [show (low - high) / 2 = -((high - low) / 2) by ring,
          show ((low + high) / 2 - high) / 2 = -((high - (low + high) / 2) / 2) by ring,
          sin_neg, sin_neg]
      have h12 : (0.192 : ℝ) < sin ((high - low) / 2) * sin (((low + high) / 2 - low) / 2) := by
        nlinarith only [h1l, h2l]
      have hpos1 : (0.24 : ℝ) <
          4 * sin ((high - low) / 2) * sin (((low + high) / 2 - low) / 2) *
            sin ((high - (low + high) / 2) / 2) := by
        nlinarith only [h12, h3l]
      linarith
    have hpert : |sin ((low + high) / 2 - θd) - sin (high - θd)| ≤ 2 := by
      calc |sin ((low + high) / 2 - θd) - sin (high - θd)|
          ≤ |sin ((low + high) / 2 - θd)| + |sin (high - θd)| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
        _ = 2 := by norm_num
    have hlow_t : -(2 * t) ≤ t * (sin ((low + high) / 2 - θd) - sin (high - θd)) := by
      have := (abs_le.mp hpert).1; nlinarith
    linarith
  -- 2) turn W q T < 0
  have htb : turn W q T < 0 := by
    change turn W q (unitVec tip) < 0
    rw [hturn_lin, turn_unitVec_prod]
    have h1l : (0.6 : ℝ) < sin ((high - low) / 2) := by
      have hge := sin_ge_sub_cube (x := (high - low) / 2) (by linarith)
      have hsq : ((high - low) / 2) ^ 2 ≤ (0.684 : ℝ) ^ 2 := by nlinarith
      have hcu : ((high - low) / 2) ^ 3 ≤ (0.684 : ℝ) ^ 3 := by nlinarith
      linarith
    have h2l : (0.6 : ℝ) < sin ((tip - low) / 2) := by
      have hge := sin_ge_sub_cube (x := (tip - low) / 2) (by linarith)
      have hsq : ((tip - low) / 2) ^ 2 ≤ (0.714 : ℝ) ^ 2 := by nlinarith
      have hcu : ((tip - low) / 2) ^ 3 ≤ (0.714 : ℝ) ^ 3 := by nlinarith
      linarith
    have h3l : (0.027 : ℝ) < sin ((tip - high) / 2) := by
      have hge := sin_ge_sub_cube (x := (tip - high) / 2) (by linarith)
      have hsq : ((tip - high) / 2) ^ 2 ≤ (0.031 : ℝ) ^ 2 := by nlinarith
      have hcu : ((tip - high) / 2) ^ 3 ≤ (0.031 : ℝ) ^ 3 := by nlinarith
      linarith
    have hbase : 4 * sin ((low - high) / 2) * sin ((tip - low) / 2) * sin ((tip - high) / 2) <
        -(0.038 : ℝ) := by
      rw [show (low - high) / 2 = -((high - low) / 2) by ring, sin_neg]
      have h12 : (0.36 : ℝ) < sin ((high - low) / 2) * sin ((tip - low) / 2) := by
        nlinarith only [h1l, h2l]
      have hprod : (0.038 : ℝ) <
          4 * sin ((high - low) / 2) * sin ((tip - low) / 2) * sin ((tip - high) / 2) := by
        nlinarith only [h12, h3l]
      linarith
    have hpert : sin (tip - θd) - sin (high - θd) ≤ 0.1 := by
      have hsub : sin (tip - θd) - sin (high - θd) =
          2 * sin ((tip - high) / 2) * cos ((tip + high) / 2 - θd) := by
        have h1' := Real.sin_add ((tip + high) / 2 - θd) ((tip - high) / 2)
        have h2' := Real.sin_sub ((tip + high) / 2 - θd) ((tip - high) / 2)
        rw [show (tip + high) / 2 - θd + (tip - high) / 2 = tip - θd by ring] at h1'
        rw [show (tip + high) / 2 - θd - (tip - high) / 2 = high - θd by ring] at h2'
        linarith
      rw [hsub]
      have hs_le : sin ((tip - high) / 2) ≤ (0.032 : ℝ) :=
        (Real.sin_le (by linarith)).trans (by linarith)
      have hs_nn : 0 ≤ sin ((tip - high) / 2) := by linarith
      have hc_le : cos ((tip + high) / 2 - θd) ≤ 1 := Real.cos_le_one _
      nlinarith
    nlinarith
  -- 3) inc W q mid T = turn W mid T * (‖q‖² - 1) < 0
  have hinc : inc W q mid T < 0 := by
    unfold inc
    rw [norm_unitVec, norm_unitVec, norm_unitVec, sub_self, mul_zero, mul_zero, sub_zero, zero_add]
    have hq_out : 1 < ‖q‖ := unit_circle_q_out ht_pos (by linarith)
    have hq2_pos : 0 < ‖q‖ ^ 2 - 1 ^ 2 := by nlinarith
    have hturn_neg : turn W mid T < 0 := by
      change turn (unitVec high) (unitVec ((low + high) / 2)) (unitVec tip) < 0
      rw [turn_unitVec_prod]
      have h1 : 0 < sin ((high - (low + high) / 2) / 2) :=
        sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_gt_three])
      have h2 : 0 < sin ((tip - (low + high) / 2) / 2) :=
        sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_gt_three])
      have h3 : 0 < sin ((tip - high) / 2) :=
        sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_gt_three])
      rw [show ((low + high) / 2 - high) / 2 = -((high - (low + high) / 2) / 2) by ring, sin_neg]
      nlinarith [mul_pos (mul_pos h1 h2) h3]
    exact mul_neg_of_neg_of_pos hturn_neg hq2_pos
  exact ⟨mid, hmid_mem, T, hT_mem, hta, htb, hinc⟩

private lemma unit_arc_l0_large_neg {K : Set P} {low Φ θd w s_cut : ℝ}
    (hαlo : (0.057 : ℝ) ≤ θd - low) (hαhi : θd - low ≤ (0.059 : ℝ))
    (hΦpos : 0 < Φ) (hΦhi : Φ ≤ (1.4 : ℝ))
    (hw_pos : 0 < w)
    (hcut_pos : 0 < s_cut)
    (hcut_ok : w < 1 - cos s_cut)
    (harc : ∀ u ∈ Icc (0 : ℝ) Φ, unitVec (low + u) ∈ K)
    {s : ℝ} (hs : s ∈ Ioo s_cut Φ) :
    ∀ a v, ¬ Support K (unitVec (low + s)) (unitVec low + w • unitVec θd) a v := by
  intro a v hsup
  have hs_ioo : s ∈ Ioo (0 : ℝ) Φ := ⟨by linarith [hs.1], hs.2⟩
  have hn_eq := unit_arc_support_normal_collinear hs_ioo harc hsup
  set c := ⟪v - a • unitVec (low + s), unitVec (low + s)⟫
  have hB_mem : unitVec low ∈ K := by simpa using harc 0 ⟨le_rfl, hΦpos.le⟩
  have hca_lo : (0.998 : ℝ) < cos (θd - low) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := θd - low)
    have hsq : (θd - low) ^ 2 ≤ (0.059 : ℝ) ^ 2 := by nlinarith
    linarith
  have hq_out : 1 < ‖unitVec low + w • unitVec θd‖ := unit_circle_q_out hw_pos (by linarith)
  have hq_ne : unitVec (low + s) ≠ unitVec low + w • unitVec θd := by
    intro heq
    have := congrArg norm heq
    rw [norm_unitVec] at this
    linarith
  have hc_pos : 0 < c :=
    (circle_support_pos_and_block hsup (norm_unitVec _) hq_out hB_mem (norm_unitVec _)
      (unit_arc_B_ne_pt hs_ioo (by linarith [pi_gt_three])) hn_eq).1
  apply no_support_of_normal_neg hsup hq_ne hn_eq hc_pos.le
  rw [unit_circle_inner_eq]
  have hcos_le : cos (s - (θd - low)) ≤ 1 := Real.cos_le_one _
  have hcos_dec : cos s ≤ cos s_cut :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨hcut_pos.le, by linarith [hs.1, hs.2, hΦhi, pi_gt_three]⟩
      ⟨by linarith [hcut_pos, hs.1], by linarith [hs.2, hΦhi, pi_gt_three]⟩ hs.1.le
  nlinarith

private lemma unit_arc_l0_dist_pos_sigma {low θd w σ₀ s s_hi : ℝ}
    (hαlo : (0.057 : ℝ) ≤ θd - low) (hαhi : θd - low ≤ (0.059 : ℝ))
    (hw_pos : 0 < w) (hσ_lo : (0.059 : ℝ) ≤ σ₀) (_hσ_hi : σ₀ ≤ (0.15 : ℝ))
    (hs0 : 0 ≤ s) (hs_le : s ≤ s_hi) (hs_hi_le : s_hi ≤ (1 : ℝ))
    (hgap : s_hi ^ 4 / 12 ≤ (1 - σ₀ ^ 2) * w ^ 2) :
    |s - σ₀ * w| ≤ dist (unitVec (low + s)) (unitVec low + w • unitVec θd) := by
  have hsq : (s - σ₀ * w) ^ 2 ≤
      dist (unitVec (low + s)) (unitVec low + w • unitVec θd) ^ 2 := by
    rw [unit_circle_dist_sq_eq low θd s w]
    have hA_lo : s ^ 2 - s ^ 4 / 12 ≤ 4 * sin (s / 2) ^ 2 :=
      four_sin_half_sq_ge hs0 (by linarith)
    set α := θd - low
    have hca_lo : (0.998 : ℝ) < cos α := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := α)
      have hsq' : α ^ 2 ≤ (0.059 : ℝ) ^ 2 := by nlinarith
      linarith
    have hsa_hi : sin α ≤ (0.059 : ℝ) := (Real.sin_le (by linarith)).trans hαhi
    have hB_lo : -(0.059 : ℝ) * s ≤ cos α - cos (s - α) := by
      rw [show s - α = -(α - s) by ring, cos_neg, Real.cos_sub α s]
      have hcs : cos s ≤ 1 := Real.cos_le_one s
      have hss : sin s ≤ s := Real.sin_le hs0
      have hsn : 0 ≤ sin s := sin_nonneg_of_nonneg_of_le_pi hs0 (by linarith [pi_gt_three])
      have h1 : 0 ≤ cos α * (1 - cos s) := mul_nonneg (by linarith) (by linarith)
      have h2 : sin α * sin s ≤ 0.059 * s := mul_le_mul hsa_hi hss hsn (by norm_num)
      linarith
    have hB2 : 2 * w * (-(0.059 : ℝ) * s) ≤ 2 * w * (cos α - cos (s - α)) :=
      mul_le_mul_of_nonneg_left hB_lo (by linarith)
    have hs4 : s ^ 4 ≤ s_hi ^ 4 := by
      have h2 : s ^ 2 ≤ s_hi ^ 2 := by nlinarith
      nlinarith [sq_nonneg s, sq_nonneg s_hi]
    have hterm2 : 0 ≤ 2 * (σ₀ - 0.059) * w * s :=
      mul_nonneg (mul_nonneg (by linarith) hw_pos.le) hs0
    linarith
  nlinarith [sq_abs (s - σ₀ * w), abs_nonneg (s - σ₀ * w),
    dist_nonneg (x := unitVec (low + s)) (y := unitVec low + w • unitVec θd)]

/-! ## 3. 真实构型 `Plan` 的参数包围盒与单位圆映射 -/

private lemma plan_angle_boxes (p : Plan) :
    (-0.9962 : ℝ) ≤ p.low ∧ p.low ≤ (-0.9961 : ℝ) ∧
    (0.3696 : ℝ) ≤ p.high ∧ p.high ≤ (0.3697 : ℝ) ∧
    (0.4283 : ℝ) ≤ p.tip ∧ p.tip ≤ (0.4284 : ℝ) ∧
    (0.0581 : ℝ) ≤ (-0.938 : ℝ) - p.low ∧ (-0.938 : ℝ) - p.low ≤ (0.0582 : ℝ) ∧
    0 < p.high - p.low ∧ p.high - p.low ≤ (1.4 : ℝ) := by
  have hG := DT.Lean20B.G_mem_box p.ideal
  have hH := DT.Lean20B.H_mem_box p.ideal
  have hB := DT.Lean23M.b_tight_mem p
  have hα : aTIv.mem p.α := p.ideal.sel.stat.2.2.2.2.2.2.2.2.1
  change p.G ∈ Icc DT.Lean20B.gLo DT.Lean20B.gHi at hG
  change p.H ∈ Icc DT.Lean20B.hLo DT.Lean20B.hHi at hH
  simp only [DT.Lean20B.gLo, DT.Lean20B.gHi, DT.Lean20B.hLo, DT.Lean20B.hHi] at hG hH
  simp only [Iv.mem, DT.Lean23M.intervalB, aTIv, DT.Anchored19.BBZ,
    DT.Lean20A.rBZ, SR, S] at hB hα
  norm_num at hB hα
  have hlow : p.low = p.G - p.B := rfl
  have hhigh : p.high = -p.H - p.α := rfl
  have htip : p.tip = p.G + p.B := rfl
  exact ⟨by linarith [hG.1, hB.2], by linarith [hG.2, hB.1],
    by linarith [hH.2, hα.2], by linarith [hH.1, hα.1],
    by linarith [hG.1, hB.1], by linarith [hG.2, hB.2],
    by linarith [hG.2, hB.1], by linarith [hG.1, hB.2],
    by linarith [p.corners.1], by linarith [hG.1, hB.2, hH.1, hα.1]⟩

private lemma plan_wB_bounds (p : Plan) :
    (0.067 : ℝ) ≤ 0.04 / p.R ∧ 0.04 / p.R ≤ (0.0685 : ℝ) := by
  have hR := DT.Lean23M.R_mem p
  simp only [Iv.mem, DT.Lean23M.RIv, SR, S] at hR
  norm_num at hR
  have hRpos := p.rpos
  exact ⟨(le_div_iff₀ hRpos).mpr (by linarith [hR.2]),
    (div_le_iff₀ hRpos).mpr (by linarith [hR.1])⟩

private lemma m_tight_bounds (p : Plan) :
    (0.00075838 : ℝ) ≤ p.m ∧ p.m ≤ (0.00075840 : ℝ) := by
  have hm := DT.Lean24H.m_mem p
  simp only [Iv.mem, DT.Lean24H.mIv, DT.Lean24H.dTptHIv, DT.Lean20C.scaleIv,
    Iv.mul, fdiv, cdiv, SR, S] at hm
  norm_num at hm
  exact ⟨by linarith [hm.1], by linarith [hm.2]⟩

private lemma plan_m_pos' (p : Plan) : 0 < p.m := by
  linarith [(m_tight_bounds p).1]

private lemma plan_wU_bounds (p : Plan) :
    let wU := 0.02 * p.m / (p.k ^ 2 * p.R)
    (0.01869 : ℝ) ≤ wU ∧ wU ≤ (0.01870 : ℝ) := by
  intro wU
  have hR := DT.Lean23M.R_mem p
  have ⟨hm_lo, hm_hi⟩ := m_tight_bounds p
  have hk := DT.Lean20C.scale_mem_of_ideal p.ideal
  simp only [Iv.mem, DT.Lean23M.RIv, DT.Lean20C.scaleIv, SR, S] at hR hk
  norm_num at hR hk
  have hRpos := p.rpos
  have hkpos : 0 < p.k := p.pars.hk_pos
  have hden_pos : 0 < p.k ^ 2 * p.R := by positivity
  have hk_lo : (0.0370425 : ℝ) ≤ p.k := by change _ ≤ scale p.s p.G p.B; linarith [hk.1]
  have hk_hi : p.k ≤ (0.0370428 : ℝ) := by change scale p.s p.G p.B ≤ _; linarith [hk.2]
  have hk2_lo : (0.0370425 : ℝ) ^ 2 ≤ p.k ^ 2 := by nlinarith only [hk_lo, hkpos]
  have hk2_hi : p.k ^ 2 ≤ (0.0370428 : ℝ) ^ 2 := by nlinarith only [hk_hi, hkpos]
  have hden_lo : (0.0370425 : ℝ) ^ 2 * (0.591346188 : ℝ) ≤ p.k ^ 2 * p.R := by
    nlinarith only [hk2_lo, hR.1, hRpos]
  have hden_hi : p.k ^ 2 * p.R ≤ (0.0370428 : ℝ) ^ 2 * (0.591346219 : ℝ) := by
    nlinarith only [hk2_hi, hR.2, hRpos]
  exact ⟨(le_div_iff₀ hden_pos).mpr (by nlinarith only [hm_lo, hden_hi]),
    (div_le_iff₀ hden_pos).mpr (by nlinarith only [hm_hi, hden_lo])⟩

private lemma coeffB_ge1_bounds {n : ℕ} (hn : 1 ≤ n) :
    (0.059 : ℝ) ≤ coeffB n ∧ coeffB n ≤ (0.37 : ℝ) := by
  have ⟨h0, h1⟩ := coeffB_bounds n
  have hlo : (0.059 : ℝ) ≤ coeffB n := by
    unfold coeffB
    have hmem : ∀ x ∈ ([0.34265781361679437, 0.3645511430918634, 0.3618083995980442,
      0.3594661016443229, 0.35746807111092216, 0.3557653732741187, 0.3543155641664301,
      0.35308196151060905, 0.35203295835985166, 0.35114139033756886, 0.3503839615506791,
      0.3497407300297095, 0.3491946512206592, 0.3487311759714196, 0.3483378989149326,
      0.34800425246694144, 0.3477212416909184, 0.34748121538760135, 0.3472776690512821,
      0.3471050756691707, 0.3469587407821082, 0.34683467827913705, 0.346729504744678,
      0.3466403488923218, 0.346564774670227, 0.34650071528981163, 0.3464464182010022,
      0.34640039686217694, 0.3463613908022866, 0.34632833128222495, 0.34630031195592254,
      0.3462765653856918, 0.3462564396551337, 0.34623938300710555, 0.346224927545757,
      0.34621267666665984, 0.22859965537013704, 0.3461934952770329, 0.33303454371876795,
      0.33303454371876795, 0.33303454371876795, 0.33303454371876795, 0.33303454371876795,
      0.33303454371876795, 0.33303454371876795] : List ℝ), (0.059 : ℝ) ≤ x := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
        rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
        rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> norm_num
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hmin : min n 45 = min m 44 + 1 := by omega
    rw [hmin]
    have htail : ∀ (a : ℝ) (l : List ℝ) (k : ℕ), (a :: l).getD (k + 1) 0 = l.getD k 0 := fun _ _ _ => rfl
    rw [htail, List.getD_eq_getElem?_getD]
    cases hx : ([0.34265781361679437, 0.3645511430918634, 0.3618083995980442,
      0.3594661016443229, 0.35746807111092216, 0.3557653732741187, 0.3543155641664301,
      0.35308196151060905, 0.35203295835985166, 0.35114139033756886, 0.3503839615506791,
      0.3497407300297095, 0.3491946512206592, 0.3487311759714196, 0.3483378989149326,
      0.34800425246694144, 0.3477212416909184, 0.34748121538760135, 0.3472776690512821,
      0.3471050756691707, 0.3469587407821082, 0.34683467827913705, 0.346729504744678,
      0.3466403488923218, 0.346564774670227, 0.34650071528981163, 0.3464464182010022,
      0.34640039686217694, 0.3463613908022866, 0.34632833128222495, 0.34630031195592254,
      0.3462765653856918, 0.3462564396551337, 0.34623938300710555, 0.346224927545757,
      0.34621267666665984, 0.22859965537013704, 0.3461934952770329, 0.33303454371876795,
      0.33303454371876795, 0.33303454371876795, 0.33303454371876795, 0.33303454371876795,
      0.33303454371876795, 0.33303454371876795] : List ℝ)[min m 44]? with
    | none =>
      exfalso
      have hlen := (List.getElem?_eq_none_iff.mp hx)
      simp only [List.length_cons, List.length_nil] at hlen; omega
    | some a => exact hmem a (List.mem_of_getElem? hx)
  exact ⟨hlo, by linarith⟩

private lemma coeffU_bounds (n : ℕ) : (0.059 : ℝ) ≤ coeffU n ∧ coeffU n ≤ (0.37 : ℝ) := by
  unfold coeffU
  constructor
  · rw [List.getD_eq_getElem?_getD]
    cases hx : ([0.08746550882220476, 0.2831406035061688, 0.3513335591305946, 0.35054719214279106,
      0.3498793317913853, 0.34931230536050606, 0.3488310232847058, 0.34842261633576616,
      0.3480761195974273, 0.3477821983573852, 0.34753291118190577, 0.3473215060950096,
      0.34714224514410774, 0.3469902542695494, 0.346861394659017, 0.34675215295684486,
      0.34665954749660005, 0.34658104830337827, 0.34651450926326743, 0.3464581099166038,
      0.3464103064712351, 0.3463697897636024, 0.34633544973250724, 0.3463063452920117,
      0.346281678545022, 0.34626077311045683, 0.34624305566829194, 0.34622804013816544,
      0.3462153145830144, 0.3462045296274612, 0.34619538987787996, 0.3461876441431635,
      0.34618107947431437, 0.34617551635456284, 0.34617080173750003, 0.34616680642421355,
      0.3461634209404939, 0.34616055096027565, 0.346158118695102, 0.333023440261762,
      0.333023440261762, 0.333023440261762, 0.333023440261762, 0.333023440261762,
      0.333023440261762, 0.333023440261762] : List ℝ)[min n 45]? with
    | none =>
      exfalso; have hlen := List.getElem?_eq_none_iff.mp hx
      simp only [List.length_cons, List.length_nil] at hlen; omega
    | some a =>
      have hm := List.mem_of_getElem? hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
        rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
        rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · rw [List.getD_eq_getElem?_getD]
    cases hx : ([0.08746550882220476, 0.2831406035061688, 0.3513335591305946, 0.35054719214279106,
      0.3498793317913853, 0.34931230536050606, 0.3488310232847058, 0.34842261633576616,
      0.3480761195974273, 0.3477821983573852, 0.34753291118190577, 0.3473215060950096,
      0.34714224514410774, 0.3469902542695494, 0.346861394659017, 0.34675215295684486,
      0.34665954749660005, 0.34658104830337827, 0.34651450926326743, 0.3464581099166038,
      0.3464103064712351, 0.3463697897636024, 0.34633544973250724, 0.3463063452920117,
      0.346281678545022, 0.34626077311045683, 0.34624305566829194, 0.34622804013816544,
      0.3462153145830144, 0.3462045296274612, 0.34619538987787996, 0.3461876441431635,
      0.34618107947431437, 0.34617551635456284, 0.34617080173750003, 0.34616680642421355,
      0.3461634209404939, 0.34616055096027565, 0.346158118695102, 0.333023440261762,
      0.333023440261762, 0.333023440261762, 0.333023440261762, 0.333023440261762,
      0.333023440261762, 0.333023440261762] : List ℝ)[min n 45]? with
    | none => norm_num
    | some a =>
      have hm := List.mem_of_getElem? hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
        rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
        rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

private lemma coeffR0_ge1_bounds {n : ℕ} (hn : 1 ≤ n) :
    (0.059 : ℝ) ≤ coeffR0 n ∧ coeffR0 n ≤ (0.37 : ℝ) := by
  unfold coeffR0
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hmin : min n 45 = min m 44 + 1 := by omega
  rw [hmin]
  have htail : ∀ (a : ℝ) (l : List ℝ) (k : ℕ), (a :: l).getD (k + 1) 0 = l.getD k 0 := fun _ _ _ => rfl
  rw [htail, List.getD_eq_getElem?_getD]
  cases hx : ([0.08671091245981524, 0.28225017979561107, 0.35054719212457935,
    0.3498793318768118, 0.34931230533546137, 0.3488310233834063, 0.34842261632746274,
    0.3480761195905766, 0.3477821983508338, 0.3475329113486643, 0.34732150600949563,
    0.34714224516773384, 0.34699025424095176, 0.3468613947761858, 0.3467521531866353,
    0.3466595477806171, 0.34658104858859595, 0.3465145098145652, 0.34645810966890356,
    0.34641030740739026, 0.3463697898244714, 0.3463354502999177, 0.3463063457338929,
    0.34628167964583484, 0.34626077310725156, 0.3462430559942472, 0.34622804100946125,
    0.3462153142450753, 0.3462045334675555, 0.3461953891407288, 0.34618764592604806,
    0.34618108407533826, 0.3461755127733945, 0.3461708054371061, 0.3461668076762206,
    0.3461634215906471, 0.3461605661346734, 0.34615812716183675, 0.33302347812277777,
    0.33302347812277777, 0.33302347812277777, 0.33302347812277777, 0.33302347812277777,
    0.33302347812277777, 0.33302347812277777] : List ℝ)[min m 44]? with
  | none =>
    exfalso; have hlen := List.getElem?_eq_none_iff.mp hx
    simp only [List.length_cons, List.length_nil] at hlen; omega
  | some a =>
    have hm := List.mem_of_getElem? hx
    dsimp only [Option.getD]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> constructor <;> norm_num

private lemma coeffR0_zero_eq : coeffR0 0 = (-0.07900033105006876 : ℝ) := by
  unfold coeffR0; norm_num

/-! ## 4. 缩放、相似拉回与成员关系 -/

/-- 将 `Support W (O + R • x) (O + R • y) s v` 拉回至单位圆坐标系。 -/
private lemma support_pull_unit {W : Set P} {O x y v : P} {R s : ℝ}
    (hR : 0 < R) (hsup : Support W (O + R • x) (O + R • y) s v) :
    ∃ a u, Support ((fun z : P => O + R • z) ⁻¹' W) x y a u := by
  let a0 : ℝ := s * R
  let u0 : P := v - s • O
  have hN_pos : 0 < a0 + ‖u0‖ := by
    have ha0_nn : 0 ≤ a0 := mul_nonneg hsup.1 hR.le
    have hu0_nn : 0 ≤ ‖u0‖ := norm_nonneg u0
    rcases (add_nonneg ha0_nn hu0_nn).eq_or_lt with h0 | hpos
    · exfalso
      have ha0_z : a0 = 0 := by linarith
      have hu0_z : ‖u0‖ = 0 := by linarith
      have hs_z : s = 0 := (mul_eq_zero.mp ha0_z).resolve_right hR.ne'
      have hv_z : v = 0 := by
        have := norm_eq_zero.mp hu0_z
        simpa [u0, hs_z] using this
      have hsum := hsup.2.1
      rw [hs_z, hv_z, norm_zero] at hsum
      norm_num at hsum
    · exact hpos
  let N : ℝ := a0 + ‖u0‖
  have hval_rel : ∀ z : P,
      val s v (O + R • z) = (R * N) * val (a0 / N) (N⁻¹ • u0) z + val s v O := by
    intro z
    unfold val
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hR, mul_pow,
      real_inner_smul_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_left, inner_sub_left, real_inner_smul_left]
    have h1 : R * N * (a0 / N * ‖z‖ ^ 2 - 2 * (N⁻¹ * (⟪v, z⟫ - s * ⟪O, z⟫))) =
        s * R ^ 2 * ‖z‖ ^ 2 - 2 * R * (⟪v, z⟫ - s * ⟪O, z⟫) := by
      have hNne : N ≠ 0 := hN_pos.ne'
      unfold a0; field_simp [hNne]
    rw [h1]; ring
  have hRN_pos : 0 < R * N := mul_pos hR hN_pos
  refine ⟨a0 / N, N⁻¹ • u0, div_nonneg (mul_nonneg hsup.1 hR.le) hN_pos.le, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hN_pos), div_eq_inv_mul, ← mul_add]
    exact inv_mul_cancel₀ hN_pos.ne'
  · have hxy := hsup.2.2.1
    rw [hval_rel y, hval_rel x] at hxy
    have : R * N * (val (a0 / N) (N⁻¹ • u0) y - val (a0 / N) (N⁻¹ • u0) x) = 0 := by linarith
    exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hRN_pos.ne')).symm
  · intro z hz
    have hxz := hsup.2.2.2 (O + R • z) hz
    rw [hval_rel x, hval_rel z] at hxz
    have : 0 ≤ R * N * (val (a0 / N) (N⁻¹ • u0) z - val (a0 / N) (N⁻¹ • u0) x) := by linarith
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right this hRN_pos)

/-- 将 `Support W (simIter E k j x) (simIter E k j y) s v` 拉回至第 0 层（不依赖 `pt j '' K ⊆ K`）。 -/
private lemma support_pull_simIter (p : Plan) (j : ℕ) {W : Set P} {x y v : P} {s : ℝ}
    (hsup : Support W (simIter p.E p.k j x) (simIter p.E p.k j y) s v) :
    ∃ a u, Support (simIter p.E p.k j ⁻¹' W) x y a u := by
  change Support W (p.pt j x) (p.pt j y) s v at hsup
  rw [← built_g_iter_eq_pt p j x, ← built_g_iter_eq_pt p j y] at hsup
  obtain ⟨a, u, hpull⟩ := support_pull_preimage_iter p.built.g j hsup
  refine ⟨a, u, support_mono ?_ hpull⟩
  intro z hz
  change p.built.g.f^[j] z ∈ W
  rwa [built_g_iter_eq_pt p j z]

/-- 复合拉回：从 `p.rep j` 的地面 `W` 直接拉回至 `p.turn` 的单位圆坐标系。 -/
private lemma support_pull_rep_unit (p : Plan) (j : ℕ) {W : Set P} {x y v : P} {s : ℝ}
    (hsup : Support W (simIter p.E p.k j (p.O + p.R • x))
      (simIter p.E p.k j (p.O + p.R • y)) s v) :
    ∃ a u, Support ((fun z : P => simIter p.E p.k j (p.O + p.R • z)) ⁻¹' W) x y a u := by
  obtain ⟨a1, u1, h1⟩ := support_pull_simIter p j hsup
  obtain ⟨a2, u2, h2⟩ := support_pull_unit p.rpos h1
  exact ⟨a2, u2, h2⟩

private lemma turn_pt_mem_unit (p : Plan) {θ : ℝ} (hθ : θ ∈ Icc p.low p.high) :
    switchArcPt p.O p.R θ ∈ ground p.unit :=
  ⟨(switchArcPt p.O p.R θ, switchArcLabel (p.v p.G) p.R p.G p.B θ),
    Or.inl (Or.inl (Or.inl ⟨θ, hθ, rfl⟩)), rfl⟩

private lemma rep_turn_mem_pool (p : Plan) (j : ℕ) {θ : ℝ} (hθ : θ ∈ Icc p.low p.high) :
    simIter p.E p.k j (switchArcPt p.O p.R θ) ∈ p.pool := by
  left
  refine mem_iUnion.mpr ⟨j, ?_⟩
  exact ⟨switchArcPt p.O p.R θ, turn_pt_mem_unit p hθ, rfl⟩

private lemma rep_turn_mem_K (p : Plan) (j : ℕ) {θ : ℝ} (hθ : θ ∈ Icc p.low p.high) :
    simIter p.E p.k j (switchArcPt p.O p.R θ) ∈ p.built.K :=
  pool_subset_K p (rep_turn_mem_pool p j hθ)

private lemma topSite_mem_unit (p : Plan) : p.topSite ∈ p.unit :=
  Or.inl (Or.inl (Or.inr (mem_singleton p.topSite)))

private lemma rep_topSite_mem_pool (p : Plan) (j : ℕ) :
    simIter p.E p.k j p.T ∈ p.pool := by
  left
  refine mem_iUnion.mpr ⟨j, ?_⟩
  exact ⟨p.T, ⟨p.topSite, topSite_mem_unit p, rfl⟩, rfl⟩

private lemma rep_topSite_mem_K (p : Plan) (j : ℕ) :
    simIter p.E p.k j p.T ∈ p.built.K :=
  pool_subset_K p (rep_topSite_mem_pool p j)

private lemma rb_guard_mem_K (p : Plan) (l : ℕ) :
    (guard p.botSite (-0.938) 0.04 coeffB l).1 ∈ p.built.K := by
  left; left; left
  change (guard p.botSite (-0.938) 0.04 coeffB l).1 ∈ ground p.head
  unfold Plan.head Plan.outer Plan.rb
  simp only [ground_union, ground_ray]
  exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inr ⟨l, rfl⟩))))

private lemma ru_guard_mem_K (p : Plan) (l : ℕ) :
    (guard (p.rep 1 p.botSite) 0.938 (0.02 * p.m / p.k) coeffU l).1 ∈ p.built.K := by
  left; left; left
  change (guard (p.rep 1 p.botSite) 0.938 (0.02 * p.m / p.k) coeffU l).1 ∈ ground p.head
  unfold Plan.head Plan.outer Plan.ru
  simp only [ground_union, ground_ray]
  exact Or.inr (Or.inr (Or.inr ⟨l, rfl⟩))

private lemma rr0_guard_mem_pool (p : Plan) (l : ℕ) :
    (guard (p.rep 2 p.botSite) (-0.938) (0.02 * p.m) coeffR0 l).1 ∈ p.pool := by
  left
  refine mem_iUnion.mpr ⟨0, ?_⟩
  rw [Plan.pt, simIter_zero_image]
  refine ⟨guard (p.rep 2 p.botSite) (-0.938) (0.02 * p.m) coeffR0 l, ?_, rfl⟩
  exact Or.inr (Or.inl (Or.inr (Or.inr ⟨l, rfl⟩)))

private lemma plan_simIter_dist (p : Plan) (j : ℕ) (x y : P) :
    dist (simIter p.E p.k j x) (simIter p.E p.k j y) = p.k ^ j * dist x y :=
  simIter_dist p.pars.hk_pos.le j x y

private lemma exit_label_eq (p : Plan) :
    switchArcLabel (p.v p.G) p.R p.G p.B p.high = p.hw := by
  unfold switchArcLabel Plan.hw switchExitLabel Plan.high
  have hH : p.H = -p.G - p.B + p.α := p.pars.hH_eq
  rw [hH]; ring

private lemma simIter_one_add_smul_unitVec (E : P) (k : ℝ) (z : P) (t θ : ℝ) :
    simIter E k 1 (z + t • unitVec θ) = simIter E k 1 z + (k * t) • unitVec (-θ) := by
  unfold simIter simStep
  simp only [Function.iterate_one]
  apply PiLp.ext; intro i; fin_cases i
  · change E 0 + k * (z 0 + t * cos θ - E 0) =
      E 0 + k * (z 0 - E 0) + (k * t) * cos (-θ)
    rw [cos_neg]; ring
  · change E 1 + k * (-(z 1 + t * sin θ - E 1)) =
      E 1 + k * (-(z 1 - E 1)) + (k * t) * sin (-θ)
    rw [sin_neg]; ring

private lemma simIter_two_add_smul_unitVec (E : P) (k : ℝ) (z : P) (t θ : ℝ) :
    simIter E k 2 (z + t • unitVec θ) = simIter E k 2 z + (k ^ 2 * t) • unitVec θ := by
  rw [simIter_succ, simIter_one_add_smul_unitVec]
  unfold simStep
  apply PiLp.ext; intro i; fin_cases i
  · change E 0 + k * ((simIter E k 1 z) 0 + (k * t) * cos (-θ) - E 0) =
      E 0 + k * ((simIter E k 1 z) 0 - E 0) + (k ^ 2 * t) * cos θ
    rw [cos_neg]; ring
  · change E 1 + k * (-((simIter E k 1 z) 1 + (k * t) * sin (-θ) - E 1)) =
      E 1 + k * (-((simIter E k 1 z) 1 - E 1)) + (k ^ 2 * t) * sin θ
    rw [sin_neg]; ring

private lemma simIter_two_sub (E : P) (k : ℝ) (x y : P) :
    simIter E k 2 x - simIter E k 2 y = k ^ 2 • (x - y) := by
  rw [simIter_succ, simIter_succ]
  unfold simStep
  apply PiLp.ext; intro i; fin_cases i
  · change (E 0 + k * (E 0 + k * (x 0 - E 0) - E 0)) -
      (E 0 + k * (E 0 + k * (y 0 - E 0) - E 0)) = k ^ 2 * (x 0 - y 0)
    ring
  · change (E 1 + k * (-(E 1 + k * (-(x 1 - E 1)) - E 1))) -
      (E 1 + k * (-(E 1 + k * (-(y 1 - E 1)) - E 1))) = k ^ 2 * (x 1 - y 1)
    ring

private lemma labelIter_add (L k : ℝ) (j : ℕ) (a b : ℝ) :
    labelIter L k j (a + b) = labelIter L k j a + k ^ j * b := by
  unfold labelIter; ring

private lemma switchArcLabel_sub_bot (p : Plan) (u : ℝ) :
    switchArcLabel (p.v p.G) p.R p.G p.B (p.low + u) = p.v p.G + p.R * u := by
  unfold switchArcLabel Plan.low; ring

private lemma switchArcPt_eq_O_add (p : Plan) (u : ℝ) :
    switchArcPt p.O p.R (p.low + u) = p.O + p.R • unitVec (p.low + u) := rfl

private lemma bot_eq_O_add (p : Plan) :
    p.bot = p.O + p.R • unitVec p.low := (p.low_eq).symm

private lemma T_eq_O_add (p : Plan) :
    p.T = p.O + p.R • unitVec p.tip := (p.tip_eq).symm

private lemma W_eq_O_add (p : Plan) :
    p.W = p.O + p.R • unitVec p.high := (p.high_eq).symm

/-- 统一的 `t = 0`（锚点 `p.rep j p.botSite`）对 `p.rep j '' p.turn` 的 `Agrees`。 -/
private lemma rep_turn_vs_bot_anchor (p : Plan) (j : ℕ) (W : Set P) :
    ∀ x ∈ p.rep j '' p.turn, Agrees p.built W x (p.rep j p.botSite) := by
  rintro _ ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩ a v _ hgap
  dsimp only at hgap ⊢
  by_cases heq : θ = p.low
  · subst heq
    have hlab : switchArcLabel (p.v p.G) p.R p.G p.B p.low = p.v p.G := by
      unfold switchArcLabel Plan.low; ring
    have hpt : switchArcPt p.O p.R p.low = p.bot := p.low_eq
    change dist (simIter p.E p.k j (switchArcPt p.O p.R p.low)) (simIter p.E p.k j p.bot) <
      |labelIter p.L p.k j (p.v p.G) - labelIter p.L p.k j (switchArcLabel (p.v p.G) p.R p.G p.B p.low)| at hgap
    rw [hpt, hlab, dist_self, sub_self, abs_zero] at hgap
    exact (lt_irrefl 0 hgap).elim
  · have hlow_mem : p.low ∈ Icc p.low p.high := ⟨le_rfl, p.corners.1.le⟩
    obtain ⟨hne, htag⟩ := circleArcTag_rep_turn p j hθ hlow_mem heq
    have hpt : switchArcPt p.O p.R p.low = p.bot := p.low_eq
    rw [hpt] at hne htag
    exact ⟨hne, Or.inr (Or.inr (Or.inl ⟨j, htag⟩))⟩

/-- 统一的 `s = 0`（锚点 `p.rep j p.botSite`）对同起点射线 `guard (p.rep j p.botSite) θ_j w_j σ l` 的 `Agrees`。 -/
private lemma rep_bot_vs_guard (p : Plan) (j : ℕ) (W : Set P)
    {θ_j w_j : ℝ} {σ : ℕ → ℝ} (hw : 0 ≤ w_j) (hσ : ∀ l, |σ l| ≤ 1) (l : ℕ) :
    Agrees p.built W (p.rep j p.botSite) (guard (p.rep j p.botSite) θ_j w_j σ l) := by
  apply agrees_of_label_or_no_support; left
  have h := abs_label_le_dist_at_anchor (P₀ := (p.rep j p.botSite).1) (d := unitVec θ_j)
    (hP := (p.rep j p.botSite).2) (σ := σ l) (t := w_j * ((1.18 : ℝ) ^ l)⁻¹)
    (norm_unitVec θ_j) (by positivity) (hσ l)
  change |(p.rep j p.botSite).2 + w_j * ((1.18 : ℝ) ^ l)⁻¹ * σ l - (p.rep j p.botSite).2| ≤
    dist (p.rep j p.botSite).1 ((p.rep j p.botSite).1 + (w_j * ((1.18 : ℝ) ^ l)⁻¹) • unitVec θ_j)
  rwa [mul_comm (w_j * ((1.18 : ℝ) ^ l)⁻¹) (σ l)]

/-- 统一的右端点 `s = Φ`（`p.rep j p.exitSite`）经 `Four` 闭合所有 `l : ℕ`。 -/
private lemma rep_exit_vs_guard_four (p : Plan) (j : ℕ) {W : Set P}
    {θ_j w_j w_unit : ℝ} {σ : ℕ → ℝ} {l : ℕ}
    (hw_pos : 0 < w_unit) (hw_hi : w_unit ≤ (0.07 : ℝ))
    (hguard_eq : (guard (p.rep j p.botSite) θ_j w_j σ l).1 =
      simIter p.E p.k j (p.O + p.R • (unitVec p.low + (w_unit * ((1.18 : ℝ) ^ l)⁻¹) • unitVec (-0.938))))
    (hmid_mem : simIter p.E p.k j (p.O + p.R • unitVec ((p.low + p.high) / 2)) ∈ W)
    (hT_mem : simIter p.E p.k j (p.O + p.R • unitVec p.tip) ∈ W) :
    Agrees p.built W (p.rep j p.exitSite) (guard (p.rep j p.botSite) θ_j w_j σ l) := by
  apply agrees_of_label_or_no_support; right
  intro a v hsup
  have hW_eq : (p.rep j p.exitSite).1 = simIter p.E p.k j (p.O + p.R • unitVec p.high) := by
    change simIter p.E p.k j p.W = _; rw [W_eq_O_add]
  rw [hW_eq, hguard_eq] at hsup
  obtain ⟨a', u', hsup'⟩ := support_pull_rep_unit p j hsup
  have ⟨hl1, hl2, hh1, hh2, ht1, ht2, hα1, hα2, _, _⟩ := plan_angle_boxes p
  have ht_pos : 0 < w_unit * ((1.18 : ℝ) ^ l)⁻¹ := by positivity
  have ht_le : w_unit * ((1.18 : ℝ) ^ l)⁻¹ ≤ (0.07 : ℝ) := by
    have hinv : ((1.18 : ℝ) ^ l)⁻¹ ≤ 1 := by
      have : (1 : ℝ) ≤ (1.18 : ℝ) ^ l := one_le_pow₀ (by norm_num)
      exact inv_le_one_of_one_le₀ this
    nlinarith
  have hfour := unit_arc_right_end_four
    (K := (fun z : P => simIter p.E p.k j (p.O + p.R • z)) ⁻¹' W)
    (θd := -0.938) (t := w_unit * ((1.18 : ℝ) ^ l)⁻¹)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) ht_pos ht_le hmid_mem hT_mem
  exact excludes_four hsup' hfour

/-- 统一的 `l ≥ 1` 闭合引理（同时适用于 `B`、`U`、`R0`）。 -/
private lemma rep_turn_vs_guard_ge1 (p : Plan) (j : ℕ) {W : Set P}
    {θ_j w_j w_unit : ℝ} {σ : ℕ → ℝ} {l : ℕ}
    (hl : 1 ≤ l)
    (hw_pos : 0 < w_unit) (hw_hi : w_unit ≤ (0.07 : ℝ))
    (hw_rel : w_j = p.k ^ j * p.R * w_unit)
    (hσlo : (0.059 : ℝ) ≤ σ l) (hσhi : σ l ≤ (0.37 : ℝ))
    (hguard_eq : ∀ n : ℕ, (guard (p.rep j p.botSite) θ_j w_j σ n).1 =
      simIter p.E p.k j (p.O + p.R • (unitVec p.low + (w_unit * ((1.18 : ℝ) ^ n)⁻¹) • unitVec (-0.938))))
    (harc_mem : ∀ u ∈ Icc (0 : ℝ) (p.high - p.low),
      simIter p.E p.k j (p.O + p.R • unitVec (p.low + u)) ∈ W)
    (hprev_mem : (guard (p.rep j p.botSite) θ_j w_j σ (l - 1)).1 ∈ W)
    (hT_mem : simIter p.E p.k j (p.O + p.R • unitVec p.tip) ∈ W) :
    ∀ x ∈ p.rep j '' p.turn, Agrees p.built W x (guard (p.rep j p.botSite) θ_j w_j σ l) := by
  rintro _ ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
  let u := θ - p.low
  let Φ := p.high - p.low
  have ⟨_, _, _, _, _, _, hα1, hα2, hΦpos, hΦhi⟩ := plan_angle_boxes p
  have hu_icc : u ∈ Icc (0 : ℝ) Φ := ⟨by unfold u; linarith [hθ.1], by unfold u Φ; linarith [hθ.2]⟩
  rcases hu_icc.2.eq_or_lt with hu_eq | hu_lt
  · have hθ_eq : θ = p.high := by unfold u Φ at hu_eq; linarith
    subst hθ_eq
    have hmid_mem : simIter p.E p.k j (p.O + p.R • unitVec ((p.low + p.high) / 2)) ∈ W := by
      have hm := harc_mem (Φ / 2) ⟨by linarith, by linarith⟩
      rwa [show p.low + Φ / 2 = (p.low + p.high) / 2 by unfold Φ; ring] at hm
    have heq_exit : p.rep j (switchArcPt p.O p.R p.high,
        switchArcLabel (p.v p.G) p.R p.G p.B p.high) = p.rep j p.exitSite := by
      congr 1; exact Prod.ext p.high_eq (exit_label_eq p)
    rw [heq_exit]
    exact rep_exit_vs_guard_four p j hw_pos hw_hi (hguard_eq l) hmid_mem hT_mem
  · have hprev' : simIter p.E p.k j
        (p.O + p.R • (unitVec p.low + (w_unit * ((1.18 : ℝ) ^ (l - 1))⁻¹) • unitVec (-0.938))) ∈ W := by
      rw [← hguard_eq (l - 1)]; exact hprev_mem
    have hres := unit_arc_ray_ge1_Ico
      (K := (fun z : P => simIter p.E p.k j (p.O + p.R • z)) ⁻¹' W)
      (by linarith) (by linarith) hΦpos hΦhi hw_pos hw_hi hl hσlo hσhi harc_mem hprev'
      ⟨hu_icc.1, hu_lt⟩
    rcases hres with hdist | hno
    · apply agrees_of_label_or_no_support; left
      have hθ_eq : θ = p.low + u := by unfold u; ring
      rw [hθ_eq]
      have hscale_pos : 0 < p.k ^ j * p.R := mul_pos (pow_pos p.pars.hk_pos j) p.rpos
      have hlab : (guard (p.rep j p.botSite) θ_j w_j σ l).2 -
          (p.rep j (switchArcPt p.O p.R (p.low + u),
            switchArcLabel (p.v p.G) p.R p.G p.B (p.low + u))).2 =
          -(p.k ^ j * p.R) * (u - σ l * (w_unit * ((1.18 : ℝ) ^ l)⁻¹)) := by
        change (labelIter p.L p.k j (p.v p.G) + w_j * ((1.18 : ℝ) ^ l)⁻¹ * σ l) -
          labelIter p.L p.k j (switchArcLabel (p.v p.G) p.R p.G p.B (p.low + u)) = _
        rw [switchArcLabel_sub_bot, labelIter_add, hw_rel]
        ring
      have hdist_eq : dist (p.rep j (switchArcPt p.O p.R (p.low + u),
            switchArcLabel (p.v p.G) p.R p.G p.B (p.low + u))).1
          (guard (p.rep j p.botSite) θ_j w_j σ l).1 =
          p.k ^ j * p.R * dist (unitVec (p.low + u))
            (unitVec p.low + (w_unit * ((1.18 : ℝ) ^ l)⁻¹) • unitVec (-0.938)) := by
        rw [hguard_eq l]
        change dist (simIter p.E p.k j (p.O + p.R • unitVec (p.low + u))) _ = _
        rw [plan_simIter_dist p j, dist_eq_norm, dist_eq_norm,
          show (p.O + p.R • unitVec (p.low + u)) -
              (p.O + p.R • (unitVec p.low + (w_unit * ((1.18 : ℝ) ^ l)⁻¹) • unitVec (-0.938))) =
            p.R • (unitVec (p.low + u) -
              (unitVec p.low + (w_unit * ((1.18 : ℝ) ^ l)⁻¹) • unitVec (-0.938))) by module,
          norm_smul, Real.norm_eq_abs, abs_of_pos p.rpos]
        ring
      rw [hlab, hdist_eq, abs_mul, abs_neg, abs_of_pos hscale_pos]
      exact mul_le_mul_of_nonneg_left hdist hscale_pos.le
    · apply agrees_of_label_or_no_support; right
      intro a v hsup
      have hθ_eq : θ = p.low + u := by unfold u; ring
      rw [hθ_eq] at hsup
      rw [hguard_eq l] at hsup
      obtain ⟨a', u', hsup'⟩ := support_pull_rep_unit p j hsup
      exact hno a' u' hsup'

/-! ## 5. 主定理 1：`Tiles p.built p.built.K p.turn p.rb` -/

private lemma rb_guard_eq_unit (p : Plan) (l : ℕ) :
    (guard p.botSite (-0.938) 0.04 coeffB l).1 =
      simIter p.E p.k 0 (p.O + p.R • (unitVec p.low +
        ((0.04 / p.R) * ((1.18 : ℝ) ^ l)⁻¹) • unitVec (-0.938))) := by
  rw [simIter_zero, smul_add, smul_smul, ← add_assoc, ← bot_eq_O_add]
  change p.bot + (0.04 * ((1.18 : ℝ) ^ l)⁻¹) • unitVec (-0.938) = _
  congr 2
  have hR : p.R ≠ 0 := p.rpos.ne'
  field_simp [hR]

/-- **主定理 1（O 组核心目标）**：对任意 `p : Plan`（无 `p.Bounds` 假设），
    `Tiles p.built p.built.K p.turn p.rb` 完全闭合。 -/
theorem tiles_turn_rb (p : Plan) : Tiles p.built p.built.K p.turn p.rb := by
  intro x hx y hy
  rcases hy with rfl | ⟨l, rfl⟩
  · have h := rep_turn_vs_bot_anchor p 0 p.built.K x (by simpa [Plan.rep, simIter_zero, labelIter] using hx)
    simpa [Plan.rep, simIter_zero, labelIter] using h
  have ⟨_, _, _, _, _, _, hα1, hα2, hΦpos, hΦhi⟩ := plan_angle_boxes p
  have ⟨hw1, hw2⟩ := plan_wB_bounds p
  have hw_pos : 0 < 0.04 / p.R := by linarith
  have harc_mem : ∀ u ∈ Icc (0 : ℝ) (p.high - p.low),
      simIter p.E p.k 0 (p.O + p.R • unitVec (p.low + u)) ∈ p.built.K := by
    intro u hu
    exact rep_turn_mem_K p 0 ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hT_mem : simIter p.E p.k 0 (p.O + p.R • unitVec p.tip) ∈ p.built.K := by
    rw [← T_eq_O_add]; exact rep_topSite_mem_K p 0
  rcases Nat.eq_zero_or_pos l with rfl | hl_pos
  · -- l = 0
    rcases hx with ⟨θ, hθ, rfl⟩
    let u := θ - p.low
    let Φ := p.high - p.low
    have hu_icc : u ∈ Icc (0 : ℝ) Φ := ⟨by unfold u; linarith [hθ.1], by unfold u Φ; linarith [hθ.2]⟩
    rcases hu_icc.2.eq_or_lt with hu_eq | hu_lt
    · have hθ_eq : θ = p.high := by unfold u Φ at hu_eq; linarith
      subst hθ_eq
      have hmid_mem : simIter p.E p.k 0 (p.O + p.R • unitVec ((p.low + p.high) / 2)) ∈ p.built.K := by
        have hm := harc_mem (Φ / 2) ⟨by linarith, by linarith⟩
        rwa [show p.low + Φ / 2 = (p.low + p.high) / 2 by unfold Φ; ring] at hm
      have heq_exit : (switchArcPt p.O p.R p.high,
          switchArcLabel (p.v p.G) p.R p.G p.B p.high) = p.exitSite :=
        Prod.ext p.high_eq (exit_label_eq p)
      dsimp only
      rw [heq_exit]
      simpa [Plan.rep, simIter_zero, labelIter] using
        rep_exit_vs_guard_four p 0 hw_pos (by linarith) (rb_guard_eq_unit p 0) hmid_mem hT_mem
    · rcases le_total u (0.375 : ℝ) with hu_small | hu_big
      · apply agrees_of_label_or_no_support; left
        have hσ0 : coeffB 0 = (0.13790382247530608 : ℝ) := by unfold coeffB; norm_num
        have hdist := unit_arc_l0_dist_pos_sigma (low := p.low) (θd := -0.938)
          (w := 0.04 / p.R) (σ₀ := coeffB 0) (s := u) (s_hi := 0.375)
          (by linarith) (by linarith) hw_pos (by rw [hσ0]; norm_num) (by rw [hσ0]; norm_num)
          hu_icc.1 hu_small (by norm_num)
          (by rw [hσ0]; nlinarith)
        have hθ_eq : θ = p.low + u := by unfold u; ring
        rw [hθ_eq]
        have hlab : (guard p.botSite (-0.938) 0.04 coeffB 0).2 -
            switchArcLabel (p.v p.G) p.R p.G p.B (p.low + u) =
            -p.R * (u - coeffB 0 * (0.04 / p.R)) := by
          rw [switchArcLabel_sub_bot]
          change p.v p.G + 0.04 * ((1.18 : ℝ) ^ 0)⁻¹ * coeffB 0 - (p.v p.G + p.R * u) = _
          have hR : p.R ≠ 0 := p.rpos.ne'
          field_simp [hR]; ring
        have hdist_eq : dist (switchArcPt p.O p.R (p.low + u))
            (guard p.botSite (-0.938) 0.04 coeffB 0).1 =
            p.R * dist (unitVec (p.low + u)) (unitVec p.low + (0.04 / p.R) • unitVec (-0.938)) := by
          rw [rb_guard_eq_unit p 0, simIter_zero, switchArcPt_eq_O_add, dist_eq_norm, dist_eq_norm,
            pow_zero, inv_one, mul_one,
            show (p.O + p.R • unitVec (p.low + u)) -
                (p.O + p.R • (unitVec p.low + (0.04 / p.R) • unitVec (-0.938))) =
              p.R • (unitVec (p.low + u) - (unitVec p.low + (0.04 / p.R) • unitVec (-0.938))) by module,
            norm_smul, Real.norm_eq_abs, abs_of_pos p.rpos]
        rw [hlab, hdist_eq, abs_mul, abs_neg, abs_of_pos p.rpos]
        exact mul_le_mul_of_nonneg_left hdist p.rpos.le
      · rcases hu_big.eq_or_lt with hu_eq' | hu_gt
        · apply agrees_of_label_or_no_support; left
          have hσ0 : coeffB 0 = (0.13790382247530608 : ℝ) := by unfold coeffB; norm_num
          have hdist := unit_arc_l0_dist_pos_sigma (low := p.low) (θd := -0.938)
            (w := 0.04 / p.R) (σ₀ := coeffB 0) (s := u) (s_hi := 0.375)
            (by linarith) (by linarith) hw_pos (by rw [hσ0]; norm_num) (by rw [hσ0]; norm_num)
            hu_icc.1 hu_eq'.symm.le (by norm_num)
            (by rw [hσ0]; nlinarith)
          have hθ_eq : θ = p.low + u := by unfold u; ring
          rw [hθ_eq]
          have hlab : (guard p.botSite (-0.938) 0.04 coeffB 0).2 -
              switchArcLabel (p.v p.G) p.R p.G p.B (p.low + u) =
              -p.R * (u - coeffB 0 * (0.04 / p.R)) := by
            rw [switchArcLabel_sub_bot]
            change p.v p.G + 0.04 * ((1.18 : ℝ) ^ 0)⁻¹ * coeffB 0 - (p.v p.G + p.R * u) = _
            have hR : p.R ≠ 0 := p.rpos.ne'
            field_simp [hR]; ring
          have hdist_eq : dist (switchArcPt p.O p.R (p.low + u))
              (guard p.botSite (-0.938) 0.04 coeffB 0).1 =
              p.R * dist (unitVec (p.low + u)) (unitVec p.low + (0.04 / p.R) • unitVec (-0.938)) := by
            rw [rb_guard_eq_unit p 0, simIter_zero, switchArcPt_eq_O_add, dist_eq_norm, dist_eq_norm,
              pow_zero, inv_one, mul_one,
              show (p.O + p.R • unitVec (p.low + u)) -
                  (p.O + p.R • (unitVec p.low + (0.04 / p.R) • unitVec (-0.938))) =
                p.R • (unitVec (p.low + u) - (unitVec p.low + (0.04 / p.R) • unitVec (-0.938))) by module,
              norm_smul, Real.norm_eq_abs, abs_of_pos p.rpos]
          rw [hlab, hdist_eq, abs_mul, abs_neg, abs_of_pos p.rpos]
          exact mul_le_mul_of_nonneg_left hdist p.rpos.le
        · apply agrees_of_label_or_no_support; right
          intro a v hsup
          dsimp only at hsup
          have hθ_eq : θ = p.low + u := by unfold u; ring
          rw [hθ_eq, switchArcPt_eq_O_add, rb_guard_eq_unit p 0, simIter_zero,
            pow_zero, inv_one, mul_one] at hsup
          obtain ⟨a', u', hsup'⟩ := support_pull_unit p.rpos hsup
          have hcut : 0.04 / p.R < 1 - cos (0.375 : ℝ) := by
            have hc := cos_le_taylor4 (show (0 : ℝ) ≤ 0.375 by norm_num)
            linarith
          exact unit_arc_l0_large_neg (by linarith) (by linarith) hΦpos hΦhi hw_pos
            (by norm_num) hcut (by simpa [simIter_zero] using harc_mem) ⟨hu_gt, hu_lt⟩ a' u' hsup'
  · -- l ≥ 1
    have ⟨hσlo, hσhi⟩ := coeffB_ge1_bounds hl_pos
    have h := rep_turn_vs_guard_ge1 p 0 hl_pos hw_pos (by linarith)
      (by have hR : p.R ≠ 0 := p.rpos.ne'; field_simp [hR])
      hσlo hσhi (rb_guard_eq_unit p) harc_mem (rb_guard_mem_K p (l - 1)) hT_mem
      x (by simpa [Plan.rep, simIter_zero, labelIter] using hx)
    simpa [Plan.rep, simIter_zero, labelIter] using h

/-! ## 6. 主定理 2（复用至层 1）：`Tiles p.built p.built.K (p.rep 1 '' p.turn) p.ru` -/

private lemma ru_guard_eq_unit (p : Plan) (l : ℕ) :
    (guard (p.rep 1 p.botSite) 0.938 (0.02 * p.m / p.k) coeffU l).1 =
      simIter p.E p.k 1 (p.O + p.R • (unitVec p.low +
        ((0.02 * p.m / (p.k ^ 2 * p.R)) * ((1.18 : ℝ) ^ l)⁻¹) • unitVec (-0.938))) := by
  rw [smul_add, smul_smul, ← add_assoc, ← bot_eq_O_add, simIter_one_add_smul_unitVec]
  rw [show -(-0.938 : ℝ) = 0.938 by norm_num]
  change (p.rep 1 p.botSite).1 + (0.02 * p.m / p.k * ((1.18 : ℝ) ^ l)⁻¹) • unitVec 0.938 = _
  congr 2
  have hk : p.k ≠ 0 := p.pars.hk_pos.ne'
  have hR : p.R ≠ 0 := p.rpos.ne'
  field_simp [hk, hR]

/-- **主定理 2（复用至 `p.ru`）**：对任意 `p : Plan`（无 `p.Bounds` 假设），
    `Tiles p.built p.built.K (p.rep 1 '' p.turn) p.ru` 完全闭合。 -/
theorem tiles_rep1_turn_ru (p : Plan) : Tiles p.built p.built.K (p.rep 1 '' p.turn) p.ru := by
  intro x hx y hy
  rcases hy with rfl | ⟨l, rfl⟩
  · exact rep_turn_vs_bot_anchor p 1 p.built.K x hx
  have ⟨_, _, _, _, _, _, hα1, hα2, hΦpos, hΦhi⟩ := plan_angle_boxes p
  set wU := 0.02 * p.m / (p.k ^ 2 * p.R)
  have ⟨hw1, hw2⟩ := plan_wU_bounds p
  change (0.01869 : ℝ) ≤ wU at hw1
  change wU ≤ (0.01870 : ℝ) at hw2
  have hw_pos : 0 < wU := by linarith
  have harc_mem : ∀ u ∈ Icc (0 : ℝ) (p.high - p.low),
      simIter p.E p.k 1 (p.O + p.R • unitVec (p.low + u)) ∈ p.built.K := by
    intro u hu
    exact rep_turn_mem_K p 1 ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hT_mem : simIter p.E p.k 1 (p.O + p.R • unitVec p.tip) ∈ p.built.K := by
    rw [← T_eq_O_add]; exact rep_topSite_mem_K p 1
  rcases Nat.eq_zero_or_pos l with rfl | hl_pos
  · rcases hx with ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
    let u := θ - p.low
    let Φ := p.high - p.low
    have hu_icc : u ∈ Icc (0 : ℝ) Φ := ⟨by unfold u; linarith [hθ.1], by unfold u Φ; linarith [hθ.2]⟩
    rcases hu_icc.2.eq_or_lt with hu_eq | hu_lt
    · have hθ_eq : θ = p.high := by unfold u Φ at hu_eq; linarith
      subst hθ_eq
      have hmid_mem : simIter p.E p.k 1 (p.O + p.R • unitVec ((p.low + p.high) / 2)) ∈ p.built.K := by
        have hm := harc_mem (Φ / 2) ⟨by linarith, by linarith⟩
        rwa [show p.low + Φ / 2 = (p.low + p.high) / 2 by unfold Φ; ring] at hm
      have heq_exit : p.rep 1 (switchArcPt p.O p.R p.high,
          switchArcLabel (p.v p.G) p.R p.G p.B p.high) = p.rep 1 p.exitSite := by
        congr 1; exact Prod.ext p.high_eq (exit_label_eq p)
      rw [heq_exit]
      exact rep_exit_vs_guard_four p 1 hw_pos (by linarith) (ru_guard_eq_unit p 0) hmid_mem hT_mem
    · rcases le_or_gt u (0.205 : ℝ) with hu_small | hu_gt
      · apply agrees_of_label_or_no_support; left
        have hσ0 : coeffU 0 = (0.08746550882220476 : ℝ) := by unfold coeffU; norm_num
        have hdist := unit_arc_l0_dist_pos_sigma (low := p.low) (θd := -0.938)
          (w := wU) (σ₀ := coeffU 0) (s := u) (s_hi := 0.205)
          (by linarith) (by linarith) hw_pos (by rw [hσ0]; norm_num) (by rw [hσ0]; norm_num)
          hu_icc.1 hu_small (by norm_num)
          (by rw [hσ0]; nlinarith)
        have hθ_eq : θ = p.low + u := by unfold u; ring
        rw [hθ_eq]
        have hscale_pos : 0 < p.k * p.R := mul_pos p.pars.hk_pos p.rpos
        have hlab : (guard (p.rep 1 p.botSite) 0.938 (0.02 * p.m / p.k) coeffU 0).2 -
            (p.rep 1 (switchArcPt p.O p.R (p.low + u),
              switchArcLabel (p.v p.G) p.R p.G p.B (p.low + u))).2 =
            -(p.k * p.R) * (u - coeffU 0 * wU) := by
          change (labelIter p.L p.k 1 (p.v p.G) + 0.02 * p.m / p.k * ((1.18 : ℝ) ^ 0)⁻¹ * coeffU 0) -
            labelIter p.L p.k 1 (switchArcLabel (p.v p.G) p.R p.G p.B (p.low + u)) = _
          rw [switchArcLabel_sub_bot, labelIter_add]
          have hk : p.k ≠ 0 := p.pars.hk_pos.ne'
          have hR : p.R ≠ 0 := p.rpos.ne'
          unfold wU; field_simp [hk, hR]; ring
        have hdist_eq : dist (p.rep 1 (switchArcPt p.O p.R (p.low + u),
              switchArcLabel (p.v p.G) p.R p.G p.B (p.low + u))).1
            (guard (p.rep 1 p.botSite) 0.938 (0.02 * p.m / p.k) coeffU 0).1 =
            p.k * p.R * dist (unitVec (p.low + u)) (unitVec p.low + wU • unitVec (-0.938)) := by
          rw [ru_guard_eq_unit p 0, pow_zero, inv_one, mul_one]
          change dist (simIter p.E p.k 1 (p.O + p.R • unitVec (p.low + u))) _ = _
          rw [plan_simIter_dist p 1, pow_one, dist_eq_norm, dist_eq_norm,
            show (p.O + p.R • unitVec (p.low + u)) - (p.O + p.R • (unitVec p.low + wU • unitVec (-0.938))) =
              p.R • (unitVec (p.low + u) - (unitVec p.low + wU • unitVec (-0.938))) by module,
            norm_smul, Real.norm_eq_abs, abs_of_pos p.rpos]
          ring
        rw [hlab, hdist_eq, abs_mul, abs_neg, abs_of_pos hscale_pos]
        exact mul_le_mul_of_nonneg_left hdist hscale_pos.le
      · apply agrees_of_label_or_no_support; right
        intro a v hsup
        have hθ_eq : θ = p.low + u := by unfold u; ring
        rw [hθ_eq] at hsup
        rw [ru_guard_eq_unit p 0, pow_zero, inv_one, mul_one] at hsup
        obtain ⟨a', u', hsup'⟩ := support_pull_rep_unit p 1 hsup
        have hcut : wU < 1 - cos (0.205 : ℝ) := by
          have hc := cos_le_taylor4 (show (0 : ℝ) ≤ 0.205 by norm_num)
          linarith
        exact unit_arc_l0_large_neg (by linarith) (by linarith) hΦpos hΦhi hw_pos
          (by norm_num) hcut harc_mem ⟨hu_gt, hu_lt⟩ a' u' hsup'
  · have ⟨hσlo, hσhi⟩ := coeffU_bounds l
    have hw_rel : 0.02 * p.m / p.k = p.k ^ 1 * p.R * wU := by
      have hk : p.k ≠ 0 := p.pars.hk_pos.ne'
      have hR : p.R ≠ 0 := p.rpos.ne'
      unfold wU; field_simp [hk, hR]
    exact rep_turn_vs_guard_ge1 p 1 hl_pos hw_pos (by linarith) hw_rel
      hσlo hσhi (ru_guard_eq_unit p) harc_mem (ru_guard_mem_K p (l - 1)) hT_mem x hx

/-! ## 7. 主定理 3（复用至层 2 并强化至 `p.pool`）：`Tiles p.built p.pool (p.rep 2 '' p.turn) p.rr0` -/

private lemma rr0_guard_eq_unit (p : Plan) (l : ℕ) :
    (guard (p.rep 2 p.botSite) (-0.938) (0.02 * p.m) coeffR0 l).1 =
      simIter p.E p.k 2 (p.O + p.R • (unitVec p.low +
        ((0.02 * p.m / (p.k ^ 2 * p.R)) * ((1.18 : ℝ) ^ l)⁻¹) • unitVec (-0.938))) := by
  rw [smul_add, smul_smul, ← add_assoc, ← bot_eq_O_add, simIter_two_add_smul_unitVec]
  change (p.rep 2 p.botSite).1 + (0.02 * p.m * ((1.18 : ℝ) ^ l)⁻¹) • unitVec (-0.938) = _
  congr 2
  have hk : p.k ≠ 0 := p.pars.hk_pos.ne'
  have hR : p.R ≠ 0 := p.rpos.ne'
  field_simp [hk, hR]

private lemma low_trig_boxes (p : Plan) :
    (0.5434 : ℝ) ≤ cos p.low ∧ cos p.low ≤ (0.5436 : ℝ) ∧
    (-0.83961 : ℝ) ≤ sin p.low ∧ sin p.low ≤ (-0.8393 : ℝ) := by
  have ⟨hl1, hl2, _, _, _, _, _, _, _, _⟩ := plan_angle_boxes p
  have hlo : (0.9961 : ℝ) ≤ -p.low := by linarith
  have hhi : -p.low ≤ (0.9962 : ℝ) := by linarith
  have hnn : 0 ≤ -p.low := by linarith
  rw [show cos p.low = cos (-p.low) by rw [cos_neg],
      show sin p.low = -sin (-p.low) by rw [sin_neg, neg_neg]]
  have hc1 := Real.one_sub_sq_div_two_le_cos (x := -p.low)
  have hc2 := cos_le_taylor4 (x := -p.low) hnn
  have hs1 := sin_ge_sub_cube (x := -p.low) hnn
  have hs2 := sin_le_taylor5 (x := -p.low) hnn
  have hsq1 : (0.9961 : ℝ) ^ 2 ≤ (-p.low) ^ 2 := by nlinarith
  have hsq2 : (-p.low) ^ 2 ≤ (0.9962 : ℝ) ^ 2 := by nlinarith
  have hcu1 : (0.9961 : ℝ) ^ 3 ≤ (-p.low) ^ 3 := by nlinarith
  have hcu2 : (-p.low) ^ 3 ≤ (0.9962 : ℝ) ^ 3 := by nlinarith
  have hqu1 : (0.9961 : ℝ) ^ 4 ≤ (-p.low) ^ 4 := by nlinarith
  have hqu2 : (-p.low) ^ 4 ≤ (0.9962 : ℝ) ^ 4 := by nlinarith
  have hfi2 : (-p.low) ^ 5 ≤ (0.9962 : ℝ) ^ 5 := by nlinarith
  -- 用 Taylor 6/7 避免四次项误差超过 1e-4：直接使用 cos(-p.low) 单调性
  have hc_hi_mono : cos (-p.low) ≤ cos (0.9961 : ℝ) :=
    Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith [pi_gt_three]⟩
      ⟨hnn, by linarith [pi_gt_three]⟩ hlo
  have hc_lo_mono : cos (0.9962 : ℝ) ≤ cos (-p.low) :=
    Real.strictAntiOn_cos.antitoneOn ⟨hnn, by linarith [pi_gt_three]⟩
      ⟨by norm_num, by linarith [pi_gt_three]⟩ hhi
  have hs_lo_mono : sin (0.9961 : ℝ) ≤ sin (-p.low) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_gt_three])
      (by linarith [pi_gt_three]) hlo
  have hs_hi_mono : sin (-p.low) ≤ sin (0.9962 : ℝ) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_gt_three])
      (by linarith [pi_gt_three]) hhi
  -- 在定值处用 sin_le_taylor5 / cos_le_taylor4 + 1-x^2/2+x^4/24-x^6/720
  have hcos_ge6 : ∀ x : ℝ, 0 ≤ x → 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ cos x := by
    intro x hx
    have hmono : MonotoneOn (fun t : ℝ => cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · fun_prop
      · intro t _
        exact ((hasDerivAt_cos t).sub ((((hasDerivAt_const t (1 : ℝ)).sub
          ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24)).sub
          ((hasDerivAt_pow 6 t).div_const 720))).differentiableAt.differentiableWithinAt
      · intro t ht
        have hd : HasDerivAt (fun u : ℝ => cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720))
            (t - t ^ 3 / 6 + t ^ 5 / 120 - sin t) t :=
          ((hasDerivAt_cos t).sub ((((hasDerivAt_const t (1 : ℝ)).sub
            ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24)).sub
            ((hasDerivAt_pow 6 t).div_const 720))).congr_deriv (by ring)
        rw [hd.deriv]
        linarith [sin_le_taylor5 (show 0 ≤ t from mem_Ici.mp (interior_subset ht))]
    have h := hmono (show (0 : ℝ) ∈ Ici 0 by simp) hx hx
    simp only [cos_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0),
      zero_pow (by norm_num : 6 ≠ 0), zero_div, sub_zero, add_zero] at h
    linarith
  have hsin_ge7 : ∀ x : ℝ, 0 ≤ x → x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ sin x := by
    intro x hx
    have hmono : MonotoneOn (fun t : ℝ => sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)) (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · fun_prop
      · intro t _
        exact ((hasDerivAt_sin t).sub ((((hasDerivAt_id t).sub
          ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 5 t).div_const 120)).sub
          ((hasDerivAt_pow 7 t).div_const 5040))).differentiableAt.differentiableWithinAt
      · intro t ht
        have hd : HasDerivAt (fun u : ℝ => sin u - (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040))
            (cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) t :=
          ((hasDerivAt_sin t).sub ((((hasDerivAt_id t).sub
            ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 5 t).div_const 120)).sub
            ((hasDerivAt_pow 7 t).div_const 5040))).congr_deriv (by ring)
        rw [hd.deriv]
        linarith [hcos_ge6 t (mem_Ici.mp (interior_subset ht))]
    have h := hmono (show (0 : ℝ) ∈ Ici 0 by simp) hx hx
    simp only [sin_zero, zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 5 ≠ 0),
      zero_pow (by norm_num : 7 ≠ 0), zero_div, sub_zero, add_zero] at h
    linarith
  have hcos_le8 : ∀ x : ℝ, 0 ≤ x →
      cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
    intro x hx
    have hmono : MonotoneOn (fun t : ℝ =>
        1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - cos t) (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · fun_prop
      · intro t _
        exact (((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
          ((hasDerivAt_pow 8 t).div_const 40320) |>.sub (hasDerivAt_cos t)).differentiableAt.differentiableWithinAt
      · intro t ht
        have hd : HasDerivAt (fun u : ℝ =>
            1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 - cos u)
            (sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)) t :=
          (((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
            ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
            ((hasDerivAt_pow 8 t).div_const 40320) |>.sub (hasDerivAt_cos t)).congr_deriv (by ring)
        rw [hd.deriv]
        linarith [hsin_ge7 t (mem_Ici.mp (interior_subset ht))]
    have h := hmono (show (0 : ℝ) ∈ Ici 0 by simp) hx hx
    simp only [cos_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0),
      zero_pow (by norm_num : 6 ≠ 0), zero_pow (by norm_num : 8 ≠ 0), zero_div, sub_zero, add_zero] at h
    linarith
  exact ⟨by linarith [hcos_ge6 0.9962 (by norm_num)],
    by linarith [hcos_le8 0.9961 (by norm_num)],
    by linarith [sin_le_taylor5 (show (0 : ℝ) ≤ 0.9962 by norm_num)],
    by linarith [hsin_ge7 0.9961 (by norm_num)]⟩

private lemma extra0_unit_blocker (p : Plan) {u : ℝ} (hu1 : (0.105 : ℝ) ≤ u) (hu2 : u ≤ (0.205 : ℝ)) :
    let wU := 0.02 * p.m / (p.k ^ 2 * p.R)
    let q := unitVec p.low + wU • unitVec (-0.938)
    let z := unitVec p.low + (p.m / (p.k ^ 2 * p.R)) •
      (extraZ 0 - (p.m)⁻¹ • ((p.rep 2 p.botSite).1 - p.W))
    simIter p.E p.k 2 (p.O + p.R • z) = (p.extra 0).1 ∧
    blockDet (unitVec (p.low + u)) (unitVec (p.low + u)) q z < 0 := by
  intro wU q z
  have hm_ne : p.m ≠ 0 := (plan_m_pos' p).ne'
  have hk_ne : p.k ≠ 0 := p.pars.hk_pos.ne'
  have hR_ne : p.R ≠ 0 := p.rpos.ne'
  have hzeq : simIter p.E p.k 2 (p.O + p.R • z) = (p.extra 0).1 := by
    let d : P := extraZ 0 - (p.m)⁻¹ • ((p.rep 2 p.botSite).1 - p.W)
    have h1 : p.O + p.R • z = p.bot + (p.m / p.k ^ 2) • d := by
      change p.O + p.R • (unitVec p.low + (p.m / (p.k ^ 2 * p.R)) • d) = _
      rw [smul_add, smul_smul, ← add_assoc, ← bot_eq_O_add]
      congr 2; field_simp [hk_ne, hR_ne]
    rw [h1]
    have hsub := simIter_two_sub p.E p.k (p.bot + (p.m / p.k ^ 2) • d) p.bot
    rw [add_sub_cancel_left, smul_smul,
      show p.k ^ 2 * (p.m / p.k ^ 2) = p.m by field_simp [hk_ne]] at hsub
    have hmd : p.m • d = p.m • extraZ 0 - ((p.rep 2 p.botSite).1 - p.W) := by
      change p.m • (extraZ 0 - (p.m)⁻¹ • ((p.rep 2 p.botSite).1 - p.W)) = _
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hm_ne, one_smul]
    rw [hmd] at hsub
    have heq_b : simIter p.E p.k 2 p.bot = (p.rep 2 p.botSite).1 := rfl
    have heq_ex : (p.extra 0).1 = p.W + p.m • extraZ 0 := rfl
    rw [heq_b] at hsub
    rw [heq_ex]
    calc simIter p.E p.k 2 (p.bot + (p.m / p.k ^ 2) • d)
        = (simIter p.E p.k 2 (p.bot + (p.m / p.k ^ 2) • d) - (p.rep 2 p.botSite).1) +
            (p.rep 2 p.botSite).1 := by abel
      _ = (p.m • extraZ 0 - ((p.rep 2 p.botSite).1 - p.W)) + (p.rep 2 p.botSite).1 := by rw [hsub]
      _ = p.W + p.m • extraZ 0 := by abel
  refine ⟨hzeq, ?_⟩
  rw [blockDet_unit_circle_eq (norm_unitVec _)]
  have ⟨_, _, _, _, _, _, hα1, hα2, _, _⟩ := plan_angle_boxes p
  have ⟨hw1, hw2⟩ := plan_wU_bounds p
  change (0.01869 : ℝ) ≤ wU at hw1
  change wU ≤ (0.01870 : ℝ) at hw2
  have ⟨hcl1, hcl2, hsl1, hsl2⟩ := low_trig_boxes p
  have hB2 := DT.Lean24H.B2n_mem p
  set B2x : ℝ := ((p.m)⁻¹ • ((p.rep 2 p.botSite).1 - p.W)) 0
  set B2y : ℝ := ((p.m)⁻¹ • ((p.rep 2 p.botSite).1 - p.W)) 1
  have hB20 : (0.57242 : ℝ) ≤ B2x ∧ B2x ≤ (0.57249 : ℝ) := by
    have h := hB2.1
    simp only [Iv.mem, DT.Lean24H.B2nBoxLit, SR, S] at h
    norm_num at h
    simp only [B2x, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hB21 : (1.14024 : ℝ) ≤ B2y ∧ B2y ≤ (1.14029 : ℝ) := by
    have h := hB2.2.1
    simp only [Iv.mem, DT.Lean24H.B2nBoxLit, SR, S] at h
    norm_num at h
    simp only [B2y, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hex00 : extraZ 0 0 = (1.125559 : ℝ) := rfl
  have hex01 : extraZ 0 1 = (0.475346 : ℝ) := rfl
  have hsc_eq : p.m / (p.k ^ 2 * p.R) = 50 * wU := by unfold wU; ring
  have hz0_eq : z 0 = cos p.low + 50 * wU * (1.125559 - B2x) := by
    change cos p.low + (p.m / (p.k ^ 2 * p.R)) * (extraZ 0 0 - B2x) = _
    rw [hsc_eq, hex00]
  have hz1_eq : z 1 = sin p.low + 50 * wU * (0.475346 - B2y) := by
    change sin p.low + (p.m / (p.k ^ 2 * p.R)) * (extraZ 0 1 - B2y) = _
    rw [hsc_eq, hex01]
  have hz0_lo : (1.0602 : ℝ) ≤ z 0 := by rw [hz0_eq]; nlinarith [hcl1, hw1, hB20.2]
  have hz0_hi : z 0 ≤ (1.0609 : ℝ) := by rw [hz0_eq]; nlinarith [hcl2, hw2, hB20.1]
  have hz1_lo : (-1.4614 : ℝ) ≤ z 1 := by rw [hz1_eq]; nlinarith [hsl1, hw2, hB21.2]
  have hz1_hi : z 1 ≤ (-1.4605 : ℝ) := by rw [hz1_eq]; nlinarith [hsl2, hw1, hB21.1]
  have hnz_lo : (2.256 : ℝ) ≤ ‖z‖ ^ 2 - 1 := by
    rw [norm2]; nlinarith only [hz0_lo, hz0_hi, hz1_lo, hz1_hi]
  have hnz_hi : ‖z‖ ^ 2 - 1 ≤ (2.262 : ℝ) := by
    rw [norm2]; nlinarith only [hz0_lo, hz0_hi, hz1_lo, hz1_hi]
  set α := (-0.938 : ℝ) - p.low
  have hca_lo : (0.9983 : ℝ) < cos α := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := α)
    have hsq : α ^ 2 ≤ (0.0582 : ℝ) ^ 2 := by nlinarith only [hα1, hα2]
    linarith only [h1, hsq]
  have hnq_lo : (0.03766 : ℝ) ≤ ‖q‖ ^ 2 - 1 := by
    have hsq : ‖q‖ ^ 2 = 1 + 2 * wU * cos α + wU ^ 2 := by
      rw [norm_add_sq_real, norm_unitVec, norm_smul, Real.norm_eq_abs,
        abs_of_pos (show 0 < wU by linarith only [hw1]),
        norm_unitVec, mul_one, real_inner_smul_right, inner_unitVec_unitVec,
        show p.low - (-0.938 : ℝ) = -α by unfold α; ring, cos_neg]
      ring
    rw [hsq]; nlinarith only [hw1, hca_lo]
  have hdot_eq : ⟪unitVec (p.low + u), z - unitVec (p.low + u)⟫ =
      cos u * (z 0 * cos p.low + z 1 * sin p.low) +
      sin u * (-z 0 * sin p.low + z 1 * cos p.low) - 1 := by
    rw [inner_sub_right, inner_unitVec_unitVec, sub_self, cos_zero, dot2]
    change (cos (p.low + u) * z 0 + sin (p.low + u) * z 1) - 1 = _
    rw [Real.cos_add p.low u, Real.sin_add p.low u]; ring
  have hA_lo : (1.8014 : ℝ) ≤ z 0 * cos p.low + z 1 * sin p.low := by
    have h1 : (1.0602 : ℝ) * 0.5434 ≤ z 0 * cos p.low := by nlinarith only [hz0_lo, hcl1]
    have h2 : (-1.4605 : ℝ) * (-0.8393) ≤ z 1 * sin p.low := by nlinarith only [hz1_hi, hsl2]
    linarith only [h1, h2]
  have hB_lo : (0.095 : ℝ) ≤ -z 0 * sin p.low + z 1 * cos p.low := by
    have h1 : (1.0602 : ℝ) * 0.8393 ≤ -z 0 * sin p.low := by nlinarith only [hz0_lo, hsl2]
    have h2 : (-1.4614 : ℝ) * 0.5436 ≤ z 1 * cos p.low := by
      have ha : (-1.4614 : ℝ) * 0.5436 ≤ (-1.4614 : ℝ) * cos p.low := by linarith only [hcl2]
      have hb : (-1.4614 : ℝ) * cos p.low ≤ z 1 * cos p.low :=
        mul_le_mul_of_nonneg_right hz1_lo (by linarith only [hcl1])
      exact ha.trans hb
    linarith only [h1, h2]
  have hsin_lo : (0.104 : ℝ) ≤ sin u := by
    have hmono : sin (0.105 : ℝ) ≤ sin u :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [pi_gt_three])
        (by linarith only [hu2, pi_gt_three]) hu1
    have h1 := sin_ge_sub_cube (show (0 : ℝ) ≤ 0.105 by norm_num)
    linarith only [hmono, h1]
  have hipq_eq : ⟪unitVec (p.low + u), q - unitVec (p.low + u)⟫ =
      wU * cos (u - α) - (1 - cos u) := unit_circle_inner_eq p.low (-0.938) u wU
  set ipq : ℝ := ⟪unitVec (p.low + u), q - unitVec (p.low + u)⟫
  set ipz : ℝ := ⟪unitVec (p.low + u), z - unitVec (p.low + u)⟫
  have hblk_eq :
      ⟪unitVec (p.low + u), (‖z‖ ^ 2 - 1) • q - (‖q‖ ^ 2 - 1) • z⟫ + (‖q‖ ^ 2 - ‖z‖ ^ 2) =
      (‖z‖ ^ 2 - 1) * ipq - (‖q‖ ^ 2 - 1) * ipz := by
    have hself : ⟪unitVec (p.low + u), unitVec (p.low + u)⟫ = 1 := by
      rw [inner_unitVec_unitVec, sub_self, cos_zero]
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    change _ = (‖z‖ ^ 2 - 1) * ⟪unitVec (p.low + u), q - unitVec (p.low + u)⟫ -
      (‖q‖ ^ 2 - 1) * ⟪unitVec (p.low + u), z - unitVec (p.low + u)⟫
    rw [inner_sub_right, inner_sub_right, hself]; ring
  rw [hblk_eq]
  rcases le_total u (0.12 : ℝ) with h12 | h12
  · have hcu_lo : (0.9928 : ℝ) ≤ cos u := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := u)
      have hsq : u ^ 2 ≤ (0.12 : ℝ) ^ 2 := by nlinarith only [hu1, h12]
      linarith only [h1, hsq]
    have hipz_lo : (0.7983 : ℝ) ≤ ipz := by
      rw [show ipz = _ from hdot_eq]; nlinarith only [hcu_lo, hA_lo, hsin_lo, hB_lo]
    have hcua_hi : cos (u - α) ≤ (0.99892 : ℝ) := by
      have h1 := cos_le_taylor4 (show 0 ≤ u - α by linarith only [hα2, hu1])
      have hsq : (0.0468 : ℝ) ^ 2 ≤ (u - α) ^ 2 := by nlinarith only [hα2, hu1]
      have hqu : (u - α) ^ 4 ≤ (0.063 : ℝ) ^ 4 := by
        have h2 : (u - α) ^ 2 ≤ (0.063 : ℝ) ^ 2 := by nlinarith only [hα1, hα2, hu1, h12]
        nlinarith only [h2, sq_nonneg (u - α)]
      linarith only [h1, hsq, hqu]
    have hcos_u_hi : cos u ≤ 1 - (0.105 : ℝ) ^ 2 / 2 + (0.105 : ℝ) ^ 4 / 24 := by
      have h1 := Real.strictAntiOn_cos.antitoneOn
        ⟨by norm_num, by linarith only [pi_gt_three]⟩
        ⟨by linarith only [hu1], by linarith only [hu2, pi_gt_three]⟩ hu1
      exact h1.trans (cos_le_taylor4 (by norm_num))
    have hipq_hi : ipq ≤ (0.01318 : ℝ) := by
      rw [show ipq = _ from hipq_eq]; nlinarith only [hw1, hw2, hcua_hi, hcos_u_hi]
    nlinarith only [hnz_lo, hnz_hi, hnq_lo, hipz_lo, hipq_hi]
  · rcases le_total u (0.15 : ℝ) with h15 | h15
    · have hcu_lo : (0.9887 : ℝ) ≤ cos u := by
        have h1 := Real.one_sub_sq_div_two_le_cos (x := u)
        have hsq : u ^ 2 ≤ (0.15 : ℝ) ^ 2 := by nlinarith only [hu1, h15]
        linarith only [h1, hsq]
      have hipz_lo : (0.7909 : ℝ) ≤ ipz := by
        rw [show ipz = _ from hdot_eq]; nlinarith only [hcu_lo, hA_lo, hsin_lo, hB_lo]
      have hcua_hi : cos (u - α) ≤ (0.9981 : ℝ) := by
        have h1 := cos_le_taylor4 (show 0 ≤ u - α by linarith only [hα2, h12])
        have hsq : (0.0618 : ℝ) ^ 2 ≤ (u - α) ^ 2 := by nlinarith only [hα2, h12]
        have hqu : (u - α) ^ 4 ≤ (0.093 : ℝ) ^ 4 := by
          have h2 : (u - α) ^ 2 ≤ (0.093 : ℝ) ^ 2 := by nlinarith only [hα1, hα2, h12, h15]
          nlinarith only [h2, sq_nonneg (u - α)]
        linarith only [h1, hsq, hqu]
      have hcos_u_hi : cos u ≤ 1 - (0.12 : ℝ) ^ 2 / 2 + (0.12 : ℝ) ^ 4 / 24 := by
        have h1 := Real.strictAntiOn_cos.antitoneOn
          ⟨by norm_num, by linarith only [pi_gt_three]⟩
          ⟨by linarith only [hu1], by linarith only [hu2, pi_gt_three]⟩ h12
        exact h1.trans (cos_le_taylor4 (by norm_num))
      have hipq_hi : ipq ≤ (0.01148 : ℝ) := by
        rw [show ipq = _ from hipq_eq]; nlinarith only [hw1, hw2, hcua_hi, hcos_u_hi]
      nlinarith only [hnz_lo, hnz_hi, hnq_lo, hipz_lo, hipq_hi]
    · have hcu_lo : (0.9789 : ℝ) ≤ cos u := by
        have h1 := Real.one_sub_sq_div_two_le_cos (x := u)
        have hsq : u ^ 2 ≤ (0.205 : ℝ) ^ 2 := by nlinarith only [hu1, hu2]
        linarith only [h1, hsq]
      have hipz_lo : (0.773 : ℝ) ≤ ipz := by
        rw [show ipz = _ from hdot_eq]; nlinarith only [hcu_lo, hA_lo, hsin_lo, hB_lo]
      have hcos_u_hi : cos u ≤ 1 - (0.15 : ℝ) ^ 2 / 2 + (0.15 : ℝ) ^ 4 / 24 := by
        have h1 := Real.strictAntiOn_cos.antitoneOn
          ⟨by norm_num, by linarith only [pi_gt_three]⟩
          ⟨by linarith only [hu1], by linarith only [hu2, pi_gt_three]⟩ h15
        exact h1.trans (cos_le_taylor4 (by norm_num))
      have hipq_hi : ipq ≤ (0.00749 : ℝ) := by
        rw [show ipq = _ from hipq_eq]
        have := Real.cos_le_one (u - α)
        nlinarith only [hw1, hw2, hcos_u_hi, this]
      nlinarith only [hnz_lo, hnz_hi, hnq_lo, hipz_lo, hipq_hi]

/-- **主定理 3a（强化至 `p.pool`）**：对任意 `p : Plan`（无 `p.Bounds` 假设），
    `Tiles p.built p.pool (p.rep 2 '' p.turn) p.rr0` 完全闭合。 -/
theorem tiles_rep2_turn_rr0_pool (p : Plan) : Tiles p.built p.pool (p.rep 2 '' p.turn) p.rr0 := by
  intro x hx y hy
  rcases hy with rfl | ⟨l, rfl⟩
  · exact rep_turn_vs_bot_anchor p 2 p.pool x hx
  have ⟨_, _, _, _, _, _, hα1, hα2, hΦpos, hΦhi⟩ := plan_angle_boxes p
  set wU := 0.02 * p.m / (p.k ^ 2 * p.R)
  have ⟨hw1, hw2⟩ := plan_wU_bounds p
  change (0.01869 : ℝ) ≤ wU at hw1
  change wU ≤ (0.01870 : ℝ) at hw2
  have hw_pos : 0 < wU := by linarith
  have harc_mem : ∀ u ∈ Icc (0 : ℝ) (p.high - p.low),
      simIter p.E p.k 2 (p.O + p.R • unitVec (p.low + u)) ∈ p.pool := by
    intro u hu
    exact rep_turn_mem_pool p 2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hT_mem : simIter p.E p.k 2 (p.O + p.R • unitVec p.tip) ∈ p.pool := by
    rw [← T_eq_O_add]; exact rep_topSite_mem_pool p 2
  rcases Nat.eq_zero_or_pos l with rfl | hl_pos
  · rcases hx with ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
    let u := θ - p.low
    let Φ := p.high - p.low
    have hu_icc : u ∈ Icc (0 : ℝ) Φ := ⟨by unfold u; linarith [hθ.1], by unfold u Φ; linarith [hθ.2]⟩
    rcases hu_icc.2.eq_or_lt with hu_eq | hu_lt
    · have hθ_eq : θ = p.high := by unfold u Φ at hu_eq; linarith
      subst hθ_eq
      have hmid_mem : simIter p.E p.k 2 (p.O + p.R • unitVec ((p.low + p.high) / 2)) ∈ p.pool := by
        have hm := harc_mem (Φ / 2) ⟨by linarith, by linarith⟩
        rwa [show p.low + Φ / 2 = (p.low + p.high) / 2 by unfold Φ; ring] at hm
      have heq_exit : p.rep 2 (switchArcPt p.O p.R p.high,
          switchArcLabel (p.v p.G) p.R p.G p.B p.high) = p.rep 2 p.exitSite := by
        congr 1; exact Prod.ext p.high_eq (exit_label_eq p)
      rw [heq_exit]
      exact rep_exit_vs_guard_four p 2 hw_pos (by linarith) (rr0_guard_eq_unit p 0) hmid_mem hT_mem
    · rcases le_total u (0.105 : ℝ) with hu_small | hu_mid0
      · -- s ∈ [0, 0.105]: |s - σ₀ w| ≤ dist
        apply agrees_of_label_or_no_support; left
        have hσ0 := coeffR0_zero_eq
        have hdist : |u - coeffR0 0 * wU| ≤
            dist (unitVec (p.low + u)) (unitVec p.low + wU • unitVec (-0.938)) := by
          have hsq : (u - coeffR0 0 * wU) ^ 2 ≤
              dist (unitVec (p.low + u)) (unitVec p.low + wU • unitVec (-0.938)) ^ 2 := by
            rw [unit_circle_dist_sq_eq p.low (-0.938) u wU]
            set α := (-0.938 : ℝ) - p.low
            have hA_lo : u ^ 2 - u ^ 4 / 12 ≤ 4 * sin (u / 2) ^ 2 :=
              four_sin_half_sq_ge hu_icc.1 (by linarith)
            have hca_lo : (0.9983 : ℝ) < cos α := by
              have h1 := Real.one_sub_sq_div_two_le_cos (x := α)
              have hsq' : α ^ 2 ≤ (0.0582 : ℝ) ^ 2 := by nlinarith
              linarith
            have hsa_hi : sin α ≤ (0.0582 : ℝ) := (Real.sin_le (by linarith)).trans hα2
            have hB_lo : (0.9983 : ℝ) * (u ^ 2 / 2 - u ^ 4 / 24) - (0.0582 : ℝ) * u ≤
                cos α - cos (u - α) := by
              rw [show u - α = -(α - u) by ring, cos_neg, Real.cos_sub α u]
              have hcs4 := cos_le_taylor4 hu_icc.1
              have hss := Real.sin_le hu_icc.1
              have hsn := sin_nonneg_of_nonneg_of_le_pi hu_icc.1 (by linarith [pi_gt_three])
              have hu2 : u ^ 2 ≤ (0.105 : ℝ) ^ 2 := by nlinarith
              have hnn : 0 ≤ u ^ 2 / 2 - u ^ 4 / 24 := by nlinarith [sq_nonneg u]
              have h1 := mul_le_mul hca_lo.le (show u ^ 2 / 2 - u ^ 4 / 24 ≤ 1 - cos u by linarith)
                hnn (by linarith)
              have h2 := mul_le_mul hsa_hi hss hsn (by norm_num)
              linarith
            have hB2 := mul_le_mul_of_nonneg_left hB_lo (show 0 ≤ 2 * wU by linarith)
            have hdiff : (1 - (coeffR0 0) ^ 2) * wU ^ 2 +
                2 * (coeffR0 0 - 0.0582) * wU * u +
                (0.9983 : ℝ) * wU * u ^ 2 - (1 / 12 + (0.9983 : ℝ) * wU / 12) * u ^ 4 ≤
                (4 * sin (u / 2) ^ 2 + 2 * wU * (cos α - cos (u - α)) + wU ^ 2) -
                  (u - coeffR0 0 * wU) ^ 2 := by
              linarith
            have hq_nn : 0 ≤ (1 - (coeffR0 0) ^ 2) * wU ^ 2 +
                2 * (coeffR0 0 - 0.0582) * wU * u +
                (0.9983 : ℝ) * wU * u ^ 2 - (1 / 12 + (0.9983 : ℝ) * wU / 12) * u ^ 4 := by
              rw [hσ0]
              have hw2_lo : (0.01869 : ℝ) ^ 2 ≤ wU ^ 2 := by nlinarith only [hw1]
              have hu2_nn : 0 ≤ u ^ 2 := sq_nonneg u
              have hc1 : (0.018658 : ℝ) ≤ (0.9983 : ℝ) * wU := by linarith only [hw1]
              have hc2 : (-0.005132 : ℝ) ≤ 2 * (-0.07900033105006876 - 0.0582) * wU := by linarith only [hw2]
              have hc3 : (1 / 12 + (0.9983 : ℝ) * wU / 12) ≤ (0.085 : ℝ) := by linarith only [hw2]
              rcases le_total u (0.08 : ℝ) with hu08 | hu08
              · have hu4 : u ^ 4 ≤ (0.08 : ℝ) ^ 4 := by
                  have h2 : u ^ 2 ≤ (0.08 : ℝ) ^ 2 := by nlinarith only [hu_icc.1, hu08]
                  nlinarith only [h2, hu2_nn]
                have ht1 : (0.018658 : ℝ) * u ^ 2 ≤ (0.9983 : ℝ) * wU * u ^ 2 :=
                  mul_le_mul_of_nonneg_right hc1 hu2_nn
                have ht2 : (-0.005132 : ℝ) * u ≤ 2 * (-0.07900033105006876 - 0.0582) * wU * u :=
                  mul_le_mul_of_nonneg_right hc2 hu_icc.1
                have ht3 : (1 / 12 + (0.9983 : ℝ) * wU / 12) * u ^ 4 ≤ (0.085 : ℝ) * (0.08 : ℝ) ^ 4 :=
                  mul_le_mul hc3 hu4 (by positivity) (by norm_num)
                have hquad : 0 ≤ (0.018658 : ℝ) * u ^ 2 - (0.005132 : ℝ) * u + (0.0003436 : ℝ) := by
                  nlinarith only [hu08, sq_nonneg (0.08 - u)]
                nlinarith only [hw2_lo, ht1, ht2, ht3, hquad]
              · have hu4 : u ^ 4 ≤ (0.105 : ℝ) ^ 4 := by
                  have h2 : u ^ 2 ≤ (0.105 : ℝ) ^ 2 := by nlinarith only [hu_icc.1, hu_small]
                  nlinarith only [h2, hu2_nn]
                have ht1 : (0.018658 : ℝ) * u ^ 2 ≤ (0.9983 : ℝ) * wU * u ^ 2 :=
                  mul_le_mul_of_nonneg_right hc1 hu2_nn
                have ht2 : (-0.005132 : ℝ) * u ≤ 2 * (-0.07900033105006876 - 0.0582) * wU * u :=
                  mul_le_mul_of_nonneg_right hc2 hu_icc.1
                have ht3 : (1 / 12 + (0.9983 : ℝ) * wU / 12) * u ^ 4 ≤ (0.085 : ℝ) * (0.105 : ℝ) ^ 4 :=
                  mul_le_mul hc3 hu4 (by positivity) (by norm_num)
                have hquad : 0 ≤ (0.018658 : ℝ) * u ^ 2 - (0.005132 : ℝ) * u + (0.0003368 : ℝ) := by
                  nlinarith only [hu_small, sq_nonneg (0.105 - u)]
                nlinarith only [hw2_lo, ht1, ht2, ht3, hquad]
            linarith only [hdiff, hq_nn]
          nlinarith [sq_abs (u - coeffR0 0 * wU), abs_nonneg (u - coeffR0 0 * wU),
            dist_nonneg (x := unitVec (p.low + u)) (y := unitVec p.low + wU • unitVec (-0.938))]
        have hθ_eq : θ = p.low + u := by unfold u; ring
        rw [hθ_eq]
        have hscale_pos : 0 < p.k ^ 2 * p.R := mul_pos (pow_pos p.pars.hk_pos 2) p.rpos
        have hlab : (guard (p.rep 2 p.botSite) (-0.938) (0.02 * p.m) coeffR0 0).2 -
            (p.rep 2 (switchArcPt p.O p.R (p.low + u),
              switchArcLabel (p.v p.G) p.R p.G p.B (p.low + u))).2 =
            -(p.k ^ 2 * p.R) * (u - coeffR0 0 * wU) := by
          change (labelIter p.L p.k 2 (p.v p.G) + 0.02 * p.m * ((1.18 : ℝ) ^ 0)⁻¹ * coeffR0 0) -
            labelIter p.L p.k 2 (switchArcLabel (p.v p.G) p.R p.G p.B (p.low + u)) = _
          rw [switchArcLabel_sub_bot, labelIter_add]
          have hk : p.k ≠ 0 := p.pars.hk_pos.ne'
          have hR : p.R ≠ 0 := p.rpos.ne'
          unfold wU; field_simp [hk, hR]; ring
        have hdist_eq : dist (p.rep 2 (switchArcPt p.O p.R (p.low + u),
              switchArcLabel (p.v p.G) p.R p.G p.B (p.low + u))).1
            (guard (p.rep 2 p.botSite) (-0.938) (0.02 * p.m) coeffR0 0).1 =
            p.k ^ 2 * p.R * dist (unitVec (p.low + u)) (unitVec p.low + wU • unitVec (-0.938)) := by
          rw [rr0_guard_eq_unit p 0, pow_zero, inv_one, mul_one]
          change dist (simIter p.E p.k 2 (p.O + p.R • unitVec (p.low + u))) _ = _
          rw [plan_simIter_dist p 2, dist_eq_norm, dist_eq_norm,
            show (p.O + p.R • unitVec (p.low + u)) - (p.O + p.R • (unitVec p.low + wU • unitVec (-0.938))) =
              p.R • (unitVec (p.low + u) - (unitVec p.low + wU • unitVec (-0.938))) by module,
            norm_smul, Real.norm_eq_abs, abs_of_pos p.rpos]
          ring
        rw [hlab, hdist_eq, abs_mul, abs_neg, abs_of_pos hscale_pos]
        exact mul_le_mul_of_nonneg_left hdist hscale_pos.le
      · rcases le_or_gt u (0.205 : ℝ) with hu_mid | hu_gt
        · -- s ∈ [0.105, 0.205]: p.extra 0 ∈ p.pool 严格阻挡
          apply agrees_of_label_or_no_support; right
          intro a v hsup
          have hθ_eq : θ = p.low + u := by unfold u; ring
          rw [hθ_eq] at hsup
          rw [rr0_guard_eq_unit p 0, pow_zero, inv_one, mul_one] at hsup
          obtain ⟨a', u', hsup'⟩ := support_pull_rep_unit p 2 hsup
          have hu_ioo : u ∈ Ioo (0 : ℝ) Φ := ⟨by linarith, hu_lt⟩
          have hn_eq := unit_arc_support_normal_collinear hu_ioo harc_mem hsup'
          obtain ⟨hzeq, hdet⟩ := extra0_unit_blocker p hu_mid0 hu_mid
          have hz_mem : simIter p.E p.k 2 (p.O + p.R •
              (unitVec p.low + (p.m / (p.k ^ 2 * p.R)) •
                (extraZ 0 - (p.m)⁻¹ • ((p.rep 2 p.botSite).1 - p.W)))) ∈ p.pool := by
            rw [hzeq]; exact extra_fst_mem_pool p 0
          have hB_mem : unitVec p.low ∈ (fun z : P => simIter p.E p.k 2 (p.O + p.R • z)) ⁻¹' p.pool := by
            simpa using harc_mem 0 ⟨le_rfl, hΦpos.le⟩
          have hca_lo : (0.998 : ℝ) < cos ((-0.938 : ℝ) - p.low) := by
            have h1 := Real.one_sub_sq_div_two_le_cos (x := (-0.938 : ℝ) - p.low)
            have hsq : ((-0.938 : ℝ) - p.low) ^ 2 ≤ (0.0582 : ℝ) ^ 2 := by nlinarith
            linarith
          have hblk := (circle_support_pos_and_block hsup' (norm_unitVec _)
            (unit_circle_q_out hw_pos (by linarith)) hB_mem (norm_unitVec _)
            (unit_arc_B_ne_pt hu_ioo (by linarith [pi_gt_three])) hn_eq).2.2 _ hz_mem
          linarith
        · -- s ∈ (0.205, Φ): 法向负内积
          apply agrees_of_label_or_no_support; right
          intro a v hsup
          have hθ_eq : θ = p.low + u := by unfold u; ring
          rw [hθ_eq] at hsup
          rw [rr0_guard_eq_unit p 0, pow_zero, inv_one, mul_one] at hsup
          obtain ⟨a', u', hsup'⟩ := support_pull_rep_unit p 2 hsup
          have hcut : wU < 1 - cos (0.205 : ℝ) := by
            have hc := cos_le_taylor4 (show (0 : ℝ) ≤ 0.205 by norm_num)
            linarith
          exact unit_arc_l0_large_neg (by linarith) (by linarith) hΦpos hΦhi hw_pos
            (by norm_num) hcut harc_mem ⟨hu_gt, hu_lt⟩ a' u' hsup'
  · have ⟨hσlo, hσhi⟩ := coeffR0_ge1_bounds hl_pos
    have hw_rel : 0.02 * p.m = p.k ^ 2 * p.R * wU := by
      have hk : p.k ≠ 0 := p.pars.hk_pos.ne'
      have hR : p.R ≠ 0 := p.rpos.ne'
      unfold wU; field_simp [hk, hR]
    exact rep_turn_vs_guard_ge1 p 2 hl_pos hw_pos (by linarith) hw_rel
      hσlo hσhi (rr0_guard_eq_unit p) harc_mem (rr0_guard_mem_pool p (l - 1)) hT_mem x hx

/-- **主定理 3b**：`Tiles p.built p.built.K (p.rep 2 '' p.turn) p.rr0`。 -/
theorem tiles_rep2_turn_rr0 (p : Plan) : Tiles p.built p.built.K (p.rep 2 '' p.turn) p.rr0 :=
  tiles_mono_W p (pool_subset_K p) (tiles_rep2_turn_rr0_pool p)

/-- **汇总定理**：三条同起点 `B` 族保护射线全部无条件闭合。 -/
theorem tiles_all_B_rays (p : Plan) :
    Tiles p.built p.built.K p.turn p.rb ∧
    Tiles p.built p.built.K (p.rep 1 '' p.turn) p.ru ∧
    Tiles p.built p.pool (p.rep 2 '' p.turn) p.rr0 ∧
    Tiles p.built p.built.K (p.rep 2 '' p.turn) p.rr0 :=
  ⟨tiles_turn_rb p, tiles_rep1_turn_ru p, tiles_rep2_turn_rr0_pool p, tiles_rep2_turn_rr0 p⟩

#print axioms unit_arc_ray_ge1_Ico
#print axioms unit_arc_right_end_four
#print axioms tiles_turn_rb
#print axioms tiles_rep1_turn_ru
#print axioms tiles_rep2_turn_rr0_pool
#print axioms tiles_rep2_turn_rr0
#print axioms tiles_all_B_rays

end
end DT.Lean25O

