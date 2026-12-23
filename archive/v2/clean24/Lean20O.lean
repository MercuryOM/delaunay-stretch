import Joint19

/-!
# Lean20O：下界第零换向圆对第一段上、下轨的严格空性

独立命名空间：`DT.Lean20O`

基于 `Joint19`（`DT.Path19.Ideal U X G B s`，其中 `B` 为论文中的 `D`）与上游
`SameStrip.strip_sweep_lower`、`SameStrip.rail_proj_strictMonoOn`、
`GateGlue.switchRadius` / `GateGlue.switchCenter` / `GateGlue.switch_entry_B_eq`
及 `StripGateBridge.eVec_eq_unitVec`，零新增公理、零外部数值假设地证明：

1. **通用圆心次序恒等式（`switch_center_sub_strip_center`）**：
   对任意 `s : DT.StripData`、`G ∈ Icc s.lo s.hi`、`sin B ≠ 0`，令
   `r_* = switchRadius (s.r G) (s.x G) B`，`O_* = switchCenter (s.rail 1 G) r_* G B`，则
   `O_* - s.O G = (s.r G * s.c G - r_* * cos B) • eVec G`。
2. **圆心严格前移判定（`switch_center_shift_pos`）**：
   只要 `0 < B < π / 2` 且 `s.x G < sin B`，则 `0 < s.r G * s.c G - r_* * cos B`
   （无需使用 `arcsin` 或 `cot` 即可通过 `(s.c G * sin B)^2 - (s.x G * cos B)^2 = sin^2 B - s.x G^2` 证得）。
3. **末门等号（`switch_circle_dist_eq_at_G`）**：
   对 `σ ∈ {1, -1}`（即 `σ^2 = 1`），`dist (s.rail σ G) O_* = r_*`。
4. **同条带末圆严格空性（`strip_circle_dist_gt_of_lt`）**：
   直接由 `s.strip_sweep_lower` 与弦法向投影恒等式推出：
   对任意 `σ^2 = 1` 及 `g ∈ Icc s.lo s.hi` 且 `g < G`，有 `s.r G < dist (s.rail σ g) (s.O G)`。
5. **换向圆对条带前段严格空性（`switch_circle_dist_gt_of_lt` 与 `switch_circle_pow_gt_of_lt`）**：
   由根轴/圆幂恒等式
   `(‖q - O_*‖^2 - r_*^2) - (‖q - s.O G‖^2 - s.r G^2) = 2 * t * ⟪s.rail σ G - q, eVec G⟫`，
   结合 `strip_circle_dist_gt_of_lt` 与 `s.rail_proj_strictMonoOn`，
   证明对任意 `g ∈ Ico s.lo G`、`σ^2 = 1` 均有 `r_* < dist (s.rail σ g) O_*`。
6. **`Joint19.Ideal` 端到端主定理（`ideal_switch0_empty_on_Ico` 等）**：
   从 `DT.Path19.Ideal U X G B s` 自动提取 `B ∈ Ioo 0.70 0.72`、`s.x G < 0.562 < sin B`、
   `-X < G`、`Icc (-X) G ⊆ Icc s.lo s.hi` 与 `0 < r_*`，证明：
   - 第零换向圆对第一段上、下轨（`σ = 1`、`σ = -1`，统一 `σ^2 = 1`）
     在 `-X ≤ g < G` 上严格空：`r_* < dist (s.rail σ g) O_*`；
   - 在最后门 `g = G` 处严格取等号：`dist (s.rail σ G) O_* = r_*`；
   - 等价刻画：`∀ g ∈ Icc (-X) G, r_* ≤ dist (s.rail σ g) O_* ∧ (dist (s.rail σ g) O_* = r_* ↔ g = G)`。
   此外证明结论在完整前段 `Ico s.lo G` 上同样成立，且无需复制段或辅助点。
-/

open Set Real Filter Topology
open scoped RealInnerProductSpace

namespace DT.Lean20O
noncomputable section

open DT
open DT.Anchored19
open DT.Transfer19
open DT.Path19

/-! ## 1. 通用几何引理：换向圆半径、圆心次序与末门等号 -/

/-- 从 `0 < B < π / 2` 与 `s.r G > 0`、`s.x G > 0` 推出 `switchRadius (s.r G) (s.x G) B > 0`。 -/
theorem switchRadius_pos_of_strip (s : StripData) {G B : ℝ}
    (hG : G ∈ Icc s.lo s.hi) (hB0 : 0 < B) (hBpi : B < π / 2) :
    0 < switchRadius (s.r G) (s.x G) B := by
  unfold switchRadius
  have hsinB : 0 < Real.sin B := Real.sin_pos_of_pos_of_lt_pi hB0 (by linarith [Real.pi_pos])
  exact div_pos (mul_pos (s.hr_pos G hG) (s.x_pos hG)) hsinB

/-- 换向圆圆心相对于条带末圆圆心的精确位移：
    `O_* - s.O G = (s.r G * s.c G - r_* * cos B) • eVec G`。 -/
theorem switch_center_sub_strip_center (s : StripData) {G B : ℝ}
    (hG : G ∈ Icc s.lo s.hi) (hsinB : Real.sin B ≠ 0) :
    let r_star := switchRadius (s.r G) (s.x G) B
    let O_star := switchCenter (s.rail 1 G) r_star G B
    O_star - s.O G = (s.r G * s.c G - r_star * Real.cos B) • eVec G := by
  intro r_star O_star
  have hcos_a : Real.cos (s.angle G) = s.c G := by
    unfold StripData.angle StripData.c
    exact Real.cos_arcsin (s.x G)
  have hsin_a : Real.sin (s.angle G) = s.x G := s.sin_angle hG
  have hT : s.rail 1 G = s.O G + (s.r G * s.c G) • eVec G + (s.r G * s.x G) • normalVec G := by
    rw [s.rail_top_eq_stripTop]
    unfold stripTop
    rw [unitVec_add, ← eVec_eq_unitVec, show Real.arcsin (s.x G) = s.angle G from rfl,
      hcos_a, hsin_a]
    module
  have hr_sin : r_star * Real.sin B = s.r G * s.x G := by
    dsimp [r_star, switchRadius]
    field_simp [hsinB]
  dsimp [O_star, switchCenter]
  rw [hT, unitVec_add, ← eVec_eq_unitVec]
  calc
    (s.O G + (s.r G * s.c G) • eVec G + (s.r G * s.x G) • normalVec G) -
        r_star • (Real.cos B • eVec G + Real.sin B • normalVec G) - s.O G
        = (s.r G * s.c G - r_star * Real.cos B) • eVec G +
          (s.r G * s.x G - r_star * Real.sin B) • normalVec G := by module
    _ = (s.r G * s.c G - r_star * Real.cos B) • eVec G := by
          rw [hr_sin, sub_self, zero_smul, add_zero]

/-- 圆心严格前移：当 `0 < B < π / 2` 且 `s.x G < sin B` 时，
    `O_*` 位于 `s.O G` 沿 `eVec G` 的严格正向。 -/
theorem switch_center_shift_pos (s : StripData) {G B : ℝ}
    (hG : G ∈ Icc s.lo s.hi) (hB0 : 0 < B) (hBpi : B < π / 2)
    (hx_lt : s.x G < Real.sin B) :
    0 < s.r G * s.c G - switchRadius (s.r G) (s.x G) B * Real.cos B := by
  have hsinB : 0 < Real.sin B := Real.sin_pos_of_pos_of_lt_pi hB0 (by linarith [Real.pi_pos])
  have hcosB : 0 < Real.cos B := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hBpi⟩
  have hrG : 0 < s.r G := s.hr_pos G hG
  have hxG : 0 < s.x G := s.x_pos hG
  have hcG : 0 < s.c G := s.c_pos hG
  have hrew : s.r G * s.c G - switchRadius (s.r G) (s.x G) B * Real.cos B =
      (s.r G / Real.sin B) * (s.c G * Real.sin B - s.x G * Real.cos B) := by
    unfold switchRadius
    field_simp [hsinB.ne']
  rw [hrew]
  refine mul_pos (div_pos hrG hsinB) ?_
  have hcsq : s.c G ^ 2 = 1 - s.x G ^ 2 := by
    unfold StripData.c
    have hnn : 0 ≤ 1 - s.x G ^ 2 := by nlinarith [s.hx_hi G hG, s.hx_lo G hG]
    exact Real.sq_sqrt hnn
  have hsq : (s.x G * Real.cos B) ^ 2 < (s.c G * Real.sin B) ^ 2 := by
    have hpyth := Real.sin_sq_add_cos_sq B
    have hdiff : (s.c G * Real.sin B) ^ 2 - (s.x G * Real.cos B) ^ 2 =
        Real.sin B ^ 2 - s.x G ^ 2 := by
      calc
        (s.c G * Real.sin B) ^ 2 - (s.x G * Real.cos B) ^ 2
            = s.c G ^ 2 * Real.sin B ^ 2 - s.x G ^ 2 * Real.cos B ^ 2 := by ring
        _ = (1 - s.x G ^ 2) * Real.sin B ^ 2 - s.x G ^ 2 * (1 - Real.sin B ^ 2) := by
              rw [hcsq, show Real.cos B ^ 2 = 1 - Real.sin B ^ 2 by linarith]
        _ = Real.sin B ^ 2 - s.x G ^ 2 := by ring
    nlinarith
  nlinarith [mul_pos hxG hcosB, mul_pos hcG hsinB]

/-- 由 `σ^2 = 1` 拆分 `σ = 1 ∨ σ = -1`。 -/
private theorem eq_one_or_neg_one_of_sq_eq_one {σ : ℝ} (hσ : σ ^ 2 = 1) : σ = 1 ∨ σ = -1 := by
  rcases mul_eq_zero.mp (show (σ - 1) * (σ + 1) = 0 by nlinarith) with h | h
  · exact .inl (by linarith)
  · exact .inr (by linarith)

/-- 末门上端点等号：`dist (s.rail 1 G) O_* = r_*`。 -/
theorem switch_circle_dist_top_eq (s : StripData) {G B : ℝ}
    (hr_star_nn : 0 ≤ switchRadius (s.r G) (s.x G) B) :
    let r_star := switchRadius (s.r G) (s.x G) B
    dist (s.rail 1 G) (switchCenter (s.rail 1 G) r_star G B) = r_star := by
  intro r_star
  rw [dist_eq_norm]
  have hsub : s.rail 1 G - switchCenter (s.rail 1 G) r_star G B = r_star • unitVec (G + B) := by
    unfold switchCenter
    abel
  rw [hsub, norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs, abs_of_nonneg hr_star_nn]

/-- 末门下端点等号：`dist (s.rail (-1) G) O_* = r_*`。 -/
theorem switch_circle_dist_bot_eq (s : StripData) {G B : ℝ}
    (hG : G ∈ Icc s.lo s.hi) (hsinB : Real.sin B ≠ 0)
    (hr_star_nn : 0 ≤ switchRadius (s.r G) (s.x G) B) :
    let r_star := switchRadius (s.r G) (s.x G) B
    dist (s.rail (-1) G) (switchCenter (s.rail 1 G) r_star G B) = r_star := by
  intro r_star
  have hξG : s.x G ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [s.hx_lo G hG], by linarith [s.hx_hi G hG]⟩
  have hB : switchCenter (s.rail 1 G) r_star G B + r_star • unitVec (G - B) = s.rail (-1) G := by
    rw [s.rail_top_eq_stripTop, s.rail_bot_eq_stripBot]
    exact switch_entry_B_eq hsinB hξG
  rw [dist_eq_norm]
  have hsub : s.rail (-1) G - switchCenter (s.rail 1 G) r_star G B = r_star • unitVec (G - B) := by
    rw [← hB]
    abel
  rw [hsub, norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs, abs_of_nonneg hr_star_nn]

/-- 末门等号（统一 `σ^2 = 1` 版本）。 -/
theorem switch_circle_dist_eq_at_G (s : StripData) {σ G B : ℝ}
    (hσ : σ ^ 2 = 1) (hG : G ∈ Icc s.lo s.hi) (hsinB : Real.sin B ≠ 0)
    (hr_star_nn : 0 ≤ switchRadius (s.r G) (s.x G) B) :
    let r_star := switchRadius (s.r G) (s.x G) B
    dist (s.rail σ G) (switchCenter (s.rail 1 G) r_star G B) = r_star := by
  rcases eq_one_or_neg_one_of_sq_eq_one hσ with rfl | rfl
  · exact switch_circle_dist_top_eq s hr_star_nn
  · exact switch_circle_dist_bot_eq s hG hsinB hr_star_nn

/-! ## 2. 由 `strip_sweep_lower` 推出的末条带圆严格空性与换向圆根轴比较 -/

/-- 圆幂展开恒等式：若 `‖p - O‖² = r²` 且 `p - O = r • n`，则对任意 `q`，
    `‖q - O‖² - r² = ‖q - p‖² + 2 * r * ⟪n, q - p⟫`。 -/
private theorem circle_power_expand {O p q n : P} {r : ℝ}
    (hpo : p - O = r • n) (hn : ‖n‖ = 1) :
    ‖q - O‖ ^ 2 - r ^ 2 = ‖q - p‖ ^ 2 + 2 * r * ⟪n, q - p⟫ := by
  have hrew : q - O = (q - p) + r • n := by
    rw [← hpo]
    abel
  rw [hrew, norm_add_sq_real, norm_smul, Real.norm_eq_abs, hn, mul_one, sq_abs,
    real_inner_smul_right, real_inner_comm (q - p) n]
  ring

/-- **同条带圆严格空性**：由 `s.strip_sweep_lower` 直接推出，
    对任意 `σ^2 = 1` 及 `g, G ∈ Icc s.lo s.hi` 且 `g ≠ G`，
    `s.r G ^ 2 < ‖s.rail σ g - s.O G‖ ^ 2`（从而 `s.r G < dist (s.rail σ g) (s.O G)`）。 -/
theorem strip_circle_pow_gt_of_ne (s : StripData) {σ g G : ℝ}
    (hσ : σ ^ 2 = 1) (hg : g ∈ Icc s.lo s.hi) (hG : G ∈ Icc s.lo s.hi) (hne : g ≠ G) :
    s.r G ^ 2 < ‖s.rail σ g - s.O G‖ ^ 2 := by
  set p := s.rail σ G
  set p' := s.rail (-σ) G
  set q := s.rail σ g
  set n := s.normal σ G
  set rG := s.r G
  have hrG : 0 < rG := s.hr_pos G hG
  have hpo : p - s.O G = rG • n := by
    dsimp [p, n, rG, StripData.rail]
    abel
  have hn : ‖n‖ = 1 := norm_eVec _
  have hsw := s.strip_sweep_lower hσ hσ hG hg hne.symm
  have hpow_p' : ‖p' - s.O G‖ ^ 2 - rG ^ 2 = 0 := by
    rw [norm_sub_rev]
    have := s.norm_sq_center_sub_rail (σ := -σ) (g := G)
    dsimp [p', rG]
    linarith
  have hchord : ‖p' - p‖ ^ 2 + 2 * rG * ⟪n, p' - p⟫ = 0 := by
    rw [← circle_power_expand hpo hn]
    exact hpow_p'
  have hne_pp' : p' ≠ p := (s.rail_gate_ne hσ hG).symm
  have hdist_pos : 0 < ‖p' - p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne_pp'))
  have hpow_q : ‖q - s.O G‖ ^ 2 - rG ^ 2 = ‖q - p‖ ^ 2 + 2 * rG * ⟪n, q - p⟫ :=
    circle_power_expand hpo hn
  have hmul : 0 < ‖p' - p‖ ^ 2 * (‖q - p‖ ^ 2 + 2 * rG * ⟪n, q - p⟫) := by
    nlinarith [hsw, hchord, hrG]
  have hpos : 0 < ‖q - p‖ ^ 2 + 2 * rG * ⟪n, q - p⟫ := pos_of_mul_pos_right hmul hdist_pos.le
  linarith [hpow_q]

/-- **同条带圆严格空性（距离形式）**。 -/
theorem strip_circle_dist_gt_of_ne (s : StripData) {σ g G : ℝ}
    (hσ : σ ^ 2 = 1) (hg : g ∈ Icc s.lo s.hi) (hG : G ∈ Icc s.lo s.hi) (hne : g ≠ G) :
    s.r G < dist (s.rail σ g) (s.O G) := by
  have hpow := strip_circle_pow_gt_of_ne s hσ hg hG hne
  rw [dist_eq_norm]
  nlinarith [s.hr_pos G hG, norm_nonneg (s.rail σ g - s.O G)]

/-- **根轴 / 圆心次序恒等式**：若两圆 `(O₁, r₁)`、`(O₂, r₂)` 共同经过点 `p`，则对任意 `q`：
    `(‖q - O₂‖² - r₂²) - (‖q - O₁‖² - r₁²) = 2 * ⟪p - q, O₂ - O₁⟫`。 -/
private theorem radical_axis_diff {O₁ O₂ p q : P} {r₁ r₂ : ℝ}
    (hp₁ : ‖p - O₁‖ ^ 2 = r₁ ^ 2) (hp₂ : ‖p - O₂‖ ^ 2 = r₂ ^ 2) :
    (‖q - O₂‖ ^ 2 - r₂ ^ 2) - (‖q - O₁‖ ^ 2 - r₁ ^ 2) = 2 * ⟪p - q, O₂ - O₁⟫ := by
  have h1 : ‖q - O₁‖ ^ 2 - r₁ ^ 2 = ‖q - p‖ ^ 2 + 2 * ⟪q - p, p - O₁⟫ := by
    have hrew : q - O₁ = (q - p) + (p - O₁) := by abel
    rw [hrew, norm_add_sq_real, hp₁]
    ring
  have h2 : ‖q - O₂‖ ^ 2 - r₂ ^ 2 = ‖q - p‖ ^ 2 + 2 * ⟪q - p, p - O₂⟫ := by
    have hrew : q - O₂ = (q - p) + (p - O₂) := by abel
    rw [hrew, norm_add_sq_real, hp₂]
    ring
  rw [h1, h2]
  have hsub : ⟪q - p, p - O₂⟫ - ⟪q - p, p - O₁⟫ = ⟪p - q, O₂ - O₁⟫ := by
    rw [← inner_sub_right, show (p - O₂) - (p - O₁) = -(O₂ - O₁) by abel,
      inner_neg_right, show q - p = -(p - q) by abel, inner_neg_left, neg_neg]
  linarith

/-- **通用换向圆严格空性（圆幂形式）**：
    对任意 `s : StripData`、`σ^2 = 1`、`0 < B < π / 2`、`s.x G < sin B` 及 `g ∈ Ico s.lo G`
    （`G ∈ Icc s.lo s.hi`），换向圆在 `s.rail σ g` 处圆幂严格为正。 -/
theorem switch_circle_pow_gt_of_lt (s : StripData) {σ g G B : ℝ}
    (hσ : σ ^ 2 = 1) (hg : g ∈ Icc s.lo s.hi) (hG : G ∈ Icc s.lo s.hi) (hlt : g < G)
    (hB0 : 0 < B) (hBpi : B < π / 2) (hx_lt : s.x G < Real.sin B) :
    let r_star := switchRadius (s.r G) (s.x G) B
    let O_star := switchCenter (s.rail 1 G) r_star G B
    r_star ^ 2 < ‖s.rail σ g - O_star‖ ^ 2 := by
  intro r_star O_star
  have hsinB : 0 < Real.sin B := Real.sin_pos_of_pos_of_lt_pi hB0 (by linarith [Real.pi_pos])
  have hr_pos : 0 < r_star := switchRadius_pos_of_strip s hG hB0 hBpi
  have hG_dist : dist (s.rail σ G) O_star = r_star :=
    switch_circle_dist_eq_at_G s hσ hG hsinB.ne' hr_pos.le
  have hp_sw : ‖s.rail σ G - O_star‖ ^ 2 = r_star ^ 2 := by
    rw [← dist_eq_norm, hG_dist]
  have hp_strip : ‖s.rail σ G - s.O G‖ ^ 2 = s.r G ^ 2 := by
    rw [norm_sub_rev]
    exact s.norm_sq_center_sub_rail
  have hrad := radical_axis_diff (q := s.rail σ g) hp_strip hp_sw
  have hshift := switch_center_sub_strip_center s hG hsinB.ne'
  have ht_pos : 0 < s.r G * s.c G - r_star * Real.cos B :=
    switch_center_shift_pos s hG hB0 hBpi hx_lt
  have hproj_pos : 0 < ⟪s.rail σ G - s.rail σ g, eVec G⟫ := by
    have hmono := s.rail_proj_strictMonoOn hσ hG hg hG hlt
    rw [inner_sub_left]
    linarith
  have hinner_pos : 0 < ⟪s.rail σ G - s.rail σ g, O_star - s.O G⟫ := by
    rw [hshift, real_inner_smul_right]
    exact mul_pos ht_pos hproj_pos
  have hstrip_pos : 0 < ‖s.rail σ g - s.O G‖ ^ 2 - s.r G ^ 2 := by
    linarith [strip_circle_pow_gt_of_ne s hσ hg hG hlt.ne]
  linarith

/-- **通用换向圆严格空性（距离形式）**。 -/
theorem switch_circle_dist_gt_of_lt (s : StripData) {σ g G B : ℝ}
    (hσ : σ ^ 2 = 1) (hg : g ∈ Icc s.lo s.hi) (hG : G ∈ Icc s.lo s.hi) (hlt : g < G)
    (hB0 : 0 < B) (hBpi : B < π / 2) (hx_lt : s.x G < Real.sin B) :
    let r_star := switchRadius (s.r G) (s.x G) B
    let O_star := switchCenter (s.rail 1 G) r_star G B
    r_star < dist (s.rail σ g) O_star := by
  intro r_star O_star
  have hr_pos : 0 < r_star := switchRadius_pos_of_strip s hG hB0 hBpi
  have hpow := switch_circle_pow_gt_of_lt s hσ hg hG hlt hB0 hBpi hx_lt
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (s.rail σ g - O_star)]

/-! ## 3. 接上 `DT.Path19.Ideal`：无需额外假设的数值提取与主定理 -/

/-- 初等下界：对 `t ≥ 0`，`t - t^3 / 6 ≤ sin t`。 -/
private theorem sin_ge_cubic {t : ℝ} (ht : 0 ≤ t) : t - t ^ 3 / 6 ≤ Real.sin t := by
  have hnn : ∀ (f f' : ℝ → ℝ), f 0 = 0 →
      (∀ u, HasDerivAt f (f' u) u) → (∀ u, 0 ≤ u → 0 ≤ f' u) →
      ∀ u, 0 ≤ u → 0 ≤ f u := by
    intro f f' h0 hd hp u hu
    have hm : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hd y).deriv]; exact hp y (interior_subset hy))
    linarith [hm (show (0 : ℝ) ∈ Ici 0 by simp) hu hu]
  have hsin1 : ∀ u, 0 ≤ u → Real.sin u ≤ u := fun u hu => by
    have := hnn (fun y => y - Real.sin y) (fun y => 1 - Real.cos y) (by simp)
      (fun y => (hasDerivAt_id y).sub (Real.hasDerivAt_sin y))
      (fun y _ => by linarith [Real.cos_le_one y]) u hu
    linarith
  have hcos2 : ∀ u, 0 ≤ u → 1 - u ^ 2 / 2 ≤ Real.cos u := fun u hu => by
    have := hnn (fun y => Real.cos y - (1 - y ^ 2 / 2)) (fun y => y - Real.sin y) (by simp)
      (fun y => by
        have hd := (Real.hasDerivAt_cos y).sub
          ((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2))
        exact (show -Real.sin y - (0 - (2 : ℕ) * y ^ (2 - 1) / 2) = y - Real.sin y by
          norm_num; ring) ▸ hd)
      (fun y hy => by linarith [hsin1 y hy]) u hu
    linarith
  have := hnn (fun y => Real.sin y - (y - y ^ 3 / 6)) (fun y => Real.cos y - (1 - y ^ 2 / 2))
    (by simp)
    (fun y => by
      have hd := (Real.hasDerivAt_sin y).sub
        ((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6))
      exact (show Real.cos y - (1 - (3 : ℕ) * y ^ (3 - 1) / 6) =
        Real.cos y - (1 - y ^ 2 / 2) by norm_num; ring) ▸ hd)
    (fun y hy => by linarith [hcos2 y hy]) t ht
  linarith

/-- 从 `DT.Path19.Ideal U X G B s` 自动提取换向圆空性所需的全部参数范围与不等式。 -/
theorem ideal_switch0_params {U X G B : ℝ} {s : StripData} (hI : Ideal U X G B s) :
    0 < B ∧ B < π / 2 ∧
    G ∈ Icc (-0.284 : ℝ) (-0.283) ∧
    -X < G ∧
    Icc (-X) G ⊆ Icc s.lo s.hi ∧
    s.x G < Real.sin B ∧
    0 < switchRadius (s.r G) (s.x G) B := by
  have hG_box := hI.sel.stat.1
  have hB_box := hI.sel.stat.2.1
  have hxg_box := hI.sel.stat.2.2.2.2.2.2.2.2.2.2.1
  have hG_Icc : G ∈ Icc (-0.284 : ℝ) (-0.283) := by
    norm_num [Iv.mem, gBIv, GGZ, RBOXZ, SR, S] at hG_box
    exact ⟨by linarith [hG_box.1], by linarith [hG_box.2]⟩
  have hB_Icc : B ∈ Icc (0.712 : ℝ) 0.713 := by
    norm_num [Iv.mem, bBIv, BBZ, RBOXZ, SR, S] at hB_box
    exact ⟨by linarith [hB_box.1], by linarith [hB_box.2]⟩
  have hB0 : 0 < B := by linarith [hB_Icc.1]
  have hBpi : B < π / 2 := by linarith [hB_Icc.2, Real.pi_gt_three]
  have hX_bnd := DT.dottie_X_bounds hI.sel.a.hx hI.sel.a.eq
  have hnegX_lt_G : -X < G := by linarith [hX_bnd.1, hG_Icc.1]
  have hsub : Icc (-X) G ⊆ Icc s.lo s.hi := by
    intro g hg
    exact ⟨by linarith [hI.lo, hg.1], by linarith [hI.hi, hg.2, hG_Icc.2]⟩
  have hxg_lt : s.x G < 0.562 := by
    norm_num [Iv.mem, xgTIv, SR, S] at hxg_box
    linarith [hxg_box.2]
  have hsinB_gt : (0.562 : ℝ) < Real.sin B := by
    have hmono : Real.sin 0.712 ≤ Real.sin B :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
        ⟨by linarith [Real.pi_pos], by linarith [hBpi]⟩
        hB_Icc.1
    have hcub := sin_ge_cubic (show (0 : ℝ) ≤ 0.712 by norm_num)
    have hval : (0.562 : ℝ) < (0.712 : ℝ) - (0.712 : ℝ) ^ 3 / 6 := by norm_num
    linarith
  have hx_lt : s.x G < Real.sin B := lt_trans hxg_lt hsinB_gt
  have hr_pos : 0 < switchRadius (s.r G) (s.x G) B :=
    switchRadius_pos_of_strip s (hsub ⟨hnegX_lt_G.le, le_rfl⟩) hB0 hBpi
  exact ⟨hB0, hBpi, hG_Icc, hnegX_lt_G, hsub, hx_lt, hr_pos⟩

/-- **第零换向圆圆心严格位于第一段末圆圆心沿 `eVec G` 的正向**（由 `Ideal` 直接导出）。 -/
theorem ideal_switch0_center_order {U X G B : ℝ} {s : StripData} (hI : Ideal U X G B s) :
    let r_star := switchRadius (s.r G) (s.x G) B
    let O_star := switchCenter (s.rail 1 G) r_star G B
    O_star - s.O G = (s.r G * s.c G - r_star * Real.cos B) • eVec G ∧
    0 < s.r G * s.c G - r_star * Real.cos B := by
  obtain ⟨hB0, hBpi, _, hnegX_lt_G, hsub, hx_lt, _⟩ := ideal_switch0_params hI
  have hG_mem : G ∈ Icc s.lo s.hi := hsub ⟨hnegX_lt_G.le, le_rfl⟩
  have hsinB : Real.sin B ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hB0 (by linarith [Real.pi_pos])).ne'
  exact ⟨switch_center_sub_strip_center s hG_mem hsinB,
    switch_center_shift_pos s hG_mem hB0 hBpi hx_lt⟩

/-- **主定理（`Lean20O`）**：基于 `DT.Path19.Ideal U X G B s`，第零换向圆
    `(O_*, r_*) = (switchCenter (s.rail 1 G) r_* G B, switchRadius (s.r G) (s.x G) B)`
    满足 `r_* > 0`，对第一段上、下轨（统一 `σ^2 = 1`）在 `-X ≤ g < G` 上严格空
    （`dist (s.rail σ g) O_* > r_*`），并在最后门 `g = G` 处严格取等号。 -/
theorem ideal_switch0_empty_on_Ico {U X G B : ℝ} {s : StripData} (hI : Ideal U X G B s) :
    let r_star := switchRadius (s.r G) (s.x G) B
    let O_star := switchCenter (s.rail 1 G) r_star G B
    0 < r_star ∧
    (∀ σ : ℝ, σ ^ 2 = 1 → ∀ g ∈ Ico (-X) G, r_star < dist (s.rail σ g) O_star) ∧
    (∀ σ : ℝ, σ ^ 2 = 1 → dist (s.rail σ G) O_star = r_star) := by
  intro r_star O_star
  obtain ⟨hB0, hBpi, _, hnegX_lt_G, hsub, hx_lt, hr_pos⟩ := ideal_switch0_params hI
  have hG_mem : G ∈ Icc s.lo s.hi := hsub ⟨hnegX_lt_G.le, le_rfl⟩
  have hsinB : Real.sin B ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hB0 (by linarith [Real.pi_pos])).ne'
  refine ⟨hr_pos, ?_, ?_⟩
  · intro σ hσ g hg
    exact switch_circle_dist_gt_of_lt s hσ (hsub ⟨hg.1, hg.2.le⟩) hG_mem hg.2 hB0 hBpi hx_lt
  · intro σ hσ
    exact switch_circle_dist_eq_at_G s hσ hG_mem hsinB hr_pos.le

/-- **主定理上、下轨显式分写版本**（同时包含 `[-X, G)` 严格空与 `G` 处等号）。 -/
theorem ideal_switch0_empty_top_bot {U X G B : ℝ} {s : StripData} (hI : Ideal U X G B s) :
    let r_star := switchRadius (s.r G) (s.x G) B
    let O_star := switchCenter (s.rail 1 G) r_star G B
    (∀ g ∈ Ico (-X) G, r_star < dist (s.rail 1 g) O_star) ∧
    (∀ g ∈ Ico (-X) G, r_star < dist (s.rail (-1) g) O_star) ∧
    dist (s.rail 1 G) O_star = r_star ∧
    dist (s.rail (-1) G) O_star = r_star := by
  obtain ⟨_, hgt, heq⟩ := ideal_switch0_empty_on_Ico hI
  exact ⟨hgt 1 (by norm_num), hgt (-1) (by norm_num), heq 1 (by norm_num), heq (-1) (by norm_num)⟩

/-- **闭区间 `[-X, G]` 非严格空性与等号刻画**：`dist (s.rail σ g) O_* ≥ r_*`，
    且取等号当且仅当 `g = G`。 -/
theorem ideal_switch0_empty_iff {U X G B : ℝ} {s : StripData} (hI : Ideal U X G B s)
    {σ g : ℝ} (hσ : σ ^ 2 = 1) (hg : g ∈ Icc (-X) G) :
    let r_star := switchRadius (s.r G) (s.x G) B
    let O_star := switchCenter (s.rail 1 G) r_star G B
    r_star ≤ dist (s.rail σ g) O_star ∧ (dist (s.rail σ g) O_star = r_star ↔ g = G) := by
  intro r_star O_star
  obtain ⟨_, hgt, heq⟩ := ideal_switch0_empty_on_Ico hI
  rcases eq_or_lt_of_le hg.2 with rfl | hlt
  · exact ⟨(heq σ hσ).ge, ⟨fun _ => rfl, fun _ => heq σ hσ⟩⟩
  · have hs : r_star < dist (s.rail σ g) O_star := hgt σ hσ g ⟨hg.1, hlt⟩
    exact ⟨hs.le, ⟨fun h => absurd h hs.ne', fun h => absurd h hlt.ne⟩⟩

/-- **扩展到完整延拓区间 `Ico s.lo G` 的严格空性**（同样无需额外假设）。 -/
theorem ideal_switch0_empty_on_lo_Ico {U X G B : ℝ} {s : StripData} (hI : Ideal U X G B s) :
    let r_star := switchRadius (s.r G) (s.x G) B
    let O_star := switchCenter (s.rail 1 G) r_star G B
    ∀ σ : ℝ, σ ^ 2 = 1 → ∀ g ∈ Ico s.lo G, r_star < dist (s.rail σ g) O_star := by
  intro r_star O_star σ hσ g hg
  obtain ⟨hB0, hBpi, _, hnegX_lt_G, hsub, hx_lt, _⟩ := ideal_switch0_params hI
  have hG_mem : G ∈ Icc s.lo s.hi := hsub ⟨hnegX_lt_G.le, le_rfl⟩
  exact switch_circle_dist_gt_of_lt s hσ ⟨hg.1, hg.2.le.trans hG_mem.2⟩ hG_mem hg.2 hB0 hBpi hx_lt

#print axioms switch_center_sub_strip_center
#print axioms switch_center_shift_pos
#print axioms switch_circle_dist_eq_at_G
#print axioms strip_circle_pow_gt_of_ne
#print axioms strip_circle_dist_gt_of_ne
#print axioms switch_circle_pow_gt_of_lt
#print axioms switch_circle_dist_gt_of_lt
#print axioms ideal_switch0_params
#print axioms ideal_switch0_center_order
#print axioms ideal_switch0_empty_on_Ico
#print axioms ideal_switch0_empty_top_bot
#print axioms ideal_switch0_empty_iff
#print axioms ideal_switch0_empty_on_lo_Ico

end
end DT.Lean20O
