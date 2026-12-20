import Mixed22
import UpperRailComplete

/-!
# Lean23I：真实上轨 `[-p.X, p.G]` 与 `[p.H, p.G]` 的无假设曲率 `< 2`、法向角余弦 `> 0.8`、半径界、保护点与支撑排除

命名空间：`DT.Lean23I`
依赖：`import Mixed22`、`import UpperRailComplete`（含 `SameStrip`、`StripGateBridge`、`UpperRailAudit`）。

全部定理对任意 `p : Plan` 成立，无额外数值假设、无 `sorry`、`admit`、`native_decide` 或新公理。
-/

open Real Set Filter Topology DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open scoped RealInnerProductSpace Classical

namespace DT.Lean23I
noncomputable section

/-! ## 1. 无假设基础界：半径、`x'`、`x` 单调性、坐标单调性与法向余弦界 -/

/-- 将 `p.s` 限制到首条带 `[-p.X, p.G]`。 -/
def firstStrip (p : Plan) : StripData :=
  p.s.restrict (-p.X) p.G p.pars.hlo.le p.pars.hhi.le

/-- 将 `p.s` 限制到短轨 `[p.H, p.G]`。 -/
def shortStrip (p : Plan) : StripData :=
  p.s.restrict p.H p.G (p.pars.hlo.le.trans p.pars.hXH) p.pars.hhi.le

lemma short_subset_first (p : Plan) : Icc p.H p.G ⊆ Icc (-p.X) p.G :=
  fun _ hg => ⟨p.pars.hXH.trans hg.1, hg.2⟩

lemma first_subset_times (p : Plan) : Icc (-p.X) p.G ⊆ times p.X :=
  fun _ hg => ⟨hg.1, hg.2.trans p.pars.hG_icc.2⟩

lemma times_subset_strip (p : Plan) : times p.X ⊆ Icc p.s.lo p.s.hi :=
  fun _ hg => Ioo_subset_Icc_self (DT.Radial21.valid hg)

lemma first_subset_strip (p : Plan) : Icc (-p.X) p.G ⊆ Icc p.s.lo p.s.hi :=
  fun _ hg => ⟨p.pars.hlo.le.trans hg.1, hg.2.trans p.pars.hhi.le⟩

lemma short_subset_strip (p : Plan) : Icc p.H p.G ⊆ Icc p.s.lo p.s.hi :=
  (short_subset_first p).trans (first_subset_strip p)

/-- 半径 `p.s.r` 在 `[-p.X, p.G]` 上严格递减。 -/
theorem plan_r_strictAnti_first (p : Plan) : StrictAntiOn p.s.r (Icc (-p.X) p.G) :=
  p.s.r_strictAntiOn.mono (first_subset_strip p)

/-- 半径 `p.s.r` 在 `[p.H, p.G]` 上严格递减。 -/
theorem plan_r_strictAnti_short (p : Plan) : StrictAntiOn p.s.r (Icc p.H p.G) :=
  p.s.r_strictAntiOn.mono (short_subset_strip p)

/-- **无假设半径下界（首条带 `[-p.X, p.G]`）**。 -/
theorem plan_r_ge_on_first (p : Plan) {g : ℝ} (hg : g ∈ Icc (-p.X) p.G) :
    (0.6886952378 : ℝ) < p.s.r g := by
  have hdec := (DT.Lean21A.plan_r_decimal_bounds p).1
  have hle : p.s.r p.G ≤ p.s.r g :=
    (plan_r_strictAnti_first p).antitoneOn hg ⟨p.pars.hXG, le_rfl⟩ hg.2
  linarith

/-- **无假设半径下界（短轨 `[p.H, p.G]`）**。 -/
theorem plan_r_ge_on_short (p : Plan) {g : ℝ} (hg : g ∈ Icc p.H p.G) :
    (0.6886952378 : ℝ) < p.s.r g :=
  plan_r_ge_on_first p (short_subset_first p hg)

/-- **无假设半径双边紧界（短轨 `[p.H, p.G]`）**。 -/
theorem plan_r_bounds_short (p : Plan) {g : ℝ} (hg : g ∈ Icc p.H p.G) :
    (0.6886952378 : ℝ) < p.s.r g ∧ p.s.r g < (0.7376900076 : ℝ) := by
  refine ⟨plan_r_ge_on_short p hg, ?_⟩
  have hup := (DT.Lean21A.plan_r_decimal_bounds p).2.2.2
  have hle : p.s.r g ≤ p.s.r p.H :=
    (plan_r_strictAnti_short p).antitoneOn ⟨le_rfl, p.pars.hHG⟩ hg hg.1
  linarith

/-- 在整个 `times p.X = [-p.X, -0.283]` 上 `p.s.x' g < 0`。 -/
theorem plan_x'_neg_times (p : Plan) {g : ℝ} (hg : g ∈ times p.X) : p.s.x' g < 0 := by
  have hmem := times_subset_strip p hg
  rw [p.ideal.ode g hmem]
  exact DT.Lean15I.odeR_neg_on_admissibleTube (DT.Transfer19.UIv_subset_tube p.pars.hU_iv)
    (in_tube_time p.pars.hX_ioo p.pars.hcosX hg) (p.ideal.sel.a.tube hg)

/-- 在整个 `times p.X = [-p.X, -0.283]` 上 `p.s.x` 单调非增。 -/
theorem plan_x_antitone_times (p : Plan) : AntitoneOn p.s.x (times p.X) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun g hg => (p.s.hd_x g (times_subset_strip p hg)).continuousAt.continuousWithinAt)
    (fun g hg => (p.s.hd_x g (times_subset_strip p (interior_subset hg))).differentiableAt.differentiableWithinAt) ?_
  intro g hg
  have hg' := interior_subset hg
  rw [(p.s.hd_x g (times_subset_strip p hg')).deriv]
  exact (plan_x'_neg_times p hg').le

/-- **无假设法向夹角余弦界（首条带 `[-p.X, p.G]`）**：任意两点 `0.8 < cos(θ₁(g₁) - θ₁(g₂))`。 -/
theorem plan_upper_cos_gt (p : Plan) {g₁ g₂ : ℝ}
    (hg₁ : g₁ ∈ Icc (-p.X) p.G) (hg₂ : g₂ ∈ Icc (-p.X) p.G) :
    (0.8 : ℝ) < Real.cos (p.s.normalAngle 1 g₁ - p.s.normalAngle 1 g₂) := by
  let S0 := firstStrip p
  exact S0.cos_normalAngle_upper_gt_of_x'_nonpos
    (fun g hg => (plan_x'_neg_times p (first_subset_times p hg)).le) hg₁ hg₂

/-- **无假设法向夹角余弦界（短轨 `[p.H, p.G]`）**。 -/
theorem plan_upper_cos_gt_short (p : Plan) {g₁ g₂ : ℝ}
    (hg₁ : g₁ ∈ Icc p.H p.G) (hg₂ : g₂ ∈ Icc p.H p.G) :
    (0.8 : ℝ) < Real.cos (p.s.normalAngle 1 g₁ - p.s.normalAngle 1 g₂) :=
  plan_upper_cos_gt p (short_subset_first p hg₁) (short_subset_first p hg₂)

/-- 在整个 `times p.X = [-p.X, -0.283]` 上，上轨法线角 `g + arcsin(x(g)) ∈ (0, π/2)`。 -/
theorem plan_top_angle_mem_Ioo_times (p : Plan) {g : ℝ} (hg : g ∈ times p.X) :
    p.s.normalAngle 1 g ∈ Ioo (0 : ℝ) (Real.pi / 2) := by
  have hp := p.pars
  have htube : p.s.x g ∈ DT.admissibleSlice g := p.ideal.sel.a.tube hg
  have hx_lin : 0.30 - 0.7 * g ≤ p.s.x g := le_trans (le_max_right _ _) htube.1
  have hneg_g_pos : 0 < -g := by linarith [hg.2]
  have hsin_lt : Real.sin (-g) < p.s.x g := by
    have h1 : Real.sin (-g) ≤ -g := (Real.sin_lt hneg_g_pos).le
    have h2 : -g < 0.30 - 0.7 * g := by linarith [hg.1, hp.hX_ioo.2]
    linarith
  have hneg_g_mem : -g ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hg.2, Real.pi_gt_three], by linarith [hg.1, hp.hX_ioo.2, Real.pi_gt_three]⟩
  have hlt_a : -g < Real.arcsin (p.s.x g) := by
    rw [← Real.arcsin_sin hneg_g_mem.1 hneg_g_mem.2]
    exact Real.arcsin_lt_arcsin (Real.neg_one_le_sin (-g)) hsin_lt (by linarith [htube.2])
  have ha_lt_pi2 : Real.arcsin (p.s.x g) < Real.pi / 2 :=
    Real.arcsin_lt_pi_div_two.mpr (by linarith [htube.2])
  unfold StripData.normalAngle StripData.angle
  exact ⟨by linarith, by linarith⟩

/-- 在整个 `times p.X = [-p.X, -0.283]` 上，上轨横坐标严格递增。 -/
theorem plan_upper_x_strictMono_times (p : Plan) :
    StrictMonoOn (fun t => p.s.rail 1 t 0) (times p.X) := by
  let St := p.s.restrict (-p.X) (-0.283) p.pars.hlo.le (by linarith [p.ideal.hi])
  exact St.rail_upper_x_strictMonoOn (fun g hg => plan_top_angle_mem_Ioo_times p (Ioo_subset_Icc_self hg))

/-- 在整个 `times p.X = [-p.X, -0.283]` 上，上轨纵坐标严格递减。 -/
theorem plan_upper_y_strictAnti_times (p : Plan) :
    StrictAntiOn (fun t => p.s.rail 1 t 1) (times p.X) := by
  let St := p.s.restrict (-p.X) (-0.283) p.pars.hlo.le (by linarith [p.ideal.hi])
  exact St.rail_upper_y_strictAntiOn (fun g hg => plan_top_angle_mem_Ioo_times p (Ioo_subset_Icc_self hg))

/-! ## 2. 通用 ODE 上界引理与 `Frames21` 轨道坐标包围 -/

/-- 基于泰勒多项式的局部 `odeR` 上界引理（纯代数验证条件）。 -/
theorem odeR_le_of_box {U g x gHi xLo xHi xpHi : ℝ}
    (hU : U ∈ Icc (1.5934 : ℝ) 1.5936)
    (hg_lo : -0.75 ≤ g) (hg_hi : g ≤ gHi) (hgHi_hi : gHi ≤ -0.28)
    (hx_lo : xLo ≤ x) (hx_hi : x ≤ xHi) (hxLo_lo : 0.55 ≤ xLo) (hxHi_hi : xHi ≤ 0.89)
    (hden_ub : DT.odeDen U g x < 0)
    (hxcs_nn : 0 ≤ xHi * cosHiPoly (-gHi) - sinLoPoly (-gHi))
    (hdsum_nn : 0 ≤ 3 * xHi * cosHiPoly (-gHi) - (1 - xHi ^ 2) * sinLoPoly (-gHi))
    (hnum_pos : 0 < (1 - xHi ^ 2) * (1 - 1.5936 * (xHi * cosHiPoly (-gHi) - sinLoPoly (-gHi))))
    (hden_neg : 1 + 2 * xLo ^ 2 - 1.5936 * (3 * xHi * cosHiPoly (-gHi) - (1 - xHi ^ 2) * sinLoPoly (-gHi)) < 0)
    (hxp : xpHi * (1 + 2 * xLo ^ 2 - 1.5936 * (3 * xHi * cosHiPoly (-gHi) - (1 - xHi ^ 2) * sinLoPoly (-gHi))) ≤
           (1 - xHi ^ 2) * (1 - 1.5936 * (xHi * cosHiPoly (-gHi) - sinLoPoly (-gHi)))) :
    DT.odeR U g x ≤ xpHi := by
  have hpi : (3 : ℝ) < Real.pi := three_lt_pi
  have hg_neg_lo : -gHi ≤ -g := by linarith
  have hngHi_nn : 0 ≤ -gHi := by linarith
  have hcos_le : Real.cos g ≤ cosHiPoly (-gHi) := by
    have h1 : Real.cos g = Real.cos (-g) := (Real.cos_neg g).symm
    have h2 : Real.cos (-g) ≤ Real.cos (-gHi) :=
      Real.strictAntiOn_cos.antitoneOn ⟨hngHi_nn, by linarith⟩ ⟨by linarith, by linarith⟩ hg_neg_lo
    exact h1.le.trans (h2.trans (cos_le_taylor4 (-gHi)))
  have hcos_pos : 0 < Real.cos g :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin_le : Real.sin g ≤ -sinLoPoly (-gHi) := by
    have h1 : Real.sin g = -Real.sin (-g) := by rw [← Real.sin_neg]; congr 1; ring
    have h2 : Real.sin (-gHi) ≤ Real.sin (-g) :=
      Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hg_neg_lo
    have h3 : sinLoPoly (-gHi) ≤ Real.sin (-gHi) := taylor7_le_sin hngHi_nn
    linarith
  have h1x_le : 1 - xHi ^ 2 ≤ 1 - x ^ 2 := by nlinarith
  have h1x_pos : 0 < 1 - xHi ^ 2 := by nlinarith
  set cG := cosHiPoly (-gHi)
  set sG := -sinLoPoly (-gHi)
  have hxcs_nn' : 0 ≤ xHi * cG + sG := by simpa [cG, sG, sub_eq_add_neg] using hxcs_nn
  have hdsum_nn' : 0 ≤ 3 * xHi * cG + (1 - xHi ^ 2) * sG := by
    have : 3 * xHi * cG + (1 - xHi ^ 2) * sG = 3 * xHi * cosHiPoly (-gHi) - (1 - xHi ^ 2) * sinLoPoly (-gHi) := by
      dsimp only [cG, sG]; ring
    linarith
  have hnum_pos' : 0 < (1 - xHi ^ 2) * (1 - 1.5936 * (xHi * cG + sG)) := by
    simpa [cG, sG, sub_eq_add_neg] using hnum_pos
  have hden_neg' : 1 + 2 * xLo ^ 2 - 1.5936 * (3 * xHi * cG + (1 - xHi ^ 2) * sG) < 0 := by
    have : 1 + 2 * xLo ^ 2 - 1.5936 * (3 * xHi * cG + (1 - xHi ^ 2) * sG) =
           1 + 2 * xLo ^ 2 - 1.5936 * (3 * xHi * cosHiPoly (-gHi) - (1 - xHi ^ 2) * sinLoPoly (-gHi)) := by
      dsimp only [cG, sG]; ring
    linarith
  have hxp' : xpHi * (1 + 2 * xLo ^ 2 - 1.5936 * (3 * xHi * cG + (1 - xHi ^ 2) * sG)) ≤
              (1 - xHi ^ 2) * (1 - 1.5936 * (xHi * cG + sG)) := by
    have h1 : 1 + 2 * xLo ^ 2 - 1.5936 * (3 * xHi * cG + (1 - xHi ^ 2) * sG) =
              1 + 2 * xLo ^ 2 - 1.5936 * (3 * xHi * cosHiPoly (-gHi) - (1 - xHi ^ 2) * sinLoPoly (-gHi)) := by
      dsimp only [cG, sG]; ring
    have h2 : (1 - xHi ^ 2) * (1 - 1.5936 * (xHi * cG + sG)) =
              (1 - xHi ^ 2) * (1 - 1.5936 * (xHi * cosHiPoly (-gHi) - sinLoPoly (-gHi))) := by
      dsimp only [cG, sG]; ring
    rw [h1, h2]; exact hxp
  have hxcs_le : x * Real.cos g + Real.sin g ≤ xHi * cG + sG := by
    have h1 : x * Real.cos g ≤ xHi * cG :=
      mul_le_mul hx_hi hcos_le hcos_pos.le (by linarith)
    linarith
  have hfac_pos : 0 < 1 - 1.5936 * (xHi * cG + sG) :=
    pos_of_mul_pos_right hnum_pos' h1x_pos.le
  have hfac_ge : 1 - 1.5936 * (xHi * cG + sG) ≤ 1 - U * (x * Real.cos g + Real.sin g) := by
    have h1 : U * (x * Real.cos g + Real.sin g) ≤ 1.5936 * (xHi * cG + sG) := by
      rcases le_total 0 (x * Real.cos g + Real.sin g) with hnn | hnp
      · exact mul_le_mul hU.2 hxcs_le hnn (by norm_num)
      · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith [hU.1]) hnp).trans
          (mul_nonneg (by norm_num) hxcs_nn')
    linarith
  have hnum_ge : (1 - xHi ^ 2) * (1 - 1.5936 * (xHi * cG + sG)) ≤ DT.odeNum U g x := by
    unfold DT.odeNum
    exact mul_le_mul h1x_le hfac_ge hfac_pos.le (by linarith)
  have hden_ge : 1 + 2 * xLo ^ 2 - 1.5936 * (3 * xHi * cG + (1 - xHi ^ 2) * sG) ≤ DT.odeDen U g x := by
    unfold DT.odeDen
    have hterm1 : 3 * x * Real.cos g ≤ 3 * xHi * cG :=
      mul_le_mul (by linarith) hcos_le hcos_pos.le (by linarith)
    have hsG_np : Real.sin g ≤ 0 :=
      (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)).le
    have hterm2 : (1 - x ^ 2) * Real.sin g ≤ (1 - xHi ^ 2) * sG := by
      have h2a : (1 - x ^ 2) * Real.sin g ≤ (1 - xHi ^ 2) * Real.sin g :=
        mul_le_mul_of_nonpos_right h1x_le hsG_np
      have h2b : (1 - xHi ^ 2) * Real.sin g ≤ (1 - xHi ^ 2) * sG :=
        mul_le_mul_of_nonneg_left hsin_le h1x_pos.le
      exact h2a.trans h2b
    have hsum_le : 3 * x * Real.cos g + (1 - x ^ 2) * Real.sin g ≤ 3 * xHi * cG + (1 - xHi ^ 2) * sG :=
      add_le_add hterm1 hterm2
    have hsq : xLo ^ 2 ≤ x ^ 2 := by nlinarith
    have hU_mul : U * (3 * x * Real.cos g + (1 - x ^ 2) * Real.sin g) ≤
                  1.5936 * (3 * xHi * cG + (1 - xHi ^ 2) * sG) := by
      rcases le_total 0 (3 * x * Real.cos g + (1 - x ^ 2) * Real.sin g) with hnn | hnp
      · exact mul_le_mul hU.2 hsum_le hnn (by norm_num)
      · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith [hU.1]) hnp).trans
          (mul_nonneg (by norm_num) hdsum_nn')
    linarith
  have hstep1 : DT.odeR U g x ≤
      ((1 - xHi ^ 2) * (1 - 1.5936 * (xHi * cG + sG))) /
      (1 + 2 * xLo ^ 2 - 1.5936 * (3 * xHi * cG + (1 - xHi ^ 2) * sG)) := by
    unfold DT.odeR
    have hneg_den : 0 < -DT.odeDen U g x := neg_pos.mpr hden_ub
    have hneg_min : 0 < -(1 + 2 * xLo ^ 2 - 1.5936 * (3 * xHi * cG + (1 - xHi ^ 2) * sG)) :=
      neg_pos.mpr hden_neg'
    have hrew1 : DT.odeNum U g x / DT.odeDen U g x = -(DT.odeNum U g x / (-DT.odeDen U g x)) := by
      rw [div_neg, neg_neg]
    have hrew2 : ((1 - xHi ^ 2) * (1 - 1.5936 * (xHi * cG + sG))) /
        (1 + 2 * xLo ^ 2 - 1.5936 * (3 * xHi * cG + (1 - xHi ^ 2) * sG)) =
      -(((1 - xHi ^ 2) * (1 - 1.5936 * (xHi * cG + sG))) /
        (-(1 + 2 * xLo ^ 2 - 1.5936 * (3 * xHi * cG + (1 - xHi ^ 2) * sG)))) := by
      rw [div_neg, neg_neg]
    rw [hrew1, hrew2, neg_le_neg_iff, div_le_div_iff₀ hneg_min hneg_den]
    exact mul_le_mul hnum_ge (neg_le_neg hden_ge) hneg_den.le (hnum_pos'.le.trans hnum_ge)
  have hstep2 :
      ((1 - xHi ^ 2) * (1 - 1.5936 * (xHi * cG + sG))) /
      (1 + 2 * xLo ^ 2 - 1.5936 * (3 * xHi * cG + (1 - xHi ^ 2) * sG)) ≤ xpHi := by
    rw [div_le_iff_of_neg hden_neg']
    exact hxp'
  exact hstep1.trans hstep2

/-- 上轨坐标由门中点 `(Mx, My)` 与半门长 `rho` 精确重构。 -/
theorem rail1_eq_M_rho {p : Plan} {z : ℝ} (hz : z ∈ times p.X) :
    p.s.rail 1 z 0 = Mx p z - rho p z * Real.sin z ∧
    p.s.rail 1 z 1 = My p z + rho p z * Real.cos z := by
  have hm := times_subset_strip p hz
  have hgate := p.s.rail_top_sub_bot hm
  have h0 : p.s.rail 1 z 0 - p.s.rail (-1) z 0 = -(2 * rho p z * Real.sin z) := by
    have := congrArg (fun q : P => q 0) hgate
    simp only [rho, normalVec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vec2] at this ⊢
    simp only [↓reduceIte] at this
    linarith
  have h1 : p.s.rail 1 z 1 - p.s.rail (-1) z 1 = 2 * rho p z * Real.cos z := by
    have := congrArg (fun q : P => q 1) hgate
    simp only [rho, normalVec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vec2] at this ⊢
    simp only [one_ne_zero, ↓reduceIte] at this
    linarith
  unfold Mx My
  constructor <;> linarith

/-- 由 `Frames21.Frame` 导出的上轨点坐标 `Iv` 包围。 -/
def rail1Iv (f : Frame) (x : Iv) : Iv × Iv :=
  (f.a.sub (f.r.mul (Iv.sinMacNeg x)), f.b.add (f.r.mul (Iv.cosMac x)))

/-- `rail1Iv` 的实数 soundness。 -/
theorem mem_rail1Iv {p : Plan} {z : ℝ} {x : Iv} {f : Frame}
    (hz : z ∈ times p.X) (hx : x.mem z) (hf : f.Holds p z) :
    (rail1Iv f x).1.mem (p.s.rail 1 z 0) ∧ (rail1Iv f x).2.mem (p.s.rail 1 z 1) := by
  have hnp : z ≤ 0 := by linarith [hz.2]
  obtain ⟨e0, e1⟩ := rail1_eq_M_rho hz
  rw [e0, e1]
  exact ⟨Iv.mem_sub hf.2.2.1 (Iv.mem_mul hf.1 (Iv.mem_sinMacNeg hnp hx)),
         Iv.mem_add hf.2.2.2 (Iv.mem_mul hf.1 (Iv.mem_cosMac hx))⟩

/-! ## 3. 21 段纯内核验证证书（对齐 `Anchored19.segs` 与 `Frames21.cards`） -/

/-- 单个验证段证书，整数坐标以 `S = 10^20` 缩放以直接对接 `Iv.ofIntScaled`。 -/
structure CertSeg where
  idx : ℕ
  aZ : ℤ
  bZ : ℤ
  xLoZ : ℤ
  xHiZ : ℤ
  xpHi : ℝ
  αLo : ℝ
  αHi : ℝ
  pxLoZ : ℤ
  pxHiZ : ℤ
  pyLoZ : ℤ
  pyHiZ : ℤ

def CertSeg.a (c : CertSeg) : ℝ := (c.aZ : ℝ) / SR
def CertSeg.b (c : CertSeg) : ℝ := (c.bZ : ℝ) / SR
def CertSeg.xLo (c : CertSeg) : ℝ := (c.xLoZ : ℝ) / SR
def CertSeg.xHi (c : CertSeg) : ℝ := (c.xHiZ : ℝ) / SR
def CertSeg.pxLo (c : CertSeg) : ℝ := (c.pxLoZ : ℝ) / SR
def CertSeg.pxHi (c : CertSeg) : ℝ := (c.pxHiZ : ℝ) / SR
def CertSeg.pyLo (c : CertSeg) : ℝ := (c.pyLoZ : ℝ) / SR
def CertSeg.pyHi (c : CertSeg) : ℝ := (c.pyHiZ : ℝ) / SR

/-- 转为 `UpperRailComplete.UpperRailGuardSeg`。 -/
def CertSeg.toGuardSeg (c : CertSeg) : UpperRailGuardSeg :=
  ⟨⟨c.a, c.b, c.xLo, c.xHi, c.xpHi, 6886952378 / 10000000000, c.αLo, c.αHi⟩,
   c.pxLo, c.pxHi, c.pyLo, c.pyHi⟩

/-- 纯整数内核判据：检查 `c` 在 `Anchored19.segs[c.idx]` 与 `Frames21.frame c.idx` 下的区间包含性。 -/
def checkCertIv (c : CertSeg) : Bool :=
  let sc := readSeg c.idx
  let ua := (Iv.ofIntScaled c.aZ).sub (Iv.ofIntScaled sc.m)
  let ub := (Iv.ofIntScaled c.bZ).sub (Iv.ofIntScaled sc.m)
  let ra := rail1Iv (frame c.idx (Iv.ofIntScaled c.aZ)) (Iv.ofIntScaled c.aZ)
  let rb := rail1Iv (frame c.idx (Iv.ofIntScaled c.bZ)) (Iv.ofIntScaled c.bZ)
  decide (c.idx < 16) &&
  decide (c.aZ < c.bZ) &&
  decide (-XLoZ ≤ c.aZ) &&
  decide (c.bZ ≤ -28300000000000000000) &&
  decide (sc.m - segWZ ≤ c.aZ) &&
  decide (c.bZ ≤ sc.m + segWZ) &&
  decide (c.xLoZ ≤ (evalZIv sc.pLo ub).lo) &&
  decide ((evalZIv sc.pHi ua).hi ≤ c.xHiZ) &&
  decide (c.pxLoZ ≤ ra.1.lo) &&
  decide (rb.1.hi ≤ c.pxHiZ) &&
  decide (c.pyLoZ ≤ rb.2.lo) &&
  decide (ra.2.hi ≤ c.pyHiZ) &&
  decide (|c.aZ - sc.m| ≤ segWZ) &&
  decide (|c.bZ - sc.m| ≤ segWZ)

/-- 首段（`c.idx = 0`，左端点 `-p.X` 落于 `XIv` 内）的纯整数内核判据。 -/
def checkCertIvFirst (c : CertSeg) : Bool :=
  let sc := readSeg c.idx
  let ua := (Iv.neg XIv).sub (Iv.ofIntScaled sc.m)
  let ub := (Iv.ofIntScaled c.bZ).sub (Iv.ofIntScaled sc.m)
  let r0 := rail1Iv (frame c.idx (Iv.neg XIv)) (Iv.neg XIv)
  let rb := rail1Iv (frame c.idx (Iv.ofIntScaled c.bZ)) (Iv.ofIntScaled c.bZ)
  decide (c.idx = 0) &&
  decide (c.aZ ≤ -XHiZ) &&
  decide (-XLoZ < c.bZ) &&
  decide (c.bZ ≤ -28300000000000000000) &&
  decide (c.bZ ≤ sc.m + segWZ) &&
  decide (c.xLoZ ≤ (evalZIv sc.pLo ub).lo) &&
  decide ((evalZIv sc.pHi ua).hi ≤ c.xHiZ) &&
  decide (c.pxLoZ ≤ r0.1.lo) &&
  decide (rb.1.hi ≤ c.pxHiZ) &&
  decide (c.pyLoZ ≤ rb.2.lo) &&
  decide (r0.2.hi ≤ c.pyHiZ) &&
  decide (|c.bZ - sc.m| ≤ segWZ)

/-- 21 段无缝覆盖 `[-0.7390851333, -0.2839076240]` 的真实条带证书。 -/
def certSegs21 : List CertSeg := [
  ⟨0, -73908513330000000000, -71059000000000000000, 8550*10000000000000000, 8769*10000000000000000, -4754/10000, 1025/1000, 1070/1000, 9956*10000000000000000, 10035*10000000000000000, 696*10000000000000000, 926*10000000000000000⟩,
  ⟨1, -71059000000000000000, -68208000000000000000, 8335*10000000000000000, 8551*10000000000000000, -4944/10000, 985/1000, 1026/1000, 10032*10000000000000000, 10097*10000000000000000, 500*10000000000000000, 699*10000000000000000⟩,
  ⟨2, -68208000000000000000, -65357000000000000000, 8123*10000000000000000, 8336*10000000000000000, -5078/10000, 947/1000, 986/1000, 10094*10000000000000000, 10150*10000000000000000, 329*10000000000000000, 503*10000000000000000⟩,
  ⟨3, -65357000000000000000, -62506000000000000000, 7914*10000000000000000, 8124*10000000000000000, -5170/10000, 912/1000, 949/1000, 10147*10000000000000000, 10195*10000000000000000, 178*10000000000000000, 332*10000000000000000⟩,
  ⟨4, -62506000000000000000, -59655000000000000000, 7708*10000000000000000, 7915*10000000000000000, -5231/10000, 879/1000, 914/1000, 10192*10000000000000000, 10234*10000000000000000, 45*10000000000000000, 181*10000000000000000⟩,
  ⟨5, -59655000000000000000, -56804000000000000000, 7505*10000000000000000, 7709*10000000000000000, -5269/10000, 848/1000, 881/1000, 10231*10000000000000000, 10269*10000000000000000, -74*10000000000000000, 48*10000000000000000⟩,
  ⟨6, -56804000000000000000, -53953000000000000000, 7305*10000000000000000, 7506*10000000000000000, -5287/10000, 818/1000, 850/1000, 10266*10000000000000000, 10299*10000000000000000, -180*10000000000000000, -71*10000000000000000⟩,
  ⟨7, -53953000000000000000, -51102000000000000000, 7107*10000000000000000, 7306*10000000000000000, -5289/10000, 790/1000, 820/1000, 10296*10000000000000000, 10327*10000000000000000, -275*10000000000000000, -177*10000000000000000⟩,
  ⟨8, -51102000000000000000, -48251000000000000000, 6911*10000000000000000, 7108*10000000000000000, -5282/10000, 762/1000, 791/1000, 10324*10000000000000000, 10351*10000000000000000, -361*10000000000000000, -272*10000000000000000⟩,
  ⟨9, -48251000000000000000, -45400000000000000000, 6718*10000000000000000, 6912*10000000000000000, -5272/10000, 736/1000, 764/1000, 10348*10000000000000000, 10373*10000000000000000, -437*10000000000000000, -358*10000000000000000⟩,
  ⟨10, -45400000000000000000, -42549000000000000000, 6527*10000000000000000, 6719*10000000000000000, -5250/10000, 711/1000, 737/1000, 10370*10000000000000000, 10393*10000000000000000, -506*10000000000000000, -434*10000000000000000⟩,
  ⟨11, -42549000000000000000, -39698000000000000000, 6339*10000000000000000, 6528*10000000000000000, -5226/10000, 686/1000, 712/1000, 10390*10000000000000000, 10412*10000000000000000, -568*10000000000000000, -503*10000000000000000⟩,
  ⟨12, -39698000000000000000, -36847000000000000000, 6152*10000000000000000, 6340*10000000000000000, -5190/10000, 662/1000, 687/1000, 10409*10000000000000000, 10429*10000000000000000, -624*10000000000000000, -565*10000000000000000⟩,
  ⟨13, -36847000000000000000, -35421500000000000000, 6060*10000000000000000, 6153*10000000000000000, -5775/10000, 650/1000, 663/1000, 10426*10000000000000000, 10437*10000000000000000, -650*10000000000000000, -621*10000000000000000⟩,
  ⟨13, -35421500000000000000, -33996000000000000000, 5968*10000000000000000, 6061*10000000000000000, -5746/10000, 639/1000, 652/1000, 10434*10000000000000000, 10444*10000000000000000, -675*10000000000000000, -647*10000000000000000⟩,
  ⟨14, -33996000000000000000, -32570500000000000000, 5876*10000000000000000, 5969*10000000000000000, -5720/10000, 627/1000, 640/1000, 10441*10000000000000000, 10451*10000000000000000, -698*10000000000000000, -672*10000000000000000⟩,
  ⟨14, -32570500000000000000, -31145000000000000000, 5785*10000000000000000, 5877*10000000000000000, -5698/10000, 616/1000, 629/1000, 10448*10000000000000000, 10458*10000000000000000, -720*10000000000000000, -695*10000000000000000⟩,
  ⟨15, -31145000000000000000, -30456440600000000000, 5742*10000000000000000, 5786*10000000000000000, -6014/10000, 611/1000, 618/1000, 10455*10000000000000000, 10462*10000000000000000, -731*10000000000000000, -717*10000000000000000⟩,
  ⟨15, -30456440600000000000, -29767881200000000000, 5698*10000000000000000, 5743*10000000000000000, -5994/10000, 606/1000, 612/1000, 10459*10000000000000000, 10465*10000000000000000, -741*10000000000000000, -728*10000000000000000⟩,
  ⟨15, -29767881200000000000, -29079321800000000000, 5655*10000000000000000, 5699*10000000000000000, -5983/10000, 600/1000, 607/1000, 10462*10000000000000000, 10468*10000000000000000, -750*10000000000000000, -738*10000000000000000⟩,
  ⟨15, -29079321800000000000, -28390762400000000000, 5611*10000000000000000, 5656*10000000000000000, -5964/10000, 595/1000, 602/1000, 10465*10000000000000000, 10471*10000000000000000, -760*10000000000000000, -747*10000000000000000⟩
]

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

lemma check_iv_0 : checkCertIvFirst (certSegs21[0]'(by decide)) = true := by rfl
lemma check_iv_1 : checkCertIv (certSegs21[1]'(by decide)) = true := by rfl
lemma check_iv_2 : checkCertIv (certSegs21[2]'(by decide)) = true := by rfl
lemma check_iv_3 : checkCertIv (certSegs21[3]'(by decide)) = true := by rfl
lemma check_iv_4 : checkCertIv (certSegs21[4]'(by decide)) = true := by rfl
lemma check_iv_5 : checkCertIv (certSegs21[5]'(by decide)) = true := by rfl
lemma check_iv_6 : checkCertIv (certSegs21[6]'(by decide)) = true := by rfl
lemma check_iv_7 : checkCertIv (certSegs21[7]'(by decide)) = true := by rfl
lemma check_iv_8 : checkCertIv (certSegs21[8]'(by decide)) = true := by rfl
lemma check_iv_9 : checkCertIv (certSegs21[9]'(by decide)) = true := by rfl
lemma check_iv_10 : checkCertIv (certSegs21[10]'(by decide)) = true := by rfl
lemma check_iv_11 : checkCertIv (certSegs21[11]'(by decide)) = true := by rfl
lemma check_iv_12 : checkCertIv (certSegs21[12]'(by decide)) = true := by rfl
lemma check_iv_13 : checkCertIv (certSegs21[13]'(by decide)) = true := by rfl
lemma check_iv_14 : checkCertIv (certSegs21[14]'(by decide)) = true := by rfl
lemma check_iv_15 : checkCertIv (certSegs21[15]'(by decide)) = true := by rfl
lemma check_iv_16 : checkCertIv (certSegs21[16]'(by decide)) = true := by rfl
lemma check_iv_17 : checkCertIv (certSegs21[17]'(by decide)) = true := by rfl
lemma check_iv_18 : checkCertIv (certSegs21[18]'(by decide)) = true := by rfl
lemma check_iv_19 : checkCertIv (certSegs21[19]'(by decide)) = true := by rfl
lemma check_iv_20 : checkCertIv (certSegs21[20]'(by decide)) = true := by rfl

/-- 内核纯代数检查：单个 `CertSeg` 的 `odeR` 上界条件。 -/
def CertSeg.OdeOK (c : CertSeg) : Prop :=
  -0.75 ≤ c.a ∧ c.b ≤ -0.28 ∧ 0.55 ≤ c.xLo ∧ c.xHi ≤ 0.89 ∧
  0 ≤ c.xHi * cosHiPoly (-c.b) - sinLoPoly (-c.b) ∧
  0 ≤ 3 * c.xHi * cosHiPoly (-c.b) - (1 - c.xHi ^ 2) * sinLoPoly (-c.b) ∧
  0 < (1 - c.xHi ^ 2) * (1 - 1.5936 * (c.xHi * cosHiPoly (-c.b) - sinLoPoly (-c.b))) ∧
  1 + 2 * c.xLo ^ 2 - 1.5936 * (3 * c.xHi * cosHiPoly (-c.b) - (1 - c.xHi ^ 2) * sinLoPoly (-c.b)) < 0 ∧
  c.xpHi * (1 + 2 * c.xLo ^ 2 - 1.5936 * (3 * c.xHi * cosHiPoly (-c.b) - (1 - c.xHi ^ 2) * sinLoPoly (-c.b))) ≤
    (1 - c.xHi ^ 2) * (1 - 1.5936 * (c.xHi * cosHiPoly (-c.b) - sinLoPoly (-c.b)))

lemma certSegs21_odeOK : ∀ c ∈ certSegs21, c.OdeOK := by
  intro c hmem
  simp only [certSegs21, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold CertSeg.OdeOK CertSeg.a CertSeg.b CertSeg.xLo CertSeg.xHi cosHiPoly sinLoPoly SR S; norm_num)

lemma certSegs21_guardSegs_valid_T3 :
    ∀ gseg ∈ certSegs21.map CertSeg.toGuardSeg,
      gseg.Valid (249 / 1000) (360 / 1000)
        (113157 / 100000) (2829 / 2500) (-629 / 100000) (-627 / 100000) := by
  intro gseg hmem
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hmem
  simp only [certSegs21, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold CertSeg.toGuardSeg UpperRailGuardSeg.Valid UpperRailSeg.Valid
      CertSeg.a CertSeg.b CertSeg.xLo CertSeg.xHi CertSeg.pxLo CertSeg.pxHi CertSeg.pyLo CertSeg.pyHi
      cosLoPoly cosHiPoly sinLoPoly sinHiPoly SR S; norm_num)

def certSegs10Short : List CertSeg := certSegs21.drop 11

lemma certSegs10Short_guardSegs_valid_D04 :
    ∀ gseg ∈ certSegs10Short.map CertSeg.toGuardSeg,
      gseg.Valid (249 / 1000) (360 / 1000)
        (26407 / 25000) (105633 / 100000) (-393 / 6250) (-1257 / 20000) := by
  intro gseg hmem
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hmem
  simp only [certSegs10Short, certSegs21, List.drop, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold CertSeg.toGuardSeg UpperRailGuardSeg.Valid UpperRailSeg.Valid
      CertSeg.a CertSeg.b CertSeg.xLo CertSeg.xHi CertSeg.pxLo CertSeg.pxHi CertSeg.pyLo CertSeg.pyHi
      cosLoPoly cosHiPoly sinLoPoly sinHiPoly SR S; norm_num)

lemma certSegs21_chain :
    SegChain ((certSegs21.map CertSeg.toGuardSeg).map UpperRailGuardSeg.base)
      (-73908513330000000000 / SR) (-28390762400000000000 / SR) := by
  simp only [certSegs21, List.map, SegChain, CertSeg.toGuardSeg, CertSeg.a, CertSeg.b, SR, S]
  norm_num

lemma certSegs10Short_chain :
    SegChain ((certSegs10Short.map CertSeg.toGuardSeg).map UpperRailGuardSeg.base)
      (-42549000000000000000 / SR) (-28390762400000000000 / SR) := by
  simp only [certSegs10Short, certSegs21, List.drop, List.map, SegChain, CertSeg.toGuardSeg, CertSeg.a, CertSeg.b, SR, S]
  norm_num

private lemma window_of_seg_bounds {idx : ℕ} {z : ℝ}
    (_hi : idx < 16)
    (hl : (((readSeg idx).m - segWZ : ℤ) : ℝ) / SR ≤ z)
    (hr : z ≤ (((readSeg idx).m + segWZ : ℤ) : ℝ) / SR) :
    DT.Radial21.Window idx z := by
  rw [DT.Radial21.Window, ctr, mid, w_eq, abs_le]
  have h1 : ((readSeg idx).m : ℝ) / SR - (segWZ : ℝ) / SR ≤ z := by
    push_cast [sub_div] at hl; exact hl
  have h2 : z ≤ ((readSeg idx).m : ℝ) / SR + (segWZ : ℝ) / SR := by
    push_cast [add_div] at hr; exact hr
  have hw : (segWZ : ℝ) / SR = 0.014255 := by norm_num [segWZ, SR, S]
  rw [hw] at h1 h2
  constructor <;> linarith

private lemma readSeg_some {i : ℕ} (hi : i < 16) : segs[i]? = some (readSeg i) := by
  have hlt : i < segs.length := by rw [DT.Lean21A.segs_length_eq]; exact hi
  have h := List.getElem?_eq_getElem hlt
  simp [readSeg, h]

/-- 将 `checkCertIv` 的布尔结论转化为任意 `p : Plan` 与段内点 `g ∈ [a, b] ∩ [-p.X, p.G]` 的完整局部盒。 -/
private theorem point_box_of_checkCertIv (p : Plan) {c : CertSeg}
    (hchk : checkCertIv c = true) (hode : c.OdeOK)
    {g : ℝ} (hg : g ∈ Icc (-p.X) p.G) (hgab : g ∈ Icc c.a c.b) :
    c.xLo ≤ p.s.x g ∧ p.s.x g ≤ c.xHi ∧ p.s.x' g ≤ c.xpHi ∧
    (6886952378 / 10000000000 : ℝ) ≤ p.s.r g ∧
    p.s.rail 1 g 0 ∈ Icc c.pxLo c.pxHi ∧ p.s.rail 1 g 1 ∈ Icc c.pyLo c.pyHi := by
  simp only [checkCertIv, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hi, hlt⟩, ha_X⟩, hb_end⟩, hlo_seg⟩, hhi_seg⟩, hxl_i⟩, hxh_i⟩, hpxl_i⟩, hpxh_i⟩, hpyl_i⟩, hpyh_i⟩, _⟩, _⟩ := hchk
  set sc := readSeg c.idx
  have hsc : segs[c.idx]? = some sc := readSeg_some hi
  have hca_le_b : c.a ≤ c.b := by
    unfold CertSeg.a CertSeg.b
    exact div_le_div_of_nonneg_right (by exact_mod_cast hlt.le) SR_pos.le
  have hca_lo_seg : ((sc.m - segWZ : ℤ) : ℝ) / SR ≤ c.a :=
    div_le_div_of_nonneg_right (by exact_mod_cast hlo_seg) SR_pos.le
  have hcb_hi_seg : c.b ≤ ((sc.m + segWZ : ℤ) : ℝ) / SR :=
    div_le_div_of_nonneg_right (by exact_mod_cast hhi_seg) SR_pos.le
  have hXt := DT.Anchored19.dottie_X_tight p.ideal.sel.a.hx p.ideal.sel.a.eq
  have hca_ge_X : -p.X ≤ c.a := by
    have h1 : ((-XLoZ : ℤ) : ℝ) / SR ≤ c.a := div_le_div_of_nonneg_right (by exact_mod_cast ha_X) SR_pos.le
    have hXlo : (XLoZ : ℝ) / SR ≤ p.X := hXt.1
    rw [Int.cast_neg, neg_div] at h1; linarith
  have hcb_le_end : c.b ≤ -0.283 := by
    have h1 : c.b ≤ ((-28300000000000000000 : ℤ) : ℝ) / SR := div_le_div_of_nonneg_right (by exact_mod_cast hb_end) SR_pos.le
    exact h1.trans (by norm_num [SR, S])
  have hca_mem_times : c.a ∈ times p.X := ⟨hca_ge_X, hca_le_b.trans hcb_le_end⟩
  have hcb_mem_times : c.b ∈ times p.X := ⟨hca_ge_X.trans hca_le_b, hcb_le_end⟩
  have hg_times : g ∈ times p.X := first_subset_times p hg
  have ha_x := DT.Lean21A.ideal_seg_x_bounds p.ideal c.idx hi sc hsc hca_lo_seg (hca_le_b.trans hcb_hi_seg) hca_mem_times.1 hca_mem_times.2
  have hb_x := DT.Lean21A.ideal_seg_x_bounds p.ideal c.idx hi sc hsc (hca_lo_seg.trans hca_le_b) hcb_hi_seg hcb_mem_times.1 hcb_mem_times.2
  have hua : ((Iv.ofIntScaled c.aZ).sub (Iv.ofIntScaled sc.m)).mem (c.a - (sc.m : ℝ) / SR) :=
    Iv.mem_sub (Iv.mem_ofIntScaled c.aZ) (Iv.mem_ofIntScaled sc.m)
  have hub : ((Iv.ofIntScaled c.bZ).sub (Iv.ofIntScaled sc.m)).mem (c.b - (sc.m : ℝ) / SR) :=
    Iv.mem_sub (Iv.mem_ofIntScaled c.bZ) (Iv.mem_ofIntScaled sc.m)
  have hx_lo_b : c.xLo ≤ p.s.x c.b := by
    have h1 := (mem_evalZIv sc.pLo _ hub).1
    have h2 : c.xLo ≤ ((evalZIv sc.pLo ((Iv.ofIntScaled c.bZ).sub (Iv.ofIntScaled sc.m))).lo : ℝ) / SR :=
      div_le_div_of_nonneg_right (by exact_mod_cast hxl_i) SR_pos.le
    exact h2.trans (h1.trans hb_x.2.1)
  have hx_hi_a : p.s.x c.a ≤ c.xHi := by
    have h1 := (mem_evalZIv sc.pHi _ hua).2
    have h2 : ((evalZIv sc.pHi ((Iv.ofIntScaled c.aZ).sub (Iv.ofIntScaled sc.m))).hi : ℝ) / SR ≤ c.xHi :=
      div_le_div_of_nonneg_right (by exact_mod_cast hxh_i) SR_pos.le
    exact ha_x.2.2.trans (h1.trans h2)
  have hx_anti := plan_x_antitone_times p
  have hx_lo : c.xLo ≤ p.s.x g := hx_lo_b.trans (hx_anti hg_times hcb_mem_times hgab.2)
  have hx_hi : p.s.x g ≤ c.xHi := (hx_anti hca_mem_times hg_times hgab.1).trans hx_hi_a
  have hden_ub : DT.odeDen p.U g (p.s.x g) < 0 := by
    have hd := DT.odeDen_le_neg_on_admissibleTube (DT.Transfer19.UIv_subset_tube p.pars.hU_iv)
      (in_tube_time p.pars.hX_ioo p.pars.hcosX hg_times) (p.ideal.sel.a.tube hg_times)
    linarith
  have hxp_le : p.s.x' g ≤ c.xpHi := by
    rw [p.ideal.ode g (times_subset_strip p hg_times)]
    rcases hode with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact odeR_le_of_box p.pars.hU_wide (by linarith [hgab.1]) hgab.2 h2
      hx_lo hx_hi h3 h4 hden_ub h5 h6 h7 h8 h9
  have hr_ge : (6886952378 / 10000000000 : ℝ) ≤ p.s.r g := by
    have := plan_r_ge_on_first p hg; linarith
  have hwa : DT.Radial21.Window c.idx c.a := window_of_seg_bounds hi hca_lo_seg (hca_le_b.trans hcb_hi_seg)
  have hwb : DT.Radial21.Window c.idx c.b := window_of_seg_bounds hi (hca_lo_seg.trans hca_le_b) hcb_hi_seg
  have hfa := frame_ok hi hca_mem_times hwa (Iv.mem_ofIntScaled c.aZ)
  have hfb := frame_ok hi hcb_mem_times hwb (Iv.mem_ofIntScaled c.bZ)
  have hra := mem_rail1Iv hca_mem_times (Iv.mem_ofIntScaled c.aZ) hfa
  have hrb := mem_rail1Iv hcb_mem_times (Iv.mem_ofIntScaled c.bZ) hfb
  have hxm := (plan_upper_x_strictMono_times p).monotoneOn
  have hym := (plan_upper_y_strictAnti_times p).antitoneOn
  have hpx_lo : c.pxLo ≤ p.s.rail 1 g 0 :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hpxl_i) SR_pos.le).trans (hra.1.1.trans (hxm hca_mem_times hg_times hgab.1))
  have hpx_hi : p.s.rail 1 g 0 ≤ c.pxHi :=
    (hxm hg_times hcb_mem_times hgab.2).trans (hrb.1.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hpxh_i) SR_pos.le))
  have hpy_lo : c.pyLo ≤ p.s.rail 1 g 1 :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hpyl_i) SR_pos.le).trans (hrb.2.1.trans (hym hg_times hcb_mem_times hgab.2))
  have hpy_hi : p.s.rail 1 g 1 ≤ c.pyHi :=
    (hym hca_mem_times hg_times hgab.1).trans (hra.2.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hpyh_i) SR_pos.le))
  exact ⟨hx_lo, hx_hi, hxp_le, hr_ge, ⟨hpx_lo, hpx_hi⟩, ⟨hpy_lo, hpy_hi⟩⟩

/-- 首段（`c = certSegs21[0]`，左端点为 `-p.X`）的完整局部盒。 -/
private theorem point_box_of_checkCertIvFirst (p : Plan) {c : CertSeg}
    (hchk : checkCertIvFirst c = true) (hode : c.OdeOK)
    {g : ℝ} (hg : g ∈ Icc (-p.X) p.G) (hgab : g ∈ Icc c.a c.b) :
    c.xLo ≤ p.s.x g ∧ p.s.x g ≤ c.xHi ∧ p.s.x' g ≤ c.xpHi ∧
    (6886952378 / 10000000000 : ℝ) ≤ p.s.r g ∧
    p.s.rail 1 g 0 ∈ Icc c.pxLo c.pxHi ∧ p.s.rail 1 g 1 ∈ Icc c.pyLo c.pyHi := by
  simp only [checkCertIvFirst, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hidx, ha_le⟩, hb_gt⟩, hb_end⟩, hhi_seg⟩, hxl_i⟩, hxh_i⟩, hpxl_i⟩, hpxh_i⟩, hpyl_i⟩, hpyh_i⟩, _⟩ := hchk
  have hci : c.idx < 16 := by omega
  have hXt := DT.Anchored19.dottie_X_tight p.ideal.sel.a.hx p.ideal.sel.a.eq
  have hnegX_iv : (Iv.neg XIv).mem (-p.X) := Iv.mem_neg hXt
  have hXlo : (XLoZ : ℝ) / SR ≤ p.X := hXt.1
  have hXhi : p.X ≤ (XHiZ : ℝ) / SR := hXt.2
  have hnegX_lt_b : -p.X ≤ c.b := by
    have : ((-XLoZ : ℤ) : ℝ) / SR < c.b := div_lt_div_of_pos_right (by exact_mod_cast hb_gt) SR_pos
    rw [Int.cast_neg, neg_div] at this; linarith
  have hcb_le_end : c.b ≤ -0.283 := by
    have h1 : c.b ≤ ((-28300000000000000000 : ℤ) : ℝ) / SR := div_le_div_of_nonneg_right (by exact_mod_cast hb_end) SR_pos.le
    exact h1.trans (by norm_num [SR, S])
  set sc := readSeg c.idx
  have hsc : segs[c.idx]? = some sc := readSeg_some hci
  have hnegX_lo_seg : ((sc.m - segWZ : ℤ) : ℝ) / SR ≤ -p.X := by
    have h0 : (readSeg 0).m - segWZ ≤ -XHiZ := by decide
    have h1 : (((readSeg 0).m - segWZ : ℤ) : ℝ) / SR ≤ ((-XHiZ : ℤ) : ℝ) / SR :=
      div_le_div_of_nonneg_right (by exact_mod_cast h0) SR_pos.le
    rw [Int.cast_neg, neg_div] at h1
    have hsc0 : sc = readSeg 0 := by simp [sc, hidx]
    rw [hsc0]; linarith
  have hcb_hi_seg : c.b ≤ ((sc.m + segWZ : ℤ) : ℝ) / SR :=
    div_le_div_of_nonneg_right (by exact_mod_cast hhi_seg) SR_pos.le
  have hnegX_times : -p.X ∈ times p.X := entry p
  have hcb_times : c.b ∈ times p.X := ⟨hnegX_lt_b, hcb_le_end⟩
  have hg_times : g ∈ times p.X := first_subset_times p hg
  have ha_x := DT.Lean21A.ideal_seg_x_bounds p.ideal c.idx hci sc hsc
    hnegX_lo_seg (hnegX_lt_b.trans hcb_hi_seg) le_rfl hnegX_times.2
  have hb_x := DT.Lean21A.ideal_seg_x_bounds p.ideal c.idx hci sc hsc
    (hnegX_lo_seg.trans hnegX_lt_b) hcb_hi_seg hnegX_lt_b hcb_times.2
  have hua : ((Iv.neg XIv).sub (Iv.ofIntScaled sc.m)).mem (-p.X - (sc.m : ℝ) / SR) :=
    Iv.mem_sub hnegX_iv (Iv.mem_ofIntScaled sc.m)
  have hub : ((Iv.ofIntScaled c.bZ).sub (Iv.ofIntScaled sc.m)).mem (c.b - (sc.m : ℝ) / SR) :=
    Iv.mem_sub (Iv.mem_ofIntScaled c.bZ) (Iv.mem_ofIntScaled sc.m)
  have hx_lo_b : c.xLo ≤ p.s.x c.b :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hxl_i) SR_pos.le).trans ((mem_evalZIv sc.pLo _ hub).1.trans hb_x.2.1)
  have hx_hi_a : p.s.x (-p.X) ≤ c.xHi :=
    ha_x.2.2.trans ((mem_evalZIv sc.pHi _ hua).2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hxh_i) SR_pos.le))
  have hx_anti := plan_x_antitone_times p
  have hx_lo : c.xLo ≤ p.s.x g := hx_lo_b.trans (hx_anti hg_times hcb_times hgab.2)
  have hx_hi : p.s.x g ≤ c.xHi := (hx_anti hnegX_times hg_times hg.1).trans hx_hi_a
  have hden_ub : DT.odeDen p.U g (p.s.x g) < 0 := by
    have hd := DT.odeDen_le_neg_on_admissibleTube (DT.Transfer19.UIv_subset_tube p.pars.hU_iv)
      (in_tube_time p.pars.hX_ioo p.pars.hcosX hg_times) (p.ideal.sel.a.tube hg_times)
    linarith
  have hxp_le : p.s.x' g ≤ c.xpHi := by
    rw [p.ideal.ode g (times_subset_strip p hg_times)]
    rcases hode with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact odeR_le_of_box p.pars.hU_wide (by linarith [hgab.1]) hgab.2 h2
      hx_lo hx_hi h3 h4 hden_ub h5 h6 h7 h8 h9
  have hr_ge : (6886952378 / 10000000000 : ℝ) ≤ p.s.r g := by
    have := plan_r_ge_on_first p hg; linarith
  have hw0 : DT.Radial21.Window c.idx (-p.X) := by rw [hidx]; exact DT.Radial21.window_bounds p
  have hwb : DT.Radial21.Window c.idx c.b := window_of_seg_bounds hci (hnegX_lo_seg.trans hnegX_lt_b) hcb_hi_seg
  have hf0 := frame_ok hci hnegX_times hw0 hnegX_iv
  have hfb := frame_ok hci hcb_times hwb (Iv.mem_ofIntScaled c.bZ)
  have hr0 := mem_rail1Iv hnegX_times hnegX_iv hf0
  have hrb := mem_rail1Iv hcb_times (Iv.mem_ofIntScaled c.bZ) hfb
  have hxm := (plan_upper_x_strictMono_times p).monotoneOn
  have hym := (plan_upper_y_strictAnti_times p).antitoneOn
  have hpx_lo : c.pxLo ≤ p.s.rail 1 g 0 :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hpxl_i) SR_pos.le).trans (hr0.1.1.trans (hxm hnegX_times hg_times hg.1))
  have hpx_hi : p.s.rail 1 g 0 ≤ c.pxHi :=
    (hxm hg_times hcb_times hgab.2).trans (hrb.1.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hpxh_i) SR_pos.le))
  have hpy_lo : c.pyLo ≤ p.s.rail 1 g 1 :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hpyl_i) SR_pos.le).trans (hrb.2.1.trans (hym hg_times hcb_times hgab.2))
  have hpy_hi : p.s.rail 1 g 1 ≤ c.pyHi :=
    (hym hnegX_times hg_times hg.1).trans (hr0.2.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hpyh_i) SR_pos.le))
  exact ⟨hx_lo, hx_hi, hxp_le, hr_ge, ⟨hpx_lo, hpx_hi⟩, ⟨hpy_lo, hpy_hi⟩⟩

lemma checkCertIv_certSegs21_tail :
    ∀ c ∈ certSegs21.tail, checkCertIv c = true := by
  intro c hmem
  simp only [certSegs21, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check_iv_1
  · exact check_iv_2
  · exact check_iv_3
  · exact check_iv_4
  · exact check_iv_5
  · exact check_iv_6
  · exact check_iv_7
  · exact check_iv_8
  · exact check_iv_9
  · exact check_iv_10
  · exact check_iv_11
  · exact check_iv_12
  · exact check_iv_13
  · exact check_iv_14
  · exact check_iv_15
  · exact check_iv_16
  · exact check_iv_17
  · exact check_iv_18
  · exact check_iv_19
  · exact check_iv_20

/-- **无假设覆盖定理（首条带 `[-p.X, p.G]`，21 段完整保护盒）**。 -/
theorem plan_covered_first (p : Plan) :
    (firstStrip p).CoveredByGuardSegs (certSegs21.map CertSeg.toGuardSeg) := by
  intro g hg
  have hg_l : -p.X ≤ g := hg.1
  have hg_r : g ≤ p.G := hg.2
  have hXt := DT.Anchored19.dottie_X_tight p.ideal.sel.a.hx p.ideal.sel.a.eq
  have hg_lo : (-73908513330000000000 : ℝ) / SR ≤ g := by
    have h1 : p.X ≤ (XHiZ : ℝ) / SR := hXt.2
    have h2 : (XHiZ : ℝ) / SR ≤ (73908513330000000000 : ℝ) / SR := by
      have : XHiZ ≤ 73908513330000000000 := by decide
      exact div_le_div_of_nonneg_right (by exact_mod_cast this) SR_pos.le
    have hneg : (-73908513330000000000 : ℝ) / SR = -((73908513330000000000 : ℝ) / SR) := by ring
    linarith
  have hg_hi : g ≤ (-28390762400000000000 : ℝ) / SR := by
    have hr := abs_le.mp (DT.Lean20A.ideal_root_tight p.ideal).1
    have hnum : GGR + DT.Lean20A.rGR ≤ (-28390762400000000000 : ℝ) / SR := by
      unfold GGR DT.Lean20A.rGR GGZ DT.Lean20A.rGZ SR S; norm_num
    linarith
  obtain ⟨seg, hsm, hgab⟩ := mem_of_segChain certSegs21_chain hg_lo hg_hi
  obtain ⟨gseg, hgm, rfl⟩ := List.mem_map.mp hsm
  obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hgm
  have hode := certSegs21_odeOK c hcm
  have hbox : c.xLo ≤ p.s.x g ∧ p.s.x g ≤ c.xHi ∧ p.s.x' g ≤ c.xpHi ∧
      (6886952378 / 10000000000 : ℝ) ≤ p.s.r g ∧
      p.s.rail 1 g 0 ∈ Icc c.pxLo c.pxHi ∧ p.s.rail 1 g 1 ∈ Icc c.pyLo c.pyHi := by
    rcases (by simpa [certSegs21] using hcm : c = certSegs21[0]'(by decide) ∨ c ∈ certSegs21.tail) with rfl | htail
    · exact point_box_of_checkCertIvFirst p check_iv_0 hode hg hgab
    · exact point_box_of_checkCertIv p (checkCertIv_certSegs21_tail c htail) hode hg hgab
  exact ⟨c.toGuardSeg, List.mem_map_of_mem hcm, hgab, hbox⟩

/-- **无假设覆盖定理（短轨 `[p.H, p.G]`，10 段完整保护盒）**。 -/
theorem plan_covered_short (p : Plan) :
    (shortStrip p).CoveredByGuardSegs (certSegs10Short.map CertSeg.toGuardSeg) := by
  intro g hg
  have hg_l : p.H ≤ g := hg.1
  have hg_r : g ≤ p.G := hg.2
  have hg1 : g ∈ Icc (-p.X) p.G := short_subset_first p hg
  have hg_lo : (-42549000000000000000 : ℝ) / SR ≤ g := by
    have hH : (-0.40 : ℝ) ≤ p.H := p.pars.hH_icc.1
    have hnum : (-42549000000000000000 : ℝ) / SR ≤ -0.40 := by unfold SR S; norm_num
    linarith
  have hg_hi : g ≤ (-28390762400000000000 : ℝ) / SR := by
    have hr := abs_le.mp (DT.Lean20A.ideal_root_tight p.ideal).1
    have hnum : GGR + DT.Lean20A.rGR ≤ (-28390762400000000000 : ℝ) / SR := by
      unfold GGR DT.Lean20A.rGR GGZ DT.Lean20A.rGZ SR S; norm_num
    linarith
  obtain ⟨seg, hsm, hgab⟩ := mem_of_segChain certSegs10Short_chain hg_lo hg_hi
  obtain ⟨gseg, hgm, rfl⟩ := List.mem_map.mp hsm
  obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hgm
  have hmem21 : c ∈ certSegs21 := List.mem_of_mem_drop hcm
  have htail : c ∈ certSegs21.tail := by
    have := List.mem_of_mem_drop (by simpa [certSegs10Short] using hcm : c ∈ certSegs21.tail.drop 10)
    exact this
  have hbox := point_box_of_checkCertIv p (checkCertIv_certSegs21_tail c htail)
    (certSegs21_odeOK c hmem21) hg1 hgab
  exact ⟨c.toGuardSeg, List.mem_map_of_mem hcm, hgab, hbox⟩

/-! ## 4. 无假设主定理：法向角包络、紧余弦界与曲率 `< 2` -/

/-- **无假设全域法线角包络与曲率 `< 2`（首条带 `[-p.X, p.G]`）**。 -/
theorem plan_upper_angle_and_curvature_first (p : Plan) :
    (∀ g ∈ Icc (-p.X) p.G, p.s.normalAngle 1 g ∈ Icc (249 / 1000 : ℝ) (360 / 1000)) ∧
    (∀ g ∈ Icc (-p.X) p.G, p.s.curvature 1 g < 2) := by
  have hvalid : ∀ seg ∈ (certSegs21.map CertSeg.toGuardSeg).map UpperRailGuardSeg.base,
      seg.Valid (249 / 1000) (360 / 1000) := by
    intro seg hs
    obtain ⟨gseg, hm, rfl⟩ := List.mem_map.mp hs
    exact (certSegs21_guardSegs_valid_T3 gseg hm).1
  have hcov := (firstStrip p).coveredBySegs_of_guardSegs (plan_covered_first p)
  exact (firstStrip p).normalAngle_and_curvature_of_segs hvalid hcov

/-- **无假设上轨曲率 `< 2`（首条带 `[-p.X, p.G]`）**。 -/
theorem plan_upper_curvature_lt_two (p : Plan) {g : ℝ} (hg : g ∈ Icc (-p.X) p.G) :
    p.s.curvature 1 g < 2 :=
  (plan_upper_angle_and_curvature_first p).2 g hg

/-- **无假设上轨曲率 `< 2`（短轨 `[p.H, p.G]`）**。 -/
theorem plan_upper_curvature_lt_two_short (p : Plan) {g : ℝ} (hg : g ∈ Icc p.H p.G) :
    p.s.curvature 1 g < 2 :=
  plan_upper_curvature_lt_two p (short_subset_first p hg)

/-- **无假设法线角紧余弦界（首条带 `[-p.X, p.G]`）**：任意两点 `0.99 < cos(θ₁(g₁) - θ₁(g₂))`。 -/
theorem plan_upper_cos_tight (p : Plan) {g₁ g₂ : ℝ}
    (hg₁ : g₁ ∈ Icc (-p.X) p.G) (hg₂ : g₂ ∈ Icc (-p.X) p.G) :
    (0.99 : ℝ) < Real.cos (p.s.normalAngle 1 g₁ - p.s.normalAngle 1 g₂) := by
  have h1 := (plan_upper_angle_and_curvature_first p).1 g₁ hg₁
  have h2 := (plan_upper_angle_and_curvature_first p).1 g₂ hg₂
  have hsq : (p.s.normalAngle 1 g₁ - p.s.normalAngle 1 g₂) ^ 2 ≤ (111 / 1000 : ℝ) ^ 2 := by
    have ha : -(111 / 1000 : ℝ) ≤ p.s.normalAngle 1 g₁ - p.s.normalAngle 1 g₂ := by linarith [h1.1, h2.2]
    have hb : p.s.normalAngle 1 g₁ - p.s.normalAngle 1 g₂ ≤ 111 / 1000 := by linarith [h1.2, h2.1]
    nlinarith
  have hlb := one_sub_sq_div_two_le_cos (p.s.normalAngle 1 g₁ - p.s.normalAngle 1 g₂)
  linarith

/-- **无假设法线角紧余弦界（短轨 `[p.H, p.G]`）**。 -/
theorem plan_upper_cos_tight_short (p : Plan) {g₁ g₂ : ℝ}
    (hg₁ : g₁ ∈ Icc p.H p.G) (hg₂ : g₂ ∈ Icc p.H p.G) :
    (0.99 : ℝ) < Real.cos (p.s.normalAngle 1 g₁ - p.s.normalAngle 1 g₂) :=
  plan_upper_cos_tight p (short_subset_first p hg₁) (short_subset_first p hg₂)

/-! ## 5. 真实保护点隶属、全域 `hguard` 与端到端 `stop` 结论 -/

/-- `p.Core ⊆ p.built.K` 与 `∀ m, p.pt m '' p.T0 ⊆ p.pool` 与 `p.pool ⊆ p.built.K`。 -/
lemma core_subset_K (p : Plan) : p.Core ⊆ p.built.K := by
  intro z hz
  exact Or.inl (Or.inl (Or.inl hz))

lemma pool_subset_K (p : Plan) : p.pool ⊆ p.built.K := by
  intro z hz
  rcases hz with hz | hz
  · exact Or.inl (Or.inl (Or.inr hz))
  · exact Or.inl (Or.inr hz)

lemma rep_mem_pool (p : Plan) (m : ℕ) {a : Site} (ha : a ∈ p.unit) :
    p.pt m a.1 ∈ p.pool :=
  Or.inl (mem_iUnion.mpr ⟨m, ⟨a.1, ⟨a, ha, rfl⟩, rfl⟩⟩)

lemma rep_mem_K (p : Plan) (m : ℕ) {a : Site} (ha : a ∈ p.unit) :
    p.pt m a.1 ∈ p.built.K :=
  pool_subset_K p (rep_mem_pool p m ha)

/-- `guardT3 p.T` 精确等于 `p.rt` 第 3 号保护点，从而 `guardT3 p.T ∈ p.built.K`。 -/
theorem plan_guardT3_eq_rt3 (p : Plan) :
    guardT3 p.T = (Layer20.guard p.topSite 0.688 0.18 coeffT 3).1 := by
  unfold guardT3 Layer20.guard guardRayPt Plan.topSite
  have heq : ((18 / 100 : ℝ) * (100 / 118 : ℝ) ^ 3) = (0.18 : ℝ) * ((1.18 : ℝ) ^ 3)⁻¹ := by norm_num
  have hvec : eVec (688 / 1000) = unitVec (0.688 : ℝ) := by
    rw [eVec_eq_unitVec]; congr 1; norm_num
  rw [heq, hvec]

theorem plan_guardT3_mem_K (p : Plan) : guardT3 p.T ∈ p.built.K := by
  apply core_subset_K p
  refine ⟨Layer20.guard p.topSite 0.688 0.18 coeffT 3, ?_, (plan_guardT3_eq_rt3 p).symm⟩
  exact Or.inr (Or.inl (Or.inr (Or.inr ⟨3, rfl⟩)))

/-- 辅助：`guardD04` 与 `p.extra 4` 精确相等。 -/
theorem plan_guardD04_eq_extra4 (p : Plan) :
    guardD04 p.W p.Y = (p.extra 4).1 := by
  unfold guardD04 Plan.extra Plan.m extraZ
  have hvec : linVec2 (751379 / 1000000) (321784 / 1000000) = vec2 0.751379 0.321784 := by
    rw [vec2_eq_linVec2]; congr 1 <;> norm_num
  change p.W + dist p.Y p.W • linVec2 (751379 / 1000000) (321784 / 1000000) =
    p.W + dist p.Y p.W • vec2 0.751379 0.321784
  rw [hvec]

theorem plan_guardD04_mem_T0 (p : Plan) : guardD04 p.W p.Y ∈ p.T0 := by
  refine ⟨p.extra 4, ?_, (plan_guardD04_eq_extra4 p).symm⟩
  exact Or.inr (Or.inr ⟨4, rfl⟩)

theorem plan_guardD04_iter_mem_pool (p : Plan) (m : ℕ) :
    p.pt m (guardD04 p.W p.Y) ∈ p.pool := by
  rw [plan_guardD04_eq_extra4]
  exact rep_mem_pool p m (Or.inr (Or.inr ⟨4, rfl⟩))

theorem plan_guardD04_iter_mem_K (p : Plan) (m : ℕ) :
    p.pt m (guardD04 p.W p.Y) ∈ p.built.K :=
  pool_subset_K p (plan_guardD04_iter_mem_pool p m)

/-- 轨道点隶属 `p.built.K` 与 `p.pool`。 -/
theorem plan_upper_mem_K (p : Plan) {g : ℝ} (hg : g ∈ Icc (-p.X) p.G) :
    p.s.rail 1 g ∈ p.built.K :=
  core_subset_K p ⟨(p.s.rail 1 g, p.u g), Or.inl (Or.inl (Or.inr ⟨g, hg, rfl⟩)), rfl⟩

theorem plan_lower_mem_K (p : Plan) {g : ℝ} (hg : g ∈ Icc (-p.X) p.G) :
    p.s.rail (-1) g ∈ p.built.K :=
  core_subset_K p ⟨(p.s.rail (-1) g, p.v g), Or.inl (Or.inr ⟨g, hg, rfl⟩), rfl⟩

theorem plan_copy_upper_mem_pool (p : Plan) (m : ℕ) {g : ℝ} (hg : g ∈ Icc p.H p.G) :
    p.pt (m + 1) (p.s.rail 1 g) ∈ p.pool := by
  have h1 : p.pt 1 (p.s.rail 1 g) ∈ p.T0 :=
    ⟨p.rep 1 (p.s.rail 1 g, p.u g),
     Or.inl (Or.inr ⟨(p.s.rail 1 g, p.u g), Or.inl ⟨g, hg, rfl⟩, rfl⟩), rfl⟩
  exact Or.inl (mem_iUnion.mpr ⟨m, ⟨p.pt 1 (p.s.rail 1 g), h1, by
    unfold Plan.pt; rw [← simIter_add, Nat.add_comm]⟩⟩)

theorem plan_copy_lower_mem_pool (p : Plan) (m : ℕ) {g : ℝ} (hg : g ∈ Icc p.H p.G) :
    p.pt (m + 1) (p.s.rail (-1) g) ∈ p.pool := by
  have h1 : p.pt 1 (p.s.rail (-1) g) ∈ p.T0 :=
    ⟨p.rep 1 (p.s.rail (-1) g, p.v g),
     Or.inl (Or.inr ⟨(p.s.rail (-1) g, p.v g), Or.inr ⟨g, hg, rfl⟩, rfl⟩), rfl⟩
  exact Or.inl (mem_iUnion.mpr ⟨m, ⟨p.pt 1 (p.s.rail (-1) g), h1, by
    unfold Plan.pt; rw [← simIter_add, Nat.add_comm]⟩⟩)

/-- 辅助：`p.T` 与 `p.s.rail 1 p.H` 的紧有理盒（从 `(layout p).numbers` 与 `frameH p` 无假设导出）。 -/
theorem plan_T_box (p : Plan) :
    p.T 0 ∈ Icc (52347 / 50000 : ℝ) (20939 / 20000) ∧
    p.T 1 ∈ Icc (-1517 / 20000 : ℝ) (-237 / 3125) := by
  have hx := (layout p).numbers.tx
  have hy := (layout p).numbers.ty
  exact ⟨⟨by unfold DT.Lean20D.QBox.mem DT.Lean20D.T0Box at hx; linarith [hx.1],
          by unfold DT.Lean20D.QBox.mem DT.Lean20D.T0Box at hx; linarith [hx.2]⟩,
         ⟨by unfold DT.Lean20D.QBox.mem DT.Lean20D.T1Box at hy; linarith [hy.1],
          by unfold DT.Lean20D.QBox.mem DT.Lean20D.T1Box at hy; linarith [hy.2]⟩⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem plan_H_box (p : Plan) :
    p.s.rail 1 p.H 0 ∈ Icc (104091 / 100000 : ℝ) (26023 / 25000) ∧
    p.s.rail 1 p.H 1 ∈ Icc (-1407 / 25000 : ℝ) (-5627 / 100000) := by
  obtain ⟨ha, hb, hc⟩ := goodH p
  have hr := mem_rail1Iv ha hc (frameH p)
  have h1i : (104091 * 1000000000000000 : ℤ) ≤ (rail1Iv (frame 11 intervalH) intervalH).1.lo := by decide
  have h2i : (rail1Iv (frame 11 intervalH) intervalH).1.hi ≤ (104092 * 1000000000000000 : ℤ) := by decide
  have h3i : (-5628 * 1000000000000000 : ℤ) ≤ (rail1Iv (frame 11 intervalH) intervalH).2.lo := by decide
  have h4i : (rail1Iv (frame 11 intervalH) intervalH).2.hi ≤ (-5627 * 1000000000000000 : ℤ) := by decide
  have h1 : (104091 / 100000 : ℝ) ≤ ((rail1Iv (frame 11 intervalH) intervalH).1.lo : ℝ) / SR :=
    (by norm_num [SR, S] : (104091 / 100000 : ℝ) ≤ ((104091 * 1000000000000000 : ℤ) : ℝ) / SR).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast h1i) SR_pos.le)
  have h2 : ((rail1Iv (frame 11 intervalH) intervalH).1.hi : ℝ) / SR ≤ (26023 / 25000 : ℝ) :=
    (div_le_div_of_nonneg_right
      (show ((rail1Iv (frame 11 intervalH) intervalH).1.hi : ℝ) ≤ ((104092 * 1000000000000000 : ℤ) : ℝ) by exact_mod_cast h2i)
      SR_pos.le).trans (by norm_num [SR, S])
  have h3 : (-1407 / 25000 : ℝ) ≤ ((rail1Iv (frame 11 intervalH) intervalH).2.lo : ℝ) / SR :=
    (by norm_num [SR, S] : (-1407 / 25000 : ℝ) ≤ ((-5628 * 1000000000000000 : ℤ) : ℝ) / SR).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast h3i) SR_pos.le)
  have h4 : ((rail1Iv (frame 11 intervalH) intervalH).2.hi : ℝ) / SR ≤ (-5627 / 100000 : ℝ) :=
    (div_le_div_of_nonneg_right
      (show ((rail1Iv (frame 11 intervalH) intervalH).2.hi : ℝ) ≤ ((-5627 * 1000000000000000 : ℤ) : ℝ) by exact_mod_cast h4i)
      SR_pos.le).trans (by norm_num [SR, S])
  exact ⟨⟨h1.trans hr.1.1, hr.1.2.trans h2⟩, ⟨h3.trans hr.2.1, hr.2.2.trans h4⟩⟩

/-- **无假设全域保护不等式（首条带 `[-p.X, p.G]`，保护点 `guardT3 p.T`）**。 -/
theorem plan_first_guard_T3 (p : Plan) {g : ℝ} (hg : g ∈ Icc (-p.X) p.G) :
    2 * ‖guardT3 p.T - p.s.rail 1 g‖ ^ 2 < ⟪p.s.normal 1 g, guardT3 p.T - p.s.rail 1 g⟫ := by
  have hb := guardT3_box_of_T_box (plan_T_box p).1 (plan_T_box p).2
  exact (firstStrip p).guard_of_guardSegs certSegs21_guardSegs_valid_T3 (plan_covered_first p) hb g hg

/-- **无假设全域原像保护不等式（短轨 `[p.H, p.G]`，原像保护点 `guardD04Pre (p.s.rail 1 p.H) p.T`）**。 -/
theorem plan_short_guard_D04Pre (p : Plan) {g : ℝ} (hg : g ∈ Icc p.H p.G) :
    2 * ‖guardD04Pre (p.s.rail 1 p.H) p.T - p.s.rail 1 g‖ ^ 2 <
      ⟪p.s.normal 1 g, guardD04Pre (p.s.rail 1 p.H) p.T - p.s.rail 1 g⟫ := by
  have hH := plan_H_box p
  have hG := plan_T_box p
  have hb := guardD04Pre_box_of_endpoint_boxes hH.1 hH.2 hG.1 hG.2
  exact (shortStrip p).guard_of_guardSegs certSegs10Short_guardSegs_valid_D04 (plan_covered_short p) hb g hg

/-- **端到端首条带上轨排除定理（无任何额外假设）**：
    对任意 `p : Plan` 及 `g_p, g_q ∈ [-p.X, p.G]`（`g_p ≠ g_q`，至少一点为严格内点），
    `Support p.built.K (p.s.rail 1 g_p) (p.s.rail 1 g_q) s v` 不可能成立。 -/
theorem plan_first_upper_stop (p : Plan) {g_p g_q s : ℝ} {v : P}
    (hp : g_p ∈ Icc (-p.X) p.G) (hq : g_q ∈ Icc (-p.X) p.G) (hne : g_p ≠ g_q)
    (hint : g_p ∈ Ioo (-p.X) p.G ∨ g_q ∈ Ioo (-p.X) p.G)
    (hsupp : Support p.built.K (p.s.rail 1 g_p) (p.s.rail 1 g_q) s v) : False := by
  have hb := guardT3_box_of_T_box (plan_T_box p).1 (plan_T_box p).2
  exact (firstStrip p).strip_stop_upper_rail_any_interior_of_guardSegs
    hp hq hne hint
    (fun g hg => plan_upper_mem_K p hg)
    (fun g hg => plan_lower_mem_K p (Ioo_subset_Icc_self hg))
    (plan_guardT3_mem_K p) hb
    certSegs21_guardSegs_valid_T3 (plan_covered_first p) (by norm_num) hsupp

/-- `p.pt 1` 对应的 `Similar` 对象（含水平反射 `a = 1, b = -1`）。 -/
def planSim (p : Plan) : Similar :=
  glueSimilar p.T (p.s.rail (-1) p.H) p.k p.pars.hk_pos

lemma planSim_f_eq_pt1 (p : Plan) (z : P) : (planSim p).f z = p.pt 1 z := by
  change (glueSimilar (p.s.rail 1 p.G) (p.s.rail (-1) (hOf p.G p.B)) (DT.Path19.scale p.s p.G p.B) p.ideal.k.1).f z =
    simStep (point p.s p.G p.B) (DT.Path19.scale p.s p.G p.B) z
  exact ideal_glueSimilar_eq_simStep p.ideal z

lemma planSim_iter_f_eq_pt (p : Plan) (j : ℕ) (z : P) :
    ((planSim p).iter j).f z = p.pt j z := by
  rw [(planSim p).iter_f]
  induction j generalizing z with
  | zero => simp [Plan.pt, simIter_zero]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, planSim_f_eq_pt1]
    unfold Plan.pt
    rw [simIter_succ]
    rfl

lemma planSim_f_rail1_H (p : Plan) : (planSim p).f (p.s.rail 1 p.H) = p.W := by
  have hg := p.s.full_first_copy_glue_and_gate_chain_of_arcLen
    p.pars.hlo p.pars.hhi p.pars.hcosX p.pars.hX_pos.le p.pars.hXH p.pars.hHG p.pars.hH_eq
    p.pars.hswitch p.pars.hsinB_pos p.pars.hsinα_pos p.pars.hr0 p.pars.hO0
  obtain ⟨hk, _, _, _, hglue, _⟩ := hg
  simpa [planSim, Plan.T, Plan.k, Plan.W, DT.Path19.scale,
    Plan.R, swR, Plan.O, swO, swW, Plan.α, switchA, Plan.H] using hglue.2.1

/-- **端到端缩放副本上轨排除定理（`W = p.pool`，对所有 `m : ℕ`，无额外假设）**：
    对任意 `p : Plan`、任意复制层 `m : ℕ` 及 `g_p, g_q ∈ [p.H, p.G]`（`g_p ≠ g_q`，至少一点为内点），
    `Support p.pool (p.pt (m + 1) (p.s.rail 1 g_p)) (p.pt (m + 1) (p.s.rail 1 g_q)) s v` 不可能成立。 -/
theorem plan_copy_upper_stop_pool (p : Plan) (m : ℕ) {g_p g_q s : ℝ} {v : P}
    (hp : g_p ∈ Icc p.H p.G) (hq : g_q ∈ Icc p.H p.G) (hne : g_p ≠ g_q)
    (hint : g_p ∈ Ioo p.H p.G ∨ g_q ∈ Ioo p.H p.G)
    (hsupp : Support p.pool (p.pt (m + 1) (p.s.rail 1 g_p)) (p.pt (m + 1) (p.s.rail 1 g_q)) s v) :
    False := by
  have hH := plan_H_box p
  have hG := plan_T_box p
  have hb := guardD04Pre_box_of_endpoint_boxes hH.1 hH.2 hG.1 hG.2
  have hb_img : (planSim p).f^[m + 1] (guardD04Pre (p.s.rail 1 p.H) p.T) ∈ p.pool := by
    rw [guardD04_iter_eq_map_pre (planSim p) rfl rfl (p.s.rail 1 p.H) p.T m]
    rw [planSim_f_rail1_H p, planSim_f_eq_pt1 p p.T]
    have hiter : ∀ z, (planSim p).f^[m] z = p.pt m z := by
      intro z; rw [← (planSim p).iter_f, planSim_iter_f_eq_pt]
    rw [hiter]
    exact plan_guardD04_iter_mem_pool p m
  have hrail_img : ∀ g ∈ Icc p.H p.G, (planSim p).f^[m + 1] (p.s.rail 1 g) ∈ p.pool := by
    intro g hg
    rw [← (planSim p).iter_f, planSim_iter_f_eq_pt]
    exact plan_copy_upper_mem_pool p m hg
  have hmate_img : ∀ g ∈ Ioo p.H p.G, (planSim p).f^[m + 1] (p.s.rail (-1) g) ∈ p.pool := by
    intro g hg
    rw [← (planSim p).iter_f, planSim_iter_f_eq_pt]
    exact plan_copy_lower_mem_pool p m (Ioo_subset_Icc_self hg)
  have hsupp' : Support p.pool ((planSim p).f^[m + 1] (p.s.rail 1 g_p))
      ((planSim p).f^[m + 1] (p.s.rail 1 g_q)) s v := by
    simpa [← (planSim p).iter_f, planSim_iter_f_eq_pt] using hsupp
  exact (shortStrip p).strip_copy_stop_upper_rail_of_guardSegs (planSim p) m
    hp hq hne hint hrail_img hmate_img hb_img hb
    certSegs10Short_guardSegs_valid_D04 (plan_covered_short p) (by norm_num) hsupp'

/-- **端到端缩放副本上轨排除定理（`W = p.built.K`，对所有 `m : ℕ`，无额外假设）**。 -/
theorem plan_copy_upper_stop_K (p : Plan) (m : ℕ) {g_p g_q s : ℝ} {v : P}
    (hp : g_p ∈ Icc p.H p.G) (hq : g_q ∈ Icc p.H p.G) (hne : g_p ≠ g_q)
    (hint : g_p ∈ Ioo p.H p.G ∨ g_q ∈ Ioo p.H p.G)
    (hsupp : Support p.built.K (p.pt (m + 1) (p.s.rail 1 g_p)) (p.pt (m + 1) (p.s.rail 1 g_q)) s v) :
    False := by
  have hsub : p.pool ⊆ p.built.K := pool_subset_K p
  have hsupp_pool : Support p.pool (p.pt (m + 1) (p.s.rail 1 g_p)) (p.pt (m + 1) (p.s.rail 1 g_q)) s v :=
    ⟨hsupp.1, hsupp.2.1, hsupp.2.2.1, fun w hw => hsupp.2.2.2 w (hsub hw)⟩
  exact plan_copy_upper_stop_pool p m hp hq hne hint hsupp_pool

/-- 首条带双端点 `NormalAt` 接口（精确隔离 `{-p.X, p.G}` 剩余情形）。 -/
theorem plan_first_upper_stop_of_normalAt (p : Plan) {g_p g_q s : ℝ} {v : P}
    (hp : g_p ∈ Icc (-p.X) p.G) (hq : g_q ∈ Icc (-p.X) p.G) (hne : g_p ≠ g_q)
    (hnorm : NormalAt p.built.K (p.s.rail 1 g_p) (p.s.normal 1 g_p))
    (hmate : p.s.rail (-1) g_p ∈ p.built.K)
    (hsupp : Support p.built.K (p.s.rail 1 g_p) (p.s.rail 1 g_q) s v) : False := by
  have hb := guardT3_box_of_T_box (plan_T_box p).1 (plan_T_box p).2
  exact (firstStrip p).strip_stop_upper_rail_of_normalAt_guardSegs
    hp hq hne hnorm hmate (plan_guardT3_mem_K p) hb
    certSegs21_guardSegs_valid_T3 (plan_covered_first p) (by norm_num) hsupp

/-- 短轨未复制上轨排除定理（`[p.H, p.G]`, `W = p.built.K`，无额外假设）。 -/
theorem plan_short_upper_stop (p : Plan) {g_p g_q s : ℝ} {v : P}
    (hp : g_p ∈ Icc p.H p.G) (hq : g_q ∈ Icc p.H p.G) (hne : g_p ≠ g_q)
    (hint : g_p ∈ Ioo p.H p.G ∨ g_q ∈ Ioo p.H p.G)
    (hsupp : Support p.built.K (p.s.rail 1 g_p) (p.s.rail 1 g_q) s v) : False :=
  plan_first_upper_stop p (short_subset_first p hp) (short_subset_first p hq) hne
    (hint.elim (fun h => Or.inl ⟨lt_of_le_of_lt p.pars.hXH h.1, h.2⟩)
               (fun h => Or.inr ⟨lt_of_le_of_lt p.pars.hXH h.1, h.2⟩)) hsupp

/-- 复制层上轨双端点 `NormalAt` 接口（在原像集上显式隔离 `{p.H, p.G}` 剩余情形，适用于全部 `m : ℕ`）。 -/
theorem plan_copy_upper_stop_of_normalAt (p : Plan) (m : ℕ) {g_p g_q s : ℝ} {v : P}
    (hp : g_p ∈ Icc p.H p.G) (hq : g_q ∈ Icc p.H p.G) (hne : g_p ≠ g_q)
    (hnorm : NormalAt { x : P | p.pt (m + 1) x ∈ p.pool } (p.s.rail 1 g_p) (p.s.normal 1 g_p))
    (hmate : p.pt (m + 1) (p.s.rail (-1) g_p) ∈ p.pool)
    (hsupp : Support p.pool (p.pt (m + 1) (p.s.rail 1 g_p)) (p.pt (m + 1) (p.s.rail 1 g_q)) s v) :
    False := by
  let A : Set P := { x : P | p.pt (m + 1) x ∈ p.pool }
  have hH := plan_H_box p
  have hG := plan_T_box p
  have hb := guardD04Pre_box_of_endpoint_boxes hH.1 hH.2 hG.1 hG.2
  have hb_mem : guardD04Pre (p.s.rail 1 p.H) p.T ∈ A := by
    change p.pt (m + 1) (guardD04Pre (p.s.rail 1 p.H) p.T) ∈ p.pool
    rw [← planSim_iter_f_eq_pt, (planSim p).iter_f,
      guardD04_iter_eq_map_pre (planSim p) rfl rfl (p.s.rail 1 p.H) p.T m,
      planSim_f_rail1_H p, planSim_f_eq_pt1 p p.T]
    have hiter : ∀ z, (planSim p).f^[m] z = p.pt m z := fun z => by
      rw [← (planSim p).iter_f, planSim_iter_f_eq_pt]
    rw [hiter]
    exact plan_guardD04_iter_mem_pool p m
  have hsub : ∀ x ∈ A, ((planSim p).iter (m + 1)).f x ∈ p.pool := by
    intro x hx
    rw [planSim_iter_f_eq_pt]
    exact hx
  have hsupp' : Support p.pool (((planSim p).iter (m + 1)).f (p.s.rail 1 g_p))
      (((planSim p).iter (m + 1)).f (p.s.rail 1 g_q)) s v := by
    simpa [planSim_iter_f_eq_pt] using hsupp
  obtain ⟨sA, vA, hsuppA⟩ := pull ((planSim p).iter (m + 1)) hsub hsupp'
  exact (shortStrip p).strip_stop_upper_rail_of_normalAt_guardSegs
    hp hq hne hnorm hmate hb_mem hb
    certSegs10Short_guardSegs_valid_D04 (plan_covered_short p) (by norm_num) hsuppA

/-- 首条带上轨相异点对精确二分：要么无 `Support p.built.K`，要么为双端点 `{-p.X, p.G}`。 -/
theorem plan_first_upper_pair_dichotomy (p : Plan) {g_p g_q s : ℝ} {v : P}
    (hp : g_p ∈ Icc (-p.X) p.G) (hq : g_q ∈ Icc (-p.X) p.G) (hne : g_p ≠ g_q)
    (hsupp : Support p.built.K (p.s.rail 1 g_p) (p.s.rail 1 g_q) s v) :
    (g_p = -p.X ∧ g_q = p.G) ∨ (g_p = p.G ∧ g_q = -p.X) := by
  by_cases hint : g_p ∈ Ioo (-p.X) p.G ∨ g_q ∈ Ioo (-p.X) p.G
  · exact (plan_first_upper_stop p hp hq hne hint hsupp).elim
  · have hpe : g_p = -p.X ∨ g_p = p.G := by
      rcases eq_or_lt_of_le hp.1 with h | h
      · exact Or.inl h.symm
      · rcases eq_or_lt_of_le hp.2 with h2 | h2
        · exact Or.inr h2
        · exact (hint (Or.inl ⟨h, h2⟩)).elim
    have hqe : g_q = -p.X ∨ g_q = p.G := by
      rcases eq_or_lt_of_le hq.1 with h | h
      · exact Or.inl h.symm
      · rcases eq_or_lt_of_le hq.2 with h2 | h2
        · exact Or.inr h2
        · exact (hint (Or.inr ⟨h, h2⟩)).elim
    rcases hpe with rfl | rfl <;> rcases hqe with rfl | rfl
    · exact (hne rfl).elim
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact (hne rfl).elim

/-- 复制层上轨相异点对精确二分：要么无 `Support p.pool`，要么为双端点 `{p.H, p.G}`。 -/
theorem plan_copy_upper_pair_dichotomy (p : Plan) (m : ℕ) {g_p g_q s : ℝ} {v : P}
    (hp : g_p ∈ Icc p.H p.G) (hq : g_q ∈ Icc p.H p.G) (hne : g_p ≠ g_q)
    (hsupp : Support p.pool (p.pt (m + 1) (p.s.rail 1 g_p)) (p.pt (m + 1) (p.s.rail 1 g_q)) s v) :
    (g_p = p.H ∧ g_q = p.G) ∨ (g_p = p.G ∧ g_q = p.H) := by
  by_cases hint : g_p ∈ Ioo p.H p.G ∨ g_q ∈ Ioo p.H p.G
  · exact (plan_copy_upper_stop_pool p m hp hq hne hint hsupp).elim
  · have hpe : g_p = p.H ∨ g_p = p.G := by
      rcases eq_or_lt_of_le hp.1 with h | h
      · exact Or.inl h.symm
      · rcases eq_or_lt_of_le hp.2 with h2 | h2
        · exact Or.inr h2
        · exact (hint (Or.inl ⟨h, h2⟩)).elim
    have hqe : g_q = p.H ∨ g_q = p.G := by
      rcases eq_or_lt_of_le hq.1 with h | h
      · exact Or.inl h.symm
      · rcases eq_or_lt_of_le hq.2 with h2 | h2
        · exact Or.inr h2
        · exact (hint (Or.inr ⟨h, h2⟩)).elim
    rcases hpe with rfl | rfl <;> rcases hqe with rfl | rfl
    · exact (hne rfl).elim
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact (hne rfl).elim

/-! ## 6. 公理审计 -/

#print axioms plan_r_strictAnti_first
#print axioms plan_r_strictAnti_short
#print axioms plan_r_ge_on_first
#print axioms plan_r_ge_on_short
#print axioms plan_r_bounds_short
#print axioms plan_x'_neg_times
#print axioms plan_x_antitone_times
#print axioms plan_upper_cos_gt
#print axioms plan_upper_cos_gt_short
#print axioms plan_upper_x_strictMono_times
#print axioms plan_upper_y_strictAnti_times
#print axioms odeR_le_of_box
#print axioms rail1_eq_M_rho
#print axioms mem_rail1Iv
#print axioms certSegs21_odeOK
#print axioms certSegs21_guardSegs_valid_T3
#print axioms certSegs10Short_guardSegs_valid_D04
#print axioms plan_covered_first
#print axioms plan_covered_short
#print axioms plan_upper_angle_and_curvature_first
#print axioms plan_upper_curvature_lt_two
#print axioms plan_upper_curvature_lt_two_short
#print axioms plan_upper_cos_tight
#print axioms plan_upper_cos_tight_short
#print axioms plan_guardT3_eq_rt3
#print axioms plan_guardT3_mem_K
#print axioms plan_guardD04_eq_extra4
#print axioms plan_guardD04_mem_T0
#print axioms plan_guardD04_iter_mem_pool
#print axioms plan_guardD04_iter_mem_K
#print axioms plan_T_box
#print axioms plan_H_box
#print axioms plan_first_guard_T3
#print axioms plan_short_guard_D04Pre
#print axioms plan_first_upper_stop
#print axioms plan_copy_upper_stop_pool
#print axioms plan_copy_upper_stop_K
#print axioms plan_first_upper_stop_of_normalAt
#print axioms plan_short_upper_stop
#print axioms plan_copy_upper_stop_of_normalAt
#print axioms plan_first_upper_pair_dichotomy
#print axioms plan_copy_upper_pair_dichotomy

end
end DT.Lean23I
