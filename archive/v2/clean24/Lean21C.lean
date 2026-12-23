import Bounds20
import Lean14C_CoreGuards

/-!
# Lean21C：`p.primaryBand`（中央弧与第一段上、下主轨的 `coreBand`）

独立命名空间：`DT.Lean21C`

基于 `Bounds20`（`DT.Layer20.Plan`、`Plan.Bounds`、`Plan.Data`、`Lean20M`、`Lean20N`、`Lean20O`、`Lean20D`）
与 `Lean14C_CoreGuards`，在**不假设任何整体不等式、不引入任何新公理或额外数值前提**的前提下，
仅由 `b : p.Bounds`（从而也由 `a : p.Data` 经 `p.bounds a`）严格证明 `p.primaryBand`：
对每个 `z ∈ ground p.primary = ground p.central ∪ ground (p.upper (-p.X)) ∪ ground (p.lower (-p.X))`，
满足：
- `33.4 * p.m ≤ dist p.E z`
- `0 ≤ z 0`
- `z 0 ≠ 0 → -1.18 < z 1 ∧ z 1 < 1 ∧ -1 - z 1 < z 0`

## 三段证明概要

1. **中央右半弧 `p.central`**：
   - `‖z‖ = 1`，故 `dist p.E z ≥ ‖p.E‖ - 1 > 1.066 - 1 = 0.066 > 0.0253506 > 33.4 * p.m`；
   - `0 ≤ z 0` 由 `centralArcPt_x_nonneg` 给出；
   - `z 0 ≠ 0 → WingCore z` 直接复用 `DT.Lean14C.centralArc_wingCore`。
2. **第一段上轨 `p.upper (-p.X)`**：
   - 复用 `Lean20M.ideal_rail_top_x_strictMono` 得 `0 < z 0`；
   - 复用 `Lean20M.ideal_rail_top_y_strictAnti` 得 `p.T 1 ≤ z 1 ≤ centralC p.X 1 = cos (2 * p.X) < 1`；
   - 结合 `b.ty`、`b.ey`、`b.mh` 直接推出 `-1.18 < z 1`、`-1 - z 1 < 0 < z 0` 与
     `33.4 * p.m < p.T 1 - p.E 1 ≤ z 1 - p.E 1 ≤ dist p.E z`。
3. **第一段下轨 `p.lower (-p.X)`**：
   - 复用 `Lean20M.ideal_rail_bot_x_strictMono` 得 `0 ≤ z 0` 及 `z 0 = 0 ↔ g = -p.X`；
   - 证明切法角范围 `-3 * π / 4 < g - p.s.angle g < -π / 4`：
     - 下界由 `g ≥ -p.X > -0.7395` 及 `p.s.x g < 0.89 < sin 1.15` 给出；
     - 上界由 `g ≤ p.G ≤ -0.283` 及 `sin (π / 6) = 1 / 2 < 0.55 < p.s.x g` 给出；
   - 对 `z 0 + z 1` 求导得 `speed * (cos θ - sin θ) = speed * √2 * cos (θ + π / 4) > 0`，
     故在 `(-p.X, p.G]` 上严格大于起点值 `-1`，即 `-1 - z 1 < z 0`；
   - 由 `p.s.r` 与 `p.s.O · 1` 在 `[-p.X, p.G]` 上单调递减，结合：
     - `Lean20N.init_center_params` / `init_center_offset_pos`：`p.s.r (-p.X) < 0.846`、`p.s.O (-p.X) 1 < 0`；
     - `Lean20O.ideal_switch0_center_order` 与 `b.oy`：`p.s.O p.G 1 > p.O 1 > -0.32147`；
     - `b.rr` 与 `sin p.B > 0.64`、`p.s.x p.G < 0.89`：`p.s.r p.G > 0.42`；
     直接导出：
     - `z 1 ≥ p.s.O p.G 1 - p.s.r (-p.X) > -0.32147 - 0.846 > -1.18`；
     - `z 1 ≤ p.s.O (-p.X) 1 + p.s.r p.G * (-√2 / 2) < -0.29 < 1`；
     - `33.4 * p.m < p.E 1 - z 1 ≤ dist p.E z`。
-/

open Real Set Filter Topology DT DT.Layer20 DT.Path19 DT.Lean20M DT.Anchored19 DT.Lean13E
open scoped RealInnerProductSpace Classical

namespace DT.Lean21C
noncomputable section

/-! ## 1. 基础三角与 `Plan.Bounds` 数值提取引理 -/

/-- `t ≥ 0` 时的三阶泰勒下界：`t - t³ / 6 ≤ sin t`。 -/
private lemma sin_ge_sub_cube {t : ℝ} (ht : 0 ≤ t) : t - t ^ 3 / 6 ≤ Real.sin t := by
  let g : ℝ → ℝ := fun u => Real.cos u - 1 + u ^ 2 / 2
  have hg_mono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop) (by fun_prop) ?_
    intro u hu
    have hu_nn : 0 ≤ u := (interior_Ici (a := (0 : ℝ)) ▸ hu).le
    have hdg : HasDerivAt g (u - Real.sin u) u := by
      have h1 : HasDerivAt Real.cos (-Real.sin u) u := Real.hasDerivAt_cos u
      have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) (2 * u / 2) u :=
        ((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by ring)
      exact ((h1.sub_const 1).add h2).congr_deriv (by ring)
    rw [hdg.deriv]
    linarith [Real.sin_le hu_nn]
  let f : ℝ → ℝ := fun u => Real.sin u - (u - u ^ 3 / 6)
  have hf_mono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop) (by fun_prop) ?_
    intro u hu
    have hu_nn : 0 ≤ u := (interior_Ici (a := (0 : ℝ)) ▸ hu).le
    have hdf : HasDerivAt f (g u) u := by
      have h1 : HasDerivAt Real.sin (Real.cos u) u := Real.hasDerivAt_sin u
      have h2 : HasDerivAt (fun x : ℝ => x - x ^ 3 / 6) (1 - u ^ 2 / 2) u :=
        ((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).congr_deriv (by ring)
      exact (h1.sub h2).congr_deriv (by dsimp [g]; ring)
    rw [hdf.deriv]
    have h0 : g 0 ≤ g u := hg_mono (by simp) hu_nn hu_nn
    simpa [g] using h0
  have h0 : f 0 ≤ f t := hf_mono (by simp) ht ht
  simp only [f, Real.sin_zero] at h0
  linarith

private lemma sin_115_gt : (0.89 : ℝ) < Real.sin 1.15 := by
  have h := sin_ge_sub_cube (show (0 : ℝ) ≤ 1.15 by norm_num)
  linarith [show (0.89 : ℝ) < 1.15 - 1.15 ^ 3 / 6 by norm_num]

private lemma sin_070_gt : (0.64 : ℝ) < Real.sin 0.70 := by
  have h := sin_ge_sub_cube (show (0 : ℝ) ≤ 0.70 by norm_num)
  linarith [show (0.64 : ℝ) < 0.70 - 0.70 ^ 3 / 6 by norm_num]

private lemma dist_ge_abs_coord_sub (a b : P) (i : Fin 2) : |a i - b i| ≤ dist a b := by
  rw [dist_eq_norm]
  exact PiLp.norm_apply_le (a - b) i

private lemma m_term_lt (p : Plan) (b : p.Bounds) : 33.4 * p.m < 0.0254 := by
  linarith [b.mh]

private lemma T1_bounds (p : Plan) (b : p.Bounds) :
    -0.07585 < p.T 1 ∧ p.T 1 < -0.07584 := by
  have h := b.ty
  simp only [DT.Lean20D.QBox.mem, DT.Lean20D.T1Box] at h
  norm_num at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma E1_bounds (p : Plan) (b : p.Bounds) :
    -0.106 < p.E 1 ∧ p.E 1 < -0.10598 := by
  have h := b.ey
  simp only [DT.Lean20D.QBox.mem, DT.Lean20D.E1Box] at h
  norm_num at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma O1_gt (p : Plan) (b : p.Bounds) : -0.32147 < p.O 1 := by
  have h := b.oy
  simp only [DT.Lean20D.QBox.mem, DT.Lean20D.OStar1Box] at h
  norm_num at h
  linarith [h.1]

private lemma R_gt (p : Plan) (b : p.Bounds) : 0.591 < p.R := by
  have h := b.rr
  simp only [DT.Lean20D.QBox.mem, DT.Lean20D.rStarBox] at h
  norm_num at h
  linarith [h.1]

/-! ## 2. 中央右半弧 `p.central` 的 `coreBand` -/

theorem central_coreBand (p : Plan) (b : p.Bounds) : p.coreBand (ground p.central) := by
  rintro z ⟨⟨_, l⟩, ⟨u, hu, heq⟩, rfl⟩
  have hz : _ = centralArcPt p.X u := congrArg Prod.fst heq.symm
  dsimp only at hz
  rw [hz]
  have hp := p.pars
  refine ⟨?_, ?_, ?_⟩
  · have hnorm : ‖centralArcPt p.X u‖ = 1 := DT.Lean20N.norm_unitVec_eq_one _
    have htri : ‖p.E‖ - ‖centralArcPt p.X u‖ ≤ ‖p.E - centralArcPt p.X u‖ :=
      norm_sub_norm_le p.E (centralArcPt p.X u)
    rw [dist_eq_norm]
    linarith [b.far, m_term_lt p b, hnorm, htri]
  · exact centralArcPt_x_nonneg hp.hX_pos hp.hX_width hu
  · intro hx0
    exact DT.Lean14C.centralArc_wingCore hp.hX_pos hp.hX_width
      (centralArcPt p.X u) ⟨u, hu, rfl⟩ hx0

/-! ## 3. 第一段上轨 `p.upper (-p.X)` 的 `coreBand` -/

theorem upper_coreBand (p : Plan) (b : p.Bounds) : p.coreBand (ground (p.upper (-p.X))) := by
  rintro z ⟨⟨_, l⟩, ⟨g, hg, heq⟩, rfl⟩
  have hz : _ = p.s.rail 1 g := congrArg Prod.fst heq.symm
  dsimp only at hz
  rw [hz]
  have hp := p.pars
  have hx_pos : 0 < p.s.rail 1 g 0 := (ideal_rail_top_x_strictMono p.ideal).2 g hg
  have hy_anti := (ideal_rail_top_y_strictAnti p.ideal).1
  have hy_le_C : p.s.rail 1 g 1 ≤ centralC p.X 1 :=
    ((ideal_rail_top_y_strictAnti p.ideal).2 g hg).1
  have hy_ge_T : p.T 1 ≤ p.s.rail 1 g 1 := by
    change p.s.rail 1 p.G 1 ≤ p.s.rail 1 g 1
    exact hy_anti.antitoneOn hg ⟨hp.hXG, le_rfl⟩ hg.2
  have hT1 := T1_bounds p b
  have hE1 := E1_bounds p b
  have hC1_lt : centralC p.X 1 < 1 := by
    simp only [centralC, unitVec_one, Real.sin_pi_div_two_sub]
    have h := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨by linarith [hp.hX_pos], hp.hX_width.le⟩ (by linarith [hp.hX_pos])
    simpa [Real.cos_zero] using h
  refine ⟨?_, hx_pos.le, ?_⟩
  · have hcoord : |p.E 1 - p.s.rail 1 g 1| ≤ dist p.E (p.s.rail 1 g) :=
      dist_ge_abs_coord_sub p.E (p.s.rail 1 g) 1
    have hdiff : p.s.rail 1 g 1 - p.E 1 ≤ |p.E 1 - p.s.rail 1 g 1| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    linarith [m_term_lt p b, hT1.1, hE1.2, hy_ge_T, hcoord, hdiff]
  · intro _
    exact ⟨by linarith [hT1.1, hy_ge_T], by linarith [hy_le_C, hC1_lt],
      by linarith [hT1.1, hy_ge_T, hx_pos]⟩

/-! ## 4. 第一段下轨 `p.lower (-p.X)` 的单调性、角度界与 `coreBand` -/

private lemma Icc_subset_strip (p : Plan) : Icc (-p.X) p.G ⊆ Icc p.s.lo p.s.hi := by
  have hp := p.pars
  intro g hg
  exact ⟨hp.hlo.le.trans hg.1, hg.2.trans hp.hhi.le⟩

/-- 下轨半径 `p.s.r` 在 `[-p.X, p.G]` 上单调递减。 -/
theorem strip_r_antitoneOn (p : Plan) : AntitoneOn p.s.r (Icc (-p.X) p.G) := by
  have hsub := Icc_subset_strip p
  refine antitoneOn_of_deriv_nonpos (convex_Icc (-p.X) p.G) ?_ ?_ ?_
  · intro g hg
    exact (p.s.hd_r g (hsub hg)).continuousAt.continuousWithinAt
  · intro g hg
    exact (p.s.hd_r g (hsub (interior_subset hg))).differentiableAt.differentiableWithinAt
  · intro g hg
    have hmem : g ∈ Icc p.s.lo p.s.hi := hsub (interior_subset hg)
    rw [(p.s.hd_r g hmem).deriv]
    have hpos : 0 < p.s.r g * (1 + p.s.x' g) / p.s.x g :=
      div_pos (mul_pos (p.s.hr_pos g hmem) (p.s.hxp_pos g hmem)) (p.s.x_pos hmem)
    linarith

/-- 条带圆心纵坐标 `g ↦ p.s.O g 1` 在 `[-p.X, p.G]` 上单调递减。 -/
theorem strip_O1_antitoneOn (p : Plan) : AntitoneOn (fun g => p.s.O g 1) (Icc (-p.X) p.G) := by
  have hp := p.pars
  have hsub := Icc_subset_strip p
  have hd1 : ∀ g ∈ Icc (-p.X) p.G,
      HasDerivAt (fun t => p.s.O t 1) (p.s.centerSpeed g * Real.sin g) g := by
    intro g hg
    have hmem : g ∈ Icc p.s.lo p.s.hi := hsub hg
    have hd := p.s.hd_O g hmem
    have hproj : HasDerivAt (fun t => ⟪p.s.O t, e1⟫)
        ⟪(p.s.r g * (1 + p.s.x' g) / (p.s.x g * Real.sqrt (1 - p.s.x g ^ 2))) • eVec g, e1⟫ g := by
      have h := hd.inner ℝ (hasDerivAt_const g e1)
      simpa [inner_zero_right, add_zero] using h
    have hfun : (fun t => ⟪p.s.O t, e1⟫) = (fun t => p.s.O t 1) := by
      funext t; rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, e1]
    have hval :
        ⟪(p.s.r g * (1 + p.s.x' g) / (p.s.x g * Real.sqrt (1 - p.s.x g ^ 2))) • eVec g, e1⟫ =
          p.s.centerSpeed g * Real.sin g := by
      unfold StripData.centerSpeed StripData.c
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, e1, eVec]
    rwa [hfun, hval] at hproj
  refine antitoneOn_of_deriv_nonpos (convex_Icc (-p.X) p.G) ?_ ?_ ?_
  · intro g hg
    exact (hd1 g hg).continuousAt.continuousWithinAt
  · intro g hg
    exact (hd1 g (interior_subset hg)).differentiableAt.differentiableWithinAt
  · intro g hg
    have hgi : g ∈ Icc (-p.X) p.G := interior_subset hg
    have hmem : g ∈ Icc p.s.lo p.s.hi := hsub hgi
    rw [(hd1 g hgi).deriv]
    have hspd : 0 < p.s.centerSpeed g := p.s.centerSpeed_pos hmem
    have hsin_neg : Real.sin g < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt
        (by linarith [hgi.2, hp.hG_icc.2])
        (by linarith [hgi.1, hp.hX_ioo.2, Real.pi_gt_three])
    exact (mul_neg_of_pos_of_neg hspd hsin_neg).le

/-- 起点圆半径上界：`p.s.r (-p.X) < 0.846`。 -/
theorem strip_r_start_lt (p : Plan) : p.s.r (-p.X) < 0.846 := by
  have hr := (DT.Lean20N.init_center_params p.ideal).1
  rw [hr]
  have hX_lt : p.X < 0.7395 := p.pars.hX_bounds.2
  have hx_gt : (0.875 : ℝ) < p.s.x (-p.X) := p.ideal.sel.a.ix.1
  have hx_pos : 0 < p.s.x (-p.X) := by linarith
  exact (div_lt_iff₀ hx_pos).mpr (by linarith)

/-- 起点圆心纵坐标严格为负：`p.s.O (-p.X) 1 < 0`。 -/
theorem strip_O1_start_neg (p : Plan) : p.s.O (-p.X) 1 < 0 := by
  have hO := (DT.Lean20N.init_center_params p.ideal).2
  have hlam : 0 < Real.sin p.X - p.s.r (-p.X) * p.s.c (-p.X) :=
    DT.Lean20N.init_center_offset_pos p.ideal
  have hp := p.pars
  have hsin_neg : Real.sin (-p.X) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hp.hX_pos])
      (by linarith [hp.hX_ioo.2, Real.pi_gt_three])
  have hc : p.s.O (-p.X) 1 = (Real.sin p.X - p.s.r (-p.X) * p.s.c (-p.X)) * Real.sin (-p.X) := by
    rw [hO]
    simp [eVec]
  rw [hc]
  exact mul_neg_of_pos_of_neg hlam hsin_neg

/-- 由 `b.oy` 与 `Lean20O.ideal_switch0_center_order` 得末圆心纵坐标下界：`-0.32147 < p.s.O p.G 1`。 -/
theorem strip_O1_G_gt (p : Plan) (b : p.Bounds) : -0.32147 < p.s.O p.G 1 := by
  obtain ⟨heq, hpos⟩ := DT.Lean20O.ideal_switch0_center_order p.ideal
  have hp := p.pars
  have hsin_neg : Real.sin p.G < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt
      (by linarith [hp.hG_icc.2])
      (by linarith [hp.hG_icc.1, Real.pi_gt_three])
  have hc : p.O 1 - p.s.O p.G 1 =
      (p.s.r p.G * p.s.c p.G - switchRadius (p.s.r p.G) (p.s.x p.G) p.B * Real.cos p.B) *
        Real.sin p.G := by
    have h := congrArg (fun q : P => q 1) heq
    simpa [Plan.O, Plan.R, Plan.T, swO, swR, eVec] using h
  have hlt : p.O 1 < p.s.O p.G 1 := by
    have hmul_neg := mul_neg_of_pos_of_neg hpos hsin_neg
    linarith
  linarith [O1_gt p b]

/-- 由 `b.rr` 与 `p.R = p.s.r p.G * p.s.x p.G / sin p.B` 得末圆半径下界：`0.42 < p.s.r p.G`。 -/
theorem strip_r_G_gt (p : Plan) (b : p.Bounds) : 0.42 < p.s.r p.G := by
  have hp := p.pars
  have hsinB_gt : (0.64 : ℝ) < Real.sin p.B := by
    have hmono : Real.sin 0.70 ≤ Real.sin p.B :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
        ⟨by linarith [hp.hB_ioo.1, Real.pi_pos], hp.hB_lt_pi2.le⟩
        hp.hB_ioo.1.le
    linarith [sin_070_gt]
  have hx_lt : p.s.x p.G < 0.89 := p.s.hx_hi p.G hp.hG_mem
  have hx_pos : 0 < p.s.x p.G := p.s.x_pos hp.hG_mem
  have hr_pos : 0 < p.s.r p.G := p.s.hr_pos p.G hp.hG_mem
  have hReq : p.R * Real.sin p.B = p.s.r p.G * p.s.x p.G := by
    change switchRadius (p.s.r p.G) (p.s.x p.G) p.B * Real.sin p.B = p.s.r p.G * p.s.x p.G
    unfold switchRadius
    exact div_mul_cancel₀ _ hp.hsinB_pos.ne'
  nlinarith [R_gt p b, hsinB_gt, hx_lt, hx_pos, hr_pos, hReq, hp.hsinB_pos]

/-- 下轨法向角全程满足 `-3π/4 < g - p.s.angle g < -π/4`。 -/
theorem rail_bot_angle_mem_Ioo (p : Plan) {g : ℝ} (hg : g ∈ Icc (-p.X) p.G) :
    g - p.s.angle g ∈ Ioo (-(3 * π / 4)) (-(π / 4)) := by
  have hp := p.pars
  have hmem : g ∈ Icc p.s.lo p.s.hi := Icc_subset_strip p hg
  have hx_lo : 0.55 < p.s.x g := p.s.hx_lo g hmem
  have hx_hi : p.s.x g < 0.89 := p.s.hx_hi g hmem
  have ha_pos : 0 < p.s.angle g := Real.arcsin_pos.mpr (by linarith)
  have ha_lt_pi2 : p.s.angle g < π / 2 := Real.arcsin_lt_pi_div_two.mpr (by linarith)
  have hsin_a : Real.sin (p.s.angle g) = p.s.x g := p.s.sin_angle hmem
  have ha_lt : p.s.angle g < 1.15 := by
    by_contra! hge
    have hmono : Real.sin 1.15 ≤ Real.sin (p.s.angle g) :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
        ⟨by linarith [Real.pi_pos], ha_lt_pi2.le⟩
        hge
    linarith [sin_115_gt, hsin_a, hx_hi]
  have ha_gt : π / 6 < p.s.angle g := by
    by_contra! hle
    have hmono : Real.sin (p.s.angle g) ≤ Real.sin (π / 6) :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], ha_lt_pi2.le⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        hle
    rw [Real.sin_pi_div_six] at hmono
    linarith [hsin_a, hx_lo]
  have hpi_gt : (3.14 : ℝ) < π := Real.pi_gt_d2
  have hpi_lt : π < 3.15 := Real.pi_lt_d2
  exact ⟨by linarith [hg.1, hp.hX_bounds.2, ha_lt, hpi_gt],
    by linarith [hg.2, hp.hG_icc.2, ha_gt, hpi_lt]⟩

/-- 下轨 `z 0 + z 1` 在 `(-p.X, p.G]` 上严格大于 `-1`，即 `-1 - z 1 < z 0`。 -/
theorem rail_bot_sum_gt_neg_one (p : Plan) {g : ℝ} (hg : g ∈ Ioc (-p.X) p.G) :
    -1 - p.s.rail (-1) g 1 < p.s.rail (-1) g 0 := by
  have hp := p.pars
  have hsub := Icc_subset_strip p
  let f : ℝ → ℝ := fun t => p.s.rail (-1) t 0 + p.s.rail (-1) t 1
  have hdf : ∀ t ∈ Icc (-p.X) p.G,
      HasDerivAt f (p.s.speed (-1) t *
        (Real.cos (t - p.s.angle t) - Real.sin (t - p.s.angle t))) t ∧
      0 < p.s.speed (-1) t * (Real.cos (t - p.s.angle t) - Real.sin (t - p.s.angle t)) := by
    intro t ht
    have hmem : t ∈ Icc p.s.lo p.s.hi := hsub ht
    have hd := p.s.hasDerivAt_rail (σ := -1) (by norm_num) hmem
    have hproj : HasDerivAt (fun u => ⟪p.s.rail (-1) u, e0 + e1⟫)
        ⟪p.s.speed (-1) t • p.s.tangent (-1) t, e0 + e1⟫ t := by
      have h := hd.inner ℝ (hasDerivAt_const t (e0 + e1))
      simpa [inner_zero_right, add_zero] using h
    have hfun : (fun u => ⟪p.s.rail (-1) u, e0 + e1⟫) = f := by
      funext u
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, e0, e1, f]
    have hval : ⟪p.s.speed (-1) t • p.s.tangent (-1) t, e0 + e1⟫ =
        p.s.speed (-1) t * (Real.cos (t - p.s.angle t) - Real.sin (t - p.s.angle t)) := by
      unfold StripData.tangent railTangent StripData.angle
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, e0, e1, rot90, eVec, sub_eq_add_neg]
      ring
    rw [hfun, hval] at hproj
    have hang := rail_bot_angle_mem_Ioo p ht
    set θ := t - p.s.angle t
    have hcos_pos : 0 < Real.cos (θ + π / 4) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hang.1], by linarith [hang.2, Real.pi_pos]⟩
    have htrig : Real.cos (θ + π / 4) = (Real.cos θ - Real.sin θ) * (Real.sqrt 2 / 2) := by
      rw [Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
      ring
    have hdiff_pos : 0 < Real.cos θ - Real.sin θ := by
      have hrt : 0 < Real.sqrt 2 / 2 := by positivity
      nlinarith
    exact ⟨hproj, mul_pos (p.s.speed_pos (by norm_num) hmem) hdiff_pos⟩
  have hmono : StrictMonoOn f (Icc (-p.X) p.G) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (-p.X) p.G)
      (fun t ht => (hdf t ht).1.continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]
    intro t ht
    have h := hdf t (Ioo_subset_Icc_self ht)
    rw [h.1.deriv]
    exact h.2
  have hlt : f (-p.X) < f g :=
    hmono ⟨le_rfl, hp.hXG⟩ ⟨hg.1.le, hg.2⟩ hg.1
  have hf0 : f (-p.X) = -1 := by
    dsimp [f]
    rw [p.ideal.bot]
    simp [centralZ]
  dsimp [f] at hlt
  linarith

/-- 第一段下轨 `p.lower (-p.X)` 的 `coreBand`。 -/
theorem lower_coreBand (p : Plan) (b : p.Bounds) : p.coreBand (ground (p.lower (-p.X))) := by
  rintro z ⟨⟨_, l⟩, ⟨g, hg, heq⟩, rfl⟩
  have hz : _ = p.s.rail (-1) g := congrArg Prod.fst heq.symm
  dsimp only at hz
  rw [hz]
  have hp := p.pars
  have hsub := Icc_subset_strip p
  have hbot_x := (ideal_rail_bot_x_strictMono p.ideal).2 g hg
  have hang := rail_bot_angle_mem_Ioo p hg
  set θ := g - p.s.angle g
  have hrail1 : p.s.rail (-1) g 1 = p.s.O g 1 + p.s.r g * Real.sin θ := by
    simp [StripData.rail, StripData.normal, StripData.normalAngle, eVec, θ, sub_eq_add_neg]
  have hr_anti := strip_r_antitoneOn p
  have hO1_anti := strip_O1_antitoneOn p
  have hr_le : p.s.r g ≤ p.s.r (-p.X) := hr_anti ⟨le_rfl, hp.hXG⟩ hg hg.1
  have hr_ge : p.s.r p.G ≤ p.s.r g := hr_anti hg ⟨hp.hXG, le_rfl⟩ hg.2
  have hO1_ge : p.s.O p.G 1 ≤ p.s.O g 1 := hO1_anti hg ⟨hp.hXG, le_rfl⟩ hg.2
  have hO1_le : p.s.O g 1 ≤ p.s.O (-p.X) 1 := hO1_anti ⟨le_rfl, hp.hXG⟩ hg hg.1
  have hr_pos : 0 < p.s.r g := p.s.hr_pos g (hsub hg)
  have hy_gt : -1.18 < p.s.rail (-1) g 1 := by
    have hsin_ge : -1 ≤ Real.sin θ := Real.neg_one_le_sin θ
    have h1 := strip_O1_G_gt p b
    have h2 := strip_r_start_lt p
    rw [hrail1]
    nlinarith
  have hsin_lt : Real.sin θ < -0.7 := by
    have h1 : Real.sin θ < Real.sin (-(π / 4)) := by
      have hθ_mem : θ ∈ Icc (-(π / 2)) (π / 2) ∨ θ ∈ Icc (-(3 * π / 4)) (-(π / 2)) := by
        by_cases h : -(π / 2) ≤ θ
        · exact .inl ⟨h, by linarith [hang.2, Real.pi_pos]⟩
        · exact .inr ⟨hang.1.le, le_of_not_ge h⟩
      rcases hθ_mem with hm | hm
      · exact Real.strictMonoOn_sin hm ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          hang.2
      · have hsym : Real.sin θ = Real.sin (-π - θ) := by
          conv_rhs => rw [Real.sin_sub, Real.sin_neg, Real.cos_neg, Real.sin_pi, Real.cos_pi]
          ring
        rw [hsym]
        have hm' : -π - θ ∈ Icc (-(π / 2)) (π / 2) :=
          ⟨by linarith [hm.2], by linarith [hm.1, Real.pi_pos]⟩
        have hlt' : -π - θ < -(π / 4) := by linarith [hang.1]
        exact Real.strictMonoOn_sin hm' ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          hlt'
    have hval : Real.sin (-(π / 4)) = -(Real.sqrt 2 / 2) := by
      rw [Real.sin_neg, Real.sin_pi_div_four]
    have hrt : (0.7 : ℝ) < Real.sqrt 2 / 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    linarith
  have hy_lt : p.s.rail (-1) g 1 < -0.29 := by
    have hO1_neg : p.s.O (-p.X) 1 < 0 := strip_O1_start_neg p
    have hrG_gt : 0.42 < p.s.r p.G := strip_r_G_gt p b
    rw [hrail1]
    nlinarith
  refine ⟨?_, hbot_x.1, ?_⟩
  · have hcoord : |p.E 1 - p.s.rail (-1) g 1| ≤ dist p.E (p.s.rail (-1) g) :=
      dist_ge_abs_coord_sub p.E (p.s.rail (-1) g) 1
    have hdiff : p.E 1 - p.s.rail (-1) g 1 ≤ |p.E 1 - p.s.rail (-1) g 1| :=
      le_abs_self _
    linarith [m_term_lt p b, (E1_bounds p b).1, hy_lt, hcoord, hdiff]
  · intro hx0
    have hne : g ≠ -p.X := fun h => hx0 (hbot_x.2.mpr h)
    have hgt : -p.X < g := lt_of_le_of_ne hg.1 hne.symm
    exact ⟨hy_gt, by linarith [hy_lt], rail_bot_sum_gt_neg_one p ⟨hgt, hg.2⟩⟩

/-! ## 5. 主定理：`p.primaryBand` -/

/-- 由 `p.Bounds` 直接推出整个 `p.primaryBand`（无需额外 `p.Data` 或整体不等式）。 -/
theorem primaryBand_of_bounds (p : Plan) (b : p.Bounds) : p.primaryBand := by
  intro z hz
  obtain ⟨⟨q, l⟩, hq, rfl⟩ := hz
  rcases hq with (hc | hu) | hl
  · exact central_coreBand p b q ⟨(q, l), hc, rfl⟩
  · exact upper_coreBand p b q ⟨(q, l), hu, rfl⟩
  · exact lower_coreBand p b q ⟨(q, l), hl, rfl⟩

/-- 由 `p.Data` 直接推出整个 `p.primaryBand`。 -/
theorem primaryBand_of_data (p : Plan) (a : p.Data) : p.primaryBand :=
  primaryBand_of_bounds p (p.bounds a)

#print axioms central_coreBand
#print axioms upper_coreBand
#print axioms strip_r_antitoneOn
#print axioms strip_O1_antitoneOn
#print axioms strip_r_start_lt
#print axioms strip_O1_start_neg
#print axioms strip_O1_G_gt
#print axioms strip_r_G_gt
#print axioms rail_bot_angle_mem_Ioo
#print axioms rail_bot_sum_gt_neg_one
#print axioms lower_coreBand
#print axioms primaryBand_of_bounds
#print axioms primaryBand_of_data

end
end DT.Lean21C
