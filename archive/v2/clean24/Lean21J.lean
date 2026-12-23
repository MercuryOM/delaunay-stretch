import Bounds20

/-!
# Lean21J：第 0 换向圆对中央弧与第 1 换向圆对 `primary` 的严格空性

命名空间：`DT.Lean21J`
交付范围：仅写入 `scratch/Lean21J`（无 `sorry`、`admit`、`native_decide`、新增公理）。

## 证明概要（仅需 `b : p.Bounds`，无需 `a : p.Data`）

1. **`clear_zero_central`：`p.clear 0 (ground p.central)`**
   对任意 `u ∈ [0, 1]`，记 `θ = π / 2 - 2 * p.X * u ∈ [0.09, π / 2]`，
   `z = centralArcPt p.X u = (cos θ, sin θ)`。
   利用 `cos θ ≤ 1` 与 `sin θ ≥ sin 0.09 ≥ 0.09 - 0.09^3 / 6 > 0.089`，结合 `b.ox, b.oy, b.rr`
   （`p.O 0 > 0`、`p.O 1 < 0`），直接由内积上界得：
   `dist p.O z ^ 2 = p.O 0 ^ 2 + p.O 1 ^ 2 + 1 - 2 * (p.O 0 * cos θ + p.O 1 * sin θ) > p.R ^ 2`
   （距离裕度 > `0.05`）。

2. **第 1 换向圆的严格坐标包围（直接复用 `DT.Lean20C.scale_tight_of_ideal`）**
   无需 `a : p.Data` 即可得到 `0.037042626 < p.k < 0.037042637`。
   结合 `simIter_formula`：
   - `p.pt 1 p.O 0 = p.E 0 + p.k * (p.O 0 - p.E 0)`
   - `p.pt 1 p.O 1 = p.E 1 + p.k * (p.E 1 - p.O 1)`
   配合 `b.ex, b.ey, b.ox, b.oy, b.rr` 严格推出：
   - `p.pt 1 p.O 1 + p.k * p.R < -0.0761027`
   - `1.0188 < p.pt 1 p.O 0 - p.k * p.R`

3. **`clear_one_primary`：`p.clear 1 (ground p.primary)`**
   分三片用水平/竖直分离线直接闭合，零投影、零近似：
   - **中央弧 `p.central`**：`z 1 = sin θ ≥ 0 > -0.0761027 > p.pt 1 p.O 1 + p.k * p.R`。
   - **第一段上轨 `p.upper (-p.X)`**：由 `DT.Lean20M.ideal_rail_top_y_strictAnti` 得
     `s.rail 1 g 1 ≥ p.T 1 ≥ -0.07584167 > -0.0761027 > p.pt 1 p.O 1 + p.k * p.R`
     （裕度 > `2.6e-4`）。
   - **第一段下轨 `p.lower (-p.X)`**：由 `DT.Lean20M.ideal_rail_bot_x_strictMono` 与
     `switch_entry_B_eq`（`p.bot = p.O + p.R • unitVec (p.G - p.B)`）得
     `s.rail (-1) g 0 ≤ p.bot 0 = p.O 0 + p.R * cos (p.B - p.G) < 0.87 < 1.0188 < p.pt 1 p.O 0 - p.k * p.R`
     （裕度 > `0.14`）。
-/

open Real Set Filter Topology DT DT.Layer20 DT.Path19 DT.Lean20M DT.Anchored19 DT.Lean13E
open scoped RealInnerProductSpace Classical

namespace DT.Lean21J
noncomputable section

/-! ## 1. 初等三角与欧氏距离辅助引理 -/

private theorem nonneg_of_deriv_nonneg_on_Ici (f f' : ℝ → ℝ)
    (h0 : f 0 = 0) (hd : ∀ u, HasDerivAt f (f' u) u) (hp : ∀ u, 0 ≤ u → 0 ≤ f' u)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have hm : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun y _ => (hd y).continuousAt.continuousWithinAt)
    (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
    (fun y hy => by rw [(hd y).deriv]; exact hp y (interior_subset hy))
  linarith [hm (show (0 : ℝ) ∈ Ici 0 by simp) ht ht]

private theorem sin_le_self_of_nonneg {t : ℝ} (ht : 0 ≤ t) : Real.sin t ≤ t := by
  have h := nonneg_of_deriv_nonneg_on_Ici (fun y => y - Real.sin y) (fun y => 1 - Real.cos y)
    (by simp)
    (fun y => (hasDerivAt_id y).sub (Real.hasDerivAt_sin y))
    (fun y _ => by linarith [Real.cos_le_one y])
    ht
  linarith

private theorem cos_ge_quad_of_nonneg {t : ℝ} (ht : 0 ≤ t) : 1 - t ^ 2 / 2 ≤ Real.cos t := by
  have h := nonneg_of_deriv_nonneg_on_Ici
    (fun y => Real.cos y - (1 - y ^ 2 / 2))
    (fun y => y - Real.sin y)
    (by simp)
    (fun y => by
      have hd := (Real.hasDerivAt_cos y).sub
        ((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2))
      exact (show -Real.sin y - (0 - (2 : ℕ) * y ^ (2 - 1) / 2) = y - Real.sin y by
        norm_num; ring) ▸ hd)
    (fun y hy => by linarith [sin_le_self_of_nonneg hy])
    ht
  linarith

private theorem sin_ge_cubic_of_nonneg {t : ℝ} (ht : 0 ≤ t) : t - t ^ 3 / 6 ≤ Real.sin t := by
  have h := nonneg_of_deriv_nonneg_on_Ici
    (fun y => Real.sin y - (y - y ^ 3 / 6))
    (fun y => Real.cos y - (1 - y ^ 2 / 2))
    (by simp)
    (fun y => by
      have hd := (Real.hasDerivAt_sin y).sub
        ((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6))
      exact (show Real.cos y - (1 - (3 : ℕ) * y ^ (3 - 1) / 6) =
        Real.cos y - (1 - y ^ 2 / 2) by norm_num; ring) ▸ hd)
    (fun y hy => by linarith [cos_ge_quad_of_nonneg hy])
    ht
  linarith

private theorem cos_le_quartic_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  have h := nonneg_of_deriv_nonneg_on_Ici
    (fun y => (1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y)
    (fun y => Real.sin y - (y - y ^ 3 / 6))
    (by simp)
    (fun y => by
      have hd := (((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)).add
        ((hasDerivAt_pow 4 y).div_const 24)).sub (Real.hasDerivAt_cos y)
      exact (show (0 - (2 : ℕ) * y ^ (2 - 1) / 2 + (4 : ℕ) * y ^ (4 - 1) / 24) - (-Real.sin y) =
        Real.sin y - (y - y ^ 3 / 6) by norm_num; ring) ▸ hd)
    (fun y hy => by linarith [sin_ge_cubic_of_nonneg hy])
    ht
  linarith

private theorem dist_sq_coords (a b : P) :
    dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
  rw [dist_eq_norm, norm2]
  simp only [PiLp.sub_apply]
  ring

private theorem lt_dist_of_lt_sub_one {a b : P} {r : ℝ} (hr : 0 ≤ r) (h : r < b 1 - a 1) :
    r < dist a b := by
  have hsq : r ^ 2 < dist a b ^ 2 := by
    rw [dist_sq_coords]
    nlinarith [sq_nonneg (a 0 - b 0)]
  nlinarith [dist_nonneg (x := a) (y := b)]

private theorem lt_dist_of_lt_sub_zero {a b : P} {r : ℝ} (hr : 0 ≤ r) (h : r < a 0 - b 0) :
    r < dist a b := by
  have hsq : r ^ 2 < dist a b ^ 2 := by
    rw [dist_sq_coords]
    nlinarith [sq_nonneg (a 1 - b 1)]
  nlinarith [dist_nonneg (x := a) (y := b)]

/-! ## 2. 第 1 换向圆坐标与半径的严格包围（仅需 `b : p.Bounds`） -/

private theorem pt_one_coords (p : Plan) (z : P) :
    p.pt 1 z 0 = p.E 0 + p.k * (z 0 - p.E 0) ∧
    p.pt 1 z 1 = p.E 1 + p.k * (p.E 1 - z 1) := by
  unfold Plan.pt
  rw [simIter_formula]
  simp only [show (1 : ℕ) % 2 ≠ 0 by decide, ↓reduceIte, pow_one,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    conjY_apply_zero, conjY_apply_one, PiLp.sub_apply]
  exact ⟨trivial, by ring⟩

private theorem centralArc_angle_mem (p : Plan) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Real.pi / 2 - 2 * p.X * u ∈ Icc (0.09 : ℝ) (Real.pi / 2) := by
  have hX := p.pars.hX_bounds
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  refine ⟨?_, ?_⟩
  · have hmul : p.X * u ≤ 0.7395 := by nlinarith [hu.2, hX.1, hX.2]
    linarith [hpi, hmul]
  · nlinarith [hu.1, hX.1]

private theorem O1_y_add_r1_lt (p : Plan) (b : p.Bounds) :
    p.pt 1 p.O 1 + p.k * p.R < -0.0761027 := by
  have hk : (0.037042626 : ℝ) < p.k ∧ p.k < (0.037042637 : ℝ) :=
    DT.Lean20C.scale_tight_of_ideal p.ideal
  have hE1 := b.ey
  have hO1 := b.oy
  have hR := b.rr
  norm_num [DT.Lean20D.QBox.mem, DT.Lean20D.E1Box, DT.Lean20D.OStar1Box, DT.Lean20D.rStarBox]
    at hE1 hO1 hR
  have hcoord := (pt_one_coords p p.O).2
  rw [hcoord]
  have hdiff_nn : 0 ≤ p.E 1 - p.O 1 := by linarith [hE1.1, hO1.2]
  have hdiff_le : p.E 1 - p.O 1 ≤ 21547736 / 10 ^ 8 := by linarith [hE1.2, hO1.1]
  have hk_le : p.k ≤ 37042637 / 10 ^ 9 := by linarith [hk.2]
  have hR_nn : 0 ≤ p.R := by linarith [hR.1]
  have hR_le : p.R ≤ 59134631 / 10 ^ 8 := by linarith [hR.2]
  have hterm1 : p.k * (p.E 1 - p.O 1) ≤ (37042637 / 10 ^ 9 : ℝ) * (21547736 / 10 ^ 8) :=
    mul_le_mul hk_le hdiff_le hdiff_nn (by norm_num)
  have hterm2 : p.k * p.R ≤ (37042637 / 10 ^ 9 : ℝ) * (59134631 / 10 ^ 8) :=
    mul_le_mul hk_le hR_le hR_nn (by norm_num)
  linarith [hE1.2, hterm1, hterm2]

private theorem O1_x_sub_r1_gt (p : Plan) (b : p.Bounds) :
    (1.0188 : ℝ) < p.pt 1 p.O 0 - p.k * p.R := by
  have hk : (0.037042626 : ℝ) < p.k ∧ p.k < (0.037042637 : ℝ) :=
    DT.Lean20C.scale_tight_of_ideal p.ideal
  have hE0 := b.ex
  have hO0 := b.ox
  have hR := b.rr
  norm_num [DT.Lean20D.QBox.mem, DT.Lean20D.E0Box, DT.Lean20D.OStar0Box, DT.Lean20D.rStarBox]
    at hE0 hO0 hR
  have hcoord := (pt_one_coords p p.O).1
  rw [hcoord]
  have hdiff_ge : -(55215890 / 10 ^ 8 : ℝ) ≤ p.O 0 - p.E 0 := by linarith [hO0.1, hE0.2]
  have hk_le : p.k ≤ 37042637 / 10 ^ 9 := by linarith [hk.2]
  have hR_nn : 0 ≤ p.R := by linarith [hR.1]
  have hR_le : p.R ≤ 59134631 / 10 ^ 8 := by linarith [hR.2]
  have hterm1 : -(37042637 / 10 ^ 9 : ℝ) * (55215890 / 10 ^ 8) ≤ p.k * (p.O 0 - p.E 0) := by
    have h1 : p.k * (p.E 0 - p.O 0) ≤ (37042637 / 10 ^ 9 : ℝ) * (55215890 / 10 ^ 8) :=
      mul_le_mul hk_le (by linarith) (by linarith [hO0.2, hE0.1]) (by norm_num)
    linarith
  have hterm2 : p.k * p.R ≤ (37042637 / 10 ^ 9 : ℝ) * (59134631 / 10 ^ 8) :=
    mul_le_mul hk_le hR_le hR_nn (by norm_num)
  linarith [hE0.1, hterm1, hterm2]

/-! ## 3. 第 0 换向圆对中央弧严格空性 -/

/-- 第 0 换向圆对中央弧 `p.central` 严格空（仅需 `b : p.Bounds`）。 -/
theorem clear_zero_central (p : Plan) (b : p.Bounds) : p.clear 0 (ground p.central) := by
  rintro z ⟨⟨q, l⟩, ⟨u, hu, hql⟩, rfl⟩
  have hq : q = centralArcPt p.X u := by
    simpa using congrArg Prod.fst hql.symm
  subst hq
  simp only [Plan.pt, simIter_zero, pow_zero, one_mul]
  set θ : ℝ := Real.pi / 2 - 2 * p.X * u
  have hθ := centralArc_angle_mem p hu
  have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hsin_ge : (0.089 : ℝ) ≤ Real.sin θ := by
    have hθ_lo : (0.09 : ℝ) ≤ θ := hθ.1
    have hmono : Real.sin (0.09 : ℝ) ≤ Real.sin θ :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_d4]⟩
        ⟨by linarith [Real.pi_pos, hθ_lo], hθ.2⟩
        hθ_lo
    have hcub := sin_ge_cubic_of_nonneg (show (0 : ℝ) ≤ 0.09 by norm_num)
    have hval : (0.089 : ℝ) ≤ 0.09 - (0.09 : ℝ) ^ 3 / 6 := by norm_num
    linarith
  have hO0 := b.ox
  have hO1 := b.oy
  have hR := b.rr
  norm_num [DT.Lean20D.QBox.mem, DT.Lean20D.OStar0Box, DT.Lean20D.OStar1Box, DT.Lean20D.rStarBox]
    at hO0 hO1 hR
  have hdot : p.O 0 * Real.cos θ + p.O 1 * Real.sin θ ≤ p.O 0 + 0.089 * p.O 1 := by
    have h1 : p.O 0 * Real.cos θ ≤ p.O 0 * 1 :=
      mul_le_mul_of_nonneg_left hcos_le (by linarith [hO0.1])
    have h2 : p.O 1 * Real.sin θ ≤ p.O 1 * 0.089 :=
      mul_le_mul_of_nonpos_left hsin_ge (by linarith [hO1.2])
    linarith
  have hsq : p.R ^ 2 < dist p.O (centralArcPt p.X u) ^ 2 := by
    rw [dist_sq_coords]
    have hc0 : centralArcPt p.X u 0 = Real.cos θ := by
      simp [centralArcPt, unitVec, θ]
    have hc1 : centralArcPt p.X u 1 = Real.sin θ := by
      simp [centralArcPt, unitVec, θ]
    rw [hc0, hc1]
    have hpyth := Real.sin_sq_add_cos_sq θ
    nlinarith [hdot, hO0.1, hO0.2, hO1.1, hO1.2, hR.1, hR.2, hpyth]
  nlinarith [dist_nonneg (x := p.O) (y := centralArcPt p.X u), hR.1]

/-! ## 4. 第 1 换向圆对 `p.primary` 三片严格空性 -/

/-- 第 1 换向圆对中央弧 `p.central` 严格空。 -/
theorem clear_one_central (p : Plan) (b : p.Bounds) : p.clear 1 (ground p.central) := by
  have hk_pos : 0 < p.k := p.pars.hk_pos
  have hr1_nn : 0 ≤ p.k ^ 1 * p.R := by
    rw [pow_one]; exact mul_nonneg hk_pos.le p.rpos.le
  have hup := O1_y_add_r1_lt p b
  rintro z ⟨⟨q, l⟩, ⟨u, hu, hql⟩, rfl⟩
  have hq : q = centralArcPt p.X u := by
    simpa using congrArg Prod.fst hql.symm
  subst hq
  have hθ := centralArc_angle_mem p hu
  have hsin_nn : 0 ≤ Real.sin (Real.pi / 2 - 2 * p.X * u) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  have hc1 : centralArcPt p.X u 1 = Real.sin (Real.pi / 2 - 2 * p.X * u) := by
    simp [centralArcPt, unitVec]
  apply lt_dist_of_lt_sub_one hr1_nn
  rw [pow_one, hc1]
  linarith

/-- 第 1 换向圆对第一段上轨 `p.upper (-p.X)` 严格空（上轨纵坐标递减，分离于 `T 1`）。 -/
theorem clear_one_upper (p : Plan) (b : p.Bounds) : p.clear 1 (ground (p.upper (-p.X))) := by
  have hk_pos : 0 < p.k := p.pars.hk_pos
  have hr1_nn : 0 ≤ p.k ^ 1 * p.R := by
    rw [pow_one]; exact mul_nonneg hk_pos.le p.rpos.le
  have hup := O1_y_add_r1_lt p b
  have hT1 := b.ty
  norm_num [DT.Lean20D.QBox.mem, DT.Lean20D.T1Box] at hT1
  have hanti := (DT.Lean20M.ideal_rail_top_y_strictAnti p.ideal).1
  have hG_mem : p.G ∈ Icc (-p.X) p.G := ⟨p.pars.hXG, le_rfl⟩
  rintro z ⟨⟨q, l⟩, ⟨g, hg, hql⟩, rfl⟩
  have hq : q = p.s.rail 1 g := by
    simpa using congrArg Prod.fst hql.symm
  subst hq
  have hge_T : p.T 1 ≤ p.s.rail 1 g 1 := by
    change p.s.rail 1 p.G 1 ≤ p.s.rail 1 g 1
    exact hanti.antitoneOn hg hG_mem hg.2
  apply lt_dist_of_lt_sub_one hr1_nn
  rw [pow_one]
  linarith [hT1.1, hge_T, hup]

/-- 第 1 换向圆对第一段下轨 `p.lower (-p.X)` 严格空（下轨横坐标递增，分离于 `bot 0`）。 -/
theorem clear_one_lower (p : Plan) (b : p.Bounds) : p.clear 1 (ground (p.lower (-p.X))) := by
  have hk_pos : 0 < p.k := p.pars.hk_pos
  have hr1_nn : 0 ≤ p.k ^ 1 * p.R := by
    rw [pow_one]; exact mul_nonneg hk_pos.le p.rpos.le
  have hlo := O1_x_sub_r1_gt p b
  have hO0 := b.ox
  have hR := b.rr
  norm_num [DT.Lean20D.QBox.mem, DT.Lean20D.OStar0Box, DT.Lean20D.rStarBox] at hO0 hR
  have hmono := (DT.Lean20M.ideal_rail_bot_x_strictMono p.ideal).1
  have hG_mem : p.G ∈ Icc (-p.X) p.G := ⟨p.pars.hXG, le_rfl⟩
  -- 精确下门位置：p.bot = p.O + p.R • unitVec (p.G - p.B)
  have hξG : p.s.x p.G ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [p.s.hx_lo p.G p.pars.hG_mem], by linarith [p.s.hx_hi p.G p.pars.hG_mem]⟩
  have hB_eq : p.O + p.R • unitVec (p.G - p.B) = p.bot := by
    change switchCenter (p.s.rail 1 p.G) (switchRadius (p.s.r p.G) (p.s.x p.G) p.B) p.G p.B +
        switchRadius (p.s.r p.G) (p.s.x p.G) p.B • unitVec (p.G - p.B) = p.s.rail (-1) p.G
    rw [p.s.rail_top_eq_stripTop, p.s.rail_bot_eq_stripBot]
    exact switch_entry_B_eq p.pars.hsinB_pos.ne' hξG
  have hbot0_eq : p.bot 0 = p.O 0 + p.R * Real.cos (p.B - p.G) := by
    have h0 := congrArg (fun q : P => q 0) hB_eq.symm
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitVec_zero] at h0
    rw [show p.G - p.B = -(p.B - p.G) by ring, Real.cos_neg] at h0
    exact h0
  have hBG_lo : (0.98 : ℝ) ≤ p.B - p.G := by linarith [p.pars.hB_ioo.1, p.pars.hG_icc.2]
  have hBG_hi : p.B - p.G ≤ (1.01 : ℝ) := by linarith [p.pars.hB_ioo.2, p.pars.hG_icc.1]
  have hcos_le : Real.cos (p.B - p.G) ≤ 0.6 := by
    have hanti : Real.cos (p.B - p.G) ≤ Real.cos (0.98 : ℝ) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
        ⟨by linarith [hBG_lo], by linarith [hBG_hi, Real.pi_gt_three]⟩
        hBG_lo
    have hq := cos_le_quartic_of_nonneg (show (0 : ℝ) ≤ 0.98 by norm_num)
    have hval : (1 : ℝ) - (0.98 : ℝ) ^ 2 / 2 + (0.98 : ℝ) ^ 4 / 24 ≤ 0.6 := by norm_num
    linarith
  have hbot0_lt : p.bot 0 < 0.87 := by
    rw [hbot0_eq]
    have hmul : p.R * Real.cos (p.B - p.G) ≤ p.R * 0.6 :=
      mul_le_mul_of_nonneg_left hcos_le p.rpos.le
    linarith [hO0.2, hR.2, hmul]
  rintro z ⟨⟨q, l⟩, ⟨g, hg, hql⟩, rfl⟩
  have hq : q = p.s.rail (-1) g := by
    simpa using congrArg Prod.fst hql.symm
  subst hq
  have hle_B : p.s.rail (-1) g 0 ≤ p.bot 0 := by
    change p.s.rail (-1) g 0 ≤ p.s.rail (-1) p.G 0
    exact hmono.monotoneOn hg hG_mem hg.2
  apply lt_dist_of_lt_sub_zero hr1_nn
  rw [pow_one]
  linarith [hle_B, hbot0_lt, hlo]

/-- 第 1 换向圆对整个 `p.primary` 严格空（仅需 `b : p.Bounds`）。 -/
theorem clear_one_primary (p : Plan) (b : p.Bounds) : p.clear 1 (ground p.primary) := by
  rintro z ⟨⟨q, l⟩, hmem, rfl⟩
  rcases hmem with (h1 | h2) | h3
  · exact clear_one_central p b q ⟨(q, l), h1, rfl⟩
  · exact clear_one_upper p b q ⟨(q, l), h2, rfl⟩
  · exact clear_one_lower p b q ⟨(q, l), h3, rfl⟩

/-! ## 5. 汇总定理与 `p.Data` 便捷包装 -/

/-- J 组汇总主定理（仅需 `b : p.Bounds`）。 -/
theorem lean21J_main (p : Plan) (b : p.Bounds) :
    p.clear 0 (ground p.central) ∧ p.clear 1 (ground p.primary) :=
  ⟨clear_zero_central p b, clear_one_primary p b⟩

/-- 基于 `a : p.Data` 的 `clear 0 (ground p.central)` 便捷包装。 -/
theorem clear_zero_central_of_data (p : Plan) (a : p.Data) :
    p.clear 0 (ground p.central) :=
  clear_zero_central p (p.bounds a)

/-- 基于 `a : p.Data` 的 `clear 1 (ground p.primary)` 便捷包装。 -/
theorem clear_one_primary_of_data (p : Plan) (a : p.Data) :
    p.clear 1 (ground p.primary) :=
  clear_one_primary p (p.bounds a)

#print axioms clear_zero_central
#print axioms clear_one_central
#print axioms clear_one_upper
#print axioms clear_one_lower
#print axioms clear_one_primary
#print axioms lean21J_main
#print axioms clear_zero_central_of_data
#print axioms clear_one_primary_of_data

end
end DT.Lean21J
