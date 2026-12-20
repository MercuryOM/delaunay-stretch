import Mixed22
import Cxt0Corner
import Lean21I

/-!
# Lean23O: 中央圆弧 `p.central` 对上轨 `p.upper (-p.X)` 与下轨 `p.lower (-p.X)` 的几何封锁

独立命名空间 `DT.Lean23O`，零 `sorry`、零 `admit`、零 `native_decide`、零自定义公理。

主要成果：
1. **无条件完整闭合** `central_lower_tiles`:
   `∀ p : Plan, Tiles p.built p.built.K p.central (p.lower (-p.X))`
   分四支覆盖全部 `(u, g) ∈ [0, 1] × [-p.X, p.G]`：
   - 接缝 `g = -p.X`（`q = centralZ`）：利用 `cos p.X = p.X` 直接给出 `|0 - 2 p.X u| ≤ dist (cArc p.X u) centralZ`；
   - 开弧段 `u ∈ [0, 1), g ∈ (-p.X, p.G]`：`unit_circle_four`（见证点 `centralC p.X` 与 `zCorner`），纯代数 3 行证得全部符号；
   - 右端点 `u = 1, g ∈ (-p.X, p.G)`：`SameStrip.strip_stop_diff_rail` + `support_swap`（利用 `⟪n_bot(g), C - q_bot(g)⟫ < 0`）；
   - 角点 `(u, g) = (1, p.G)`（`C × p.bot`）：`Four p.built.K (centralC p.X) p.bot`（见证点 `p.T` 与 `zCorner`）。
2. **中央弧 × 上轨** `p.central × p.upper (-p.X)`：
   - 无条件闭合接缝 `g = -p.X`（`u = 1` 精确重合；`u ∈ [0, 1)` 由 `circleArcTag .center` 给出 `rightTag`）；
   - 无条件闭合单位圆切线封锁区 `u ∈ [0, 3/4]` × `g ∈ [-p.X, p.G]`（一般切线 `Four` 引理 `unit_circle_four_of_inner_lt_one` + 仅由 `p.T`、`centralC p.X` 坐标界推出 `⟪cArc p.X u, q⟫ < 1`）；
   - 条件闭合完整 `u ∈ [0, 113/128]`（仅需上轨法线角上界 `r + p.s.angle r ≤ 0.34`）与角区 `u ∈ [113/128, 1)`（复用 `Cxt0Corner.cxt0_wide_c_corner` 与保护射线 `p.rc`，仅需 `0.27 ≤ r + p.s.angle r ≤ 0.34`）；
   - 条件闭合 `u = 1, g ∈ (-p.X, p.G)`（`SameStrip.strip_stop_upper_rail` 搭配 `p.rt` 保护点）及单角点 `(C, p.T)`（`Four` 见证 `(p.s.rail 1 g_mid, zCorner)`），总装为 `Tiles p.built p.built.K p.central (p.upper (-p.X))`。
-/

open Real Set Filter Topology DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open scoped RealInnerProductSpace Classical

namespace DT.Lean23O
noncomputable section

/-! ## 第一部分：`p.built.K` 归属、全局单位圆空性与 `Agrees` 辅助引理 -/

section Helpers
variable (p : Plan)

lemma zCorner_eq_centralZ : zCorner = centralZ := by
  ext i
  fin_cases i <;> simp [zCorner, centralZ, vec2]

lemma cArc_eq_centralArcPt (u : ℝ) : cArc p.X u = centralArcPt p.X u :=
  (centralArcPt_eq_cArc p.X u).symm

lemma cCorner_eq_centralC : cCorner p.X = centralC p.X := by
  rw [cCorner, cArc_eq_centralArcPt, centralArcPt_one]

lemma built_Core_sub_K : p.Core ⊆ p.built.K :=
  fun _ hz => Or.inl (Or.inl (Or.inl hz))

lemma built_norm_sq_ge_one {z : P} (hz : z ∈ p.built.K) : 1 ≤ ‖z‖ ^ 2 := by
  have h := (p.built.global_empty_all .center).1 z hz
  change p.built.F_c.r ≤ dist p.built.F_c.center z at h
  rw [p.built.hc_center, p.built.hc_r, dist_zero_left] at h
  nlinarith [norm_nonneg z]

lemma cArc_mem_K {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : cArc p.X u ∈ p.built.K := by
  apply built_Core_sub_K p
  apply p.corners_in
  exact Or.inr ⟨u, hu, rfl⟩

lemma centralC_mem_K : centralC p.X ∈ p.built.K := by
  rw [← cCorner_eq_centralC, cCorner]
  exact cArc_mem_K p ⟨zero_le_one, le_rfl⟩

lemma zCorner_mem_K : zCorner ∈ p.built.K := by
  apply built_Core_sub_K p
  apply p.corners_in
  exact Or.inl rfl

lemma centralZ_mem_K : centralZ ∈ p.built.K := by
  rw [← zCorner_eq_centralZ]
  exact zCorner_mem_K p

lemma upper_mem_K {g : ℝ} (hg : g ∈ Icc (-p.X) p.G) : p.s.rail 1 g ∈ p.built.K := by
  apply built_Core_sub_K p
  exact ⟨(p.s.rail 1 g, p.u g), Or.inl (Or.inl (Or.inr ⟨g, hg, rfl⟩)), rfl⟩

lemma lower_mem_K {g : ℝ} (hg : g ∈ Icc (-p.X) p.G) : p.s.rail (-1) g ∈ p.built.K := by
  apply built_Core_sub_K p
  exact ⟨(p.s.rail (-1) g, p.v g), Or.inl (Or.inr ⟨g, hg, rfl⟩), rfl⟩

lemma T_mem_K : p.T ∈ p.built.K :=
  upper_mem_K p ⟨p.pars.hXG, le_rfl⟩

lemma bot_mem_K : p.bot ∈ p.built.K :=
  lower_mem_K p ⟨p.pars.hXG, le_rfl⟩

lemma cRayDir_eq_unitVec : cRayDir = unitVec 0.21 := by
  ext i
  fin_cases i <;> simp [cRayDir, unitVec]

lemma cRay_mem_K (i : ℕ) :
    cCorner p.X + (cRayFirstRad * (1 / 1.18 : ℝ) ^ i) • cRayDir ∈ p.built.K := by
  apply built_Core_sub_K p
  refine ⟨guard (centralC p.X, 2 * p.X) 0.21 0.04 coeffC i, ?_, ?_⟩
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr ⟨i, rfl⟩)))))
  · change guardRayPt (centralC p.X) 0.21 0.04 1.18 i = _
    rw [guardRayPt, cCorner_eq_centralC, cRayDir_eq_unitVec, cRayFirstRad]
    congr 2
    rw [one_div, inv_pow]

lemma rt0_mem_K : p.T + (0.18 : ℝ) • unitVec 0.688 ∈ p.built.K := by
  apply built_Core_sub_K p
  refine ⟨guard p.topSite 0.688 0.18 coeffT 0, ?_, ?_⟩
  · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨0, rfl⟩)))
  · unfold DT.Layer20.guard Plan.topSite
    simp [guardRayPt]

lemma agrees_of_support_false {x y : Site}
    (h : ∀ s v, Support p.built.K x.1 y.1 s v → False) :
    Agrees p.built p.built.K x y :=
  fun s v hs _ => (h s v hs).elim

lemma agrees_of_four_left {x y : Site} (hf : Four p.built.K x.1 y.1) :
    Agrees p.built p.built.K x y :=
  agrees_of_support_false p (fun _ _ hs => excludes_four hs hf)

lemma agrees_of_four_right {x y : Site} (hf : Four p.built.K y.1 x.1) :
    Agrees p.built p.built.K x y :=
  agrees_of_support_false p (fun _ _ hs => excludes_four (support_swap hs) hf)

lemma agrees_of_dist_ge {x y : Site} (h : |y.2 - x.2| ≤ dist x.1 y.1) :
    Agrees p.built p.built.K x y :=
  fun _ _ _ hgap => (not_lt_of_ge h hgap).elim

lemma agrees_same_point {x y : Site} (h1 : x.1 = y.1) (h2 : x.2 = y.2) :
    Agrees p.built p.built.K x y :=
  agrees_of_dist_ge p (by rw [h1, h2, sub_self, abs_zero, dist_self])

lemma plan_bounds : p.Bounds := (layout p).numbers

lemma centralC_norm_sq : ‖centralC p.X‖ ^ 2 = 1 := by
  rw [← cCorner_eq_centralC]; exact norm_cCorner_sq p.X

lemma norm_sq_eq_coords (z : P) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [norm2]; ring

end Helpers

/-! ## 第二部分：纯解析单位圆 `Four` 与切线封锁引理（零数值依赖） -/

/-- 若 `‖p‖² = 1`、`1 < ‖q‖²`、`p 0 ≥ 0`、`q 0 > 0`、`q 1 < p 1` 且 `-1 < p 1`，
    则 `turn p q zCorner < 0`。 -/
theorem turn_unit_zCorner_neg {p q : P}
    (hp : ‖p‖ ^ 2 = 1) (hq : 1 < ‖q‖ ^ 2)
    (hp0 : 0 ≤ p 0) (hp1_gt : -1 < p 1) (hq0 : 0 < q 0) (hy : q 1 < p 1) :
    turn p q zCorner < 0 := by
  rw [norm_sq_eq_coords] at hp hq
  have h1 : p 0 * (q 1 + 1) < q 0 * (p 1 + 1) := by
    by_cases hq1 : q 1 + 1 ≤ 0
    · have lhs : p 0 * (q 1 + 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp0 hq1
      have rhs : 0 < q 0 * (p 1 + 1) := mul_pos hq0 (by linarith)
      linarith
    · push Not at hq1
      have hp0_sq : p 0 ^ 2 = (1 - p 1) * (1 + p 1) := by linarith
      have hq0_sq : (1 - q 1) * (1 + q 1) < q 0 ^ 2 := by linarith
      have hcmp : (1 - p 1) * (1 + q 1) < (1 - q 1) * (1 + p 1) := by linarith
      have hp1p : 0 < 1 + p 1 := by linarith
      have hsq : (p 0 * (q 1 + 1)) ^ 2 < (q 0 * (p 1 + 1)) ^ 2 := by
        have e1 : (p 0 * (q 1 + 1)) ^ 2 = ((1 - p 1) * (1 + q 1)) * ((1 + p 1) * (1 + q 1)) := by
          rw [mul_pow, hp0_sq]; ring
        have e2 : (1 - q 1) * (1 + q 1) * (1 + p 1) ^ 2 < (q 0 * (p 1 + 1)) ^ 2 := by
          rw [mul_pow]
          have : 0 < (p 1 + 1) ^ 2 := sq_pos_of_pos (by linarith : 0 < p 1 + 1)
          nlinarith
        have e3 : ((1 - p 1) * (1 + q 1)) * ((1 + p 1) * (1 + q 1)) <
            (1 - q 1) * (1 + q 1) * (1 + p 1) ^ 2 := by
          have hpos : 0 < (1 + p 1) * (1 + q 1) := mul_pos hp1p (by linarith)
          nlinarith
        linarith
      nlinarith [mul_nonneg hp0 hq1.le, mul_pos hq0 (show 0 < p 1 + 1 by linarith)]
  have hturn : turn p q zCorner = p 0 * (q 1 + 1) - q 0 * (p 1 + 1) := by
    unfold turn zCorner
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  linarith

/-- 同单位圆版：若 `‖p‖² = ‖a‖² = 1`、`p 0 ≥ 0`、`a 0 > 0`、`a 1 < p 1` 且 `-1 < p 1`，则 `turn p a zCorner < 0`。 -/
theorem turn_unit_zCorner_neg_of_eq {p a : P}
    (hp : ‖p‖ ^ 2 = 1) (ha : ‖a‖ ^ 2 = 1)
    (hp0 : 0 ≤ p 0) (hp1_gt : -1 < p 1) (ha0 : 0 < a 0) (hy : a 1 < p 1) :
    turn p a zCorner < 0 := by
  rw [norm_sq_eq_coords] at hp ha
  have h1 : p 0 * (a 1 + 1) < a 0 * (p 1 + 1) := by
    by_cases ha1 : a 1 + 1 ≤ 0
    · have lhs : p 0 * (a 1 + 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp0 ha1
      have rhs : 0 < a 0 * (p 1 + 1) := mul_pos ha0 (by linarith)
      linarith
    · push Not at ha1
      have hp0_sq : p 0 ^ 2 = (1 - p 1) * (1 + p 1) := by linarith
      have ha0_sq : a 0 ^ 2 = (1 - a 1) * (1 + a 1) := by linarith
      have hcmp : (1 - p 1) * (1 + a 1) < (1 - a 1) * (1 + p 1) := by linarith
      have hp1p : 0 < 1 + p 1 := by linarith
      have hsq : (p 0 * (a 1 + 1)) ^ 2 < (a 0 * (p 1 + 1)) ^ 2 := by
        have e1 : (p 0 * (a 1 + 1)) ^ 2 = ((1 - p 1) * (1 + a 1)) * ((1 + p 1) * (1 + a 1)) := by
          rw [mul_pow, hp0_sq]; ring
        have e2 : (a 0 * (p 1 + 1)) ^ 2 = ((1 - a 1) * (1 + p 1)) * ((1 + p 1) * (1 + a 1)) := by
          rw [mul_pow, ha0_sq]; ring
        have hpos : 0 < (1 + p 1) * (1 + a 1) := mul_pos hp1p (by linarith)
        nlinarith
      nlinarith [mul_nonneg hp0 ha1.le, mul_pos ha0 (show 0 < p 1 + 1 by linarith)]
  have hturn : turn p a zCorner = p 0 * (a 1 + 1) - a 0 * (p 1 + 1) := by
    unfold turn zCorner
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  linarith

/-- 纯代数两正项和：`p` 在 `C` 左上、`q` 在 `C` 左下时，`0 < turn p q C`。 -/
theorem turn_cArc_lower_C_pos {p q C : P}
    (hpC0 : p 0 < C 0) (hCp1 : C 1 < p 1) (hqC0 : q 0 < C 0) (hqC1 : q 1 < C 1) :
    0 < turn p q C := by
  have hid : turn p q C = (C 0 - p 0) * (C 1 - q 1) + (p 1 - C 1) * (C 0 - q 0) := by
    unfold turn; ring
  rw [hid]
  nlinarith

/-- 纯代数两正项和：`q` 在 `C` 左下、`qt` 在 `C` 右下时，`0 < turn C q qt`。 -/
theorem turn_C_lower_upper_pos {C q qt : P}
    (hqC0 : q 0 < C 0) (hqC1 : q 1 < C 1) (hCqt0 : C 0 < qt 0) (hqtC1 : qt 1 < C 1) :
    0 < turn C q qt := by
  have hid : turn C q qt = (C 0 - q 0) * (C 1 - qt 1) + (C 1 - q 1) * (qt 0 - C 0) := by
    unfold turn; ring
  rw [hid]
  nlinarith

/-- `cArc X u` 的坐标恒等式：`cArc X u 0 = sin (2 X u)`，`cArc X u 1 = cos (2 X u)`。 -/
lemma cArc_zero (X u : ℝ) : cArc X u 0 = Real.sin (2 * X * u) := by
  simp [cArc, Real.cos_pi_div_two_sub]

lemma cArc_one (X u : ℝ) : cArc X u 1 = Real.cos (2 * X * u) := by
  simp [cArc, Real.sin_pi_div_two_sub]

lemma cArc_x_nonneg {X u : ℝ} (hX0 : 0 < X) (hXw : 2 * X < Real.pi)
    (hu : u ∈ Icc (0 : ℝ) 1) : 0 ≤ cArc X u 0 := by
  rw [cArc_zero]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hu.1]) (by nlinarith [hu.2])

lemma cArc_x_pos {X u : ℝ} (hX0 : 0 < X) (hXw : 2 * X < Real.pi)
    (hu : u ∈ Ioc (0 : ℝ) 1) : 0 < cArc X u 0 := by
  rw [cArc_zero]
  exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hu.1]) (by nlinarith [hu.2])

lemma cArc_x_lt_centralC {X u : ℝ} (hX0 : 0 < X) (hX_pi2 : 2 * X ≤ Real.pi / 2)
    (hu : u ∈ Ico (0 : ℝ) 1) : cArc X u 0 < centralC X 0 := by
  rw [cArc_zero]
  have hC0 : centralC X 0 = Real.sin (2 * X) := by
    simp [centralC, unitVec, Real.cos_pi_div_two_sub]
  rw [hC0]
  exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (by nlinarith [hu.1, Real.pi_pos]) hX_pi2 (by nlinarith [hu.2])

lemma cArc_y_gt_centralC {X u : ℝ} (hX0 : 0 < X) (hXw : 2 * X < Real.pi)
    (hu : u ∈ Ico (0 : ℝ) 1) : centralC X 1 < cArc X u 1 := by
  rw [cArc_one]
  have hC1 : centralC X 1 = Real.cos (2 * X) := by
    simp [centralC, unitVec, Real.sin_pi_div_two_sub]
  rw [hC1]
  exact Real.strictAntiOn_cos
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    ⟨by linarith, by linarith⟩
    (by nlinarith [hu.2])

lemma cArc_y_ge_centralC {X u : ℝ} (hX0 : 0 < X) (hXw : 2 * X < Real.pi)
    (hu : u ∈ Icc (0 : ℝ) 1) : centralC X 1 ≤ cArc X u 1 := by
  rcases hu.2.eq_or_lt with rfl | hlt
  · simp [cArc_one, centralC, unitVec, Real.sin_pi_div_two_sub]
  · exact (cArc_y_gt_centralC hX0 hXw ⟨hu.1, hlt⟩).le

/-- **单位圆切线封锁主定理**：
    只要 `u ∈ [0, 1)`、`q` 严格在单位圆外（`1 < ‖q‖²`）、位于右半平面且低于 `cArc p.X u`，
    并且 **`⟪cArc p.X u, q⟫ < 1`**，则存在 `u' ∈ (u, 1]` 使得 `Four p.built.K (cArc p.X u) q`
    （见证点 `cArc p.X u'` 与 `zCorner`）。 -/
theorem unit_circle_four_of_inner_lt_one (p : Plan) {u : ℝ} {q : P}
    (hu : u ∈ Ico (0 : ℝ) 1)
    (hq_norm : 1 < ‖q‖ ^ 2) (hq0 : 0 < q 0) (hq1 : q 1 < cArc p.X u 1)
    (hinner : ⟪cArc p.X u, q⟫ < 1) :
    Four p.built.K (cArc p.X u) q := by
  let a0 := cArc p.X u
  let φ : ℝ → ℝ := fun t => turn a0 q (cArc p.X t)
  have hX0 : 0 < p.X := p.pars.hX_pos
  have hXw : 2 * p.X < Real.pi := p.pars.hX_width
  have hφ_eq : ∀ t, φ t = (q 0 - a0 0) * (Real.cos (2 * p.X * t) - a0 1) -
      (q 1 - a0 1) * (Real.sin (2 * p.X * t) - a0 0) := by
    intro t; simp only [φ, turn, cArc_zero, cArc_one, a0]
  have hd : HasDerivAt φ
      ((q 0 - a0 0) * (-(2 * p.X) * Real.sin (2 * p.X * u)) -
       (q 1 - a0 1) * ((2 * p.X) * Real.cos (2 * p.X * u))) u := by
    have hfun : φ = fun t => (q 0 - a0 0) * (Real.cos (2 * p.X * t) - a0 1) -
        (q 1 - a0 1) * (Real.sin (2 * p.X * t) - a0 0) := funext hφ_eq
    rw [hfun]
    have hlin : HasDerivAt (fun t : ℝ => 2 * p.X * t) (2 * p.X) u := by
      simpa using (hasDerivAt_id u).const_mul (2 * p.X)
    have hcos : HasDerivAt (fun t => Real.cos (2 * p.X * t) - a0 1)
        (-Real.sin (2 * p.X * u) * (2 * p.X)) u :=
      (Real.hasDerivAt_cos (2 * p.X * u)).comp u hlin |>.sub_const _
    have hsin : HasDerivAt (fun t => Real.sin (2 * p.X * t) - a0 0)
        (Real.cos (2 * p.X * u) * (2 * p.X)) u :=
      (Real.hasDerivAt_sin (2 * p.X * u)).comp u hlin |>.sub_const _
    convert (hcos.const_mul (q 0 - a0 0)).sub (hsin.const_mul (q 1 - a0 1)) using 1
    ring
  have hd_val : (q 0 - a0 0) * (-(2 * p.X) * Real.sin (2 * p.X * u)) -
      (q 1 - a0 1) * ((2 * p.X) * Real.cos (2 * p.X * u)) =
      2 * p.X * (1 - ⟪a0, q⟫) := by
    rw [dot2]
    have h0 : a0 0 = Real.sin (2 * p.X * u) := cArc_zero p.X u
    have h1 : a0 1 = Real.cos (2 * p.X * u) := cArc_one p.X u
    have hsc := Real.sin_sq_add_cos_sq (2 * p.X * u)
    rw [h0, h1]
    nlinarith
  rw [hd_val] at hd
  have hd_pos : 0 < 2 * p.X * (1 - ⟪a0, q⟫) := mul_pos (by linarith) (by linarith)
  have hφu : φ u = 0 := by unfold φ turn; ring
  have hslope : Tendsto (slope φ u) (𝓝[>] u) (𝓝 (2 * p.X * (1 - ⟪a0, q⟫))) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono u (fun _ ht => ne_of_gt (mem_Ioi.mp ht)))
  have hev_pos : ∀ᶠ t in 𝓝[>] u, 0 < slope φ u t :=
    hslope.eventually (lt_mem_nhds hd_pos)
  have hev_lt : ∀ᶠ t in 𝓝[>] u, t < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds hu.2)
  have hev_gt : ∀ᶠ t in 𝓝[>] u, u < t := self_mem_nhdsWithin
  obtain ⟨u', hpos, hu'_lt, hu'_gt⟩ := (hev_pos.and (hev_lt.and hev_gt)).exists
  have hφ_pos : 0 < φ u' := by
    rw [slope_def_field, hφu, sub_zero] at hpos
    exact (div_pos_iff_of_pos_right (sub_pos.mpr hu'_gt)).mp hpos
  have hu'_mem : u' ∈ Icc (0 : ℝ) 1 := ⟨hu.1.trans hu'_gt.le, hu'_lt.le⟩
  have ha0_y_gt : -1 < a0 1 := by
    have h1 := cArc_y_ge_centralC hX0 hXw (Ico_subset_Icc_self hu)
    have hC := DT.Lean21I.centralC_bounds p
    linarith [hC.2.2.1]
  have hleft : 0 < turn a0 q (cArc p.X u') := hφ_pos
  have hright : turn a0 q zCorner < 0 :=
    turn_unit_zCorner_neg (norm_cArc_sq p.X u) hq_norm
      (cArc_x_nonneg hX0 hXw (Ico_subset_Icc_self hu)) ha0_y_gt hq0 hq1
  have horient : turn a0 (cArc p.X u') zCorner < 0 :=
    turn_unit_zCorner_neg_of_eq (norm_cArc_sq p.X u) (norm_cArc_sq p.X u')
      (cArc_x_nonneg hX0 hXw (Ico_subset_Icc_self hu)) ha0_y_gt
      (cArc_x_pos hX0 hXw ⟨lt_of_le_of_lt hu.1 hu'_gt, hu'_lt.le⟩)
      (by
        rw [cArc_one, cArc_one]
        exact Real.strictAntiOn_cos
          ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
          ⟨by nlinarith [hu'_mem.1], by nlinarith [hu'_mem.2]⟩
          (by nlinarith [hu'_gt]))
  exact unit_circle_four (cArc_mem_K p hu'_mem) (zCorner_mem_K p)
    (norm_cArc_sq p.X u) (norm_cArc_sq p.X u') norm_zCorner_sq
    hq_norm hleft hright horient

/-- 接缝 `p.central × {centralZ}` 的精确标签-距离不等式（基于 `cos p.X = p.X`）：
    对任意 `u ∈ [0, 1]`，`|0 - 2 p.X u| = 2 p.X u ≤ 2 cos(p.X u) = dist (cArc p.X u) centralZ`。 -/
theorem cArc_dist_centralZ_ge_label (p : Plan) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    |p.v (-p.X) - centralArcLabel p.X u| ≤ dist (cArc p.X u) centralZ := by
  have hX0 : 0 < p.X := p.pars.hX_pos
  have hX1 : p.X < 1 := p.pars.hX_ioo.2
  have hcosX : Real.cos p.X = p.X := p.pars.hcosX
  have hlab : |p.v (-p.X) - centralArcLabel p.X u| = 2 * p.X * u := by
    simp only [Plan.v, labelBot, StripData.arcLen, intervalIntegral.integral_same,
      centralArcLabel, zero_sub, abs_neg]
    exact abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hX0.le) hu.1)
  have hdist_sq : dist (cArc p.X u) centralZ ^ 2 = (2 * Real.cos (p.X * u)) ^ 2 := by
    rw [dist_eq_norm, norm_sq_eq_coords, ← zCorner_eq_centralZ]
    simp only [PiLp.sub_apply, zCorner, Matrix.cons_val_zero, Matrix.cons_val_one,
      cArc_zero, cArc_one, sub_zero, sub_neg_eq_add]
    have hsc := Real.sin_sq_add_cos_sq (2 * p.X * u)
    have h2 : Real.cos (2 * p.X * u) = 2 * Real.cos (p.X * u) ^ 2 - 1 := by
      have := Real.cos_two_mul (p.X * u)
      rwa [show 2 * (p.X * u) = 2 * p.X * u by ring] at this
    linarith
  have hcos_nn : 0 ≤ Real.cos (p.X * u) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [hu.1, Real.pi_pos],
      by nlinarith [hu.2, Real.pi_gt_three]⟩
  have hdist : dist (cArc p.X u) centralZ = 2 * Real.cos (p.X * u) := by
    nlinarith [dist_nonneg (x := cArc p.X u) (y := centralZ), hcos_nn, hdist_sq]
  have hXu_le : p.X * u ≤ Real.cos (p.X * u) := by
    have hle : p.X * u ≤ p.X := by nlinarith [hu.2]
    have hcos_mono : Real.cos p.X ≤ Real.cos (p.X * u) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by nlinarith [hu.1], by nlinarith [hu.2, Real.pi_gt_three]⟩
        ⟨hX0.le, by linarith [Real.pi_gt_three]⟩
        hle
    linarith
  rw [hlab, hdist]
  linarith

/-! ## 第三部分：无条件完整证明 `Tiles p.built p.built.K p.central (p.lower (-p.X))` -/

/-- `p.s.r` 在 `[-p.X, p.G]` 上的下界：`0.688 < p.s.r g`。 -/
lemma rail_r_gt_688 (p : Plan) {g : ℝ} (hg : g ∈ Icc (-p.X) p.G) :
    (0.688 : ℝ) < p.s.r g := by
  have hp := p.pars
  have hanti := DT.Lean21A.r_antitoneOn p.s
  have hle : p.s.r p.G ≤ p.s.r g :=
    hanti ⟨hp.hlo.le.trans hg.1, hg.2.trans hp.hhi.le⟩ hp.hG_mem hg.2
  have hG := (DT.Lean21A.plan_r_decimal_bounds p).1
  linarith

/-- `p.s.O` 在 `[-p.X, p.G]` 上满足 `0 < p.s.O g 0` 与 `p.s.O g 1 < 0`。 -/
lemma strip_O_quadrant (p : Plan) {g : ℝ} (hg : g ∈ Icc (-p.X) p.G) :
    0 < p.s.O g 0 ∧ p.s.O g 1 < 0 := by
  have hp := p.pars
  have hlam : 0 < Real.sin p.X - p.s.r (-p.X) * p.s.c (-p.X) :=
    DT.Lean20N.init_center_offset_pos p.ideal
  have hO0_eq : p.s.O (-p.X) = (Real.sin p.X - p.s.r (-p.X) * p.s.c (-p.X)) • eVec (-p.X) :=
    (DT.Lean20N.init_center_params p.ideal).2
  have hX_pi2 : p.X < Real.pi / 2 := by linarith [hp.hX_ioo.2, Real.pi_gt_three]
  have hx0_pos : 0 < p.s.O (-p.X) 0 := by
    rw [hO0_eq, PiLp.smul_apply, smul_eq_mul, eVec_zero, Real.cos_neg]
    exact mul_pos hlam (Real.cos_pos_of_mem_Ioo ⟨by linarith [hp.hX_pos, Real.pi_pos], hX_pi2⟩)
  have hy0_neg : p.s.O (-p.X) 1 < 0 := by
    rw [hO0_eq, PiLp.smul_apply, smul_eq_mul, eVec_one, Real.sin_neg]
    exact mul_neg_of_pos_of_neg hlam
      (neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi hp.hX_pos (by linarith [Real.pi_pos])))
  have hd_spd : ∀ r ∈ Icc (-p.X) p.G, 0 < p.s.centerSpeed r := fun r hr => by
    have hm : r ∈ Icc p.s.lo p.s.hi := ⟨hp.hlo.le.trans hr.1, hr.2.trans hp.hhi.le⟩
    exact div_pos (mul_pos (p.s.hr_pos r hm) (p.s.hxp_pos r hm))
      (mul_pos (p.s.x_pos hm) (p.s.c_pos hm))
  have hd0 : ∀ r ∈ Icc (-p.X) p.G,
      HasDerivAt (fun t => p.s.O t 0) (p.s.centerSpeed r * Real.cos r) r := fun r hr => by
    have hm : r ∈ Icc p.s.lo p.s.hi := ⟨hp.hlo.le.trans hr.1, hr.2.trans hp.hhi.le⟩
    have h := (p.s.hd_O r hm).inner ℝ (hasDerivAt_const r e0)
    have hfun : (fun t => ⟪p.s.O t, e0⟫) = (fun t => p.s.O t 0) := by
      funext t; rw [dot2]; simp [e0]
    have hval : ⟪(p.s.r r * (1 + p.s.x' r) / (p.s.x r * Real.sqrt (1 - p.s.x r ^ 2))) • eVec r, e0⟫ =
        p.s.centerSpeed r * Real.cos r := by
      rw [real_inner_smul_left, dot2]; simp [e0, StripData.centerSpeed, StripData.c]
    rw [hfun] at h
    simpa [inner_zero_right, add_zero, hval] using h
  have hd1 : ∀ r ∈ Icc (-p.X) p.G,
      HasDerivAt (fun t => p.s.O t 1) (p.s.centerSpeed r * Real.sin r) r := fun r hr => by
    have hm : r ∈ Icc p.s.lo p.s.hi := ⟨hp.hlo.le.trans hr.1, hr.2.trans hp.hhi.le⟩
    have h := (p.s.hd_O r hm).inner ℝ (hasDerivAt_const r e1)
    have hfun : (fun t => ⟪p.s.O t, e1⟫) = (fun t => p.s.O t 1) := by
      funext t; rw [dot2]; simp [e1]
    have hval : ⟪(p.s.r r * (1 + p.s.x' r) / (p.s.x r * Real.sqrt (1 - p.s.x r ^ 2))) • eVec r, e1⟫ =
        p.s.centerSpeed r * Real.sin r := by
      rw [real_inner_smul_left, dot2]; simp [e1, StripData.centerSpeed, StripData.c]
    rw [hfun] at h
    simpa [inner_zero_right, add_zero, hval] using h
  have hmono0 : MonotoneOn (fun t => p.s.O t 0) (Icc (-p.X) p.G) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun r hr => (hd0 r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hd0 r (interior_subset hr)).differentiableAt.differentiableWithinAt) ?_
    intro r hr
    have hr' := interior_subset hr
    rw [(hd0 r hr').deriv]
    exact mul_nonneg (hd_spd r hr').le
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hr'.1, Real.pi_gt_three],
        by linarith [hr'.2, hp.hG_icc.2, Real.pi_gt_three]⟩)
  have hanti1 : AntitoneOn (fun t => p.s.O t 1) (Icc (-p.X) p.G) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun r hr => (hd1 r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hd1 r (interior_subset hr)).differentiableAt.differentiableWithinAt) ?_
    intro r hr
    have hr' := interior_subset hr
    rw [(hd1 r hr').deriv]
    have hsin_neg : Real.sin r < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hr'.2, hp.hG_icc.2])
        (by linarith [hr'.1, hp.hX_ioo.2, Real.pi_gt_three])
    exact mul_nonpos_of_nonneg_of_nonpos (hd_spd r hr').le hsin_neg.le
  exact ⟨lt_of_lt_of_le hx0_pos (hmono0 ⟨le_rfl, hp.hXG⟩ hg hg.1),
         lt_of_le_of_lt (hanti1 ⟨le_rfl, hp.hXG⟩ hg hg.1) hy0_neg⟩

/-- 下轨在 `[-p.X, p.G]` 上恒严格位于下半平面：`p.s.rail (-1) g 1 < 0`。 -/
lemma rail_bot_y_neg (p : Plan) {g : ℝ} (hg : g ∈ Icc (-p.X) p.G) :
    p.s.rail (-1) g 1 < 0 := by
  have hp := p.pars
  have hm : g ∈ Icc p.s.lo p.s.hi := ⟨hp.hlo.le.trans hg.1, hg.2.trans hp.hhi.le⟩
  have hOy : p.s.O g 1 < 0 := (strip_O_quadrant p hg).2
  have hang := DT.Lean20M.ideal_bot_angle_mem_Ioo p.ideal hg
  have hsin_neg : Real.sin (g - p.s.angle g) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hang.2 hang.1
  have hr_pos : 0 < p.s.r g := p.s.hr_pos g hm
  have heq : p.s.rail (-1) g 1 = p.s.O g 1 + p.s.r g * Real.sin (g - p.s.angle g) := by
    simp [StripData.rail, StripData.normal, StripData.normalAngle, sub_eq_add_neg]
  rw [heq]
  nlinarith

/-- 下轨法向量 `p.s.normal (-1) g` 对 `centralC p.X - p.s.rail (-1) g` 内积严格为负。 -/
lemma inner_bot_normal_C_sub_neg (p : Plan) {g : ℝ} (hg : g ∈ Icc (-p.X) p.G) :
    ⟪p.s.normal (-1) g, centralC p.X - p.s.rail (-1) g⟫ < 0 := by
  have hp := p.pars
  have hm : g ∈ Icc p.s.lo p.s.hi := ⟨hp.hlo.le.trans hg.1, hg.2.trans hp.hhi.le⟩
  have hC := DT.Lean21I.centralC_bounds p
  have hO := strip_O_quadrant p hg
  have hr : (0.688 : ℝ) < p.s.r g := rail_r_gt_688 p hg
  have hθ_lo : -1.85 < g - p.s.angle g := by
    have ha : p.s.angle g < 1.11 := by
      unfold StripData.angle
      have hx : p.s.x g < 0.89 := p.s.hx_hi g hm
      have hsin111 : (0.89 : ℝ) < Real.sin 1.11 := by
        have hb := DT.Lean18N.sin_bounds_11_nn (t := (1.11 : ℝ)) (by norm_num)
        unfold DT.Lean18N.sinLo11' DT.Lean18N.sinHi11' at hb
        norm_num at hb
        linarith [hb.1]
      have h1 : Real.arcsin (p.s.x g) < Real.arcsin (Real.sin 1.11) :=
        Real.arcsin_lt_arcsin (by linarith [p.s.hx_lo g hm]) (by linarith) (Real.sin_le_one _)
      rwa [Real.arcsin_sin (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])] at h1
    linarith [hg.1, hp.hX_bounds.2]
  have hθ_hi : g - p.s.angle g < -0.86 := by
    have ha : (0.58 : ℝ) < p.s.angle g := by
      unfold StripData.angle
      have hx : (0.55 : ℝ) < p.s.x g := p.s.hx_lo g hm
      have hsin58 : Real.sin 0.58 < 0.55 := by
        have hb := DT.Lean18N.sin_bounds_11_nn (t := (0.58 : ℝ)) (by norm_num)
        unfold DT.Lean18N.sinLo11' DT.Lean18N.sinHi11' at hb
        norm_num at hb
        linarith [hb.2]
      have h1 : Real.arcsin (Real.sin 0.58) < Real.arcsin (p.s.x g) :=
        Real.arcsin_lt_arcsin (Real.neg_one_le_sin _) (by linarith) (by linarith [p.s.hx_hi g hm])
      rwa [Real.arcsin_sin (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])] at h1
    linarith [hg.2, hp.hG_icc.2]
  have hcos_hi : Real.cos (g - p.s.angle g) < 0.66 := by
    have hmono : Real.cos (g - p.s.angle g) ≤ Real.cos (-0.86) := by
      rw [Real.cos_neg, ← Real.cos_neg (g - p.s.angle g)]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
        ⟨by linarith, by linarith [Real.pi_gt_three]⟩
        (by linarith)
    have hb := DT.Lean18N.cos_bounds_12 (0.86 : ℝ)
    simp only [DT.Lean18N.cosHi12', DT.Lean18N.cosLo10'] at hb
    norm_num at hb
    rw [Real.cos_neg] at hmono
    linarith [hb.2, hmono]
  have hsin_hi : Real.sin (g - p.s.angle g) < -0.75 := by
    have hle : Real.sin (g - p.s.angle g) ≤ Real.sin (-0.86) := by
      by_cases hmid : -(Real.pi / 2) ≤ g - p.s.angle g
      · exact Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith, by linarith [Real.pi_gt_three]⟩
          ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
          hθ_hi.le
      · push Not at hmid
        have hsym : Real.sin (g - p.s.angle g) = Real.sin (-Real.pi - (g - p.s.angle g)) := by
          have := Real.sin_pi_sub (-(g - p.s.angle g))
          rw [Real.sin_neg] at this
          have h1 : Real.pi - -(g - p.s.angle g) = -(-Real.pi - (g - p.s.angle g)) := by ring
          rw [h1, Real.sin_neg] at this
          linarith
        rw [hsym]
        have harg : -Real.pi - (g - p.s.angle g) ≤ -0.86 := by linarith [Real.pi_gt_three]
        exact Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
          ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
          harg
    have hb := DT.Lean18N.sin_bounds_11_nn (t := (0.86 : ℝ)) (by norm_num)
    simp only [DT.Lean18N.sinLo11', DT.Lean18N.sinHi11'] at hb
    norm_num at hb
    rw [Real.sin_neg] at hle
    linarith [hb.1, hle]
  have hid : ⟪p.s.normal (-1) g, centralC p.X - p.s.rail (-1) g⟫ =
      (centralC p.X 0 - p.s.O g 0) * Real.cos (g - p.s.angle g) +
      (centralC p.X 1 - p.s.O g 1) * Real.sin (g - p.s.angle g) - p.s.r g := by
    have hnorm : ⟪p.s.normal (-1) g, p.s.normal (-1) g⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, StripData.normal, norm_sq_eVec]
    rw [StripData.rail, show centralC p.X - (p.s.O g + p.s.r g • p.s.normal (-1) g) =
      (centralC p.X - p.s.O g) - p.s.r g • p.s.normal (-1) g by module,
      inner_sub_right, real_inner_smul_right, hnorm, mul_one, dot2]
    simp [StripData.normal, StripData.normalAngle, sub_eq_add_neg]; ring
  rw [hid]
  have ht1 : (centralC p.X 0 - p.s.O g 0) * Real.cos (g - p.s.angle g) ≤ 1 * 0.66 := by
    by_cases hc : 0 ≤ Real.cos (g - p.s.angle g)
    · have h0 : centralC p.X 0 - p.s.O g 0 ≤ 1 := by linarith [hC.2.1, hO.1]
      nlinarith
    · push Not at hc
      have h0_lo : (-0.075 : ℝ) ≤ centralC p.X 0 - p.s.O g 0 := by
        have hbot_le : p.s.rail (-1) g 0 ≤ p.bot 0 :=
          (DT.Lean20M.ideal_rail_bot_x_strictMono p.ideal).1.monotoneOn hg ⟨p.pars.hXG, le_rfl⟩ hg.2
        have hb := DT.Lean21I.bot_bounds p (plan_bounds p)
        have heq : p.s.rail (-1) g 0 = p.s.O g 0 + p.s.r g * Real.cos (g - p.s.angle g) := by
          simp [StripData.rail, StripData.normal, StripData.normalAngle, sub_eq_add_neg]
        have hcos_lo : (-0.28 : ℝ) < Real.cos (g - p.s.angle g) := by
          have hm1 : Real.cos (-1.85) ≤ Real.cos (g - p.s.angle g) := by
            rw [Real.cos_neg, ← Real.cos_neg (g - p.s.angle g)]
            exact Real.strictAntiOn_cos.antitoneOn
              ⟨by linarith, by linarith [Real.pi_gt_three]⟩
              ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
              (by linarith)
          have hb1 := DT.Lean18N.cos_bounds_12 (1.85 : ℝ)
          simp only [DT.Lean18N.cosHi12', DT.Lean18N.cosLo10'] at hb1
          norm_num at hb1
          rw [Real.cos_neg] at hm1
          linarith [hb1.1, hm1]
        have hr_hi : p.s.r g ≤ 0.85 := by
          have hanti := DT.Lean21A.r_antitoneOn p.s
          have hle := hanti hp.hX_mem hm hg.1
          have hr0 : p.s.r (-p.X) = p.X / p.s.x (-p.X) := (DT.Lean20N.init_center_params p.ideal).1
          have hix := p.ideal.sel.a.ix
          have hfrac : p.X / p.s.x (-p.X) < 0.85 := by
            rw [div_lt_iff₀ (by linarith [hix.1])]
            linarith [hp.hX_bounds.2, hix.1]
          linarith
        have hrc_lo : (0.85 : ℝ) * (-0.28) ≤ p.s.r g * Real.cos (g - p.s.angle g) := by
          have hrp : 0 < p.s.r g := p.s.hr_pos g hm
          have h1 : p.s.r g * (-0.28) ≤ p.s.r g * Real.cos (g - p.s.angle g) :=
            mul_le_mul_of_nonneg_left hcos_lo.le hrp.le
          have h2 : (0.85 : ℝ) * (-0.28) ≤ p.s.r g * (-0.28) := by nlinarith only [hr_hi]
          linarith
        linarith only [hbot_le, hb.2.1, hC.1, heq, hrc_lo]
      have hcos_lo2 : (-0.28 : ℝ) < Real.cos (g - p.s.angle g) := by
        have hm1 : Real.cos (-1.85) ≤ Real.cos (g - p.s.angle g) := by
          rw [Real.cos_neg, ← Real.cos_neg (g - p.s.angle g)]
          exact Real.strictAntiOn_cos.antitoneOn
            ⟨by linarith, by linarith [Real.pi_gt_three]⟩
            ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
            (by linarith)
        have hb1 := DT.Lean18N.cos_bounds_12 (1.85 : ℝ)
        simp only [DT.Lean18N.cosHi12', DT.Lean18N.cosLo10'] at hb1
        norm_num at hb1
        rw [Real.cos_neg] at hm1
        linarith [hb1.1, hm1]
      nlinarith only [h0_lo, hc, hcos_lo2]
  have ht2 : (centralC p.X 1 - p.s.O g 1) * Real.sin (g - p.s.angle g) ≤ 0.091 * (-0.75) := by
    have : (0.091 : ℝ) < centralC p.X 1 - p.s.O g 1 := by linarith [hC.2.2.1, hO.2]
    nlinarith
  linarith

/-- 分支 3a：下接缝 `g = -p.X`（全部 `u ∈ [0, 1]`）。 -/
theorem central_lower_seam_agrees (p : Plan) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Agrees p.built p.built.K (cArc p.X u, centralArcLabel p.X u) (p.s.rail (-1) (-p.X), p.v (-p.X)) := by
  apply agrees_of_dist_ge p
  rw [p.ideal.bot, ← zCorner_eq_centralZ, zCorner_eq_centralZ]
  exact cArc_dist_centralZ_ge_label p hu

/-- 分支 3b：开弧 `u ∈ [0, 1)`、`g ∈ (-p.X, p.G]`，见证点 `(centralC p.X, zCorner)`。 -/
theorem central_lower_open_four (p : Plan) {u g : ℝ}
    (hu : u ∈ Ico (0 : ℝ) 1) (hg : g ∈ Ioc (-p.X) p.G) :
    Four p.built.K (cArc p.X u) (p.s.rail (-1) g) := by
  have hp := p.pars
  have hq_norm : 1 < ‖p.s.rail (-1) g‖ ^ 2 := by
    have h1 := DT.Lean20N.bot_rail_norm_gt_one p.ideal hg
    nlinarith [norm_nonneg (p.s.rail (-1) g)]
  have hq0_pos : 0 < p.s.rail (-1) g 0 := by
    have hx := (DT.Lean20M.ideal_rail_bot_x_strictMono p.ideal).2 g ⟨hg.1.le, hg.2⟩
    have hne : p.s.rail (-1) g 0 ≠ 0 := fun h => hg.1.ne' (hx.2.mp h)
    exact lt_of_le_of_ne hx.1 hne.symm
  have hq0_lt_C : p.s.rail (-1) g 0 < centralC p.X 0 := by
    have hmono : p.s.rail (-1) g 0 ≤ p.bot 0 :=
      (DT.Lean20M.ideal_rail_bot_x_strictMono p.ideal).1.monotoneOn
        ⟨hg.1.le, hg.2⟩ ⟨hp.hXG, le_rfl⟩ hg.2
    have hb := DT.Lean21I.bot_bounds p (plan_bounds p)
    have hC := DT.Lean21I.centralC_bounds p
    linarith [hmono, hb.2.1, hC.1]
  have hq1_neg : p.s.rail (-1) g 1 < 0 := rail_bot_y_neg p ⟨hg.1.le, hg.2⟩
  have hC := DT.Lean21I.centralC_bounds p
  have hX_pi2 : 2 * p.X ≤ Real.pi / 2 := by linarith [hp.hX_bounds.2, Real.pi_gt_three]
  have hp_lt_C0 : cArc p.X u 0 < centralC p.X 0 := cArc_x_lt_centralC hp.hX_pos hX_pi2 hu
  have hp_gt_C1 : centralC p.X 1 < cArc p.X u 1 := cArc_y_gt_centralC hp.hX_pos hp.hX_width hu
  have hp_x_nn : 0 ≤ cArc p.X u 0 := cArc_x_nonneg hp.hX_pos hp.hX_width (Ico_subset_Icc_self hu)
  have hp_y_gt : -1 < cArc p.X u 1 := by linarith [hp_gt_C1, hC.2.2.1]
  have hC0_pos : 0 < centralC p.X 0 := by linarith [hC.1]
  refine unit_circle_four (centralC_mem_K p) (zCorner_mem_K p)
    (norm_cArc_sq p.X u) (centralC_norm_sq p) norm_zCorner_sq hq_norm ?_ ?_ ?_
  · exact turn_cArc_lower_C_pos hp_lt_C0 hp_gt_C1 hq0_lt_C (by linarith [hC.2.2.1])
  · exact turn_unit_zCorner_neg (norm_cArc_sq p.X u) hq_norm hp_x_nn hp_y_gt hq0_pos (by linarith [hC.2.2.1])
  · exact turn_unit_zCorner_neg_of_eq (norm_cArc_sq p.X u) (centralC_norm_sq p)
      hp_x_nn hp_y_gt hC0_pos hp_gt_C1

/-- 分支 3c：`u = 1`（`centralC p.X`）、`g ∈ (-p.X, p.G)`，由 `strip_stop_diff_rail` 排除支撑。 -/
theorem centralC_lower_open_no_support (p : Plan) {g s : ℝ} {v : P}
    (hg : g ∈ Ioo (-p.X) p.G)
    (hsupp : Support p.built.K (centralC p.X) (p.s.rail (-1) g) s v) : False := by
  have hp := p.pars
  have hgp : g ∈ Icc p.s.lo p.s.hi := ⟨hp.hlo.le.trans hg.1.le, hg.2.le.trans hp.hhi.le⟩
  have hmem : ∀ᶠ r in 𝓝 g, p.s.rail (-1) r ∈ p.built.K :=
    Filter.mem_of_superset (Ioo_mem_nhds hg.1 hg.2) fun r hr => lower_mem_K p (Ioo_subset_Icc_self hr)
  have hmate : p.s.rail (-(-1)) g ∈ p.built.K := by
    simpa using upper_mem_K p (Ioo_subset_Icc_self hg)
  have hneg : ⟪p.s.normal (-1) g, p.s.rail 1 (-p.X) - p.s.rail (-1) g⟫ < 0 := by
    rw [p.ideal.top]
    exact inner_bot_normal_C_sub_neg p (Ioo_subset_Icc_self hg)
  rw [← p.ideal.top] at hsupp
  exact p.s.strip_stop_diff_rail (by norm_num : (-1 : ℝ) ^ 2 = 1) (by norm_num : (1 : ℝ) ^ 2 = 1)
    hgp hp.hX_mem hg.1.ne' hmem hmate hneg (support_swap hsupp)

/-- 分支 3d：角点 `(u, g) = (1, p.G)`（`centralC p.X × p.bot`），见证点 `(p.T, zCorner)`。 -/
theorem centralC_bot_four (p : Plan) : Four p.built.K (centralC p.X) p.bot := by
  have hC := DT.Lean21I.centralC_bounds p
  have hB := DT.Lean21I.bot_bounds p (plan_bounds p)
  have hbc := DT.Lean21I.bounds_coords p (plan_bounds p)
  have hT_norm_gt : 1 < ‖p.T‖ ^ 2 := by
    rw [norm_sq_eq_coords]; nlinarith [hbc.1, hbc.2.2.1, hbc.2.2.2.1]
  have hB_norm_gt : 1 < ‖p.bot‖ ^ 2 := by
    have h1 : 1 < ‖p.bot‖ := DT.Lean20N.bot_rail_norm_gt_one p.ideal ⟨DT.Lean20N.neg_X_lt_G p.ideal, le_rfl⟩
    nlinarith [norm_nonneg p.bot]
  refine ⟨p.T, T_mem_K p, zCorner, zCorner_mem_K p, ?_, ?_, ?_⟩
  · exact turn_C_lower_upper_pos (by linarith [hB.2.1, hC.1]) (by linarith [hB.2.2.2, hC.2.2.1])
      (by linarith [hbc.1, hC.2.1]) (by linarith [hbc.2.2.2.1, hC.2.2.1])
  · exact turn_unit_zCorner_neg (centralC_norm_sq p) hB_norm_gt
      (by linarith [hC.1]) (by linarith [hC.2.2.1]) (by linarith [hB.1]) (by linarith [hB.2.2.2, hC.2.2.1])
  · -- 精确 `inc (centralC p.X) p.bot p.T zCorner < 0`（数值余量 ≈ -0.0062）
    have hCz_sq : ‖centralC p.X‖ ^ 2 = 1 := centralC_norm_sq p
    have hZ_sq : ‖zCorner‖ ^ 2 = 1 := norm_zCorner_sq
    unfold inc
    rw [hCz_sq, hZ_sq, sub_self, mul_zero, zero_sub]
    have hT_pow_lo : 0.1018 < ‖p.T‖ ^ 2 - 1 := by
      rw [norm_sq_eq_coords]; nlinarith [hbc.1, hbc.2.2.1, hbc.2.2.2.1]
    have hT_pow_hi : ‖p.T‖ ^ 2 - 1 < 0.1020 := by
      rw [norm_sq_eq_coords]; nlinarith [hbc.1, hbc.2.1, hbc.2.2.1, hbc.2.2.2.1]
    have hB_pow_lo : 0.356 < ‖p.bot‖ ^ 2 - 1 := by
      rw [norm_sq_eq_coords]; nlinarith [hB.1, hB.2.2.2]
    have hB_pow_hi : ‖p.bot‖ ^ 2 - 1 < 0.362 := by
      rw [norm_sq_eq_coords]; nlinarith [hB.2.1, hB.2.2.1]
    have ht1_lo : -0.730 < turn (centralC p.X) p.bot zCorner := by
      unfold turn zCorner; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith only [hC.1, hC.2.1, hC.2.2.1, hC.2.2.2, hB.1, hB.2.1, hB.2.2.1, hB.2.2.2]
    have ht1_hi : turn (centralC p.X) p.bot zCorner < -0.720 := by
      unfold turn zCorner; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith only [hC.1, hC.2.1, hC.2.2.1, hC.2.2.2, hB.1, hB.2.1, hB.2.2.1, hB.2.2.2]
    have ht2_hi : turn (centralC p.X) p.T zCorner < -0.215 := by
      unfold turn zCorner; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith only [hC.1, hC.2.1, hC.2.2.1, hC.2.2.2, hbc.1, hbc.2.1, hbc.2.2.1, hbc.2.2.2.1]
    nlinarith only [hT_pow_lo, hT_pow_hi, hB_pow_lo, hB_pow_hi, ht1_lo, ht1_hi, ht2_hi]

/-- **无条件完整定理：`p.central` 对 `p.lower (-p.X)` 全域 `Tiles`！** -/
theorem central_lower_tiles (p : Plan) :
    Tiles p.built p.built.K p.central (p.lower (-p.X)) := by
  rintro x ⟨u, hu, rfl⟩ y ⟨g, hg, rfl⟩
  dsimp only
  rw [← cArc_eq_centralArcPt]
  rcases hg.1.eq_or_lt with rfl | hg_gt
  · exact central_lower_seam_agrees p hu
  · rcases hu.2.eq_or_lt with rfl | hu_lt
    · rw [← cCorner, cCorner_eq_centralC]
      rcases hg.2.eq_or_lt with rfl | hg_lt
      · exact agrees_of_four_left p (centralC_bot_four p)
      · exact agrees_of_support_false p (fun _ _ hs => centralC_lower_open_no_support p ⟨hg_gt, hg_lt⟩ hs)
    · exact agrees_of_four_left p (central_lower_open_four p ⟨hu.1, hu_lt⟩ ⟨hg_gt, hg.2⟩)

/-! ## 第四部分：`p.central` 对 `p.upper (-p.X)` 封锁（接缝 + 无条件单位圆区 + 完整角区条件汇编） -/

/-- 分支 4a：上接缝 `g = -p.X`（全部 `u ∈ [0, 1]`，**无条件**）。 -/
theorem central_upper_seam_agrees (p : Plan) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Agrees p.built p.built.K (cArc p.X u, centralArcLabel p.X u) (p.s.rail 1 (-p.X), p.u (-p.X)) := by
  rcases hu.2.eq_or_lt with rfl | hlt
  · apply agrees_same_point p
    · rw [← cCorner, cCorner_eq_centralC, p.ideal.top]
    · simp [Plan.u, labelTop, StripData.arcLen, centralArcLabel]
  · intro s v _ hgap
    have hpt1 : cArc p.X u = (p.built.F .center).atAngle (Real.pi / 2 - 2 * p.X * u) := by
      rw [cArc_eq_centralArcPt]; rfl
    have hpt2 : p.s.rail 1 (-p.X) = (p.built.F .center).atAngle (Real.pi / 2 - 2 * p.X) := by
      rw [p.ideal.top]; rfl
    have hne_ang : Real.pi / 2 - 2 * p.X * u ≠ Real.pi / 2 - 2 * p.X := by
      nlinarith [p.pars.hX_pos]
    have hne : cArc p.X u ≠ p.s.rail 1 (-p.X) := by
      intro heq
      rw [heq, dist_self] at hgap
      have hlab_eq : p.u (-p.X) = 2 * p.X := by
        simp [Plan.u, labelTop, StripData.arcLen]
      -- Even simpler: `circleArcTag` implies `a ≠ c` and `p.1 ≠ q.1`!
      rw [hpt1, hpt2] at heq
      exact hne_ang (by
        have hlen : 0 < 2 * p.X * (1 - u) := by nlinarith [p.pars.hX_pos]
        have hlt2pi : 2 * p.X * (1 - u) < Real.pi := by nlinarith [p.pars.hX_width, hu.1]
        have hsin : Real.sin (Real.pi / 2 - 2 * p.X * u) ≠ Real.sin (Real.pi / 2 - 2 * p.X) := by
          rw [Real.sin_pi_div_two_sub, Real.sin_pi_div_two_sub]
          exact (Real.strictAntiOn_cos
            ⟨by nlinarith [p.pars.hX_pos, hu.1], by nlinarith [p.pars.hX_width]⟩
            ⟨by linarith [p.pars.hX_pos], p.pars.hX_width.le⟩
            (by nlinarith [p.pars.hX_pos])).ne'
        exact absurd (congrArg (fun z : P => z 1) heq) (by
          change Real.sin (Real.pi / 2 - 2 * p.X * u) ≠ Real.sin (Real.pi / 2 - 2 * p.X)
          exact hsin))
    refine ⟨hne, Or.inl ⟨Real.pi / 2 - 2 * p.X * u, Real.pi / 2 - 2 * p.X, ?_, ?_, hne_ang, hpt1, hpt2⟩⟩
    · change Real.pi / 2 - 2 * p.X * u ∈ Icc (Real.pi / 2 - 2 * p.X) (Real.pi / 2 + 2 * p.X)
      exact ⟨by nlinarith [p.pars.hX_pos, hu.2], by nlinarith [p.pars.hX_pos, hu.1]⟩
    · change Real.pi / 2 - 2 * p.X ∈ Icc (Real.pi / 2 - 2 * p.X) (Real.pi / 2 + 2 * p.X)
      exact ⟨le_rfl, by linarith [p.pars.hX_pos]⟩

/-- 分支 4b-无条件：仅由 `p.T 0 < 1.047` 与 `centralC p.X 1 < 0.094`，
    对全部 `u ∈ [0, 3/4]` 与 `g ∈ (-p.X, p.G]` 严格有 `⟪cArc p.X u, p.s.rail 1 g⟫ < 1`。 -/
theorem inner_cArc_upper_lt_one_uncond (p : Plan) {u g : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (3 / 4)) (hg : g ∈ Ioc (-p.X) p.G) :
    ⟪cArc p.X u, p.s.rail 1 g⟫ < 1 := by
  have hp := p.pars
  have hC := DT.Lean21I.centralC_bounds p
  have hbc := DT.Lean21I.bounds_coords p (plan_bounds p)
  have hqx_le : p.s.rail 1 g 0 ≤ p.T 0 :=
    (DT.Lean20M.ideal_rail_top_x_strictMono p.ideal).1.monotoneOn ⟨hg.1.le, hg.2⟩ ⟨hp.hXG, le_rfl⟩ hg.2
  have hqy_le : p.s.rail 1 g 1 ≤ centralC p.X 1 :=
    ((DT.Lean20M.ideal_rail_top_y_strictAnti p.ideal).2 g ⟨hg.1.le, hg.2⟩).1
  set t := 2 * p.X * u
  have ht_lo : 0 ≤ t := by nlinarith [hu.1, hp.hX_pos]
  have ht_hi : t ≤ 1.11 := by nlinarith only [hu.1, hu.2, hp.hX_pos, hp.hX_bounds.2]
  have hs_nn : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht_lo (by linarith [Real.pi_gt_three])
  have hc_nn : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_gt_three],
    by linarith [Real.pi_gt_three]⟩
  rw [dot2, cArc_zero, cArc_one]
  have h1 : Real.sin t * p.s.rail 1 g 0 + Real.cos t * p.s.rail 1 g 1 ≤
      (1.047 : ℝ) * Real.sin t + 0.094 * Real.cos t := by nlinarith only [hs_nn, hc_nn, hqx_le, hqy_le, hbc.2.1, hC.2.2.2]
  -- 用 `sin (t + 0.09)` 合成上界：`1.047 * sin t + 0.094 * cos t ≤ 1.052 * sin (t + 0.09)`
  have hcs09 : (0.9958 : ℝ) < Real.cos 0.09 := by
    have hb := DT.Lean18N.cos_bounds_12 (0.09 : ℝ)
    simp only [DT.Lean18N.cosHi12', DT.Lean18N.cosLo10'] at hb; norm_num at hb; linarith [hb.1]
  have hsn09 : (0.0898 : ℝ) < Real.sin 0.09 := by
    have hb := DT.Lean18N.sin_bounds_11_nn (t := (0.09 : ℝ)) (by norm_num)
    simp only [DT.Lean18N.sinLo11', DT.Lean18N.sinHi11'] at hb; norm_num at hb; linarith [hb.1]
  have hsn120 : Real.sin 1.20 < 0.933 := by
    have hb := DT.Lean18N.sin_bounds_11_nn (t := (1.20 : ℝ)) (by norm_num)
    simp only [DT.Lean18N.sinLo11', DT.Lean18N.sinHi11'] at hb; norm_num at hb; linarith [hb.2]
  have hcomb : (1.047 : ℝ) * Real.sin t + 0.094 * Real.cos t ≤
      (1.052 : ℝ) * Real.sin (t + 0.09) := by
    rw [Real.sin_add]
    nlinarith only [hs_nn, hc_nn, hcs09, hsn09]
  have hsin_mono : Real.sin (t + 0.09) ≤ Real.sin 1.20 :=
    Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
      (by linarith)
  linarith

/-- **无条件定理：`u ∈ [0, 3/4]`、`g ∈ [-p.X, p.G]` 上的 `p.central × p.upper (-p.X)` 全域 `Tiles`。** -/
theorem central_upper_unit_tiles_uncond (p : Plan) :
    Tiles p.built p.built.K (graphPart (Icc (0 : ℝ) (3 / 4)) (centralArcPt p.X) (centralArcLabel p.X))
      (p.upper (-p.X)) := by
  rintro x ⟨u, hu, rfl⟩ y ⟨g, hg, rfl⟩
  dsimp only
  rw [← cArc_eq_centralArcPt]
  have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans (by norm_num)⟩
  rcases hg.1.eq_or_lt with rfl | hg_gt
  · exact central_upper_seam_agrees p hu1
  · have hq_norm : 1 < ‖p.s.rail 1 g‖ ^ 2 := by
      have h1 := DT.Lean20N.top_rail_norm_gt_one p.ideal ⟨hg_gt, hg.2⟩
      nlinarith [norm_nonneg (p.s.rail 1 g)]
    have hq0 : 0 < p.s.rail 1 g 0 :=
      (DT.Lean20M.ideal_rail_top_x_strictMono p.ideal).2 g ⟨hg_gt.le, hg.2⟩
    have hq1 : p.s.rail 1 g 1 < cArc p.X u 1 := by
      have h1 := ((DT.Lean20M.ideal_rail_top_y_strictAnti p.ideal).2 g ⟨hg_gt.le, hg.2⟩)
      have hlt : p.s.rail 1 g 1 < centralC p.X 1 :=
        lt_of_le_of_ne h1.1 (fun e => hg_gt.ne' (h1.2.mp e))
      exact lt_of_lt_of_le hlt (cArc_y_ge_centralC p.pars.hX_pos p.pars.hX_width hu1)
    exact agrees_of_four_left p (unit_circle_four_of_inner_lt_one p
      ⟨hu.1, lt_of_le_of_lt hu.2 (by norm_num)⟩ hq_norm hq0 hq1
      (inner_cArc_upper_lt_one_uncond p hu ⟨hg_gt, hg.2⟩))

/-- 上轨切向角上界 `r + p.s.angle r ≤ 0.34` 推出 `q.0 - C.0 ≤ 0.355 * (C.1 - q.1)`。 -/
lemma upper_rail_chord_slope_bound (p : Plan)
    (hθ_hi : ∀ r ∈ Icc (-p.X) p.G, r + p.s.angle r ≤ 0.34)
    {g : ℝ} (hg : g ∈ Icc (-p.X) p.G) :
    p.s.rail 1 g 0 - centralC p.X 0 ≤ (0.355 : ℝ) * (centralC p.X 1 - p.s.rail 1 g 1) := by
  have hp := p.pars
  let φ : ℝ → ℝ := fun r =>
    (0.355 : ℝ) * (centralC p.X 1 - p.s.rail 1 r 1) - (p.s.rail 1 r 0 - centralC p.X 0)
  have hd : ∀ r ∈ Icc (-p.X) p.G,
      HasDerivAt φ (p.s.speed 1 r * ((0.355 : ℝ) * Real.cos (r + p.s.angle r) -
        Real.sin (r + p.s.angle r))) r := fun r hr => by
    have hm : r ∈ Icc p.s.lo p.s.hi := ⟨hp.hlo.le.trans hr.1, hr.2.trans hp.hhi.le⟩
    have hrail := p.s.hasDerivAt_rail (σ := 1) (by norm_num) hm
    have h0 := hrail.inner ℝ (hasDerivAt_const r e0)
    have h1 := hrail.inner ℝ (hasDerivAt_const r e1)
    have hf0 : (fun t => ⟪p.s.rail 1 t, e0⟫) = (fun t => p.s.rail 1 t 0) := by
      funext t; rw [dot2]; simp [e0]
    have hf1 : (fun t => ⟪p.s.rail 1 t, e1⟫) = (fun t => p.s.rail 1 t 1) := by
      funext t; rw [dot2]; simp [e1]
    have hv0 : ⟪p.s.speed 1 r • p.s.tangent 1 r, e0⟫ = p.s.speed 1 r * Real.sin (r + p.s.angle r) := by
      rw [real_inner_smul_left, dot2]
      simp [e0, StripData.tangent, railTangent, rot90, eVec, StripData.angle]
    have hv1 : ⟪p.s.speed 1 r • p.s.tangent 1 r, e1⟫ = -(p.s.speed 1 r * Real.cos (r + p.s.angle r)) := by
      rw [real_inner_smul_left, dot2]
      simp [e1, StripData.tangent, railTangent, rot90, eVec, StripData.angle]
    rw [hf0] at h0; rw [hf1] at h1
    have h0' : HasDerivAt (fun t => p.s.rail 1 t 0) (p.s.speed 1 r * Real.sin (r + p.s.angle r)) r := by
      simpa [inner_zero_right, add_zero, hv0] using h0
    have h1' : HasDerivAt (fun t => p.s.rail 1 t 1) (-(p.s.speed 1 r * Real.cos (r + p.s.angle r))) r := by
      simpa [inner_zero_right, add_zero, hv1] using h1
    convert (((hasDerivAt_const r (centralC p.X 1)).sub h1').const_mul 0.355).sub
      (h0'.sub_const (centralC p.X 0)) using 1
    ring
  have hmono : MonotoneOn φ (Icc (-p.X) p.G) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hd r (interior_subset hr)).differentiableAt.differentiableWithinAt) ?_
    intro r hr
    have hr' := interior_subset hr
    have hm : r ∈ Icc p.s.lo p.s.hi := ⟨hp.hlo.le.trans hr'.1, hr'.2.trans hp.hhi.le⟩
    rw [(hd r hr').deriv]
    have hsp : 0 ≤ p.s.speed 1 r := (p.s.speed_pos (by norm_num) hm).le
    have hang_lo : 0 < r + p.s.angle r := (DT.Lean20M.ideal_top_angle_mem_Ioo p.ideal hr').1
    have hang_hi : r + p.s.angle r ≤ 0.34 := hθ_hi r hr'
    have hsin_le : Real.sin (r + p.s.angle r) ≤ Real.sin 0.34 :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
        ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ hang_hi
    have hcos_ge : Real.cos 0.34 ≤ Real.cos (r + p.s.angle r) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨hang_lo.le, by linarith [Real.pi_gt_three]⟩
        ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ hang_hi
    have hcs34 : (0.942 : ℝ) < Real.cos 0.34 := by
      have hb := DT.Lean18N.cos_bounds_12 (0.34 : ℝ)
      simp only [DT.Lean18N.cosHi12', DT.Lean18N.cosLo10'] at hb; norm_num at hb; linarith [hb.1]
    have hsn34 : Real.sin 0.34 < 0.3335 := by
      have hb := DT.Lean18N.sin_bounds_11_nn (t := (0.34 : ℝ)) (by norm_num)
      simp only [DT.Lean18N.sinLo11', DT.Lean18N.sinHi11'] at hb; norm_num at hb; linarith [hb.2]
    have : 0 ≤ (0.355 : ℝ) * Real.cos (r + p.s.angle r) - Real.sin (r + p.s.angle r) := by
      linarith
    exact mul_nonneg hsp this
  have h0 : φ (-p.X) = 0 := by simp [φ, p.ideal.top]
  have hge := hmono ⟨le_rfl, hp.hXG⟩ hg hg.1
  rw [h0] at hge
  dsimp [φ] at hge
  linarith

/-- 在 `∀ r ∈ Icc (-p.X) p.G, r + p.s.angle r ≤ 0.34` 下，
    对 **全部 `u ∈ [0, 113/128]`** 与 `g ∈ (-p.X, p.G]` 严格有 `⟪cArc p.X u, p.s.rail 1 g⟫ < 1`。 -/
theorem inner_cArc_upper_lt_one_of_angle (p : Plan)
    (hθ_hi : ∀ r ∈ Icc (-p.X) p.G, r + p.s.angle r ≤ 0.34)
    {u g : ℝ} (hu : u ∈ Icc (0 : ℝ) (113 / 128)) (hg : g ∈ Ioc (-p.X) p.G) :
    ⟪cArc p.X u, p.s.rail 1 g⟫ < 1 := by
  by_cases h34 : u ≤ 3 / 4
  · exact inner_cArc_upper_lt_one_uncond p ⟨hu.1, h34⟩ hg
  · push Not at h34
    have hp := p.pars
    have hC := DT.Lean21I.centralC_bounds p
    have hbc := DT.Lean21I.bounds_coords p (plan_bounds p)
    have hslope := upper_rail_chord_slope_bound p hθ_hi ⟨hg.1.le, hg.2⟩
    have hqy_ge : p.T 1 ≤ p.s.rail 1 g 1 :=
      (DT.Lean20M.ideal_rail_top_y_strictAnti p.ideal).1.antitoneOn
        ⟨hg.1.le, hg.2⟩ ⟨hp.hXG, le_rfl⟩ hg.2
    have hdy_nn : 0 ≤ centralC p.X 1 - p.s.rail 1 g 1 := by
      have := ((DT.Lean20M.ideal_rail_top_y_strictAnti p.ideal).2 g ⟨hg.1.le, hg.2⟩).1
      linarith
    have hdy_hi : centralC p.X 1 - p.s.rail 1 g 1 < 0.170 := by linarith [hC.2.2.2, hbc.2.2.1, hqy_ge]
    -- 角度 `θ = π/2 - 2 X u ∈ [0.264, 0.464]`
    set θ := Real.pi / 2 - 2 * p.X * u
    have hθ_lo : (0.264 : ℝ) < θ := by
      dsimp only [θ]
      have h1 : 2 * p.X * u ≤ 2 * 0.7395 * (113 / 128) := by
        nlinarith only [hu.1, hu.2, hp.hX_pos, hp.hX_bounds.2]
      linarith [Real.pi_gt_d6]
    have hθ_hi_val : θ < 0.464 := by
      dsimp only [θ]
      have h1 : 2 * 0.7390 * (3 / 4) < 2 * p.X * u := by
        nlinarith only [h34, hp.hX_pos, hp.hX_bounds.1]
      linarith [Real.pi_lt_d6]
    have hθC_lo : (0.091 : ℝ) < Real.pi / 2 - 2 * p.X := by
      linarith [hp.hX_bounds.2, Real.pi_gt_d6]
    have hθC_hi : Real.pi / 2 - 2 * p.X < 0.094 := by
      linarith [hp.hX_bounds.1, Real.pi_lt_d6]
    have hcos_θ : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    have hdot_split : ⟪cArc p.X u, p.s.rail 1 g⟫ =
        ⟪cArc p.X u, centralC p.X⟫ +
        ((p.s.rail 1 g 0 - centralC p.X 0) * Real.cos θ +
         (p.s.rail 1 g 1 - centralC p.X 1) * Real.sin θ) := by
      rw [dot2, dot2]
      have h0 : cArc p.X u 0 = Real.cos θ := rfl
      have h1 : cArc p.X u 1 = Real.sin θ := rfl
      rw [h0, h1]; ring
    have hbase : ⟪cArc p.X u, centralC p.X⟫ = Real.cos (θ - (Real.pi / 2 - 2 * p.X)) := by
      rw [dot2]
      have h0 : cArc p.X u 0 = Real.cos θ := by simp [cArc, θ]
      have h1 : cArc p.X u 1 = Real.sin θ := by simp [cArc, θ]
      have hc0 : centralC p.X 0 = Real.cos (Real.pi / 2 - 2 * p.X) := by simp [centralC, unitVec]
      have hc1 : centralC p.X 1 = Real.sin (Real.pi / 2 - 2 * p.X) := by simp [centralC, unitVec]
      rw [h0, h1, hc0, hc1, ← Real.cos_sub]
    have hbase_hi : ⟪cArc p.X u, centralC p.X⟫ < 0.9857 := by
      rw [hbase]
      have hdiff_lo : (0.170 : ℝ) < θ - (Real.pi / 2 - 2 * p.X) := by linarith
      have hmono : Real.cos (θ - (Real.pi / 2 - 2 * p.X)) ≤ Real.cos 0.170 :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
          ⟨by linarith, by linarith [Real.pi_gt_three]⟩ hdiff_lo.le
      have hb := DT.Lean18N.cos_bounds_12 (0.170 : ℝ)
      simp only [DT.Lean18N.cosHi12', DT.Lean18N.cosLo10'] at hb; norm_num at hb
      linarith [hb.2, hmono]
    have hlin : (p.s.rail 1 g 0 - centralC p.X 0) * Real.cos θ +
        (p.s.rail 1 g 1 - centralC p.X 1) * Real.sin θ ≤
        (centralC p.X 1 - p.s.rail 1 g 1) * ((0.355 : ℝ) * Real.cos θ - Real.sin θ) := by
      nlinarith only [hslope, hcos_θ]
    have hcoef_hi : (0.355 : ℝ) * Real.cos θ - Real.sin θ < 0.083 := by
      have hcs : Real.cos θ ≤ Real.cos 0.264 :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
          ⟨by linarith, by linarith [Real.pi_gt_three]⟩ hθ_lo.le
      have hsn : Real.sin 0.264 ≤ Real.sin θ :=
        Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
          ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ hθ_lo.le
      have hbC := DT.Lean18N.cos_bounds_12 (0.264 : ℝ)
      simp only [DT.Lean18N.cosHi12', DT.Lean18N.cosLo10'] at hbC; norm_num at hbC
      have hbS := DT.Lean18N.sin_bounds_11_nn (t := (0.264 : ℝ)) (by norm_num)
      simp only [DT.Lean18N.sinLo11', DT.Lean18N.sinHi11'] at hbS; norm_num at hbS
      linarith [hbC.2, hbS.1]
    have htail_hi : (centralC p.X 1 - p.s.rail 1 g 1) * ((0.355 : ℝ) * Real.cos θ - Real.sin θ) <
        0.170 * 0.083 := by
      by_cases hc : 0 ≤ (0.355 : ℝ) * Real.cos θ - Real.sin θ
      · nlinarith only [hdy_nn, hdy_hi, hcoef_hi, hc]
      · nlinarith only [hdy_nn, hc]
    linarith

/-- 在 `r + p.s.angle r ≤ 0.34` 下，完整覆盖 `u ∈ [0, 113/128]` × `g ∈ [-p.X, p.G]`。 -/
theorem central_upper_unit_tiles_of_angle (p : Plan)
    (hθ_hi : ∀ r ∈ Icc (-p.X) p.G, r + p.s.angle r ≤ 0.34) :
    Tiles p.built p.built.K (graphPart (Icc (0 : ℝ) (113 / 128)) (centralArcPt p.X) (centralArcLabel p.X))
      (p.upper (-p.X)) := by
  rintro x ⟨u, hu, rfl⟩ y ⟨g, hg, rfl⟩
  dsimp only
  rw [← cArc_eq_centralArcPt]
  have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans (by norm_num)⟩
  rcases hg.1.eq_or_lt with rfl | hg_gt
  · exact central_upper_seam_agrees p hu1
  · have hq_norm : 1 < ‖p.s.rail 1 g‖ ^ 2 := by
      have h1 := DT.Lean20N.top_rail_norm_gt_one p.ideal ⟨hg_gt, hg.2⟩
      nlinarith [norm_nonneg (p.s.rail 1 g)]
    have hq0 : 0 < p.s.rail 1 g 0 :=
      (DT.Lean20M.ideal_rail_top_x_strictMono p.ideal).2 g ⟨hg_gt.le, hg.2⟩
    have hq1 : p.s.rail 1 g 1 < cArc p.X u 1 := by
      have h1 := ((DT.Lean20M.ideal_rail_top_y_strictAnti p.ideal).2 g ⟨hg_gt.le, hg.2⟩)
      have hlt : p.s.rail 1 g 1 < centralC p.X 1 :=
        lt_of_le_of_ne h1.1 (fun e => hg_gt.ne' (h1.2.mp e))
      exact lt_of_lt_of_le hlt (cArc_y_ge_centralC p.pars.hX_pos p.pars.hX_width hu1)
    exact agrees_of_four_left p (unit_circle_four_of_inner_lt_one p
      ⟨hu.1, lt_of_le_of_lt hu.2 (by norm_num)⟩ hq_norm hq0 hq1
      (inner_cArc_upper_lt_one_of_angle p hθ_hi hu ⟨hg_gt, hg.2⟩))

/-- 在 `0.27 ≤ r + p.s.angle r ≤ 0.34` 下，直接调用 `Cxt0Corner.cxt0_wide_c_corner`
    覆盖整个角区 `u ∈ [113/128, 1)` × `g ∈ (-p.X, p.G]`。 -/
theorem central_upper_corner_four_of_angle (p : Plan)
    (hθ : ∀ r ∈ Icc (-p.X) p.G, 0.27 ≤ r + p.s.angle r ∧ r + p.s.angle r ≤ 0.34)
    {u g : ℝ} (hu_lo : (113 : ℝ) / 128 ≤ u) (hu_lt : u < 1) (hg : g ∈ Ioc (-p.X) p.G) :
    Four p.built.K (cArc p.X u) (p.s.rail 1 g) := by
  have hp := p.pars
  have hC := DT.Lean21I.centralC_bounds p
  have hbc := DT.Lean21I.bounds_coords p (plan_bounds p)
  let q := p.s.rail 1 g
  let C := cCorner p.X
  have hC_eq : C = centralC p.X := cCorner_eq_centralC p
  let t : ℝ := ‖q - C‖
  have hq_ne_C : q ≠ C := by
    intro heq
    have hnorm : 1 < ‖q‖ := DT.Lean20N.top_rail_norm_gt_one p.ideal hg
    rw [heq, hC_eq] at hnorm
    have h1 := centralC_norm_sq p
    nlinarith [norm_nonneg (centralC p.X)]
  have ht_pos : 0 < t := norm_sub_pos_iff.mpr hq_ne_C
  have ht_hi : t ≤ 0.1818 := by
    have hqx_lo : centralC p.X 0 ≤ q 0 := by
      have h := (DT.Lean20M.ideal_rail_top_x_strictMono p.ideal).1.monotoneOn
        ⟨le_rfl, hp.hXG⟩ ⟨hg.1.le, hg.2⟩ hg.1.le
      rwa [p.ideal.top] at h
    have hqx_hi : q 0 ≤ p.T 0 :=
      (DT.Lean20M.ideal_rail_top_x_strictMono p.ideal).1.monotoneOn
        ⟨hg.1.le, hg.2⟩ ⟨hp.hXG, le_rfl⟩ hg.2
    have hqy_lo : p.T 1 ≤ q 1 :=
      (DT.Lean20M.ideal_rail_top_y_strictAnti p.ideal).1.antitoneOn
        ⟨hg.1.le, hg.2⟩ ⟨hp.hXG, le_rfl⟩ hg.2
    have hqy_hi : q 1 ≤ centralC p.X 1 :=
      ((DT.Lean20M.ideal_rail_top_y_strictAnti p.ideal).2 g ⟨hg.1.le, hg.2⟩).1
    have hsq : t ^ 2 ≤ (0.1818 : ℝ) ^ 2 := by
      dsimp [t]; rw [norm_sq_eq_coords, hC_eq]
      simp only [PiLp.sub_apply]
      nlinarith [hC.1, hC.2.1, hC.2.2.1, hC.2.2.2, hbc.2.1, hbc.2.2.1]
    nlinarith [ht_pos]
  let V : P := t⁻¹ • (q - C)
  have hV_norm : ‖V‖ = 1 := by
    dsimp [V]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), inv_mul_cancel₀ ht_pos.ne']
  have hV2 : 0.9 ≤ ‖V‖ ^ 2 := by rw [hV_norm]; norm_num
  have hq_eq : C + t • V = q := by
    simp only [V, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul, add_sub_cancel]
  -- 用 `avg_tangent_inner_pos` 对任意 `n` 给出弦向方向锥界
  have hcone : ∀ n : P,
      (∀ r ∈ Icc (-p.X) p.G, 0 < ⟪n, p.s.tangent 1 r⟫) → 0 < ⟪n, V⟫ := fun n hn => by
    let ψ : ℝ → ℝ := fun r => ⟪n, p.s.rail 1 r - C⟫
    have hd : ∀ r ∈ Icc (-p.X) p.G,
        HasDerivAt ψ (p.s.speed 1 r * ⟪n, p.s.tangent 1 r⟫) r := fun r hr => by
      have hm : r ∈ Icc p.s.lo p.s.hi := ⟨hp.hlo.le.trans hr.1, hr.2.trans hp.hhi.le⟩
      have h1 := ((p.s.hasDerivAt_rail (σ := 1) (by norm_num) hm).sub_const C)
      have h2 := (hasDerivAt_const r n).inner ℝ h1
      simpa [ψ, real_inner_smul_right, inner_zero_left, zero_add] using h2
    have hcont : ContinuousOn ψ (Icc (-p.X) g) :=
      fun r hr => (hd r ⟨hr.1, hr.2.trans hg.2⟩).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ
      (fun r => p.s.speed 1 r * ⟪n, p.s.tangent 1 r⟫) hg.1 hcont
      (fun r hr => hd r ⟨hr.1.le, hr.2.le.trans hg.2⟩)
    have hψ0 : ψ (-p.X) = 0 := by simp [ψ, p.ideal.top, hC_eq]
    have hcm : c ∈ Icc (-p.X) p.G := ⟨hc.1.le, hc.2.le.trans hg.2⟩
    have hcm' : c ∈ Icc p.s.lo p.s.hi := ⟨hp.hlo.le.trans hcm.1, hcm.2.trans hp.hhi.le⟩
    have hψg_pos : 0 < ψ g := by
      have hpos : 0 < p.s.speed 1 c * ⟪n, p.s.tangent 1 c⟫ :=
        mul_pos (p.s.speed_pos (σ := 1) (by norm_num) hcm') (hn c hcm)
      rw [hψ0, sub_zero] at hslope
      exact (div_pos_iff_of_pos_right (sub_pos.mpr hg.1)).mp (hslope ▸ hpos)
    have hV_eq : ⟪n, V⟫ = t⁻¹ * ψ g := by
      simp only [V, ψ, q, real_inner_smul_right]
    rw [hV_eq]; exact mul_pos (inv_pos.mpr ht_pos) hψg_pos
  -- 用 `avg_tangent_inner_pos` 对任意 `n` 给出弦向方向锥界：`0 < ⟪n, V⟫`
  have hcone_lo : ∀ α : ℝ,
      (∀ r ∈ Icc (-p.X) p.G, α < r + p.s.angle r ∧ r + p.s.angle r < α + Real.pi) →
      0 < ⟪!₂[Real.cos α, Real.sin α], V⟫ := fun α hα => by
    apply hcone
    intro r hr
    have hrα := hα r hr
    rw [dot2]
    have ht0 : p.s.tangent 1 r 0 = Real.sin (r + p.s.angle r) := by
      simp [StripData.tangent, railTangent, rot90, eVec, StripData.angle]
    have ht1 : p.s.tangent 1 r 1 = -Real.cos (r + p.s.angle r) := by
      simp [StripData.tangent, railTangent, rot90, eVec, StripData.angle]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ht0, ht1]
    have hid : Real.cos α * Real.sin (r + p.s.angle r) + Real.sin α * -Real.cos (r + p.s.angle r) =
        Real.sin (r + p.s.angle r - α) := by
      rw [Real.sin_sub]; ring
    rw [hid]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcone_hi : ∀ β : ℝ,
      (∀ r ∈ Icc (-p.X) p.G, β - Real.pi < r + p.s.angle r ∧ r + p.s.angle r < β) →
      0 < ⟪!₂[-Real.cos β, -Real.sin β], V⟫ := fun β hβ => by
    apply hcone
    intro r hr
    have hrβ := hβ r hr
    rw [dot2]
    have ht0 : p.s.tangent 1 r 0 = Real.sin (r + p.s.angle r) := by
      simp [StripData.tangent, railTangent, rot90, eVec, StripData.angle]
    have ht1 : p.s.tangent 1 r 1 = -Real.cos (r + p.s.angle r) := by
      simp [StripData.tangent, railTangent, rot90, eVec, StripData.angle]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ht0, ht1]
    have hid : -Real.cos β * Real.sin (r + p.s.angle r) + -Real.sin β * -Real.cos (r + p.s.angle r) =
        Real.sin (β - (r + p.s.angle r)) := by
      rw [Real.sin_sub]; ring
    rw [hid]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  -- 由 `0.27 ≤ r + angle r ≤ 0.34` 推出 `V` 严格夹在角度 `0.26` 与 `0.35` 对应的单位切向之间
  have hV_lo := hcone_lo 0.26 (fun r hr =>
    ⟨by linarith [(hθ r hr).1], by linarith [(hθ r hr).2, Real.pi_gt_three]⟩)
  have hV_hi := hcone_hi 0.35 (fun r hr =>
    ⟨by linarith [(hθ r hr).1, Real.pi_gt_three], by linarith [(hθ r hr).2]⟩)
  rw [dot2] at hV_lo hV_hi
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hV_lo hV_hi
  -- 进而得到 `V 0 ∈ [0.25, 0.35]` 与 `V 1 ∈ [-0.97, -0.93]`（因为 `‖V‖ = 1` 且 `V 0 > 0`）
  have hV0_pos : 0 < V 0 := by
    have := hcone !₂[1, 0] (fun r hr => by
      rw [dot2]
      have ht0 : p.s.tangent 1 r 0 = Real.sin (r + p.s.angle r) := by
        simp [StripData.tangent, railTangent, rot90, eVec, StripData.angle]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ht0, one_mul, zero_mul, add_zero]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith [(hθ r hr).1])
        (by linarith [(hθ r hr).2, Real.pi_gt_three]))
    rw [dot2] at this; simpa using this
  have hV1_neg : V 1 < 0 := by
    have := hcone !₂[0, -1] (fun r hr => by
      rw [dot2]
      have ht1 : p.s.tangent 1 r 1 = -Real.cos (r + p.s.angle r) := by
        simp [StripData.tangent, railTangent, rot90, eVec, StripData.angle]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ht1, zero_mul, neg_mul, one_mul,
        neg_neg, zero_add]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [(hθ r hr).1, Real.pi_gt_three],
        by linarith [(hθ r hr).2, Real.pi_gt_three]⟩)
    rw [dot2] at this; simpa using this
  have hV_sq : V 0 ^ 2 + V 1 ^ 2 = 1 := by
    have := norm_sq_eq_coords V; rw [hV_norm] at this; linarith
  have hcs26 : (0.966 : ℝ) < Real.cos 0.26 ∧ Real.cos 0.26 < 0.967 := by
    have hb := DT.Lean18N.cos_bounds_12 (0.26 : ℝ)
    simp only [DT.Lean18N.cosHi12', DT.Lean18N.cosLo10'] at hb; norm_num at hb; exact ⟨by linarith, by linarith⟩
  have hsn26 : (0.257 : ℝ) < Real.sin 0.26 ∧ Real.sin 0.26 < 0.258 := by
    have hb := DT.Lean18N.sin_bounds_11_nn (t := (0.26 : ℝ)) (by norm_num)
    simp only [DT.Lean18N.sinLo11', DT.Lean18N.sinHi11'] at hb; norm_num at hb; exact ⟨by linarith, by linarith⟩
  have hcs35 : (0.939 : ℝ) < Real.cos 0.35 ∧ Real.cos 0.35 < 0.940 := by
    have hb := DT.Lean18N.cos_bounds_12 (0.35 : ℝ)
    simp only [DT.Lean18N.cosHi12', DT.Lean18N.cosLo10'] at hb; norm_num at hb; exact ⟨by linarith, by linarith⟩
  have hsn35 : (0.342 : ℝ) < Real.sin 0.35 ∧ Real.sin 0.35 < 0.343 := by
    have hb := DT.Lean18N.sin_bounds_11_nn (t := (0.35 : ℝ)) (by norm_num)
    simp only [DT.Lean18N.sinLo11', DT.Lean18N.sinHi11'] at hb; norm_num at hb; exact ⟨by linarith, by linarith⟩
  have hV0_lo : (0.256 : ℝ) < V 0 := by
    by_contra hle; push Not at hle
    have h1 : V 0 * Real.cos 0.26 ≤ 0.256 * 0.967 := by nlinarith only [hle, hV0_pos, hcs26.1, hcs26.2]
    have h2 : (-V 1) * Real.sin 0.26 ≥ 0.966 * 0.257 := by
      have : V 1 ^ 2 ≥ 1 - 0.256 ^ 2 := by nlinarith only [hV_sq, hle, hV0_pos]
      have : -V 1 ≥ 0.966 := by nlinarith only [this, hV1_neg]
      nlinarith only [this, hsn26.1]
    linarith
  have hV0_hi : V 0 < 0.344 := by
    by_contra hge; push Not at hge
    have h1 : V 0 * Real.cos 0.35 ≥ 0.344 * 0.939 := by nlinarith only [hge, hcs35.1]
    have h2 : (-V 1) * Real.sin 0.35 ≤ 0.940 * 0.343 := by
      have : V 1 ^ 2 ≤ 1 - 0.344 ^ 2 := by nlinarith only [hV_sq, hge]
      have : -V 1 ≤ 0.940 := by nlinarith only [this, hV1_neg]
      nlinarith only [this, hsn35.2, hV1_neg]
    linarith
  have hV1_lo : (-0.967 : ℝ) < V 1 := by nlinarith only [hV_sq, hV0_lo, hV1_neg]
  have hV1_hi : V 1 < -0.938 := by nlinarith only [hV_sq, hV0_hi, hV0_pos, hV1_neg]
  -- 弦向量 `U_raw = (sin δ / δ) • unitTan (π/2 - 2X + δ)` 坐标界（`δ = X * (1 - u) ∈ (0, 0.087]`）
  set δ : ℝ := p.X * (1 - u)
  have hδ_pos : 0 < δ := mul_pos hp.hX_pos (by linarith only [hu_lt])
  have hδ_hi : δ < 0.087 := by nlinarith only [hu_lo, hp.hX_pos, hp.hX_bounds.2]
  have hsinc_b := sin_div_bounds hδ_pos
  have hsinc_lo : (0.998 : ℝ) ≤ Real.sin δ / δ := by nlinarith only [hsinc_b.1, hδ_pos, hδ_hi]
  have hsinc_hi : Real.sin δ / δ ≤ 1 := hsinc_b.2
  set ψ : ℝ := Real.pi / 2 - 2 * p.X + δ
  have hψ_lo : (0.091 : ℝ) < ψ := by dsimp only [ψ]; linarith only [hp.hX_bounds.2, Real.pi_gt_d6, hδ_pos]
  have hψ_hi : ψ < 0.181 := by dsimp only [ψ]; linarith only [hp.hX_bounds.1, Real.pi_lt_d6, hδ_hi]
  have hcsψ_lo : (0.983 : ℝ) < Real.cos ψ := by
    have hm := Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith only [hψ_lo], by linarith only [hψ_hi, Real.pi_gt_three]⟩
      ⟨by norm_num, by linarith only [Real.pi_gt_three]⟩ hψ_hi.le
    have hb := DT.Lean18N.cos_bounds_12 (0.181 : ℝ)
    simp only [DT.Lean18N.cosHi12', DT.Lean18N.cosLo10'] at hb; norm_num at hb; linarith only [hb.1, hm]
  have hcsψ_hi : Real.cos ψ < 0.996 := by
    have hm := Real.strictAntiOn_cos.antitoneOn
      ⟨by norm_num, by linarith only [Real.pi_gt_three]⟩
      ⟨by linarith only [hψ_lo], by linarith only [hψ_hi, Real.pi_gt_three]⟩ hψ_lo.le
    have hb := DT.Lean18N.cos_bounds_12 (0.091 : ℝ)
    simp only [DT.Lean18N.cosHi12', DT.Lean18N.cosLo10'] at hb; norm_num at hb; linarith only [hb.2, hm]
  have hsnψ_lo : (0.090 : ℝ) < Real.sin ψ := by
    have hm := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith only [Real.pi_gt_three], by linarith only [Real.pi_gt_three]⟩
      ⟨by linarith only [hψ_lo, Real.pi_gt_three], by linarith only [hψ_hi, Real.pi_gt_three]⟩ hψ_lo.le
    have hb := DT.Lean18N.sin_bounds_11_nn (t := (0.091 : ℝ)) (by norm_num)
    simp only [DT.Lean18N.sinLo11', DT.Lean18N.sinHi11'] at hb; norm_num at hb; linarith only [hb.1, hm]
  have hsnψ_hi : Real.sin ψ < 0.181 := by
    have hm := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith only [hψ_lo, Real.pi_gt_three], by linarith only [hψ_hi, Real.pi_gt_three]⟩
      ⟨by linarith only [Real.pi_gt_three], by linarith only [Real.pi_gt_three]⟩ hψ_hi.le
    have hb := DT.Lean18N.sin_bounds_11_nn (t := (0.181 : ℝ)) (by norm_num)
    simp only [DT.Lean18N.sinLo11', DT.Lean18N.sinHi11'] at hb; norm_num at hb; linarith only [hb.2, hm]
  have hcs21 := DT.Lean21I.cos_021_bounds
  have hsn21 := DT.Lean21I.sin_021_bounds
  have hX_hi74 : p.X ≤ 0.74 := by linarith [hp.hX_bounds.2]
  change Four p.built.K (cArc p.X u) q
  rw [← hq_eq]
  have hdet_raw_lo : 0 < V 0 * Real.cos ψ + V 1 * Real.sin ψ := by
    nlinarith only [hV0_lo, hV0_hi, hV1_lo, hV1_hi, hcsψ_lo, hcsψ_hi, hsnψ_lo, hsnψ_hi]
  have hdet_raw_hi : V 0 * Real.cos ψ + V 1 * Real.sin ψ ≤ 0.35 := by
    nlinarith only [hV0_lo, hV0_hi, hV1_lo, hV1_hi, hcsψ_lo, hcsψ_hi, hsnψ_lo, hsnψ_hi]
  have hsc_pos : 0 < Real.sin δ / δ := by linarith only [hsinc_lo]
  have hdet_eq : det2 V ((Real.sin δ / δ) • unitTan ψ) =
      (Real.sin δ / δ) * (V 0 * Real.cos ψ + V 1 * Real.sin ψ) := by
    simp only [det2, PiLp.smul_apply, smul_eq_mul, unitTan, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  refine cxt0_wide_c_corner (K := p.built.K) (V := V) (X := p.X) (u := u) (t := t)
    (by rw [cCorner_eq_centralC]; exact centralC_mem_K p) (cRay_mem_K p)
    hp.hX_pos hX_hi74 hu_lo hu_lt ht_pos ht_hi ?_ ?_ ?_ ?_ hV2
  · rw [show Real.sin (p.X * (1 - u)) / (p.X * (1 - u)) = Real.sin δ / δ from rfl,
        show Real.pi / 2 - 2 * p.X + p.X * (1 - u) = ψ from rfl, hdet_eq]
    exact mul_pos hsc_pos hdet_raw_lo
  · rw [show Real.sin (p.X * (1 - u)) / (p.X * (1 - u)) = Real.sin δ / δ from rfl,
        show Real.pi / 2 - 2 * p.X + p.X * (1 - u) = ψ from rfl, hdet_eq]
    nlinarith only [hsc_pos, hsinc_hi, hdet_raw_lo, hdet_raw_hi]
  · simp only [det2, cRayDir, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith only [hcs21.1, hsn21.1, hV0_lo, hV1_hi]
  · rw [show Real.sin (p.X * (1 - u)) / (p.X * (1 - u)) = Real.sin δ / δ from rfl,
        show Real.pi / 2 - 2 * p.X + p.X * (1 - u) = ψ from rfl]
    have hraw : 0.91 ≤ Real.cos 0.21 * Real.cos ψ + Real.sin 0.21 * Real.sin ψ := by
      nlinarith only [hcs21.1, hsn21.1, hcsψ_lo, hsnψ_lo]
    have heq : det2 cRayDir ((Real.sin δ / δ) • unitTan ψ) =
        (Real.sin δ / δ) * (Real.cos 0.21 * Real.cos ψ + Real.sin 0.21 * Real.sin ψ) := by
      simp only [det2, cRayDir, PiLp.smul_apply, smul_eq_mul, unitTan,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [heq]
    nlinarith only [hsinc_lo, hraw]

/-- 在 `0.27 ≤ r + p.s.angle r ≤ 0.34` 下，覆盖全部 `u ∈ [0, 1)`、`g ∈ [-p.X, p.G]`。 -/
theorem central_upper_nonC_tiles_of_angle (p : Plan)
    (hθ : ∀ r ∈ Icc (-p.X) p.G, 0.27 ≤ r + p.s.angle r ∧ r + p.s.angle r ≤ 0.34) :
    Tiles p.built p.built.K (graphPart (Ico (0 : ℝ) 1) (centralArcPt p.X) (centralArcLabel p.X))
      (p.upper (-p.X)) := by
  rintro x ⟨u, hu, rfl⟩ y ⟨g, hg, rfl⟩
  dsimp only
  rw [← cArc_eq_centralArcPt]
  rcases hg.1.eq_or_lt with rfl | hg_gt
  · exact central_upper_seam_agrees p (Ico_subset_Icc_self hu)
  · by_cases hsplit : u ≤ 113 / 128
    · exact central_upper_unit_tiles_of_angle p (fun r hr => (hθ r hr).2)
        (cArc p.X u, centralArcLabel p.X u) ⟨u, ⟨hu.1, hsplit⟩, by rw [cArc_eq_centralArcPt]⟩
        (p.s.rail 1 g, p.u g) ⟨g, hg, rfl⟩
    · push Not at hsplit
      exact agrees_of_four_left p
        (central_upper_corner_four_of_angle p hθ hsplit.le hu.2 ⟨hg_gt, hg.2⟩)

/-- 把 `p.s` 截断到闭区间 `[-p.X, p.G]` 的子条带（整段上下轨均落在 `p.built.K` 内！）。 -/
def mainStrip (p : Plan) : StripData where
  lo := -p.X
  hi := p.G
  O := p.s.O
  r := p.s.r
  x := p.s.x
  x' := p.s.x'
  width_lt := by
    have hp := p.pars
    linarith [hp.hG_icc.2, hp.hX_bounds.2]
  hx_lo := fun g hg => p.s.hx_lo g ⟨p.pars.hlo.le.trans hg.1, hg.2.trans p.pars.hhi.le⟩
  hx_hi := fun g hg => p.s.hx_hi g ⟨p.pars.hlo.le.trans hg.1, hg.2.trans p.pars.hhi.le⟩
  hr_pos := fun g hg => p.s.hr_pos g ⟨p.pars.hlo.le.trans hg.1, hg.2.trans p.pars.hhi.le⟩
  hxp_pos := fun g hg => p.s.hxp_pos g ⟨p.pars.hlo.le.trans hg.1, hg.2.trans p.pars.hhi.le⟩
  hd_x := fun g hg => p.s.hd_x g ⟨p.pars.hlo.le.trans hg.1, hg.2.trans p.pars.hhi.le⟩
  hd_r := fun g hg => p.s.hd_r g ⟨p.pars.hlo.le.trans hg.1, hg.2.trans p.pars.hhi.le⟩
  hd_O := fun g hg => p.s.hd_O g ⟨p.pars.hlo.le.trans hg.1, hg.2.trans p.pars.hhi.le⟩

/-- 分支 4d-内点：`u = 1`（`centralC p.X`）、`g ∈ (-p.X, p.G)`，使用截断条带 `mainStrip p`
    的 `strip_stop_upper_rail` 搭配 `p.rt` 第 `0` 号保护点排除支撑。 -/
theorem centralC_upper_open_no_support_of_strip (p : Plan)
    (hθ : ∀ r ∈ Icc (-p.X) p.G, 0.27 ≤ r + p.s.angle r ∧ r + p.s.angle r ≤ 0.34)
    (hcurv : ∀ r ∈ Ioo (-p.X) p.G, p.s.curvature 1 r < 2)
    {g s : ℝ} {v : P} (hg : g ∈ Ioo (-p.X) p.G)
    (hsupp : Support p.built.K (centralC p.X) (p.s.rail 1 g) s v) : False := by
  let S := mainStrip p
  have hp := p.pars
  have hC := DT.Lean21I.centralC_bounds p
  have hbc := DT.Lean21I.bounds_coords p (plan_bounds p)
  have hmem : ∀ᶠ r in 𝓝 g, S.rail 1 r ∈ p.built.K :=
    Filter.mem_of_superset (Ioo_mem_nhds hg.1 hg.2) fun r hr => upper_mem_K p (Ioo_subset_Icc_self hr)
  have hmate : S.rail (-1) g ∈ p.built.K := lower_mem_K p (Ioo_subset_Icc_self hg)
  have hcos : ∀ r ∈ Ioo S.lo S.hi, 0.8 < Real.cos (S.normalAngle 1 r - S.normalAngle 1 g) := by
    intro r hr
    have h1 := hθ r (Ioo_subset_Icc_self hr)
    have h2 := hθ g (Ioo_subset_Icc_self hg)
    have hdiff_lo : -(0.1 : ℝ) < S.normalAngle 1 r - S.normalAngle 1 g := by
      simp only [S, mainStrip, StripData.normalAngle, StripData.angle]; unfold StripData.angle at h1 h2; linarith
    have hdiff_hi : S.normalAngle 1 r - S.normalAngle 1 g < 0.1 := by
      simp only [S, mainStrip, StripData.normalAngle, StripData.angle]; unfold StripData.angle at h1 h2; linarith
    have hm : Real.cos 0.1 ≤ Real.cos (S.normalAngle 1 r - S.normalAngle 1 g) := by
      rw [← Real.cos_abs (S.normalAngle 1 r - S.normalAngle 1 g)]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, (abs_lt.mpr ⟨hdiff_lo, hdiff_hi⟩).le.trans (by linarith [Real.pi_gt_three])⟩
        ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
        (abs_lt.mpr ⟨hdiff_lo, hdiff_hi⟩).le
    have hb := DT.Lean18N.cos_bounds_12 (0.1 : ℝ)
    simp only [DT.Lean18N.cosHi12', DT.Lean18N.cosLo10'] at hb; norm_num at hb
    linarith [hb.1, hm]
  -- 保护点 `b = p.T + 0.18 • unitVec 0.688` 对整段上轨均有余量 > 0.084 > 0
  have hguard : ∃ b ∈ p.built.K, 2 * ‖b - S.rail 1 g‖ ^ 2 < ⟪S.normal 1 g, b - S.rail 1 g⟫ := by
    refine ⟨p.T + (0.18 : ℝ) • unitVec 0.688, rt0_mem_K p, ?_⟩
    have hcs688 : (0.772 : ℝ) < Real.cos 0.688 ∧ Real.cos 0.688 < 0.773 := by
      have hb := DT.Lean18N.cos_bounds_12 (0.688 : ℝ)
      simp only [DT.Lean18N.cosHi12', DT.Lean18N.cosLo10'] at hb; norm_num at hb; exact ⟨by linarith, by linarith⟩
    have hsn688 : (0.634 : ℝ) < Real.sin 0.688 ∧ Real.sin 0.688 < 0.636 := by
      have hb := DT.Lean18N.sin_bounds_11_nn (t := (0.688 : ℝ)) (by norm_num)
      simp only [DT.Lean18N.sinLo11', DT.Lean18N.sinHi11'] at hb; norm_num at hb; exact ⟨by linarith, by linarith⟩
    have hgx_lo : centralC p.X 0 ≤ p.s.rail 1 g 0 := by
      have h := (DT.Lean20M.ideal_rail_top_x_strictMono p.ideal).1.monotoneOn
        ⟨le_rfl, hp.hXG⟩ (Ioo_subset_Icc_self hg) hg.1.le
      rwa [p.ideal.top] at h
    have hgx_hi : p.s.rail 1 g 0 ≤ p.T 0 :=
      (DT.Lean20M.ideal_rail_top_x_strictMono p.ideal).1.monotoneOn
        (Ioo_subset_Icc_self hg) ⟨hp.hXG, le_rfl⟩ hg.2.le
    have hgy_lo : p.T 1 ≤ p.s.rail 1 g 1 :=
      (DT.Lean20M.ideal_rail_top_y_strictAnti p.ideal).1.antitoneOn
        (Ioo_subset_Icc_self hg) ⟨hp.hXG, le_rfl⟩ hg.2.le
    have hgy_hi : p.s.rail 1 g 1 ≤ centralC p.X 1 :=
      ((DT.Lean20M.ideal_rail_top_y_strictAnti p.ideal).2 g (Ioo_subset_Icc_self hg)).1
    have hθg := hθ g (Ioo_subset_Icc_self hg)
    have hcs_lo : (0.942 : ℝ) < Real.cos (g + p.s.angle g) := by
      have hm := Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith, by linarith [Real.pi_gt_three]⟩
        ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ hθg.2
      have hb := DT.Lean18N.cos_bounds_12 (0.34 : ℝ)
      simp only [DT.Lean18N.cosHi12', DT.Lean18N.cosLo10'] at hb; norm_num at hb; linarith [hb.1, hm]
    have hsn_lo : (0.266 : ℝ) < Real.sin (g + p.s.angle g) := by
      have hm := Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
        ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ hθg.1
      have hb := DT.Lean18N.sin_bounds_11_nn (t := (0.27 : ℝ)) (by norm_num)
      simp only [DT.Lean18N.sinLo11', DT.Lean18N.sinHi11'] at hb; norm_num at hb; linarith [hb.1, hm]
    have hsn_hi : Real.sin (g + p.s.angle g) < 0.334 := by
      have hm := Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
        ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ hθg.2
      have hb := DT.Lean18N.sin_bounds_11_nn (t := (0.34 : ℝ)) (by norm_num)
      simp only [DT.Lean18N.sinLo11', DT.Lean18N.sinHi11'] at hb; norm_num at hb; linarith [hb.2, hm]
    have hdx_lo : (0.138 : ℝ) < (p.T + (0.18 : ℝ) • unitVec 0.688 - S.rail 1 g) 0 := by
      change (0.138 : ℝ) < p.T 0 + 0.18 * Real.cos 0.688 - p.s.rail 1 g 0
      nlinarith only [hbc.1, hcs688.1, hgx_hi]
    have hdx_hi : (p.T + (0.18 : ℝ) • unitVec 0.688 - S.rail 1 g) 0 < 0.193 := by
      change p.T 0 + 0.18 * Real.cos 0.688 - p.s.rail 1 g 0 < 0.193
      nlinarith only [hbc.2.1, hcs688.2, hgx_lo, hC.1]
    have hdy_lo : (-0.056 : ℝ) < (p.T + (0.18 : ℝ) • unitVec 0.688 - S.rail 1 g) 1 := by
      change (-0.056 : ℝ) < p.T 1 + 0.18 * Real.sin 0.688 - p.s.rail 1 g 1
      nlinarith only [hbc.2.2.1, hsn688.1, hgy_hi, hC.2.2.2]
    have hdy_hi : (p.T + (0.18 : ℝ) • unitVec 0.688 - S.rail 1 g) 1 < 0.115 := by
      change p.T 1 + 0.18 * Real.sin 0.688 - p.s.rail 1 g 1 < 0.115
      nlinarith only [hbc.2.2.2.1, hsn688.2, hgy_lo]
    rw [norm_sq_eq_coords, dot2]
    have hn0 : S.normal 1 g 0 = Real.cos (g + p.s.angle g) := by
      simp [StripData.normal, StripData.normalAngle, StripData.angle, S, mainStrip]
    have hn1 : S.normal 1 g 1 = Real.sin (g + p.s.angle g) := by
      simp [StripData.normal, StripData.normalAngle, StripData.angle, S, mainStrip]
    rw [hn0, hn1]
    nlinarith only [hdx_lo, hdx_hi, hdy_lo, hdy_hi, hcs_lo, hsn_lo, hsn_hi]
  have hsupp' : Support p.built.K (S.rail 1 g) (S.rail 1 (-p.X)) s v := by
    change Support p.built.K (p.s.rail 1 g) (p.s.rail 1 (-p.X)) s v
    rw [p.ideal.top]
    exact support_swap hsupp
  exact S.strip_stop_upper_rail hg ⟨le_rfl, hp.hXG⟩ hg.1.ne' hmem hmate hcurv hcos hguard hsupp'

/-- **总装定理：`p.central` 对 `p.upper (-p.X)` 全域 `Tiles`**（明确暴露剩余的三项分析输入：
    上轨法线角范围 `[0.27, 0.34]`、上轨曲率 `< 2`、以及单端点对 `(centralC p.X, p.T)` 的 `Four`）。 -/
theorem central_upper_tiles_of_angle_and_C (p : Plan)
    (hθ : ∀ r ∈ Icc (-p.X) p.G, 0.27 ≤ r + p.s.angle r ∧ r + p.s.angle r ≤ 0.34)
    (hcurv : ∀ r ∈ Ioo (-p.X) p.G, p.s.curvature 1 r < 2)
    (hCT : Four p.built.K (centralC p.X) p.T) :
    Tiles p.built p.built.K p.central (p.upper (-p.X)) := by
  rintro x ⟨u, hu, rfl⟩ y ⟨g, hg, rfl⟩
  dsimp only
  rw [← cArc_eq_centralArcPt]
  rcases hg.1.eq_or_lt with rfl | hg_gt
  · exact central_upper_seam_agrees p hu
  · rcases hu.2.eq_or_lt with rfl | hu_lt
    · rw [← cCorner, cCorner_eq_centralC]
      rcases hg.2.eq_or_lt with rfl | hg_lt
      · exact agrees_of_four_left p hCT
      · exact agrees_of_support_false p
          (fun _ _ hs => centralC_upper_open_no_support_of_strip p hθ hcurv ⟨hg_gt, hg_lt⟩ hs)
    · exact central_upper_nonC_tiles_of_angle p hθ
        (cArc p.X u, centralArcLabel p.X u) ⟨u, ⟨hu.1, hu_lt⟩, by rw [cArc_eq_centralArcPt]⟩
        (p.s.rail 1 g, p.u g) ⟨g, hg, rfl⟩

#print axioms turn_unit_zCorner_neg
#print axioms turn_unit_zCorner_neg_of_eq
#print axioms turn_cArc_lower_C_pos
#print axioms turn_C_lower_upper_pos
#print axioms unit_circle_four_of_inner_lt_one
#print axioms cArc_dist_centralZ_ge_label
#print axioms central_lower_seam_agrees
#print axioms central_lower_open_four
#print axioms centralC_lower_open_no_support
#print axioms centralC_bot_four
#print axioms central_lower_tiles
#print axioms central_upper_seam_agrees
#print axioms inner_cArc_upper_lt_one_uncond
#print axioms central_upper_unit_tiles_uncond
#print axioms inner_cArc_upper_lt_one_of_angle
#print axioms central_upper_unit_tiles_of_angle
#print axioms central_upper_corner_four_of_angle
#print axioms central_upper_nonC_tiles_of_angle
#print axioms centralC_upper_open_no_support_of_strip
#print axioms central_upper_tiles_of_angle_and_C

end

end DT.Lean23O
