import Mixed22

open Real Set Filter Topology DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open scoped RealInnerProductSpace Classical

namespace DT.Lean23H
noncomputable section

/-!
# Lean23H：同下轨无支持与 `Tiles`（含截断条带与双端点严格交叉封锁）

本模块严格针对 `p : Plan` 的真实下轨区间 `Icc (-p.X) p.G` 与短下轨区间 `Icc p.H p.G`：
1. **截断 `StripData`**：由于 `p.s.lo < -p.X` 且 `p.G < p.s.hi`，`K` 不一定包含扩展段。
   通过 `restrictStrip` 将 `p.s` 截断到 `[a, b] ⊆ [p.s.lo, p.s.hi]`（宽度 `b - a ≤ p.s.hi - p.s.lo < 0.46`），
   仅要求 `K` 包含截断区间上的轨道点。
2. **真实负曲率**：由 `p.ideal.ode` 与 `odeR_neg_on_admissibleTube` 推出 `p.s.x' g < 0`，
   从而在整段 `Icc (-p.X) p.G` 上 `p.s.curvature (-1) g < 0`。
3. **至少一内点无支持**：在截断 `StripData` 上直接调用 `StripData.strip_stop_lower_rail_any_interior`，
   覆盖 `Icc (-p.X) p.G` 与 `Icc p.H p.G` 的全部内点-内点、内点-端点、端点-内点相异参数对。
4. **双端点无支持（无需外部 `Four` 见证或坐标表）**：
   利用严格单调投影 `rail_proj_strictMonoOn`、`lower_rail_inner_normal_neg` 与 `strip_center_power_pos`，
   构造下轨弦 `(p_b(g₁), p_b(g₂))` 与内点门 `(p_b(g_m), p_t(g_m))` 的严格内交点 `M`，
   在 `s > 0` 时用仿射根轴函数 `φ` 得到 `0 ≤ φ(M) < 0` 矛盾，在 `s = 0` 时用 `unique_normal` 得到 `v = 0` 矛盾。
   随后以 `realized p : p.Data`、`(layout p).numbers : p.Bounds` 及 `ideal_rail_top_x_strictMono` /
   `ideal_rail_top_y_strictAnti` 放电粗坐标界（余量均大于 `0.1`），完全闭合
   `(-p.X, p.G)` 与 `(p.H, p.G)` 两组双端点（含交换顺序）的无支持结论。
5. **全区间 `Tiles` 汇总**：同时给出一般 `W` 版本、`p.built.K` 版本，以及经由 `pull` 与
   `realSim_pow_f` 传递给所有复制层 `j ≥ 1` 的 `p.pool` 与 `p.built.K` 版本。
-/

/-! ## 1. 截断 `StripData` -/

/-- 将 `S : StripData` 截断到子闭区间 `[a, b] ⊆ [S.lo, S.hi]`，保留全部 ODE 与几何定义。 -/
def restrictStrip (S : StripData) {a b : ℝ} (ha : S.lo ≤ a) (hb : b ≤ S.hi) : StripData where
  lo := a
  hi := b
  O := S.O
  r := S.r
  x := S.x
  x' := S.x'
  width_lt := lt_of_le_of_lt (by linarith) S.width_lt
  hx_lo := fun g hg => S.hx_lo g ⟨ha.trans hg.1, hg.2.trans hb⟩
  hx_hi := fun g hg => S.hx_hi g ⟨ha.trans hg.1, hg.2.trans hb⟩
  hr_pos := fun g hg => S.hr_pos g ⟨ha.trans hg.1, hg.2.trans hb⟩
  hxp_pos := fun g hg => S.hxp_pos g ⟨ha.trans hg.1, hg.2.trans hb⟩
  hd_x := fun g hg => S.hd_x g ⟨ha.trans hg.1, hg.2.trans hb⟩
  hd_r := fun g hg => S.hd_r g ⟨ha.trans hg.1, hg.2.trans hb⟩
  hd_O := fun g hg => S.hd_O g ⟨ha.trans hg.1, hg.2.trans hb⟩

/-- 主下轨/主上轨的真实闭区间截断条带 `[-p.X, p.G]`。 -/
def primaryStrip (p : Plan) : StripData :=
  restrictStrip p.s p.pars.hlo.le p.pars.hhi.le

/-- 短下轨/短上轨的真实闭区间截断条带 `[p.H, p.G]`。 -/
def shortStrip (p : Plan) : StripData :=
  restrictStrip p.s p.pars.hH_mem.1 p.pars.hhi.le

/-! ## 2. 真实下轨严格负曲率 -/

/-- 对任意 `StripData`，若 `g ∈ [S.lo, S.hi]` 且 `S.x' g < 0`，则下轨带号曲率 `S.curvature (-1) g < 0`。 -/
theorem lower_curvature_neg_of_x'_neg (S : StripData) {g : ℝ}
    (hg : g ∈ Icc S.lo S.hi) (hxp : S.x' g < 0) :
    S.curvature (-1) g < 0 := by
  have hc : 0 < S.c g := S.c_pos hg
  have hr : 0 < S.r g := S.hr_pos g hg
  have hden : 0 < S.r g * (1 - (-1 : ℝ) * S.c g) := by nlinarith
  have hnum : (-1 : ℝ) * (S.c g + (-1 : ℝ) * S.x' g) < 0 := by linarith
  exact div_neg_of_neg_of_pos hnum hden

/-- 在 `p : Plan` 的真实主区间 `Icc (-p.X) p.G` 上，`p.s.x' g < 0`。 -/
theorem plan_x'_neg_on_Icc (p : Plan) {g : ℝ} (hg : g ∈ Icc (-p.X) p.G) :
    p.s.x' g < 0 := by
  have hp := p.pars
  have hmem : g ∈ Icc p.s.lo p.s.hi := ⟨hp.hlo.le.trans hg.1, hg.2.trans hp.hhi.le⟩
  have ht : g ∈ times p.X := ⟨hg.1, hg.2.trans hp.hG_icc.2⟩
  have hU_tube : p.U ∈ Icc (1.59 : ℝ) 1.60 := DT.Transfer19.UIv_subset_tube hp.hU_iv
  have hg_tube : g ∈ Icc (-0.75 : ℝ) (-0.28) := in_tube_time hp.hX_ioo hp.hcosX ht
  have hx_tube : p.s.x g ∈ DT.admissibleSlice g := p.ideal.sel.a.tube ht
  rw [p.ideal.ode g hmem]
  exact DT.Lean15I.odeR_neg_on_admissibleTube hU_tube hg_tube hx_tube

/-- 在 `p : Plan` 的真实主区间 `Icc (-p.X) p.G` 上，下轨带号曲率严格为负。 -/
theorem plan_lower_curvature_neg_on_Icc (p : Plan) {g : ℝ} (hg : g ∈ Icc (-p.X) p.G) :
    p.s.curvature (-1) g < 0 := by
  have hp := p.pars
  have hmem : g ∈ Icc p.s.lo p.s.hi := ⟨hp.hlo.le.trans hg.1, hg.2.trans hp.hhi.le⟩
  exact lower_curvature_neg_of_x'_neg p.s hmem (plan_x'_neg_on_Icc p hg)

/-- 在 `p : Plan` 的短区间 `Icc p.H p.G` 上，下轨带号曲率严格为负。 -/
theorem plan_lower_curvature_neg_on_short (p : Plan) {g : ℝ} (hg : g ∈ Icc p.H p.G) :
    p.s.curvature (-1) g < 0 :=
  plan_lower_curvature_neg_on_Icc p ⟨p.pars.hXH.trans hg.1, hg.2⟩

/-! ## 3. 至少含一严格内点的下轨无支持（截断条带，不依赖扩展段） -/

/-- 通用子区间版：对任意 `[a, b] ⊆ [-p.X, p.G]` 与任意包含 `[a, b]` 上下轨的 `K`，
    只要 `g₁, g₂ ∈ [a, b]` 相异且至少一点为开区间 `(a, b)` 的严格内点，就不存在 `Support K`。 -/
theorem no_support_lower_any_interior_on_Icc (p : Plan) {K : Set P} {a b g₁ g₂ s : ℝ} {v : P}
    (ha : -p.X ≤ a) (hb : b ≤ p.G)
    (hlow : ∀ g ∈ Icc a b, p.s.rail (-1) g ∈ K)
    (hup : ∀ g ∈ Ioo a b, p.s.rail 1 g ∈ K)
    (h1 : g₁ ∈ Icc a b) (h2 : g₂ ∈ Icc a b) (hne : g₁ ≠ g₂)
    (hint : g₁ ∈ Ioo a b ∨ g₂ ∈ Ioo a b)
    (hsupp : Support K (p.s.rail (-1) g₁) (p.s.rail (-1) g₂) s v) : False := by
  let S' := restrictStrip p.s (p.pars.hlo.le.trans ha) (hb.trans p.pars.hhi.le)
  have hcurv : ∀ g ∈ Ioo S'.lo S'.hi, S'.curvature (-1) g < 0 := by
    intro g hg
    exact plan_lower_curvature_neg_on_Icc p ⟨ha.trans hg.1.le, hg.2.le.trans hb⟩
  exact S'.strip_stop_lower_rail_any_interior h1 h2 hne hint hlow hup hcurv hsupp

/-- 主区间 `Icc (-p.X) p.G` 下轨：相异且至少一点严格内点时无 `Support K`。 -/
theorem no_support_lower_primary_any_interior (p : Plan) {K : Set P} {g₁ g₂ s : ℝ} {v : P}
    (hlow : ∀ g ∈ Icc (-p.X) p.G, p.s.rail (-1) g ∈ K)
    (hup : ∀ g ∈ Ioo (-p.X) p.G, p.s.rail 1 g ∈ K)
    (h1 : g₁ ∈ Icc (-p.X) p.G) (h2 : g₂ ∈ Icc (-p.X) p.G) (hne : g₁ ≠ g₂)
    (hint : g₁ ∈ Ioo (-p.X) p.G ∨ g₂ ∈ Ioo (-p.X) p.G)
    (hsupp : Support K (p.s.rail (-1) g₁) (p.s.rail (-1) g₂) s v) : False :=
  no_support_lower_any_interior_on_Icc p le_rfl le_rfl hlow hup h1 h2 hne hint hsupp

/-- 短区间 `Icc p.H p.G` 下轨：相异且至少一点严格内点时无 `Support K`。 -/
theorem no_support_lower_short_any_interior (p : Plan) {K : Set P} {g₁ g₂ s : ℝ} {v : P}
    (hlow : ∀ g ∈ Icc p.H p.G, p.s.rail (-1) g ∈ K)
    (hup : ∀ g ∈ Ioo p.H p.G, p.s.rail 1 g ∈ K)
    (h1 : g₁ ∈ Icc p.H p.G) (h2 : g₂ ∈ Icc p.H p.G) (hne : g₁ ≠ g₂)
    (hint : g₁ ∈ Ioo p.H p.G ∨ g₂ ∈ Ioo p.H p.G)
    (hsupp : Support K (p.s.rail (-1) g₁) (p.s.rail (-1) g₂) s v) : False :=
  no_support_lower_any_interior_on_Icc p p.pars.hXH le_rfl hlow hup h1 h2 hne hint hsupp

/-! ## 4. 纯解析交叉点定理：无需 `Four` 见证直接封锁下轨双端点（含 `s = 0`） -/

/-- 圆幂严格正性：对任意 `StripData` 与相异参数 `g ≠ g_m`，
    轨道点 `S.rail σ g` 严格位于圆 `(S.O g_m, S.r g_m)` 之外。 -/
theorem strip_center_power_pos (S : StripData) {σ g_m g : ℝ}
    (hσ : σ ^ 2 = 1) (hm : g_m ∈ Icc S.lo S.hi) (hg : g ∈ Icc S.lo S.hi) (hne : g ≠ g_m) :
    S.r g_m ^ 2 < ‖S.O g_m - S.rail σ g‖ ^ 2 := by
  rcases hne.lt_or_gt with hlt | hgt
  · let d : ℝ := g_m - g
    let γ : ℝ → ℝ := fun t => g + t
    have hd : 0 < d := sub_pos.mpr hlt
    have hγ_mem : ∀ t ∈ Icc 0 d, γ t ∈ Icc S.lo S.hi := fun t ht =>
      ⟨by linarith [hg.1, ht.1], by linarith [hm.2, ht.2]⟩
    have hinc := growth (f := fun t => ‖S.O (γ t) - S.rail σ g‖ ^ 2 - (S.r (γ t)) ^ 2) hd (by
      intro t ht
      have hgt' : γ t ∈ Icc S.lo S.hi := hγ_mem t ht
      have hdγ : HasDerivAt γ 1 t := by
        have h : HasDerivAt (fun u : ℝ => g + u) (0 + 1) t :=
          (hasDerivAt_const t g).add (hasDerivAt_id' t)
        simpa [γ] using h
      have hO : HasDerivAt (fun u => S.O (γ u)) (S.centerDeriv (γ t)) t := by
        have h := (S.hd_O (γ t) hgt').scomp t hdγ
        simpa [Function.comp_def, StripData.centerDeriv, StripData.centerSpeed,
          StripData.c, one_smul] using h
      have hr : HasDerivAt (fun u => S.r (γ u)) (S.rDeriv (γ t)) t := by
        have h := (S.hd_r (γ t) hgt').comp t hdγ
        simpa [Function.comp_def, StripData.rDeriv, mul_one] using h
      refine ⟨_, (hO.sub_const (S.rail σ g)).norm_sq.sub (hr.pow 2), ?_⟩
      intro ht_pos _
      have hA := S.inner_center_sub_rail_deriv (σ := σ) hσ hgt'
      have hB := S.inner_rail_sub_centerDeriv_pos_fwd (σ := σ) hσ hg hgt'
        (by dsimp [γ]; linarith)
      simp only [inner_sub_right, real_inner_comm (S.centerDeriv (γ t)), Nat.cast_ofNat,
        show 2 - 1 = 1 from rfl, pow_one] at hA hB ⊢
      linarith)
    have h0 : ‖S.O (γ 0) - S.rail σ g‖ ^ 2 - (S.r (γ 0)) ^ 2 = 0 := by
      have heq : γ 0 = g := by simp [γ]
      rw [heq, S.norm_sq_center_sub_rail, sub_self]
    have hd_eq : γ d = g_m := by simp [γ, d]
    rw [h0, hd_eq] at hinc
    linarith
  · let d : ℝ := g - g_m
    let γ : ℝ → ℝ := fun t => g - t
    have hd : 0 < d := sub_pos.mpr hgt
    have hγ_mem : ∀ t ∈ Icc 0 d, γ t ∈ Icc S.lo S.hi := fun t ht =>
      ⟨by linarith [hm.1, ht.2], by linarith [hg.2, ht.1]⟩
    have hinc := growth (f := fun t => ‖S.O (γ t) - S.rail σ g‖ ^ 2 - (S.r (γ t)) ^ 2) hd (by
      intro t ht
      have hgt' : γ t ∈ Icc S.lo S.hi := hγ_mem t ht
      have hdγ : HasDerivAt γ (-1) t := by
        have h : HasDerivAt (fun u : ℝ => g - u) (0 - 1) t :=
          (hasDerivAt_const t g).sub (hasDerivAt_id' t)
        simpa [γ] using h
      have hO : HasDerivAt (fun u => S.O (γ u)) ((-1 : ℝ) • S.centerDeriv (γ t)) t := by
        have h := (S.hd_O (γ t) hgt').scomp t hdγ
        simpa [Function.comp_def, StripData.centerDeriv, StripData.centerSpeed,
          StripData.c] using h
      have hr : HasDerivAt (fun u => S.r (γ u)) (-(S.rDeriv (γ t))) t := by
        have h := (S.hd_r (γ t) hgt').comp t hdγ
        simpa [Function.comp_def, StripData.rDeriv] using h
      refine ⟨_, (hO.sub_const (S.rail σ g)).norm_sq.sub (hr.pow 2), ?_⟩
      intro ht_pos _
      have hA : ⟪S.O (γ t) - S.rail σ (γ t), (-1 : ℝ) • S.centerDeriv (γ t)⟫ =
          S.r (γ t) * -(S.rDeriv (γ t)) := by
        rw [real_inner_smul_right, S.inner_center_sub_rail_deriv (σ := σ) hσ hgt']
        ring
      have hB := S.inner_rail_sub_centerDeriv_pos_rev (σ := σ) hσ hg hgt'
        (by dsimp [γ]; linarith)
      simp only [inner_sub_right, real_inner_comm ((-1 : ℝ) • S.centerDeriv (γ t)), Nat.cast_ofNat,
        show 2 - 1 = 1 from rfl, pow_one] at hA hB ⊢
      linarith)
    have h0 : ‖S.O (γ 0) - S.rail σ g‖ ^ 2 - (S.r (γ 0)) ^ 2 = 0 := by
      have heq : γ 0 = g := by simp [γ]
      rw [heq, S.norm_sq_center_sub_rail, sub_self]
    have hd_eq : γ d = g_m := by simp [γ, d]
    rw [h0, hd_eq] at hinc
    linarith

private lemma eq_zero_of_ortho_eVec {w : P} {g : ℝ}
    (hwe : ⟪w, eVec g⟫ = 0) (hwn : ⟪w, rot90 (eVec g)⟫ = 0) : w = 0 := by
  have h1 : w 0 * Real.cos g + w 1 * Real.sin g = 0 := by
    rw [dot2, eVec_zero, eVec_one] at hwe; exact hwe
  have h2 : w 0 * (-Real.sin g) + w 1 * Real.cos g = 0 := by
    rw [dot2, rot90_zero, rot90_one, eVec_zero, eVec_one] at hwn; exact hwn
  have hsq : Real.cos g ^ 2 + Real.sin g ^ 2 = 1 := Real.cos_sq_add_sin_sq g
  apply PiLp.ext; intro i; fin_cases i
  · change w 0 = 0
    linear_combination Real.cos g * h1 - Real.sin g * h2 - w 0 * hsq
  · change w 1 = 0
    linear_combination Real.sin g * h1 + Real.cos g * h2 - w 1 * hsq

private lemma cross_identity_eVec (p1 p2 M mb : P) (g : ℝ) :
    ⟪M - mb, rot90 (eVec g)⟫ * ⟪p2 - p1, eVec g⟫ -
      ⟪M - mb, eVec g⟫ * ⟪p2 - p1, rot90 (eVec g)⟫ =
    turn p1 p2 M - turn p1 p2 mb := by
  have hsq : Real.cos g ^ 2 + Real.sin g ^ 2 = 1 := Real.cos_sq_add_sin_sq g
  rw [dot2, dot2, dot2, dot2]
  simp only [PiLp.sub_apply, rot90_zero, rot90_one, eVec_zero, eVec_one]
  unfold turn
  linear_combination ((M 1 - mb 1) * (p2 0 - p1 0) - (M 0 - mb 0) * (p2 1 - p1 1)) * hsq

private lemma radical_affine (s : ℝ) (v p1 O : P) (r t : ℝ) (a b : P) :
    let φ := fun z : P => (val s v z - val s v p1) - s * (‖O - z‖ ^ 2 - r ^ 2)
    φ ((1 - t) • a + t • b) = (1 - t) * φ a + t * φ b := by
  dsimp only
  unfold val
  simp only [← real_inner_self_eq_norm_sq, dot2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- 纯解析双端点封锁定理：
    若 `g₁ < g_m < g₂` 均在 `S` 内，下轨严格负曲率，`K` 包含 `p_b(g₁), p_b(g₂), p_b(g_m), p_t(g_m)`，
    且两端点在门法向 `rot90 (eVec g_m)` 上均严格低于 `p_t(g_m)`，则 `(p_b(g₁), p_b(g₂))`
    不可能有 `Support K`（同时覆盖 `s > 0` 圆周支撑与 `s = 0` 半平面直线支撑）。 -/
theorem no_support_lower_endpoints_of_gate (S : StripData) {K : Set P} {g₁ g_m g₂ s : ℝ} {v : P}
    (h1 : g₁ ∈ Icc S.lo S.hi) (hm : g_m ∈ Icc S.lo S.hi) (h2 : g₂ ∈ Icc S.lo S.hi)
    (hlt1 : g₁ < g_m) (hlt2 : g_m < g₂)
    (hcurv : ∀ g ∈ Ioo S.lo S.hi, S.curvature (-1) g < 0)
    (hk1 : S.rail (-1) g₁ ∈ K) (hk2 : S.rail (-1) g₂ ∈ K)
    (hkm_b : S.rail (-1) g_m ∈ K) (hkm_t : S.rail 1 g_m ∈ K)
    (hbelow1 : ⟪rot90 (eVec g_m), S.rail (-1) g₁ - S.rail 1 g_m⟫ < 0)
    (hbelow2 : ⟪rot90 (eVec g_m), S.rail (-1) g₂ - S.rail 1 g_m⟫ < 0)
    (hsupp : Support K (S.rail (-1) g₁) (S.rail (-1) g₂) s v) : False := by
  have hσb : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have hσt : (1 : ℝ) ^ 2 = 1 := by norm_num
  set p1 := S.rail (-1) g₁
  set p2 := S.rail (-1) g₂
  set mb := S.rail (-1) g_m
  set mt := S.rail 1 g_m
  set eg := eVec g_m
  set ng := rot90 (eVec g_m)
  -- 1. 沿前进轴 `eg = eVec g_m` 严格单调，得到弦 `(p1, p2)` 与门线 `⟪·, eg⟫ = ⟪mb, eg⟫` 的内交点 `M`
  have hmono_e := S.rail_proj_strictMonoOn hσb hm
  have hp1_lt_mb : ⟪p1, eg⟫ < ⟪mb, eg⟫ := hmono_e h1 hm hlt1
  have hmb_lt_p2 : ⟪mb, eg⟫ < ⟪p2, eg⟫ := hmono_e hm h2 hlt2
  set lam : ℝ := (⟪mb, eg⟫ - ⟪p1, eg⟫) / (⟪p2, eg⟫ - ⟪p1, eg⟫)
  have hden_lam : 0 < ⟪p2, eg⟫ - ⟪p1, eg⟫ := by linarith
  have hlam_pos : 0 < lam := div_pos (by linarith) hden_lam
  have hlam_lt1 : lam < 1 := (div_lt_one hden_lam).mpr (by linarith)
  have h1lam_pos : 0 < 1 - lam := by linarith
  set M : P := (1 - lam) • p1 + lam • p2
  have hM_e : ⟪M - mb, eg⟫ = 0 := by
    rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hmul : lam * (⟪p2, eg⟫ - ⟪p1, eg⟫) = ⟪mb, eg⟫ - ⟪p1, eg⟫ :=
      div_mul_cancel₀ _ hden_lam.ne'
    linarith
  -- 2. 由 `lower_rail_inner_normal_neg` 证出 `⟪ng, M - mb⟫ > 0`
  have hneg1 : ⟪S.normal (-1) g_m, p1 - mb⟫ < 0 :=
    S.lower_rail_inner_normal_neg hm h1 hlt1.ne' hcurv
  have hneg2 : ⟪S.normal (-1) g_m, p2 - mb⟫ < 0 :=
    S.lower_rail_inner_normal_neg hm h2 hlt2.ne hcurv
  have hnb_M_neg : ⟪S.normal (-1) g_m, M - mb⟫ < 0 := by
    have hrew : M - mb = (1 - lam) • (p1 - mb) + lam • (p2 - mb) := by
      dsimp only [M]; module
    rw [hrew, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    nlinarith
  have hnb_M_eq : ⟪S.normal (-1) g_m, M - mb⟫ = -S.x g_m * ⟪ng, M - mb⟫ := by
    have hrew : S.normal (-1) g_m = S.c g_m • eg - S.x g_m • ng := by
      apply PiLp.ext
      intro i
      fin_cases i
      · change S.normal (-1) g_m 0 = S.c g_m * eg 0 - S.x g_m * ng 0
        simp only [eg, ng, StripData.normal, StripData.normalAngle, eVec_zero, rot90_zero, eVec_one]
        have harg : g_m + (-1 : ℝ) * S.angle g_m = g_m - S.angle g_m := by ring
        rw [harg, Real.cos_sub, S.cos_angle hm, S.sin_angle hm]; ring
      · change S.normal (-1) g_m 1 = S.c g_m * eg 1 - S.x g_m * ng 1
        simp only [eg, ng, StripData.normal, StripData.normalAngle, eVec_one, rot90_one, eVec_zero]
        have harg : g_m + (-1 : ℝ) * S.angle g_m = g_m - S.angle g_m := by ring
        rw [harg, Real.sin_sub, S.cos_angle hm, S.sin_angle hm]; ring
    rw [hrew, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm (M - mb) eg, hM_e, mul_zero, zero_sub]
    ring
  have hng_M_gt_mb : 0 < ⟪ng, M - mb⟫ := by
    have hx := S.x_pos hm
    nlinarith [hnb_M_neg, hnb_M_eq]
  -- 3. 由两端点严格低于 `mt` 证出 `⟪ng, M - mt⟫ < 0`
  have hng_M_lt_mt : ⟪ng, M - mt⟫ < 0 := by
    have hrew : M - mt = (1 - lam) • (p1 - mt) + lam • (p2 - mt) := by
      dsimp only [M]; module
    rw [hrew, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    nlinarith
  -- 4. 门线方向 `mt - mb` 精确沿 `ng` 且长度为 `2 * r * x > 0`，从而 `M = (1 - μ) • mb + μ • mt`
  have hgate_vec : mt - mb = (2 * S.r g_m * S.x g_m) • ng := by
    have h := S.rail_top_sub_bot hm
    rw [← rot90_eVec_eq_normalVec] at h
    exact h
  have hgate_len_pos : 0 < 2 * S.r g_m * S.x g_m :=
    mul_pos (mul_pos (by norm_num) (S.hr_pos g_m hm)) (S.x_pos hm)
  have hng_norm_sq : ⟪ng, ng⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_rot90, norm_eVec]; norm_num
  have hng_gate : ⟪ng, mt - mb⟫ = 2 * S.r g_m * S.x g_m := by
    rw [hgate_vec, real_inner_smul_right, hng_norm_sq, mul_one]
  set mu : ℝ := ⟪ng, M - mb⟫ / (2 * S.r g_m * S.x g_m)
  have hmu_pos : 0 < mu := div_pos hng_M_gt_mb hgate_len_pos
  have hmu_lt1 : mu < 1 := by
    rw [div_lt_one hgate_len_pos]
    have hsplit : ⟪ng, M - mb⟫ - ⟪ng, mt - mb⟫ = ⟪ng, M - mt⟫ := by
      rw [← inner_sub_right]
      congr 1; module
    linarith
  have h1mu_pos : 0 < 1 - mu := by linarith
  have hM_gate : M = (1 - mu) • mb + mu • mt := by
    have heq_e : ⟪M - mb, eg⟫ = 0 := hM_e
    have heq_n : ⟪M - mb, ng⟫ = mu * (2 * S.r g_m * S.x g_m) := by
      rw [real_inner_comm]
      exact (div_mul_cancel₀ _ hgate_len_pos.ne').symm
    have hdiff_eq : M - mb = mu • (mt - mb) := by
      rw [hgate_vec, smul_smul]
      set w : P := M - mb - (mu * (2 * S.r g_m * S.x g_m)) • ng
      have hwe : ⟪w, eg⟫ = 0 := by
        dsimp only [w]
        rw [inner_sub_left, heq_e, real_inner_smul_left, inner_rot90_eVec,
          sub_self, Real.sin_zero]; ring
      have hwn : ⟪w, ng⟫ = 0 := by
        dsimp only [w]
        rw [inner_sub_left, heq_n, real_inner_smul_left, hng_norm_sq, mul_one, sub_self]
      have hw0 : w = 0 := eq_zero_of_ortho_eVec hwe hwn
      exact sub_eq_zero.mp hw0
    have : M = mb + mu • (mt - mb) := by
      rw [← hdiff_eq]; module
    rw [this]; module
  -- 5. 分 `s > 0` 与 `s = 0` 推出严格矛盾
  rcases hsupp.1.eq_or_lt with hs0 | hs_pos
  · -- `s = 0`：支撑直线同时过 `p1, p2` 与严格内点 `mb`，与 `turn p1 p2 mb ≠ 0` 矛盾
    subst hs0
    have hv12 : ⟪v, p2⟫ = ⟪v, p1⟫ := by
      have h := hsupp.2.2.1; unfold val at h; linarith
    have hv_mb_le : ⟪v, mb⟫ ≤ ⟪v, p1⟫ := by
      have h := hsupp.2.2.2 mb hkm_b; unfold val at h; linarith
    have hv_mt_le : ⟪v, mt⟫ ≤ ⟪v, p1⟫ := by
      have h := hsupp.2.2.2 mt hkm_t; unfold val at h; linarith
    have hv_M : ⟪v, M⟫ = ⟪v, p1⟫ := by
      dsimp only [M]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hv12]; ring
    have hv_M_gate : ⟪v, M⟫ = (1 - mu) * ⟪v, mb⟫ + mu * ⟪v, mt⟫ := by
      rw [hM_gate, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hv_mb_eq : ⟪v, mb⟫ = ⟪v, p1⟫ := by nlinarith
    have hturn_ne : turn p1 p2 mb ≠ 0 := by
      intro htz
      have hcol : turn p1 p2 M = 0 := by
        dsimp only [M]
        unfold turn
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hdiff : turn p1 p2 M - turn p1 p2 mb = -turn p1 p2 mb := by rw [hcol, zero_sub]
      have hcross : ⟪M - mb, ng⟫ * ⟪p2 - p1, eg⟫ - ⟪M - mb, eg⟫ * ⟪p2 - p1, ng⟫ =
          turn p1 p2 M - turn p1 p2 mb :=
        cross_identity_eVec p1 p2 M mb g_m
      have h1_pos : 0 < ⟪M - mb, ng⟫ := by rw [real_inner_comm]; exact hng_M_gt_mb
      have h2_pos : 0 < ⟪p2 - p1, eg⟫ := by rw [inner_sub_left]; linarith
      have hcross_pos : 0 < ⟪M - mb, ng⟫ * ⟪p2 - p1, eg⟫ := mul_pos h1_pos h2_pos
      rw [hM_e, zero_mul, sub_zero, hdiff, htz, neg_zero] at hcross
      linarith
    have hv0 : v = 0 := by
      rcases lt_or_gt_of_ne hturn_ne with hlt | hgt
      · have hta : 0 < turn p2 p1 mb := by
          have : turn p2 p1 mb = -turn p1 p2 mb := by unfold turn; ring
          linarith
        exact unique_normal hta hv12.symm (by linarith)
      · exact unique_normal hgt hv12 hv_mb_eq
    have hnorm := hsupp.2.1
    simp [hv0] at hnorm
  · -- `s > 0`：仿射根轴函数 `φ(z) = (val s v z - val s v p1) - s * (‖z - O_m‖² - r_m²)` 在 `M` 处矛盾
    let φ : P → ℝ := fun z => (val s v z - val s v p1) - s * (‖S.O g_m - z‖ ^ 2 - S.r g_m ^ 2)
    have hφ_aff : ∀ (t : ℝ) (a b : P), φ ((1 - t) • a + t • b) = (1 - t) * φ a + t * φ b :=
      radical_affine s v p1 (S.O g_m) (S.r g_m)
    have hpow1 : S.r g_m ^ 2 < ‖S.O g_m - p1‖ ^ 2 :=
      strip_center_power_pos S hσb hm h1 hlt1.ne
    have hpow2 : S.r g_m ^ 2 < ‖S.O g_m - p2‖ ^ 2 :=
      strip_center_power_pos S hσb hm h2 hlt2.ne'
    have hφ1 : φ p1 < 0 := by
      dsimp only [φ]; rw [sub_self, zero_sub]
      linarith [mul_pos hs_pos (sub_pos.mpr hpow1)]
    have hφ2 : φ p2 < 0 := by
      dsimp only [φ]; rw [hsupp.2.2.1, sub_self, zero_sub]
      linarith [mul_pos hs_pos (sub_pos.mpr hpow2)]
    have hφM_neg : φ M < 0 := by
      rw [show M = (1 - lam) • p1 + lam • p2 from rfl, hφ_aff]
      exact add_neg (mul_neg_of_pos_of_neg h1lam_pos hφ1) (mul_neg_of_pos_of_neg hlam_pos hφ2)
    have hφmb : 0 ≤ φ mb := by
      dsimp only [φ]
      rw [S.norm_sq_center_sub_rail, sub_self, mul_zero, sub_zero]
      linarith [hsupp.2.2.2 mb hkm_b]
    have hφmt : 0 ≤ φ mt := by
      dsimp only [φ]
      rw [S.norm_sq_center_sub_rail, sub_self, mul_zero, sub_zero]
      linarith [hsupp.2.2.2 mt hkm_t]
    have hφM_nn : 0 ≤ φ M := by
      rw [hM_gate, hφ_aff]
      exact add_nonneg (mul_nonneg h1mu_pos.le hφmb) (mul_nonneg hmu_pos.le hφmt)
    exact (not_lt_of_ge hφM_nn hφM_neg).elim

/-! ## 5. 放电 `p : Plan` 下轨端点与上轨点的粗坐标界（余量均 `> 0.1`） -/

private lemma sin_neg_lt_of_Icc {g u : ℝ} (hlo : -(π / 2) ≤ g) (hhi : g ≤ -u) (hu : 0 < u) :
    Real.sin g ≤ -(u - u ^ 3 / 6) := by
  have h1 : Real.sin g ≤ Real.sin (-u) :=
    Real.strictMonoOn_sin.monotoneOn
      ⟨hlo, by linarith [Real.pi_gt_three]⟩
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ hhi
  rw [Real.sin_neg] at h1
  have h2 : u - u ^ 3 / 6 ≤ Real.sin u := by
    let f : ℝ → ℝ := fun t => Real.sin t - (t - t ^ 3 / 6)
    have hf : ∀ t : ℝ, HasDerivAt f (Real.cos t - (1 - t ^ 2 / 2)) t := by
      intro t
      have hsub := (Real.hasDerivAt_sin t).sub
        ((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6))
      convert hsub using 1; ring
    have hcos_lb : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t := by
      intro t ht
      let cfun : ℝ → ℝ := fun z => Real.cos z - (1 - z ^ 2 / 2)
      have hcf : ∀ z : ℝ, HasDerivAt cfun (-Real.sin z + z) z := by
        intro z
        have hsub := (Real.hasDerivAt_cos z).sub
          ((hasDerivAt_const z (1 : ℝ)).sub ((hasDerivAt_pow 2 z).div_const 2))
        convert hsub using 1; ring
      have hcmono : MonotoneOn cfun (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun z _ => (hcf z).continuousAt.continuousWithinAt)
          (fun z _ => (hcf z).differentiableAt.differentiableWithinAt)
          (fun z hz => by rw [(hcf z).deriv]; linarith [Real.sin_le (interior_subset hz : 0 ≤ z)])
      have h0 := hcmono (by simp) ht ht
      simp only [cfun, Real.cos_zero] at h0; linarith
    have hmono : MonotoneOn f (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hf t).continuousAt.continuousWithinAt)
        (fun t _ => (hf t).differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [(hf t).deriv]; linarith [hcos_lb t (interior_subset ht)])
    have h0 := hmono (by simp) hu.le hu.le
    simp only [f, Real.sin_zero] at h0; linarith
  linarith

private lemma cos_ge_of_Icc {g u : ℝ} (hlo : -u ≤ g) (hhi : g ≤ 0) :
    1 - u ^ 2 / 2 ≤ Real.cos g := by
  have h1 : Real.cos (-g) = Real.cos g := Real.cos_neg g
  rw [← h1]
  have ht : 0 ≤ -g := by linarith
  have htu : -g ≤ u := by linarith
  let cfun : ℝ → ℝ := fun z => Real.cos z - (1 - z ^ 2 / 2)
  have hcf : ∀ z : ℝ, HasDerivAt cfun (-Real.sin z + z) z := by
    intro z
    have hsub := (Real.hasDerivAt_cos z).sub
      ((hasDerivAt_const z (1 : ℝ)).sub ((hasDerivAt_pow 2 z).div_const 2))
    convert hsub using 1; ring
  have hcmono : MonotoneOn cfun (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun z _ => (hcf z).continuousAt.continuousWithinAt)
      (fun z _ => (hcf z).differentiableAt.differentiableWithinAt)
      (fun z hz => by rw [(hcf z).deriv]; linarith [Real.sin_le (interior_subset hz : 0 ≤ z)])
  have h0 := hcmono (by simp) ht ht
  simp only [cfun, Real.cos_zero] at h0
  nlinarith

private lemma rail_bot_coords (S : StripData) {g : ℝ} (hg : g ∈ Icc S.lo S.hi) :
    S.rail (-1) g 0 = S.O g 0 + S.r g * (Real.cos g * S.c g + Real.sin g * S.x g) ∧
    S.rail (-1) g 1 = S.O g 1 + S.r g * (Real.sin g * S.c g - Real.cos g * S.x g) := by
  constructor
  · simp only [StripData.rail, StripData.normal, StripData.normalAngle,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eVec_zero]
    have ha : g + (-1 : ℝ) * S.angle g = g - S.angle g := by ring
    rw [ha, Real.cos_sub, S.cos_angle hg, S.sin_angle hg]
  · simp only [StripData.rail, StripData.normal, StripData.normalAngle,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eVec_one]
    have ha : g + (-1 : ℝ) * S.angle g = g - S.angle g := by ring
    rw [ha, Real.sin_sub, S.cos_angle hg, S.sin_angle hg]

/-- `centralZ = p.s.rail (-1) (-p.X)` 的粗坐标界。 -/
theorem centralZ_bounds (p : Plan) :
    p.s.rail (-1) (-p.X) 0 < 0.9 ∧ p.s.rail (-1) (-p.X) 1 < -0.5 := by
  rw [p.ideal.bot]
  simp [centralZ]
  norm_num

/-- `p.bot = p.s.rail (-1) p.G` 的粗坐标界（由 `realized p : p.Data` 直接导出）。 -/
theorem bot_bounds (p : Plan) :
    p.s.rail (-1) p.G 0 < 0.9 ∧ p.s.rail (-1) p.G 1 < -0.5 := by
  have hd := realized p
  have hp := p.pars
  have hmem := hp.hG_mem
  have hrg : 0.688 < p.s.r p.G ∧ p.s.r p.G < 0.690 := by
    have h := hd.rg; norm_num [DT.Lean20D.QBox.mem, DT.Lean20D.rGBox] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hog0 : p.s.O p.G 0 < 0.392 := by
    have h := hd.gx; norm_num [DT.Lean20D.QBox.mem, DT.Lean20D.OG0Box] at h; linarith [h.2]
  have hog1 : p.s.O p.G 1 < -0.287 := by
    have h := hd.gy; norm_num [DT.Lean20D.QBox.mem, DT.Lean20D.OG1Box] at h; linarith [h.2]
  have hxlo : 0.55 < p.s.x p.G := p.s.hx_lo p.G hmem
  have hxhi : p.s.x p.G < 0.89 := p.s.hx_hi p.G hmem
  have hc_pos : 0 < p.s.c p.G := p.s.c_pos hmem
  have hc_sq : p.s.c p.G ^ 2 = 1 - p.s.x p.G ^ 2 := p.s.c_sq hmem
  have hc_lo : 0.45 < p.s.c p.G := by nlinarith
  have hc_hi : p.s.c p.G < 0.84 := by nlinarith
  have hsin_hi : Real.sin p.G ≤ -0.27 := by
    have h := sin_neg_lt_of_Icc (u := 0.283) (by linarith [hp.hG_icc.1, Real.pi_gt_three])
      hp.hG_icc.2 (by norm_num)
    linarith
  have hcos_hi : Real.cos p.G ≤ 1 := Real.cos_le_one p.G
  have hcos_lo : 0.95 < Real.cos p.G := by
    have h := cos_ge_of_Icc (u := 0.284) hp.hG_icc.1 (by linarith [hp.hG_icc.2])
    linarith
  obtain ⟨h0, h1⟩ := rail_bot_coords p.s hmem
  have ht0 : Real.cos p.G * p.s.c p.G + Real.sin p.G * p.s.x p.G < 0.70 := by
    have ha : Real.cos p.G * p.s.c p.G ≤ 1 * 0.84 :=
      mul_le_mul hcos_hi hc_hi.le hc_pos.le (by norm_num)
    have hb : Real.sin p.G * p.s.x p.G ≤ -0.27 * 0.55 := by nlinarith
    linarith
  have ht1 : Real.sin p.G * p.s.c p.G - Real.cos p.G * p.s.x p.G < -0.5 := by
    have ha : Real.sin p.G * p.s.c p.G ≤ -0.27 * 0.45 := by nlinarith
    have hb : 0.95 * 0.55 ≤ Real.cos p.G * p.s.x p.G := by nlinarith
    linarith
  constructor
  · rw [h0]; nlinarith [hrg.1, hrg.2, hog0, ht0]
  · rw [h1]; nlinarith [hrg.1, hrg.2, hog1, ht1]

/-- `p.s.rail (-1) p.H` 的粗坐标界（由 `realized p : p.Data` 直接导出）。 -/
theorem botH_bounds (p : Plan) :
    p.s.rail (-1) p.H 0 < 0.9 ∧ p.s.rail (-1) p.H 1 < -0.5 := by
  have hd := realized p
  have hp := p.pars
  have hmem := hp.hH_mem
  have hrh : 0.737 < p.s.r p.H ∧ p.s.r p.H < 0.738 := by
    have h := hd.rh; norm_num [DT.Lean20D.QBox.mem, DT.Lean20D.rHBox] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hoh0 : p.s.O p.H 0 < 0.334 := by
    have h := hd.hx; norm_num [DT.Lean20D.QBox.mem, DT.Lean20D.OH0Box] at h; linarith [h.2]
  have hoh1 : p.s.O p.H 1 < -0.266 := by
    have h := hd.hy; norm_num [DT.Lean20D.QBox.mem, DT.Lean20D.OH1Box] at h; linarith [h.2]
  have hxlo : 0.55 < p.s.x p.H := p.s.hx_lo p.H hmem
  have hxhi : p.s.x p.H < 0.89 := p.s.hx_hi p.H hmem
  have hc_pos : 0 < p.s.c p.H := p.s.c_pos hmem
  have hc_sq : p.s.c p.H ^ 2 = 1 - p.s.x p.H ^ 2 := p.s.c_sq hmem
  have hc_lo : 0.45 < p.s.c p.H := by nlinarith
  have hc_hi : p.s.c p.H < 0.84 := by nlinarith
  have hsin_hi : Real.sin p.H ≤ -0.37 := by
    have h := sin_neg_lt_of_Icc (u := 0.39) (by linarith [hp.hH_icc.1, Real.pi_gt_three])
      hp.hH_icc.2 (by norm_num)
    change Real.sin (hOf p.G p.B) ≤ -0.37
    norm_num at h
    linarith
  have hcos_hi : Real.cos p.H ≤ 1 := Real.cos_le_one p.H
  have hcos_lo : 0.91 < Real.cos p.H := by
    have h := cos_ge_of_Icc (u := 0.40) hp.hH_icc.1 (by linarith [hp.hH_icc.2])
    change 0.91 < Real.cos (hOf p.G p.B)
    norm_num at h
    linarith
  obtain ⟨h0, h1⟩ := rail_bot_coords p.s hmem
  have ht0 : Real.cos p.H * p.s.c p.H + Real.sin p.H * p.s.x p.H < 0.65 := by
    have ha : Real.cos p.H * p.s.c p.H ≤ 1 * 0.84 :=
      mul_le_mul hcos_hi hc_hi.le hc_pos.le (by norm_num)
    have hb : Real.sin p.H * p.s.x p.H ≤ -0.37 * 0.55 := by nlinarith
    linarith
  have ht1 : Real.sin p.H * p.s.c p.H - Real.cos p.H * p.s.x p.H < -0.5 := by
    have ha : Real.sin p.H * p.s.c p.H ≤ -0.37 * 0.45 := by nlinarith
    have hb : 0.91 * 0.55 ≤ Real.cos p.H * p.s.x p.H := by nlinarith
    linarith
  constructor
  · change p.s.rail (-1) (hOf p.G p.B) 0 < 0.9
    rw [h0]; change p.s.O p.H 0 + p.s.r p.H * (Real.cos p.H * p.s.c p.H + Real.sin p.H * p.s.x p.H) < 0.9
    nlinarith [hrh.1, hrh.2, hoh0, ht0]
  · change p.s.rail (-1) (hOf p.G p.B) 1 < -0.5
    rw [h1]; change p.s.O p.H 1 + p.s.r p.H * (Real.sin p.H * p.s.c p.H - Real.cos p.H * p.s.x p.H) < -0.5
    nlinarith [hrh.1, hrh.2, hoh1, ht1]

/-- 对任意 `g_m ∈ Icc (-p.X) p.G`，上轨点 `p.s.rail 1 g_m` 均满足 `0.9 < x` 与 `-0.5 < y`。 -/
theorem top_bounds (p : Plan) {g_m : ℝ} (hm : g_m ∈ Icc (-p.X) p.G) :
    0.9 < p.s.rail 1 g_m 0 ∧ -0.5 < p.s.rail 1 g_m 1 := by
  have hp := p.pars
  have hmono := (ideal_rail_top_x_strictMono p.ideal).1
  have hanti := (ideal_rail_top_y_strictAnti p.ideal).1
  have hC0 : 0.9 < p.s.rail 1 (-p.X) 0 := by
    rw [p.ideal.top]
    simp only [centralC, unitVec_zero, Real.cos_pi_div_two_sub, Real.sin_two_mul]
    rw [hp.hcosX]
    have hsinX : 0.67 < Real.sin p.X := by
      have h := sin_neg_lt_of_Icc (g := -p.X) (u := 0.739)
        (by linarith [hp.hX_bounds.2, Real.pi_gt_three]) (by linarith [hp.hX_bounds.1]) (by norm_num)
      rw [Real.sin_neg] at h
      linarith
    nlinarith [hp.hX_bounds.1]
  have hT1 : -0.5 < p.s.rail 1 p.G 1 := by
    have ht := (layout p).numbers.ty
    norm_num [DT.Lean20D.QBox.mem, DT.Lean20D.T1Box] at ht
    change -0.5 < p.T 1
    linarith [ht.1]
  exact ⟨lt_of_lt_of_le hC0 (hmono.monotoneOn ⟨le_rfl, hp.hXG⟩ hm hm.1),
         lt_of_lt_of_le hT1 (hanti.antitoneOn hm ⟨hp.hXG, le_rfl⟩ hm.2)⟩

/-- 由粗坐标界直接推出 `⟪rot90 (eVec g_m), p.s.rail (-1) g - p.s.rail 1 g_m⟫ < 0`。 -/
theorem inner_gate_neg_of_bounds (p : Plan) {g g_m : ℝ}
    (hm : g_m ∈ Icc (-p.X) p.G)
    (hb : p.s.rail (-1) g 0 < 0.9 ∧ p.s.rail (-1) g 1 < -0.5) :
    ⟪rot90 (eVec g_m), p.s.rail (-1) g - p.s.rail 1 g_m⟫ < 0 := by
  have ht := top_bounds p hm
  have hdx : p.s.rail (-1) g 0 - p.s.rail 1 g_m 0 < 0 := by linarith
  have hdy : p.s.rail (-1) g 1 - p.s.rail 1 g_m 1 < 0 := by linarith
  have hneg_sin : 0 < -Real.sin g_m := by
    have h := sin_neg_lt_of_Icc (u := 0.283)
      (by linarith [hm.1, p.pars.hX_bounds.2, Real.pi_gt_three])
      (hm.2.trans p.pars.hG_icc.2) (by norm_num)
    linarith
  have hcos_pos : 0 < Real.cos g_m :=
    Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hm.1, p.pars.hX_bounds.2, Real.pi_gt_three],
       by linarith [hm.2, p.pars.hG_icc.2, Real.pi_pos]⟩
  rw [dot2]
  simp only [rot90_zero, rot90_one, eVec_zero, eVec_one, PiLp.sub_apply]
  nlinarith

/-! ## 6. 主区间与短区间双端点无支持与全区间无支持 -/

/-- 主下轨双端点 `(-p.X, p.G)` 无 `Support K`（只需 `K` 包含两端点与 `p.H` 处的门对）。 -/
theorem no_support_lower_primary_endpoints (p : Plan) {K : Set P} {s : ℝ} {v : P}
    (hk1 : p.s.rail (-1) (-p.X) ∈ K) (hk2 : p.s.rail (-1) p.G ∈ K)
    (hkm_b : p.s.rail (-1) p.H ∈ K) (hkm_t : p.s.rail 1 p.H ∈ K)
    (hsupp : Support K (p.s.rail (-1) (-p.X)) (p.s.rail (-1) p.G) s v) : False := by
  have hp := p.pars
  have hH_icc : p.H ∈ Icc (-0.40 : ℝ) (-0.39) := hp.hH_icc
  have hlt1 : -p.X < p.H := by linarith [hp.hX_bounds.1, hH_icc.1]
  have hlt2 : p.H < p.G := by linarith [hH_icc.2, hp.hG_icc.1]
  have hHm : p.H ∈ Icc (-p.X) p.G := ⟨hlt1.le, hlt2.le⟩
  exact no_support_lower_endpoints_of_gate (primaryStrip p)
    ⟨le_rfl, hp.hXG⟩ hHm ⟨hp.hXG, le_rfl⟩ hlt1 hlt2
    (fun g hg => plan_lower_curvature_neg_on_Icc p (Ioo_subset_Icc_self hg))
    hk1 hk2 hkm_b hkm_t
    (inner_gate_neg_of_bounds p hHm (centralZ_bounds p))
    (inner_gate_neg_of_bounds p hHm (bot_bounds p))
    hsupp

/-- 短下轨双端点 `(p.H, p.G)` 无 `Support K`（只需 `K` 包含两端点与中点 `(p.H + p.G) / 2` 处的门对）。 -/
theorem no_support_lower_short_endpoints (p : Plan) {K : Set P} {s : ℝ} {v : P}
    (hk1 : p.s.rail (-1) p.H ∈ K) (hk2 : p.s.rail (-1) p.G ∈ K)
    (hkm_b : p.s.rail (-1) ((p.H + p.G) / 2) ∈ K) (hkm_t : p.s.rail 1 ((p.H + p.G) / 2) ∈ K)
    (hsupp : Support K (p.s.rail (-1) p.H) (p.s.rail (-1) p.G) s v) : False := by
  have hp := p.pars
  have hH_icc : p.H ∈ Icc (-0.40 : ℝ) (-0.39) := hp.hH_icc
  have hHG_lt : p.H < p.G := by linarith [hH_icc.2, hp.hG_icc.1]
  set gm := (p.H + p.G) / 2
  have hlt1 : p.H < gm := by dsimp [gm]; linarith
  have hlt2 : gm < p.G := by dsimp [gm]; linarith
  have hgm_m : gm ∈ Icc (-p.X) p.G := ⟨hp.hXH.trans hlt1.le, hlt2.le⟩
  exact no_support_lower_endpoints_of_gate (shortStrip p)
    ⟨le_rfl, hHG_lt.le⟩ ⟨hlt1.le, hlt2.le⟩ ⟨hHG_lt.le, le_rfl⟩ hlt1 hlt2
    (fun g hg => plan_lower_curvature_neg_on_short p (Ioo_subset_Icc_self hg))
    hk1 hk2 hkm_b hkm_t
    (inner_gate_neg_of_bounds p hgm_m (botH_bounds p))
    (inner_gate_neg_of_bounds p hgm_m (bot_bounds p))
    hsupp

/-- 主下轨 `Icc (-p.X) p.G` 任意两相异参数均无 `Support K`（内点 + 双端点全闭合）。 -/
theorem no_support_lower_primary_all (p : Plan) {K : Set P} {g₁ g₂ s : ℝ} {v : P}
    (hlow : ∀ g ∈ Icc (-p.X) p.G, p.s.rail (-1) g ∈ K)
    (hup : ∀ g ∈ Ioo (-p.X) p.G, p.s.rail 1 g ∈ K)
    (h1 : g₁ ∈ Icc (-p.X) p.G) (h2 : g₂ ∈ Icc (-p.X) p.G) (hne : g₁ ≠ g₂)
    (hsupp : Support K (p.s.rail (-1) g₁) (p.s.rail (-1) g₂) s v) : False := by
  have hp := p.pars
  have hH_icc : p.H ∈ Icc (-0.40 : ℝ) (-0.39) := hp.hH_icc
  have hH_ioo : p.H ∈ Ioo (-p.X) p.G :=
    ⟨by linarith [hp.hX_bounds.1, hH_icc.1], by linarith [hH_icc.2, hp.hG_icc.1]⟩
  rcases (primaryStrip p).same_rail_pair_dichotomy h1 h2 hne with hint | hend
  · exact no_support_lower_primary_any_interior p hlow hup h1 h2 hne hint hsupp
  · rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact no_support_lower_primary_endpoints p
        (hlow (-p.X) ⟨le_rfl, hp.hXG⟩) (hlow p.G ⟨hp.hXG, le_rfl⟩)
        (hlow p.H (Ioo_subset_Icc_self hH_ioo)) (hup p.H hH_ioo) hsupp
    · exact no_support_lower_primary_endpoints p
        (hlow (-p.X) ⟨le_rfl, hp.hXG⟩) (hlow p.G ⟨hp.hXG, le_rfl⟩)
        (hlow p.H (Ioo_subset_Icc_self hH_ioo)) (hup p.H hH_ioo) (support_swap hsupp)

/-- 短下轨 `Icc p.H p.G` 任意两相异参数均无 `Support K`（内点 + 双端点全闭合）。 -/
theorem no_support_lower_short_all (p : Plan) {K : Set P} {g₁ g₂ s : ℝ} {v : P}
    (hlow : ∀ g ∈ Icc p.H p.G, p.s.rail (-1) g ∈ K)
    (hup : ∀ g ∈ Ioo p.H p.G, p.s.rail 1 g ∈ K)
    (h1 : g₁ ∈ Icc p.H p.G) (h2 : g₂ ∈ Icc p.H p.G) (hne : g₁ ≠ g₂)
    (hsupp : Support K (p.s.rail (-1) g₁) (p.s.rail (-1) g₂) s v) : False := by
  have hH_icc : p.H ∈ Icc (-0.40 : ℝ) (-0.39) := p.pars.hH_icc
  have hHG_lt : p.H < p.G := by linarith [hH_icc.2, p.pars.hG_icc.1]
  have hgm_ioo : (p.H + p.G) / 2 ∈ Ioo p.H p.G := ⟨by linarith, by linarith⟩
  rcases (shortStrip p).same_rail_pair_dichotomy h1 h2 hne with hint | hend
  · exact no_support_lower_short_any_interior p hlow hup h1 h2 hne hint hsupp
  · rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact no_support_lower_short_endpoints p
        (hlow p.H ⟨le_rfl, hHG_lt.le⟩) (hlow p.G ⟨hHG_lt.le, le_rfl⟩)
        (hlow _ (Ioo_subset_Icc_self hgm_ioo)) (hup _ hgm_ioo) hsupp
    · exact no_support_lower_short_endpoints p
        (hlow p.H ⟨le_rfl, hHG_lt.le⟩) (hlow p.G ⟨hHG_lt.le, le_rfl⟩)
        (hlow _ (Ioo_subset_Icc_self hgm_ioo)) (hup _ hgm_ioo) (support_swap hsupp)

/-! ## 7. 具体 `Tiles` 结论（含 `p.built.K` 与复制层 `j ≥ 1` 的 `p.pool`） -/

/-- 一般 `W`：主下轨自匹配 `Tiles p.built W (p.lower (-p.X)) (p.lower (-p.X))`。 -/
theorem tiles_lower_primary_self_of_superset (p : Plan) {W : Set P}
    (hlow : ∀ g ∈ Icc (-p.X) p.G, p.s.rail (-1) g ∈ W)
    (hup : ∀ g ∈ Ioo (-p.X) p.G, p.s.rail 1 g ∈ W) :
    Tiles p.built W (p.lower (-p.X)) (p.lower (-p.X)) := by
  rintro _ ⟨g₁, hg₁, rfl⟩ _ ⟨g₂, hg₂, rfl⟩ s v hsupp hlt
  by_cases heq : g₁ = g₂
  · subst heq; simp at hlt
  · exact (no_support_lower_primary_all p hlow hup hg₁ hg₂ heq hsupp).elim

/-- 一般 `W`：短下轨自匹配 `Tiles p.built W (p.lower p.H) (p.lower p.H)`。 -/
theorem tiles_lower_short_self_of_superset (p : Plan) {W : Set P}
    (hlow : ∀ g ∈ Icc p.H p.G, p.s.rail (-1) g ∈ W)
    (hup : ∀ g ∈ Ioo p.H p.G, p.s.rail 1 g ∈ W) :
    Tiles p.built W (p.lower p.H) (p.lower p.H) := by
  rintro _ ⟨g₁, hg₁, rfl⟩ _ ⟨g₂, hg₂, rfl⟩ s v hsupp hlt
  by_cases heq : g₁ = g₂
  · subst heq; simp at hlt
  · exact (no_support_lower_short_all p hlow hup hg₁ hg₂ heq hsupp).elim

/-- 辅助：`p.s.rail (-1) g` 与 `p.s.rail 1 g`（`g ∈ Icc (-p.X) p.G`）均属于 `p.built.K`。 -/
private lemma primary_rails_mem_built_K (p : Plan) {g : ℝ} (hg : g ∈ Icc (-p.X) p.G) :
    p.s.rail (-1) g ∈ p.built.K ∧ p.s.rail 1 g ∈ p.built.K := by
  have hmem_core : p.Core ⊆ p.built.K := fun z hz => Or.inl (Or.inl (Or.inl hz))
  have h1 : p.s.rail (-1) g ∈ p.Core := by
    refine ⟨(p.s.rail (-1) g, p.v g), ?_, rfl⟩
    exact Or.inl (Or.inr ⟨g, hg, rfl⟩)
  have h2 : p.s.rail 1 g ∈ p.Core := by
    refine ⟨(p.s.rail 1 g, p.u g), ?_, rfl⟩
    exact Or.inl (Or.inl (Or.inr ⟨g, hg, rfl⟩))
  exact ⟨hmem_core h1, hmem_core h2⟩

/-- `p.built.K` 上主下轨完整自匹配（全区间含双端点）。 -/
theorem tiles_lower_primary_K (p : Plan) :
    Tiles p.built p.built.K (p.lower (-p.X)) (p.lower (-p.X)) :=
  tiles_lower_primary_self_of_superset p
    (fun _ hg => (primary_rails_mem_built_K p hg).1)
    (fun _ hg => (primary_rails_mem_built_K p (Ioo_subset_Icc_self hg)).2)

/-- `p.built.K` 上短下轨完整自匹配（全区间含双端点）。 -/
theorem tiles_lower_short_K (p : Plan) :
    Tiles p.built p.built.K (p.lower p.H) (p.lower p.H) :=
  tiles_lower_short_self_of_superset p
    (fun _ hg => (primary_rails_mem_built_K p ⟨p.pars.hXH.trans hg.1, hg.2⟩).1)
    (fun _ hg => (primary_rails_mem_built_K p ⟨p.pars.hXH.trans hg.1.le, hg.2.le⟩).2)

/-- 对任意 `j ≥ 1`，短下轨的第 `j` 层复制 `p.rep j '' p.lower p.H` 在 `p.pool` 上完整自匹配。 -/
theorem tiles_rep_lower_short_pool (p : Plan) {j : ℕ} (hj : 1 ≤ j) :
    Tiles p.built p.pool (p.rep j '' p.lower p.H) (p.rep j '' p.lower p.H) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
  let sim := (realSim p.E p.k p.pars.hk_pos).pow (n + 1)
  have hsim_eq : ∀ z : P, sim.f z = simIter p.E p.k (n + 1) z :=
    realSim_pow_f p.E p.pars.hk_pos (n + 1)
  have hsub_pool : ∀ x ∈ ground (p.lower p.H ∪ p.upper p.H), sim.f x ∈ p.pool := by
    rintro _ ⟨⟨x, l⟩, hx, rfl⟩
    change sim.f x ∈ p.pool
    rw [hsim_eq]
    left
    refine mem_iUnion.mpr ⟨n, ?_⟩
    refine ⟨simIter p.E p.k 1 x, ?_, ?_⟩
    · refine ⟨(simIter p.E p.k 1 x, labelIter p.L p.k 1 l), ?_, rfl⟩
      left; right
      refine ⟨(x, l), ?_, rfl⟩
      exact hx.symm
    · rw [simIter_add]; rfl
  rintro _ ⟨⟨x1, l1⟩, ⟨g1, hg1, h1⟩, rfl⟩ _ ⟨⟨x2, l2⟩, ⟨g2, hg2, h2⟩, rfl⟩ s v hsupp hlt
  have hx1 : x1 = p.s.rail (-1) g1 := congrArg Prod.fst h1.symm
  have hx2 : x2 = p.s.rail (-1) g2 := congrArg Prod.fst h2.symm
  subst hx1; subst hx2
  by_cases heq : g1 = g2
  · subst heq
    have hl1 : l1 = p.v g1 := congrArg Prod.snd h1.symm
    have hl2 : l2 = p.v g1 := congrArg Prod.snd h2.symm
    subst hl1; subst hl2
    simp at hlt
  · have hsupp' : Support p.pool (sim.f (p.s.rail (-1) g1)) (sim.f (p.s.rail (-1) g2)) s v := by
      have hf1 : sim.f (p.s.rail (-1) g1) = (p.rep (n + 1) (p.s.rail (-1) g1, l1)).1 := hsim_eq _
      have hf2 : sim.f (p.s.rail (-1) g2) = (p.rep (n + 1) (p.s.rail (-1) g2, l2)).1 := hsim_eq _
      rw [hf1, hf2]
      exact hsupp
    obtain ⟨s0, v0, hpull⟩ := pull sim hsub_pool hsupp'
    have hlow : ∀ g ∈ Icc p.H p.G, p.s.rail (-1) g ∈ ground (p.lower p.H ∪ p.upper p.H) :=
      fun g hg => ⟨(p.s.rail (-1) g, p.v g), Or.inl ⟨g, hg, rfl⟩, rfl⟩
    have hup : ∀ g ∈ Ioo p.H p.G, p.s.rail 1 g ∈ ground (p.lower p.H ∪ p.upper p.H) :=
      fun g hg => ⟨(p.s.rail 1 g, p.u g), Or.inr ⟨g, Ioo_subset_Icc_self hg, rfl⟩, rfl⟩
    exact (no_support_lower_short_all p hlow hup hg1 hg2 heq hpull).elim

/-- 对任意 `j ≥ 1`，短下轨的第 `j` 层复制 `p.rep j '' p.lower p.H` 在 `p.built.K` 上完整自匹配。 -/
theorem tiles_rep_lower_short_K (p : Plan) {j : ℕ} (hj : 1 ≤ j) :
    Tiles p.built p.built.K (p.rep j '' p.lower p.H) (p.rep j '' p.lower p.H) := by
  have hsub : p.pool ⊆ p.built.K := rightPool_sub_K p.built
  rintro x hx y hy s v hsupp hlt
  have hsupp_pool : Support p.pool x.1 y.1 s v :=
    ⟨hsupp.1, hsupp.2.1, hsupp.2.2.1, fun w hw => hsupp.2.2.2 w (hsub hw)⟩
  exact tiles_rep_lower_short_pool p hj x hx y hy s v hsupp_pool hlt

/-! ## 8. 公理审计 -/

#print axioms restrictStrip
#print axioms lower_curvature_neg_of_x'_neg
#print axioms plan_x'_neg_on_Icc
#print axioms plan_lower_curvature_neg_on_Icc
#print axioms plan_lower_curvature_neg_on_short
#print axioms no_support_lower_any_interior_on_Icc
#print axioms no_support_lower_primary_any_interior
#print axioms no_support_lower_short_any_interior
#print axioms strip_center_power_pos
#print axioms no_support_lower_endpoints_of_gate
#print axioms centralZ_bounds
#print axioms bot_bounds
#print axioms botH_bounds
#print axioms top_bounds
#print axioms inner_gate_neg_of_bounds
#print axioms no_support_lower_primary_endpoints
#print axioms no_support_lower_short_endpoints
#print axioms no_support_lower_primary_all
#print axioms no_support_lower_short_all
#print axioms tiles_lower_primary_self_of_superset
#print axioms tiles_lower_short_self_of_superset
#print axioms tiles_lower_primary_K
#print axioms tiles_lower_short_K
#print axioms tiles_rep_lower_short_pool
#print axioms tiles_rep_lower_short_K

end
end DT.Lean23H
