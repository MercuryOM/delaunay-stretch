import Mixed22

/-!
# Lean23P：`p.turn` 对未复制 `p.upper (-p.X)`、`p.lower (-p.X)` 的邻接与接缝验证

独立命名空间：`DT.Lean23P`
工作目录：`scratch/Lean23P`

## 已证主要结论（零 `sorry`、零 `admit`、零 `native_decide`、零外加公理）

1. **成员关系与端点恒等式**：
   - `p.primary`, `p.outer`, `p.central`, `p.upper (-p.X)`, `p.lower (-p.X)`,
     `p.turn`, `p.rb`, `p.rt`, `p.T`, `p.bot`, `p.W`, `centralC p.X`, `centralZ`,
     `p.s.rail (-1) p.H` 均属 `p.built.K`；
   - `p.botSite ∈ p.turn`、`p.exitSite ∈ p.turn`；
   - `dist_T_bot_eq_label_diff`：`dist p.T p.bot = p.u p.G - p.v p.G`；
   - `dist_T_W_eq_label_diff`：`dist p.T p.W = p.hw - p.u p.G`；
   - `vG_le_two_X`：`p.v p.G ≤ 2 * p.X`。
2. **`p.turn` 左端点 `p.botSite` 对 `p.lower (-p.X)` 全部闭合（`botSite_lower_tiles`）**：
   - `g = p.G`：同一点 `dist = 0`, `|Δh| = 0`；
   - `g = -p.X`：`Z × B`，由 `Four p.built.K centralZ p.bot`（见证点 `a = centralC p.X`,
     `b = p.s.rail (-1) p.H`，直接使用 `Lean20D` 常数包围盒）排除支撑；
   - `g ∈ Ioo (-p.X) p.G`：构造截断条带 `cutStrip p`（`lo = -p.X`, `hi = p.G`），
     由 `Lean15I.odeR_neg_on_admissibleTube` 证明 `curvature (-1) g < 0`，
     再由 `SameStrip.strip_stop_lower_rail_of_rail_mem` 排除支撑。
   - 主定理：`Tiles p.built p.built.K {p.botSite} (p.lower (-p.X))`。
3. **`p.turn` 左端点 `p.botSite` 对 `p.upper (-p.X)` 全部闭合（`botSite_upper_tiles`）**：
   - 利用弧长 ≥ 弦长（Cauchy-Schwarz 证明）、`p.u p.G - p.v p.G = dist p.T p.bot`、
     `p.v p.G ≤ 2 * p.X` 及三角不等式，
     证明 `∀ g ∈ Icc (-p.X) p.G, |p.u g - p.v p.G| ≤ dist (p.s.rail 1 g) p.bot`。
   - 主定理：`∀ W, Tiles p.built W {p.botSite} (p.upper (-p.X))`。
   - 合并主定理：`Tiles p.built p.built.K {p.botSite} (p.upper (-p.X) ∪ p.lower (-p.X))`。
4. **换向圆弧严格内点通用阻挡定理（含 `s = 0`）**：
   - `circle_arc_interior_stop_lt`：圆弧内点 `p` 对圆外点 `q` 若 `⟪n, q - p⟫ < 0` 且 `R² < ‖q - O‖²`，
     仅需圆上另一点 `a ∈ K`（`⟪n, a - p⟫ < 0`），**无需外部见证点 `w`** 即可排除一切支撑（含 `s = 0`）。
   - `circle_arc_interior_stop_le`：圆弧内点 `p` 对圆外点 `q` 若 `⟪n, q - p⟫ ≤ 0`（含切线 `= 0`），
     再加 `w ∈ K`（`⟪n, w - p⟫ > 0`），即可排除一切支撑（含 `s = 0`）。
   - `circle_arc_interior_stop_gt`：若 `⟪n, q - p⟫ > 0`，且 `w ∈ K` 满足 `⟪n, w - p⟫ > 0`
     及 `(‖w - O‖² - R²) * ⟪n, q - p⟫ < (‖q - O‖² - R²) * ⟪n, w - p⟫`，
     则 `¬ Support K p q s v`（包含 `s = 0`）。
   - `turn_interior_stop_rail_of_dot_neg` / `turn_interior_stop_rail_of_dot_nonpos` /
     `turn_interior_stop_rail_of_ratio`：实例化到 `p.turn` 内点对 `p.upper (-p.X)`、`p.lower (-p.X)`
     中任意 `g ∈ Ico (-p.X) p.G`（圆外性由 `Lean20O.ideal_switch0_empty_on_Ico` 自动提供）。
   - `turn_interior_lower_rb0_criterion` / `turn_interior_upper_rt0_criterion`：
     分别以 `rb[0] ∈ p.built.K` 和 `rt[0] ∈ p.built.K` 作为具体见证点。
5. **同弧接缝与右端点 `p.exitSite` 切片**：
   - `turn_ne_botSite_botSite_tiles`：`∀ W, Tiles p.built W (p.turn \ {p.botSite}) {p.botSite}`（由 `circleArcTag`）；
   - `exitSite_botSite_tiles`：`∀ W, Tiles p.built W {p.exitSite} {p.botSite}`；
   - `exitSite_topSite_tiles`：`∀ W, Tiles p.built W {p.exitSite} {p.topSite}`（精确等号 `p.hw - p.u p.G = dist p.T p.W`）；
   - `exitSite_centralZ_tiles`：`Tiles p.built p.built.K {p.exitSite} {(centralZ, 0)}`（`Four` 见证 `a = p.T`, `b = p.bot`）。
-/

open Real Set Filter Topology DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open scoped RealInnerProductSpace Classical

namespace DT.Lean23P
noncomputable section

set_option maxRecDepth 4096

/-! ## 第一部分：基础成员关系与端点恒等式 -/

lemma core_subset_built_K (p : Plan) : p.Core ⊆ p.built.K :=
  fun _ hz => Or.inl (Or.inl (Or.inl hz))

lemma T0_subset_built_K (p : Plan) : p.T0 ⊆ p.built.K := fun _ hz =>
  Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨0, by
    change _ ∈ simIter p.E p.k 0 '' p.T0
    simpa [simIter_zero] using hz⟩)))

lemma primary_subset_head (p : Plan) : p.primary ⊆ p.head := subset_union_left
lemma outer_subset_head (p : Plan) : p.outer ⊆ p.head := subset_union_right
lemma upper_subset_primary (p : Plan) : p.upper (-p.X) ⊆ p.primary :=
  fun _ h => Or.inl (Or.inr h)
lemma lower_subset_primary (p : Plan) : p.lower (-p.X) ⊆ p.primary :=
  fun _ h => Or.inr h
lemma rb_subset_outer (p : Plan) : p.rb ⊆ p.outer :=
  fun _ h => Or.inl (Or.inl (Or.inr h))
lemma rt_subset_outer (p : Plan) : p.rt ⊆ p.outer :=
  fun _ h => Or.inl (Or.inr h)

lemma mem_built_K_of_head (p : Plan) {x : Site} (hx : x ∈ p.head) : x.1 ∈ p.built.K :=
  core_subset_built_K p ⟨x, hx, rfl⟩

lemma mem_built_K_of_unit (p : Plan) {x : Site} (hx : x ∈ p.unit) : x.1 ∈ p.built.K :=
  T0_subset_built_K p ⟨x, hx, rfl⟩

lemma rail_top_mem_K (p : Plan) {g : ℝ} (hg : g ∈ Icc (-p.X) p.G) : p.s.rail 1 g ∈ p.built.K :=
  mem_built_K_of_head p (x := (p.s.rail 1 g, p.u g))
    (primary_subset_head p (upper_subset_primary p ⟨g, hg, rfl⟩))

lemma rail_bot_mem_K (p : Plan) {g : ℝ} (hg : g ∈ Icc (-p.X) p.G) : p.s.rail (-1) g ∈ p.built.K :=
  mem_built_K_of_head p (x := (p.s.rail (-1) g, p.v g))
    (primary_subset_head p (lower_subset_primary p ⟨g, hg, rfl⟩))

lemma T_mem_K (p : Plan) : p.T ∈ p.built.K :=
  rail_top_mem_K p ⟨p.pars.hXG, le_rfl⟩

lemma bot_mem_K (p : Plan) : p.bot ∈ p.built.K :=
  rail_bot_mem_K p ⟨p.pars.hXG, le_rfl⟩

lemma centralC_mem_K (p : Plan) : centralC p.X ∈ p.built.K := by
  have h := rail_top_mem_K p ⟨le_rfl, p.pars.hXG⟩
  rwa [p.ideal.top] at h

lemma centralZ_mem_K (p : Plan) : centralZ ∈ p.built.K := by
  have h := rail_bot_mem_K p ⟨le_rfl, p.pars.hXG⟩
  rwa [p.ideal.bot] at h

lemma pbH_mem_K (p : Plan) : p.s.rail (-1) p.H ∈ p.built.K :=
  rail_bot_mem_K p ⟨p.pars.hXH, p.pars.hHG⟩

lemma turn_pt_mem_K (p : Plan) {θ : ℝ} (hθ : θ ∈ Icc p.low p.high) : p.face.atAngle θ ∈ p.built.K :=
  mem_built_K_of_unit p
    (x := (switchArcPt p.O p.R θ, switchArcLabel (p.v p.G) p.R p.G p.B θ))
    (Or.inl (Or.inl (Or.inl ⟨θ, hθ, rfl⟩)))

lemma W_mem_K (p : Plan) : p.W ∈ p.built.K := by
  rw [← p.high_eq]
  exact turn_pt_mem_K p ⟨p.corners.1.le, le_rfl⟩

lemma rb_guard_mem_K (p : Plan) (i : ℕ) : (guard p.botSite (-0.938) 0.04 coeffB i).1 ∈ p.built.K :=
  mem_built_K_of_head p (outer_subset_head p (rb_subset_outer p (Or.inr ⟨i, rfl⟩)))

lemma rt_guard_mem_K (p : Plan) (i : ℕ) : (guard p.topSite 0.688 0.18 coeffT i).1 ∈ p.built.K :=
  mem_built_K_of_head p (outer_subset_head p (rt_subset_outer p (Or.inr ⟨i, rfl⟩)))

lemma botSite_mem_turn (p : Plan) : p.botSite ∈ p.turn := by
  refine ⟨p.low, ⟨le_rfl, p.corners.1.le⟩, ?_⟩
  apply Prod.ext
  · exact p.low_eq
  · change switchArcLabel (p.v p.G) p.R p.G p.B p.low = p.v p.G
    unfold switchArcLabel Plan.low; ring

lemma exitSite_mem_turn (p : Plan) : p.exitSite ∈ p.turn := by
  refine ⟨p.high, ⟨p.corners.1.le, le_rfl⟩, ?_⟩
  apply Prod.ext
  · exact p.high_eq
  · change p.v p.G + p.R * (p.high - (p.G - p.B)) = p.hw
    have hH : p.H = -p.G - p.B + p.α := p.pars.hH_eq
    unfold Plan.high Plan.hw switchExitLabel
    rw [hH]
    unfold Plan.α
    ring

lemma dist_T_bot_eq_label_diff (p : Plan) : dist p.T p.bot = p.u p.G - p.v p.G := by
  have hl := Radial21.labels (goodG p).1
  have hG : p.G ∈ Icc p.s.lo p.s.hi := p.pars.hG_mem
  have hξ : p.s.x p.G ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [p.s.hx_lo _ hG], by linarith [p.s.hx_hi _ hG]⟩
  have hd : dist p.T p.bot = 2 * p.s.r p.G * p.s.x p.G := by
    unfold Plan.T Plan.bot
    rw [p.s.rail_top_eq_stripTop, p.s.rail_bot_eq_stripBot]
    exact dist_stripTop_stripBot (p.s.hr_pos _ hG).le (p.s.x_pos hG).le hξ.2
  rw [hd, hl.1, hl.2]
  unfold rho; ring

lemma dist_T_W_eq_label_diff (p : Plan) : dist p.T p.W = p.hw - p.u p.G := by
  have hp := p.pars
  have hR_pos : 0 < p.R := p.rpos
  have hα_pos : 0 < p.α := hp.hα_pos
  have hα_lt : p.α < π := by unfold Plan.α; linarith [hp.hα_icc.2, pi_gt_three]
  have hsin_pos : 0 < sin p.α := sin_pos_of_pos_of_lt_pi hα_pos hα_lt
  have hvec : p.W - p.T = -(2 * p.R * sin p.α) • normalVec (-p.H) := by
    have h := switch_exit_vec (T := p.T) (r_star := p.R) (G := p.G) (D := p.B) (α := p.α) (H := p.H)
      hp.hH_eq
    simpa [smul_neg, neg_smul, Plan.W, Plan.O, swW, swO, Plan.T, Plan.R, swR, Plan.H, Plan.α] using h
  have hd : dist p.T p.W = 2 * p.R * sin p.α := by
    rw [dist_comm, dist_eq_norm, hvec, norm_smul, norm_normalVec, mul_one,
      Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
  have hG_mem : p.G ∈ Icc p.s.lo p.s.hi := hp.hG_mem
  have hlabel_eq : p.u p.G - p.v p.G = 2 * p.R * sin p.B := by
    rw [← dist_T_bot_eq_label_diff p]
    have hξ : p.s.x p.G ∈ Icc (-1 : ℝ) 1 :=
      ⟨by linarith [p.s.hx_lo _ hG_mem], by linarith [p.s.hx_hi _ hG_mem]⟩
    have hdG : dist p.T p.bot = 2 * p.s.r p.G * p.s.x p.G := by
      unfold Plan.T Plan.bot
      rw [p.s.rail_top_eq_stripTop, p.s.rail_bot_eq_stripBot]
      exact dist_stripTop_stripBot (p.s.hr_pos _ hG_mem).le (p.s.x_pos hG_mem).le hξ.2
    rw [hdG]
    unfold Plan.R swR switchRadius
    have hsB : sin p.B ≠ 0 := hp.hsinB_pos.ne'
    field_simp [hsB]
  have hroot : p.α + sin p.α = p.B - sin p.B := hp.hswitch
  have hhw : p.hw - p.u p.G = 2 * p.R * sin p.α := by
    unfold Plan.hw switchExitLabel
    linarith [hlabel_eq, hroot, show 2 * p.R * (p.α + sin p.α) = 2 * p.R * (p.B - sin p.B) by rw [hroot]]
  rw [hd, hhw]

lemma frameG_r_lo_dec :
    (38000000000000000000 : ℤ) ≤ (Radial21.frame 15 Radial21.intervalG).r.lo := by decide

lemma frameG_l_hi_dec :
    (Radial21.frame 15 Radial21.intervalG).l.hi ≤ (130000000000000000000 : ℤ) := by decide

lemma vG_le_two_X (p : Plan) : p.v p.G ≤ 2 * p.X := by
  have hf := Radial21.frameG p
  have hl := Radial21.labels (goodG p).1
  have hX := p.pars.hX_bounds
  have hr : ((Radial21.frame 15 Radial21.intervalG).r.lo : ℝ) / SR ≤ rho p p.G := hf.1.1
  have hht : Ht p p.G ≤ ((Radial21.frame 15 Radial21.intervalG).l.hi : ℝ) / SR := hf.2.1.2
  have h1 : (0.38 : ℝ) ≤ rho p p.G := by
    have : (38000000000000000000 : ℝ) / SR ≤ ((Radial21.frame 15 Radial21.intervalG).r.lo : ℝ) / SR :=
      div_le_div_of_nonneg_right (by exact_mod_cast frameG_r_lo_dec) SR_pos.le
    refine le_trans ?_ (this.trans hr)
    norm_num [SR, S]
  have h2 : Ht p p.G ≤ 1.30 := by
    have : ((Radial21.frame 15 Radial21.intervalG).l.hi : ℝ) / SR ≤ (130000000000000000000 : ℝ) / SR :=
      div_le_div_of_nonneg_right (by exact_mod_cast frameG_l_hi_dec) SR_pos.le
    refine (hht.trans this).trans ?_
    norm_num [SR, S]
  linarith [hl.2, h1, h2, hX.1]

/-! ## 第二部分：基础代数/几何工具（`Four`、`arcLen` 弦长界、`p.bot` 包围盒） -/

lemma support_symm {K : Set P} {x y v : P} {s : ℝ} (h : Support K x y s v) :
    Support K y x s v :=
  ⟨h.1, h.2.1, h.2.2.1.symm, fun z hz => h.2.2.1 ▸ h.2.2.2 z hz⟩

lemma agrees_of_dist_ge {D : RealConfigJointData} {W : Set P} {x y : Site}
    (h : |y.2 - x.2| ≤ dist x.1 y.1) : Agrees D W x y :=
  fun _ _ _ hlt => (not_lt_of_ge h hlt).elim

lemma agrees_of_no_support {D : RealConfigJointData} {W : Set P} {x y : Site}
    (h : ∀ s v, Support W x.1 y.1 s v → False) : Agrees D W x y :=
  fun s v hsupp _ => (h s v hsupp).elim

lemma agrees_of_rightTag {D : RealConfigJointData} {W : Set P} {x y : Site}
    (hne : x.1 ≠ y.1) (h : rightTag D x.1 y.1) : Agrees D W x y :=
  fun _ _ _ _ => ⟨hne, h⟩

/-- 同一条带上任意闭子区间 `Icc a b ⊆ Ioo s.lo s.hi` 的弦长 ≤ 弧长（Cauchy-Schwarz 证明）。 -/
lemma dist_rail_le_arcLen_sub {s : StripData} {σ g₀ a b : ℝ}
    (hσ : σ ^ 2 = 1) (hg₀ : g₀ ∈ Icc s.lo s.hi)
    (hsub : Icc a b ⊆ Ioo s.lo s.hi) (hab : a ≤ b) :
    dist (s.rail σ a) (s.rail σ b) ≤ s.arcLen σ g₀ b - s.arcLen σ g₀ a := by
  have hmem : ∀ t ∈ Icc a b, t ∈ Ioo s.lo s.hi := fun t ht => hsub ht
  by_cases heq : s.rail σ b = s.rail σ a
  · rw [dist_comm, heq, dist_self]
    have hm : MonotoneOn (s.arcLen σ g₀) (Icc a b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
        (fun t ht => (s.hasDerivAt_arcLen hg₀ (hmem t ht)).continuousAt.continuousWithinAt)
        (fun t ht => (s.hasDerivAt_arcLen hg₀ (hmem t (interior_subset ht))).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have htm := hmem t (interior_subset ht)
      rw [(s.hasDerivAt_arcLen hg₀ htm).deriv]
      exact (s.speed_pos hσ (Ioo_subset_Icc_self htm)).le
    linarith [hm ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab]
  · set d := ‖s.rail σ b - s.rail σ a‖
    have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
    let e : P := d⁻¹ • (s.rail σ b - s.rail σ a)
    have he_norm : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos), inv_mul_cancel₀ hd_pos.ne']
    let f : ℝ → ℝ := fun t => s.arcLen σ g₀ t - ⟪e, s.rail σ t⟫
    have hdf : ∀ t ∈ Icc a b,
        HasDerivAt f (s.speed σ t - ⟪e, s.speed σ t • s.tangent σ t⟫) t := by
      intro t ht
      have htm := hmem t ht
      have h1 := s.hasDerivAt_arcLen (σ := σ) hg₀ htm
      have h2 := (hasDerivAt_const t e).inner ℝ (s.hasDerivAt_rail hσ (Ioo_subset_Icc_self htm))
      have h2' : HasDerivAt (fun u => ⟪e, s.rail σ u⟫) ⟪e, s.speed σ t • s.tangent σ t⟫ t := by
        simpa [inner_zero_left, zero_add] using h2
      exact h1.sub h2'
    have hmono : MonotoneOn f (Icc a b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
        (fun t ht => (hdf t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hdf t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have htm := hmem t (interior_subset ht)
      rw [(hdf t (interior_subset ht)).deriv]
      have hspd : 0 < s.speed σ t := s.speed_pos hσ (Ioo_subset_Icc_self htm)
      have htnorm : ‖s.tangent σ t‖ = 1 := by
        unfold StripData.tangent railTangent
        rw [norm_smul, Real.norm_eq_abs, show |-σ| = 1 by
          rcases mul_eq_zero.mp (show (σ - 1) * (σ + 1) = 0 by nlinarith) with h | h
          · rw [show σ = 1 by linarith]; norm_num
          · rw [show σ = -1 by linarith]; norm_num, one_mul, norm_rot90, norm_eVec]
      have hcs : ⟪e, s.tangent σ t⟫ ≤ 1 := by
        calc ⟪e, s.tangent σ t⟫ ≤ ‖e‖ * ‖s.tangent σ t‖ := real_inner_le_norm e _
          _ = 1 := by rw [he_norm, htnorm, mul_one]
      rw [real_inner_smul_right]
      nlinarith
    have hle := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    have hdiff : ⟪e, s.rail σ b⟫ - ⟪e, s.rail σ a⟫ = d := by
      rw [← inner_sub_right]
      change ⟪d⁻¹ • (s.rail σ b - s.rail σ a), s.rail σ b - s.rail σ a⟫ = d
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      change d⁻¹ * d ^ 2 = d
      field_simp [hd_pos.ne']
    rw [dist_comm, dist_eq_norm]
    dsimp [f] at hle
    linarith

lemma cos_lo10_at_neg_09962 : (0.543 : ℝ) < DT.Lean18N.cosLo10' (-0.9962) := by
  unfold DT.Lean18N.cosLo10'; norm_num

lemma cos_hi12_at_neg_09961 : DT.Lean18N.cosHi12' (-0.9961) < 0.544 := by
  unfold DT.Lean18N.cosHi12' DT.Lean18N.cosLo10'; norm_num

lemma sin_lo11_at_neg_09962 : (-0.840 : ℝ) < DT.Lean18N.sinLo11' (-0.9962) := by
  unfold DT.Lean18N.sinLo11'; norm_num

lemma sin_hi11_at_neg_09961 : DT.Lean18N.sinHi11' (-0.9961) < -0.839 := by
  unfold DT.Lean18N.sinHi11'; norm_num

lemma bot_coord_bounds (p : Plan) :
    (0.830 : ℝ) < p.bot 0 ∧ p.bot 0 < 0.831 ∧
    (-0.819 : ℝ) < p.bot 1 ∧ p.bot 1 < -0.817 := by
  have hb := (layout p).numbers
  have hox := hb.ox; have hoy := hb.oy; have hrr := hb.rr
  norm_num [Lean20D.QBox.mem, Lean20D.OStar0Box, Lean20D.OStar1Box, Lean20D.rStarBox] at hox hoy hrr
  have hG_box := (Lean20D.ideal_domains p.ideal).1
  have hB_box := (Lean20D.ideal_domains p.ideal).2.1
  have hlow_lo : (-0.9962 : ℝ) ≤ p.low := by
    unfold Plan.low
    unfold Iv.mem gTIv GGZ RTIGHTZ SR S at hG_box
    unfold Iv.mem bTIv BBZ RTIGHTZ SR S at hB_box
    linarith [hG_box.1, hB_box.2]
  have hlow_hi : p.low ≤ -0.9961 := by
    unfold Plan.low
    unfold Iv.mem gTIv GGZ RTIGHTZ SR S at hG_box
    unfold Iv.mem bTIv BBZ RTIGHTZ SR S at hB_box
    linarith [hG_box.2, hB_box.1]
  have hcos_lo : (0.543 : ℝ) < cos p.low := by
    have hl : cos (-0.9962) ≤ cos p.low := by
      have := Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith, by linarith [pi_gt_three]⟩
        ⟨by norm_num, by linarith [pi_gt_three]⟩ (show -p.low ≤ 0.9962 by linarith)
      simpa [Real.cos_neg] using this
    exact cos_lo10_at_neg_09962.trans_le ((DT.Lean18N.cos_bounds_12 (-0.9962)).1.trans hl)
  have hcos_hi : cos p.low < 0.544 := by
    have hu : cos p.low ≤ cos (-0.9961) := by
      have := Real.strictAntiOn_cos.antitoneOn
        ⟨by norm_num, by linarith [pi_gt_three]⟩
        ⟨by linarith, by linarith [pi_gt_three]⟩ (show 0.9961 ≤ -p.low by linarith)
      simpa [Real.cos_neg] using this
    exact (hu.trans (DT.Lean18N.cos_bounds_12 (-0.9961)).2).trans_lt cos_hi12_at_neg_09961
  have hsin_lo : (-0.840 : ℝ) < sin p.low := by
    have hl : sin (-0.9962) ≤ sin p.low :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
        ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩ hlow_lo
    exact sin_lo11_at_neg_09962.trans_le
      ((DT.Lean18N.sin_bounds_11_np (show (-0.9962 : ℝ) ≤ 0 by norm_num)).1.trans hl)
  have hsin_hi : sin p.low < -0.839 := by
    have hu : sin p.low ≤ sin (-0.9961) :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
        ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩ hlow_hi
    exact (hu.trans (DT.Lean18N.sin_bounds_11_np (show (-0.9961 : ℝ) ≤ 0 by norm_num)).2).trans_lt
      sin_hi11_at_neg_09961
  have hb0 : p.bot 0 = p.O 0 + p.R * cos p.low := by
    rw [← p.low_eq]; change p.O 0 + p.R * cos p.low = _; rfl
  have hb1 : p.bot 1 = p.O 1 + p.R * sin p.low := by
    rw [← p.low_eq]; change p.O 1 + p.R * sin p.low = _; rfl
  rw [hb0, hb1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith only [hox.1, hrr.1, hrr.2, hcos_lo, hcos_hi]
  · nlinarith only [hox.2, hrr.1, hrr.2, hcos_lo, hcos_hi]
  · nlinarith only [hoy.1, hrr.1, hrr.2, hsin_lo, hsin_hi]
  · nlinarith only [hoy.2, hrr.1, hrr.2, hsin_lo, hsin_hi]

lemma centralC_coord_bounds (p : Plan) :
    (0.99 : ℝ) < centralC p.X 0 ∧ centralC p.X 0 < 1 ∧
    (0.09 : ℝ) < centralC p.X 1 ∧ centralC p.X 1 < 0.10 := by
  have hX := p.pars.hX_bounds
  have hC0 : centralC p.X 0 = sin (2 * p.X) := by
    simp [centralC, unitVec_zero, Real.cos_pi_div_two_sub]
  have hC1 : centralC p.X 1 = cos (2 * p.X) := by
    simp [centralC, unitVec_one, Real.sin_pi_div_two_sub]
  have h2X_lo : (1.478 : ℝ) < 2 * p.X := by linarith [hX.1]
  have h2X_hi : 2 * p.X < 1.479 := by linarith [hX.2]
  have hsin_lo : (0.99 : ℝ) < sin (2 * p.X) := by
    have hm : sin 1.478 ≤ sin (2 * p.X) :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
        ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩ h2X_lo.le
    have h1 := (DT.Lean18N.sin_bounds_11_nn (show (0 : ℝ) ≤ 1.478 by norm_num)).1
    have h2 : (0.99 : ℝ) < DT.Lean18N.sinHi11' 1.478 := by unfold DT.Lean18N.sinHi11'; norm_num
    linarith
  have hsin_hi : sin (2 * p.X) < 1 := by
    have hm : sin (2 * p.X) < sin (π / 2) :=
      Real.strictMonoOn_sin ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
        ⟨by linarith [pi_gt_three], le_rfl⟩ (by linarith [pi_gt_three])
    rwa [Real.sin_pi_div_two] at hm
  have hcos_lo : (0.09 : ℝ) < cos (2 * p.X) := by
    have hm : cos 1.479 ≤ cos (2 * p.X) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith, by linarith [pi_gt_three]⟩
        ⟨by norm_num, by linarith [pi_gt_three]⟩ h2X_hi.le
    have h1 := (DT.Lean18N.cos_bounds_12 1.479).1
    have h2 : (0.09 : ℝ) < DT.Lean18N.cosLo10' 1.479 := by unfold DT.Lean18N.cosLo10'; norm_num
    linarith
  have hcos_hi : cos (2 * p.X) < 0.10 := by
    have hm : cos (2 * p.X) ≤ cos 1.478 :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by norm_num, by linarith [pi_gt_three]⟩
        ⟨by linarith, by linarith [pi_gt_three]⟩ h2X_lo.le
    have h1 := (DT.Lean18N.cos_bounds_12 1.478).2
    have h2 : DT.Lean18N.cosHi12' 1.478 < 0.10 := by
      unfold DT.Lean18N.cosHi12' DT.Lean18N.cosLo10'; norm_num
    linarith
  rw [hC0, hC1]
  exact ⟨hsin_lo, hsin_hi, hcos_lo, hcos_hi⟩

lemma pbH_coord_bounds (p : Plan) :
    (0.6768 : ℝ) < p.s.rail (-1) p.H 0 ∧ p.s.rail (-1) p.H 0 < 0.6769 ∧
    (-0.9199 : ℝ) < p.s.rail (-1) p.H 1 ∧ p.s.rail (-1) p.H 1 < -0.9198 := by
  have hd := realized p
  have hk := (Lean20D.scale_box_from_ideal_and_r p.ideal hd.rg hd.rh).2
  have hg := Lean20D.geom_bounds_from_ideal_and_rO_k p.ideal hd.rg hd.rh hd.gx hd.gy hd.hx hd.hy hk
  have hx := hg.2.2.2.2.1
  have hy := hg.2.2.2.2.2.1
  norm_num [Lean20D.QBox.mem, Lean20D.pbH0Box, Lean20D.pbH1Box] at hx hy
  change (67681727 : ℝ) / 100000000 ≤ p.s.rail (-1) p.H 0 ∧ p.s.rail (-1) p.H 0 ≤ 16920441 / 25000000 at hx
  change -(91987561 / 100000000 : ℝ) ≤ p.s.rail (-1) p.H 1 ∧ p.s.rail (-1) p.H 1 ≤ -(18397503 / 20000000) at hy
  exact ⟨by linarith only [hx.1], by linarith only [hx.2], by linarith only [hy.1], by linarith only [hy.2]⟩

/-! ## 第三部分：截断条带与 `p.botSite × p.lower (-p.X)` 全闭合 -/

/-- 将 `p.s` 截断到 `[-p.X, p.G]` 得到的子条带（全部轨道点均在 `p.primary ⊆ p.built.K` 中）。 -/
def cutStrip (p : Plan) : StripData where
  lo := -p.X
  hi := p.G
  O := p.s.O
  r := p.s.r
  x := p.s.x
  x' := p.s.x'
  width_lt := by
    have hp := p.pars
    linarith [p.s.width_lt, hp.hlo, hp.hhi]
  hx_lo := fun g hg => p.s.hx_lo g ⟨p.pars.hlo.le.trans hg.1, hg.2.trans p.pars.hhi.le⟩
  hx_hi := fun g hg => p.s.hx_hi g ⟨p.pars.hlo.le.trans hg.1, hg.2.trans p.pars.hhi.le⟩
  hr_pos := fun g hg => p.s.hr_pos g ⟨p.pars.hlo.le.trans hg.1, hg.2.trans p.pars.hhi.le⟩
  hxp_pos := fun g hg => p.s.hxp_pos g ⟨p.pars.hlo.le.trans hg.1, hg.2.trans p.pars.hhi.le⟩
  hd_x := fun g hg => p.s.hd_x g ⟨p.pars.hlo.le.trans hg.1, hg.2.trans p.pars.hhi.le⟩
  hd_r := fun g hg => p.s.hd_r g ⟨p.pars.hlo.le.trans hg.1, hg.2.trans p.pars.hhi.le⟩
  hd_O := fun g hg => p.s.hd_O g ⟨p.pars.hlo.le.trans hg.1, hg.2.trans p.pars.hhi.le⟩

lemma cutStrip_curvature_bot_neg (p : Plan) {g : ℝ}
    (hg : g ∈ Ioo (cutStrip p).lo (cutStrip p).hi) :
    (cutStrip p).curvature (-1) g < 0 := by
  have hp := p.pars
  have hg_icc : g ∈ Icc (-p.X) p.G := Ioo_subset_Icc_self hg
  have hg_s : g ∈ Icc p.s.lo p.s.hi := ⟨hp.hlo.le.trans hg_icc.1, hg_icc.2.trans hp.hhi.le⟩
  have ht : g ∈ times p.X := ⟨hg_icc.1, hg_icc.2.trans hp.hG_icc.2⟩
  have htube : p.s.x g ∈ DT.admissibleSlice g := p.ideal.sel.a.tube ht
  have hU_mem : p.U ∈ Icc (1.59 : ℝ) 1.60 := ⟨by linarith [hp.hU_wide.1], by linarith [hp.hU_wide.2]⟩
  have hX_bnd := hp.hX_bounds
  have hg_tube : g ∈ Icc (-0.75 : ℝ) (-0.28) :=
    ⟨by linarith [hg_icc.1, hX_bnd.2], by linarith [hg_icc.2, hp.hG_icc.2]⟩
  have hxp_neg : p.s.x' g < 0 := by
    rw [p.ideal.ode g hg_s]
    exact DT.Lean15I.odeR_neg_on_admissibleTube hU_mem hg_tube htube
  have hc_pos : 0 < p.s.c g := p.s.c_pos hg_s
  have hr_pos : 0 < p.s.r g := p.s.hr_pos g hg_s
  change (-1 : ℝ) * (p.s.c g + (-1) * p.s.x' g) / (p.s.r g * (1 - (-1) * p.s.c g)) < 0
  have hnum : (-1 : ℝ) * (p.s.c g + (-1) * p.s.x' g) < 0 := by linarith
  have hden : 0 < p.s.r g * (1 - (-1) * p.s.c g) := mul_pos hr_pos (by linarith)
  exact div_neg_of_neg_of_pos hnum hden

/-- 关键角点 `Z × B` 的 `Four` 见证：`a = centralC p.X`、`b = p.s.rail (-1) p.H`。 -/
theorem four_centralZ_bot (p : Plan) : Four p.built.K centralZ p.bot := by
  obtain ⟨hb0l, hb0u, hb1l, hb1u⟩ := bot_coord_bounds p
  obtain ⟨hc0l, hc0u, hc1l, hc1u⟩ := centralC_coord_bounds p
  obtain ⟨hp0l, hp0u, hp1l, hp1u⟩ := pbH_coord_bounds p
  set Bx := p.bot 0; set By := p.bot 1
  set Cx := centralC p.X 0; set Cy := centralC p.X 1
  set Px := p.s.rail (-1) p.H 0; set Py := p.s.rail (-1) p.H 1
  have hta : 0.71 < Bx * (Cy + 1) - (By + 1) * Cx := by
    nlinarith only [hb0l, hb0u, hb1l, hb1u, hc0l, hc0u, hc1l, hc1u]
  have htb : Bx * (Py + 1) - (By + 1) * Px < -0.055 := by
    nlinarith only [hb0l, hb0u, hb1l, hb1u, hp0l, hp0u, hp1l, hp1u]
  have htb_lo : -0.060 < Bx * (Py + 1) - (By + 1) * Px := by
    nlinarith only [hb0l, hb0u, hb1l, hb1u, hp0l, hp0u, hp1l, hp1u]
  have hta_hi : Bx * (Cy + 1) - (By + 1) * Cx < 0.74 := by
    nlinarith only [hb0l, hb0u, hb1l, hb1u, hc0l, hc0u, hc1l, hc1u]
  have hnp : Px ^ 2 + Py ^ 2 - 1 ∈ Ioo (0.303 : ℝ) 0.305 := by
    constructor <;> nlinarith only [hp0l, hp0u, hp1l, hp1u]
  have hnc : Cx ^ 2 + Cy ^ 2 - 1 ∈ Ioo (-0.013 : ℝ) 0.011 := by
    constructor <;> nlinarith only [hc0l, hc0u, hc1l, hc1u]
  have hnb : Bx ^ 2 + By ^ 2 - 1 ∈ Ioo (0.355 : ℝ) 0.363 := by
    constructor <;> nlinarith only [hb0l, hb0u, hb1l, hb1u]
  have htab : Cx * (Py + 1) - (Cy + 1) * Px < -0.65 := by
    nlinarith only [hc0l, hc0u, hc1l, hc1u, hp0l, hp0u, hp1l, hp1u]
  refine ⟨centralC p.X, centralC_mem_K p, p.s.rail (-1) p.H, pbH_mem_K p, ?_, ?_, ?_⟩
  · change 0 < (Bx - 0) * (Cy - (-1)) - (By - (-1)) * (Cx - 0)
    linarith only [hta]
  · change (Bx - 0) * (Py - (-1)) - (By - (-1)) * (Px - 0) < 0
    linarith only [htb]
  · simp only [inc, turn, norm2, centralZ, vec2, ↓reduceIte, one_ne_zero]
    have h1 : (Bx * (Cy + 1) - (By + 1) * Cx) * (Px ^ 2 + Py ^ 2 - 1) < 0.74 * 0.305 := by
      nlinarith only [hta, hta_hi, hnp.1, hnp.2]
    have h2 : -((Bx * (Py + 1) - (By + 1) * Px) * (Cx ^ 2 + Cy ^ 2 - 1)) < 0.060 * 0.013 := by
      nlinarith only [htb, htb_lo, hnc.1, hnc.2]
    have h3 : (Cx * (Py + 1) - (Cy + 1) * Px) * (Bx ^ 2 + By ^ 2 - 1) < -0.65 * 0.355 := by
      nlinarith only [htab, hnb.1, hnb.2]
    change ((Bx - 0) * (Cy - -1) - (By - -1) * (Cx - 0)) * (Px * Px + Py * Py - (0 * 0 + -1 * -1)) -
        ((Bx - 0) * (Py - -1) - (By - -1) * (Px - 0)) * (Cx * Cx + Cy * Cy - (0 * 0 + -1 * -1)) +
        ((Cx - 0) * (Py - -1) - (Cy - -1) * (Px - 0)) * (Bx * Bx + By * By - (0 * 0 + -1 * -1)) < 0
    linarith only [h1, h2, h3]

/-- **`p.turn` 左端点 `p.botSite` 对整个 `p.lower (-p.X)` 全部闭合（`W = p.built.K`）。** -/
theorem botSite_lower_tiles (p : Plan) : Tiles p.built p.built.K {p.botSite} (p.lower (-p.X)) := by
  rintro x hx y hy s v hsupp hlt
  rw [mem_singleton_iff] at hx; subst hx
  rcases hy with ⟨g, hg, rfl⟩
  rcases hg.1.eq_or_lt with rfl | hg_gt
  · have hsupp' : Support p.built.K centralZ p.bot s v := by
      have h' := support_symm hsupp
      change Support p.built.K (p.s.rail (-1) (-p.X)) p.bot s v at h'
      rwa [p.ideal.bot] at h'
    exact (excludes_four hsupp' (four_centralZ_bot p)).elim
  · rcases hg.2.eq_or_lt with rfl | hg_lt
    · simp [Plan.botSite, Plan.bot] at hlt
    · have hstop : False := (cutStrip p).strip_stop_lower_rail_of_rail_mem
        (g_p := g) (g_q := p.G) ⟨hg_gt, hg_lt⟩ ⟨p.pars.hXG, le_rfl⟩ hg_lt.ne
        (fun t ht => rail_bot_mem_K p ht)
        (rail_top_mem_K p hg)
        (fun t ht => cutStrip_curvature_bot_neg p ht)
        (support_symm hsupp)
      exact hstop.elim

/-! ## 第四部分：`p.botSite × p.upper (-p.X)` 全闭合（任意 `W`） -/

/-- **`p.turn` 左端点 `p.botSite` 对整个 `p.upper (-p.X)` 满足标签差 ≤ 距离，故对任意 `W` 成立。** -/
theorem botSite_upper_tiles (p : Plan) (W : Set P) :
    Tiles p.built W {p.botSite} (p.upper (-p.X)) := by
  rintro x hx y hy
  rw [mem_singleton_iff] at hx; subst hx
  rcases hy with ⟨g, hg, rfl⟩
  apply agrees_of_dist_ge
  have h0_mem : -p.X ∈ Icc p.s.lo p.s.hi := ⟨p.pars.hlo.le, p.pars.hXG.trans p.pars.hhi.le⟩
  have hsub : Icc (-p.X) p.G ⊆ Ioo p.s.lo p.s.hi := fun t ht =>
    ⟨lt_of_lt_of_le p.pars.hlo ht.1, lt_of_le_of_lt ht.2 p.pars.hhi⟩
  have hm_u : MonotoneOn p.u (Icc (-p.X) p.G) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (-p.X) p.G)
      (fun t ht => ((p.s.hasDerivAt_arcLen h0_mem (hsub ht)).const_add (2 * p.X)).continuousAt.continuousWithinAt)
      (fun t ht => ((p.s.hasDerivAt_arcLen h0_mem (hsub (interior_subset ht))).const_add (2 * p.X)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have htm := hsub (interior_subset ht)
    have hd := (p.s.hasDerivAt_arcLen (σ := 1) h0_mem htm).const_add (2 * p.X)
    change 0 ≤ deriv (fun x => 2 * p.X + p.s.arcLen 1 (-p.X) x) t
    rw [hd.deriv]
    exact (p.s.speed_pos (by norm_num) (Ioo_subset_Icc_self htm)).le
  have hug_ge : p.v p.G ≤ p.u g := by
    have h1 : p.u (-p.X) = 2 * p.X := by simp [Plan.u, labelTop]
    exact (vG_le_two_X p).trans (h1 ▸ hm_u ⟨le_rfl, p.pars.hXG⟩ hg hg.1)
  have hsub_g : Icc g p.G ⊆ Ioo p.s.lo p.s.hi := fun t ht =>
    hsub ⟨hg.1.trans ht.1, ht.2⟩
  have hchord : dist (p.s.rail 1 g) p.T ≤ p.u p.G - p.u g := by
    have := dist_rail_le_arcLen_sub (σ := 1) (by norm_num) h0_mem hsub_g hg.2
    have hdiff : p.u p.G - p.u g = p.s.arcLen 1 (-p.X) p.G - p.s.arcLen 1 (-p.X) g := by
      unfold Plan.u labelTop; ring
    rwa [hdiff]
  have htri : dist p.T p.bot ≤ dist p.T (p.s.rail 1 g) + dist (p.s.rail 1 g) p.bot :=
    dist_triangle _ _ _
  have hG_eq : dist p.T p.bot = p.u p.G - p.v p.G := dist_T_bot_eq_label_diff p
  change |p.u g - p.v p.G| ≤ dist p.bot (p.s.rail 1 g)
  rw [abs_of_nonneg (sub_nonneg.mpr hug_ge), dist_comm]
  rw [dist_comm p.T (p.s.rail 1 g)] at htri
  linarith

/-- **`p.botSite` 对整个未复制第一段（上轨 ∪ 下轨）全部闭合。** -/
theorem botSite_primary_rails_tiles (p : Plan) :
    Tiles p.built p.built.K {p.botSite} (p.upper (-p.X) ∪ p.lower (-p.X)) := by
  rintro x hx y (hy | hy)
  · exact botSite_upper_tiles p p.built.K x hx y hy
  · exact botSite_lower_tiles p x hx y hy

/-! ## 第五部分：换向圆弧严格内点通用阻挡定理（含 `s = 0`） -/

/-- 圆弧内点的法向量 `NormalAt`：若 `θ ∈ Ioo a b` 且整个圆弧包含于 `K`，则 `unitVec θ` 是单位法向。 -/
lemma normalAt_circle_arc {K : Set P} {O : P} {R a b θ : ℝ}
    (hR : 0 < R) (hθ : θ ∈ Ioo a b)
    (harc : ∀ t ∈ Icc a b, O + R • unitVec t ∈ K) :
    NormalAt K (O + R • unitVec θ) (unitVec θ) := by
  have he : (unitVec : ℝ → P) = eVec := by
    funext t; apply PiLp.ext; intro i; fin_cases i <;> simp [unitVec, eVec, vec2, linVec2, e0, e1]
  have hd : HasDerivAt (fun t => O + R • unitVec t) (R • rot90 (unitVec θ)) θ := by
    rw [he]
    have h1 : HasDerivAt (fun t => O + R • eVec t) (0 + R • rot90 (eVec θ)) θ :=
      (hasDerivAt_const θ O).add ((hasDerivAt_eVec θ).const_smul R)
    simpa [zero_add] using h1
  have hmem : ∀ᶠ t in 𝓝 θ, O + R • unitVec t ∈ K :=
    Filter.mem_of_superset (Ioo_mem_nhds hθ.1 hθ.2) fun t ht => harc t (Ioo_subset_Icc_self ht)
  exact DT.StripData.normalAt_of_curve (fun h => by have := norm_unitVec θ; simp [h] at this) hR.ne' hd hmem

/-- 换向圆弧内点对圆外点 `q` 的通用阻挡恒等式：
    `val s v z - val s v p = s * (‖z - O‖² - R²) - λ * ⟪n, z - p⟫`。 -/
lemma circle_arc_support_form {K : Set P} {O p q n a v : P} {R s : ℝ}
    (hR : 0 < R) (hp : p = O + R • n) (hn : ‖n‖ = 1)
    (hreg : NormalAt K p n) (hsupp : Support K p q s v)
    (haK : a ∈ K) (haO : ‖a - O‖ ^ 2 = R ^ 2) (ha_neg : ⟪n, a - p⟫ < 0) :
    ∃ lam : ℝ, 0 ≤ lam ∧ (s = 0 → 0 < lam) ∧
      ∀ z : P, val s v z - val s v p = s * (‖z - O‖ ^ 2 - R ^ 2) - lam * ⟪n, z - p⟫ := by
  obtain ⟨b, hnz, hform⟩ := normal_form hsupp hreg
  let lam := b + 2 * R * s
  have heq : ∀ z : P, val s v z - val s v p = s * (‖z - O‖ ^ 2 - R ^ 2) - lam * ⟪n, z - p⟫ := by
    intro z
    have hpow : ‖z - O‖ ^ 2 - R ^ 2 = ‖z - p‖ ^ 2 + 2 * R * ⟪n, z - p⟫ := by
      have hsub : z - O = (z - p) + R • n := by rw [hp]; abel
      rw [hsub, norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hR, hn, mul_one,
        real_inner_smul_right, real_inner_comm (z - p) n]
      ring
    rw [hform z, hpow]
    dsimp [lam]; ring
  have hlam_nn : 0 ≤ lam := by
    have hwa := sub_nonneg.mpr (hsupp.2.2.2 a haK)
    rw [heq a, haO, sub_self, mul_zero, zero_sub] at hwa
    nlinarith
  have hlam_pos : s = 0 → 0 < lam := by
    intro hs
    have hbne : b ≠ 0 := hnz.resolve_left (not_not.mpr hs)
    have hne : lam ≠ 0 := by
      change b + 2 * R * s ≠ 0
      rw [hs, mul_zero, add_zero]
      exact hbne
    exact lt_of_le_of_ne hlam_nn hne.symm
  exact ⟨lam, hlam_nn, hlam_pos, heq⟩

/-- **通用封锁分支 0（无需外部见证点 `w`，含 `s = 0`）**：
    `q` 严格在圆外且严格满足 `⟪n, q - p⟫ < 0`，仅需圆上另一点 `a ∈ K` 满足 `⟪n, a - p⟫ < 0`，
    即可排除一切支撑（包含 `s = 0`）。 -/
theorem circle_arc_interior_stop_lt {K : Set P} {O p q n a v : P} {R s : ℝ}
    (hR : 0 < R) (hp : p = O + R • n) (hn : ‖n‖ = 1)
    (hreg : NormalAt K p n)
    (haK : a ∈ K) (haO : ‖a - O‖ ^ 2 = R ^ 2) (ha_neg : ⟪n, a - p⟫ < 0)
    (hq_out : R ^ 2 < ‖q - O‖ ^ 2) (hq_lt : ⟪n, q - p⟫ < 0)
    (hsupp : Support K p q s v) : False := by
  obtain ⟨lam, hlam_nn, hlam_pos, heq⟩ :=
    circle_arc_support_form hR hp hn hreg hsupp haK haO ha_neg
  have hq0 := heq q
  rw [hsupp.2.2.1, sub_self] at hq0
  rcases hsupp.1.eq_or_lt with hs0 | hsp
  · rw [← hs0, zero_mul, zero_sub] at hq0
    nlinarith [mul_neg_of_pos_of_neg (hlam_pos hs0.symm) hq_lt]
  · nlinarith [mul_pos hsp (sub_pos.mpr hq_out),
      mul_nonpos_of_nonneg_of_nonpos hlam_nn hq_lt.le]

/-- **通用封锁分支 1（含 `s = 0` 切线退化）**：`q` 严格在圆外且 `⟪n, q - p⟫ ≤ 0`，
    只要 `K` 中存在 `w` 满足 `⟪n, w - p⟫ > 0`，则无任何支撑。 -/
theorem circle_arc_interior_stop_le {K : Set P} {O p q n a w v : P} {R s : ℝ}
    (hR : 0 < R) (hp : p = O + R • n) (hn : ‖n‖ = 1)
    (hreg : NormalAt K p n)
    (haK : a ∈ K) (haO : ‖a - O‖ ^ 2 = R ^ 2) (ha_neg : ⟪n, a - p⟫ < 0)
    (hq_out : R ^ 2 < ‖q - O‖ ^ 2) (hq_le : ⟪n, q - p⟫ ≤ 0)
    (hwK : w ∈ K) (hw_pos : 0 < ⟪n, w - p⟫)
    (hsupp : Support K p q s v) : False := by
  obtain ⟨lam, hlam_nn, hlam_pos, heq⟩ :=
    circle_arc_support_form hR hp hn hreg hsupp haK haO ha_neg
  have hq0 := heq q
  rw [hsupp.2.2.1, sub_self] at hq0
  have hs0 : s = 0 := by
    by_contra hsne
    have hsp : 0 < s := lt_of_le_of_ne hsupp.1 (Ne.symm hsne)
    nlinarith [mul_pos hsp (sub_pos.mpr hq_out), mul_nonpos_of_nonneg_of_nonpos hlam_nn hq_le]
  have hw0 := sub_nonneg.mpr (hsupp.2.2.2 w hwK)
  rw [heq w, hs0, zero_mul, zero_sub] at hw0
  nlinarith [mul_pos (hlam_pos hs0) hw_pos]

/-- **通用封锁分支 2（含 `s = 0`）**：`q` 在圆外/上且 `⟪n, q - p⟫ > 0`，
    只要 `w ∈ K` 满足 `⟪n, w - p⟫ > 0` 与比值不等式
    `(‖w - O‖² - R²) * ⟪n, q - p⟫ < (‖q - O‖² - R²) * ⟪n, w - p⟫`，则无任何支撑。 -/
theorem circle_arc_interior_stop_gt {K : Set P} {O p q n a w v : P} {R s : ℝ}
    (hR : 0 < R) (hp : p = O + R • n) (hn : ‖n‖ = 1)
    (hreg : NormalAt K p n)
    (haK : a ∈ K) (haO : ‖a - O‖ ^ 2 = R ^ 2) (ha_neg : ⟪n, a - p⟫ < 0)
    (hq_pos : 0 < ⟪n, q - p⟫)
    (hwK : w ∈ K) (hw_pos : 0 < ⟪n, w - p⟫)
    (hratio : (‖w - O‖ ^ 2 - R ^ 2) * ⟪n, q - p⟫ < (‖q - O‖ ^ 2 - R ^ 2) * ⟪n, w - p⟫)
    (hsupp : Support K p q s v) : False := by
  obtain ⟨lam, hlam_nn, hlam_pos, heq⟩ :=
    circle_arc_support_form hR hp hn hreg hsupp haK haO ha_neg
  have hq0 := heq q
  rw [hsupp.2.2.1, sub_self] at hq0
  have hw0 : 0 ≤ s * (‖w - O‖ ^ 2 - R ^ 2) - lam * ⟪n, w - p⟫ := by
    have := sub_nonneg.mpr (hsupp.2.2.2 w hwK)
    rwa [heq w] at this
  rcases hsupp.1.eq_or_lt with hs0 | hsp
  · rw [← hs0] at hw0
    nlinarith [mul_pos (hlam_pos hs0.symm) hw_pos]
  · have hlam_p : 0 < lam := by
      have hne : lam ≠ 0 := by
        intro hl0
        rw [hl0, zero_mul, sub_zero] at hq0 hw0
        have hq_eq : ‖q - O‖ ^ 2 - R ^ 2 = 0 := (mul_eq_zero.mp hq0.symm).resolve_left hsp.ne'
        have hw_nn : 0 ≤ ‖w - O‖ ^ 2 - R ^ 2 := nonneg_of_mul_nonneg_right hw0 hsp
        rw [hq_eq, zero_mul] at hratio
        nlinarith only [hw_nn, hq_pos, hratio]
      exact lt_of_le_of_ne hlam_nn hne.symm
    nlinarith [mul_lt_mul_of_pos_left hratio hlam_p,
      congrArg (fun t => t * ⟪n, w - p⟫) hq0,
      mul_nonneg hw0 hq_pos.le]

/-- 换向圆弧内点对 `p.bot` 的 `⟪n, p.bot - p⟫ < 0`。 -/
lemma inner_bot_sub_turn_neg (p : Plan) {θ : ℝ} (hθ : θ ∈ Ioo p.low p.high) :
    ⟪unitVec θ, p.bot - p.face.atAngle θ⟫ < 0 := by
  have hsub : p.bot - p.face.atAngle θ = p.R • (unitVec p.low - unitVec θ) := by
    rw [← p.low_eq]; change p.O + p.R • unitVec p.low - (p.O + p.R • unitVec θ) = _; module
  rw [hsub, real_inner_smul_right, inner_sub_right]
  have h1 : ⟪unitVec θ, unitVec θ⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_unitVec]; norm_num
  have h2 : ⟪unitVec θ, unitVec p.low⟫ = cos (θ - p.low) := by
    simp [dot2, unitVec_zero, unitVec_one, Real.cos_sub]
  rw [h1, h2]
  have hlt : cos (θ - p.low) < 1 := by
    have hpos : 0 < θ - p.low := sub_pos.mpr hθ.1
    have hlt_pi : θ - p.low < 2 * π := by linarith [hθ.2, p.corners.2.1, p.corners.2.2]
    rcases le_total (θ - p.low) π with hle | hge
    · simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨hpos.le, hle⟩ hpos
    · have hu_pos : 0 < 2 * π - (θ - p.low) := by linarith
      have hu_le : 2 * π - (θ - p.low) ≤ π := by linarith
      have h := Real.strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨hu_pos.le, hu_le⟩ hu_pos
      rwa [Real.cos_zero, Real.cos_two_pi_sub] at h
  exact mul_neg_of_pos_of_neg p.rpos (by linarith)

lemma turn_normalAt (p : Plan) {θ : ℝ} (hθ : θ ∈ Ioo p.low p.high) :
    NormalAt p.built.K (p.face.atAngle θ) (unitVec θ) :=
  normalAt_circle_arc p.rpos hθ (fun _ ht => turn_pt_mem_K p ht)

lemma bot_dist_sq_O (p : Plan) : ‖p.bot - p.O‖ ^ 2 = p.R ^ 2 := by
  rw [← p.low_eq]
  have hsub : p.face.atAngle p.low - p.O = p.R • unitVec p.low := by
    change p.O + p.R • unitVec p.low - p.O = _; abel
  rw [hsub, norm_smul, norm_unitVec, Real.norm_eq_abs, abs_of_pos p.rpos, mul_one]

lemma rail_outside_turn_circle_sq (p : Plan) {σ g : ℝ} (hσ : σ ^ 2 = 1) (hg : g ∈ Ico (-p.X) p.G) :
    p.R ^ 2 < ‖p.s.rail σ g - p.O‖ ^ 2 := by
  have hd : p.R < ‖p.s.rail σ g - p.O‖ := by
    have := (Lean20O.ideal_switch0_empty_on_Ico p.ideal).2.1 σ hσ g hg
    rwa [dist_eq_norm] at this
  nlinarith only [p.rpos, norm_nonneg (p.s.rail σ g - p.O), hd]

/-- **实例 0（`p.turn` 严格内点 × 第一段任意轨，严格法向负分支，无需外部 `w`，含 `s = 0`）**：
    对 `θ ∈ Ioo p.low p.high`、`g ∈ Ico (-p.X) p.G`、`σ^2 = 1`，
    只要 `⟪unitVec θ, p.s.rail σ g - p.face.atAngle θ⟫ < 0`，则无任何支撑。 -/
theorem turn_interior_stop_rail_of_dot_neg (p : Plan) {θ σ g s : ℝ} {v : P}
    (hθ : θ ∈ Ioo p.low p.high) (hσ : σ ^ 2 = 1) (hg : g ∈ Ico (-p.X) p.G)
    (hlt : ⟪unitVec θ, p.s.rail σ g - p.face.atAngle θ⟫ < 0)
    (hsupp : Support p.built.K (p.face.atAngle θ) (p.s.rail σ g) s v) : False :=
  circle_arc_interior_stop_lt p.rpos rfl (norm_unitVec θ) (turn_normalAt p hθ)
    (bot_mem_K p) (bot_dist_sq_O p) (inner_bot_sub_turn_neg p hθ)
    (rail_outside_turn_circle_sq p hσ hg) hlt hsupp

/-- **实例 1（`p.turn` 严格内点 × 第一段任意轨，法向非正分支，含 `s = 0` 切线）**：
    对 `θ ∈ Ioo p.low p.high`、`g ∈ Ico (-p.X) p.G`、`σ^2 = 1`，
    只要 `⟪unitVec θ, p.s.rail σ g - p.face.atAngle θ⟫ ≤ 0` 且存在 `w ∈ p.built.K` 满足
    `0 < ⟪unitVec θ, w - p.face.atAngle θ⟫`，则无任何支撑。 -/
theorem turn_interior_stop_rail_of_dot_nonpos (p : Plan) {θ σ g s : ℝ} {w v : P}
    (hθ : θ ∈ Ioo p.low p.high) (hσ : σ ^ 2 = 1) (hg : g ∈ Ico (-p.X) p.G)
    (hle : ⟪unitVec θ, p.s.rail σ g - p.face.atAngle θ⟫ ≤ 0)
    (hwK : w ∈ p.built.K) (hw_pos : 0 < ⟪unitVec θ, w - p.face.atAngle θ⟫)
    (hsupp : Support p.built.K (p.face.atAngle θ) (p.s.rail σ g) s v) : False :=
  circle_arc_interior_stop_le p.rpos rfl (norm_unitVec θ) (turn_normalAt p hθ)
    (bot_mem_K p) (bot_dist_sq_O p) (inner_bot_sub_turn_neg p hθ)
    (rail_outside_turn_circle_sq p hσ hg) hle hwK hw_pos hsupp

/-- **实例 2（`p.turn` 严格内点 × 第一段任意轨，任意见证点 `w ∈ p.built.K` 比值分支，含 `s = 0`）**：
    当 `0 < ⟪unitVec θ, p.s.rail σ g - p.face.atAngle θ⟫` 时，只要 `w ∈ p.built.K` 满足
    `0 < ⟪unitVec θ, w - p.face.atAngle θ⟫` 且
    `(‖w - p.O‖² - p.R²) * ⟪unitVec θ, q - p⟫ < (‖q - p.O‖² - p.R²) * ⟪unitVec θ, w - p⟫`，
    则无任何支撑。 -/
theorem turn_interior_stop_rail_of_ratio (p : Plan) {θ σ g s : ℝ} {w v : P}
    (hθ : θ ∈ Ioo p.low p.high) (hgt : 0 < ⟪unitVec θ, p.s.rail σ g - p.face.atAngle θ⟫)
    (hwK : w ∈ p.built.K) (hw_pos : 0 < ⟪unitVec θ, w - p.face.atAngle θ⟫)
    (hratio : (‖w - p.O‖ ^ 2 - p.R ^ 2) * ⟪unitVec θ, p.s.rail σ g - p.face.atAngle θ⟫ <
      (‖p.s.rail σ g - p.O‖ ^ 2 - p.R ^ 2) * ⟪unitVec θ, w - p.face.atAngle θ⟫)
    (hsupp : Support p.built.K (p.face.atAngle θ) (p.s.rail σ g) s v) : False :=
  circle_arc_interior_stop_gt p.rpos rfl (norm_unitVec θ) (turn_normalAt p hθ)
    (bot_mem_K p) (bot_dist_sq_O p) (inner_bot_sub_turn_neg p hθ) hgt hwK hw_pos hratio hsupp

/-- 特化：`w = rb[0]`（`guard p.botSite (-0.938) 0.04 coeffB 0`）用于 `p.turn` 内点 × 下轨邻接。 -/
theorem turn_interior_lower_rb0_criterion (p : Plan) {θ g s : ℝ} {v : P}
    (hθ : θ ∈ Ioo p.low p.high)
    (hgt : 0 < ⟪unitVec θ, p.s.rail (-1) g - p.face.atAngle θ⟫)
    (hw_pos : 0 < ⟪unitVec θ, (guard p.botSite (-0.938) 0.04 coeffB 0).1 - p.face.atAngle θ⟫)
    (hratio : (‖(guard p.botSite (-0.938) 0.04 coeffB 0).1 - p.O‖ ^ 2 - p.R ^ 2) *
        ⟪unitVec θ, p.s.rail (-1) g - p.face.atAngle θ⟫ <
      (‖p.s.rail (-1) g - p.O‖ ^ 2 - p.R ^ 2) *
        ⟪unitVec θ, (guard p.botSite (-0.938) 0.04 coeffB 0).1 - p.face.atAngle θ⟫)
    (hsupp : Support p.built.K (p.face.atAngle θ) (p.s.rail (-1) g) s v) : False :=
  turn_interior_stop_rail_of_ratio p hθ hgt (rb_guard_mem_K p 0) hw_pos hratio hsupp

/-- 特化：`w = rt[0]`（`guard p.topSite 0.688 0.18 coeffT 0`）用于 `p.turn` 内点 × 上轨邻接。 -/
theorem turn_interior_upper_rt0_criterion (p : Plan) {θ g s : ℝ} {v : P}
    (hθ : θ ∈ Ioo p.low p.high)
    (hgt : 0 < ⟪unitVec θ, p.s.rail 1 g - p.face.atAngle θ⟫)
    (hw_pos : 0 < ⟪unitVec θ, (guard p.topSite 0.688 0.18 coeffT 0).1 - p.face.atAngle θ⟫)
    (hratio : (‖(guard p.topSite 0.688 0.18 coeffT 0).1 - p.O‖ ^ 2 - p.R ^ 2) *
        ⟪unitVec θ, p.s.rail 1 g - p.face.atAngle θ⟫ <
      (‖p.s.rail 1 g - p.O‖ ^ 2 - p.R ^ 2) *
        ⟪unitVec θ, (guard p.topSite 0.688 0.18 coeffT 0).1 - p.face.atAngle θ⟫)
    (hsupp : Support p.built.K (p.face.atAngle θ) (p.s.rail 1 g) s v) : False :=
  turn_interior_stop_rail_of_ratio p hθ hgt (rt_guard_mem_K p 0) hw_pos hratio hsupp

/-! ## 第六部分：同弧接缝与右端点 `p.exitSite` 切片 -/

lemma built_right0_bounds (p : Plan) :
    p.built.l (.right 0) = p.low ∧ p.built.r (.right 0) = p.high ∧
    p.built.F (.right 0) = p.face := by
  refine ⟨?_, ?_, ?_⟩
  · change (p.built.g.pow 0).mapArcL p.low p.high = p.low
    simp [Similar.pow, Similar.mapArcL, Similar.fanId]
  · change (p.built.g.pow 0).mapArcR p.low p.high = p.high
    simp [Similar.pow, Similar.mapArcR, Similar.fanId]
  · change (p.built.g.pow 0).mapCircle p.face = p.face
    rw [Similar.pow]
    change Similar.fanId.mapCircle p.face = p.face
    cases p.face with
    | mk atAngle center r rpos hx hy =>
      simp only [Similar.mapCircle, Similar.fanId, Similar.f, flip]
      congr 1
      · funext t; ext i; fin_cases i <;> simp [Similar.angleShift, hx, hy]
      · ext i; fin_cases i <;> simp
      · exact one_mul r

/-- `p.turn \ {p.botSite}` 对 `p.botSite` 直接命中 `circleArcTag p.built (.right 0)`，对任意 `W` 成立。 -/
theorem turn_ne_botSite_botSite_tiles (p : Plan) (W : Set P) :
    Tiles p.built W (p.turn \ {p.botSite}) {p.botSite} := by
  rintro x ⟨⟨θ, hθ, rfl⟩, hne⟩ y hy
  rw [mem_singleton_iff] at hy; subst hy
  have hθ_ne : θ ≠ p.low := by
    intro heq; subst heq; apply hne
    rw [mem_singleton_iff]
    apply Prod.ext
    · exact p.low_eq
    · change switchArcLabel (p.v p.G) p.R p.G p.B p.low = p.v p.G
      unfold switchArcLabel Plan.low; ring
  obtain ⟨hl, hr, hF⟩ := built_right0_bounds p
  have htag : circleArcTag p.built (.right 0) (switchArcPt p.O p.R θ) p.bot :=
    ⟨θ, p.low, by rw [hl, hr]; exact hθ, by rw [hl, hr]; exact ⟨le_rfl, p.corners.1.le⟩,
      hθ_ne, by rw [hF]; rfl, by rw [hF]; exact p.low_eq.symm⟩
  have hpt_ne : switchArcPt p.O p.R θ ≠ p.bot := by
    intro heq
    rw [← p.low_eq] at heq
    exact hθ_ne (switchArcPt_injOn p.rpos (by linarith [p.corners.2.1, p.corners.2.2])
      hθ ⟨le_rfl, p.corners.1.le⟩ heq)
  exact agrees_of_rightTag hpt_ne (Or.inr (Or.inr (Or.inl ⟨0, htag⟩)))

/-- `p.exitSite` 对 `p.botSite`（任意 `W`）。 -/
theorem exitSite_botSite_tiles (p : Plan) (W : Set P) :
    Tiles p.built W {p.exitSite} {p.botSite} := by
  rintro x hx y hy
  rw [mem_singleton_iff] at hx hy; subst hx; subst hy
  exact turn_ne_botSite_botSite_tiles p W p.exitSite
    ⟨exitSite_mem_turn p, by
      intro h; rw [mem_singleton_iff] at h
      have heq : p.face.atAngle p.high = p.face.atAngle p.low := by
        rw [p.high_eq, p.low_eq]; exact congrArg Prod.fst h
      exact p.corners.1.ne' (switchArcPt_injOn p.rpos (by linarith [p.corners.2.1, p.corners.2.2])
        ⟨p.corners.1.le, le_rfl⟩ ⟨le_rfl, p.corners.1.le⟩ heq)⟩
    p.botSite rfl

/-- `p.exitSite` 对 `p.topSite`（精确等号 `dist p.T p.W = p.hw - p.u p.G`，任意 `W`）。 -/
theorem exitSite_topSite_tiles (p : Plan) (W : Set P) :
    Tiles p.built W {p.exitSite} {p.topSite} := by
  rintro x hx y hy
  rw [mem_singleton_iff] at hx hy; subst hx; subst hy
  apply agrees_of_dist_ge
  change |p.u p.G - p.hw| ≤ dist p.W p.T
  rw [abs_sub_comm, dist_comm, dist_T_W_eq_label_diff p,
    abs_of_nonneg (dist_T_W_eq_label_diff p ▸ dist_nonneg)]

/-- `Z × W` 的 `Four` 见证：`a = p.T`、`b = p.bot`。 -/
theorem four_centralZ_W (p : Plan) : Four p.built.K centralZ p.W := by
  have hb := (layout p).numbers
  have htx := hb.tx; have hty := hb.ty; have hwx := hb.wx; have hwy := hb.wy
  norm_num [Lean20D.QBox.mem, Lean20D.T0Box, Lean20D.T1Box, Lean20D.W0Box, Lean20D.W1Box] at htx hty hwx hwy
  obtain ⟨hb0l, hb0u, hb1l, hb1u⟩ := bot_coord_bounds p
  set Wx := p.W 0; set Wy := p.W 1
  set Tx := p.T 0; set Ty := p.T 1
  set Bx := p.bot 0; set By := p.bot 1
  have hta_lo : 0.045 < Wx * (Ty + 1) - (Wy + 1) * Tx := by
    nlinarith only [htx.1, htx.2, hty.1, hty.2, hwx.1, hwx.2, hwy.1, hwy.2]
  have hta_hi : Wx * (Ty + 1) - (Wy + 1) * Tx < 0.047 := by
    nlinarith only [htx.1, htx.2, hty.1, hty.2, hwx.1, hwx.2, hwy.1, hwy.2]
  have htb_lo : -0.550 < Wx * (By + 1) - (Wy + 1) * Bx := by
    nlinarith only [hb0l, hb0u, hb1l, hb1u, hwx.1, hwx.2, hwy.1, hwy.2]
  have htb_hi : Wx * (By + 1) - (Wy + 1) * Bx < -0.545 := by
    nlinarith only [hb0l, hb0u, hb1l, hb1u, hwx.1, hwx.2, hwy.1, hwy.2]
  have hnb_lo : 0.355 < Bx ^ 2 + By ^ 2 - 1 := by nlinarith only [hb0l, hb0u, hb1l, hb1u]
  have hnb_hi : Bx ^ 2 + By ^ 2 - 1 < 0.363 := by nlinarith only [hb0l, hb0u, hb1l, hb1u]
  have hnt_lo : 0.101 < Tx ^ 2 + Ty ^ 2 - 1 := by nlinarith only [htx.1, htx.2, hty.1, hty.2]
  have hnt_hi : Tx ^ 2 + Ty ^ 2 - 1 < 0.102 := by nlinarith only [htx.1, htx.2, hty.1, hty.2]
  have hnw_lo : 0.135 < Wx ^ 2 + Wy ^ 2 - 1 := by nlinarith only [hwx.1, hwx.2, hwy.1, hwy.2]
  have hnw_hi : Wx ^ 2 + Wy ^ 2 - 1 < 0.137 := by nlinarith only [hwx.1, hwx.2, hwy.1, hwy.2]
  have htab_hi : Tx * (By + 1) - (Ty + 1) * Bx < -0.575 := by
    nlinarith only [htx.1, htx.2, hty.1, hty.2, hb0l, hb0u, hb1l, hb1u]
  refine ⟨p.T, T_mem_K p, p.bot, bot_mem_K p, ?_, ?_, ?_⟩
  · change 0 < (Wx - 0) * (Ty - (-1)) - (Wy - (-1)) * (Tx - 0)
    linarith only [hta_lo]
  · change (Wx - 0) * (By - (-1)) - (Wy - (-1)) * (Bx - 0) < 0
    linarith only [htb_hi]
  · simp only [inc, turn, norm2, centralZ, vec2, ↓reduceIte, one_ne_zero]
    have h1 : (Wx * (Ty + 1) - (Wy + 1) * Tx) * (Bx ^ 2 + By ^ 2 - 1) < 0.047 * 0.363 := by
      nlinarith only [hta_lo, hta_hi, hnb_lo, hnb_hi]
    have h2 : -((Wx * (By + 1) - (Wy + 1) * Bx) * (Tx ^ 2 + Ty ^ 2 - 1)) < 0.550 * 0.102 := by
      nlinarith only [htb_lo, htb_hi, hnt_lo, hnt_hi]
    have h3 : (Tx * (By + 1) - (Ty + 1) * Bx) * (Wx ^ 2 + Wy ^ 2 - 1) < -0.575 * 0.135 := by
      nlinarith only [htab_hi, hnw_lo, hnw_hi]
    change ((Wx - 0) * (Ty - -1) - (Wy - -1) * (Tx - 0)) * (Bx * Bx + By * By - (0 * 0 + -1 * -1)) -
        ((Wx - 0) * (By - -1) - (Wy - -1) * (Bx - 0)) * (Tx * Tx + Ty * Ty - (0 * 0 + -1 * -1)) +
        ((Tx - 0) * (By - -1) - (Ty - -1) * (Bx - 0)) * (Wx * Wx + Wy * Wy - (0 * 0 + -1 * -1)) < 0
    linarith only [h1, h2, h3]

theorem exitSite_centralZ_tiles (p : Plan) :
    Tiles p.built p.built.K {p.exitSite} {(centralZ, 0)} := by
  rintro x hx y hy
  rw [mem_singleton_iff] at hx hy; subst hx; subst hy
  exact agrees_of_no_support fun _ _ hsupp =>
    excludes_four (support_symm hsupp) (four_centralZ_W p)

#print axioms botSite_lower_tiles
#print axioms botSite_upper_tiles
#print axioms botSite_primary_rails_tiles
#print axioms circle_arc_interior_stop_lt
#print axioms circle_arc_interior_stop_le
#print axioms circle_arc_interior_stop_gt
#print axioms turn_interior_stop_rail_of_dot_neg
#print axioms turn_interior_stop_rail_of_dot_nonpos
#print axioms turn_interior_stop_rail_of_ratio
#print axioms turn_interior_lower_rb0_criterion
#print axioms turn_interior_upper_rt0_criterion
#print axioms turn_ne_botSite_botSite_tiles
#print axioms exitSite_botSite_tiles
#print axioms exitSite_topSite_tiles
#print axioms exitSite_centralZ_tiles

end
end DT.Lean23P
