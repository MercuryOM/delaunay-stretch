import Bounds20
import Lean20B

/-!
# Lean21E: 无条件证明 `Plan.secondBand`（第一次复制的两条短轨满足 `poolBand`）

独立命名空间：`DT.Lean21E`

本模块直接基于 `Bounds20`、`Lean20B`、`Lean20D`、`Lean20M` 与 `GlobalEmptyCircle`，
在**不依赖 `p.Bounds`、不依赖 `p.Data`、不引入任何额外数值假设**的前提下，
无条件证明任意 `p : Plan` 均满足 `p.secondBand`：

对任意 `z ∈ ground p.second`，
`1.35 * p.m ≤ dist p.E z ∧ dist p.E z ≤ 987 * p.m ∧ 0 < z 0 ∧ 1 < dist (0 : P) z`。

## 证明路线

1. **不动点距离缩放**：`ground p.second` 中的点均为 `z = simIter p.E p.k 1 (p.s.rail σ t)`
   （`σ ∈ {1, -1}`, `t ∈ Icc p.H p.G`），故 `dist p.E z = p.k * dist p.E (p.s.rail σ t)`。
2. **`[p.H, p.G]` 上两轨双坐标单调性**：
   - 上轨：`x` 严格递增、`y` 严格递减（复用 `Lean20M`）；
   - 下轨：`x` 严格递增（复用 `Lean20M`），`y` 严格递减性相反即严格递增（由 `s.x t < 0.89 < sin 1.1`
     得 `t - arcsin(s.x t) ∈ (-1.50, 0) ⊆ (-π/2, π/2)`，故导数 `speed * cos(t - angle) > 0`）。
3. **象限单调距离夹逼**：在 `E` 的同一象限内，端点坐标界直接给出整条短轨到 `E` 的距离上下界：
   - 上轨：`dist p.E p.T ≤ dist p.E (p.s.rail 1 t) ≤ dist p.E (p.s.rail 1 p.H)`；
   - 下轨：`dist p.E (p.s.rail (-1) p.G) ≤ dist p.E (p.s.rail (-1) t) ≤ dist p.E (p.s.rail (-1) p.H)`。
4. **比值消去与绝对上界**：
   - 下界 `1.35 * p.m ≤ p.k * dist p.E q` 由 `p.m = p.k * dist p.T (p.s.rail 1 p.H)` 与 `0 < p.k`
     约去 `p.k`，化归为 `1.35 * dist p.T ptH ≤ dist p.E T`（上轨）与 `1.35 * dist p.T ptH ≤ dist p.E bot`（下轨）；
   - 上界由 `dist p.E z ≤ 0.04`（上轨 `p.k * dist p.E ptH = dist p.E W < 0.003`，
     下轨 `p.k * dist p.E pbH = dist p.E T < 0.035`）同时推出 `dist p.E z ≤ 987 * p.m`、`0 < z 0` 与 `1 < dist (0 : P) z`。
5. **端点真盒**：全部端点真盒（`T, ptH, pbH, bot, E, m, k`）直接从 `Lean20B.r_O_bounds_at_G_H p.ideal`
   与 `Lean20D.ideal_trig_and_x_boxes p.ideal` 推出，零外部输入。
-/

open Real Set Filter Topology DT DT.Layer20 DT.Path19 DT.Lean20M DT.Lean20D DT.Lean20B
open scoped RealInnerProductSpace Classical

namespace DT.Lean21E

noncomputable section

/-! ## 1. 纯几何辅助引理 -/

private lemma dist_sq_eq_coords (a b : P) :
    dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
  rw [dist_eq_norm, norm2]
  simp only [PiLp.sub_apply]
  ring

/-- 上轨象限距离夹逼：若 `a 0 ≤ q 0 ≤ b 0 ≤ E 0` 且 `E 1 ≤ b 1 ≤ q 1 ≤ a 1`，
    则 `dist E b ≤ dist E q ≤ dist E a`。 -/
private lemma dist_pinch_top_quadrant {E a b q : P}
    (hx1 : a 0 ≤ q 0) (hx2 : q 0 ≤ b 0) (hx3 : b 0 ≤ E 0)
    (hy1 : E 1 ≤ b 1) (hy2 : b 1 ≤ q 1) (hy3 : q 1 ≤ a 1) :
    dist E b ≤ dist E q ∧ dist E q ≤ dist E a := by
  have hlo_sq : dist E b ^ 2 ≤ dist E q ^ 2 := by
    rw [dist_sq_eq_coords, dist_sq_eq_coords]
    nlinarith
  have hhi_sq : dist E q ^ 2 ≤ dist E a ^ 2 := by
    rw [dist_sq_eq_coords, dist_sq_eq_coords]
    nlinarith
  exact ⟨by nlinarith [dist_nonneg (x := E) (y := b), dist_nonneg (x := E) (y := q)],
         by nlinarith [dist_nonneg (x := E) (y := q), dist_nonneg (x := E) (y := a)]⟩

/-- 下轨象限距离夹逼：若 `a 0 ≤ q 0 ≤ b 0 ≤ E 0` 且 `a 1 ≤ q 1 ≤ b 1 ≤ E 1`，
    则 `dist E b ≤ dist E q ≤ dist E a`。 -/
private lemma dist_pinch_bot_quadrant {E a b q : P}
    (hx1 : a 0 ≤ q 0) (hx2 : q 0 ≤ b 0) (hx3 : b 0 ≤ E 0)
    (hy1 : a 1 ≤ q 1) (hy2 : q 1 ≤ b 1) (hy3 : b 1 ≤ E 1) :
    dist E b ≤ dist E q ∧ dist E q ≤ dist E a := by
  have hlo_sq : dist E b ^ 2 ≤ dist E q ^ 2 := by
    rw [dist_sq_eq_coords, dist_sq_eq_coords]
    nlinarith
  have hhi_sq : dist E q ^ 2 ≤ dist E a ^ 2 := by
    rw [dist_sq_eq_coords, dist_sq_eq_coords]
    nlinarith
  exact ⟨by nlinarith [dist_nonneg (x := E) (y := b), dist_nonneg (x := E) (y := q)],
         by nlinarith [dist_nonneg (x := E) (y := q), dist_nonneg (x := E) (y := a)]⟩

/-- 由 `dist E z ≤ 0.04` 及 `E 0 > 1.06`、`m > 0.00075` 直接推出 `poolBand` 的后三条不等式。 -/
private lemma poolBand_tail_of_dist_le {E z : P} {m : ℝ}
    (hE0 : 1.06 < E 0) (hm_lo : 0.00075 < m) (hdz : dist E z ≤ 0.04) :
    dist E z ≤ 987 * m ∧ 0 < z 0 ∧ 1 < dist (0 : P) z := by
  have hcoord : |E 0 - z 0| ≤ dist E z := by
    have hsq : (E 0 - z 0) ^ 2 ≤ dist E z ^ 2 := by
      rw [dist_sq_eq_coords]; nlinarith
    have := abs_le_of_sq_le_sq hsq (dist_nonneg (x := E) (y := z))
    exact this
  have hz0_lb : 1.02 < z 0 := by
    have h1 := (abs_le.mp hcoord).2
    linarith
  have hnorm_ge : z 0 ≤ dist (0 : P) z := by
    have hsq : z 0 ^ 2 ≤ dist (0 : P) z ^ 2 := by
      rw [dist_sq_eq_coords]; simp only [PiLp.zero_apply]; nlinarith
    nlinarith [dist_nonneg (x := (0 : P)) (y := z)]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- `ground p.second` 成员分解：必为第一层复制后的上轨或下轨 `[p.H, p.G]` 上某一点。 -/
lemma mem_ground_second_iff (p : Plan) {z : P} :
    z ∈ ground p.second ↔
      ∃ t ∈ Icc p.H p.G,
        z = simIter p.E p.k 1 (p.s.rail 1 t) ∨ z = simIter p.E p.k 1 (p.s.rail (-1) t) := by
  constructor
  · rintro ⟨⟨q, l⟩, ⟨⟨q0, l0⟩, hsrc, hrep⟩, rfl⟩
    have hq : q = simIter p.E p.k 1 q0 := (congrArg Prod.fst hrep).symm
    dsimp only
    rw [hq]
    rcases hsrc with ⟨t, ht, heq⟩ | ⟨t, ht, heq⟩
    · have hq0 : q0 = p.s.rail 1 t := (congrArg Prod.fst heq).symm
      exact ⟨t, ht, Or.inl (by rw [hq0])⟩
    · have hq0 : q0 = p.s.rail (-1) t := (congrArg Prod.fst heq).symm
      exact ⟨t, ht, Or.inr (by rw [hq0])⟩
  · rintro ⟨t, ht, h | h⟩
    · refine ⟨p.rep 1 (p.s.rail 1 t, p.u t), ?_, ?_⟩
      · exact ⟨(p.s.rail 1 t, p.u t), Or.inl ⟨t, ht, rfl⟩, rfl⟩
      · exact h.symm
    · refine ⟨p.rep 1 (p.s.rail (-1) t, p.v t), ?_, ?_⟩
      · exact ⟨(p.s.rail (-1) t, p.v t), Or.inr ⟨t, ht, rfl⟩, rfl⟩
      · exact h.symm

/-! ## 2. `[p.H, p.G]` 上两轨双坐标单调性（仅依赖 `p : Plan`） -/

/-- 在 `[p.H, p.G]` 上，下轨切角 `g - s.angle g` 严格位于 `(-π/2, 0)`。 -/
private lemma bot_angle_mem_neg_pi_div_two (p : Plan) {g : ℝ} (hg : g ∈ Icc p.H p.G) :
    g - p.s.angle g ∈ Ioo (-(π / 2)) 0 := by
  have hp := p.pars
  have hmem : g ∈ Icc p.s.lo p.s.hi :=
    ⟨hp.hlo.le.trans (hp.hXH.trans hg.1), hg.2.trans hp.hhi.le⟩
  have hx_pos : 0 < p.s.x g := p.s.x_pos hmem
  have hx_hi : p.s.x g < 0.89 := p.s.hx_hi g hmem
  have hsin11 : (0.89 : ℝ) < Real.sin 1.1 :=
    lt_of_lt_of_le (by unfold DT.Lean18N.sinHi11'; norm_num)
      (DT.Lean18N.sin_bounds_11_nn (by norm_num : (0 : ℝ) ≤ 1.1)).1
  have h11_mem : (1.1 : ℝ) ∈ Icc (-(π / 2)) (π / 2) :=
    ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
  have ha_pos : 0 < Real.arcsin (p.s.x g) := Real.arcsin_pos.mpr hx_pos
  have ha_lt : Real.arcsin (p.s.x g) < 1.1 := by
    rw [← Real.arcsin_sin h11_mem.1 h11_mem.2]
    exact Real.arcsin_lt_arcsin (by linarith) (hx_hi.trans hsin11) (Real.sin_le_one 1.1)
  have hH_lo : (-0.40 : ℝ) ≤ p.H := hp.hH_icc.1
  change g - Real.arcsin (p.s.x g) ∈ Ioo (-(π / 2)) 0
  exact ⟨by linarith [hg.1, hH_lo, Real.pi_gt_d2], by linarith [hg.2, hp.hG_icc.2]⟩

/-- 下轨第 `1` 坐标在 `[p.H, p.G]` 上导数严格为正。 -/
private lemma hasDerivAt_rail_bot_one_HG (p : Plan) {g : ℝ} (hg : g ∈ Icc p.H p.G) :
    HasDerivAt (fun t => p.s.rail (-1) t 1) (p.s.speed (-1) g * Real.cos (g - p.s.angle g)) g ∧
    0 < p.s.speed (-1) g * Real.cos (g - p.s.angle g) := by
  have hp := p.pars
  have hmem : g ∈ Icc p.s.lo p.s.hi :=
    ⟨hp.hlo.le.trans (hp.hXH.trans hg.1), hg.2.trans hp.hhi.le⟩
  have hd := p.s.hasDerivAt_rail (σ := -1) (by norm_num) hmem
  have hproj : HasDerivAt (fun t => ⟪p.s.rail (-1) t, e1⟫)
      ⟪p.s.speed (-1) g • p.s.tangent (-1) g, e1⟫ g := by
    have h := hd.inner ℝ (hasDerivAt_const g e1)
    simpa [inner_zero_right, add_zero] using h
  have hfun : (fun t => ⟪p.s.rail (-1) t, e1⟫) = (fun t => p.s.rail (-1) t 1) := by
    funext t; rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, e1]
  have hval : ⟪p.s.speed (-1) g • p.s.tangent (-1) g, e1⟫ =
      p.s.speed (-1) g * Real.cos (g - p.s.angle g) := by
    unfold DT.StripData.tangent railTangent
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, e1, rot90, eVec, sub_eq_add_neg, DT.StripData.angle]
  rw [hfun, hval] at hproj
  have hang := bot_angle_mem_neg_pi_div_two p hg
  have hcos : 0 < Real.cos (g - p.s.angle g) :=
    Real.cos_pos_of_mem_Ioo ⟨hang.1, by linarith [hang.2, pi_pos]⟩
  exact ⟨hproj, mul_pos (p.s.speed_pos (by norm_num) hmem) hcos⟩

/-- 下轨在 `[p.H, p.G]` 上纵坐标严格递增。 -/
theorem rail_bot_y_strictMonoOn_HG (p : Plan) :
    StrictMonoOn (fun t => p.s.rail (-1) t 1) (Icc p.H p.G) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc p.H p.G)
    (fun g hg => (hasDerivAt_rail_bot_one_HG p hg).1.continuousAt.continuousWithinAt) ?_
  rw [interior_Icc]
  intro g hg
  have hd := hasDerivAt_rail_bot_one_HG p (Ioo_subset_Icc_self hg)
  rw [hd.1.deriv]; exact hd.2

/-- 两条轨在 `[p.H, p.G]` 上的四项坐标单调性合并引理。 -/
theorem rail_coords_mono_HG (p : Plan) :
    MonotoneOn (fun t => p.s.rail 1 t 0) (Icc p.H p.G) ∧
    AntitoneOn (fun t => p.s.rail 1 t 1) (Icc p.H p.G) ∧
    MonotoneOn (fun t => p.s.rail (-1) t 0) (Icc p.H p.G) ∧
    MonotoneOn (fun t => p.s.rail (-1) t 1) (Icc p.H p.G) := by
  have hsub : Icc p.H p.G ⊆ Icc (-p.X) p.G :=
    fun _ ht => ⟨p.pars.hXH.trans ht.1, ht.2⟩
  exact ⟨(ideal_rail_top_x_strictMono p.ideal).1.monotoneOn.mono hsub,
         (ideal_rail_top_y_strictAnti p.ideal).1.antitoneOn.mono hsub,
         (ideal_rail_bot_x_strictMono p.ideal).1.monotoneOn.mono hsub,
         (rail_bot_y_strictMonoOn_HG p).monotoneOn⟩

/-! ## 3. 无条件端点包围盒（直接来自 `Lean20B` 与 `Lean20D`） -/

local syntax "qok" : tactic
macro_rules
  | `(tactic| qok) =>
    `(tactic| ((try simp only [QBox.add, QBox.sub, QBox.mulNN, QBox.mulNPNN, QBox.divPos,
        QBox.sqNN, QBox.sqNP, QBox.scalePos, QBox.oneSub, QBox.oneAdd,
        cosGBox, sinGBox, cosHBox, sinHBox, sinBBox, sinABox, cosGBBox, sinGBBox,
        xGBox, xHBox, cGBox, cHBox]) <;> norm_num))

/-- 第一步：从 `p.ideal`（经 `Lean20B` 与 `Lean20D`）导出端点坐标与 `k` 的简单有理区间。 -/
private theorem uncond_coord_boxes (p : Plan) :
    ((1.0469 : ℝ) ≤ p.T 0 ∧ p.T 0 ≤ 1.0470) ∧
    ((-0.0759 : ℝ) ≤ p.T 1 ∧ p.T 1 ≤ -0.0758) ∧
    ((0.830 : ℝ) ≤ p.s.rail (-1) p.G 0 ∧ p.s.rail (-1) p.G 0 ≤ 0.831) ∧
    ((-0.818 : ℝ) ≤ p.s.rail (-1) p.G 1 ∧ p.s.rail (-1) p.G 1 ≤ -0.817) ∧
    ((1.0409 : ℝ) ≤ p.s.rail 1 p.H 0 ∧ p.s.rail 1 p.H 0 ≤ 1.0410) ∧
    ((-0.0563 : ℝ) ≤ p.s.rail 1 p.H 1 ∧ p.s.rail 1 p.H 1 ≤ -0.0562) ∧
    ((0.676 : ℝ) ≤ p.s.rail (-1) p.H 0 ∧ p.s.rail (-1) p.H 0 ≤ 0.677) ∧
    ((-0.920 : ℝ) ≤ p.s.rail (-1) p.H 1 ∧ p.s.rail (-1) p.H 1 ≤ -0.919) ∧
    ((0.03704 : ℝ) ≤ p.k ∧ p.k ≤ 0.03705) ∧
    ((1.0611 : ℝ) ≤ p.E 0 ∧ p.E 0 ≤ 1.0613) ∧
    ((-0.1061 : ℝ) ≤ p.E 1 ∧ p.E 1 ≤ -0.1059) := by
  have tr := ideal_trig_and_x_boxes p.ideal
  have pc := point_coords_of_ideal p.ideal
  have ro := r_O_bounds_at_G_H p.ideal
  rcases tr with ⟨hcosG, hsinG, hcosH, hsinH, hsinB, hsinA, _, _, hxG, hxH, hcG, hcH⟩
  -- 转换 Lean20B 的 r, O 包围为 QBox
  have hrG : QBox.mem ⟨68869101 / 10 ^ 8, 68869946 / 10 ^ 8⟩ (p.s.r p.G) := by
    unfold QBox.mem; push_cast; exact ro.1
  have hOG0 : QBox.mem ⟨39145936 / 10 ^ 8, 39147890 / 10 ^ 8⟩ (p.s.O p.G 0) := by
    unfold QBox.mem; push_cast; exact ro.2.1
  have hOG1 : QBox.mem ⟨-28717205 / 10 ^ 8, -28716135 / 10 ^ 8⟩ (p.s.O p.G 1) := by
    unfold QBox.mem; push_cast; exact ro.2.2.1
  have hrH : QBox.mem ⟨73768788 / 10 ^ 8, 73769214 / 10 ^ 8⟩ (p.s.r p.H) := by
    unfold QBox.mem; push_cast; exact ro.2.2.2.1
  have hOH0 : QBox.mem ⟨33387647 / 10 ^ 8, 33388696 / 10 ^ 8⟩ (p.s.O p.H 0) := by
    unfold QBox.mem; push_cast; exact ro.2.2.2.2.1
  have hOH1 : QBox.mem ⟨-26674675 / 10 ^ 8, -26673967 / 10 ^ 8⟩ (p.s.O p.H 1) := by
    unfold QBox.mem; push_cast; exact ro.2.2.2.2.2
  have hxG_in : p.s.x p.G ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [p.s.x_pos p.pars.hG_mem],
     le_of_lt (lt_of_lt_of_le (p.s.hx_hi p.G p.pars.hG_mem) (by norm_num))⟩
  have hxH_in : p.s.x p.H ∈ Icc (-1 : ℝ) 1 := by
    have hpos : 0 < p.s.x p.H := p.s.x_pos p.pars.hH_mem
    have hhi : p.s.x p.H < 0.89 := p.s.hx_hi p.H p.pars.hH_mem
    exact ⟨by linarith, by linarith⟩
  -- 轨点坐标盒
  have hT_raw := rail_top_coords p.s p.G hxG_in
  have hB_raw := rail_bot_coords p.s p.G hxG_in
  have hptH_raw := rail_top_coords p.s p.H hxH_in
  have hpbH_raw := rail_bot_coords p.s p.H hxH_in
  have hT0 : QBox.mem ⟨10469 / 10 ^ 4, 10470 / 10 ^ 4⟩ (p.T 0) := by
    change QBox.mem _ (p.s.rail 1 p.G 0); rw [hT_raw.1]
    have hm := QBox.mem_mulNN hrG
      (QBox.mem_sub (QBox.mem_mulNN hcosG hcG (by qok) (by qok))
                    (QBox.mem_mulNPNN hsinG hxG (by qok) (by qok)))
      (by qok) (by qok)
    exact QBox.mem_mono (QBox.mem_add hOG0 hm) (by qok) (by qok)
  have hT1 : QBox.mem ⟨-759 / 10 ^ 4, -758 / 10 ^ 4⟩ (p.T 1) := by
    change QBox.mem _ (p.s.rail 1 p.G 1); rw [hT_raw.2]
    have hm := QBox.mem_mulNN hrG
      (QBox.mem_add (QBox.mem_mulNPNN hsinG hcG (by qok) (by qok))
                    (QBox.mem_mulNN hcosG hxG (by qok) (by qok)))
      (by qok) (by qok)
    exact QBox.mem_mono (QBox.mem_add hOG1 hm) (by qok) (by qok)
  have hbot0 : QBox.mem ⟨830 / 10 ^ 3, 831 / 10 ^ 3⟩ (p.s.rail (-1) p.G 0) := by
    rw [hB_raw.1]
    have hm := QBox.mem_mulNN hrG
      (QBox.mem_add (QBox.mem_mulNN hcosG hcG (by qok) (by qok))
                    (QBox.mem_mulNPNN hsinG hxG (by qok) (by qok)))
      (by qok) (by qok)
    exact QBox.mem_mono (QBox.mem_add hOG0 hm) (by qok) (by qok)
  have hbot1 : QBox.mem ⟨-818 / 10 ^ 3, -817 / 10 ^ 3⟩ (p.s.rail (-1) p.G 1) := by
    rw [hB_raw.2]
    have hd := QBox.mem_sub (QBox.mem_mulNPNN hsinG hcG (by qok) (by qok))
                            (QBox.mem_mulNN hcosG hxG (by qok) (by qok))
    have hm := QBox.mem_mulNPNN hd hrG (by qok) (by qok)
    rw [mul_comm] at hm
    exact QBox.mem_mono (QBox.mem_add hOG1 hm) (by qok) (by qok)
  have hptH0 : QBox.mem ⟨10409 / 10 ^ 4, 10410 / 10 ^ 4⟩ (p.s.rail 1 p.H 0) := by
    rw [hptH_raw.1]
    have hm := QBox.mem_mulNN hrH
      (QBox.mem_sub (QBox.mem_mulNN hcosH hcH (by qok) (by qok))
                    (QBox.mem_mulNPNN hsinH hxH (by qok) (by qok)))
      (by qok) (by qok)
    exact QBox.mem_mono (QBox.mem_add hOH0 hm) (by qok) (by qok)
  have hptH1 : QBox.mem ⟨-563 / 10 ^ 4, -562 / 10 ^ 4⟩ (p.s.rail 1 p.H 1) := by
    rw [hptH_raw.2]
    have hm := QBox.mem_mulNN hrH
      (QBox.mem_add (QBox.mem_mulNPNN hsinH hcH (by qok) (by qok))
                    (QBox.mem_mulNN hcosH hxH (by qok) (by qok)))
      (by qok) (by qok)
    exact QBox.mem_mono (QBox.mem_add hOH1 hm) (by qok) (by qok)
  have hpbH0 : QBox.mem ⟨676 / 10 ^ 3, 677 / 10 ^ 3⟩ (p.s.rail (-1) p.H 0) := by
    rw [hpbH_raw.1]
    have hm := QBox.mem_mulNN hrH
      (QBox.mem_add (QBox.mem_mulNN hcosH hcH (by qok) (by qok))
                    (QBox.mem_mulNPNN hsinH hxH (by qok) (by qok)))
      (by qok) (by qok)
    exact QBox.mem_mono (QBox.mem_add hOH0 hm) (by qok) (by qok)
  have hpbH1 : QBox.mem ⟨-920 / 10 ^ 3, -919 / 10 ^ 3⟩ (p.s.rail (-1) p.H 1) := by
    rw [hpbH_raw.2]
    have hd := QBox.mem_sub (QBox.mem_mulNPNN hsinH hcH (by qok) (by qok))
                            (QBox.mem_mulNN hcosH hxH (by qok) (by qok))
    have hm := QBox.mem_mulNPNN hd hrH (by qok) (by qok)
    rw [mul_comm] at hm
    exact QBox.mem_mono (QBox.mem_add hOH1 hm) (by qok) (by qok)
  -- k 包围盒（由 scale_explicit + rG, rH 推出，精度 ~1e-6）
  have hk : QBox.mem ⟨3704 / 10 ^ 5, 3705 / 10 ^ 5⟩ p.k := by
    change QBox.mem _ (scale p.s p.G p.B)
    rw [scale_explicit]
    have hnum := QBox.mem_mulNN (QBox.mem_mulNN hrG hxG (by qok) (by qok)) hsinA (by qok) (by qok)
    have hden := QBox.mem_mulNN (QBox.mem_mulNN hsinB hrH (by qok) (by qok)) hxH (by qok) (by qok)
    exact QBox.mem_mono (QBox.mem_divPos hnum hden (by qok) (by qok)) (by qok) (by qok)
  -- E 包围盒
  have hE0 : QBox.mem ⟨10611 / 10 ^ 4, 10613 / 10 ^ 4⟩ (p.E 0) := by
    change QBox.mem _ (point p.s p.G p.B 0); rw [pc.2.2.1]
    have hm := QBox.mem_mulNN (QBox.mem_divPos hk (QBox.mem_oneSub hk) (by qok) (by qok))
      (QBox.mem_sub hT0 hpbH0) (by qok) (by qok)
    exact QBox.mem_mono (QBox.mem_add hT0 hm) (by qok) (by qok)
  have hE1 : QBox.mem ⟨-1061 / 10 ^ 4, -1059 / 10 ^ 4⟩ (p.E 1) := by
    change QBox.mem _ (point p.s p.G p.B 1); rw [pc.2.2.2]
    have hm := QBox.mem_mulNN (QBox.mem_divPos hk (QBox.mem_oneAdd hk) (by qok) (by qok))
      (QBox.mem_sub hT1 hpbH1) (by qok) (by qok)
    exact QBox.mem_mono (QBox.mem_sub hT1 hm) (by qok) (by qok)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold QBox.mem at hT0; norm_num at hT0; exact ⟨by linarith [hT0.1], by linarith [hT0.2]⟩
  · unfold QBox.mem at hT1; norm_num at hT1; exact ⟨by linarith [hT1.1], by linarith [hT1.2]⟩
  · unfold QBox.mem at hbot0; norm_num at hbot0; exact ⟨by linarith [hbot0.1], by linarith [hbot0.2]⟩
  · unfold QBox.mem at hbot1; norm_num at hbot1; exact ⟨by linarith [hbot1.1], by linarith [hbot1.2]⟩
  · unfold QBox.mem at hptH0; norm_num at hptH0; exact ⟨by linarith [hptH0.1], by linarith [hptH0.2]⟩
  · unfold QBox.mem at hptH1; norm_num at hptH1; exact ⟨by linarith [hptH1.1], by linarith [hptH1.2]⟩
  · unfold QBox.mem at hpbH0; norm_num at hpbH0; exact ⟨by linarith [hpbH0.1], by linarith [hpbH0.2]⟩
  · unfold QBox.mem at hpbH1; norm_num at hpbH1; exact ⟨by linarith [hpbH1.1], by linarith [hpbH1.2]⟩
  · unfold QBox.mem at hk; norm_num at hk; exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
  · unfold QBox.mem at hE0; norm_num at hE0; exact ⟨by linarith [hE0.1], by linarith [hE0.2]⟩
  · unfold QBox.mem at hE1; norm_num at hE1; exact ⟨by linarith [hE1.1], by linarith [hE1.2]⟩

/-- 第二步：从坐标包围盒导出 `secondBand` 所需的距离与象限不等式。 -/
private theorem uncond_endpoint_boxes (p : Plan) :
    (1.06 : ℝ) < p.E 0 ∧
    (0.00075 : ℝ) < p.m ∧
    p.T 0 ≤ p.E 0 ∧ p.E 1 ≤ p.T 1 ∧
    p.s.rail (-1) p.G 0 ≤ p.E 0 ∧ p.s.rail (-1) p.G 1 ≤ p.E 1 ∧
    p.s.rail 1 p.H 0 ≤ p.E 0 ∧ p.E 1 ≤ p.s.rail 1 p.H 1 ∧
    p.s.rail (-1) p.H 0 ≤ p.E 0 ∧ p.s.rail (-1) p.H 1 ≤ p.E 1 ∧
    1.35 * dist p.T (p.s.rail 1 p.H) ≤ dist p.E p.T ∧
    1.35 * dist p.T (p.s.rail 1 p.H) ≤ dist p.E (p.s.rail (-1) p.G) ∧
    p.k * dist p.E (p.s.rail 1 p.H) ≤ 0.04 ∧
    dist p.E p.T ≤ 0.04 := by
  rcases uncond_coord_boxes p with
    ⟨hT0', hT1', hbot0', hbot1', hptH0', hptH1', hpbH0', hpbH1', hk', hE0', hE1'⟩
  -- 距离界：dist T ptH ∈ [0.0203, 0.0207]
  have hdTpt_lo : (0.0203 : ℝ) ≤ dist p.T (p.s.rail 1 p.H) := by
    have hdx : (0.0059 : ℝ) ≤ p.T 0 - p.s.rail 1 p.H 0 := by linarith [hT0'.1, hptH0'.2]
    have hdy : (0.0195 : ℝ) ≤ p.s.rail 1 p.H 1 - p.T 1 := by linarith [hT1'.2, hptH1'.1]
    have hsq : (0.0203 : ℝ) ^ 2 ≤ dist p.T (p.s.rail 1 p.H) ^ 2 := by
      rw [dist_sq_eq_coords]; nlinarith only [hdx, hdy]
    nlinarith only [hsq, dist_nonneg (x := p.T) (y := p.s.rail 1 p.H)]
  have hdTpt_hi : dist p.T (p.s.rail 1 p.H) ≤ (0.0207 : ℝ) := by
    have hdx1 : (0 : ℝ) ≤ p.T 0 - p.s.rail 1 p.H 0 := by linarith [hT0'.1, hptH0'.2]
    have hdx2 : p.T 0 - p.s.rail 1 p.H 0 ≤ (0.0061 : ℝ) := by linarith [hT0'.2, hptH0'.1]
    have hdy1 : (0 : ℝ) ≤ p.s.rail 1 p.H 1 - p.T 1 := by linarith [hT1'.2, hptH1'.1]
    have hdy2 : p.s.rail 1 p.H 1 - p.T 1 ≤ (0.0197 : ℝ) := by linarith [hT1'.1, hptH1'.2]
    have hsq : dist p.T (p.s.rail 1 p.H) ^ 2 ≤ (0.0207 : ℝ) ^ 2 := by
      rw [dist_sq_eq_coords]; nlinarith only [hdx1, hdx2, hdy1, hdy2]
    nlinarith only [hsq, dist_nonneg (x := p.T) (y := p.s.rail 1 p.H)]
  have hm_eq : p.m = p.k * dist p.T (p.s.rail 1 p.H) := (ideal_glue_and_width_eq p.ideal).2.2.2
  have hm_lo : (0.00075 : ℝ) < p.m := by
    rw [hm_eq]; nlinarith only [hk'.1, hdTpt_lo]
  -- dist E T ∈ [0.033, 0.04]
  have hdET_lo : (0.033 : ℝ) ≤ dist p.E p.T := by
    have hdx : (0.0141 : ℝ) ≤ p.E 0 - p.T 0 := by linarith [hE0'.1, hT0'.2]
    have hdy : (0.0300 : ℝ) ≤ p.T 1 - p.E 1 := by linarith [hE1'.2, hT1'.1]
    have hsq : (0.033 : ℝ) ^ 2 ≤ dist p.E p.T ^ 2 := by
      rw [dist_sq_eq_coords]; nlinarith only [hdx, hdy]
    nlinarith only [hsq, dist_nonneg (x := p.E) (y := p.T)]
  have hdET_hi : dist p.E p.T ≤ (0.04 : ℝ) := by
    have hdx1 : (0 : ℝ) ≤ p.E 0 - p.T 0 := by linarith [hE0'.1, hT0'.2]
    have hdx2 : p.E 0 - p.T 0 ≤ (0.0144 : ℝ) := by linarith [hE0'.2, hT0'.1]
    have hdy1 : (0 : ℝ) ≤ p.T 1 - p.E 1 := by linarith [hE1'.2, hT1'.1]
    have hdy2 : p.T 1 - p.E 1 ≤ (0.0303 : ℝ) := by linarith [hE1'.1, hT1'.2]
    have hsq : dist p.E p.T ^ 2 ≤ (0.04 : ℝ) ^ 2 := by
      rw [dist_sq_eq_coords]; nlinarith only [hdx1, hdx2, hdy1, hdy2]
    nlinarith only [hsq, dist_nonneg (x := p.E) (y := p.T)]
  -- dist E bot ≥ 0.7
  have hdEbot_lo : (0.7 : ℝ) ≤ dist p.E (p.s.rail (-1) p.G) := by
    have hdy : (0.7 : ℝ) ≤ p.E 1 - p.s.rail (-1) p.G 1 := by linarith [hE1'.1, hbot1'.2]
    have hsq : (0.7 : ℝ) ^ 2 ≤ dist p.E (p.s.rail (-1) p.G) ^ 2 := by
      rw [dist_sq_eq_coords]; nlinarith only [hdy]
    nlinarith only [hsq, dist_nonneg (x := p.E) (y := p.s.rail (-1) p.G)]
  -- dist E ptH ≤ 0.06, hence k * dist E ptH ≤ 0.04
  have hdEptH_hi : dist p.E (p.s.rail 1 p.H) ≤ (0.06 : ℝ) := by
    have hdx1 : (0 : ℝ) ≤ p.E 0 - p.s.rail 1 p.H 0 := by linarith [hE0'.1, hptH0'.2]
    have hdx2 : p.E 0 - p.s.rail 1 p.H 0 ≤ (0.0204 : ℝ) := by linarith [hE0'.2, hptH0'.1]
    have hdy1 : (0 : ℝ) ≤ p.s.rail 1 p.H 1 - p.E 1 := by linarith [hE1'.2, hptH1'.1]
    have hdy2 : p.s.rail 1 p.H 1 - p.E 1 ≤ (0.0499 : ℝ) := by linarith [hE1'.1, hptH1'.2]
    have hsq : dist p.E (p.s.rail 1 p.H) ^ 2 ≤ (0.06 : ℝ) ^ 2 := by
      rw [dist_sq_eq_coords]; nlinarith only [hdx1, hdx2, hdy1, hdy2]
    nlinarith only [hsq, dist_nonneg (x := p.E) (y := p.s.rail 1 p.H)]
  refine ⟨by linarith [hE0'.1], hm_lo,
    by linarith [hT0'.2, hE0'.1], by linarith [hE1'.2, hT1'.1],
    by linarith [hbot0'.2, hE0'.1], by linarith [hbot1'.2, hE1'.1],
    by linarith [hptH0'.2, hE0'.1], by linarith [hE1'.2, hptH1'.1],
    by linarith [hpbH0'.2, hE0'.1], by linarith [hpbH1'.2, hE1'.1],
    by linarith [hdTpt_hi, hdET_lo],
    by linarith [hdTpt_hi, hdEbot_lo],
    by nlinarith [hk'.2, hdEptH_hi],
    hdET_hi⟩

/-! ## 4. 主定理：无条件证明 `Plan.secondBand` -/

/-- **主定理（无条件）**：对任意 `p : Plan`，`p.secondBand` 成立。
    即第一次复制的两条短轨 `[p.H, p.G]` 上的每一点均满足 `poolBand` 的全部四条不等式。 -/
theorem secondBand (p : Plan) : p.secondBand := by
  have hmono := rail_coords_mono_HG p
  have hb := uncond_endpoint_boxes p
  rcases hb with ⟨hE0_gt, hm_lo, hT0_le, hE1_leT, hbot0_le, hbot1_le, hptH0_le, hE1_leptH,
    hpbH0_le, hpbH1_le, hrat_top, hrat_bot, hup_top, hup_bot⟩
  have hk_pos : 0 < p.k := p.pars.hk_pos
  have gw := ideal_glue_and_width_eq p.ideal
  have hm_eq : p.m = p.k * dist p.T (p.s.rail 1 p.H) := gw.2.2.2
  have hpbH_fix : p.k * dist p.E (p.s.rail (-1) p.H) = dist p.E p.T := by
    have h := simIter_dist_fix (E := p.E) hk_pos.le 1 (p.s.rail (-1) p.H)
    rw [show simIter p.E p.k 1 (p.s.rail (-1) p.H) = p.T from gw.1, pow_one] at h
    exact h.symm
  intro z hz
  rw [mem_ground_second_iff] at hz
  rcases hz with ⟨t, ht, rfl | rfl⟩
  · -- 上轨分支：`z = simIter p.E p.k 1 (p.s.rail 1 t)`
    have hH_mem : p.H ∈ Icc p.H p.G := ⟨le_rfl, p.pars.hHG⟩
    have hG_mem : p.G ∈ Icc p.H p.G := ⟨p.pars.hHG, le_rfl⟩
    have hpinch := dist_pinch_top_quadrant
      (hmono.1 hH_mem ht ht.1) (hmono.1 ht hG_mem ht.2) hT0_le
      hE1_leT (hmono.2.1 ht hG_mem ht.2) (hmono.2.1 hH_mem ht ht.1)
    have hd_eq : dist p.E (simIter p.E p.k 1 (p.s.rail 1 t)) = p.k * dist p.E (p.s.rail 1 t) := by
      rw [simIter_dist_fix hk_pos.le, pow_one]
    have hlo : 1.35 * p.m ≤ dist p.E (simIter p.E p.k 1 (p.s.rail 1 t)) := by
      rw [hd_eq, hm_eq]
      calc 1.35 * (p.k * dist p.T (p.s.rail 1 p.H))
          = p.k * (1.35 * dist p.T (p.s.rail 1 p.H)) := by ring
        _ ≤ p.k * dist p.E p.T := mul_le_mul_of_nonneg_left hrat_top hk_pos.le
        _ ≤ p.k * dist p.E (p.s.rail 1 t) := mul_le_mul_of_nonneg_left hpinch.1 hk_pos.le
    have hhi : dist p.E (simIter p.E p.k 1 (p.s.rail 1 t)) ≤ 0.04 := by
      rw [hd_eq]
      exact (mul_le_mul_of_nonneg_left hpinch.2 hk_pos.le).trans hup_top
    exact ⟨hlo, poolBand_tail_of_dist_le hE0_gt hm_lo hhi⟩
  · -- 下轨分支：`z = simIter p.E p.k 1 (p.s.rail (-1) t)`
    have hH_mem : p.H ∈ Icc p.H p.G := ⟨le_rfl, p.pars.hHG⟩
    have hG_mem : p.G ∈ Icc p.H p.G := ⟨p.pars.hHG, le_rfl⟩
    have hpinch := dist_pinch_bot_quadrant
      (hmono.2.2.1 hH_mem ht ht.1) (hmono.2.2.1 ht hG_mem ht.2) hbot0_le
      (hmono.2.2.2 hH_mem ht ht.1) (hmono.2.2.2 ht hG_mem ht.2) hbot1_le
    have hd_eq : dist p.E (simIter p.E p.k 1 (p.s.rail (-1) t)) = p.k * dist p.E (p.s.rail (-1) t) := by
      rw [simIter_dist_fix hk_pos.le, pow_one]
    have hlo : 1.35 * p.m ≤ dist p.E (simIter p.E p.k 1 (p.s.rail (-1) t)) := by
      rw [hd_eq, hm_eq]
      calc 1.35 * (p.k * dist p.T (p.s.rail 1 p.H))
          = p.k * (1.35 * dist p.T (p.s.rail 1 p.H)) := by ring
        _ ≤ p.k * dist p.E (p.s.rail (-1) p.G) := mul_le_mul_of_nonneg_left hrat_bot hk_pos.le
        _ ≤ p.k * dist p.E (p.s.rail (-1) t) := mul_le_mul_of_nonneg_left hpinch.1 hk_pos.le
    have hhi : dist p.E (simIter p.E p.k 1 (p.s.rail (-1) t)) ≤ 0.04 := by
      rw [hd_eq]
      calc p.k * dist p.E (p.s.rail (-1) t)
          ≤ p.k * dist p.E (p.s.rail (-1) p.H) := mul_le_mul_of_nonneg_left hpinch.2 hk_pos.le
        _ = dist p.E p.T := hpbH_fix
        _ ≤ 0.04 := hup_bot
    exact ⟨hlo, poolBand_tail_of_dist_le hE0_gt hm_lo hhi⟩

#print axioms mem_ground_second_iff
#print axioms rail_bot_y_strictMonoOn_HG
#print axioms rail_coords_mono_HG
#print axioms secondBand

end
end DT.Lean21E
