import Bounds20

/-!
# Lean21K：第 0、1、2 换向圆对第一次复制短轨 `ground p.second` 的空圆与接触刻画

独立命名空间：`DT.Lean21K`

基于 `Bounds20`（导入 `Plan20`、`Lean20D`、`Lean20N`、`Lean20O`、`Joint19` 等），
零 `sorry`、零 `admit`、零 `native_decide`、零新增公理地证明：

1. **无需 `Bounds`/`Data` 的无条件定理 `touch_one_second`**：
   `p.touch 1 (ground p.second)`。
   方法：直接以 `simIter_dist` 将圆 `(p.pt 1 p.O, p.k * p.R)` 拉回为 `(p.O, p.R)`，
   调用 `Lean20O.ideal_switch0_empty_iff`；唯一接触点位于 `g = p.G`，
   对应 `p.pt 1 p.T`（上轨，`σ = 1`）与 `p.pt 1 p.bot`（下轨，`σ = -1`），均属 `p.apexes 1`。

2. **无需 `Bounds`/`Data` 的无条件定理 `touch_zero_second`**：
   `p.touch 0 (ground p.second)`。
   方法：利用 `H` 处门与相似变换的镜像关系构造拉回圆
   `(O', r') = (switchCenter (p.s.rail 1 p.H) r' p.H p.α, switchRadius (p.s.r p.H) (p.s.x p.H) p.α)`，
   精确证明 `p.k * r' = p.R` 且 `p.pt 1 O' = p.O`（注意纸面上下轨在 `conjY` 下互换：
   `p.pt 1 (p.s.rail (-1) p.H) = p.T`、`p.pt 1 (p.s.rail 1 p.H) = p.W`）。
   因 `sin p.α ≤ p.α < 0.03 < 0.55 < p.s.x p.H`，拉回圆心 `O'` 严格位于 `p.s.O p.H` 后方
   （沿 `-eVec p.H`）；结合 `Lean20O.strip_circle_pow_gt_of_ne`、`p.s.rail_proj_strictMonoOn`
   与根轴圆幂差恒等式，证明在 `Ioc p.H p.G` 上严格空圆，在 `g = p.H` 处精确接触
   `p.T` 与 `p.W`，均属 `p.apexes 0`。

3. **仅依赖 `b : p.Bounds`（无需 `a : p.Data`）的严格空圆定理 `clear_two_second`**：
   `p.clear 2 (ground p.second)`（严格空圆，无接触）。
   方法：由 `simIter_dist` 拉回一层，等价于 `∀ q ∈ s.rail 1 '' [H,G] ∪ s.rail (-1) '' [H,G], k * R < dist (pt 1 O) q`。
   - **上轨（`σ = 1`）**：沿法向 `n = (1, 4)` 投影，由 `g + angle g < -0.283 + π/2` 得
     `cos(g + angle g) > sin 0.283 > 0.27`，从而 `sin - 4 cos < 0`，投影在 `[H, G]` 上单调递减，
     最小值取于 `g = G`（即 `p.T`）；再用 `b : p.Bounds` 与 `p.width` 证明
     `17 * (k * R)^2 < ⟪T - pt 1 O, (1, 4)⟫^2` 且内积为正，由 Cauchy–Schwarz 得严格空圆。
   - **下轨（`σ = -1`）**：由 `g - angle g ∈ (-π/2, π/2)` 得纵坐标在 `[H, G]` 上单调递增，
     最大值取于 `g = G`（即 `p.bot`）；再由 `bot 1 = O 1 + R * sin(G - B) < O 1` 及 `b : p.Bounds`
     直接给出 `k * R < (pt 1 O) 1 - bot 1 ≤ dist (pt 1 O) q`。
   另给出直接从 `a : p.Data` 调用的便捷推论 `clear_two_second_of_data`。
-/

open Real Set Filter Topology
open scoped RealInnerProductSpace Classical

namespace DT.Lean21K
noncomputable section

open DT DT.Layer20 DT.Path19 DT.Lean20M DT.Anchored19 DT.Lean13E DT.Lean20D DT.Lean20O

/-! ## 1. 基础几何引理与 `Plan` 成员/端点展开 -/

/-- `p.second` 在平面上的投影即 `p.pt 1` 作用下 `[p.H, p.G]` 段上、下轨的并。 -/
lemma mem_ground_second_iff (p : Plan) {z : P} :
    z ∈ ground p.second ↔
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ g ∈ Icc p.H p.G, p.pt 1 (p.s.rail σ g) = z := by
  constructor
  · rintro ⟨⟨w, l⟩, ⟨⟨q, l'⟩, hmem, hrep⟩, rfl⟩
    simp only [Plan.rep, Prod.mk.injEq] at hrep
    rcases hmem with ⟨g, hg, hq⟩ | ⟨g, hg, hq⟩
    · simp only [Prod.mk.injEq] at hq
      exact ⟨1, Or.inl rfl, g, hg, by simpa [Plan.pt, hq.1] using hrep.1⟩
    · simp only [Prod.mk.injEq] at hq
      exact ⟨-1, Or.inr rfl, g, hg, by simpa [Plan.pt, hq.1] using hrep.1⟩
  · rintro ⟨σ, hσ, g, hg, rfl⟩
    rcases hσ with rfl | rfl
    · refine ⟨p.rep 1 (p.s.rail 1 g, p.u g), ?_, rfl⟩
      exact ⟨(p.s.rail 1 g, p.u g), Or.inl ⟨g, hg, rfl⟩, rfl⟩
    · refine ⟨p.rep 1 (p.s.rail (-1) g, p.v g), ?_, rfl⟩
      exact ⟨(p.s.rail (-1) g, p.v g), Or.inr ⟨g, hg, rfl⟩, rfl⟩

/-- `p.face.atAngle` 在三个角点处分别精确落在 `p.bot`、`p.W`、`p.T`。 -/
lemma face_at_low (p : Plan) : p.face.atAngle p.low = p.bot := by
  rw [Plan.face, DT.Lean15G.switchCircleChart_atAngle]
  have d := ideal_domains p.ideal
  have hG_mem : p.G ∈ Icc p.s.lo p.s.hi := d.2.2.2.2.2.2.2.2.2.2.2.1
  have hsinB : Real.sin p.B ≠ 0 := (lt_trans d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).ne'
  have hξG : p.s.x p.G ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [p.s.hx_lo p.G hG_mem], by linarith [p.s.hx_hi p.G hG_mem]⟩
  change switchArcPt p.O p.R (p.G - p.B) = p.s.rail (-1) p.G
  unfold switchArcPt Plan.O Plan.R swO swR
  rw [p.s.rail_top_eq_stripTop, p.s.rail_bot_eq_stripBot]
  exact switch_entry_B_eq hsinB hξG

lemma face_at_high (p : Plan) : p.face.atAngle p.high = p.W := by
  rw [Plan.face, DT.Lean15G.switchCircleChart_atAngle]
  rfl

lemma face_at_tip (p : Plan) : p.face.atAngle p.tip = p.T := by
  rw [Plan.face, DT.Lean15G.switchCircleChart_atAngle]
  change switchArcPt p.O p.R (p.G + p.B) = p.T
  unfold switchArcPt Plan.O Plan.R swO switchCenter
  abel

lemma bot_mem_ends (p : Plan) : p.bot ∈ p.ends := by
  refine Or.inl ?_; exact (face_at_low p).symm

lemma W_mem_ends (p : Plan) : p.W ∈ p.ends := by
  refine Or.inr (Or.inl ?_); exact (face_at_high p).symm

lemma T_mem_ends (p : Plan) : p.T ∈ p.ends := by
  refine Or.inr (Or.inr ?_); exact (face_at_tip p).symm

/-- `conjY` 对单位方向向量的作用：`conjY (unitVec θ) = unitVec (-θ)`。 -/
private lemma conjY_unitVec (θ : ℝ) : conjY (unitVec θ) = unitVec (-θ) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [conjY, unitVec, Real.cos_neg, Real.sin_neg]

/-- 根轴圆幂差恒等式：若两圆 `(O₁, r₁)` 与 `(O₂, r₂)` 均经过 `q₀`，
    则对任意 `q` 有 `(‖q - O₂‖² - r₂²) - (‖q - O₁‖² - r₁²) = 2 * ⟪q₀ - q, O₂ - O₁⟫`。 -/
private lemma radical_axis_diff' {O₁ O₂ q₀ q : P} {r₁ r₂ : ℝ}
    (hp₁ : ‖q₀ - O₁‖ ^ 2 = r₁ ^ 2) (hp₂ : ‖q₀ - O₂‖ ^ 2 = r₂ ^ 2) :
    (‖q - O₂‖ ^ 2 - r₂ ^ 2) - (‖q - O₁‖ ^ 2 - r₁ ^ 2) = 2 * ⟪q₀ - q, O₂ - O₁⟫ := by
  have h1 : ‖q - O₁‖ ^ 2 - r₁ ^ 2 = ‖q - q₀‖ ^ 2 + 2 * ⟪q - q₀, q₀ - O₁⟫ := by
    have hrew : q - O₁ = (q - q₀) + (q₀ - O₁) := by abel
    rw [hrew, norm_add_sq_real, hp₁]; ring
  have h2 : ‖q - O₂‖ ^ 2 - r₂ ^ 2 = ‖q - q₀‖ ^ 2 + 2 * ⟪q - q₀, q₀ - O₂⟫ := by
    have hrew : q - O₂ = (q - q₀) + (q₀ - O₂) := by abel
    rw [hrew, norm_add_sq_real, hp₂]; ring
  rw [h1, h2]
  have hsub : ⟪q - q₀, q₀ - O₂⟫ - ⟪q - q₀, q₀ - O₁⟫ = ⟪q₀ - q, O₂ - O₁⟫ := by
    rw [← inner_sub_right, show (q₀ - O₂) - (q₀ - O₁) = -(O₂ - O₁) by abel,
      inner_neg_right, show q - q₀ = -(q₀ - q) by abel, inner_neg_left, neg_neg]
  linarith

/-! ## 2. 任务 1：`p.touch 1 (ground p.second)`（直接缩放 `Lean20O`，零额外前提） -/

/-- **`p.touch 1 (ground p.second)`**：无须任何 `Bounds`/`Data`，直接由 `Lean20O` 缩放得到。 -/
theorem touch_one_second (p : Plan) : p.touch 1 (ground p.second) := by
  have d := ideal_domains p.ideal
  have hk_pos : 0 < p.k := p.ideal.k.1
  have hsub : Icc p.H p.G ⊆ Icc (-p.X) p.G := fun g hg => ⟨d.2.2.2.2.2.2.2.2.1.trans hg.1, hg.2⟩
  constructor
  · intro z hz
    obtain ⟨σ, hσ_cases, g, hg, rfl⟩ := (mem_ground_second_iff p).mp hz
    have hσ : σ ^ 2 = 1 := by rcases hσ_cases with rfl | rfl <;> norm_num
    have hiff := ideal_switch0_empty_iff p.ideal hσ (hsub hg)
    change p.k ^ 1 * p.R ≤ dist (p.pt 1 p.O) (p.pt 1 (p.s.rail σ g))
    rw [Plan.pt, simIter_dist hk_pos.le 1, pow_one, dist_comm p.O]
    exact mul_le_mul_of_nonneg_left hiff.1 hk_pos.le
  · intro z hz heq
    obtain ⟨σ, hσ_cases, g, hg, rfl⟩ := (mem_ground_second_iff p).mp hz
    have hσ : σ ^ 2 = 1 := by rcases hσ_cases with rfl | rfl <;> norm_num
    have hiff := ideal_switch0_empty_iff p.ideal hσ (hsub hg)
    change dist (p.pt 1 p.O) (p.pt 1 (p.s.rail σ g)) = p.k ^ 1 * p.R at heq
    rw [Plan.pt, simIter_dist hk_pos.le 1, pow_one, dist_comm p.O] at heq
    have hdeq : dist (p.s.rail σ g) p.O = p.R :=
      mul_left_cancel₀ hk_pos.ne' heq
    have hgG : g = p.G := hiff.2.mp hdeq
    subst hgG
    rcases hσ_cases with rfl | rfl
    · exact ⟨p.T, T_mem_ends p, rfl⟩
    · exact ⟨p.bot, bot_mem_ends p, rfl⟩

/-! ## 3. 任务 2：`p.touch 0 (ground p.second)`（`H` 处门拉回与条带 sweep，零额外前提） -/

/-- `H` 处拉回圆的半径 `r' = switchRadius (s.r H) (s.x H) α` 满足 `p.k * r' = p.R`。 -/
private lemma pull_radius_mul_k (p : Plan) :
    p.k * switchRadius (p.s.r p.H) (p.s.x p.H) p.α = p.R := by
  have d := ideal_domains p.ideal
  have hH_mem : p.H ∈ Icc p.s.lo p.s.hi := d.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrH : p.s.r (hOf p.G p.B) ≠ 0 := (p.s.hr_pos p.H hH_mem).ne'
  have hxH : p.s.x (hOf p.G p.B) ≠ 0 := (p.s.x_pos hH_mem).ne'
  have hsinα : Real.sin (switchA p.B) ≠ 0 := d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.ne'
  have hsinB : Real.sin p.B ≠ 0 := (lt_trans d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).ne'
  change DT.Path19.scale p.s p.G p.B * switchRadius (p.s.r (hOf p.G p.B)) (p.s.x (hOf p.G p.B)) (switchA p.B) =
    switchRadius (p.s.r p.G) (p.s.x p.G) p.B
  rw [scale_explicit]
  unfold switchRadius
  field_simp [hrH, hxH, hsinα, hsinB]

/-- `H` 处拉回圆心 `O' = switchCenter (s.rail 1 H) r' H α` 在 `p.pt 1` 下的像精确等于 `p.O`。 -/
private lemma pull_center_map (p : Plan) :
    p.pt 1 (switchCenter (p.s.rail 1 p.H) (switchRadius (p.s.r p.H) (p.s.x p.H) p.α) p.H p.α) =
      p.O := by
  set r' := switchRadius (p.s.r p.H) (p.s.x p.H) p.α
  set O' := switchCenter (p.s.rail 1 p.H) r' p.H p.α
  have gw := ideal_glue_and_width_eq p.ideal
  have hptH : p.pt 1 (p.s.rail 1 p.H) = p.W := gw.2.1
  have hkr : p.k * r' = p.R := pull_radius_mul_k p
  have hstep : p.pt 1 O' = p.pt 1 (p.s.rail 1 p.H) - p.k • conjY (r' • unitVec (p.H + p.α)) := by
    change simIter p.E p.k 1 O' = simIter p.E p.k 1 (p.s.rail 1 p.H) - p.k • conjY (r' • unitVec (p.H + p.α))
    rw [simIter_succ, simIter_zero, simIter_succ, simIter_zero]
    unfold simStep
    have hdiff : O' - p.E = (p.s.rail 1 p.H - p.E) - r' • unitVec (p.H + p.α) := by
      dsimp only [O', switchCenter]; abel
    rw [hdiff, conjY_sub, smul_sub]
    abel
  rw [hstep, hptH, conjY_smul, smul_smul, hkr, conjY_unitVec,
    show -(p.H + p.α) = -p.H - p.α by ring]
  change switchExit p.O p.R p.H p.α - p.R • unitVec (-p.H - p.α) = p.O
  unfold switchExit
  abel

/-- `sin p.α < p.s.x p.H`（由 `aTIv` 与 `xhTIv` 无需任何近似展开直接得出）。 -/
private lemma sin_alpha_lt_xH (p : Plan) : Real.sin p.α < p.s.x p.H := by
  have d := ideal_domains p.ideal
  have hα_pos : 0 < p.α := lt_of_lt_of_le (by unfold aTIv SR S; norm_num) d.2.2.1.1
  have hα_hi : p.α ≤ 0.03 := le_trans d.2.2.1.2 (by unfold aTIv SR S; norm_num)
  have hsin_le : Real.sin p.α ≤ p.α := Real.sin_le hα_pos.le
  have hH_mem : p.H ∈ Icc p.s.lo p.s.hi := d.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hxH_lo : 0.55 < p.s.x p.H := p.s.hx_lo p.H hH_mem
  linarith

/-- 拉回圆心严格后移：`s.r H * s.c H - r' * cos α < 0`。 -/
private lemma pull_center_shift_neg (p : Plan) :
    p.s.r p.H * p.s.c p.H - switchRadius (p.s.r p.H) (p.s.x p.H) p.α * Real.cos p.α < 0 := by
  have d := ideal_domains p.ideal
  have hH_mem : p.H ∈ Icc p.s.lo p.s.hi := d.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hα_pos : 0 < p.α := lt_of_lt_of_le (by unfold aTIv SR S; norm_num) d.2.2.1.1
  have hα_pi : p.α < π / 2 :=
    lt_of_le_of_lt d.2.2.1.2 (by unfold aTIv SR S; linarith [Real.pi_gt_three])
  have hsinα : 0 < Real.sin p.α := d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcosα : 0 < Real.cos p.α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα_pi⟩
  have hrH : 0 < p.s.r p.H := p.s.hr_pos p.H hH_mem
  have hxH : 0 < p.s.x p.H := p.s.x_pos hH_mem
  have hcH : 0 < p.s.c p.H := p.s.c_pos hH_mem
  have hlt : Real.sin p.α < p.s.x p.H := sin_alpha_lt_xH p
  have hrew : p.s.r p.H * p.s.c p.H - switchRadius (p.s.r p.H) (p.s.x p.H) p.α * Real.cos p.α =
      (p.s.r p.H / Real.sin p.α) * (p.s.c p.H * Real.sin p.α - p.s.x p.H * Real.cos p.α) := by
    unfold switchRadius
    field_simp [hsinα.ne']
  rw [hrew]
  have hcsq : p.s.c p.H ^ 2 = 1 - p.s.x p.H ^ 2 := p.s.c_sq hH_mem
  have hdiff : (p.s.c p.H * Real.sin p.α) ^ 2 - (p.s.x p.H * Real.cos p.α) ^ 2 =
      Real.sin p.α ^ 2 - p.s.x p.H ^ 2 := by
    calc
      (p.s.c p.H * Real.sin p.α) ^ 2 - (p.s.x p.H * Real.cos p.α) ^ 2
          = p.s.c p.H ^ 2 * Real.sin p.α ^ 2 - p.s.x p.H ^ 2 * Real.cos p.α ^ 2 := by ring
      _ = (1 - p.s.x p.H ^ 2) * Real.sin p.α ^ 2 - p.s.x p.H ^ 2 * (1 - Real.sin p.α ^ 2) := by
            rw [hcsq, show Real.cos p.α ^ 2 = 1 - Real.sin p.α ^ 2 by
              linarith [Real.sin_sq_add_cos_sq p.α]]
      _ = Real.sin p.α ^ 2 - p.s.x p.H ^ 2 := by ring
  have hneg : p.s.c p.H * Real.sin p.α - p.s.x p.H * Real.cos p.α < 0 := by
    nlinarith [mul_pos hxH hcosα, mul_pos hcH hsinα]
  exact mul_neg_of_pos_of_neg (div_pos hrH hsinα) hneg

/-- **`p.touch 0 (ground p.second)`**：无须任何 `Bounds`/`Data`，通过 `H` 处门拉回与
    `Lean20O.strip_circle_pow_gt_of_ne`、`rail_proj_strictMonoOn` 严格证明。 -/
theorem touch_zero_second (p : Plan) : p.touch 0 (ground p.second) := by
  have d := ideal_domains p.ideal
  have gw := ideal_glue_and_width_eq p.ideal
  have hk_pos : 0 < p.k := p.ideal.k.1
  have hH_mem : p.H ∈ Icc p.s.lo p.s.hi := d.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hG_mem : p.G ∈ Icc p.s.lo p.s.hi := d.2.2.2.2.2.2.2.2.2.2.2.1
  have hsinα : 0 < Real.sin p.α := d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  set r' := switchRadius (p.s.r p.H) (p.s.x p.H) p.α
  set O' := switchCenter (p.s.rail 1 p.H) r' p.H p.α
  have hr'_pos : 0 < r' := div_pos (mul_pos (p.s.hr_pos p.H hH_mem) (p.s.x_pos hH_mem)) hsinα
  have hkr : p.k * r' = p.R := pull_radius_mul_k p
  have hmapO : p.pt 1 O' = p.O := pull_center_map p
  have hdist_eq : ∀ q : P, dist p.O (p.pt 1 q) = p.k * dist O' q := fun q => by
    rw [← hmapO, Plan.pt, simIter_dist hk_pos.le 1, pow_one]
  -- 关键拉回空性：∀ σ²=1, g ∈ [H, G], r' ≤ dist (rail σ g) O' ∧ (dist = r' ↔ g = H)
  have hpull_at_H : ∀ σ : ℝ, σ ^ 2 = 1 → dist (p.s.rail σ p.H) O' = r' := fun σ hσ =>
    switch_circle_dist_eq_at_G p.s hσ hH_mem hsinα.ne' hr'_pos.le
  have hpull_gt : ∀ σ : ℝ, σ ^ 2 = 1 → ∀ g ∈ Ioc p.H p.G, r' < dist (p.s.rail σ g) O' := by
    intro σ hσ g hg
    have hg_mem : g ∈ Icc p.s.lo p.s.hi := ⟨hH_mem.1.trans hg.1.le, hg.2.trans hG_mem.2⟩
    have hp_strip : ‖p.s.rail σ p.H - p.s.O p.H‖ ^ 2 = p.s.r p.H ^ 2 := by
      rw [norm_sub_rev]; exact p.s.norm_sq_center_sub_rail
    have hp_sw : ‖p.s.rail σ p.H - O'‖ ^ 2 = r' ^ 2 := by
      rw [← dist_eq_norm, hpull_at_H σ hσ]
    have hrad := radical_axis_diff' (q := p.s.rail σ g) hp_strip hp_sw
    have hshift := switch_center_sub_strip_center p.s hH_mem hsinα.ne'
    have ht_neg : p.s.r p.H * p.s.c p.H - r' * Real.cos p.α < 0 := pull_center_shift_neg p
    have hproj_pos : 0 < ⟪p.s.rail σ g - p.s.rail σ p.H, eVec p.H⟫ := by
      have hmono := p.s.rail_proj_strictMonoOn hσ hH_mem hH_mem hg_mem hg.1
      rw [inner_sub_left]; linarith
    have hinner_pos : 0 < ⟪p.s.rail σ p.H - p.s.rail σ g, O' - p.s.O p.H⟫ := by
      rw [hshift, real_inner_smul_right,
        show p.s.rail σ p.H - p.s.rail σ g = -(p.s.rail σ g - p.s.rail σ p.H) by abel,
        inner_neg_left]
      nlinarith
    have hstrip_pos : 0 < ‖p.s.rail σ g - p.s.O p.H‖ ^ 2 - p.s.r p.H ^ 2 := by
      linarith [strip_circle_pow_gt_of_ne p.s hσ hg_mem hH_mem hg.1.ne']
    have hpow : r' ^ 2 < ‖p.s.rail σ g - O'‖ ^ 2 := by linarith
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (p.s.rail σ g - O')]
  -- 映射回第 0 层换向圆 (p.O, p.R)
  constructor
  · intro z hz
    obtain ⟨σ, hσ_cases, g, hg, rfl⟩ := (mem_ground_second_iff p).mp hz
    have hσ : σ ^ 2 = 1 := by rcases hσ_cases with rfl | rfl <;> norm_num
    change p.k ^ 0 * p.R ≤ dist (p.pt 0 p.O) (p.pt 1 (p.s.rail σ g))
    simp only [pow_zero, one_mul, Plan.pt, simIter_zero]
    rw [show dist p.O (simIter p.E p.k 1 (p.s.rail σ g)) = p.k * dist O' (p.s.rail σ g) from hdist_eq _, ← hkr]
    refine mul_le_mul_of_nonneg_left ?_ hk_pos.le
    rw [dist_comm]
    rcases eq_or_lt_of_le hg.1 with rfl | hlt
    · exact (hpull_at_H σ hσ).ge
    · exact (hpull_gt σ hσ g ⟨hlt, hg.2⟩).le
  · intro z hz heq
    obtain ⟨σ, hσ_cases, g, hg, rfl⟩ := (mem_ground_second_iff p).mp hz
    have hσ : σ ^ 2 = 1 := by rcases hσ_cases with rfl | rfl <;> norm_num
    change dist (p.pt 0 p.O) (p.pt 1 (p.s.rail σ g)) = p.k ^ 0 * p.R at heq
    simp only [pow_zero, one_mul, Plan.pt, simIter_zero] at heq
    rw [show dist p.O (simIter p.E p.k 1 (p.s.rail σ g)) = p.k * dist O' (p.s.rail σ g) from hdist_eq _, ← hkr] at heq
    have hdeq : dist (p.s.rail σ g) O' = r' := by
      rw [dist_comm]; exact mul_left_cancel₀ hk_pos.ne' heq
    have hgH : g = p.H := by
      rcases eq_or_lt_of_le hg.1 with h | hlt
      · exact h.symm
      · exfalso; linarith [hpull_gt σ hσ g ⟨hlt, hg.2⟩]
    subst hgH
    change p.pt 1 (p.s.rail σ p.H) ∈ p.pt 0 '' p.ends
    rcases hσ_cases with rfl | rfl
    · exact ⟨p.W, W_mem_ends p, by simp only [Plan.pt, simIter_zero]; exact gw.2.1.symm⟩
    · exact ⟨p.T, T_mem_ends p, by simp only [Plan.pt, simIter_zero]; exact gw.1.symm⟩

/-! ## 4. 任务 3：`p.clear 2 (ground p.second)`（仅依赖 `b : p.Bounds`） -/

/-- 初等下界：`0 ≤ t → t - t^3 / 6 ≤ sin t`。 -/
private lemma sin_ge_cubic' {t : ℝ} (ht : 0 ≤ t) : t - t ^ 3 / 6 ≤ Real.sin t := by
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

/-- 上轨点在法向 `n = vec2 1 4` 上的投影于 `[p.H, p.G]` 上单调递减。 -/
private lemma upper_rail_proj_antitone (p : Plan) :
    AntitoneOn (fun g => ⟪p.s.rail 1 g, vec2 1 4⟫) (Icc p.H p.G) := by
  have d := ideal_domains p.ideal
  have hH_lo : (-0.40 : ℝ) ≤ p.H := le_trans (by unfold hTIv SR S; norm_num) d.2.2.2.1.1
  have hG_hi : p.G ≤ (-0.283 : ℝ) := le_trans d.1.2 (by unfold gTIv GGZ RTIGHTZ SR S; norm_num)
  have hsub : Icc p.H p.G ⊆ Icc p.s.lo p.s.hi := fun g hg =>
    ⟨d.2.2.2.2.2.2.2.2.2.2.2.2.1.1.trans hg.1, hg.2.trans d.2.2.2.2.2.2.2.2.2.2.2.1.2⟩
  have hd : ∀ g ∈ Icc p.H p.G,
      HasDerivAt (fun t => ⟪p.s.rail 1 t, vec2 1 4⟫)
        (⟪p.s.speed 1 g • p.s.tangent 1 g, vec2 1 4⟫) g := fun g hg => by
    have h := (p.s.hasDerivAt_rail (by norm_num : (1 : ℝ) ^ 2 = 1) (hsub hg)).inner ℝ
      (hasDerivAt_const g (vec2 1 4))
    simpa only [inner_zero_right, zero_add] using h
  refine antitoneOn_of_deriv_nonpos (convex_Icc p.H p.G)
    (fun g hg => (hd g hg).continuousAt.continuousWithinAt)
    (fun g hg => (hd g (interior_subset hg)).differentiableAt.differentiableWithinAt) ?_
  intro g hg
  have hgm := interior_subset hg
  have hgs := hsub hgm
  rw [(hd g hgm).deriv]
  set θ := g + Real.arcsin (p.s.x g)
  have hinner_eq : ⟪p.s.speed 1 g • p.s.tangent 1 g, vec2 1 4⟫ =
      p.s.speed 1 g * (Real.sin θ - 4 * Real.cos θ) := by
    rw [real_inner_smul_left]
    congr 1
    simp only [StripData.tangent, railTangent, rot90, eVec, linVec2, vec2, e0, e1,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      Fin.isValue, ↓reduceIte, one_ne_zero, θ]
    norm_num
    ring
  rw [hinner_eq]
  have hspd : 0 < p.s.speed 1 g := p.s.speed_pos (by norm_num) hgs
  have hang_pos : 0 < Real.arcsin (p.s.x g) := Real.arcsin_pos.mpr (p.s.x_pos hgs)
  have hang_lt : Real.arcsin (p.s.x g) < π / 2 :=
    Real.arcsin_lt_pi_div_two.mpr (by linarith [p.s.hx_hi g hgs])
  have hθ_lo : -(π / 2) ≤ θ := by linarith [hH_lo, hgm.1, hang_pos, Real.pi_gt_three]
  have hθ_hi : θ ≤ π / 2 - 0.283 := by linarith [hgm.2, hG_hi, hang_lt]
  have hcos_ge : (0.27 : ℝ) ≤ Real.cos θ := by
    have hm : Real.cos (π / 2 - 0.283) ≤ Real.cos θ := by
      rcases le_or_gt 0 θ with h0 | hneg
      · exact Real.strictAntiOn_cos.antitoneOn
          ⟨h0, by linarith [hθ_hi]⟩ ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_pos]⟩ hθ_hi
      · have : Real.cos (π / 2 - 0.283) ≤ Real.cos (-θ) :=
          Real.strictAntiOn_cos.antitoneOn
            ⟨by linarith, by linarith [hθ_lo, Real.pi_pos]⟩
            ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_pos]⟩
            (by linarith [hH_lo, hgm.1, hang_pos, Real.pi_gt_three])
        simpa [Real.cos_neg] using this
    rw [Real.cos_pi_div_two_sub] at hm
    have hc := sin_ge_cubic' (show (0 : ℝ) ≤ 0.283 by norm_num)
    linarith
  have hsin_le : Real.sin θ ≤ 1 := Real.sin_le_one θ
  exact mul_nonpos_of_nonneg_of_nonpos hspd.le (by linarith)

/-- 下轨纵坐标在 `[p.H, p.G]` 上单调递增。 -/
private lemma lower_rail_y_mono (p : Plan) :
    MonotoneOn (fun g => p.s.rail (-1) g 1) (Icc p.H p.G) := by
  have d := ideal_domains p.ideal
  have hH_lo : (-0.40 : ℝ) ≤ p.H := le_trans (by unfold hTIv SR S; norm_num) d.2.2.2.1.1
  have hG_hi : p.G ≤ (-0.283 : ℝ) := le_trans d.1.2 (by unfold gTIv GGZ RTIGHTZ SR S; norm_num)
  have hsub : Icc p.H p.G ⊆ Icc p.s.lo p.s.hi := fun g hg =>
    ⟨d.2.2.2.2.2.2.2.2.2.2.2.2.1.1.trans hg.1, hg.2.trans d.2.2.2.2.2.2.2.2.2.2.2.1.2⟩
  -- 由 Lean18N.sin_bounds_11_nn 得 0.89 < sin 1.10，故 arcsin(x g) < 1.10
  have hsin_110 : (0.89 : ℝ) < Real.sin 1.10 := by
    have h := (DT.Lean18N.sin_bounds_11_nn (show (0 : ℝ) ≤ 1.10 by norm_num)).1
    have hval : (0.89 : ℝ) < DT.Lean18N.sinHi11' 1.10 := by
      simp only [DT.Lean18N.sinHi11']; norm_num
    linarith
  have hd : ∀ g ∈ Icc p.H p.G,
      HasDerivAt (fun t => p.s.rail (-1) t 1)
        (⟪p.s.speed (-1) g • p.s.tangent (-1) g, vec2 0 1⟫) g := fun g hg => by
    have hcomp := (p.s.hasDerivAt_rail (by norm_num : (-1 : ℝ) ^ 2 = 1) (hsub hg)).inner ℝ
      (hasDerivAt_const g (vec2 0 1))
    simp only [inner_zero_right, zero_add] at hcomp
    have hfun : (fun t => p.s.rail (-1) t 1) = (fun t => ⟪p.s.rail (-1) t, vec2 0 1⟫) := by
      funext t
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, vec2]
    rwa [hfun]
  refine monotoneOn_of_deriv_nonneg (convex_Icc p.H p.G)
    (fun g hg => (hd g hg).continuousAt.continuousWithinAt)
    (fun g hg => (hd g (interior_subset hg)).differentiableAt.differentiableWithinAt) ?_
  intro g hg
  have hgm := interior_subset hg
  have hgs := hsub hgm
  rw [(hd g hgm).deriv]
  set θ := g - Real.arcsin (p.s.x g)
  have hinner_eq : ⟪p.s.speed (-1) g • p.s.tangent (-1) g, vec2 0 1⟫ =
      p.s.speed (-1) g * Real.cos θ := by
    rw [real_inner_smul_left]
    congr 1
    simp only [StripData.tangent, railTangent, rot90, eVec, linVec2, vec2, e0, e1,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      Fin.isValue, ↓reduceIte, one_ne_zero, θ]
    norm_num
    ring
  rw [hinner_eq]
  have hspd : 0 < p.s.speed (-1) g := p.s.speed_pos (by norm_num) hgs
  have hang_pos : 0 < Real.arcsin (p.s.x g) := Real.arcsin_pos.mpr (p.s.x_pos hgs)
  have hang_lt : Real.arcsin (p.s.x g) < 1.10 := by
    by_contra hle; push Not at hle
    have hsm : Real.sin 1.10 ≤ Real.sin (Real.arcsin (p.s.x g)) :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
        ⟨by linarith [hang_pos, Real.pi_pos], Real.arcsin_le_pi_div_two _⟩ hle
    rw [Real.sin_arcsin (by linarith [p.s.hx_lo g hgs]) (by linarith [p.s.hx_hi g hgs])] at hsm
    linarith [p.s.hx_hi g hgs]
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hH_lo, hgm.1, hang_lt, Real.pi_gt_three],
      by linarith [hgm.2, hG_hi, hang_pos, Real.pi_gt_three]⟩
  exact mul_nonneg hspd.le hcos_pos.le

/-- **`p.clear 2 (ground p.second)`**：仅依赖 `b : p.Bounds`（与 `p.width`），
    严格证明第 2 换向圆对 `ground p.second` 严格空圆。 -/
theorem clear_two_second (p : Plan) (b : p.Bounds) : p.clear 2 (ground p.second) := by
  have hk_pos : 0 < p.k := p.ideal.k.1
  have hk_lo : (0.036 : ℝ) < p.k := p.width.1
  have hk_hi : p.k < 0.038 := p.width.2
  have hE0 := b.ex; have hE1 := b.ey
  have hO0 := b.ox; have hO1 := b.oy
  have hT0 := b.tx; have hT1 := b.ty
  have hR := b.rr
  simp only [E0Box, E1Box, OStar0Box, OStar1Box, T0Box, T1Box, rStarBox, QBox.mem] at hE0 hE1 hO0 hO1 hT0 hT1 hR
  norm_num at hE0 hE1 hO0 hO1 hT0 hT1 hR
  set O1 := p.pt 1 p.O
  have hO1_0 : O1 0 = p.E 0 + p.k * (p.O 0 - p.E 0) := by
    change simIter p.E p.k 1 p.O 0 = _
    rw [simIter_succ, simIter_zero]; simp [simStep, conjY]
  have hO1_1 : O1 1 = p.E 1 - p.k * (p.O 1 - p.E 1) := by
    change simIter p.E p.k 1 p.O 1 = _
    rw [simIter_succ, simIter_zero]; simp [simStep, conjY]; ring
  intro z hz
  obtain ⟨σ, hσ_cases, g, hg, rfl⟩ := (mem_ground_second_iff p).mp hz
  -- 拉回一层：k^2 * R < dist (pt 2 O) (pt 1 (rail σ g)) ⇔ k * R < dist O1 (rail σ g)
  have hdist_pull : dist (p.pt 2 p.O) (p.pt 1 (p.s.rail σ g)) =
      p.k * dist O1 (p.s.rail σ g) := by
    change dist (simIter p.E p.k (1 + 1) p.O) (simIter p.E p.k 1 (p.s.rail σ g)) =
      p.k * dist (simIter p.E p.k 1 p.O) (p.s.rail σ g)
    rw [simIter_add, simIter_dist hk_pos.le 1, pow_one]
  rw [hdist_pull, show p.k ^ 2 * p.R = p.k * (p.k * p.R) by ring]
  refine mul_lt_mul_of_pos_left ?_ hk_pos
  rcases hσ_cases with rfl | rfl
  · -- 上轨（σ = 1）：法向 n = vec2 1 4 投影分离
    have hproj_ge : ⟪p.T - O1, vec2 1 4⟫ ≤ ⟪p.s.rail 1 g - O1, vec2 1 4⟫ := by
      have hm := upper_rail_proj_antitone p hg ⟨hg.1.trans hg.2, le_rfl⟩ hg.2
      rw [inner_sub_left, inner_sub_left]
      exact sub_le_sub_right hm _
    have hT_proj : ⟪p.T - O1, vec2 1 4⟫ =
        (p.T 0 - O1 0) + 4 * (p.T 1 - O1 1) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, vec2]
    have hsep_num : (0.0945 : ℝ) < ⟪p.T - O1, vec2 1 4⟫ := by
      rw [hT_proj, hO1_0, hO1_1]
      have hrew : p.T 0 - (p.E 0 + p.k * (p.O 0 - p.E 0)) +
          4 * (p.T 1 - (p.E 1 - p.k * (p.O 1 - p.E 1))) =
          (p.T 0 - p.E 0) + 4 * (p.T 1 - p.E 1) +
          p.k * ((p.E 0 - p.O 0) - 4 * (p.E 1 - p.O 1)) := by ring
      rw [hrew]
      have hTE : (0.1063 : ℝ) < (p.T 0 - p.E 0) + 4 * (p.T 1 - p.E 1) := by linarith [hT0.1, hE0.2, hT1.1, hE1.2]
      have hc_lo : (-0.310 : ℝ) < (p.E 0 - p.O 0) - 4 * (p.E 1 - p.O 1) := by linarith [hE0.1, hO0.2, hE1.2, hO1.1]
      have hkc : 0.038 * (-0.310 : ℝ) < p.k * ((p.E 0 - p.O 0) - 4 * (p.E 1 - p.O 1)) := by nlinarith [hk_pos, hk_hi]
      linarith
    have hR1_ub : p.k * p.R < 0.0225 := by
      nlinarith [hR.1, hR.2, hk_pos, hk_hi]
    have hR1_nn : 0 ≤ p.k * p.R := by nlinarith [hR.1, hk_pos]
    have hcs : ⟪p.s.rail 1 g - O1, vec2 1 4⟫ ≤ ‖p.s.rail 1 g - O1‖ * ‖vec2 1 4‖ :=
      real_inner_le_norm _ _
    have hn_sq : ‖vec2 1 4‖ ^ 2 = 17 := by
      rw [norm2]; simp [vec2]; norm_num
    have hpos_lhs : 0 < ⟪p.s.rail 1 g - O1, vec2 1 4⟫ := by linarith
    have hsq_lt : (p.k * p.R) ^ 2 * 17 < (0.0945 : ℝ) ^ 2 := by nlinarith
    rw [dist_comm, dist_eq_norm]
    have hsq_norm : (p.k * p.R) ^ 2 * 17 < ‖p.s.rail 1 g - O1‖ ^ 2 * 17 := by
      have h1 : ⟪p.s.rail 1 g - O1, vec2 1 4⟫ ^ 2 ≤ ‖p.s.rail 1 g - O1‖ ^ 2 * ‖vec2 1 4‖ ^ 2 := by
        nlinarith [norm_nonneg (p.s.rail 1 g - O1), norm_nonneg (vec2 1 4)]
      rw [hn_sq] at h1
      nlinarith
    nlinarith [norm_nonneg (p.s.rail 1 g - O1)]
  · -- 下轨（σ = -1）：纵坐标严格分离
    have hy_le : p.s.rail (-1) g 1 ≤ p.bot 1 :=
      lower_rail_y_mono p hg ⟨hg.1.trans hg.2, le_rfl⟩ hg.2
    have hbot_lt_O : p.bot 1 < p.O 1 := by
      have d := ideal_domains p.ideal
      have hG_lo : (-0.284 : ℝ) ≤ p.G :=
        le_trans (by unfold gTIv GGZ RTIGHTZ SR S; norm_num) d.1.1
      have hG_hi : p.G ≤ (-0.283 : ℝ) :=
        le_trans d.1.2 (by unfold gTIv GGZ RTIGHTZ SR S; norm_num)
      have hB_lo : (0.712 : ℝ) ≤ p.B :=
        le_trans (by unfold bTIv BBZ RTIGHTZ SR S; norm_num) d.2.1.1
      have hB_hi : p.B ≤ (0.713 : ℝ) :=
        le_trans d.2.1.2 (by unfold bTIv BBZ RTIGHTZ SR S; norm_num)
      have hbot_eq : p.bot = p.O + p.R • unitVec (p.G - p.B) := by
        rw [← face_at_low p, Plan.face, DT.Lean15G.switchCircleChart_atAngle]
        rfl
      have h1 : p.bot 1 = p.O 1 + p.R * Real.sin (p.G - p.B) := by
        rw [hbot_eq]; simp [unitVec]
      have hsin_neg : Real.sin (p.G - p.B) < 0 := by
        have := Real.sin_pos_of_pos_of_lt_pi (x := p.B - p.G)
          (by linarith) (by linarith [Real.pi_gt_three])
        rw [show p.G - p.B = -(p.B - p.G) by ring, Real.sin_neg]
        linarith
      rw [h1]
      have hmul : p.R * Real.sin (p.G - p.B) < 0 := mul_neg_of_pos_of_neg p.rpos hsin_neg
      linarith
    have hgap : p.k * p.R < O1 1 - p.O 1 := by
      rw [hO1_1]
      have hEO : (0.215 : ℝ) < p.E 1 - p.O 1 := by linarith [hE1.1, hO1.2]
      have hprod_nn : 0 < p.k * (p.E 1 - p.O 1) := mul_pos hk_pos (by linarith)
      have hR1 : p.k * p.R < 0.0225 := by
        have h1 : p.k * p.R < 0.038 * p.R := mul_lt_mul_of_pos_right hk_hi p.rpos
        linarith [hR.2]
      linarith [hE1.1, hO1.2]
    have hcoord : O1 1 - p.s.rail (-1) g 1 ≤ dist O1 (p.s.rail (-1) g) := by
      have hle : |O1 1 - p.s.rail (-1) g 1| ≤ ‖O1 - p.s.rail (-1) g‖ := by
        simpa [PiLp.sub_apply] using PiLp.norm_apply_le (O1 - p.s.rail (-1) g) 1
      rw [dist_eq_norm]
      exact (le_abs_self _).trans hle
    linarith

/-- 直接从 `a : p.Data` 导出 `p.clear 2 (ground p.second)`。 -/
theorem clear_two_second_of_data (p : Plan) (a : p.Data) : p.clear 2 (ground p.second) :=
  clear_two_second p (p.bounds a)

#print axioms touch_one_second
#print axioms touch_zero_second
#print axioms clear_two_second
#print axioms clear_two_second_of_data

end
end DT.Lean21K
