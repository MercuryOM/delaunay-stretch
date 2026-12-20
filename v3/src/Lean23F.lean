import Mixed22

open Real Set Filter Topology DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
  DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open scoped RealInnerProductSpace Classical

namespace DT.Lean23F
noncomputable section

/-! ## 基础辅助引理：标签距离支配、圆弦距离、相似缩放与 `turn` 退化 -/

/-- 若两站点标签差绝对值不超过几何距离，则对任意阻挡集 `W` 均自动满足 `Agrees`。 -/
lemma agrees_of_abs_sub_le_dist {D : RealConfigJointData} {W : Set P} {x y : Site}
    (h : |y.2 - x.2| ≤ dist x.1 y.1) : Agrees D W x y :=
  fun _ _ _ hlt => (not_lt_of_ge h hlt).elim

/-- `agrees_of_abs_sub_le_dist` 的对称形式。 -/
lemma agrees_symm_of_abs_sub_le_dist {D : RealConfigJointData} {W : Set P} {x y : Site}
    (h : |y.2 - x.2| ≤ dist x.1 y.1) : Agrees D W y x :=
  agrees_of_abs_sub_le_dist (by rwa [abs_sub_comm, dist_comm])

/-- 单位圆上两角点的弦长平方公式。 -/
lemma dist_unitVec_sq (a c : ℝ) :
    dist (unitVec a) (unitVec c) ^ 2 = 4 * Real.sin ((a - c) / 2) ^ 2 := by
  rw [dist_eq_norm, norm2]
  simp only [PiLp.sub_apply, unitVec_zero, unitVec_one]
  have hcos : Real.cos a - Real.cos c = -2 * Real.sin ((a + c) / 2) * Real.sin ((a - c) / 2) :=
    Real.cos_sub_cos a c
  have hsin : Real.sin a - Real.sin c = 2 * Real.sin ((a - c) / 2) * Real.cos ((a + c) / 2) :=
    Real.sin_sub_sin a c
  rw [hcos, hsin]
  have hpyth := Real.sin_sq_add_cos_sq ((a + c) / 2)
  nlinarith

/-- 当 `0 ≤ a - c ≤ 2π` 时，单位圆上两角点的精确弦长。 -/
lemma dist_unitVec_eq {a c : ℝ} (h0 : 0 ≤ a - c) (h2pi : a - c ≤ 2 * Real.pi) :
    dist (unitVec a) (unitVec c) = 2 * Real.sin ((a - c) / 2) := by
  have hsq := dist_unitVec_sq a c
  have hsin_nn : 0 ≤ Real.sin ((a - c) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hd_nn : 0 ≤ dist (unitVec a) (unitVec c) := dist_nonneg
  nlinarith

/-- `switchArcPt O r θ` 上两角点的精确弦长（`0 < r` 且 `0 ≤ a - c ≤ 2π`）。 -/
lemma dist_switchArcPt_eq {O : P} {r a c : ℝ} (hr : 0 < r)
    (h0 : 0 ≤ a - c) (h2pi : a - c ≤ 2 * Real.pi) :
    dist (switchArcPt O r a) (switchArcPt O r c) = 2 * r * Real.sin ((a - c) / 2) := by
  unfold switchArcPt
  rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos hr, ← dist_eq_norm, dist_unitVec_eq h0 h2pi]
  ring

/-- `p.rep j` 按 `p.k ^ j` 精确缩放平面距离。 -/
lemma rep_dist (p : Plan) (j : ℕ) (x y : Site) :
    dist (p.rep j x).1 (p.rep j y).1 = p.k ^ j * dist x.1 y.1 :=
  simIter_dist p.pars.hk_pos.le j x.1 y.1

/-- `p.rep j` 按 `p.k ^ j` 精确缩放标签差绝对值。 -/
lemma rep_label_abs_sub (p : Plan) (j : ℕ) (x y : Site) :
    |(p.rep j y).2 - (p.rep j x).2| = p.k ^ j * |y.2 - x.2| := by
  change |labelIter p.L p.k j y.2 - labelIter p.L p.k j x.2| = p.k ^ j * |y.2 - x.2|
  unfold labelIter
  have heq : (p.L + p.k ^ j * (y.2 - p.L)) - (p.L + p.k ^ j * (x.2 - p.L)) =
      p.k ^ j * (y.2 - x.2) := by ring
  have hkj_nn : 0 ≤ p.k ^ j := pow_nonneg p.pars.hk_pos.le j
  rw [heq, abs_mul, abs_of_nonneg hkj_nn]

/-- `p.rep j` 保持标签距离支配不等式。 -/
lemma rep_abs_sub_le_dist (p : Plan) (j : ℕ) {x y : Site}
    (h : |y.2 - x.2| ≤ dist x.1 y.1) :
    |(p.rep j y).2 - (p.rep j x).2| ≤ dist (p.rep j x).1 (p.rep j y).1 := by
  rw [rep_label_abs_sub, rep_dist]
  exact mul_le_mul_of_nonneg_left h (pow_nonneg p.pars.hk_pos.le j)

/-- 若端点 `a` 为圆扇形顶点自身，则 `circleCrossTag` 不可能成立（因为 `turn a b a = 0`）。 -/
lemma not_circleCrossTag_apex_left (D : RealConfigJointData) (idx : RealConfigIdx) (q : P) :
    ¬ circleCrossTag D idx ((D.F idx).atAngle (D.apex idx)) q := by
  rintro ⟨t, _, _, h2⟩
  have hzero : turn ((D.F idx).atAngle (D.apex idx)) ((D.F idx).atAngle t)
      ((D.F idx).atAngle (D.apex idx)) = 0 := by
    simp [turn]
  rw [hzero, zero_mul] at h2
  exact lt_irrefl 0 h2

lemma not_circleCrossTag_apex_right (D : RealConfigJointData) (idx : RealConfigIdx) (q : P) :
    ¬ circleCrossTag D idx q ((D.F idx).atAngle (D.apex idx)) := by
  rintro ⟨t, _, _, h2⟩
  have hzero : turn ((D.F idx).atAngle (D.apex idx)) ((D.F idx).atAngle t)
      ((D.F idx).atAngle (D.apex idx)) = 0 := by
    simp [turn]
  rw [hzero, mul_zero] at h2
  exact lt_irrefl 0 h2

/-! ## 第一部分：中央圆内同弧 `Tiles p.built W p.central p.central` -/

lemma centralArcPt_eq_built_center (p : Plan) (u : ℝ) :
    centralArcPt p.X u = (p.built.F .center).atAngle (Real.pi / 2 - 2 * p.X * u) := rfl

lemma central_angle_mem (p : Plan) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Real.pi / 2 - 2 * p.X * u ∈ Icc (p.built.l .center) (p.built.r .center) := by
  have hX := p.pars.hX_pos
  change Real.pi / 2 - 2 * p.X * u ∈ Icc (Real.pi / 2 - 2 * p.X) (Real.pi / 2 + 2 * p.X)
  exact ⟨by nlinarith [hu.2], by nlinarith [hu.1]⟩

/-- 中央圆弧上不同参数的两点严格相异且满足 `circleArcTag p.built .center`。 -/
theorem circleArcTag_central (p : Plan) {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ Icc (0 : ℝ) 1) (hu₂ : u₂ ∈ Icc (0 : ℝ) 1) (hne : u₁ ≠ u₂) :
    centralArcPt p.X u₁ ≠ centralArcPt p.X u₂ ∧
    circleArcTag p.built .center (centralArcPt p.X u₁) (centralArcPt p.X u₂) := by
  have hpt_ne : centralArcPt p.X u₁ ≠ centralArcPt p.X u₂ :=
    fun heq => hne (centralArcPt_injOn p.pars.hX_pos p.pars.hX_width hu₁ hu₂ heq)
  have hang_ne : Real.pi / 2 - 2 * p.X * u₁ ≠ Real.pi / 2 - 2 * p.X * u₂ := by
    intro heq
    have hX : p.X ≠ 0 := p.pars.hX_pos.ne'
    have hmul : 2 * p.X * (u₁ - u₂) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h | h
    · exact hX (by linarith)
    · exact hne (sub_eq_zero.mp h)
  exact ⟨hpt_ne, Real.pi / 2 - 2 * p.X * u₁, Real.pi / 2 - 2 * p.X * u₂,
    central_angle_mem p hu₁, central_angle_mem p hu₂, hang_ne,
    centralArcPt_eq_built_center p u₁, centralArcPt_eq_built_center p u₂⟩

/-- 对任意 `p : Plan` 与任意阻挡集 `W`，中央圆弧自身满足 `Tiles p.built W p.central p.central`。 -/
theorem tiles_central_self (p : Plan) (W : Set P) :
    Tiles p.built W p.central p.central := by
  rintro x ⟨u₁, hu₁, rfl⟩ y ⟨u₂, hu₂, rfl⟩ s v _ hgap
  by_cases hEq : u₁ = u₂
  · subst hEq
    simp only [sub_self, abs_zero] at hgap
    exact (not_lt_of_ge dist_nonneg hgap).elim
  · obtain ⟨hne, htag⟩ := circleArcTag_central p hu₁ hu₂ hEq
    exact ⟨hne, Or.inl htag⟩

/-! ## 第二部分：各复制层换向圆内同弧 `Tiles p.built W (p.rep j '' p.turn) (p.rep j '' p.turn)` -/

lemma rep_turn_pt_mem_built_arc (p : Plan) (j : ℕ) {θ : ℝ} (hθ : θ ∈ Icc p.low p.high) :
    simIter p.E p.k j (switchArcPt p.O p.R θ) ∈
      (p.built.F (.right j)).atAngle '' Icc (p.built.l (.right j)) (p.built.r (.right j)) := by
  rw [realConfig_arc_Icc_right p.built j]
  refine ⟨switchArcPt p.O p.R θ, ⟨θ, hθ, ?_⟩, rfl⟩
  exact DT.Lean15G.switchCircleChart_atAngle p.O p.rpos θ

/-- 换向圆弧上不同参数的两点在任意第 `j` 次复制后仍严格相异且满足 `circleArcTag p.built (.right j)`。 -/
theorem circleArcTag_rep_turn (p : Plan) (j : ℕ) {θ₁ θ₂ : ℝ}
    (hθ₁ : θ₁ ∈ Icc p.low p.high) (hθ₂ : θ₂ ∈ Icc p.low p.high) (hne : θ₁ ≠ θ₂) :
    simIter p.E p.k j (switchArcPt p.O p.R θ₁) ≠ simIter p.E p.k j (switchArcPt p.O p.R θ₂) ∧
    circleArcTag p.built (.right j)
      (simIter p.E p.k j (switchArcPt p.O p.R θ₁))
      (simIter p.E p.k j (switchArcPt p.O p.R θ₂)) := by
  have hwidth : p.high - p.low < 2 * Real.pi := by
    linarith [p.corners.2.1, p.corners.2.2]
  have hbase_ne : switchArcPt p.O p.R θ₁ ≠ switchArcPt p.O p.R θ₂ :=
    fun heq => hne (switchArcPt_injOn p.rpos hwidth hθ₁ hθ₂ heq)
  have hpt_ne : simIter p.E p.k j (switchArcPt p.O p.R θ₁) ≠
      simIter p.E p.k j (switchArcPt p.O p.R θ₂) := by
    intro heq
    have hd : dist (simIter p.E p.k j (switchArcPt p.O p.R θ₁))
        (simIter p.E p.k j (switchArcPt p.O p.R θ₂)) = 0 := by rw [heq, dist_self]
    have hk_nn : 0 ≤ p.k := p.pars.hk_pos.le
    rw [simIter_dist hk_nn] at hd
    have hpow : 0 < p.k ^ j := pow_pos p.pars.hk_pos j
    have hd0 : dist (switchArcPt p.O p.R θ₁) (switchArcPt p.O p.R θ₂) = 0 :=
      (mul_eq_zero.mp hd).resolve_left hpow.ne'
    exact hbase_ne (dist_eq_zero.mp hd0)
  obtain ⟨a, ha, ha_eq⟩ := rep_turn_pt_mem_built_arc p j hθ₁
  obtain ⟨c, hc, hc_eq⟩ := rep_turn_pt_mem_built_arc p j hθ₂
  have hac : a ≠ c := fun h => hpt_ne (by rw [← ha_eq, ← hc_eq, h])
  exact ⟨hpt_ne, a, c, ha, hc, hac, ha_eq.symm, hc_eq.symm⟩

/-- 对任意 `p : Plan`、任意阻挡集 `W` 与任意 `j : ℕ`，第 `j` 层换向圆弧自身满足 `Tiles`。 -/
theorem tiles_rep_turn_self (p : Plan) (W : Set P) (j : ℕ) :
    Tiles p.built W (p.rep j '' p.turn) (p.rep j '' p.turn) := by
  rintro _ ⟨_, ⟨θ₁, hθ₁, rfl⟩, rfl⟩ _ ⟨_, ⟨θ₂, hθ₂, rfl⟩, rfl⟩ s v _ hgap
  by_cases hEq : θ₁ = θ₂
  · subst hEq
    simp only [sub_self, abs_zero] at hgap
    exact (not_lt_of_ge dist_nonneg hgap).elim
  · obtain ⟨hne, htag⟩ := circleArcTag_rep_turn p j hθ₁ hθ₂ hEq
    exact ⟨hne, Or.inr (Or.inr (Or.inl ⟨j, htag⟩))⟩

/-! ## 第三部分：中心 `Z` 顶点对 `p.central`（纯标签距离比较，且 `Z ∉ ground p.central`） -/

/-- `centralZ` 确实是 `p.built.F .center` 的扇形顶点。 -/
lemma centralZ_eq_built_apex (p : Plan) :
    centralZ = (p.built.F .center).atAngle (p.built.apex .center) := by
  change centralZ = unitVec (3 * Real.pi / 2)
  have h1 : 3 * Real.pi / 2 = Real.pi + Real.pi / 2 := by ring
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [centralZ, vec2, unitVec, h1, Real.cos_add, Real.sin_add,
      Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- `centralZ` 绝不在中央圆弧 `ground p.central` 上。 -/
theorem centralZ_not_mem_central_ground (p : Plan) :
    centralZ ∉ ground p.central := by
  rintro ⟨_, ⟨u, hu, rfl⟩, heq⟩
  dsimp only at heq
  exact ideal_centralArc_ne_centralZ p.pars.hX_pos p.pars.hX_width hu heq

/-- `centralZ` 到 `centralArcPt p.X u` 的精确弦长为 `2 cos(X u)`。 -/
theorem dist_centralZ_centralArcPt (p : Plan) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    dist centralZ (centralArcPt p.X u) = 2 * Real.cos (p.X * u) := by
  have hZ : centralZ = unitVec (-(Real.pi / 2)) := by
    apply PiLp.ext
    intro i
    fin_cases i <;>
      simp [centralZ, vec2, unitVec, Real.cos_neg, Real.sin_neg,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
  rw [hZ, centralArcPt, dist_comm]
  have h0 : 0 ≤ (Real.pi / 2 - 2 * p.X * u) - (-(Real.pi / 2)) := by
    linarith [p.pars.hX_width, mul_le_of_le_one_right p.pars.hX_pos.le hu.2]
  have h2pi : (Real.pi / 2 - 2 * p.X * u) - (-(Real.pi / 2)) ≤ 2 * Real.pi := by
    nlinarith [p.pars.hX_pos, hu.1, Real.pi_pos]
  rw [dist_unitVec_eq h0 h2pi]
  have hang : ((Real.pi / 2 - 2 * p.X * u) - (-(Real.pi / 2))) / 2 =
      Real.pi / 2 - p.X * u := by ring
  rw [hang, Real.sin_pi_div_two_sub]

/-- `t ↦ cos t - t` 在 `[0, π]` 上严格递减。 -/
private lemma strictAntiOn_cos_sub_id : StrictAntiOn (fun t : ℝ => Real.cos t - t) (Icc 0 Real.pi) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 Real.pi)
  · exact (Real.continuous_cos.sub continuous_id).continuousOn
  · intro t ht
    rw [interior_Icc] at ht
    have hd : HasDerivAt (fun x : ℝ => Real.cos x - x) (-Real.sin t - 1) t :=
      (Real.hasDerivAt_cos t).sub (hasDerivAt_id t)
    rw [hd.deriv]
    linarith [Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2]

/-- `centralZ` 顶点与 `p.central` 上任意点满足纯标签距离不等式 `|x.2 - 0| ≤ dist centralZ x.1`。 -/
theorem centralZ_central_label_le_dist (p : Plan) {x : Site} (hx : x ∈ p.central) :
    |x.2 - 0| ≤ dist centralZ x.1 := by
  obtain ⟨u, hu, rfl⟩ := hx
  rw [dist_centralZ_centralArcPt p hu]
  change |2 * p.X * u - 0| ≤ 2 * Real.cos (p.X * u)
  have hXu_nn : 0 ≤ p.X * u := mul_nonneg p.pars.hX_pos.le hu.1
  have hXu_le : p.X * u ≤ p.X := mul_le_of_le_one_right p.pars.hX_pos.le hu.2
  have hX_le_pi : p.X ≤ Real.pi := by linarith [p.pars.hX_ioo.2, Real.pi_gt_three]
  have hmono : Real.cos p.X - p.X ≤ Real.cos (p.X * u) - p.X * u :=
    strictAntiOn_cos_sub_id.antitoneOn ⟨hXu_nn, hXu_le.trans hX_le_pi⟩ ⟨p.pars.hX_pos.le, hX_le_pi⟩ hXu_le
  rw [p.pars.hcosX, sub_self] at hmono
  rw [sub_zero, abs_of_nonneg (by linarith)]
  linarith

/-- 等号 `|centralArcLabel p.X u - 0| = dist centralZ (centralArcPt p.X u)` 当且仅当 `u = 1`（端点 `centralC p.X`）。 -/
theorem centralZ_central_label_eq_dist_iff (p : Plan) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    |centralArcLabel p.X u - 0| = dist centralZ (centralArcPt p.X u) ↔ u = 1 := by
  rw [dist_centralZ_centralArcPt p hu]
  unfold centralArcLabel
  have hXu_nn : 0 ≤ p.X * u := mul_nonneg p.pars.hX_pos.le hu.1
  have hX_le_pi : p.X ≤ Real.pi := by linarith [p.pars.hX_ioo.2, Real.pi_gt_three]
  rw [sub_zero, abs_of_nonneg (by linarith)]
  constructor
  · intro heq
    by_contra hne
    have hlt : u < 1 := lt_of_le_of_ne hu.2 hne
    have hXu_lt : p.X * u < p.X := by nlinarith [p.pars.hX_pos]
    have hstrict := strictAntiOn_cos_sub_id
      ⟨hXu_nn, hXu_lt.le.trans hX_le_pi⟩ ⟨p.pars.hX_pos.le, hX_le_pi⟩ hXu_lt
    dsimp only at hstrict
    rw [p.pars.hcosX, sub_self] at hstrict
    linarith
  · rintro rfl
    rw [mul_one, mul_one, p.pars.hcosX]

/-- 对任意 `p : Plan` 与任意阻挡集 `W`，中心顶点 `{(centralZ, 0)}` 对 `p.central` 满足 `Tiles`。 -/
theorem tiles_centralZ_central (p : Plan) (W : Set P) :
    Tiles p.built W {(centralZ, 0)} p.central := by
  rintro x hx y hy
  rw [mem_singleton_iff] at hx
  subst hx
  exact agrees_of_abs_sub_le_dist (centralZ_central_label_le_dist p hy)

/-- 对称形式：`Tiles p.built W p.central {(centralZ, 0)}`。 -/
theorem tiles_central_centralZ (p : Plan) (W : Set P) :
    Tiles p.built W p.central {(centralZ, 0)} := by
  rintro x hx y hy
  rw [mem_singleton_iff] at hy
  subst hy
  exact agrees_symm_of_abs_sub_le_dist (centralZ_central_label_le_dist p hx)

/-! ## 第四部分：每个复制层 `p.rep j p.topSite` 对 `p.rep j '' p.turn`（纯标签距离比较） -/

/-- `p.topSite` 确实位于换向圆的扇形顶点处。 -/
lemma topSite_eq_built_apex (p : Plan) :
    p.topSite.1 = p.face.atAngle p.tip :=
  p.tip_eq.symm

/-- `p.rep j p.topSite` 确实位于第 `j` 层换向圆的扇形顶点处。 -/
lemma rep_topSite_eq_built_apex (p : Plan) (j : ℕ) :
    (p.rep j p.topSite).1 = (p.built.F (.right j)).atAngle (p.built.apex (.right j)) := by
  rw [realConfig_apex_right p.built j]
  change simIter p.E p.k j p.T = simIter p.E p.k j (p.face.atAngle p.tip)
  rw [p.tip_eq]

/-- `p.topSite.1` 绝不在换向圆弧 `ground p.turn` 上。 -/
theorem topSite_not_mem_turn_ground (p : Plan) :
    p.topSite.1 ∉ ground p.turn := by
  rintro ⟨_, ⟨θ, hθ, rfl⟩, heq⟩
  have h1 : switchArcPt p.O p.R θ = switchArcPt p.O p.R p.tip := by
    dsimp only at heq; rw [heq]; exact p.tip_eq.symm
  have hwidth : p.tip - p.low < 2 * Real.pi := by linarith [p.corners.2.2]
  have hθ_eq : θ = p.tip :=
    switchArcPt_injOn p.rpos hwidth
      ⟨hθ.1, hθ.2.trans p.corners.2.1.le⟩
      ⟨(p.corners.1.trans p.corners.2.1).le, le_rfl⟩ h1
  linarith [hθ.2, p.corners.2.1]

/-- `(p.rep j p.topSite).1` 绝不在第 `j` 层换向圆弧 `ground (p.rep j '' p.turn)` 上。 -/
theorem rep_topSite_not_mem_rep_turn_ground (p : Plan) (j : ℕ) :
    (p.rep j p.topSite).1 ∉ ground (p.rep j '' p.turn) := by
  rintro ⟨_, ⟨x, hx, rfl⟩, heq⟩
  have hd : dist (p.rep j x).1 (p.rep j p.topSite).1 = 0 := by rw [heq, dist_self]
  rw [rep_dist] at hd
  have hd0 : dist x.1 p.topSite.1 = 0 :=
    (mul_eq_zero.mp hd).resolve_left (pow_pos p.pars.hk_pos j).ne'
  exact topSite_not_mem_turn_ground p ⟨x, hx, dist_eq_zero.mp hd0⟩

/-- 精确角关系：`p.high = p.tip - 2 * p.α`。 -/
theorem plan_high_eq (p : Plan) : p.high = p.tip - 2 * p.α := by
  unfold Plan.high Plan.tip Plan.H Plan.α
  rw [p.pars.hH_eq]
  ring

/-- 门 `p.G` 处的精确标签差：`p.u p.G - p.v p.G = 2 * p.R * sin p.B`。 -/
theorem plan_gate_diff_G (p : Plan) :
    p.u p.G - p.v p.G = 2 * p.R * Real.sin p.B := by
  have hsub : Icc (-p.X) p.G ⊆ Icc p.s.lo p.s.hi :=
    fun g hg => ⟨p.pars.hlo.le.trans hg.1, hg.2.trans p.pars.hhi.le⟩
  have hsub_oo : Icc (-p.X) p.G ⊆ Ioo p.s.lo p.s.hi :=
    fun g hg => ⟨lt_of_lt_of_le p.pars.hlo hg.1, lt_of_le_of_lt hg.2 p.pars.hhi⟩
  have hinit : labelTop p.X (p.s.arcLen 1 (-p.X)) (-p.X) -
      labelBot (p.s.arcLen (-1) (-p.X)) (-p.X) = 2 * p.s.r (-p.X) * p.s.x (-p.X) := by
    have hx_ne : p.s.x (-p.X) ≠ 0 := (p.s.x_pos p.pars.hX_mem).ne'
    rw [p.pars.hr0]
    simp only [labelTop, labelBot, StripData.arcLen_self]
    field_simp [hx_ne]
    ring
  have hgate : p.u p.G - p.v p.G = 2 * p.s.r p.G * p.s.x p.G :=
    (p.s.gate_label_diff_identity_on_Icc (g₀ := -p.X) hsub ⟨le_rfl, p.pars.hXG⟩ hinit
      (fun g hg => p.s.hasDerivAt_arcLen p.pars.hX_mem (hsub_oo hg))
      (fun g hg => p.s.hasDerivAt_arcLen p.pars.hX_mem (hsub_oo hg))
      p.G ⟨p.pars.hXG, le_rfl⟩).1
  rw [hgate]
  have hsin_ne : Real.sin p.B ≠ 0 := p.pars.hsinB_pos.ne'
  change 2 * p.s.r p.G * p.s.x p.G = 2 * (p.s.r p.G * p.s.x p.G / Real.sin p.B) * Real.sin p.B
  field_simp [hsin_ne]

/-- `p.T` 到 `switchArcPt p.O p.R θ` 的精确弦长。 -/
theorem dist_top_switchArcPt (p : Plan) {θ : ℝ} (hθ : θ ∈ Icc p.low p.high) :
    dist p.T (switchArcPt p.O p.R θ) = 2 * p.R * Real.sin ((p.tip - θ) / 2) := by
  have hT : p.T = switchArcPt p.O p.R p.tip := p.tip_eq.symm
  rw [hT]
  exact dist_switchArcPt_eq p.rpos
    (by linarith [hθ.2, p.corners.2.1])
    (by linarith [hθ.1, p.corners.2.2])

/-- `t ↦ t - sin t` 在 `ℝ` 上严格递增。 -/
private lemma strictMono_id_sub_sin : StrictMono (fun t : ℝ => t - Real.sin t) := by
  have hmono : ∀ a b : ℝ, a < b → a - Real.sin a < b - Real.sin b := by
    intro a b hab
    have hdiff : HasDerivAt (fun x : ℝ => x - Real.sin x) (1 - Real.cos ((a + b) / 2)) ((a + b) / 2) :=
      (hasDerivAt_id _).sub (Real.hasDerivAt_sin _)
    have hnonneg : Monotone (fun x : ℝ => x - Real.sin x) :=
      monotone_of_deriv_nonneg (fun x => ((hasDerivAt_id x).sub (Real.hasDerivAt_sin x)).differentiableAt)
        (fun x => by
          have hd : HasDerivAt (fun y : ℝ => y - Real.sin y) (1 - Real.cos x) x :=
            (hasDerivAt_id x).sub (Real.hasDerivAt_sin x)
          rw [hd.deriv]
          linarith [Real.cos_le_one x])
    by_contra hnot
    have heq : a - Real.sin a = b - Real.sin b := le_antisymm (hnonneg hab.le) (le_of_not_gt hnot)
    have hconst : ∀ x ∈ Icc a b, x - Real.sin x = a - Real.sin a := fun x hx =>
      le_antisymm (by rw [heq]; exact hnonneg hx.2) (hnonneg hx.1)
    have hsin_eq : ∀ x ∈ Icc a b, Real.sin x = x - (a - Real.sin a) := fun x hx => by
      linarith [hconst x hx]
    have hderiv_zero : ∀ x ∈ Ioo a b, 1 - Real.cos x = 0 := by
      intro x hx
      have hd1 : HasDerivAt (fun y : ℝ => y - Real.sin y) (1 - Real.cos x) x :=
        (hasDerivAt_id x).sub (Real.hasDerivAt_sin x)
      have hd2 : HasDerivAt (fun y : ℝ => y - Real.sin y) 0 x := by
        refine (hasDerivAt_const x (a - Real.sin a)).congr_of_eventuallyEq ?_
        filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
        exact hconst y hy
      exact hd1.unique hd2
    have hcos_one : ∀ x ∈ Ioo a b, Real.cos x = 1 := fun x hx => by linarith [hderiv_zero x hx]
    have hsin_deriv : ∀ x ∈ Ioo a b, HasDerivAt Real.sin 1 x := fun x hx => by
      have := Real.hasDerivAt_sin x
      rwa [hcos_one x hx] at this
    have hcos_deriv : ∀ x ∈ Ioo a b, HasDerivAt Real.cos 0 x := by
      intro x hx
      have hd1 : HasDerivAt Real.cos (-Real.sin x) x := Real.hasDerivAt_cos x
      have hd2 : HasDerivAt Real.cos 0 x := by
        refine (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        exact hcos_one y hy
      exact hd2
    have hsin_zero : ∀ x ∈ Ioo a b, Real.sin x = 0 := by
      intro x hx
      have hd1 : HasDerivAt Real.cos (-Real.sin x) x := Real.hasDerivAt_cos x
      have hd2 : HasDerivAt Real.cos 0 x := hcos_deriv x hx
      linarith [hd1.unique hd2]
    let m := (a + b) / 2
    have hm : m ∈ Ioo a b := ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
    have hm_ne : HasDerivAt Real.sin 0 m := by
      refine (hasDerivAt_const m (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hm.1 hm.2] with y hy
      exact hsin_zero y hy
    have h01 : (0 : ℝ) = 1 := hm_ne.unique (hsin_deriv m hm)
    norm_num at h01
  exact hmono

/-- `t ↦ t + sin t` 在 `[0, π/2]` 上严格递增。 -/
private lemma strictMonoOn_id_add_sin :
    StrictMonoOn (fun t : ℝ => t + Real.sin t) (Icc 0 (Real.pi / 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
  · exact (continuous_id.add Real.continuous_sin).continuousOn
  · intro t ht
    rw [interior_Icc] at ht
    have hd : HasDerivAt (fun x : ℝ => x + Real.sin x) (1 + Real.cos t) t :=
      (hasDerivAt_id t).add (Real.hasDerivAt_sin t)
    rw [hd.deriv]
    linarith [Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩]

/-- `p.topSite` 对 `p.turn` 的标签差精确展开式（利用 `hswitch : α + sin α = B - sin B`）。 -/
lemma topSite_turn_label_diff_eq (p : Plan) (θ : ℝ) :
    p.u p.G - switchArcLabel (p.v p.G) p.R p.G p.B θ =
      2 * p.R * ((p.tip - θ) / 2 - (p.α + Real.sin p.α)) := by
  have hgate := plan_gate_diff_G p
  have hsw : p.α + Real.sin p.α = p.B - Real.sin p.B := p.pars.hswitch
  unfold switchArcLabel Plan.tip
  rw [hsw]
  calc p.u p.G - (p.v p.G + p.R * (θ - (p.G - p.B)))
      = (p.u p.G - p.v p.G) - p.R * (θ - (p.G - p.B)) := by ring
    _ = 2 * p.R * Real.sin p.B - p.R * (θ - (p.G - p.B)) := by rw [hgate]
    _ = 2 * p.R * ((p.G + p.B - θ) / 2 - (p.B - Real.sin p.B)) := by ring

/-- 未复制层 `p.topSite` 对 `p.turn` 上任意点满足纯标签距离不等式。 -/
theorem topSite_turn_label_le_dist (p : Plan) {x : Site} (hx : x ∈ p.turn) :
    |x.2 - p.topSite.2| ≤ dist p.topSite.1 x.1 := by
  obtain ⟨θ, hθ, rfl⟩ := hx
  change |switchArcLabel (p.v p.G) p.R p.G p.B θ - p.u p.G| ≤ dist p.T (switchArcPt p.O p.R θ)
  rw [abs_sub_comm, topSite_turn_label_diff_eq p θ, dist_top_switchArcPt p hθ]
  set φ : ℝ := (p.tip - θ) / 2
  have hφ_lo : p.α ≤ φ := by
    dsimp only [φ]
    linarith [hθ.2, plan_high_eq p]
  have hφ_hi : φ ≤ p.B := by
    dsimp only [φ]
    have hlow : p.low = p.G - p.B := rfl
    have htip : p.tip = p.G + p.B := rfl
    linarith [hθ.1]
  have hsw : p.α + Real.sin p.α = p.B - Real.sin p.B := p.pars.hswitch
  have h1 : p.α + Real.sin p.α ≤ φ + Real.sin φ :=
    strictMonoOn_id_add_sin.monotoneOn
      ⟨p.pars.hα_pos.le, (p.pars.hα_lt_B.trans p.pars.hB_lt_pi2).le⟩
      ⟨p.pars.hα_pos.le.trans hφ_lo, hφ_hi.trans p.pars.hB_lt_pi2.le⟩ hφ_lo
  have h2 : φ - Real.sin φ ≤ p.B - Real.sin p.B :=
    strictMono_id_sub_sin.monotone hφ_hi
  rw [← hsw] at h2
  have habs : |φ - (p.α + Real.sin p.α)| ≤ Real.sin φ :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_pos (mul_pos two_pos p.rpos)]
  exact mul_le_mul_of_nonneg_left habs (mul_pos two_pos p.rpos).le

/-- 等号 `|label diff| = dist` 在 `p.turn` 上当且仅当取到两端点 `θ = p.low` (`botSite`) 或 `θ = p.high` (`exitSite`)。 -/
theorem topSite_turn_label_eq_dist_iff (p : Plan) {θ : ℝ} (hθ : θ ∈ Icc p.low p.high) :
    |switchArcLabel (p.v p.G) p.R p.G p.B θ - p.u p.G| = dist p.T (switchArcPt p.O p.R θ) ↔
      θ = p.low ∨ θ = p.high := by
  rw [abs_sub_comm, topSite_turn_label_diff_eq p θ, dist_top_switchArcPt p hθ]
  rw [abs_mul, abs_of_pos (mul_pos two_pos p.rpos)]
  have hpos : (2 * p.R : ℝ) ≠ 0 := (mul_pos two_pos p.rpos).ne'
  have hcancel : 2 * p.R * |(p.tip - θ) / 2 - (p.α + Real.sin p.α)| =
      2 * p.R * Real.sin ((p.tip - θ) / 2) ↔
      |(p.tip - θ) / 2 - (p.α + Real.sin p.α)| = Real.sin ((p.tip - θ) / 2) :=
    mul_right_inj' hpos
  rw [hcancel]
  set φ : ℝ := (p.tip - θ) / 2
  have hlow : p.low = p.G - p.B := rfl
  have htip : p.tip = p.G + p.B := rfl
  have hsw : p.α + Real.sin p.α = p.B - Real.sin p.B := p.pars.hswitch
  have hφ_lo : p.α ≤ φ := by
    dsimp only [φ]
    linarith [hθ.2, plan_high_eq p]
  have hφ_hi : φ ≤ p.B := by
    dsimp only [φ]
    linarith [hθ.1]
  have hsin_nn : 0 ≤ Real.sin φ :=
    Real.sin_nonneg_of_nonneg_of_le_pi
      (p.pars.hα_pos.le.trans hφ_lo)
      (by linarith [hφ_hi, p.pars.hB_lt_pi2, Real.pi_pos])
  constructor
  · intro heq
    have hcases : φ - (p.α + Real.sin p.α) = Real.sin φ ∨
        -(φ - (p.α + Real.sin p.α)) = Real.sin φ := by
      rcases abs_cases (φ - (p.α + Real.sin p.α)) with ⟨h, _⟩ | ⟨h, _⟩
      · left; linarith
      · right; linarith
    rcases hcases with hpos_eq | hneg_eq
    · left
      have hB_eq : φ - Real.sin φ = p.B - Real.sin p.B := by linarith
      have hφ_eq : φ = p.B := strictMono_id_sub_sin.injective hB_eq
      dsimp only [φ] at hφ_eq
      linarith
    · right
      have hα_eq : φ + Real.sin φ = p.α + Real.sin p.α := by linarith
      have hφ_eq : φ = p.α :=
        strictMonoOn_id_add_sin.injOn
          ⟨p.pars.hα_pos.le.trans hφ_lo, hφ_hi.trans p.pars.hB_lt_pi2.le⟩
          ⟨p.pars.hα_pos.le, (p.pars.hα_lt_B.trans p.pars.hB_lt_pi2).le⟩ hα_eq
      dsimp only [φ] at hφ_eq
      linarith [plan_high_eq p]
  · rintro (rfl | rfl)
    · have hφ_eq : φ = p.B := by
        dsimp only [φ]; linarith
      rw [hφ_eq, hsw]
      have hval : p.B - (p.B - Real.sin p.B) = Real.sin p.B := by ring
      rw [hval, abs_of_pos p.pars.hsinB_pos]
    · have hφ_eq : φ = p.α := by
        dsimp only [φ]; linarith [plan_high_eq p]
      rw [hφ_eq]
      have hval : p.α - (p.α + Real.sin p.α) = -Real.sin p.α := by ring
      have hsinα_pos : 0 < Real.sin p.α := p.pars.hsinα_pos
      rw [hval, abs_neg, abs_of_pos hsinα_pos]

/-- 对任意复制层 `j : ℕ`，`p.rep j p.topSite` 对 `p.rep j '' p.turn` 满足纯标签距离不等式。 -/
theorem rep_topSite_turn_label_le_dist (p : Plan) (j : ℕ) {x : Site} (hx : x ∈ p.rep j '' p.turn) :
    |x.2 - (p.rep j p.topSite).2| ≤ dist (p.rep j p.topSite).1 x.1 := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact rep_abs_sub_le_dist p j (topSite_turn_label_le_dist p hy)

/-- 对任意 `p : Plan`、任意阻挡集 `W` 与任意 `j : ℕ`，`{p.rep j p.topSite}` 对 `p.rep j '' p.turn` 满足 `Tiles`。 -/
theorem tiles_rep_topSite_turn (p : Plan) (W : Set P) (j : ℕ) :
    Tiles p.built W {p.rep j p.topSite} (p.rep j '' p.turn) := by
  rintro x hx y hy
  rw [mem_singleton_iff] at hx
  subst hx
  exact agrees_of_abs_sub_le_dist (rep_topSite_turn_label_le_dist p j hy)

/-- 对称形式：`Tiles p.built W (p.rep j '' p.turn) {p.rep j p.topSite}`。 -/
theorem tiles_rep_turn_topSite (p : Plan) (W : Set P) (j : ℕ) :
    Tiles p.built W (p.rep j '' p.turn) {p.rep j p.topSite} := by
  rintro x hx y hy
  rw [mem_singleton_iff] at hy
  subst hy
  exact agrees_symm_of_abs_sub_le_dist (rep_topSite_turn_label_le_dist p j hx)

/-- 单点自身 `Tiles p.built W {p.rep j p.topSite} {p.rep j p.topSite}`。 -/
theorem tiles_rep_topSite_self (p : Plan) (W : Set P) (j : ℕ) :
    Tiles p.built W {p.rep j p.topSite} {p.rep j p.topSite} := by
  rintro x hx y hy
  rw [mem_singleton_iff] at hx hy
  subst hx; subst hy
  exact agrees_of_abs_sub_le_dist (by simp)

/-- 合并推论：第 `j` 层完整圆弧片 `p.rep j '' (p.turn ∪ {p.topSite})` 对自身满足 `Tiles`。 -/
theorem tiles_rep_turn_union_topSite_self (p : Plan) (W : Set P) (j : ℕ) :
    Tiles p.built W (p.rep j '' (p.turn ∪ {p.topSite})) (p.rep j '' (p.turn ∪ {p.topSite})) := by
  rw [image_union, image_singleton]
  rintro x (hx | hx) y (hy | hy)
  · exact tiles_rep_turn_self p W j x hx y hy
  · exact tiles_rep_turn_topSite p W j x hx y hy
  · exact tiles_rep_topSite_turn p W j x hx y hy
  · exact tiles_rep_topSite_self p W j x hx y hy

#print axioms tiles_central_self
#print axioms tiles_rep_turn_self
#print axioms centralZ_not_mem_central_ground
#print axioms centralZ_central_label_le_dist
#print axioms centralZ_central_label_eq_dist_iff
#print axioms tiles_centralZ_central
#print axioms tiles_central_centralZ
#print axioms topSite_not_mem_turn_ground
#print axioms rep_topSite_not_mem_rep_turn_ground
#print axioms plan_high_eq
#print axioms plan_gate_diff_G
#print axioms topSite_turn_label_le_dist
#print axioms topSite_turn_label_eq_dist_iff
#print axioms rep_topSite_turn_label_le_dist
#print axioms tiles_rep_topSite_turn
#print axioms tiles_rep_turn_topSite
#print axioms tiles_rep_turn_union_topSite_self
#print axioms not_circleCrossTag_apex_left
#print axioms not_circleCrossTag_apex_right

end
end DT.Lean23F
