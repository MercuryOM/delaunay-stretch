import Bounds20

/-!
# Lean21I：中央单位圆与第零、第一换向圆对 `ground p.outer` 的空圆与边界归类

命名空间：`DT.Lean21I`
依赖：`import Bounds20`

主要结果（全部在 `p : Plan` 上统一证明，零 `sorry`/`admit`/`native_decide`/新增公理）：
1. **通用射线二次距离与空圆引理**：
   - `ray_dist_sq_eq`、`ray_strict_of_ge_and_pos`、`ray_strict_all_of_gt_and_nonneg`、
     `ray_touch_of_eq_and_pos`、`ray_strict_all_of_y_gt`、`ray_strict_all_of_y_lt`。
2. **精确角点定位**：
   - `bot_eq_O_add_radius`、`T_eq_O_add_radius`、`W_eq_O_add_radius`；
   - `bot_mem_apexes0`、`T_mem_apexes0`、`W_mem_apexes0`、`pt1_bot_mem_apexes1`。
3. **中央单位圆 `(0, 1)` 对 `ground p.outer` 的严格空圆与边界归类**：
   - `central_empty_rz`、`central_empty_rc`（**无需 `b : p.Bounds`**）；
   - `central_clear_rb`、`central_clear_rt`、`central_clear_ru`（复用 `Lean20N`）；
   - `central_empty_outer`：`CircleEmptyWithBoundary 0 1 {centralZ, centralC p.X} (ground p.outer)`；
   - `central_empty_outer_core_boundary`：`CircleEmptyWithBoundary 0 1 (insert zCorner (cArc p.X '' Icc 0 1)) (ground p.outer)`；
   - `central_outer_dist_iff`：精确距离归类（取等号当且仅当 `z = centralZ ∨ z = centralC p.X`）。
4. **第零换向圆 `p.touch 0 (ground p.outer)`**：
   - `switch0_empty_rb`、`switch0_empty_rt`（**无需 `b : p.Bounds`**，复用 `Lean20O` 与精确角公式）；
   - `switch0_clear_rz`、`switch0_clear_rc`、`switch0_clear_ru`；
   - `switch0_empty_outer_exact`、`switch0_touch_outer`、`switch0_outer_dist_iff`。
5. **第一换向圆对 `ground p.outer` 的完整刻画**：
   - `not_switch1_clear_outer`：**无需 `b : p.Bounds`** 严格否证 `p.clear 1 (ground p.outer)`
     （反例 `p.pt 1 p.bot ∈ ground p.ru ⊆ ground p.outer` 恰好位于圆周 `dist (p.pt 1 p.O) (p.pt 1 p.bot) = p.k * p.R`）；
   - `switch1_empty_ru`（**无需 `b : p.Bounds`**）；
   - `switch1_clear_rz`、`switch1_clear_rc`、`switch1_clear_rb`、`switch1_clear_rt`；
   - `switch1_clear_outer_four`：`p.clear 1 (ground (Plan.rz ∪ p.rc ∪ p.rb ∪ p.rt))`；
   - `switch1_empty_outer_exact`、`switch1_touch_outer`、`switch1_outer_dist_iff`。
-/

open Real Set Filter Topology DT DT.Layer20 DT.Path19 DT.Lean20M DT.Anchored19 DT.Lean13E
open scoped RealInnerProductSpace Classical

namespace DT.Lean21I
noncomputable section

/-! ## 1. 通用射线距离与二次空圆引理 -/

lemma inner_eq_coords (u v : P) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  ring

lemma mem_ground_ray_iff {q : P} {hq θ w : ℝ} {σ : ℕ → ℝ} {z : P} :
    z ∈ ground (ray (q, hq) θ w σ) ↔ z = q ∨ ∃ l : ℕ, guardRayPt q θ w 1.18 l = z := by
  constructor
  · rintro ⟨⟨z', h'⟩, hm, rfl⟩
    simp only [ray, mem_insert_iff, mem_range, Prod.mk.injEq] at hm
    rcases hm with ⟨h1, _⟩ | ⟨l, hl⟩
    · exact Or.inl h1
    · exact Or.inr ⟨l, congrArg Prod.fst hl⟩
  · rintro (rfl | ⟨l, rfl⟩)
    · exact ⟨(z, hq), mem_insert _ _, rfl⟩
    · exact ⟨guard (q, hq) θ w σ l, mem_insert_of_mem _ ⟨l, rfl⟩, rfl⟩

lemma ray_step_pos {w : ℝ} (hw : 0 < w) (l : ℕ) : 0 < w * ((1.18 : ℝ) ^ l)⁻¹ :=
  mul_pos hw (inv_pos.mpr (pow_pos (by norm_num) l))

lemma ray_dist_sq_eq (q O : P) (θ w ρ : ℝ) (l : ℕ) :
    let t := w * (ρ ^ l)⁻¹
    ‖guardRayPt q θ w ρ l - O‖ ^ 2 =
      ‖q - O‖ ^ 2 + 2 * t * ⟪q - O, unitVec θ⟫ + t ^ 2 := by
  intro t
  have hrew : guardRayPt q θ w ρ l - O = (q - O) + t • unitVec θ := by
    unfold guardRayPt
    dsimp [t]
    abel
  rw [hrew, norm_add_sq_real, norm_smul, Real.norm_eq_abs, norm_unitVec, mul_one, sq_abs,
    real_inner_smul_right]
  ring

lemma ray_strict_of_ge_and_pos (q O : P) {r θ w : ℝ}
    (hw : 0 < w) (hr : 0 ≤ r) (hd : r ≤ dist O q)
    (hdir : 0 < ⟪q - O, unitVec θ⟫) (l : ℕ) :
    r < dist O (guardRayPt q θ w 1.18 l) := by
  set t := w * ((1.18 : ℝ) ^ l)⁻¹
  have ht : 0 < t := ray_step_pos hw l
  have hq : r ^ 2 ≤ ‖q - O‖ ^ 2 := by
    rw [dist_comm, dist_eq_norm] at hd
    nlinarith [norm_nonneg (q - O)]
  have hsq : r ^ 2 < ‖guardRayPt q θ w 1.18 l - O‖ ^ 2 := by
    rw [ray_dist_sq_eq q O θ w 1.18 l]
    change r ^ 2 < ‖q - O‖ ^ 2 + 2 * t * ⟪q - O, unitVec θ⟫ + t ^ 2
    nlinarith [mul_pos ht hdir, sq_pos_of_pos ht]
  rw [dist_comm, dist_eq_norm]
  nlinarith [norm_nonneg (guardRayPt q θ w 1.18 l - O)]

lemma ray_strict_all_of_gt_and_nonneg (q O : P) {r hq θ w : ℝ} {σ : ℕ → ℝ}
    (hw : 0 < w) (hr : 0 ≤ r) (hd : r < dist O q)
    (hdir : 0 ≤ ⟪q - O, unitVec θ⟫) {z : P}
    (hz : z ∈ ground (ray (q, hq) θ w σ)) :
    r < dist O z := by
  rcases mem_ground_ray_iff.mp hz with rfl | ⟨l, rfl⟩
  · exact hd
  · set t := w * ((1.18 : ℝ) ^ l)⁻¹
    have ht : 0 < t := ray_step_pos hw l
    have hq : r ^ 2 < ‖q - O‖ ^ 2 := by
      rw [dist_comm, dist_eq_norm] at hd
      nlinarith [norm_nonneg (q - O)]
    have hsq : r ^ 2 < ‖guardRayPt q θ w 1.18 l - O‖ ^ 2 := by
      rw [ray_dist_sq_eq q O θ w 1.18 l]
      change r ^ 2 < ‖q - O‖ ^ 2 + 2 * t * ⟪q - O, unitVec θ⟫ + t ^ 2
      nlinarith [mul_nonneg ht.le hdir, sq_pos_of_pos ht]
    rw [dist_comm, dist_eq_norm]
    nlinarith [norm_nonneg (guardRayPt q θ w 1.18 l - O)]

lemma ray_touch_of_eq_and_pos (q O : P) {r hq θ w : ℝ} {σ : ℕ → ℝ} {B : Set P}
    (hw : 0 < w) (hr : 0 ≤ r) (hd : dist O q = r)
    (hdir : 0 < ⟪q - O, unitVec θ⟫) (hmem : q ∈ B) :
    CircleEmptyWithBoundary O r B (ground (ray (q, hq) θ w σ)) := by
  constructor
  · intro z hz
    rcases mem_ground_ray_iff.mp hz with rfl | ⟨l, rfl⟩
    · exact hd.ge
    · exact (ray_strict_of_ge_and_pos q O hw hr hd.ge hdir l).le
  · intro z hz heq
    rcases mem_ground_ray_iff.mp hz with rfl | ⟨l, rfl⟩
    · exact hmem
    · exfalso
      linarith [ray_strict_of_ge_and_pos q O hw hr hd.ge hdir l]

lemma dist_gt_of_coord0 {O z : P} {r : ℝ} (h : r < |z 0 - O 0|) : r < dist O z := by
  rw [dist_comm, dist_eq_norm]
  have hsq : (z 0 - O 0) ^ 2 ≤ ‖z - O‖ ^ 2 := by
    rw [norm2]; simp only [PiLp.sub_apply]; nlinarith [sq_nonneg (z 1 - O 1)]
  have habs : |z 0 - O 0| ^ 2 = (z 0 - O 0) ^ 2 := sq_abs _
  nlinarith [norm_nonneg (z - O), abs_nonneg (z 0 - O 0)]

lemma dist_gt_of_coord1 {O z : P} {r : ℝ} (h : r < |z 1 - O 1|) : r < dist O z := by
  rw [dist_comm, dist_eq_norm]
  have hsq : (z 1 - O 1) ^ 2 ≤ ‖z - O‖ ^ 2 := by
    rw [norm2]; simp only [PiLp.sub_apply]; nlinarith [sq_nonneg (z 0 - O 0)]
  have habs : |z 1 - O 1| ^ 2 = (z 1 - O 1) ^ 2 := sq_abs _
  nlinarith [norm_nonneg (z - O), abs_nonneg (z 1 - O 1)]

lemma ray_strict_all_of_y_gt (q O : P) {r hq θ w : ℝ} {σ : ℕ → ℝ}
    (hw : 0 < w) (hsin : 0 ≤ Real.sin θ) (hy : r < q 1 - O 1)
    {z : P} (hz : z ∈ ground (ray (q, hq) θ w σ)) : r < dist O z := by
  have hyz : r < z 1 - O 1 := by
    rcases mem_ground_ray_iff.mp hz with rfl | ⟨l, rfl⟩
    · exact hy
    · have ht : 0 < w * ((1.18 : ℝ) ^ l)⁻¹ := ray_step_pos hw l
      have hcoord : guardRayPt q θ w 1.18 l 1 = q 1 + w * ((1.18 : ℝ) ^ l)⁻¹ * Real.sin θ := by
        simp [guardRayPt, unitVec]
      rw [hcoord]
      nlinarith [mul_nonneg ht.le hsin]
  exact dist_gt_of_coord1 (lt_of_lt_of_le hyz (le_abs_self _))

lemma ray_strict_all_of_y_lt (q O : P) {r hq θ w : ℝ} {σ : ℕ → ℝ}
    (hw : 0 < w) (hsin : Real.sin θ ≤ 0) (hy : r < O 1 - q 1)
    {z : P} (hz : z ∈ ground (ray (q, hq) θ w σ)) : r < dist O z := by
  have hyz : r < O 1 - z 1 := by
    rcases mem_ground_ray_iff.mp hz with rfl | ⟨l, rfl⟩
    · exact hy
    · have ht : 0 < w * ((1.18 : ℝ) ^ l)⁻¹ := ray_step_pos hw l
      have hcoord : guardRayPt q θ w 1.18 l 1 = q 1 + w * ((1.18 : ℝ) ^ l)⁻¹ * Real.sin θ := by
        simp [guardRayPt, unitVec]
      rw [hcoord]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos ht.le hsin]
  refine dist_gt_of_coord1 ?_
  rw [abs_sub_comm]
  exact lt_of_lt_of_le hyz (le_abs_self _)

lemma circleEmptyWithBoundary_subset_left {O : P} {r : ℝ} {B S₁ S₂ : Set P}
    (h1 : CircleEmptyWithBoundary O r B S₁) (h2 : ∀ z ∈ S₂, r < dist O z) :
    CircleEmptyWithBoundary O r B (S₁ ∪ S₂) :=
  circleEmptyWithBoundary_union h1 (circleEmptyWithBoundary_of_strict h2)

lemma circleEmptyWithBoundary_of_strict_iff {O : P} {r : ℝ} {B S : Set P}
    (h : CircleEmptyWithBoundary O r B S) (hb : ∀ z ∈ B, z ∈ S → dist O z = r) :
    ∀ z ∈ S, r ≤ dist O z ∧ (dist O z = r ↔ z ∈ B) :=
  fun z hz => ⟨h.1 z hz, ⟨h.2 z hz, fun hB => hb z hB hz⟩⟩

lemma ground_union (A B : Part) : ground (A ∪ B) = ground A ∪ ground B :=
  Set.image_union Prod.fst A B

/-! ## 2. 精确三角界（复用 `DT.Lean18N`）与角点、坐标包围 -/

lemma cos_021_bounds : (0.97 : ℝ) < Real.cos 0.21 ∧ Real.cos 0.21 < 0.99 := by
  have h := DT.Lean18N.cos_bounds_12 (0.21 : ℝ)
  unfold DT.Lean18N.cosHi12' DT.Lean18N.cosLo10' at h
  norm_num at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

lemma sin_021_bounds : (0.20 : ℝ) < Real.sin 0.21 ∧ Real.sin 0.21 < 0.22 := by
  have h := DT.Lean18N.sin_bounds_11_nn (t := (0.21 : ℝ)) (by norm_num)
  unfold DT.Lean18N.sinHi11' DT.Lean18N.sinLo11' at h
  norm_num at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

lemma cos_0688_bounds : (0.76 : ℝ) < Real.cos 0.688 ∧ Real.cos 0.688 < 0.78 := by
  have h := DT.Lean18N.cos_bounds_12 (0.688 : ℝ)
  unfold DT.Lean18N.cosHi12' DT.Lean18N.cosLo10' at h
  norm_num at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

lemma sin_0688_bounds : (0.62 : ℝ) < Real.sin 0.688 ∧ Real.sin 0.688 < 0.65 := by
  have h := DT.Lean18N.sin_bounds_11_nn (t := (0.688 : ℝ)) (by norm_num)
  unfold DT.Lean18N.sinHi11' DT.Lean18N.sinLo11' at h
  norm_num at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

lemma cos_0938_bounds : (0.58 : ℝ) < Real.cos 0.938 ∧ Real.cos 0.938 < 0.60 := by
  have h := DT.Lean18N.cos_bounds_12 (0.938 : ℝ)
  unfold DT.Lean18N.cosHi12' DT.Lean18N.cosLo10' at h
  norm_num at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

lemma sin_0938_bounds : (0.80 : ℝ) < Real.sin 0.938 ∧ Real.sin 0.938 < 0.82 := by
  have h := DT.Lean18N.sin_bounds_11_nn (t := (0.938 : ℝ)) (by norm_num)
  unfold DT.Lean18N.sinHi11' DT.Lean18N.sinLo11' at h
  norm_num at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

lemma cos_neg_0938_bounds : (0.58 : ℝ) < Real.cos (-0.938) ∧ Real.cos (-0.938) < 0.60 := by
  rw [Real.cos_neg]; exact cos_0938_bounds

lemma sin_neg_0938_bounds : (-0.82 : ℝ) < Real.sin (-0.938) ∧ Real.sin (-0.938) < -0.80 := by
  rw [Real.sin_neg]
  have h := sin_0938_bounds
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

section PlanLemmas
variable (p : Plan)

lemma T_eq_O_add_radius : p.T = p.face.atAngle p.tip := by
  rw [Plan.face, DT.Lean15G.switchCircleChart_atAngle]
  unfold switchArcPt Plan.O Plan.R Plan.tip Plan.T swO swR switchCenter
  abel

lemma bot_eq_O_add_radius : p.bot = p.face.atAngle p.low := by
  rw [Plan.face, DT.Lean15G.switchCircleChart_atAngle]
  unfold switchArcPt Plan.O Plan.R Plan.low Plan.bot swO swR
  have hG := p.pars.hG_mem
  have hsinB : Real.sin p.B ≠ 0 := p.pars.hsinB_pos.ne'
  have hξG : p.s.x p.G ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [p.s.hx_lo p.G hG], by linarith [p.s.hx_hi p.G hG]⟩
  rw [p.s.rail_bot_eq_stripBot, p.s.rail_top_eq_stripTop]
  exact (switch_entry_B_eq (r := p.s.r) (O := p.s.O) (G := p.G) hsinB hξG).symm

lemma W_eq_O_add_radius : p.W = p.face.atAngle p.high := by
  rw [Plan.face, DT.Lean15G.switchCircleChart_atAngle]
  unfold switchArcPt Plan.O Plan.R Plan.high Plan.W Plan.H Plan.α swW swO swR switchExit
  rfl

lemma bot_mem_apexes0 : p.bot ∈ p.apexes 0 := by
  refine ⟨p.bot, ?_, by simp [Plan.pt, simIter]⟩
  rw [Plan.ends, arcCorners, bot_eq_O_add_radius]
  exact mem_insert _ _

lemma W_mem_apexes0 : p.W ∈ p.apexes 0 := by
  refine ⟨p.W, ?_, by simp [Plan.pt, simIter]⟩
  rw [Plan.ends, arcCorners, W_eq_O_add_radius]
  exact mem_insert_of_mem _ (mem_insert _ _)

lemma T_mem_apexes0 : p.T ∈ p.apexes 0 := by
  refine ⟨p.T, ?_, by simp [Plan.pt, simIter]⟩
  rw [Plan.ends, arcCorners, T_eq_O_add_radius]
  exact mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))

lemma pt1_bot_mem_apexes1 : p.pt 1 p.bot ∈ p.apexes 1 := by
  refine ⟨p.bot, ?_, rfl⟩
  rw [Plan.ends, arcCorners, bot_eq_O_add_radius]
  exact mem_insert _ _

lemma dist_O_bot_eq : dist p.O p.bot = p.R := by
  have h := (DT.Lean20O.ideal_switch0_empty_top_bot p.ideal).2.2.2
  rw [dist_comm]
  exact h

lemma dist_O_T_eq : dist p.O p.T = p.R := by
  have h := (DT.Lean20O.ideal_switch0_empty_top_bot p.ideal).2.2.1
  rw [dist_comm]
  exact h

lemma dist_O1_pt1_bot_eq : dist (p.pt 1 p.O) (p.pt 1 p.bot) = p.k * p.R := by
  have h := simIter_dist (E := p.E) (k := p.k) p.pars.hk_pos.le 1 p.O p.bot
  rw [pow_one, dist_O_bot_eq] at h
  exact h

lemma centralC_bounds :
    (0.994 : ℝ) < centralC p.X 0 ∧ centralC p.X 0 < 0.997 ∧
    (0.091 : ℝ) < centralC p.X 1 ∧ centralC p.X 1 < 0.094 := by
  have hX := p.pars.hX_bounds
  have hcosX := p.pars.hcosX
  have h0 : centralC p.X 0 = Real.sin (2 * p.X) := by
    change Real.cos (Real.pi / 2 - 2 * p.X) = Real.sin (2 * p.X)
    exact Real.cos_pi_div_two_sub _
  have h1 : centralC p.X 1 = Real.cos (2 * p.X) := by
    change Real.sin (Real.pi / 2 - 2 * p.X) = Real.cos (2 * p.X)
    exact Real.sin_pi_div_two_sub _
  have h1_eq : Real.cos (2 * p.X) = 2 * p.X ^ 2 - 1 := by
    rw [Real.cos_two_mul, hcosX]
  have h1_lo : (0.091 : ℝ) < centralC p.X 1 := by
    rw [h1, h1_eq]; nlinarith [hX.1, hX.2]
  have h1_hi : centralC p.X 1 < 0.094 := by
    rw [h1, h1_eq]; nlinarith [hX.1, hX.2]
  have hsin_pos : 0 < Real.sin (2 * p.X) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hX.1]) (by linarith [hX.2, Real.pi_gt_three])
  have hsq : Real.sin (2 * p.X) ^ 2 = 1 - Real.cos (2 * p.X) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (2 * p.X)]
  rw [h0]
  refine ⟨?_, ?_, h1_lo, h1_hi⟩
  · rw [h1] at h1_hi h1_lo; nlinarith [hsq, hsin_pos, h1_lo, h1_hi]
  · rw [h1] at h1_hi h1_lo; nlinarith [hsq, hsin_pos, h1_lo, h1_hi]

lemma G_sub_B_bounds : (-0.9962 : ℝ) ≤ p.G - p.B ∧ p.G - p.B ≤ (-0.9961 : ℝ) := by
  have d := DT.Lean20D.ideal_domains p.ideal
  have hG : (-283907638 : ℝ) / 10 ^ 9 ≤ p.G ∧ p.G ≤ (-283907612 : ℝ) / 10 ^ 9 := by
    have h := d.1
    unfold DT.Anchored19.Iv.mem DT.Anchored19.gTIv DT.Anchored19.GGZ
      DT.Anchored19.RTIGHTZ DT.Anchored19.SR DT.Anchored19.S at h
    norm_num at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hB : (712253153 : ℝ) / 10 ^ 9 ≤ p.B ∧ p.B ≤ (712253179 : ℝ) / 10 ^ 9 := by
    have h := d.2.1
    unfold DT.Anchored19.Iv.mem DT.Anchored19.bTIv DT.Anchored19.BBZ
      DT.Anchored19.RTIGHTZ DT.Anchored19.SR DT.Anchored19.S at h
    norm_num at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact ⟨by linarith [hG.1, hB.2], by linarith [hG.2, hB.1]⟩

lemma cos_sin_G_sub_B_bounds :
    (0.543 : ℝ) < Real.cos (p.G - p.B) ∧ Real.cos (p.G - p.B) < 0.544 ∧
    (-0.840 : ℝ) < Real.sin (p.G - p.B) ∧ Real.sin (p.G - p.B) < -0.839 := by
  have hGB := G_sub_B_bounds p
  have hcos_lo : (0.543 : ℝ) < Real.cos (p.G - p.B) := by
    have hmono : Real.cos (-0.9962) ≤ Real.cos (p.G - p.B) := by
      rw [Real.cos_neg, ← Real.cos_neg (p.G - p.B)]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [hGB.2], by linarith [hGB.1, Real.pi_gt_three]⟩
        ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
        (by linarith [hGB.1])
    have hb := DT.Lean18N.cos_bounds_12 (-0.9962 : ℝ)
    unfold DT.Lean18N.cosHi12' DT.Lean18N.cosLo10' at hb
    norm_num at hb
    rw [Real.cos_neg] at hmono
    linarith [hb.1, hmono]
  have hcos_hi : Real.cos (p.G - p.B) < 0.544 := by
    have hmono : Real.cos (p.G - p.B) ≤ Real.cos (-0.9961) := by
      rw [Real.cos_neg, ← Real.cos_neg (p.G - p.B)]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
        ⟨by linarith [hGB.2], by linarith [hGB.1, Real.pi_gt_three]⟩
        (by linarith [hGB.2])
    have hb := DT.Lean18N.cos_bounds_12 (-0.9961 : ℝ)
    unfold DT.Lean18N.cosHi12' DT.Lean18N.cosLo10' at hb
    norm_num at hb
    rw [Real.cos_neg] at hmono
    linarith [hb.2, hmono]
  have hsin_lo : (-0.840 : ℝ) < Real.sin (p.G - p.B) := by
    have hmono : Real.sin (-0.9962) ≤ Real.sin (p.G - p.B) :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
        ⟨by linarith [hGB.1, Real.pi_gt_three], by linarith [hGB.2, Real.pi_gt_three]⟩
        hGB.1
    have hb := DT.Lean18N.sin_bounds_11_np (t := (-0.9962 : ℝ)) (by norm_num)
    unfold DT.Lean18N.sinHi11' DT.Lean18N.sinLo11' at hb
    norm_num at hb
    rw [Real.sin_neg] at hmono
    linarith [hb.1, hmono]
  have hsin_hi : Real.sin (p.G - p.B) < -0.839 := by
    have hmono : Real.sin (p.G - p.B) ≤ Real.sin (-0.9961) :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [hGB.1, Real.pi_gt_three], by linarith [hGB.2, Real.pi_gt_three]⟩
        ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
        hGB.2
    have hb := DT.Lean18N.sin_bounds_11_np (t := (-0.9961 : ℝ)) (by norm_num)
    unfold DT.Lean18N.sinHi11' DT.Lean18N.sinLo11' at hb
    norm_num at hb
    rw [Real.sin_neg] at hmono
    linarith [hb.2, hmono]
  exact ⟨hcos_lo, hcos_hi, hsin_lo, hsin_hi⟩

lemma bounds_coords (b : p.Bounds) :
    (1.04694 : ℝ) < p.T 0 ∧ p.T 0 < 1.04695 ∧
    (-0.07585 : ℝ) < p.T 1 ∧ p.T 1 < -0.07584 ∧
    (1.06117 : ℝ) < p.E 0 ∧ p.E 0 < 1.06118 ∧
    (-0.10600 : ℝ) < p.E 1 ∧ p.E 1 < -0.10598 ∧
    (0.59134 : ℝ) < p.R ∧ p.R < 0.59135 ∧
    (0.50901 : ℝ) < p.O 0 ∧ p.O 0 < 0.50903 ∧
    (-0.32147 : ℝ) < p.O 1 ∧ p.O 1 < -0.32146 := by
  have tx := b.tx; have ty := b.ty; have ex := b.ex; have ey := b.ey
  have rr := b.rr; have ox := b.ox; have oy := b.oy
  simp only [DT.Lean20D.QBox.mem, DT.Lean20D.T0Box, DT.Lean20D.T1Box, DT.Lean20D.E0Box,
    DT.Lean20D.E1Box, DT.Lean20D.rStarBox, DT.Lean20D.OStar0Box, DT.Lean20D.OStar1Box]
    at tx ty ex ey rr ox oy
  norm_num at tx ty ex ey rr ox oy
  exact ⟨by linarith, by linarith, by linarith, by linarith,
         by linarith, by linarith, by linarith, by linarith,
         by linarith, by linarith, by linarith, by linarith,
         by linarith, by linarith⟩

lemma bot_bounds (b : p.Bounds) :
    (0.830 : ℝ) < p.bot 0 ∧ p.bot 0 < 0.831 ∧
    (-0.819 : ℝ) < p.bot 1 ∧ p.bot 1 < -0.817 := by
  have bc := bounds_coords p b
  have hcs := cos_sin_G_sub_B_bounds p
  have hb := bot_eq_O_add_radius p
  rw [Plan.face, DT.Lean15G.switchCircleChart_atAngle] at hb
  have h0 : p.bot 0 = p.O 0 + p.R * Real.cos (p.G - p.B) := by
    have := congrArg (fun z : P => z 0) hb
    simpa [switchArcPt, Plan.low, unitVec] using this
  have h1 : p.bot 1 = p.O 1 + p.R * Real.sin (p.G - p.B) := by
    have := congrArg (fun z : P => z 1) hb
    simpa [switchArcPt, Plan.low, unitVec] using this
  rw [h0, h1]
  have hr_lo := bc.2.2.2.2.2.2.2.2.1
  have hr_hi := bc.2.2.2.2.2.2.2.2.2.1
  have ho0_lo := bc.2.2.2.2.2.2.2.2.2.2.1
  have ho0_hi := bc.2.2.2.2.2.2.2.2.2.2.2.1
  have ho1_lo := bc.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ho1_hi := bc.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : 0.59134 * 0.543 < p.R * Real.cos (p.G - p.B) := by nlinarith [hr_lo, hcs.1]
    linarith
  · have : p.R * Real.cos (p.G - p.B) < 0.59135 * 0.544 := by nlinarith [hr_lo, hr_hi, hcs.1, hcs.2.1]
    linarith
  · have : 0.59135 * (-0.840) < p.R * Real.sin (p.G - p.B) := by nlinarith [hr_lo, hr_hi, hcs.2.2.1, hcs.2.2.2]
    linarith
  · have : p.R * Real.sin (p.G - p.B) < 0.59134 * (-0.839) := by nlinarith [hr_lo, hcs.2.2.2]
    linarith

lemma pt1_coords (z : P) :
    p.pt 1 z 0 = p.E 0 + p.k * (z 0 - p.E 0) ∧
    p.pt 1 z 1 = p.E 1 - p.k * (z 1 - p.E 1) := by
  constructor
  · change (p.E + p.k • conjY (z - p.E)) 0 = _
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, conjY_apply_zero, PiLp.sub_apply]
  · change (p.E + p.k • conjY (z - p.E)) 1 = _
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, conjY_apply_one, PiLp.sub_apply]
    ring

lemma U_bounds (b : p.Bounds) :
    (1.052 : ℝ) < p.pt 1 p.bot 0 ∧ p.pt 1 p.bot 0 < 1.054 ∧
    (-0.081 : ℝ) < p.pt 1 p.bot 1 ∧ p.pt 1 p.bot 1 < -0.078 := by
  have bc := bounds_coords p b
  have bb := bot_bounds p b
  have wk := p.width
  have hc := pt1_coords p p.bot
  rw [hc.1, hc.2]
  have hdx_lo : (-0.232 : ℝ) < p.bot 0 - p.E 0 := by linarith [bb.1, bc.2.2.2.2.2.1]
  have hdx_hi : p.bot 0 - p.E 0 < -0.230 := by linarith [bb.2.1, bc.2.2.2.2.1]
  have hdy_lo : (-0.714 : ℝ) < p.bot 1 - p.E 1 := by linarith [bb.2.2.1, bc.2.2.2.2.2.2.2.1]
  have hdy_hi : p.bot 1 - p.E 1 < -0.711 := by linarith [bb.2.2.2, bc.2.2.2.2.2.2.1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [wk.1, wk.2,
    bc.2.2.2.2.1, bc.2.2.2.2.2.1, bc.2.2.2.2.2.2.1, bc.2.2.2.2.2.2.2.1,
    hdx_lo, hdx_hi, hdy_lo, hdy_hi]

lemma O1_bounds (b : p.Bounds) :
    (1.040 : ℝ) < p.pt 1 p.O 0 ∧ p.pt 1 p.O 0 < 1.042 ∧
    (-0.099 : ℝ) < p.pt 1 p.O 1 ∧ p.pt 1 p.O 1 < -0.097 := by
  have bc := bounds_coords p b
  have wk := p.width
  have hc := pt1_coords p p.O
  rw [hc.1, hc.2]
  have hdx_lo : (-0.553 : ℝ) < p.O 0 - p.E 0 := by linarith [bc.2.2.2.2.2.2.2.2.2.2.1, bc.2.2.2.2.2.1]
  have hdx_hi : p.O 0 - p.E 0 < -0.552 := by linarith [bc.2.2.2.2.2.2.2.2.2.2.2.1, bc.2.2.2.2.1]
  have hdy_lo : (-0.216 : ℝ) < p.O 1 - p.E 1 := by linarith [bc.2.2.2.2.2.2.2.2.2.2.2.2.1, bc.2.2.2.2.2.2.2.1]
  have hdy_hi : p.O 1 - p.E 1 < -0.215 := by linarith [bc.2.2.2.2.2.2.2.2.2.2.2.2.2, bc.2.2.2.2.2.2.1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [wk.1, wk.2,
    bc.2.2.2.2.1, bc.2.2.2.2.2.1, bc.2.2.2.2.2.2.1, bc.2.2.2.2.2.2.2.1,
    hdx_lo, hdx_hi, hdy_lo, hdy_hi]

lemma ru_width_pos : 0 < 0.02 * p.m / p.k := by
  have hm : 0 < p.m := by
    have heq := (DT.Lean20D.ideal_glue_and_width_eq p.ideal).2.2.2
    have hT_ne : p.s.rail 1 p.G ≠ p.s.rail 1 (hOf p.G p.B) :=
      p.s.rail_ne_of_ne (by norm_num) p.pars.hG_mem p.pars.hH_mem
        (ne_of_gt (by linarith [p.pars.hH_icc.2, p.pars.hG_icc.1]))
    have hd : 0 < dist (p.s.rail 1 p.G) (p.s.rail 1 (hOf p.G p.B)) := dist_pos.mpr hT_ne
    change 0 < dist (simIter (point p.s p.G p.B) (scale p.s p.G p.B) 1 (p.s.rail 1 p.G))
      (switchExit (switchCenter (p.s.rail 1 p.G) (switchRadius (p.s.r p.G) (p.s.x p.G) p.B) p.G p.B)
        (switchRadius (p.s.r p.G) (p.s.x p.G) p.B) (hOf p.G p.B) (switchA p.B))
    rw [heq]
    exact mul_pos p.pars.hk_pos hd
  exact div_pos (by linarith) p.pars.hk_pos

/-! ## 3. 中央单位圆 `(0, 1)` 对 `ground p.outer` 的空圆与边界归类 -/

theorem central_empty_rz :
    CircleEmptyWithBoundary (0 : P) 1 {centralZ, centralC p.X} (ground Plan.rz) := by
  refine ray_touch_of_eq_and_pos centralZ 0 (by norm_num) (by norm_num) ?_ ?_ (by simp)
  · rw [dist_zero_left, DT.Lean20N.norm_centralZ]
  · rw [sub_zero, inner_eq_coords]
    simp [centralZ, unitVec, Real.cos_neg, Real.sin_neg]

theorem central_empty_rc :
    CircleEmptyWithBoundary (0 : P) 1 {centralZ, centralC p.X} (ground p.rc) := by
  refine ray_touch_of_eq_and_pos (centralC p.X) 0 (by norm_num) (by norm_num) ?_ ?_ (by simp)
  · rw [dist_zero_left, DT.Lean20N.norm_centralC]
  · rw [sub_zero, inner_eq_coords]
    have hC := centralC_bounds p
    have hc := cos_021_bounds
    have hs := sin_021_bounds
    simp only [unitVec_zero, unitVec_one]
    nlinarith [hC.1, hC.2.2.1, hc.1, hs.1]

theorem central_clear_rb (b : p.Bounds) {z : P} (hz : z ∈ ground p.rb) :
    1 < dist (0 : P) z := by
  refine ray_strict_all_of_gt_and_nonneg p.bot 0 (by norm_num) (by norm_num) ?_ ?_ hz
  · rw [dist_zero_left]
    exact DT.Lean20N.bot_rail_norm_gt_one p.ideal ⟨DT.Lean20N.neg_X_lt_G p.ideal, le_rfl⟩
  · rw [sub_zero, inner_eq_coords]
    have bb := bot_bounds p b
    have hc := cos_neg_0938_bounds
    have hs := sin_neg_0938_bounds
    simp only [unitVec_zero, unitVec_one]
    nlinarith [bb.1, bb.2.2.2, hc.1, hs.2]

theorem central_clear_rt (b : p.Bounds) {z : P} (hz : z ∈ ground p.rt) :
    1 < dist (0 : P) z := by
  refine ray_strict_all_of_gt_and_nonneg p.T 0 (by norm_num) (by norm_num) ?_ ?_ hz
  · rw [dist_zero_left]
    exact DT.Lean20N.top_rail_norm_gt_one p.ideal ⟨DT.Lean20N.neg_X_lt_G p.ideal, le_rfl⟩
  · rw [sub_zero, inner_eq_coords]
    have bc := bounds_coords p b
    have hc := cos_0688_bounds
    have hs := sin_0688_bounds
    simp only [unitVec_zero, unitVec_one]
    nlinarith [bc.1, bc.2.2.1, hc.1, hs.2]

theorem central_clear_ru (b : p.Bounds) {z : P} (hz : z ∈ ground p.ru) :
    1 < dist (0 : P) z := by
  have hU := U_bounds p b
  refine ray_strict_all_of_gt_and_nonneg (p.pt 1 p.bot) 0 (ru_width_pos p) (by norm_num) ?_ ?_ hz
  · exact dist_gt_of_coord0 (by simp only [PiLp.zero_apply, sub_zero]; rw [abs_of_pos (by linarith [hU.1])]; linarith [hU.1])
  · rw [sub_zero, inner_eq_coords]
    have hc := cos_0938_bounds
    have hs := sin_0938_bounds
    simp only [unitVec_zero, unitVec_one]
    nlinarith [hU.1, hU.2.2.1, hc.1, hs.2]

/-- **主定理 1（中央单位圆对 `ground p.outer` 的精确空圆与边界归类）**。 -/
theorem central_empty_outer (b : p.Bounds) :
    CircleEmptyWithBoundary (0 : P) 1 {centralZ, centralC p.X} (ground p.outer) := by
  rw [Plan.outer]
  have h12 : CircleEmptyWithBoundary (0 : P) 1 {centralZ, centralC p.X}
      (ground Plan.rz ∪ ground p.rc) :=
    circleEmptyWithBoundary_union (central_empty_rz p) (central_empty_rc p)
  have h3 : CircleEmptyWithBoundary (0 : P) 1 {centralZ, centralC p.X}
      (ground p.rb ∪ ground p.rt ∪ ground p.ru) :=
    circleEmptyWithBoundary_of_strict (fun z hz => by
      rcases hz with (hz | hz) | hz
      · exact central_clear_rb p b hz
      · exact central_clear_rt p b hz
      · exact central_clear_ru p b hz)
  have hu : ground (Plan.rz ∪ p.rc ∪ p.rb ∪ p.rt ∪ p.ru) =
      (ground Plan.rz ∪ ground p.rc) ∪ (ground p.rb ∪ ground p.rt ∪ ground p.ru) := by
    simp only [ground_union, union_assoc]
  rw [hu]
  exact circleEmptyWithBoundary_union h12 h3

/-- **主定理 1 推论（对接 `BoundaryData` / `global_empty_central` 的边界集形式）**。 -/
theorem central_empty_outer_core_boundary (b : p.Bounds) :
    CircleEmptyWithBoundary (0 : P) 1 (insert zCorner (cArc p.X '' Icc 0 1)) (ground p.outer) := by
  refine circleEmptyWithBoundary_mono_B ?_ (central_empty_outer p b)
  intro z hz
  simp only [mem_insert_iff, mem_singleton_iff] at hz
  rcases hz with rfl | rfl
  · left
    apply PiLp.ext; intro i; fin_cases i <;> simp [centralZ, zCorner, vec2]
  · right
    refine ⟨1, ⟨by norm_num, by norm_num⟩, ?_⟩
    apply PiLp.ext; intro i; fin_cases i <;> simp [centralC, cArc, unitVec]

/-- **主定理 1 精确刻画（距离下界与取等当且仅当）**。 -/
theorem central_outer_dist_iff (b : p.Bounds) :
    ∀ z ∈ ground p.outer, 1 ≤ dist (0 : P) z ∧ (dist (0 : P) z = 1 ↔ z = centralZ ∨ z = centralC p.X) := by
  have h := central_empty_outer p b
  intro z hz
  refine ⟨h.1 z hz, ?_, ?_⟩
  · intro heq
    have hm := h.2 z hz heq
    simpa [mem_insert_iff, mem_singleton_iff] using hm
  · rintro (rfl | rfl)
    · rw [dist_zero_left, DT.Lean20N.norm_centralZ]
    · rw [dist_zero_left, DT.Lean20N.norm_centralC]

/-! ## 4. 第零换向圆 `p.touch 0 (ground p.outer)` -/

theorem switch0_empty_rb :
    CircleEmptyWithBoundary p.O p.R (p.apexes 0) (ground p.rb) := by
  refine ray_touch_of_eq_and_pos p.bot p.O (by norm_num) p.rpos.le (dist_O_bot_eq p) ?_
    (bot_mem_apexes0 p)
  have hb := bot_eq_O_add_radius p
  rw [Plan.face, DT.Lean15G.switchCircleChart_atAngle] at hb
  have hsub : p.bot - p.O = p.R • unitVec (p.G - p.B) := by
    rw [hb]; unfold switchArcPt Plan.low; abel
  rw [hsub, real_inner_smul_left, inner_eq_coords]
  simp only [unitVec_zero, unitVec_one]
  rw [show Real.cos (p.G - p.B) * Real.cos (-0.938) + Real.sin (p.G - p.B) * Real.sin (-0.938) =
    Real.cos ((p.G - p.B) - (-0.938)) from (Real.cos_sub _ _).symm]
  have hGB := G_sub_B_bounds p
  exact mul_pos p.rpos (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hGB.1, Real.pi_gt_three], by linarith [hGB.2, Real.pi_gt_three]⟩)

theorem switch0_empty_rt :
    CircleEmptyWithBoundary p.O p.R (p.apexes 0) (ground p.rt) := by
  refine ray_touch_of_eq_and_pos p.T p.O (by norm_num) p.rpos.le (dist_O_T_eq p) ?_
    (T_mem_apexes0 p)
  have ht := T_eq_O_add_radius p
  rw [Plan.face, DT.Lean15G.switchCircleChart_atAngle] at ht
  have hsub : p.T - p.O = p.R • unitVec (p.G + p.B) := by
    rw [ht]; unfold switchArcPt Plan.tip; abel
  rw [hsub, real_inner_smul_left, inner_eq_coords]
  simp only [unitVec_zero, unitVec_one]
  rw [show Real.cos (p.G + p.B) * Real.cos 0.688 + Real.sin (p.G + p.B) * Real.sin 0.688 =
    Real.cos ((p.G + p.B) - 0.688) from (Real.cos_sub _ _).symm]
  have hG := p.pars.hG_icc
  have hB := p.pars.hB_ioo
  exact mul_pos p.rpos (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hG.1, hB.1, Real.pi_gt_three], by linarith [hG.2, hB.2, Real.pi_gt_three]⟩)

theorem switch0_clear_rz (b : p.Bounds) {z : P} (hz : z ∈ ground Plan.rz) :
    p.R < dist p.O z := by
  have bc := bounds_coords p b
  refine ray_strict_all_of_gt_and_nonneg centralZ p.O (by norm_num) p.rpos.le ?_ ?_ hz
  · rw [dist_comm, dist_eq_norm]
    have hsq : p.R ^ 2 < ‖centralZ - p.O‖ ^ 2 := by
      rw [norm2]; simp only [PiLp.sub_apply, centralZ, vec2, Fin.isValue, ↓reduceIte]
      have hr : p.R ^ 2 < 0.59135 ^ 2 := by nlinarith [bc.2.2.2.2.2.2.2.2.1, bc.2.2.2.2.2.2.2.2.2.1]
      have hx : 0.50901 ^ 2 < (0 - p.O 0) ^ 2 := by nlinarith [bc.2.2.2.2.2.2.2.2.2.2.1]
      have hy : 0.67853 ^ 2 < ((-1 : ℝ) - p.O 1) ^ 2 := by nlinarith [bc.2.2.2.2.2.2.2.2.2.2.2.2.1]
      norm_num at hx hy ⊢
      linarith
    nlinarith [p.rpos, norm_nonneg (centralZ - p.O)]
  · rw [inner_eq_coords]
    simp only [PiLp.sub_apply, centralZ, vec2, Fin.isValue, ↓reduceIte,
      unitVec_zero, unitVec_one, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
    norm_num
    linarith [bc.2.2.2.2.2.2.2.2.2.2.2.2.1]

theorem switch0_clear_rc (b : p.Bounds) {z : P} (hz : z ∈ ground p.rc) :
    p.R < dist p.O z := by
  have bc := bounds_coords p b
  have hC := centralC_bounds p
  refine ray_strict_all_of_gt_and_nonneg (centralC p.X) p.O (by norm_num) p.rpos.le ?_ ?_ hz
  · rw [dist_comm, dist_eq_norm]
    have hsq : p.R ^ 2 < ‖centralC p.X - p.O‖ ^ 2 := by
      rw [norm2]; simp only [PiLp.sub_apply]
      have hr : p.R ^ 2 < 0.59135 ^ 2 := by nlinarith [bc.2.2.2.2.2.2.2.2.1, bc.2.2.2.2.2.2.2.2.2.1]
      have hx : 0.484 ^ 2 < (centralC p.X 0 - p.O 0) ^ 2 := by
        nlinarith [hC.1, bc.2.2.2.2.2.2.2.2.2.2.2.1]
      have hy : 0.412 ^ 2 < (centralC p.X 1 - p.O 1) ^ 2 := by
        nlinarith [hC.2.2.1, bc.2.2.2.2.2.2.2.2.2.2.2.2.2]
      linarith
    nlinarith [p.rpos, norm_nonneg (centralC p.X - p.O)]
  · rw [inner_eq_coords]
    have hc := cos_021_bounds
    have hs := sin_021_bounds
    simp only [PiLp.sub_apply, unitVec_zero, unitVec_one]
    nlinarith [bc.2.2.2.2.2.2.2.2.2.2.2.1, bc.2.2.2.2.2.2.2.2.2.2.2.2.2,
      hC.1, hC.2.2.1, hc.1, hs.1]

theorem switch0_clear_ru (b : p.Bounds) {z : P} (hz : z ∈ ground p.ru) :
    p.R < dist p.O z := by
  have bc := bounds_coords p b
  have hU := U_bounds p b
  refine ray_strict_all_of_gt_and_nonneg (p.pt 1 p.bot) p.O (ru_width_pos p) p.rpos.le ?_ ?_ hz
  · rw [dist_comm, dist_eq_norm]
    have hsq : p.R ^ 2 < ‖p.pt 1 p.bot - p.O‖ ^ 2 := by
      rw [norm2]; simp only [PiLp.sub_apply]
      have hr : p.R ^ 2 < 0.59135 ^ 2 := by nlinarith [bc.2.2.2.2.2.2.2.2.1, bc.2.2.2.2.2.2.2.2.2.1]
      have hx : 0.542 ^ 2 < (p.pt 1 p.bot 0 - p.O 0) ^ 2 := by
        nlinarith [hU.1, bc.2.2.2.2.2.2.2.2.2.2.2.1]
      have hy : 0.240 ^ 2 < (p.pt 1 p.bot 1 - p.O 1) ^ 2 := by
        nlinarith [hU.2.2.1, bc.2.2.2.2.2.2.2.2.2.2.2.2.2]
      linarith
    nlinarith [p.rpos, norm_nonneg (p.pt 1 p.bot - p.O)]
  · rw [inner_eq_coords]
    have hc := cos_0938_bounds
    have hs := sin_0938_bounds
    simp only [PiLp.sub_apply, unitVec_zero, unitVec_one]
    nlinarith [bc.2.2.2.2.2.2.2.2.2.2.2.1, bc.2.2.2.2.2.2.2.2.2.2.2.2.2,
      hU.1, hU.2.2.1, hc.1, hs.1]

/-- **主定理 2（第零换向圆 `p.touch 0 (ground p.outer)`，接触点精确落在 `p.apexes 0`）**。 -/
theorem switch0_touch_outer (b : p.Bounds) : p.touch 0 (ground p.outer) := by
  unfold Plan.touch
  simp only [pow_zero, one_mul, Plan.pt, simIter_zero]
  rw [Plan.outer]
  have hu : ground (Plan.rz ∪ p.rc ∪ p.rb ∪ p.rt ∪ p.ru) =
      (ground p.rb ∪ ground p.rt) ∪ (ground Plan.rz ∪ ground p.rc ∪ ground p.ru) := by
    rw [ground_union, ground_union, ground_union, ground_union]
    ext z
    constructor
    · rintro ((((h | h) | h) | h) | h)
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inl (Or.inr h))
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
    · rintro ((h | h) | ((h | h) | h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inr h
  rw [hu]
  refine circleEmptyWithBoundary_subset_left
    (circleEmptyWithBoundary_union (switch0_empty_rb p) (switch0_empty_rt p)) ?_
  intro z hz
  rcases hz with (hz | hz) | hz
  · exact switch0_clear_rz p b hz
  · exact switch0_clear_rc p b hz
  · exact switch0_clear_ru p b hz

/-- **主定理 2 紧边界版**：第零换向圆对 `ground p.outer` 仅在 `{p.bot, p.T}` 接触。 -/
theorem switch0_empty_outer_exact (b : p.Bounds) :
    CircleEmptyWithBoundary p.O p.R {p.bot, p.T} (ground p.outer) := by
  have hbot : CircleEmptyWithBoundary p.O p.R {p.bot, p.T} (ground p.rb) := by
    refine ray_touch_of_eq_and_pos p.bot p.O (by norm_num) p.rpos.le (dist_O_bot_eq p) ?_ (by simp)
    have hb := bot_eq_O_add_radius p
    rw [Plan.face, DT.Lean15G.switchCircleChart_atAngle] at hb
    have hsub : p.bot - p.O = p.R • unitVec (p.G - p.B) := by
      rw [hb]; unfold switchArcPt Plan.low; abel
    rw [hsub, real_inner_smul_left, inner_eq_coords]
    simp only [unitVec_zero, unitVec_one]
    rw [show Real.cos (p.G - p.B) * Real.cos (-0.938) + Real.sin (p.G - p.B) * Real.sin (-0.938) =
      Real.cos ((p.G - p.B) - (-0.938)) from (Real.cos_sub _ _).symm]
    have hGB := G_sub_B_bounds p
    exact mul_pos p.rpos (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hGB.1, Real.pi_gt_three], by linarith [hGB.2, Real.pi_gt_three]⟩)
  have htop : CircleEmptyWithBoundary p.O p.R {p.bot, p.T} (ground p.rt) := by
    refine ray_touch_of_eq_and_pos p.T p.O (by norm_num) p.rpos.le (dist_O_T_eq p) ?_ (by simp)
    have ht := T_eq_O_add_radius p
    rw [Plan.face, DT.Lean15G.switchCircleChart_atAngle] at ht
    have hsub : p.T - p.O = p.R • unitVec (p.G + p.B) := by
      rw [ht]; unfold switchArcPt Plan.tip; abel
    rw [hsub, real_inner_smul_left, inner_eq_coords]
    simp only [unitVec_zero, unitVec_one]
    rw [show Real.cos (p.G + p.B) * Real.cos 0.688 + Real.sin (p.G + p.B) * Real.sin 0.688 =
      Real.cos ((p.G + p.B) - 0.688) from (Real.cos_sub _ _).symm]
    have hG := p.pars.hG_icc
    have hB := p.pars.hB_ioo
    exact mul_pos p.rpos (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hG.1, hB.1, Real.pi_gt_three], by linarith [hG.2, hB.2, Real.pi_gt_three]⟩)
  rw [Plan.outer]
  have hu : ground (Plan.rz ∪ p.rc ∪ p.rb ∪ p.rt ∪ p.ru) =
      (ground p.rb ∪ ground p.rt) ∪ (ground Plan.rz ∪ ground p.rc ∪ ground p.ru) := by
    rw [ground_union, ground_union, ground_union, ground_union]
    ext z
    constructor
    · rintro ((((h | h) | h) | h) | h)
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inl (Or.inr h))
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
    · rintro ((h | h) | ((h | h) | h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inr h
  rw [hu]
  refine circleEmptyWithBoundary_subset_left (circleEmptyWithBoundary_union hbot htop) ?_
  intro z hz
  rcases hz with (hz | hz) | hz
  · exact switch0_clear_rz p b hz
  · exact switch0_clear_rc p b hz
  · exact switch0_clear_ru p b hz

/-- **主定理 2 精确刻画（距离下界与取等当且仅当）**。 -/
theorem switch0_outer_dist_iff (b : p.Bounds) :
    ∀ z ∈ ground p.outer, p.R ≤ dist p.O z ∧ (dist p.O z = p.R ↔ z = p.bot ∨ z = p.T) := by
  have h := switch0_empty_outer_exact p b
  intro z hz
  refine ⟨h.1 z hz, ?_, ?_⟩
  · intro heq
    have hm := h.2 z hz heq
    simpa [mem_insert_iff, mem_singleton_iff] using hm
  · rintro (rfl | rfl)
    · exact dist_O_bot_eq p
    · exact dist_O_T_eq p

/-! ## 5. 第一换向圆对 `ground p.outer` 的完整刻画（否证 `clear 1` + `touch 1`） -/

/-- **严格否证 `p.clear 1 (ground p.outer)`**（无需 `b : p.Bounds`）：
    `p.pt 1 p.bot` 是射线 `p.ru` 的基点，同时满足 `dist (p.pt 1 p.O) (p.pt 1 p.bot) = p.k * p.R`。 -/
theorem not_switch1_clear_outer : ¬ p.clear 1 (ground p.outer) := by
  intro hclear
  have hmem : p.pt 1 p.bot ∈ ground p.outer := by
    rw [Plan.outer]
    refine ⟨p.rep 1 p.botSite, ?_, rfl⟩
    right
    exact mem_insert _ _
  have hlt := hclear (p.pt 1 p.bot) hmem
  rw [pow_one, dist_O1_pt1_bot_eq] at hlt
  exact lt_irrefl _ hlt

/-- 射线 `p.ru` 对第一换向圆仅在基点 `p.pt 1 p.bot ∈ p.apexes 1` 接触（无需 `b : p.Bounds`）。 -/
theorem switch1_empty_ru :
    CircleEmptyWithBoundary (p.pt 1 p.O) (p.k * p.R) {p.pt 1 p.bot} (ground p.ru) := by
  refine ray_touch_of_eq_and_pos (p.pt 1 p.bot) (p.pt 1 p.O) (ru_width_pos p)
    (mul_pos p.pars.hk_pos p.rpos).le (dist_O1_pt1_bot_eq p) ?_ (by simp)
  have hb := bot_eq_O_add_radius p
  rw [Plan.face, DT.Lean15G.switchCircleChart_atAngle] at hb
  have hsub0 : p.bot - p.O = p.R • unitVec (p.G - p.B) := by
    rw [hb]; unfold switchArcPt Plan.low; abel
  have hsub1 : p.pt 1 p.bot - p.pt 1 p.O = (p.k * p.R) • unitVec (p.B - p.G) := by
    change simStep p.E p.k p.bot - simStep p.E p.k p.O = _
    unfold simStep
    have hdiff : p.E + p.k • conjY (p.bot - p.E) - (p.E + p.k • conjY (p.O - p.E)) =
        p.k • conjY (p.bot - p.O) := by
      apply PiLp.ext; intro i; fin_cases i
      · simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Fin.isValue, Fin.zero_eta, conjY_apply_zero]; ring
      · simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Fin.isValue, Fin.mk_one, conjY_apply_one]; ring
    rw [hdiff, hsub0]
    apply PiLp.ext; intro i; fin_cases i
    · change p.k * (conjY (p.R • unitVec (p.G - p.B))) 0 = p.k * p.R * unitVec (p.B - p.G) 0
      rw [conjY_apply_zero, PiLp.smul_apply, smul_eq_mul, unitVec_zero, unitVec_zero,
        show p.B - p.G = -(p.G - p.B) by ring, Real.cos_neg]; ring
    · change p.k * (conjY (p.R • unitVec (p.G - p.B))) 1 = p.k * p.R * unitVec (p.B - p.G) 1
      rw [conjY_apply_one, PiLp.smul_apply, smul_eq_mul, unitVec_one, unitVec_one,
        show p.B - p.G = -(p.G - p.B) by ring, Real.sin_neg]; ring
  rw [hsub1, real_inner_smul_left, inner_eq_coords]
  simp only [unitVec_zero, unitVec_one]
  rw [show Real.cos (p.B - p.G) * Real.cos 0.938 + Real.sin (p.B - p.G) * Real.sin 0.938 =
    Real.cos ((p.B - p.G) - 0.938) from (Real.cos_sub _ _).symm]
  have hGB := G_sub_B_bounds p
  exact mul_pos (mul_pos p.pars.hk_pos p.rpos) (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hGB.2, Real.pi_gt_three], by linarith [hGB.1, Real.pi_gt_three]⟩)

lemma kR_lt_0023 (b : p.Bounds) : p.k * p.R < 0.023 := by
  have bc := bounds_coords p b
  nlinarith [p.width.2, bc.2.2.2.2.2.2.2.2.2.1]

theorem switch1_clear_rz (b : p.Bounds) {z : P} (hz : z ∈ ground Plan.rz) :
    p.k * p.R < dist (p.pt 1 p.O) z := by
  have hO1 := O1_bounds p b
  have hkR := kR_lt_0023 p b
  refine ray_strict_all_of_y_lt centralZ (p.pt 1 p.O) (by norm_num) ?_ ?_ hz
  · simp [Real.sin_neg]
  · change p.k * p.R < p.pt 1 p.O 1 - (-1)
    linarith [hO1.2.2.1]

theorem switch1_clear_rc (b : p.Bounds) {z : P} (hz : z ∈ ground p.rc) :
    p.k * p.R < dist (p.pt 1 p.O) z := by
  have hO1 := O1_bounds p b
  have hC := centralC_bounds p
  have hkR := kR_lt_0023 p b
  refine ray_strict_all_of_y_gt (centralC p.X) (p.pt 1 p.O) (by norm_num)
    (by linarith [sin_021_bounds.1]) (by linarith [hC.2.2.1, hO1.2.2.2]) hz

theorem switch1_clear_rb (b : p.Bounds) {z : P} (hz : z ∈ ground p.rb) :
    p.k * p.R < dist (p.pt 1 p.O) z := by
  have hO1 := O1_bounds p b
  have bb := bot_bounds p b
  have hkR := kR_lt_0023 p b
  refine ray_strict_all_of_y_lt p.bot (p.pt 1 p.O) (by norm_num)
    (by linarith [sin_neg_0938_bounds.2]) (by linarith [hO1.2.2.1, bb.2.2.2]) hz

theorem switch1_clear_rt (b : p.Bounds) {z : P} (hz : z ∈ ground p.rt) :
    p.k * p.R < dist (p.pt 1 p.O) z := by
  have bc := bounds_coords p b
  have wk := p.width
  have hO1 := O1_bounds p b
  have hc := pt1_coords p p.O
  refine ray_strict_all_of_gt_and_nonneg p.T (p.pt 1 p.O) (by norm_num)
    (mul_pos p.pars.hk_pos p.rpos).le ?_ ?_ hz
  · -- 利用精确二次式 ‖T - O1‖² - (k*R)² = ‖T - E‖² - 2k⟪T-E, conjY(O-E)⟫ + k²(‖O-E‖² - R²)
    rw [dist_comm, dist_eq_norm]
    have hpow : (p.k * p.R) ^ 2 < ‖p.T - p.pt 1 p.O‖ ^ 2 := by
      have hTE : p.T - p.pt 1 p.O = (p.T - p.E) - p.k • conjY (p.O - p.E) := by
        change p.T - (p.E + p.k • conjY (p.O - p.E)) = _; abel
      set tex := p.T 0 - p.E 0
      set tey := p.T 1 - p.E 1
      set oex := p.O 0 - p.E 0
      set oey := p.O 1 - p.E 1
      have hTEx_lo : (-0.01424 : ℝ) < tex := by linarith [bc.1, bc.2.2.2.2.2.1]
      have hTEx_hi : tex < -0.01422 := by linarith [bc.2.1, bc.2.2.2.2.1]
      have hTEy_lo : (0.03013 : ℝ) < tey := by linarith [bc.2.2.1, bc.2.2.2.2.2.2.2.1]
      have hTEy_hi : tey < 0.03016 := by linarith [bc.2.2.2.1, bc.2.2.2.2.2.2.1]
      have hOEx_lo : (-0.55217 : ℝ) < oex := by linarith [bc.2.2.2.2.2.2.2.2.2.2.1, bc.2.2.2.2.2.1]
      have hOEx_hi : oex < -0.55214 := by linarith [bc.2.2.2.2.2.2.2.2.2.2.2.1, bc.2.2.2.2.1]
      have hOEy_lo : (-0.21549 : ℝ) < oey := by linarith [bc.2.2.2.2.2.2.2.2.2.2.2.2.1, bc.2.2.2.2.2.2.2.1]
      have hOEy_hi : oey < -0.21546 := by linarith [bc.2.2.2.2.2.2.2.2.2.2.2.2.2, bc.2.2.2.2.2.2.1]
      have hexp : ‖p.T - p.pt 1 p.O‖ ^ 2 - (p.k * p.R) ^ 2 =
          (tex ^ 2 + tey ^ 2) - 2 * p.k * (tex * oex - tey * oey) +
          p.k ^ 2 * (oex ^ 2 + oey ^ 2 - p.R ^ 2) := by
        rw [hTE, norm2]
        simp only [PiLp.sub_apply, PiLp.smul_apply, conjY_apply_zero, conjY_apply_one, smul_eq_mul]
        dsimp [tex, tey, oex, oey]
        ring
      have hC_lo : (0.001110 : ℝ) < tex ^ 2 + tey ^ 2 := by
        have h1 : (0.01422 : ℝ) ^ 2 < (-tex) ^ 2 :=
          pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)
        have h2 : (0.03013 : ℝ) ^ 2 < tey ^ 2 :=
          pow_lt_pow_left₀ hTEy_lo (by norm_num) (by decide)
        norm_num at h1 h2
        linarith [show (-tex) ^ 2 = tex ^ 2 by ring]
      have hdot_hi : tex * oex - tey * oey < 0.01437 := by
        have h1 : (-tex) * (-oex) < 0.01424 * 0.55217 :=
          mul_lt_mul'' (by linarith) (by linarith) (by linarith) (by linarith)
        have h2u : tey * (-oey) < 0.03016 * 0.21549 :=
          mul_lt_mul'' hTEy_hi (by linarith) (by linarith) (by linarith)
        linarith [show (-tex) * (-oex) = tex * oex by ring, show tey * (-oey) = -(tey * oey) by ring]
      have hA_lo : (0.00158 : ℝ) < oex ^ 2 + oey ^ 2 - p.R ^ 2 := by
        have h1 : (0.55214 : ℝ) ^ 2 < (-oex) ^ 2 :=
          pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)
        have h2 : (0.21546 : ℝ) ^ 2 < (-oey) ^ 2 :=
          pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)
        have h3 : p.R ^ 2 < (0.59135 : ℝ) ^ 2 :=
          pow_lt_pow_left₀ bc.2.2.2.2.2.2.2.2.2.1 (by linarith [bc.2.2.2.2.2.2.2.2.1]) (by decide)
        norm_num at h1 h2 h3
        linarith [show (-oex) ^ 2 = oex ^ 2 by ring, show (-oey) ^ 2 = oey ^ 2 by ring]
      have hk_lo : (0.036 : ℝ) < p.k := wk.1
      have hk_hi : p.k < 0.038 := wk.2
      have hterm1 : p.k * (tex * oex - tey * oey) < 0.038 * 0.01437 :=
        lt_trans (mul_lt_mul_of_pos_left hdot_hi (by linarith))
          (mul_lt_mul_of_pos_right hk_hi (by norm_num))
      have hk2 : (0.036 : ℝ) ^ 2 < p.k ^ 2 :=
        pow_lt_pow_left₀ hk_lo (by norm_num) (by decide)
      have hterm2 : 0.036 ^ 2 * 0.00158 < p.k ^ 2 * (oex ^ 2 + oey ^ 2 - p.R ^ 2) :=
        mul_lt_mul'' hk2 hA_lo (by norm_num) (by norm_num)
      linarith [hexp, hC_lo, hterm1, hterm2]
    change p.k * p.R < ‖p.T - p.pt 1 p.O‖
    nlinarith [mul_pos p.pars.hk_pos p.rpos, norm_nonneg (p.T - p.pt 1 p.O)]
  · rw [inner_eq_coords]
    have hcos := cos_0688_bounds
    have hsin := sin_0688_bounds
    simp only [PiLp.sub_apply, unitVec_zero, unitVec_one]
    nlinarith [bc.1, bc.2.2.1, hO1.2.1, hO1.2.2.2, hcos.1, hsin.2]

/-- **主定理 3a**：第一换向圆对 `p.outer` 中除 `p.ru` 外的全部四条射线严格空。 -/
theorem switch1_clear_outer_four (b : p.Bounds) :
    p.clear 1 (ground (Plan.rz ∪ p.rc ∪ p.rb ∪ p.rt)) := by
  intro z hz
  rw [pow_one]
  obtain ⟨s, hs, rfl⟩ := hz
  rcases hs with ((hs | hs) | hs) | hs
  · exact switch1_clear_rz p b ⟨s, hs, rfl⟩
  · exact switch1_clear_rc p b ⟨s, hs, rfl⟩
  · exact switch1_clear_rb p b ⟨s, hs, rfl⟩
  · exact switch1_clear_rt p b ⟨s, hs, rfl⟩

/-- **主定理 3b（紧边界版）**：第一换向圆对 `ground p.outer` 仅在 `{p.pt 1 p.bot}` 接触。 -/
theorem switch1_empty_outer_exact (b : p.Bounds) :
    CircleEmptyWithBoundary (p.pt 1 p.O) (p.k * p.R) {p.pt 1 p.bot} (ground p.outer) := by
  rw [Plan.outer]
  have hu : ground (Plan.rz ∪ p.rc ∪ p.rb ∪ p.rt ∪ p.ru) =
      ground p.ru ∪ ground (Plan.rz ∪ p.rc ∪ p.rb ∪ p.rt) := by
    rw [ground_union, union_comm]
  rw [hu]
  refine circleEmptyWithBoundary_subset_left (switch1_empty_ru p) ?_
  intro z hz
  have h := switch1_clear_outer_four p b z hz
  rwa [pow_one] at h

/-- **主定理 3c**：第一换向圆 `p.touch 1 (ground p.outer)`（接触点精确落在 `p.apexes 1`）。 -/
theorem switch1_touch_outer (b : p.Bounds) : p.touch 1 (ground p.outer) := by
  unfold Plan.touch
  rw [pow_one]
  refine circleEmptyWithBoundary_mono_B ?_ (switch1_empty_outer_exact p b)
  intro z hz
  rw [mem_singleton_iff] at hz
  rw [hz]
  exact pt1_bot_mem_apexes1 p

/-- **主定理 3d 精确刻画（距离下界与取等当且仅当）**。 -/
theorem switch1_outer_dist_iff (b : p.Bounds) :
    ∀ z ∈ ground p.outer, p.k * p.R ≤ dist (p.pt 1 p.O) z ∧
      (dist (p.pt 1 p.O) z = p.k * p.R ↔ z = p.pt 1 p.bot) := by
  have h := switch1_empty_outer_exact p b
  intro z hz
  refine ⟨h.1 z hz, ?_, ?_⟩
  · intro heq
    have hm := h.2 z hz heq
    simpa [mem_singleton_iff] using hm
  · rintro rfl
    exact dist_O1_pt1_bot_eq p

end PlanLemmas

/-! ## 6. 公理审计 -/

#print axioms central_empty_rz
#print axioms central_empty_rc
#print axioms central_empty_outer
#print axioms central_empty_outer_core_boundary
#print axioms central_outer_dist_iff
#print axioms switch0_empty_rb
#print axioms switch0_empty_rt
#print axioms switch0_touch_outer
#print axioms switch0_empty_outer_exact
#print axioms switch0_outer_dist_iff
#print axioms not_switch1_clear_outer
#print axioms switch1_empty_ru
#print axioms switch1_clear_outer_four
#print axioms switch1_empty_outer_exact
#print axioms switch1_touch_outer
#print axioms switch1_outer_dist_iff

end
end DT.Lean21I
