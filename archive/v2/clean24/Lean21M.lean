import Bounds20

/-!
# Lean21M：换向圆 0, 1, 2 对 `ground p.inner` 的空圆与边界接触定位

独立命名空间：`DT.Lean21M`
交付目录：`scratch/Lean21M`

核心结论（仅依赖 `p : Plan` 与 `b : p.Bounds`，**无需** `a : p.Data` 或额外假设）：
1. `touch_zero_inner`：`p.touch 0 (ground p.inner)`
2. `touch_one_inner`：`p.touch 1 (ground p.inner)`
3. `touch_two_inner`：`p.touch 2 (ground p.inner)`
4. `touch_inner_all`：同时给出上述三条。
5. `touch_inner_all_of_data`：`a : p.Data` 版的便利推论（一行调用 `p.bounds a`）。

所有 `nlinarith` 均显式限定 `only [...]` 并以 `E` 为原点消元，编译迅速、零 `sorry`、零 `admit`、
零 `native_decide`、零新增公理。
-/

open Real Set Filter Topology DT DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Layer20 DT.Path19 DT.Lean20M DT.Anchored19 DT.Lean13E DT.Lean20D
open scoped RealInnerProductSpace Classical

namespace DT.Lean21M

noncomputable section

/-! ## 第一部分：平面坐标、相似迭代与通用射线空圆引理 -/

private lemma dist_sq_eq_coords (u v : P) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [dist_eq_norm, norm2]
  simp [PiLp.sub_apply]
  ring

private lemma unitVec_coord (θ : ℝ) :
    unitVec θ 0 = cos θ ∧ unitVec θ 1 = sin θ := by
  constructor <;> simp [unitVec, vec2]

private lemma simIter_one_coord (E : P) (k : ℝ) (z : P) :
    simIter E k 1 z 0 = E 0 + k * (z 0 - E 0) ∧
    simIter E k 1 z 1 = E 1 - k * (z 1 - E 1) := by
  constructor
  · simp [simIter_succ, simIter_zero, simStep, conjY_apply_zero]
  · simp [simIter_succ, simIter_zero, simStep, conjY_apply_one]; ring

private lemma simIter_two_coord (E : P) (k : ℝ) (z : P) :
    simIter E k 2 z 0 = E 0 + k ^ 2 * (z 0 - E 0) ∧
    simIter E k 2 z 1 = E 1 + k ^ 2 * (z 1 - E 1) := by
  have h1 := simIter_one_coord E k z
  have hstep : simIter E k 2 z = simStep E k (simIter E k 1 z) := simIter_succ E k 1 z
  rw [hstep]
  constructor <;>
    simp only [simStep, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      conjY_apply_zero, conjY_apply_one, h1.1, h1.2] <;> ring

private lemma dist_simIter_eq (E : P) {k : ℝ} (hk : 0 ≤ k) (j : ℕ) (u v : P) :
    dist (simIter E k j u) (simIter E k j v) = k ^ j * dist u v := by
  induction j with
  | zero => simp [simIter_zero]
  | succ n ih =>
    have hstep : ∀ a b : P, dist (simStep E k a) (simStep E k b) = k * dist a b := by
      intro a b
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : simStep E k a - simStep E k b = k • conjY (a - b) := by
        simp only [simStep]
        rw [add_sub_add_left_eq_sub, ← smul_sub, ← conjY_sub, sub_sub_sub_cancel_right]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hk, conjY_norm]
    rw [simIter_succ, simIter_succ, hstep, ih]
    ring

/-- 射线偏移点到圆心距离平方的精确二次展开。 -/
private lemma dist_sq_guardRayPt (O q : P) (θ w ρ : ℝ) (i : ℕ) :
    dist O (guardRayPt q θ w ρ i) ^ 2 =
      dist O q ^ 2 +
        2 * (w * (ρ ^ i)⁻¹) * ((q 0 - O 0) * cos θ + (q 1 - O 1) * sin θ) +
        (w * (ρ ^ i)⁻¹) ^ 2 := by
  rw [dist_sq_eq_coords, dist_sq_eq_coords]
  simp only [guardRayPt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    (unitVec_coord θ).1, (unitVec_coord θ).2]
  have hsc : cos θ ^ 2 + sin θ ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq θ]
  set t := w * (ρ ^ i)⁻¹
  have hexp :
      (O 0 - (q 0 + t * cos θ)) ^ 2 + (O 1 - (q 1 + t * sin θ)) ^ 2 =
      (O 0 - q 0) ^ 2 + (O 1 - q 1) ^ 2 +
        2 * t * ((q 0 - O 0) * cos θ + (q 1 - O 1) * sin θ) +
        t ^ 2 * (cos θ ^ 2 + sin θ ^ 2) := by ring
  rw [hexp, hsc, mul_one]

private lemma ray_step_pos {w ρ : ℝ} (hw : 0 < w) (hρ : 1 < ρ) (i : ℕ) :
    0 < w * (ρ ^ i)⁻¹ :=
  mul_pos hw (inv_pos.mpr (pow_pos (by linarith) i))

/-- 基点在圆上且位于 `B` 中、射线方向严格指向圆外侧时，整条射线满足 `CircleEmptyWithBoundary`。 -/
private lemma circleEmptyWithBoundary_ray_of_apex {O : P} {r : ℝ} {B : Set P}
    {q : Site} {θ w : ℝ} {σ : ℕ → ℝ}
    (hr : 0 ≤ r) (hqB : q.1 ∈ B) (hqR : dist O q.1 = r)
    (hw : 0 < w) (hdot : 0 < (q.1 0 - O 0) * cos θ + (q.1 1 - O 1) * sin θ) :
    CircleEmptyWithBoundary O r B (ground (ray q θ w σ)) := by
  have hρ : (1 : ℝ) < 1.18 := by norm_num
  have hpt : ∀ i : ℕ, r < dist O (guardRayPt q.1 θ w 1.18 i) := by
    intro i
    have ht := ray_step_pos hw hρ i
    have hsq : r ^ 2 < dist O (guardRayPt q.1 θ w 1.18 i) ^ 2 := by
      rw [dist_sq_guardRayPt, hqR]
      nlinarith only [sq_pos_of_pos ht, mul_pos ht hdot]
    nlinarith only [hr, hsq, dist_nonneg (x := O) (y := guardRayPt q.1 θ w 1.18 i)]
  constructor
  · rintro z ⟨⟨p, hp⟩, hp_mem, rfl⟩
    simp only [ray, mem_insert_iff, mem_range] at hp_mem
    rcases hp_mem with rfl | ⟨i, hi⟩
    · exact hqR.ge
    · have hp_eq : p = guardRayPt q.1 θ w 1.18 i := (congrArg Prod.fst hi).symm
      rw [hp_eq]; exact (hpt i).le
  · rintro z ⟨⟨p, hp⟩, hp_mem, rfl⟩ hdist
    simp only [ray, mem_insert_iff, mem_range] at hp_mem
    rcases hp_mem with rfl | ⟨i, hi⟩
    · exact hqB
    · have hp_eq : p = guardRayPt q.1 θ w 1.18 i := (congrArg Prod.fst hi).symm
      rw [hp_eq] at hdist
      exact absurd hdist (hpt i).ne'

/-- 基点严格在圆外且射线方向严格指向圆外侧时，整条射线严格在圆外。 -/
private lemma circleEmptyWithBoundary_ray_of_strict {O : P} {r : ℝ} {B : Set P}
    {q : Site} {θ w : ℝ} {σ : ℕ → ℝ}
    (hr : 0 ≤ r) (hqR : r < dist O q.1)
    (hw : 0 < w) (hdot : 0 < (q.1 0 - O 0) * cos θ + (q.1 1 - O 1) * sin θ) :
    CircleEmptyWithBoundary O r B (ground (ray q θ w σ)) := by
  have hρ : (1 : ℝ) < 1.18 := by norm_num
  apply circleEmptyWithBoundary_of_strict
  rintro z ⟨⟨p, hp⟩, hp_mem, rfl⟩
  simp only [ray, mem_insert_iff, mem_range] at hp_mem
  rcases hp_mem with rfl | ⟨i, hi⟩
  · exact hqR
  · have hp_eq : p = guardRayPt q.1 θ w 1.18 i := (congrArg Prod.fst hi).symm
    rw [hp_eq]
    have ht := ray_step_pos hw hρ i
    have hqsq : r ^ 2 < dist O q.1 ^ 2 := by nlinarith only [hr, hqR]
    have hsq : r ^ 2 < dist O (guardRayPt q.1 θ w 1.18 i) ^ 2 := by
      rw [dist_sq_guardRayPt]
      nlinarith only [hqsq, sq_pos_of_pos ht, mul_pos ht hdot]
    nlinarith only [hr, hsq, dist_nonneg (x := O) (y := guardRayPt q.1 θ w 1.18 i)]

private lemma ground_union (A B : Part) :
    ground (A ∪ B) = ground A ∪ ground B := by
  ext z
  simp [ground, mem_image, mem_union, or_and_right, exists_or]

private lemma ground_range_extra (p : Plan) :
    ground (range p.extra) = range (fun i : Fin 6 => p.W + p.m • extraZ i) := by
  ext z
  constructor
  · rintro ⟨s, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨p.extra i, ⟨i, rfl⟩, rfl⟩

/-! ## 第二部分：三角函数与端点严格包围 -/

private lemma cosW_mem : (99854235 : ℝ) / 10 ^ 8 ≤ cos (-0.054) ∧ cos (-0.054) ≤ 99854236 / 10 ^ 8 := by
  have h := DT.Lean18N.cos_bounds_12 (-0.054)
  unfold DT.Lean18N.cosHi12' DT.Lean18N.cosLo10' at h
  exact ⟨by linarith only [h.1, show (99854235 : ℝ) / 10 ^ 8 ≤
      1 - (-0.054 : ℝ) ^ 2 / 2 + (-0.054) ^ 4 / 24 - (-0.054) ^ 6 / 720 +
      (-0.054) ^ 8 / 40320 - (-0.054) ^ 10 / 3628800 by norm_num],
    by linarith only [h.2, show
      1 - (-0.054 : ℝ) ^ 2 / 2 + (-0.054) ^ 4 / 24 - (-0.054) ^ 6 / 720 +
      (-0.054) ^ 8 / 40320 - (-0.054) ^ 10 / 3628800 + (-0.054) ^ 12 / 479001600 ≤
      99854236 / 10 ^ 8 by norm_num]⟩

private lemma sinW_mem : (-5397376 : ℝ) / 10 ^ 8 ≤ sin (-0.054) ∧ sin (-0.054) ≤ -5397375 / 10 ^ 8 := by
  have h := DT.Lean18N.sin_bounds_11_np (t := -0.054) (by norm_num)
  unfold DT.Lean18N.sinLo11' DT.Lean18N.sinHi11' at h
  exact ⟨by linarith only [h.1, show (-5397376 : ℝ) / 10 ^ 8 ≤
      (-0.054 : ℝ) - (-0.054) ^ 3 / 6 + (-0.054) ^ 5 / 120 - (-0.054) ^ 7 / 5040 +
      (-0.054) ^ 9 / 362880 by norm_num],
    by linarith only [h.2, show
      (-0.054 : ℝ) - (-0.054) ^ 3 / 6 + (-0.054) ^ 5 / 120 - (-0.054) ^ 7 / 5040 +
      (-0.054) ^ 9 / 362880 - (-0.054) ^ 11 / 39916800 ≤ -5397375 / 10 ^ 8 by norm_num]⟩

private lemma cosP_mem : (56447436 : ℝ) / 10 ^ 8 ≤ cos (-0.971) ∧ cos (-0.971) ≤ 56447437 / 10 ^ 8 := by
  have h := DT.Lean18N.cos_bounds_12 (-0.971)
  unfold DT.Lean18N.cosHi12' DT.Lean18N.cosLo10' at h
  exact ⟨by linarith only [h.1, show (56447436 : ℝ) / 10 ^ 8 ≤
      1 - (-0.971 : ℝ) ^ 2 / 2 + (-0.971) ^ 4 / 24 - (-0.971) ^ 6 / 720 +
      (-0.971) ^ 8 / 40320 - (-0.971) ^ 10 / 3628800 by norm_num],
    by linarith only [h.2, show
      1 - (-0.971 : ℝ) ^ 2 / 2 + (-0.971) ^ 4 / 24 - (-0.971) ^ 6 / 720 +
      (-0.971) ^ 8 / 40320 - (-0.971) ^ 10 / 3628800 + (-0.971) ^ 12 / 479001600 ≤
      56447437 / 10 ^ 8 by norm_num]⟩

private lemma sinP_mem : (-82545062 : ℝ) / 10 ^ 8 ≤ sin (-0.971) ∧ sin (-0.971) ≤ -82545060 / 10 ^ 8 := by
  have h := DT.Lean18N.sin_bounds_11_np (t := -0.971) (by norm_num)
  unfold DT.Lean18N.sinLo11' DT.Lean18N.sinHi11' at h
  exact ⟨by linarith only [h.1, show (-82545062 : ℝ) / 10 ^ 8 ≤
      (-0.971 : ℝ) - (-0.971) ^ 3 / 6 + (-0.971) ^ 5 / 120 - (-0.971) ^ 7 / 5040 +
      (-0.971) ^ 9 / 362880 by norm_num],
    by linarith only [h.2, show
      (-0.971 : ℝ) - (-0.971) ^ 3 / 6 + (-0.971) ^ 5 / 120 - (-0.971) ^ 7 / 5040 +
      (-0.971) ^ 9 / 362880 - (-0.971) ^ 11 / 39916800 ≤ -82545060 / 10 ^ 8 by norm_num]⟩

private lemma cosR_mem : (59140195 : ℝ) / 10 ^ 8 ≤ cos (-0.938) ∧ cos (-0.938) ≤ 59140197 / 10 ^ 8 := by
  have h := DT.Lean18N.cos_bounds_12 (-0.938)
  unfold DT.Lean18N.cosHi12' DT.Lean18N.cosLo10' at h
  exact ⟨by linarith only [h.1, show (59140195 : ℝ) / 10 ^ 8 ≤
      1 - (-0.938 : ℝ) ^ 2 / 2 + (-0.938) ^ 4 / 24 - (-0.938) ^ 6 / 720 +
      (-0.938) ^ 8 / 40320 - (-0.938) ^ 10 / 3628800 by norm_num],
    by linarith only [h.2, show
      1 - (-0.938 : ℝ) ^ 2 / 2 + (-0.938) ^ 4 / 24 - (-0.938) ^ 6 / 720 +
      (-0.938) ^ 8 / 40320 - (-0.938) ^ 10 / 3628800 + (-0.938) ^ 12 / 479001600 ≤
      59140197 / 10 ^ 8 by norm_num]⟩

private lemma sinR_mem : (-80637693 : ℝ) / 10 ^ 8 ≤ sin (-0.938) ∧ sin (-0.938) ≤ -80637690 / 10 ^ 8 := by
  have h := DT.Lean18N.sin_bounds_11_np (t := -0.938) (by norm_num)
  unfold DT.Lean18N.sinLo11' DT.Lean18N.sinHi11' at h
  exact ⟨by linarith only [h.1, show (-80637693 : ℝ) / 10 ^ 8 ≤
      (-0.938 : ℝ) - (-0.938) ^ 3 / 6 + (-0.938) ^ 5 / 120 - (-0.938) ^ 7 / 5040 +
      (-0.938) ^ 9 / 362880 by norm_num],
    by linarith only [h.2, show
      (-0.938 : ℝ) - (-0.938) ^ 3 / 6 + (-0.938) ^ 5 / 120 - (-0.938) ^ 7 / 5040 +
      (-0.938) ^ 9 / 362880 - (-0.938) ^ 11 / 39916800 ≤ -80637690 / 10 ^ 8 by norm_num]⟩

/-! ### 三个相切基点与 `p.apexes j` -/

private lemma bot_eq_face_low (p : Plan) : p.face.atAngle p.low = p.bot := by
  have w := p.pars
  have d := ideal_domains p.ideal
  have hx : p.s.x p.G ∈ Icc (-1 : ℝ) 1 := ⟨by linarith only [d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
    d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.le⟩
  have h1 : p.face.atAngle p.low = switchArcPt p.O p.R p.low :=
    DT.Lean15G.switchCircleChart_atAngle p.O p.rpos p.low
  rw [h1]
  unfold switchArcPt Plan.O Plan.R Plan.low Plan.bot swO swR
  rw [p.s.rail_top_eq_stripTop, p.s.rail_bot_eq_stripBot]
  exact DT.switch_entry_B_eq (O := p.s.O) (r := p.s.r) (ξ := p.s.x)
    (G := p.G) (D := p.B) w.hsinB_pos.ne' hx

private lemma W_eq_face_high (p : Plan) : p.face.atAngle p.high = p.W := by
  have h1 : p.face.atAngle p.high = switchArcPt p.O p.R p.high :=
    DT.Lean15G.switchCircleChart_atAngle p.O p.rpos p.high
  rw [h1]; rfl

private lemma T_eq_face_tip (p : Plan) : p.face.atAngle p.tip = p.T := by
  have h1 : p.face.atAngle p.tip = switchArcPt p.O p.R p.tip :=
    DT.Lean15G.switchCircleChart_atAngle p.O p.rpos p.tip
  rw [h1]
  unfold switchArcPt Plan.tip Plan.O Plan.R Plan.T swO switchCenter
  simp

private lemma W_mem_apexes0 (p : Plan) : p.W ∈ p.apexes 0 := by
  refine ⟨p.W, ?_, by simp [Plan.pt, simIter_zero]⟩
  simp only [Plan.ends, arcCorners, mem_insert_iff, mem_singleton_iff]
  exact Or.inr (Or.inl (W_eq_face_high p).symm)

private lemma P_mem_apexes1 (p : Plan) : p.pt 1 p.T ∈ p.apexes 1 := by
  refine ⟨p.T, ?_, rfl⟩
  simp only [Plan.ends, arcCorners, mem_insert_iff, mem_singleton_iff]
  exact Or.inr (Or.inr (T_eq_face_tip p).symm)

private lemma R_mem_apexes2 (p : Plan) : p.pt 2 p.bot ∈ p.apexes 2 := by
  refine ⟨p.bot, ?_, rfl⟩
  simp only [Plan.ends, arcCorners, mem_insert_iff, mem_singleton_iff]
  exact Or.inl (bot_eq_face_low p).symm

private lemma dist_O_W (p : Plan) : dist (p.pt 0 p.O) p.W = p.k ^ 0 * p.R := by
  simp only [Plan.pt, simIter_zero, pow_zero, one_mul]
  rw [← W_eq_face_high p]
  exact p.face.dist_center_atAngle p.high

private lemma dist_O1_P (p : Plan) : dist (p.pt 1 p.O) (p.pt 1 p.T) = p.k ^ 1 * p.R := by
  have hk : 0 ≤ p.k := by linarith only [p.width.1]
  rw [Plan.pt, dist_simIter_eq p.E hk 1, ← T_eq_face_tip p]
  exact congrArg (p.k ^ 1 * ·) (p.face.dist_center_atAngle p.tip)

private lemma dist_O2_R (p : Plan) : dist (p.pt 2 p.O) (p.pt 2 p.bot) = p.k ^ 2 * p.R := by
  have hk : 0 ≤ p.k := by linarith only [p.width.1]
  rw [Plan.pt, dist_simIter_eq p.E hk 2, ← bot_eq_face_low p]
  exact congrArg (p.k ^ 2 * ·) (p.face.dist_center_atAngle p.low)

/-! ### 解包 `p.Bounds` 为显式实数不等式 -/

private lemma unpack_bounds (p : Plan) (b : p.Bounds) :
    ((104694035 : ℝ) / 10 ^ 8 ≤ p.T 0 ∧ p.T 0 ≤ 104694078 / 10 ^ 8) ∧
    ((-7584167 : ℝ) / 10 ^ 8 ≤ p.T 1 ∧ p.T 1 ≤ -7584136 / 10 ^ 8) ∧
    ((106117803 : ℝ) / 10 ^ 8 ≤ p.E 0 ∧ p.E 0 ≤ 106117858 / 10 ^ 8) ∧
    ((-10599023 : ℝ) / 10 ^ 8 ≤ p.E 1 ∧ p.E 1 ≤ -10598971 / 10 ^ 8) ∧
    ((75836 : ℝ) / 10 ^ 8 ≤ p.m ∧ p.m ≤ 75841 / 10 ^ 8) ∧
    ((59134610 : ℝ) / 10 ^ 8 ≤ p.R ∧ p.R ≤ 59134631 / 10 ^ 8) ∧
    ((50901968 : ℝ) / 10 ^ 8 ≤ p.O 0 ∧ p.O 0 ≤ 50902033 / 10 ^ 8) ∧
    ((-32146707 : ℝ) / 10 ^ 8 ≤ p.O 1 ∧ p.O 1 ≤ -32146663 / 10 ^ 8) ∧
    ((106042732 : ℝ) / 10 ^ 8 ≤ p.W 0 ∧ p.W 0 ≤ 106042777 / 10 ^ 8) ∧
    ((-10783167 : ℝ) / 10 ^ 8 ≤ p.W 1 ∧ p.W 1 ≤ -10783133 / 10 ^ 8) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := b.tx; norm_num [QBox.mem, T0Box] at h; exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  · have h := b.ty; norm_num [QBox.mem, T1Box] at h; exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  · have h := b.ex; norm_num [QBox.mem, E0Box] at h; exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  · have h := b.ey; norm_num [QBox.mem, E1Box] at h; exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  · have h := b.mm; norm_num [QBox.mem, mBox] at h; exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  · have h := b.rr; norm_num [QBox.mem, rStarBox] at h; exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  · have h := b.ox; norm_num [QBox.mem, OStar0Box] at h; exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  · have h := b.oy; norm_num [QBox.mem, OStar1Box] at h; exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  · have h := b.wx; norm_num [QBox.mem, W0Box] at h; exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  · have h := b.wy; norm_num [QBox.mem, W1Box] at h; exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

private lemma bot_coords_eq (p : Plan) :
    p.bot 0 = p.O 0 + p.R * cos (p.G - p.B) ∧
    p.bot 1 = p.O 1 + p.R * sin (p.G - p.B) := by
  have hb_eq : p.bot = p.O + p.R • unitVec p.low := by
    rw [← bot_eq_face_low p]
    exact DT.Lean15G.switchCircleChart_atAngle p.O p.rpos p.low
  rw [hb_eq]
  constructor <;> simp [Plan.low, unitVec, vec2]

private lemma angle_GmB_and_bot_mem (p : Plan) (b : p.Bounds) :
    ((54352883 : ℝ) / 10 ^ 8 ≤ cos (p.G - p.B) ∧ cos (p.G - p.B) ≤ 54352898 / 10 ^ 8) ∧
    ((-83939052 : ℝ) / 10 ^ 8 ≤ sin (p.G - p.B) ∧ sin (p.G - p.B) ≤ -83939039 / 10 ^ 8) ∧
    ((83043332 : ℝ) / 10 ^ 8 ≤ p.bot 0 ∧ p.bot 0 ≤ 83043420 / 10 ^ 8) ∧
    ((-81783758 : ℝ) / 10 ^ 8 ≤ p.bot 1 ∧ p.bot 1 ≤ -81783684 / 10 ^ 8) := by
  have tr := ideal_trig_and_x_boxes p.ideal
  have w := p.pars
  have hcosG : (959968205 : ℝ) / 10 ^ 9 ≤ cos p.G ∧ cos p.G ≤ 959968214 / 10 ^ 9 := by
    have h := tr.1; norm_num [QBox.mem, cosGBox] at h; exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  have hsinG : (-280108986 : ℝ) / 10 ^ 9 ≤ sin p.G ∧ sin p.G ≤ -280108960 / 10 ^ 9 := by
    have h := tr.2.1; norm_num [QBox.mem, sinGBox] at h; exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  have hsinB : (653540820 : ℝ) / 10 ^ 9 ≤ sin p.B ∧ sin p.B ≤ 653540841 / 10 ^ 9 := by
    have h := tr.2.2.2.2.1; norm_num [QBox.mem, sinBBox] at h; exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  have hcosB_pos : 0 < cos p.B := cos_pos_of_mem_Ioo ⟨by linarith only [w.hB_pos, pi_pos], w.hB_lt_pi2⟩
  have hcsq : cos p.B ^ 2 = 1 - sin p.B ^ 2 := by linarith only [Real.sin_sq_add_cos_sq p.B]
  have hcosB : (75689124 : ℝ) / 10 ^ 8 ≤ cos p.B ∧ cos p.B ≤ 75689129 / 10 ^ 8 := by
    constructor
    · nlinarith only [hsinB.2, hcosB_pos, hcsq,
        show sin p.B ^ 2 ≤ ((653540841 : ℝ) / 10 ^ 9) ^ 2 by nlinarith only [hsinB.1, hsinB.2]]
    · nlinarith only [hsinB.1, hcosB_pos, hcsq,
        show ((653540820 : ℝ) / 10 ^ 9) ^ 2 ≤ sin p.B ^ 2 by nlinarith only [hsinB.1, hsinB.2]]
  have hcc : (72659150 : ℝ) / 10 ^ 8 ≤ cos p.G * cos p.B ∧ cos p.G * cos p.B ≤ 72659159 / 10 ^ 8 := by
    constructor <;> nlinarith only [hcosG.1, hcosG.2, hcosB.1, hcosB.2]
  have hss : (-18306267 : ℝ) / 10 ^ 8 ≤ sin p.G * sin p.B ∧ sin p.G * sin p.B ≤ -18306261 / 10 ^ 8 := by
    constructor <;> nlinarith only [hsinG.1, hsinG.2, hsinB.1, hsinB.2]
  have hsc : (-21201206 : ℝ) / 10 ^ 8 ≤ sin p.G * cos p.B ∧ sin p.G * cos p.B ≤ -21201200 / 10 ^ 8 := by
    constructor <;> nlinarith only [hsinG.1, hsinG.2, hcosB.1, hcosB.2]
  have hcs : (62737839 : ℝ) / 10 ^ 8 ≤ cos p.G * sin p.B ∧ cos p.G * sin p.B ≤ 62737845 / 10 ^ 8 := by
    constructor <;> nlinarith only [hcosG.1, hcosG.2, hsinB.1, hsinB.2]
  have hcosGmB : (54352883 : ℝ) / 10 ^ 8 ≤ cos (p.G - p.B) ∧ cos (p.G - p.B) ≤ 54352898 / 10 ^ 8 := by
    rw [Real.cos_sub]; exact ⟨by linarith only [hcc.1, hss.1], by linarith only [hcc.2, hss.2]⟩
  have hsinGmB : (-83939052 : ℝ) / 10 ^ 8 ≤ sin (p.G - p.B) ∧ sin (p.G - p.B) ≤ -83939039 / 10 ^ 8 := by
    rw [Real.sin_sub]; exact ⟨by linarith only [hsc.1, hcs.2], by linarith only [hsc.2, hcs.1]⟩
  have ub := unpack_bounds p b
  have hR := ub.2.2.2.2.2.1
  have hO0 := ub.2.2.2.2.2.2.1
  have hO1 := ub.2.2.2.2.2.2.2.1
  have hbc := bot_coords_eq p
  have hB0 : (83043332 : ℝ) / 10 ^ 8 ≤ p.bot 0 ∧ p.bot 0 ≤ 83043420 / 10 ^ 8 := by
    rw [hbc.1]; constructor <;> nlinarith only [hO0.1, hO0.2, hR.1, hR.2, hcosGmB.1, hcosGmB.2]
  have hB1 : (-81783758 : ℝ) / 10 ^ 8 ≤ p.bot 1 ∧ p.bot 1 ≤ -81783684 / 10 ^ 8 := by
    rw [hbc.2]; constructor <;> nlinarith only [hO1.1, hO1.2, hR.1, hR.2, hsinGmB.1, hsinGmB.2]
  exact ⟨hcosGmB, hsinGmB, hB0, hB1⟩

/-- 由 `b.diff`、`b.mm`、`b.rr` 推出 `‖E - O‖² - R² > 1616 / 10^6`。 -/
private lemma A_EO_lb (p : Plan) (b : p.Bounds) :
    (1616 : ℝ) / 10 ^ 6 < (p.E 0 - p.O 0) ^ 2 + (p.E 1 - p.O 1) ^ 2 - p.R ^ 2 := by
  have hd : dist p.E p.O - p.R > 1.80 * p.m := b.diff
  have ub := unpack_bounds p b
  have hm := ub.2.2.2.2.1.1
  have hR := ub.2.2.2.2.2.1.1
  have hfac : dist p.E p.O ^ 2 - p.R ^ 2 = (dist p.E p.O - p.R) * (dist p.E p.O + p.R) := by ring
  rw [← dist_sq_eq_coords, hfac]
  have h1 : (1.80 : ℝ) * (75836 / 10 ^ 8) < dist p.E p.O - p.R := by linarith only [hd, hm]
  have h2 : (2 : ℝ) * (59134610 / 10 ^ 8) + 1.80 * (75836 / 10 ^ 8) < dist p.E p.O + p.R := by
    linarith only [hd, hm, hR]
  nlinarith only [h1, h2]

/-! ### `extraZ` 坐标展开 -/

private lemma extraZ_coord_eq (i : Fin 6) :
    (i = 0 ∧ extraZ i 0 = 1.125559 ∧ extraZ i 1 = 0.475346) ∨
    (i = 1 ∧ extraZ i 0 = 1.962016 ∧ extraZ i 1 = -0.124644) ∨
    (i = 2 ∧ extraZ i 0 = 2.59174 ∧ extraZ i 1 = 0.751475) ∨
    (i = 3 ∧ extraZ i 0 = 3.333759 ∧ extraZ i 1 = -1.292054) ∨
    (i = 4 ∧ extraZ i 0 = 0.751379 ∧ extraZ i 1 = 0.321784) ∨
    (i = 5 ∧ extraZ i 0 = 6 ∧ extraZ i 1 = 0.12) := by
  fin_cases i
  · exact Or.inl ⟨rfl, by simp [extraZ, List.getD, vec2], by simp [extraZ, List.getD, vec2]⟩
  · exact Or.inr (Or.inl ⟨rfl, by simp [extraZ, List.getD, vec2], by simp [extraZ, List.getD, vec2]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, by simp [extraZ, List.getD, vec2], by simp [extraZ, List.getD, vec2]⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by simp [extraZ, List.getD, vec2], by simp [extraZ, List.getD, vec2]⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by simp [extraZ, List.getD, vec2], by simp [extraZ, List.getD, vec2]⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by simp [extraZ, List.getD, vec2], by simp [extraZ, List.getD, vec2]⟩))))

private lemma extraZ_box (i : Fin 6) :
    (0.75 : ℝ) ≤ extraZ i 0 ∧ extraZ i 0 ≤ 6.0 ∧
    (-1.3 : ℝ) ≤ extraZ i 1 ∧ extraZ i 1 ≤ 0.76 := by
  rcases extraZ_coord_eq i with ⟨_, hx, hy⟩ | ⟨_, hx, hy⟩ | ⟨_, hx, hy⟩ |
    ⟨_, hx, hy⟩ | ⟨_, hx, hy⟩ | ⟨_, hx, hy⟩ <;> rw [hx, hy] <;> norm_num

/-! ## 第三部分：圆 0（`p.touch 0 (ground p.inner)`） -/

private lemma rw0_touch0 (p : Plan) (b : p.Bounds) : p.touch 0 (ground p.rw0) := by
  unfold Plan.touch Plan.rw0
  have ub := unpack_bounds p b
  have hW0 := ub.2.2.2.2.2.2.2.2.1; have hW1 := ub.2.2.2.2.2.2.2.2.2
  have hO0 := ub.2.2.2.2.2.2.1; have hO1 := ub.2.2.2.2.2.2.2.1
  have hc := cosW_mem; have hs := sinW_mem
  refine circleEmptyWithBoundary_ray_of_apex (by simp [p.rpos.le]) (W_mem_apexes0 p) (dist_O_W p)
    (by linarith only [b.ml]) ?_
  change 0 < (p.W 0 - p.O 0) * cos (-0.054) + (p.W 1 - p.O 1) * sin (-0.054)
  have h1 : (0.55 : ℝ) < (p.W 0 - p.O 0) * cos (-0.054) := by
    nlinarith only [hW0.1, hO0.2, hc.1]
  have h2 : (-0.02 : ℝ) < (p.W 1 - p.O 1) * sin (-0.054) := by
    nlinarith only [hW1.1, hW1.2, hO1.1, hO1.2, hs.1, hs.2]
  linarith only [h1, h2]

private lemma rp0_clear0 (p : Plan) (b : p.Bounds) : p.touch 0 (ground p.rp0) := by
  unfold Plan.touch Plan.rp0
  have ub := unpack_bounds p b
  have hT0 := ub.1; have hT1 := ub.2.1
  have hE0 := ub.2.2.1; have hE1 := ub.2.2.2.1
  have hO0 := ub.2.2.2.2.2.2.1; have hO1 := ub.2.2.2.2.2.2.2.1
  have hk := p.width; have hA := A_EO_lb p b
  have hc := cosP_mem; have hs := sinP_mem
  have hp1 := simIter_one_coord p.E p.k p.T
  have hsq : (p.k ^ 0 * p.R) ^ 2 < dist (p.pt 0 p.O) (p.pt 1 p.T) ^ 2 := by
    simp only [Plan.pt, simIter_zero, pow_zero, one_mul]
    rw [dist_sq_eq_coords, hp1.1, hp1.2]
    have hexp :
        (p.O 0 - (p.E 0 + p.k * (p.T 0 - p.E 0))) ^ 2 +
        (p.O 1 - (p.E 1 - p.k * (p.T 1 - p.E 1))) ^ 2 - p.R ^ 2 =
        ((p.E 0 - p.O 0) ^ 2 + (p.E 1 - p.O 1) ^ 2 - p.R ^ 2) +
        2 * p.k * ((p.T 0 - p.E 0) * (p.E 0 - p.O 0) - (p.T 1 - p.E 1) * (p.E 1 - p.O 1)) +
        p.k ^ 2 * ((p.T 0 - p.E 0) ^ 2 + (p.T 1 - p.E 1) ^ 2) := by ring
    have ht0 : (-0.0143 : ℝ) ≤ p.T 0 - p.E 0 := by linarith only [hT0.1, hE0.2]
    have ht1 : p.T 1 - p.E 1 ≤ 0.0302 := by linarith only [hT1.2, hE1.1]
    have heo0 : p.E 0 - p.O 0 ≤ 0.553 := by linarith only [hE0.2, hO0.1]
    have heo1 : p.E 1 - p.O 1 ≤ 0.216 := by linarith only [hE1.2, hO1.1]
    have heo0_nn : 0 ≤ p.E 0 - p.O 0 := by linarith only [hE0.1, hO0.2]
    have heo1_nn : 0 ≤ p.E 1 - p.O 1 := by linarith only [hE1.1, hO1.2]
    have hp_a : -0.0143 * 0.553 ≤ (p.T 0 - p.E 0) * (p.E 0 - p.O 0) := by
      nlinarith only [ht0, heo0, heo0_nn]
    have hp_b : (p.T 1 - p.E 1) * (p.E 1 - p.O 1) ≤ 0.0302 * 0.216 := by
      nlinarith only [ht1, heo1, heo1_nn]
    have hbnd : (-0.029 : ℝ) ≤ 2 * ((p.T 0 - p.E 0) * (p.E 0 - p.O 0) - (p.T 1 - p.E 1) * (p.E 1 - p.O 1)) := by
      linarith only [hp_a, hp_b]
    have hnn : 0 ≤ p.k ^ 2 * ((p.T 0 - p.E 0) ^ 2 + (p.T 1 - p.E 1) ^ 2) := by positivity
    nlinarith only [hexp, hA, hbnd, hnn, hk.1, hk.2]
  have hgt : p.k ^ 0 * p.R < dist (p.pt 0 p.O) (p.pt 1 p.T) := by
    nlinarith only [hsq, dist_nonneg (x := p.pt 0 p.O) (y := p.pt 1 p.T), p.rpos]
  refine circleEmptyWithBoundary_ray_of_strict (by simp [p.rpos.le]) hgt (by linarith only [b.ml]) ?_
  change 0 < (p.pt 1 p.T 0 - p.O 0) * cos (-0.971) + (p.pt 1 p.T 1 - p.O 1) * sin (-0.971)
  simp only [Plan.pt]
  rw [hp1.1, hp1.2]
  have hx : (0.55 : ℝ) < p.E 0 + p.k * (p.T 0 - p.E 0) - p.O 0 := by
    nlinarith only [hE0.1, hE0.2, hT0.1, hO0.2, hk.1, hk.2]
  have hy : p.E 1 - p.k * (p.T 1 - p.E 1) - p.O 1 < 0.216 := by
    nlinarith only [hE1.1, hE1.2, hT1.1, hO1.1, hk.1, hk.2]
  have h1 : (0.55 : ℝ) * 0.56 < (p.E 0 + p.k * (p.T 0 - p.E 0) - p.O 0) * cos (-0.971) := by
    nlinarith only [hx, hc.1]
  have h2 : (-0.83 : ℝ) * 0.216 < (p.E 1 - p.k * (p.T 1 - p.E 1) - p.O 1) * sin (-0.971) := by
    nlinarith only [hy, hs.1, hs.2]
  linarith only [h1, h2]

private lemma rr0_clear0 (p : Plan) (b : p.Bounds) : p.touch 0 (ground p.rr0) := by
  unfold Plan.touch Plan.rr0
  have ub := unpack_bounds p b
  have bb := angle_GmB_and_bot_mem p b
  have hB0 := bb.2.2.1; have hB1 := bb.2.2.2
  have hE0 := ub.2.2.1; have hE1 := ub.2.2.2.1
  have hO0 := ub.2.2.2.2.2.2.1; have hO1 := ub.2.2.2.2.2.2.2.1
  have hk := p.width; have hA := A_EO_lb p b
  have hc := cosR_mem; have hs := sinR_mem
  have hp2 := simIter_two_coord p.E p.k p.bot
  have hk2_pos : 0 < p.k ^ 2 := sq_pos_of_pos (by linarith only [hk.1])
  have hk2_hi : p.k ^ 2 < 0.001444 := by nlinarith only [hk.1, hk.2]
  have hsq : (p.k ^ 0 * p.R) ^ 2 < dist (p.pt 0 p.O) (p.pt 2 p.bot) ^ 2 := by
    simp only [Plan.pt, simIter_zero, pow_zero, one_mul]
    rw [dist_sq_eq_coords, hp2.1, hp2.2]
    have hexp :
        (p.O 0 - (p.E 0 + p.k ^ 2 * (p.bot 0 - p.E 0))) ^ 2 +
        (p.O 1 - (p.E 1 + p.k ^ 2 * (p.bot 1 - p.E 1))) ^ 2 - p.R ^ 2 =
        ((p.E 0 - p.O 0) ^ 2 + (p.E 1 - p.O 1) ^ 2 - p.R ^ 2) +
        2 * p.k ^ 2 * ((p.bot 0 - p.E 0) * (p.E 0 - p.O 0) + (p.bot 1 - p.E 1) * (p.E 1 - p.O 1)) +
        (p.k ^ 2) ^ 2 * ((p.bot 0 - p.E 0) ^ 2 + (p.bot 1 - p.E 1) ^ 2) := by ring
    have hbe0 : (-0.231 : ℝ) ≤ p.bot 0 - p.E 0 := by linarith only [hB0.1, hE0.2]
    have hbe1 : (-0.712 : ℝ) ≤ p.bot 1 - p.E 1 := by linarith only [hB1.1, hE1.2]
    have heo0_nn : 0 ≤ p.E 0 - p.O 0 := by linarith only [hE0.1, hO0.2]
    have heo1_nn : 0 ≤ p.E 1 - p.O 1 := by linarith only [hE1.1, hO1.2]
    have heo0 : p.E 0 - p.O 0 ≤ 0.553 := by linarith only [hE0.2, hO0.1]
    have heo1 : p.E 1 - p.O 1 ≤ 0.216 := by linarith only [hE1.2, hO1.1]
    have hpa : -0.231 * 0.553 ≤ (p.bot 0 - p.E 0) * (p.E 0 - p.O 0) := by
      nlinarith only [hbe0, heo0, heo0_nn]
    have hpb : -0.712 * 0.216 ≤ (p.bot 1 - p.E 1) * (p.E 1 - p.O 1) := by
      nlinarith only [hbe1, heo1, heo1_nn]
    have hbnd : (-0.6 : ℝ) ≤ 2 * ((p.bot 0 - p.E 0) * (p.E 0 - p.O 0) + (p.bot 1 - p.E 1) * (p.E 1 - p.O 1)) := by
      linarith only [hpa, hpb]
    have hnn : 0 ≤ (p.k ^ 2) ^ 2 * ((p.bot 0 - p.E 0) ^ 2 + (p.bot 1 - p.E 1) ^ 2) := by positivity
    nlinarith only [hexp, hA, hbnd, hnn, hk2_pos, hk2_hi]
  have hgt : p.k ^ 0 * p.R < dist (p.pt 0 p.O) (p.pt 2 p.bot) := by
    nlinarith only [hsq, dist_nonneg (x := p.pt 0 p.O) (y := p.pt 2 p.bot), p.rpos]
  refine circleEmptyWithBoundary_ray_of_strict (by simp [p.rpos.le]) hgt (by linarith only [b.ml]) ?_
  change 0 < (p.pt 2 p.bot 0 - p.O 0) * cos (-0.938) + (p.pt 2 p.bot 1 - p.O 1) * sin (-0.938)
  simp only [Plan.pt]
  rw [hp2.1, hp2.2]
  have hx : (0.55 : ℝ) < p.E 0 + p.k ^ 2 * (p.bot 0 - p.E 0) - p.O 0 := by
    nlinarith only [hE0.1, hE0.2, hB0.1, hO0.2, hk2_pos, hk2_hi]
  have hy : p.E 1 + p.k ^ 2 * (p.bot 1 - p.E 1) - p.O 1 < 0.216 := by
    nlinarith only [hE1.1, hE1.2, hB1.2, hO1.1, hk2_pos, hk2_hi]
  have h1 : (0.55 : ℝ) * 0.59 < (p.E 0 + p.k ^ 2 * (p.bot 0 - p.E 0) - p.O 0) * cos (-0.938) := by
    nlinarith only [hx, hc.1]
  have h2 : (-0.81 : ℝ) * 0.216 < (p.E 1 + p.k ^ 2 * (p.bot 1 - p.E 1) - p.O 1) * sin (-0.938) := by
    nlinarith only [hy, hs.1, hs.2]
  linarith only [h1, h2]

private lemma extra_clear0 (p : Plan) (b : p.Bounds) : p.touch 0 (ground (range p.extra)) := by
  unfold Plan.touch
  rw [ground_range_extra]
  apply circleEmptyWithBoundary_of_strict
  rintro z ⟨i, rfl⟩
  have hW_dist : dist p.O p.W = p.R := by simpa [Plan.pt, simIter_zero] using dist_O_W p
  have hW_sq : (p.W 0 - p.O 0) ^ 2 + (p.W 1 - p.O 1) ^ 2 = p.R ^ 2 := by
    have := dist_sq_eq_coords p.O p.W
    rw [hW_dist] at this
    linarith only [this]
  have ub := unpack_bounds p b
  have hm := ub.2.2.2.2.1
  have hO0 := ub.2.2.2.2.2.2.1; have hO1 := ub.2.2.2.2.2.2.2.1
  have hW0 := ub.2.2.2.2.2.2.2.2.1; have hW1 := ub.2.2.2.2.2.2.2.2.2
  have hwo0 : (0.55 : ℝ) < p.W 0 - p.O 0 := by linarith only [hW0.1, hO0.2]
  have hwo1 : (0.21 : ℝ) < p.W 1 - p.O 1 ∧ p.W 1 - p.O 1 < 0.22 := by
    exact ⟨by linarith only [hW1.1, hO1.2], by linarith only [hW1.2, hO1.1]⟩
  have hz := extraZ_box i
  have hpos : 0 < extraZ i 0 * (p.W 0 - p.O 0) + extraZ i 1 * (p.W 1 - p.O 1) := by
    have h1 : (0.75 : ℝ) * 0.55 < extraZ i 0 * (p.W 0 - p.O 0) := by
      nlinarith only [hz.1, hwo0]
    have h2 : (-1.3 : ℝ) * 0.22 ≤ extraZ i 1 * (p.W 1 - p.O 1) := by
      nlinarith only [hz.2.2.1, hwo1.1, hwo1.2]
    linarith only [h1, h2]
  have hsq : (p.k ^ 0 * p.R) ^ 2 < dist (p.pt 0 p.O) (p.W + p.m • extraZ i) ^ 2 := by
    simp only [Plan.pt, simIter_zero, pow_zero, one_mul]
    rw [dist_sq_eq_coords]
    have hexp :
        (p.O 0 - (p.W + p.m • extraZ i) 0) ^ 2 + (p.O 1 - (p.W + p.m • extraZ i) 1) ^ 2 - p.R ^ 2 =
        2 * p.m * (extraZ i 0 * (p.W 0 - p.O 0) + extraZ i 1 * (p.W 1 - p.O 1)) +
        p.m ^ 2 * (extraZ i 0 ^ 2 + extraZ i 1 ^ 2) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith only [hW_sq]
    have hnn : 0 ≤ p.m ^ 2 * (extraZ i 0 ^ 2 + extraZ i 1 ^ 2) := by positivity
    nlinarith only [hexp, hpos, hnn, b.ml]
  nlinarith only [hsq, dist_nonneg (x := p.pt 0 p.O) (y := p.W + p.m • extraZ i), p.rpos]

/-- 圆 0 对 `ground p.inner` 的完整空圆与边界接触定位。 -/
theorem touch_zero_inner (p : Plan) (b : p.Bounds) : p.touch 0 (ground p.inner) := by
  unfold Plan.touch Plan.inner
  rw [ground_union, ground_union, ground_union]
  exact circleEmptyWithBoundary_union
    (circleEmptyWithBoundary_union
      (circleEmptyWithBoundary_union (rw0_touch0 p b) (rp0_clear0 p b))
      (rr0_clear0 p b))
    (extra_clear0 p b)

/-! ## 第四部分：圆 1（`p.touch 1 (ground p.inner)`） -/

private lemma rw0_clear1 (p : Plan) (b : p.Bounds) : p.touch 1 (ground p.rw0) := by
  unfold Plan.touch Plan.rw0
  have ub := unpack_bounds p b
  have hE0 := ub.2.2.1; have hE1 := ub.2.2.2.1
  have hO0 := ub.2.2.2.2.2.2.1; have hO1 := ub.2.2.2.2.2.2.2.1
  have hW0 := ub.2.2.2.2.2.2.2.2.1; have hW1 := ub.2.2.2.2.2.2.2.2.2
  have hk := p.width; have hA := A_EO_lb p b
  have hc := cosW_mem; have hs := sinW_mem
  have hp1O := simIter_one_coord p.E p.k p.O
  have hwe0 : (-752 : ℝ) / 10 ^ 6 ≤ p.W 0 - p.E 0 ∧ p.W 0 - p.E 0 ≤ -750 / 10 ^ 6 :=
    ⟨by linarith only [hW0.1, hE0.2], by linarith only [hW0.2, hE0.1]⟩
  have hwe1 : (-1842 : ℝ) / 10 ^ 6 ≤ p.W 1 - p.E 1 ∧ p.W 1 - p.E 1 ≤ -1841 / 10 ^ 6 :=
    ⟨by linarith only [hW1.1, hE1.2], by linarith only [hW1.2, hE1.1]⟩
  have heo0 : (552 : ℝ) / 10 ^ 3 ≤ p.E 0 - p.O 0 ∧ p.E 0 - p.O 0 ≤ 553 / 10 ^ 3 :=
    ⟨by linarith only [hE0.1, hO0.2], by linarith only [hE0.2, hO0.1]⟩
  have heo1 : (215 : ℝ) / 10 ^ 3 ≤ p.E 1 - p.O 1 ∧ p.E 1 - p.O 1 ≤ 216 / 10 ^ 3 :=
    ⟨by linarith only [hE1.1, hO1.2], by linarith only [hE1.2, hO1.1]⟩
  have hsq : (p.k ^ 1 * p.R) ^ 2 < dist (p.pt 1 p.O) p.W ^ 2 := by
    rw [dist_sq_eq_coords]
    simp only [Plan.pt, pow_one, hp1O.1, hp1O.2]
    have hexp :
        ((p.E 0 + p.k * (p.O 0 - p.E 0)) - p.W 0) ^ 2 +
        ((p.E 1 - p.k * (p.O 1 - p.E 1)) - p.W 1) ^ 2 - (p.k * p.R) ^ 2 =
        p.k ^ 2 * ((p.E 0 - p.O 0) ^ 2 + (p.E 1 - p.O 1) ^ 2 - p.R ^ 2) +
        2 * p.k * ((p.W 0 - p.E 0) * (p.E 0 - p.O 0) - (p.W 1 - p.E 1) * (p.E 1 - p.O 1)) +
        ((p.W 0 - p.E 0) ^ 2 + (p.W 1 - p.E 1) ^ 2) := by ring
    have hpa : (-752 : ℝ) / 10 ^ 6 * (553 / 10 ^ 3) ≤ (p.W 0 - p.E 0) * (p.E 0 - p.O 0) := by
      nlinarith only [hwe0.1, heo0.1, heo0.2]
    have hpb : (p.W 1 - p.E 1) * (p.E 1 - p.O 1) ≤ (-1841 : ℝ) / 10 ^ 6 * (215 / 10 ^ 3) := by
      nlinarith only [hwe1.2, heo1.1, heo1.2]
    have hB_lb : (-41 : ℝ) / 10 ^ 6 ≤
        2 * ((p.W 0 - p.E 0) * (p.E 0 - p.O 0) - (p.W 1 - p.E 1) * (p.E 1 - p.O 1)) := by
      linarith only [hpa, hpb]
    have hC_lb : (395 : ℝ) / 10 ^ 8 ≤ (p.W 0 - p.E 0) ^ 2 + (p.W 1 - p.E 1) ^ 2 := by
      nlinarith only [hwe0.2, hwe1.2]
    have hk2_lb : (0.036 : ℝ) ^ 2 < p.k ^ 2 := by nlinarith only [hk.1]
    have hAk2 : (1616 : ℝ) / 10 ^ 6 * (0.036 ^ 2) <
        p.k ^ 2 * ((p.E 0 - p.O 0) ^ 2 + (p.E 1 - p.O 1) ^ 2 - p.R ^ 2) := by
      nlinarith only [hk2_lb, hA]
    nlinarith only [hexp, hAk2, hB_lb, hC_lb, hk.1, hk.2]
  have hgt : p.k ^ 1 * p.R < dist (p.pt 1 p.O) p.W := by
    have hr1 : 0 < p.k ^ 1 * p.R := by rw [pow_one]; exact mul_pos (by linarith only [hk.1]) p.rpos
    nlinarith only [hsq, dist_nonneg (x := p.pt 1 p.O) (y := p.W), hr1]
  refine circleEmptyWithBoundary_ray_of_strict
    (mul_nonneg (pow_nonneg (by linarith only [hk.1]) 1) p.rpos.le) hgt (by linarith only [b.ml]) ?_
  change 0 < (p.W 0 - p.pt 1 p.O 0) * cos (-0.054) + (p.W 1 - p.pt 1 p.O 1) * sin (-0.054)
  simp only [Plan.pt, hp1O.1, hp1O.2]
  have hx : (0.019 : ℝ) < p.W 0 - (p.E 0 + p.k * (p.O 0 - p.E 0)) := by
    nlinarith only [hwe0.1, heo0.1, hk.1]
  have hy : p.W 1 - (p.E 1 - p.k * (p.O 1 - p.E 1)) < 0 := by
    nlinarith only [hwe1.2, heo1.1, hk.1]
  have h1 : (0.019 : ℝ) * 0.99 < (p.W 0 - (p.E 0 + p.k * (p.O 0 - p.E 0))) * cos (-0.054) := by
    nlinarith only [hx, hc.1]
  have h2 : 0 < (p.W 1 - (p.E 1 - p.k * (p.O 1 - p.E 1))) * sin (-0.054) := by
    nlinarith only [hy, hs.2]
  linarith only [h1, h2]

private lemma rp0_touch1 (p : Plan) (b : p.Bounds) : p.touch 1 (ground p.rp0) := by
  unfold Plan.touch Plan.rp0
  have ub := unpack_bounds p b
  have hT0 := ub.1; have hT1 := ub.2.1
  have hO0 := ub.2.2.2.2.2.2.1; have hO1 := ub.2.2.2.2.2.2.2.1
  have hk := p.width
  have hc := cosP_mem; have hs := sinP_mem
  have hp1O := simIter_one_coord p.E p.k p.O
  have hp1T := simIter_one_coord p.E p.k p.T
  refine circleEmptyWithBoundary_ray_of_apex
    (mul_nonneg (pow_nonneg (by linarith only [hk.1]) 1) p.rpos.le) (P_mem_apexes1 p) (dist_O1_P p)
    (by linarith only [b.ml]) ?_
  change 0 < (p.pt 1 p.T 0 - p.pt 1 p.O 0) * cos (-0.971) + (p.pt 1 p.T 1 - p.pt 1 p.O 1) * sin (-0.971)
  simp only [Plan.pt, hp1O.1, hp1O.2, hp1T.1, hp1T.2]
  have hfac :
      ((p.E 0 + p.k * (p.T 0 - p.E 0)) - (p.E 0 + p.k * (p.O 0 - p.E 0))) * cos (-0.971) +
      ((p.E 1 - p.k * (p.T 1 - p.E 1)) - (p.E 1 - p.k * (p.O 1 - p.E 1))) * sin (-0.971) =
      p.k * ((p.T 0 - p.O 0) * cos (-0.971) - (p.T 1 - p.O 1) * sin (-0.971)) := by ring
  rw [hfac]
  apply mul_pos (by linarith only [hk.1])
  have h1 : (0.53 : ℝ) * 0.56 < (p.T 0 - p.O 0) * cos (-0.971) := by
    nlinarith only [hT0.1, hO0.2, hc.1]
  have h2 : (0.24 : ℝ) * (-0.82) < -((p.T 1 - p.O 1) * sin (-0.971)) := by
    nlinarith only [hT1.1, hO1.2, hs.2]
  linarith only [h1, h2]

private lemma rr0_clear1 (p : Plan) (b : p.Bounds) : p.touch 1 (ground p.rr0) := by
  unfold Plan.touch Plan.rr0
  have ub := unpack_bounds p b
  have bb := angle_GmB_and_bot_mem p b
  have hB0 := bb.2.2.1; have hB1 := bb.2.2.2
  have hE0 := ub.2.2.1; have hE1 := ub.2.2.2.1
  have hO0 := ub.2.2.2.2.2.2.1; have hO1 := ub.2.2.2.2.2.2.2.1
  have hk := p.width; have hA := A_EO_lb p b
  have hc := cosR_mem; have hs := sinR_mem
  have hp1O := simIter_one_coord p.E p.k p.O
  have hp2B := simIter_two_coord p.E p.k p.bot
  have hsq : (p.k ^ 1 * p.R) ^ 2 < dist (p.pt 1 p.O) (p.pt 2 p.bot) ^ 2 := by
    rw [dist_sq_eq_coords]
    simp only [Plan.pt, pow_one, hp1O.1, hp1O.2, hp2B.1, hp2B.2]
    have hfac :
        ((p.E 0 + p.k * (p.O 0 - p.E 0)) - (p.E 0 + p.k ^ 2 * (p.bot 0 - p.E 0))) ^ 2 +
        ((p.E 1 - p.k * (p.O 1 - p.E 1)) - (p.E 1 + p.k ^ 2 * (p.bot 1 - p.E 1))) ^ 2 - (p.k * p.R) ^ 2 =
        p.k ^ 2 * (
          ((p.E 0 - p.O 0) ^ 2 + (p.E 1 - p.O 1) ^ 2 - p.R ^ 2) +
          2 * p.k * ((p.bot 0 - p.E 0) * (p.E 0 - p.O 0) - (p.bot 1 - p.E 1) * (p.E 1 - p.O 1)) +
          p.k ^ 2 * ((p.bot 0 - p.E 0) ^ 2 + (p.bot 1 - p.E 1) ^ 2)) := by ring
    have hpa : (-0.231 : ℝ) * 0.553 ≤ (p.bot 0 - p.E 0) * (p.E 0 - p.O 0) := by
      nlinarith only [hB0.1, hE0.1, hE0.2, hO0.1, hO0.2]
    have hpb : (p.bot 1 - p.E 1) * (p.E 1 - p.O 1) ≤ (-0.711 : ℝ) * 0.215 := by
      nlinarith only [hB1.2, hE1.1, hE1.2, hO1.1, hO1.2]
    have hpos_b : 0 < (p.bot 0 - p.E 0) * (p.E 0 - p.O 0) - (p.bot 1 - p.E 1) * (p.E 1 - p.O 1) := by
      linarith only [hpa, hpb]
    have hnn_c : 0 ≤ p.k ^ 2 * ((p.bot 0 - p.E 0) ^ 2 + (p.bot 1 - p.E 1) ^ 2) := by positivity
    have hinner : 0 <
        ((p.E 0 - p.O 0) ^ 2 + (p.E 1 - p.O 1) ^ 2 - p.R ^ 2) +
        2 * p.k * ((p.bot 0 - p.E 0) * (p.E 0 - p.O 0) - (p.bot 1 - p.E 1) * (p.E 1 - p.O 1)) +
        p.k ^ 2 * ((p.bot 0 - p.E 0) ^ 2 + (p.bot 1 - p.E 1) ^ 2) := by
      nlinarith only [hA, hpos_b, hnn_c, hk.1]
    nlinarith only [hfac, hinner, sq_pos_of_pos (show 0 < p.k by linarith only [hk.1])]
  have hgt : p.k ^ 1 * p.R < dist (p.pt 1 p.O) (p.pt 2 p.bot) := by
    have hr1 : 0 < p.k ^ 1 * p.R := by rw [pow_one]; exact mul_pos (by linarith only [hk.1]) p.rpos
    nlinarith only [hsq, dist_nonneg (x := p.pt 1 p.O) (y := p.pt 2 p.bot), hr1]
  refine circleEmptyWithBoundary_ray_of_strict
    (mul_nonneg (pow_nonneg (by linarith only [hk.1]) 1) p.rpos.le) hgt (by linarith only [b.ml]) ?_
  change 0 < (p.pt 2 p.bot 0 - p.pt 1 p.O 0) * cos (-0.938) + (p.pt 2 p.bot 1 - p.pt 1 p.O 1) * sin (-0.938)
  simp only [Plan.pt, hp1O.1, hp1O.2, hp2B.1, hp2B.2]
  have hfac :
      ((p.E 0 + p.k ^ 2 * (p.bot 0 - p.E 0)) - (p.E 0 + p.k * (p.O 0 - p.E 0))) * cos (-0.938) +
      ((p.E 1 + p.k ^ 2 * (p.bot 1 - p.E 1)) - (p.E 1 - p.k * (p.O 1 - p.E 1))) * sin (-0.938) =
      p.k * (((p.E 0 - p.O 0) + p.k * (p.bot 0 - p.E 0)) * cos (-0.938) +
             ((p.O 1 - p.E 1) + p.k * (p.bot 1 - p.E 1)) * sin (-0.938)) := by ring
  rw [hfac]
  apply mul_pos (by linarith only [hk.1])
  have hx : (0.54 : ℝ) < (p.E 0 - p.O 0) + p.k * (p.bot 0 - p.E 0) := by
    nlinarith only [hE0.1, hE0.2, hO0.2, hB0.1, hk.1, hk.2]
  have hy : (p.O 1 - p.E 1) + p.k * (p.bot 1 - p.E 1) < -0.21 := by
    nlinarith only [hE1.1, hE1.2, hO1.2, hB1.2, hk.1]
  have h1 : (0.54 : ℝ) * 0.59 < ((p.E 0 - p.O 0) + p.k * (p.bot 0 - p.E 0)) * cos (-0.938) := by
    nlinarith only [hx, hc.1]
  have h2 : 0 < ((p.O 1 - p.E 1) + p.k * (p.bot 1 - p.E 1)) * sin (-0.938) := by
    nlinarith only [hy, hs.2]
  linarith only [h1, h2]

private lemma extra_clear1 (p : Plan) (b : p.Bounds) : p.touch 1 (ground (range p.extra)) := by
  unfold Plan.touch
  rw [ground_range_extra]
  apply circleEmptyWithBoundary_of_strict
  rintro z ⟨i, rfl⟩
  have ub := unpack_bounds p b
  have hE0 := ub.2.2.1; have hE1 := ub.2.2.2.1
  have hm := ub.2.2.2.2.1
  have hO0 := ub.2.2.2.2.2.2.1; have hO1 := ub.2.2.2.2.2.2.2.1
  have hW0 := ub.2.2.2.2.2.2.2.2.1; have hW1 := ub.2.2.2.2.2.2.2.2.2
  have hk := p.width; have hA := A_EO_lb p b
  have hp1O := simIter_one_coord p.E p.k p.O
  have hwe0 : (-752 : ℝ) / 10 ^ 6 ≤ p.W 0 - p.E 0 ∧ p.W 0 - p.E 0 ≤ -750 / 10 ^ 6 :=
    ⟨by linarith only [hW0.1, hE0.2], by linarith only [hW0.2, hE0.1]⟩
  have hwe1 : (-1842 : ℝ) / 10 ^ 6 ≤ p.W 1 - p.E 1 ∧ p.W 1 - p.E 1 ≤ -1841 / 10 ^ 6 :=
    ⟨by linarith only [hW1.1, hE1.2], by linarith only [hW1.2, hE1.1]⟩
  have heo0 : (552 : ℝ) / 10 ^ 3 ≤ p.E 0 - p.O 0 ∧ p.E 0 - p.O 0 ≤ 553 / 10 ^ 3 :=
    ⟨by linarith only [hE0.1, hO0.2], by linarith only [hE0.2, hO0.1]⟩
  have heo1 : (215 : ℝ) / 10 ^ 3 ≤ p.E 1 - p.O 1 ∧ p.E 1 - p.O 1 ≤ 216 / 10 ^ 3 :=
    ⟨by linarith only [hE1.1, hO1.2], by linarith only [hE1.2, hO1.1]⟩
  have hz := extraZ_box i
  set qx := p.W 0 + p.m * extraZ i 0 - p.E 0
  set qy := p.W 1 + p.m * extraZ i 1 - p.E 1
  -- 统一盒：-0.00019 ≤ qx ≤ 0.00381, -0.00283 ≤ qy ≤ -0.00126
  have hqx_lo : (-19 : ℝ) / 10 ^ 5 ≤ qx := by
    have : (0.75 : ℝ) * (75836 / 10 ^ 8) ≤ p.m * extraZ i 0 := by nlinarith only [hm.1, hz.1]
    linarith only [hwe0.1, this]
  have hqy_hi : qy ≤ (-126 : ℝ) / 10 ^ 5 := by
    have : p.m * extraZ i 1 ≤ (75841 : ℝ) / 10 ^ 8 * 0.76 := by nlinarith only [hm.1, hm.2, hz.2.2.2]
    linarith only [hwe1.2, this]
  -- 注意 2 * k * (qx * eo0 - qy * eo1) = 2 * k * qx * eo0 + 2 * k * (-qy) * eo1 > 0!
  have hterm1 : 2 * 0.038 * ((-19 : ℝ) / 10 ^ 5) * (553 / 10 ^ 3) ≤ 2 * p.k * (qx * (p.E 0 - p.O 0)) := by
    have hq_eo : (-19 : ℝ) / 10 ^ 5 * (553 / 10 ^ 3) ≤ qx * (p.E 0 - p.O 0) := by
      nlinarith only [hqx_lo, heo0.1, heo0.2]
    nlinarith only [hq_eo, hk.1, hk.2]
  have hterm2 : 2 * 0.036 * ((126 : ℝ) / 10 ^ 5) * (215 / 10 ^ 3) ≤ 2 * p.k * (-qy * (p.E 1 - p.O 1)) := by
    have hq_eo : (126 : ℝ) / 10 ^ 5 * (215 / 10 ^ 3) ≤ -qy * (p.E 1 - p.O 1) := by
      nlinarith only [hqy_hi, heo1.1]
    nlinarith only [hq_eo, hk.1]
  have hsq : (p.k ^ 1 * p.R) ^ 2 < dist (p.pt 1 p.O) (p.W + p.m • extraZ i) ^ 2 := by
    rw [dist_sq_eq_coords]
    simp only [Plan.pt, pow_one, hp1O.1, hp1O.2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hexp :
        ((p.E 0 + p.k * (p.O 0 - p.E 0)) - (p.W 0 + p.m * extraZ i 0)) ^ 2 +
        ((p.E 1 - p.k * (p.O 1 - p.E 1)) - (p.W 1 + p.m * extraZ i 1)) ^ 2 - (p.k * p.R) ^ 2 =
        p.k ^ 2 * ((p.E 0 - p.O 0) ^ 2 + (p.E 1 - p.O 1) ^ 2 - p.R ^ 2) +
        2 * p.k * (qx * (p.E 0 - p.O 0)) + 2 * p.k * (-qy * (p.E 1 - p.O 1)) +
        (qx ^ 2 + qy ^ 2) := by
      dsimp only [qx, qy]; ring
    have hk2_lb : (0.036 : ℝ) ^ 2 < p.k ^ 2 := by nlinarith only [hk.1]
    have hAk2 : (1616 : ℝ) / 10 ^ 6 * (0.036 ^ 2) <
        p.k ^ 2 * ((p.E 0 - p.O 0) ^ 2 + (p.E 1 - p.O 1) ^ 2 - p.R ^ 2) := by
      nlinarith only [hk2_lb, hA]
    have hnn : 0 ≤ qx ^ 2 + qy ^ 2 := by positivity
    linarith only [hexp, hAk2, hterm1, hterm2, hnn]
  have hr1 : 0 < p.k ^ 1 * p.R := by rw [pow_one]; exact mul_pos (by linarith only [hk.1]) p.rpos
  nlinarith only [hsq, dist_nonneg (x := p.pt 1 p.O) (y := p.W + p.m • extraZ i), hr1]

/-- 圆 1 对 `ground p.inner` 的完整空圆与边界接触定位。 -/
theorem touch_one_inner (p : Plan) (b : p.Bounds) : p.touch 1 (ground p.inner) := by
  unfold Plan.touch Plan.inner
  rw [ground_union, ground_union, ground_union]
  exact circleEmptyWithBoundary_union
    (circleEmptyWithBoundary_union
      (circleEmptyWithBoundary_union (rw0_clear1 p b) (rp0_touch1 p b))
      (rr0_clear1 p b))
    (extra_clear1 p b)

/-! ## 第五部分：圆 2（`p.touch 2 (ground p.inner)`） -/

private lemma rw0_clear2 (p : Plan) (b : p.Bounds) : p.touch 2 (ground p.rw0) := by
  unfold Plan.touch Plan.rw0
  have ub := unpack_bounds p b
  have hE0 := ub.2.2.1; have hE1 := ub.2.2.2.1
  have hO0 := ub.2.2.2.2.2.2.1; have hO1 := ub.2.2.2.2.2.2.2.1
  have hW0 := ub.2.2.2.2.2.2.2.2.1; have hW1 := ub.2.2.2.2.2.2.2.2.2
  have hk := p.width; have hA := A_EO_lb p b
  have hc := cosW_mem; have hs := sinW_mem
  have hp2O := simIter_two_coord p.E p.k p.O
  have hwe0 : (-752 : ℝ) / 10 ^ 6 ≤ p.W 0 - p.E 0 ∧ p.W 0 - p.E 0 ≤ -750 / 10 ^ 6 :=
    ⟨by linarith only [hW0.1, hE0.2], by linarith only [hW0.2, hE0.1]⟩
  have hwe1 : (-1842 : ℝ) / 10 ^ 6 ≤ p.W 1 - p.E 1 ∧ p.W 1 - p.E 1 ≤ -1841 / 10 ^ 6 :=
    ⟨by linarith only [hW1.1, hE1.2], by linarith only [hW1.2, hE1.1]⟩
  have heo0 : (552 : ℝ) / 10 ^ 3 ≤ p.E 0 - p.O 0 ∧ p.E 0 - p.O 0 ≤ 553 / 10 ^ 3 :=
    ⟨by linarith only [hE0.1, hO0.2], by linarith only [hE0.2, hO0.1]⟩
  have heo1 : (215 : ℝ) / 10 ^ 3 ≤ p.E 1 - p.O 1 ∧ p.E 1 - p.O 1 ≤ 216 / 10 ^ 3 :=
    ⟨by linarith only [hE1.1, hO1.2], by linarith only [hE1.2, hO1.1]⟩
  have hk2_lo : (0.036 : ℝ) ^ 2 < p.k ^ 2 := by nlinarith only [hk.1]
  have hk2_hi : p.k ^ 2 < (0.038 : ℝ) ^ 2 := by nlinarith only [hk.1, hk.2]
  have hk2_pos : 0 < p.k ^ 2 := by linarith only [hk2_lo]
  have hsq : (p.k ^ 2 * p.R) ^ 2 < dist (p.pt 2 p.O) p.W ^ 2 := by
    rw [dist_sq_eq_coords]
    simp only [Plan.pt, hp2O.1, hp2O.2]
    have hexp :
        ((p.E 0 + p.k ^ 2 * (p.O 0 - p.E 0)) - p.W 0) ^ 2 +
        ((p.E 1 + p.k ^ 2 * (p.O 1 - p.E 1)) - p.W 1) ^ 2 - (p.k ^ 2 * p.R) ^ 2 =
        (p.k ^ 2) ^ 2 * ((p.E 0 - p.O 0) ^ 2 + (p.E 1 - p.O 1) ^ 2 - p.R ^ 2) +
        2 * p.k ^ 2 * ((p.W 0 - p.E 0) * (p.E 0 - p.O 0) + (p.W 1 - p.E 1) * (p.E 1 - p.O 1)) +
        ((p.W 0 - p.E 0) ^ 2 + (p.W 1 - p.E 1) ^ 2) := by ring
    have hpa : (-752 : ℝ) / 10 ^ 6 * (553 / 10 ^ 3) ≤ (p.W 0 - p.E 0) * (p.E 0 - p.O 0) := by
      nlinarith only [hwe0.1, heo0.1, heo0.2]
    have hpb : (-1842 : ℝ) / 10 ^ 6 * (216 / 10 ^ 3) ≤ (p.W 1 - p.E 1) * (p.E 1 - p.O 1) := by
      nlinarith only [hwe1.1, heo1.1, heo1.2]
    have hB_lb : (-0.00163 : ℝ) ≤
        2 * ((p.W 0 - p.E 0) * (p.E 0 - p.O 0) + (p.W 1 - p.E 1) * (p.E 1 - p.O 1)) := by
      linarith only [hpa, hpb]
    have hC_lb : (395 : ℝ) / 10 ^ 8 ≤ (p.W 0 - p.E 0) ^ 2 + (p.W 1 - p.E 1) ^ 2 := by
      nlinarith only [hwe0.2, hwe1.2]
    have hAk4 : (1616 : ℝ) / 10 ^ 6 * ((0.036 ^ 2) ^ 2) <
        (p.k ^ 2) ^ 2 * ((p.E 0 - p.O 0) ^ 2 + (p.E 1 - p.O 1) ^ 2 - p.R ^ 2) := by
      nlinarith only [hk2_lo, hA, sq_pos_of_pos hk2_pos]
    nlinarith only [hexp, hAk4, hB_lb, hC_lb, hk2_pos, hk2_hi]
  have hr2 : 0 < p.k ^ 2 * p.R := mul_pos hk2_pos p.rpos
  have hgt : p.k ^ 2 * p.R < dist (p.pt 2 p.O) p.W := by
    nlinarith only [hsq, dist_nonneg (x := p.pt 2 p.O) (y := p.W), hr2]
  refine circleEmptyWithBoundary_ray_of_strict hr2.le hgt (by linarith only [b.ml]) ?_
  change 0 < (p.W 0 - p.pt 2 p.O 0) * cos (-0.054) + (p.W 1 - p.pt 2 p.O 1) * sin (-0.054)
  simp only [Plan.pt, hp2O.1, hp2O.2]
  have hfac :
      (p.W 0 - (p.E 0 + p.k ^ 2 * (p.O 0 - p.E 0))) * cos (-0.054) +
      (p.W 1 - (p.E 1 + p.k ^ 2 * (p.O 1 - p.E 1))) * sin (-0.054) =
      ((p.W 0 - p.E 0) * cos (-0.054) + (p.W 1 - p.E 1) * sin (-0.054)) +
      p.k ^ 2 * ((p.E 0 - p.O 0) * cos (-0.054) + (p.E 1 - p.O 1) * sin (-0.054)) := by ring
  rw [hfac]
  have h1a : (-752 : ℝ) / 10 ^ 6 * (99854236 / 10 ^ 8) ≤ (p.W 0 - p.E 0) * cos (-0.054) := by
    nlinarith only [hwe0.1, hc.1, hc.2]
  have h1b : (-1841 : ℝ) / 10 ^ 6 * (-5397375 / 10 ^ 8) ≤ (p.W 1 - p.E 1) * sin (-0.054) := by
    nlinarith only [hwe1.2, hs.1, hs.2]
  have h2a : (552 : ℝ) / 10 ^ 3 * (99854235 / 10 ^ 8) ≤ (p.E 0 - p.O 0) * cos (-0.054) := by
    nlinarith only [heo0.1, hc.1]
  have h2b : (216 : ℝ) / 10 ^ 3 * (-5397376 / 10 ^ 8) ≤ (p.E 1 - p.O 1) * sin (-0.054) := by
    nlinarith only [heo1.2, hs.1, hs.2]
  nlinarith only [h1a, h1b, h2a, h2b, hk2_lo]

private lemma rp0_clear2 (p : Plan) (b : p.Bounds) : p.touch 2 (ground p.rp0) := by
  unfold Plan.touch Plan.rp0
  have ub := unpack_bounds p b
  have hT0 := ub.1; have hT1 := ub.2.1
  have hE0 := ub.2.2.1; have hE1 := ub.2.2.2.1
  have hO0 := ub.2.2.2.2.2.2.1; have hO1 := ub.2.2.2.2.2.2.2.1
  have hk := p.width; have hA := A_EO_lb p b
  have hc := cosP_mem; have hs := sinP_mem
  have hp2O := simIter_two_coord p.E p.k p.O
  have hp1T := simIter_one_coord p.E p.k p.T
  have hte0 : (-14239 : ℝ) / 10 ^ 6 ≤ p.T 0 - p.E 0 ∧ p.T 0 - p.E 0 ≤ -14237 / 10 ^ 6 :=
    ⟨by linarith only [hT0.1, hE0.2], by linarith only [hT0.2, hE0.1]⟩
  have hte1 : (30148 : ℝ) / 10 ^ 6 ≤ p.T 1 - p.E 1 ∧ p.T 1 - p.E 1 ≤ 30149 / 10 ^ 6 :=
    ⟨by linarith only [hT1.1, hE1.2], by linarith only [hT1.2, hE1.1]⟩
  have heo0 : (552157 : ℝ) / 10 ^ 6 ≤ p.E 0 - p.O 0 ∧ p.E 0 - p.O 0 ≤ 552159 / 10 ^ 6 :=
    ⟨by linarith only [hE0.1, hO0.2], by linarith only [hE0.2, hO0.1]⟩
  have heo1 : (215476 : ℝ) / 10 ^ 6 ≤ p.E 1 - p.O 1 ∧ p.E 1 - p.O 1 ≤ 215478 / 10 ^ 6 :=
    ⟨by linarith only [hE1.1, hO1.2], by linarith only [hE1.2, hO1.1]⟩
  have hk_pos : 0 < p.k := by linarith only [hk.1]
  have hk2_lo : (0.036 : ℝ) ^ 2 < p.k ^ 2 := by nlinarith only [hk.1]
  have hsq : (p.k ^ 2 * p.R) ^ 2 < dist (p.pt 2 p.O) (p.pt 1 p.T) ^ 2 := by
    rw [dist_sq_eq_coords]
    simp only [Plan.pt, hp2O.1, hp2O.2, hp1T.1, hp1T.2]
    have hfac :
        ((p.E 0 + p.k ^ 2 * (p.O 0 - p.E 0)) - (p.E 0 + p.k * (p.T 0 - p.E 0))) ^ 2 +
        ((p.E 1 + p.k ^ 2 * (p.O 1 - p.E 1)) - (p.E 1 - p.k * (p.T 1 - p.E 1))) ^ 2 - (p.k ^ 2 * p.R) ^ 2 =
        p.k ^ 2 * (
          p.k ^ 2 * ((p.E 0 - p.O 0) ^ 2 + (p.E 1 - p.O 1) ^ 2 - p.R ^ 2) +
          2 * p.k * ((p.T 0 - p.E 0) * (p.E 0 - p.O 0) - (p.T 1 - p.E 1) * (p.E 1 - p.O 1)) +
          ((p.T 0 - p.E 0) ^ 2 + (p.T 1 - p.E 1) ^ 2)) := by ring
    have hpa : (-14239 : ℝ) / 10 ^ 6 * (552159 / 10 ^ 6) ≤ (p.T 0 - p.E 0) * (p.E 0 - p.O 0) := by
      nlinarith only [hte0.1, heo0.1, heo0.2]
    have hpb : (p.T 1 - p.E 1) * (p.E 1 - p.O 1) ≤ (30149 : ℝ) / 10 ^ 6 * (215478 / 10 ^ 6) := by
      nlinarith only [hte1.1, hte1.2, heo1.1, heo1.2]
    have hB_lb : (-0.02872 : ℝ) ≤
        2 * ((p.T 0 - p.E 0) * (p.E 0 - p.O 0) - (p.T 1 - p.E 1) * (p.E 1 - p.O 1)) := by
      linarith only [hpa, hpb]
    have hC_lb : (0.0011115 : ℝ) ≤ (p.T 0 - p.E 0) ^ 2 + (p.T 1 - p.E 1) ^ 2 := by
      nlinarith only [hte0.2, hte1.1]
    have hinner : 0 <
        p.k ^ 2 * ((p.E 0 - p.O 0) ^ 2 + (p.E 1 - p.O 1) ^ 2 - p.R ^ 2) +
        2 * p.k * ((p.T 0 - p.E 0) * (p.E 0 - p.O 0) - (p.T 1 - p.E 1) * (p.E 1 - p.O 1)) +
        ((p.T 0 - p.E 0) ^ 2 + (p.T 1 - p.E 1) ^ 2) := by
      nlinarith only [hk2_lo, hA, hB_lb, hC_lb, hk.1, hk.2]
    nlinarith only [hfac, hinner, sq_pos_of_pos hk_pos]
  have hr2 : 0 < p.k ^ 2 * p.R := mul_pos (sq_pos_of_pos hk_pos) p.rpos
  have hgt : p.k ^ 2 * p.R < dist (p.pt 2 p.O) (p.pt 1 p.T) := by
    nlinarith only [hsq, dist_nonneg (x := p.pt 2 p.O) (y := p.pt 1 p.T), hr2]
  refine circleEmptyWithBoundary_ray_of_strict hr2.le hgt (by linarith only [b.ml]) ?_
  change 0 < (p.pt 1 p.T 0 - p.pt 2 p.O 0) * cos (-0.971) + (p.pt 1 p.T 1 - p.pt 2 p.O 1) * sin (-0.971)
  simp only [Plan.pt, hp2O.1, hp2O.2, hp1T.1, hp1T.2]
  have hfac :
      ((p.E 0 + p.k * (p.T 0 - p.E 0)) - (p.E 0 + p.k ^ 2 * (p.O 0 - p.E 0))) * cos (-0.971) +
      ((p.E 1 - p.k * (p.T 1 - p.E 1)) - (p.E 1 + p.k ^ 2 * (p.O 1 - p.E 1))) * sin (-0.971) =
      p.k * (((p.T 0 - p.E 0) * cos (-0.971) - (p.T 1 - p.E 1) * sin (-0.971)) +
             p.k * ((p.E 0 - p.O 0) * cos (-0.971) + (p.E 1 - p.O 1) * sin (-0.971))) := by ring
  rw [hfac]
  apply mul_pos hk_pos
  have h1a : (-0.015 : ℝ) * 0.57 ≤ (p.T 0 - p.E 0) * cos (-0.971) := by
    nlinarith only [hte0.1, hc.1, hc.2]
  have h1b : (0.030 : ℝ) * 0.82 ≤ -((p.T 1 - p.E 1) * sin (-0.971)) := by
    nlinarith only [hte1.1, hs.2]
  have h2a : (0.55 : ℝ) * 0.56 ≤ (p.E 0 - p.O 0) * cos (-0.971) := by
    nlinarith only [heo0.1, hc.1]
  have h2b : (-0.22 : ℝ) * 0.83 ≤ (p.E 1 - p.O 1) * sin (-0.971) := by
    nlinarith only [heo1.2, hs.1, hs.2]
  nlinarith only [h1a, h1b, h2a, h2b, hk.1]

private lemma rr0_touch2 (p : Plan) (b : p.Bounds) : p.touch 2 (ground p.rr0) := by
  unfold Plan.touch Plan.rr0
  have bb := angle_GmB_and_bot_mem p b
  have hcg := bb.1; have hsg := bb.2.1
  have hk := p.width
  have hc := cosR_mem; have hs := sinR_mem
  have hp2O := simIter_two_coord p.E p.k p.O
  have hp2B := simIter_two_coord p.E p.k p.bot
  have hb_eq : p.bot = p.O + p.R • unitVec p.low := by
    rw [← bot_eq_face_low p]
    exact DT.Lean15G.switchCircleChart_atAngle p.O p.rpos p.low
  have hsub0 : p.bot 0 - p.O 0 = p.R * cos (p.G - p.B) := by
    rw [hb_eq]; simp [Plan.low, unitVec, vec2]
  have hsub1 : p.bot 1 - p.O 1 = p.R * sin (p.G - p.B) := by
    rw [hb_eq]; simp [Plan.low, unitVec, vec2]
  refine circleEmptyWithBoundary_ray_of_apex
    (mul_nonneg (pow_nonneg (by linarith only [hk.1]) 2) p.rpos.le) (R_mem_apexes2 p) (dist_O2_R p)
    (by linarith only [b.ml]) ?_
  change 0 < (p.pt 2 p.bot 0 - p.pt 2 p.O 0) * cos (-0.938) + (p.pt 2 p.bot 1 - p.pt 2 p.O 1) * sin (-0.938)
  simp only [Plan.pt, hp2O.1, hp2O.2, hp2B.1, hp2B.2]
  have hfac :
      ((p.E 0 + p.k ^ 2 * (p.bot 0 - p.E 0)) - (p.E 0 + p.k ^ 2 * (p.O 0 - p.E 0))) * cos (-0.938) +
      ((p.E 1 + p.k ^ 2 * (p.bot 1 - p.E 1)) - (p.E 1 + p.k ^ 2 * (p.O 1 - p.E 1))) * sin (-0.938) =
      p.k ^ 2 * p.R * (cos (p.G - p.B) * cos (-0.938) + sin (p.G - p.B) * sin (-0.938)) := by
    rw [show (p.E 0 + p.k ^ 2 * (p.bot 0 - p.E 0)) - (p.E 0 + p.k ^ 2 * (p.O 0 - p.E 0)) =
            p.k ^ 2 * (p.bot 0 - p.O 0) by ring,
        show (p.E 1 + p.k ^ 2 * (p.bot 1 - p.E 1)) - (p.E 1 + p.k ^ 2 * (p.O 1 - p.E 1)) =
            p.k ^ 2 * (p.bot 1 - p.O 1) by ring,
        hsub0, hsub1]
    ring
  rw [hfac]
  apply mul_pos (mul_pos (sq_pos_of_pos (by linarith only [hk.1])) p.rpos)
  have h1 : (0.54 : ℝ) * 0.59 < cos (p.G - p.B) * cos (-0.938) := by nlinarith only [hcg.1, hc.1]
  have h2 : (0.83 : ℝ) * 0.80 < sin (p.G - p.B) * sin (-0.938) := by nlinarith only [hsg.2, hs.2]
  linarith only [h1, h2]

private lemma extra_clear2 (p : Plan) (b : p.Bounds) : p.touch 2 (ground (range p.extra)) := by
  unfold Plan.touch
  rw [ground_range_extra]
  apply circleEmptyWithBoundary_of_strict
  rintro z ⟨i, rfl⟩
  have ub := unpack_bounds p b
  have hE0 := ub.2.2.1; have hE1 := ub.2.2.2.1
  have hm := ub.2.2.2.2.1
  have hO0 := ub.2.2.2.2.2.2.1; have hO1 := ub.2.2.2.2.2.2.2.1
  have hW0 := ub.2.2.2.2.2.2.2.2.1; have hW1 := ub.2.2.2.2.2.2.2.2.2
  have hk := p.width; have hA := A_EO_lb p b
  have hp2O := simIter_two_coord p.E p.k p.O
  have hk2_lo : (0.036 : ℝ) ^ 2 < p.k ^ 2 := by nlinarith only [hk.1]
  have hk2_hi : p.k ^ 2 < (0.038 : ℝ) ^ 2 := by nlinarith only [hk.1, hk.2]
  have hk2_pos : 0 < p.k ^ 2 := by linarith only [hk2_lo]
  have hwe0 : (-752 : ℝ) / 10 ^ 6 ≤ p.W 0 - p.E 0 ∧ p.W 0 - p.E 0 ≤ -750 / 10 ^ 6 :=
    ⟨by linarith only [hW0.1, hE0.2], by linarith only [hW0.2, hE0.1]⟩
  have hwe1 : (-1842 : ℝ) / 10 ^ 6 ≤ p.W 1 - p.E 1 ∧ p.W 1 - p.E 1 ≤ -1841 / 10 ^ 6 :=
    ⟨by linarith only [hW1.1, hE1.2], by linarith only [hW1.2, hE1.1]⟩
  have heo0 : (552 : ℝ) / 10 ^ 3 ≤ p.E 0 - p.O 0 ∧ p.E 0 - p.O 0 ≤ 553 / 10 ^ 3 :=
    ⟨by linarith only [hE0.1, hO0.2], by linarith only [hE0.2, hO0.1]⟩
  have heo1 : (215 : ℝ) / 10 ^ 3 ≤ p.E 1 - p.O 1 ∧ p.E 1 - p.O 1 ≤ 216 / 10 ^ 3 :=
    ⟨by linarith only [hE1.1, hO1.2], by linarith only [hE1.2, hO1.1]⟩
  have hz := extraZ_box i
  set qx := p.W 0 + p.m * extraZ i 0 - p.E 0
  set qy := p.W 1 + p.m * extraZ i 1 - p.E 1
  have hqx_lo : (-19 : ℝ) / 10 ^ 5 ≤ qx := by
    have : (0.75 : ℝ) * (75836 / 10 ^ 8) ≤ p.m * extraZ i 0 := by nlinarith only [hm.1, hz.1]
    linarith only [hwe0.1, this]
  have hqy_hi : qy ≤ (-126 : ℝ) / 10 ^ 5 := by
    have : p.m * extraZ i 1 ≤ (75841 : ℝ) / 10 ^ 8 * 0.76 := by
      nlinarith only [hm.1, hm.2, hz.2.2.2]
    linarith only [hwe1.2, this]
  have hterm1 : 2 * (0.038 ^ 2) * ((-19 : ℝ) / 10 ^ 5) * (553 / 10 ^ 3) ≤
      2 * p.k ^ 2 * (qx * (p.E 0 - p.O 0)) := by
    have hq_eo : (-19 : ℝ) / 10 ^ 5 * (553 / 10 ^ 3) ≤ qx * (p.E 0 - p.O 0) := by
      nlinarith only [hqx_lo, heo0.1, heo0.2]
    nlinarith only [hq_eo, hk2_pos, hk2_hi]
  have hqy_pair : ((126 : ℝ) / 10 ^ 5) * ((63 : ℝ) / 10 ^ 5) ≤
      2 * p.k ^ 2 * (qy * (p.E 1 - p.O 1)) + qy ^ 2 := by
    have hfac : 2 * p.k ^ 2 * (qy * (p.E 1 - p.O 1)) + qy ^ 2 =
        qy * (qy + 2 * p.k ^ 2 * (p.E 1 - p.O 1)) := by ring
    rw [hfac]
    have h2keo : 2 * p.k ^ 2 * (p.E 1 - p.O 1) ≤ (63 : ℝ) / 10 ^ 5 := by
      nlinarith only [hk2_pos, hk2_hi, heo1.1, heo1.2]
    have hsum : qy + 2 * p.k ^ 2 * (p.E 1 - p.O 1) ≤ (-63 : ℝ) / 10 ^ 5 := by
      linarith only [hqy_hi, h2keo]
    nlinarith only [hqy_hi, hsum]
  have hsq : (p.k ^ 2 * p.R) ^ 2 < dist (p.pt 2 p.O) (p.W + p.m • extraZ i) ^ 2 := by
    rw [dist_sq_eq_coords]
    simp only [Plan.pt, hp2O.1, hp2O.2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hexp :
        ((p.E 0 + p.k ^ 2 * (p.O 0 - p.E 0)) - (p.W 0 + p.m * extraZ i 0)) ^ 2 +
        ((p.E 1 + p.k ^ 2 * (p.O 1 - p.E 1)) - (p.W 1 + p.m * extraZ i 1)) ^ 2 - (p.k ^ 2 * p.R) ^ 2 =
        (p.k ^ 2) ^ 2 * ((p.E 0 - p.O 0) ^ 2 + (p.E 1 - p.O 1) ^ 2 - p.R ^ 2) +
        2 * p.k ^ 2 * (qx * (p.E 0 - p.O 0)) +
        (2 * p.k ^ 2 * (qy * (p.E 1 - p.O 1)) + qy ^ 2) +
        qx ^ 2 := by
      dsimp only [qx, qy]; ring
    have hAk4 : 0 < (p.k ^ 2) ^ 2 * ((p.E 0 - p.O 0) ^ 2 + (p.E 1 - p.O 1) ^ 2 - p.R ^ 2) := by
      nlinarith only [hA, sq_pos_of_pos hk2_pos]
    have hqx2 : 0 ≤ qx ^ 2 := sq_nonneg qx
    linarith only [hexp, hAk4, hterm1, hqy_pair, hqx2]
  have hr2 : 0 < p.k ^ 2 * p.R := mul_pos hk2_pos p.rpos
  nlinarith only [hsq, dist_nonneg (x := p.pt 2 p.O) (y := p.W + p.m • extraZ i), hr2]

/-- 圆 2 对 `ground p.inner` 的完整空圆与边界接触定位。 -/
theorem touch_two_inner (p : Plan) (b : p.Bounds) : p.touch 2 (ground p.inner) := by
  unfold Plan.touch Plan.inner
  rw [ground_union, ground_union, ground_union]
  exact circleEmptyWithBoundary_union
    (circleEmptyWithBoundary_union
      (circleEmptyWithBoundary_union (rw0_clear2 p b) (rp0_clear2 p b))
      (rr0_touch2 p b))
    (extra_clear2 p b)

/-! ## 第六部分：总定理与公理审计 -/

theorem touch_inner_all (p : Plan) (b : p.Bounds) :
    p.touch 0 (ground p.inner) ∧
    p.touch 1 (ground p.inner) ∧
    p.touch 2 (ground p.inner) :=
  ⟨touch_zero_inner p b, touch_one_inner p b, touch_two_inner p b⟩

theorem touch_inner_all_of_data (p : Plan) (a : p.Data) :
    p.touch 0 (ground p.inner) ∧
    p.touch 1 (ground p.inner) ∧
    p.touch 2 (ground p.inner) :=
  touch_inner_all p (p.bounds a)

#print axioms touch_zero_inner
#print axioms touch_one_inner
#print axioms touch_two_inner
#print axioms touch_inner_all
#print axioms touch_inner_all_of_data

end
end DT.Lean21M
