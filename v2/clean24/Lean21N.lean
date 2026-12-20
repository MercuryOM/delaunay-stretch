import Bounds20

/-!
# Lean21N：验证 `p.clear 0 (p.pt 1 '' p.T0)`（严格空圆性）

命名空间：`DT.Lean21N`
唯一写入目录：`scratch/Lean21N`

## 核心思路

对于 `p : Plan` 与 `b : p.Bounds`（可由 `p.bounds a` 从 `a : p.Data` 导出），
记第 0 换向圆心 `O := p.O`、半径 `R := p.R`、自相似不动点 `E := p.E`、缩放因子 `k := p.k`、单位尺度 `m := p.m`。
目标是证明：
`∀ z ∈ p.pt 1 '' p.T0, p.R < dist p.O z`，
等价于 `∀ q ∈ p.T0, p.R < dist p.O (p.pt 1 q)`。

1. **球心距充分条件（`clear0_of_dist_E_le`）**：
   `dist p.E (p.pt 1 q) = p.k * dist p.E q`。
   由 `p.width.2 : p.k < 0.038`、`b.diff : 1.80 * p.m < dist p.E p.O - p.R`、`b.ml : 0.000758 < p.m`，
   只要 `dist p.E q ≤ 47 * p.m`，就有 `p.R < dist p.O (p.pt 1 q)`。

2. **沿 `E - O` 方向的半平面投影充分条件（`clear0_of_proj_gt`）**：
   令 `n := conjY (p.E - p.O)`，则
   `⟪p.pt 1 q - p.O, p.E - p.O⟫ = ‖p.E - p.O‖ ^ 2 + p.k * ⟪q - p.E, n⟫`。
   结合 Cauchy–Schwarz 不等式与 `b.ex, b.ey, b.ox, b.oy, b.diff, b.ml`，
   只要 `-27 * p.m < ⟪q - p.E, n⟫`，就有 `p.R < dist p.O (p.pt 1 q)`。
   特别地，若 `dist p.E q ≤ 45 * p.m`，则直接满足 `-27 * p.m < ⟪q - p.E, n⟫`。

3. **无穷射线判据（`clear0_ray_of_base_and_angle`）**：
   `n 0 > 0` 且 `n 1 < 0`（第四象限）。
   因此对任何角 `θ ∈ (-π/2, 0)`，有 `⟪unitVec θ, n⟫ > 0`。
   于是对于 `ray q θ w σ`（`w ≥ 0`），只要基点满足 `-27 * p.m < ⟪q.1 - p.E, n⟫` 且 `θ ∈ (-π/2, 0)`，
   整条射线（基点 + 全部无穷保护点）都落在开半平面内，从而严格位于换向圆外。

4. **各分量逐一闭合**：
   - `clear0_topSite`：`p.T` 满足 `dist p.E p.T ≤ 45 * p.m`（实际约 `43.963 * m`）。
   - `clear0_extra`：6 个散点满足 `dist p.E (p.W + p.m • extraZ i) ≤ 10 * p.m ≤ 45 * p.m`。
   - `clear0_rw0`：基点 `p.W` 距 `E` `≤ 3 * p.m`，角 `-0.054 ∈ (-π/2, 0)`。
   - `clear0_rp0`：基点 `p.pt 1 p.T` 距 `E` `≤ 2 * p.m`，角 `-0.971 ∈ (-π/2, 0)`。
   - `clear0_rr0`：基点 `p.pt 2 p.bot` 由 `b.tot` 与 `dist p.O p.bot = p.R` 得距 `E` `≤ 3 * p.m`，角 `-0.938 ∈ (-π/2, 0)`。
   - `clear0_inner`：汇合 `rw0, rp0, rr0, range extra`。
   - `clear0_second`：对于 `p.pt 1 z`（`z ∈ ground (p.upper p.H ∪ p.lower p.H)`），
     `p.pt 1 (p.pt 1 z) - p.E = p.k ^ 2 • (z - p.E)`，
     利用 `Lean20M` 的上下轨单调性及本模块补证的下轨 `y` 在 `[p.H, p.G]` 上单调递增，
     再用 `p.pt 1 pbH = p.T`、`p.pt 1 ptH = p.W`（`Lean20D.ideal_glue_and_width_eq`）和 `p.Bounds` 反解端点坐标下界，
     直接得 `⟪z - p.E, p.E - p.O⟫ > -0.55`，从而 `p.R < dist p.O (p.pt 1 (p.pt 1 z))`。
   - `clear0_turn`（及 `clear0_arc`）：利用 `p.low, p.high ∈ [-1.01, 0.41]` 与二阶导数凹性，
     `⟪unitVec θ, n⟫` 在端点处取得最小值，且两端点均满足 `-27 * p.m < ⟪switchArcPt p.O p.R θ - p.E, n⟫`。
   - `clear0_T0`：汇合全部分量，完整证得 `p.clear 0 (p.pt 1 '' p.T0)`（仅需 `b : p.Bounds`）。
   - `clear0_T0_of_data`：由 `p.bounds a` 直接接入 `a : p.Data`。

零 `sorry`、零 `admit`、零 `native_decide`、零自定义公理。
-/

open Real Set Filter Topology Metric DT DT.Layer20 DT.Path19 DT.Lean20M DT.Anchored19 DT.Lean13E
open scoped RealInnerProductSpace Classical

namespace DT.Lean21N

noncomputable section

/-! ## 1. 基础坐标、距离与相似映射引理 -/

private lemma norm_sq_eq (v : P) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [norm2]; ring

private lemma dist_sq_eq (u v : P) : dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_eq]
  simp [PiLp.sub_apply]

private lemma inner_eq_coord (u v : P) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

private lemma pt_one_eq_simStep (p : Plan) (q : P) : p.pt 1 q = simStep p.E p.k q := by
  unfold Plan.pt simIter
  simp

private lemma pt_one_sub_E (p : Plan) (q : P) : p.pt 1 q - p.E = p.k • conjY (q - p.E) := by
  rw [pt_one_eq_simStep]
  unfold simStep
  abel

private lemma pt_one_pt_one_sub_E (p : Plan) (q : P) :
    p.pt 1 (p.pt 1 q) - p.E = (p.k ^ 2) • (q - p.E) := by
  rw [pt_one_sub_E, pt_one_sub_E]
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [PiLp.smul_apply, conjY_apply_zero, conjY_apply_one, smul_eq_mul] <;> ring

private lemma pt_two_eq_pt_one_pt_one (p : Plan) (q : P) :
    p.pt 2 q = p.pt 1 (p.pt 1 q) := by
  unfold Plan.pt
  rw [simIter_succ]
  rfl

private lemma dist_E_pt_one (p : Plan) (q : P) :
    dist p.E (p.pt 1 q) = p.k * dist p.E q := by
  have hk_pos : 0 < p.k := by linarith [p.width.1]
  rw [dist_eq_norm, dist_eq_norm, show p.E - p.pt 1 q = -(p.pt 1 q - p.E) by abel,
    norm_neg, pt_one_sub_E, norm_smul, Real.norm_eq_abs, abs_of_pos hk_pos,
    conjY_norm, show q - p.E = -(p.E - q) by abel, norm_neg]

private lemma dist_E_pt_two (p : Plan) (q : P) :
    dist p.E (p.pt 2 q) = p.k ^ 2 * dist p.E q := by
  rw [pt_two_eq_pt_one_pt_one, dist_E_pt_one, dist_E_pt_one]
  ring

private lemma ground_union (A B : Part) : ground (A ∪ B) = ground A ∪ ground B :=
  Set.image_union Prod.fst A B

private lemma clear_union (p : Plan) (j : ℕ) (A B : Set P) :
    p.clear j (A ∪ B) ↔ p.clear j A ∧ p.clear j B := by
  unfold Plan.clear
  constructor
  · intro h
    exact ⟨fun z hz => h z (Or.inl hz), fun z hz => h z (Or.inr hz)⟩
  · rintro ⟨hA, hB⟩ z (hz | hz)
    · exact hA z hz
    · exact hB z hz

private lemma clear_pt1_union (p : Plan) (A B : Set P) :
    p.clear 0 (p.pt 1 '' (A ∪ B)) ↔
      p.clear 0 (p.pt 1 '' A) ∧ p.clear 0 (p.pt 1 '' B) := by
  rw [Set.image_union, clear_union]

/-! ## 2. 沿 `E - O` 方向的几何包围与统一 `clear 0` 判据 -/

/-- `E - O` 关于实轴反射后的法向量 `n = (E 0 - O 0, -(E 1 - O 1))`。 -/
def normalVec (p : Plan) : P := conjY (p.E - p.O)

private lemma normalVec_zero (p : Plan) : normalVec p 0 = p.E 0 - p.O 0 := by
  simp [normalVec, conjY_apply_zero, PiLp.sub_apply]

private lemma normalVec_one (p : Plan) : normalVec p 1 = -(p.E 1 - p.O 1) := by
  simp [normalVec, conjY_apply_one, PiLp.sub_apply]

private lemma normalVec_norm (p : Plan) : ‖normalVec p‖ = dist p.E p.O := by
  rw [normalVec, conjY_norm, dist_eq_norm]

/-- 从 `p.Bounds` 提取 `E - O` 与 `dist p.E p.O` 的宽松有理界。 -/
lemma eo_bounds {p : Plan} (b : p.Bounds) :
    (0.5521 : ℝ) < p.E 0 - p.O 0 ∧ p.E 0 - p.O 0 < (0.5522 : ℝ) ∧
    (0.2154 : ℝ) < p.E 1 - p.O 1 ∧ p.E 1 - p.O 1 < (0.2155 : ℝ) ∧
    (0.592 : ℝ) < dist p.E p.O ∧ dist p.E p.O < (0.593 : ℝ) := by
  have hex := b.ex
  have hey := b.ey
  have hox := b.ox
  have hoy := b.oy
  simp only [DT.Lean20D.QBox.mem, DT.Lean20D.E0Box, DT.Lean20D.E1Box,
    DT.Lean20D.OStar0Box, DT.Lean20D.OStar1Box] at hex hey hox hoy
  norm_num at hex hey hox hoy
  have hdx0 : (0.5521 : ℝ) < p.E 0 - p.O 0 := by linarith
  have hdx1 : p.E 0 - p.O 0 < (0.5522 : ℝ) := by linarith
  have hdy0 : (0.2154 : ℝ) < p.E 1 - p.O 1 := by linarith
  have hdy1 : p.E 1 - p.O 1 < (0.2155 : ℝ) := by linarith
  have hsq : dist p.E p.O ^ 2 = (p.E 0 - p.O 0) ^ 2 + (p.E 1 - p.O 1) ^ 2 := dist_sq_eq p.E p.O
  have hlo : (0.592 : ℝ) < dist p.E p.O := by
    nlinarith [dist_nonneg (x := p.E) (y := p.O)]
  have hhi : dist p.E p.O < (0.593 : ℝ) := by
    nlinarith [dist_nonneg (x := p.E) (y := p.O)]
  exact ⟨hdx0, hdx1, hdy0, hdy1, hlo, hhi⟩

/-- **球心距判据**：若 `dist p.E q ≤ 47 * p.m`，则 `p.R < dist p.O (p.pt 1 q)`。 -/
lemma clear0_of_dist_E_le {p : Plan} (b : p.Bounds) {q : P}
    (hq : dist p.E q ≤ 47 * p.m) :
    p.R < dist p.O (p.pt 1 q) := by
  have hk_pos : 0 < p.k := p.pars.hk_pos
  have hk_hi : p.k < 0.038 := p.width.2
  have hm_pos : 0 < p.m := by linarith [b.ml]
  have hd_lt : dist p.E (p.pt 1 q) < dist p.E p.O - p.R := by
    rw [dist_E_pt_one]
    have h1 : p.k * dist p.E q ≤ p.k * (47 * p.m) := mul_le_mul_of_nonneg_left hq hk_pos.le
    have h2 : p.k * (47 * p.m) < 0.038 * (47 * p.m) := by nlinarith
    linarith [b.diff]
  have htri : dist p.E p.O ≤ dist p.E (p.pt 1 q) + dist (p.pt 1 q) p.O := dist_triangle _ _ _
  rw [dist_comm p.O (p.pt 1 q)]
  linarith

/-- **内积半平面判据（精确形式）**：
    若 `-(dist p.E p.O - p.R) * dist p.E p.O < p.k * ⟪q - p.E, normalVec p⟫`，
    则 `p.R < dist p.O (p.pt 1 q)`。 -/
lemma clear0_of_inner_gt {p : Plan} (b : p.Bounds) {q : P}
    (hq : -(dist p.E p.O - p.R) * dist p.E p.O < p.k * ⟪q - p.E, normalVec p⟫) :
    p.R < dist p.O (p.pt 1 q) := by
  have hdpos : 0 < dist p.E p.O := by linarith [(eo_bounds b).2.2.2.2.1]
  have hinner_id : ⟪p.pt 1 q - p.O, p.E - p.O⟫ =
      dist p.E p.O ^ 2 + p.k * ⟪q - p.E, normalVec p⟫ := by
    have hsplit : p.pt 1 q - p.O = (p.E - p.O) + p.k • conjY (q - p.E) := by
      rw [← pt_one_sub_E]; abel
    rw [hsplit, inner_add_left, real_inner_self_eq_norm_sq, ← dist_eq_norm, real_inner_smul_left]
    congr 2
    rw [inner_eq_coord, inner_eq_coord, normalVec_zero, normalVec_one]
    simp only [conjY_apply_zero, conjY_apply_one, PiLp.sub_apply]
    ring
  have hcs : ⟪p.pt 1 q - p.O, p.E - p.O⟫ ≤ dist (p.pt 1 q) p.O * dist p.E p.O := by
    have h := real_inner_le_norm (p.pt 1 q - p.O) (p.E - p.O)
    rwa [← dist_eq_norm, ← dist_eq_norm] at h
  have hmul : p.R * dist p.E p.O < dist (p.pt 1 q) p.O * dist p.E p.O := by
    nlinarith
  rw [dist_comm p.O (p.pt 1 q)]
  exact lt_of_mul_lt_mul_right hmul hdpos.le

/-- **统一常数投影判据**：若 `-27 * p.m < ⟪q - p.E, normalVec p⟫`，则 `p.R < dist p.O (p.pt 1 q)`。 -/
lemma clear0_of_proj_gt {p : Plan} (b : p.Bounds) {q : P}
    (hq : -27 * p.m < ⟪q - p.E, normalVec p⟫) :
    p.R < dist p.O (p.pt 1 q) := by
  have hEO := eo_bounds b
  have hk_pos : 0 < p.k := p.pars.hk_pos
  have hk_hi : p.k < 0.038 := p.width.2
  have hm_pos : 0 < p.m := by linarith [b.ml]
  apply clear0_of_inner_gt b
  have h1 : -27 * p.m * p.k < p.k * ⟪q - p.E, normalVec p⟫ := by nlinarith
  have h2 : -1.80 * p.m * 0.592 < -27 * p.m * p.k := by nlinarith
  have h3 : -(dist p.E p.O - p.R) * dist p.E p.O < -1.80 * p.m * 0.592 := by
    have hd_pos : 0 < dist p.E p.O - p.R := by linarith [b.diff]
    nlinarith [b.diff, hEO.2.2.2.2.1]
  linarith

/-- 若 `dist p.E q ≤ 45 * p.m`，则 `-27 * p.m < ⟪q - p.E, normalVec p⟫`。 -/
lemma proj_gt_of_dist_E_le {p : Plan} (b : p.Bounds) {q : P}
    (hq : dist p.E q ≤ 45 * p.m) :
    -27 * p.m < ⟪q - p.E, normalVec p⟫ := by
  have hEO := eo_bounds b
  have hm_pos : 0 < p.m := by linarith [b.ml]
  have hcs : |⟪q - p.E, normalVec p⟫| ≤ dist p.E q * dist p.E p.O := by
    have h := abs_real_inner_le_norm (q - p.E) (normalVec p)
    rw [normalVec_norm, ← dist_eq_norm, dist_comm] at h
    exact h
  have hlb : -(dist p.E q * dist p.E p.O) ≤ ⟪q - p.E, normalVec p⟫ := (abs_le.mp hcs).1
  have hbound : dist p.E q * dist p.E p.O < 27 * p.m := by
    have h1 : dist p.E q * dist p.E p.O ≤ (45 * p.m) * 0.593 :=
      mul_le_mul hq hEO.2.2.2.2.2.le (by positivity) (by positivity)
    linarith
  linarith

/-- **无穷射线判据**：若基点投影 `> -27 * p.m`、`w ≥ 0` 且方向角 `θ ∈ (-π/2, 0)`，
    则 `p.clear 0 (p.pt 1 '' ground (ray q θ w σ))`。 -/
lemma clear0_ray_of_base_and_angle {p : Plan} (b : p.Bounds)
    (q : Site) {θ w : ℝ} (σ : ℕ → ℝ)
    (hw : 0 ≤ w)
    (hθ_lo : -(π / 2) < θ) (hθ_hi : θ < 0)
    (hbase : -27 * p.m < ⟪q.1 - p.E, normalVec p⟫) :
    p.clear 0 (p.pt 1 '' ground (ray q θ w σ)) := by
  have hEO := eo_bounds b
  have hcos_pos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨hθ_lo, by linarith [pi_pos]⟩
  have hsin_neg : sin θ < 0 := sin_neg_of_neg_of_neg_pi_lt hθ_hi (by linarith [pi_pos])
  have hdir_pos : 0 < ⟪unitVec θ, normalVec p⟫ := by
    rw [inner_eq_coord, normalVec_zero, normalVec_one]
    simp only [unitVec_zero, unitVec_one]
    nlinarith [hEO.1, hEO.2.2.1]
  intro z hz
  rcases hz with ⟨x, hx, rfl⟩
  rcases hx with ⟨s, hs, rfl⟩
  simp only [pow_zero, one_mul, Plan.pt, simIter_zero] at *
  apply clear0_of_proj_gt b
  rcases hs with rfl | ⟨i, rfl⟩
  · exact hbase
  · simp only [DT.Layer20.guard, guardRayPt]
    have ht_nn : 0 ≤ w * ((1.18 : ℝ) ^ i)⁻¹ := mul_nonneg hw (inv_nonneg.mpr (by positivity))
    have hsplit : q.1 + (w * ((1.18 : ℝ) ^ i)⁻¹) • unitVec θ - p.E =
        (q.1 - p.E) + (w * ((1.18 : ℝ) ^ i)⁻¹) • unitVec θ := by abel
    rw [hsplit, inner_add_left, real_inner_smul_left]
    nlinarith

/-! ## 3. `p.topSite` 与 `p.inner` 严格空性 -/

/-- `dist p.E p.T ≤ 45 * p.m`（实际约 `43.963 * m`）。 -/
lemma dist_E_T_le {p : Plan} (b : p.Bounds) : dist p.E p.T ≤ 45 * p.m := by
  have hex := b.ex; have hey := b.ey; have htx := b.tx; have hty := b.ty
  simp only [DT.Lean20D.QBox.mem, DT.Lean20D.E0Box, DT.Lean20D.E1Box,
    DT.Lean20D.T0Box, DT.Lean20D.T1Box] at hex hey htx hty
  norm_num at hex hey htx hty
  have hsq : dist p.E p.T ^ 2 ≤ (45 * p.m) ^ 2 := by
    rw [dist_sq_eq]
    nlinarith [b.ml]
  exact (sq_le_sq₀ dist_nonneg (by linarith [b.ml])).mp hsq

/-- `dist p.E p.W ≤ 3 * p.m`（实际约 `2.622 * m`）。 -/
lemma dist_E_W_le {p : Plan} (b : p.Bounds) : dist p.E p.W ≤ 3 * p.m := by
  have hex := b.ex; have hey := b.ey; have hwx := b.wx; have hwy := b.wy
  simp only [DT.Lean20D.QBox.mem, DT.Lean20D.E0Box, DT.Lean20D.E1Box,
    DT.Lean20D.W0Box, DT.Lean20D.W1Box] at hex hey hwx hwy
  norm_num at hex hey hwx hwy
  have hsq : dist p.E p.W ^ 2 ≤ (3 * p.m) ^ 2 := by
    rw [dist_sq_eq]
    nlinarith [b.ml]
  exact (sq_le_sq₀ dist_nonneg (by linarith [b.ml])).mp hsq

/-- 6 个散点偏移向量的粗上界：`∀ i : Fin 6, ‖extraZ i‖ ≤ 7`。 -/
lemma norm_extraZ_le (i : Fin 6) : ‖extraZ i‖ ≤ 7 := by
  have hsq : ‖extraZ i‖ ^ 2 ≤ (7 : ℝ) ^ 2 := by
    rw [norm_sq_eq]
    fin_cases i <;> (simp [extraZ, vec2]; norm_num)
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

/-- `p.bot` 位于第 0 换向圆上：`dist p.O p.bot = p.R`。 -/
lemma dist_O_bot_eq_R (p : Plan) : dist p.O p.bot = p.R := by
  have h := DT.Lean20O.switch_circle_dist_bot_eq p.s p.pars.hG_mem p.pars.hsinB_pos.ne' p.rpos.le
  rw [Plan.O, Plan.bot, Plan.R, swO, swR, dist_comm]
  exact h

/-- **`p.topSite` 严格空性**。 -/
theorem clear0_topSite {p : Plan} (b : p.Bounds) :
    p.clear 0 (p.pt 1 '' ground {p.topSite}) := by
  intro z hz
  rcases hz with ⟨x, hx, rfl⟩
  rcases hx with ⟨s, hs, rfl⟩
  rw [Set.mem_singleton_iff] at hs
  subst hs
  simp only [pow_zero, one_mul, Plan.pt, simIter_zero, Plan.topSite]
  exact clear0_of_dist_E_le b (by linarith [dist_E_T_le b, b.ml])

/-- **`range p.extra`（6 个散点）严格空性**。 -/
theorem clear0_extra {p : Plan} (b : p.Bounds) :
    p.clear 0 (p.pt 1 '' ground (range p.extra)) := by
  intro z hz
  rcases hz with ⟨x, hx, rfl⟩
  rcases hx with ⟨s, ⟨i, rfl⟩, rfl⟩
  simp only [pow_zero, one_mul, Plan.pt, simIter_zero, Plan.extra]
  apply clear0_of_dist_E_le b
  have hm_pos : 0 < p.m := by linarith [b.ml]
  have htri : dist p.E (p.W + p.m • extraZ i) ≤ dist p.E p.W + dist p.W (p.W + p.m • extraZ i) :=
    dist_triangle _ _ _
  have hstep : dist p.W (p.W + p.m • extraZ i) ≤ 7 * p.m := by
    rw [dist_eq_norm, show p.W - (p.W + p.m • extraZ i) = -(p.m • extraZ i) by abel,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hm_pos]
    nlinarith [norm_extraZ_le i]
  linarith [dist_E_W_le b]

/-- **射线 `rw0` 严格空性**。 -/
theorem clear0_rw0 {p : Plan} (b : p.Bounds) :
    p.clear 0 (p.pt 1 '' ground p.rw0) := by
  apply clear0_ray_of_base_and_angle b p.exitSite coeffW0
    (by linarith [b.ml])
    (by linarith [pi_gt_three])
    (by norm_num)
  exact proj_gt_of_dist_E_le b (by change dist p.E p.W ≤ 45 * p.m; linarith [dist_E_W_le b, b.ml])

/-- **射线 `rp0` 严格空性**。 -/
theorem clear0_rp0 {p : Plan} (b : p.Bounds) :
    p.clear 0 (p.pt 1 '' ground p.rp0) := by
  apply clear0_ray_of_base_and_angle b (p.rep 1 p.topSite) coeffP0
    (by linarith [b.ml])
    (by linarith [pi_gt_three])
    (by norm_num)
  apply proj_gt_of_dist_E_le b
  change dist p.E (p.pt 1 p.T) ≤ 45 * p.m
  rw [dist_E_pt_one]
  have hk_pos : 0 < p.k := by linarith [p.width.1]
  have h1 : p.k * dist p.E p.T ≤ 0.038 * (45 * p.m) :=
    mul_le_mul p.width.2.le (dist_E_T_le b) dist_nonneg (by norm_num)
  linarith [b.ml]

/-- **射线 `rr0` 严格空性**。 -/
theorem clear0_rr0 {p : Plan} (b : p.Bounds) :
    p.clear 0 (p.pt 1 '' ground p.rr0) := by
  apply clear0_ray_of_base_and_angle b (p.rep 2 p.botSite) coeffR0
    (by linarith [b.ml])
    (by linarith [pi_gt_three])
    (by norm_num)
  apply proj_gt_of_dist_E_le b
  change dist p.E (p.pt 2 p.bot) ≤ 45 * p.m
  rw [dist_E_pt_two]
  have hbot : dist p.E p.bot ≤ 1562 * p.m := by
    have htri : dist p.E p.bot ≤ dist p.E p.O + dist p.O p.bot := dist_triangle _ _ _
    rw [dist_O_bot_eq_R] at htri
    linarith [b.tot]
  have hk_pos : 0 < p.k := by linarith [p.width.1]
  have hk2 : p.k ^ 2 ≤ (0.038 : ℝ) ^ 2 := by nlinarith [p.width.2]
  have h1 : p.k ^ 2 * dist p.E p.bot ≤ (0.038 : ℝ) ^ 2 * (1562 * p.m) :=
    mul_le_mul hk2 hbot dist_nonneg (by norm_num)
  linarith [b.ml]

/-- **`p.inner`（3 条无穷射线 + 6 个散点）全部分量严格空性**。 -/
theorem clear0_inner {p : Plan} (b : p.Bounds) :
    p.clear 0 (p.pt 1 '' ground p.inner) := by
  unfold Plan.inner
  rw [ground_union, ground_union, ground_union,
      clear_pt1_union, clear_pt1_union, clear_pt1_union]
  exact ⟨⟨⟨clear0_rw0 b, clear0_rp0 b⟩, clear0_rr0 b⟩, clear0_extra b⟩

/-! ## 4. `p.second`（第一次复制两条短轨 `[p.H, p.G]`）严格空性 -/

/-- 下轨纵坐标在 `[p.H, p.G]` 上严格递增（导数 `speed(-1) * cos(g - angle g) > 0`）。 -/
private lemma rail_bot_y_mono_HG (p : Plan) {g : ℝ} (hg : g ∈ Icc p.H p.G) :
    p.s.rail (-1) p.H 1 ≤ p.s.rail (-1) g 1 := by
  have hp := p.pars
  have hsub : Icc p.H p.G ⊆ Icc p.s.lo p.s.hi :=
    fun t ht => ⟨hp.hH_mem.1.trans ht.1, ht.2.trans hp.hG_mem.2⟩
  have hd_pos : ∀ t ∈ Icc p.H p.G,
      HasDerivAt (fun u => p.s.rail (-1) u 1)
        (p.s.speed (-1) t * cos (t - p.s.angle t)) t ∧
      0 < p.s.speed (-1) t * cos (t - p.s.angle t) := by
    intro t ht
    have hmem := hsub ht
    have hd := p.s.hasDerivAt_rail (σ := -1) (by norm_num) hmem
    let e1 : P := WithLp.toLp 2 (fun i : Fin 2 => if i = 1 then (1 : ℝ) else 0)
    have hproj : HasDerivAt (fun u => ⟪p.s.rail (-1) u, e1⟫)
        ⟪p.s.speed (-1) t • p.s.tangent (-1) t, e1⟫ t := by
      have h := hd.inner ℝ (hasDerivAt_const t e1)
      simpa [inner_zero_right, add_zero] using h
    have hfun : (fun u => ⟪p.s.rail (-1) u, e1⟫) = (fun u => p.s.rail (-1) u 1) := by
      funext u; rw [inner_eq_coord]; simp [e1]
    have hval : ⟪p.s.speed (-1) t • p.s.tangent (-1) t, e1⟫ =
        p.s.speed (-1) t * cos (t - p.s.angle t) := by
      unfold StripData.tangent railTangent StripData.angle
      rw [inner_eq_coord]
      simp [e1, rot90, eVec, sub_eq_add_neg]
    rw [hfun, hval] at hproj
    have hx_hi : p.s.x t < 0.89 := p.s.hx_hi t hmem
    have hsin115 : (0.89 : ℝ) < sin 1.15 := by
      have h := Real.sin_gt_sub_cube (x := (1.15 : ℝ)) (by norm_num)
      have h1 : (0.89 : ℝ) < (1.15 : ℝ) - (1.15 : ℝ) ^ 3 / 6 := by norm_num
      linarith
    have hang_lo : -(π / 2) < t - p.s.angle t := by
      have ha_lt : arcsin (p.s.x t) < 1.15 := by
        have h115 : (1.15 : ℝ) ∈ Icc (-(π / 2)) (π / 2) :=
          ⟨by linarith [pi_gt_d2], by linarith [pi_gt_d2]⟩
        rw [← Real.arcsin_sin h115.1 h115.2]
        exact Real.arcsin_lt_arcsin (by linarith [p.s.hx_lo t hmem]) (by linarith)
          (Real.sin_le_one 1.15)
      have hH_lo : (-0.40 : ℝ) ≤ p.H := hp.hH_icc.1
      unfold StripData.angle
      linarith [ht.1, hH_lo, pi_gt_d2]
    have hang_hi : t - p.s.angle t < π / 2 := by
      have h0 : 0 < arcsin (p.s.x t) := Real.arcsin_pos.mpr (p.s.x_pos hmem)
      unfold StripData.angle
      linarith [ht.2, hp.hG_icc.2, pi_gt_three]
    exact ⟨hproj, mul_pos (p.s.speed_pos (by norm_num) hmem)
      (cos_pos_of_mem_Ioo ⟨hang_lo, hang_hi⟩)⟩
  have hmono : StrictMonoOn (fun t => p.s.rail (-1) t 1) (Icc p.H p.G) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc p.H p.G)
      (fun t ht => (hd_pos t ht).1.continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]
    intro t ht
    have h := hd_pos t (Ioo_subset_Icc_self ht)
    rw [h.1.deriv]; exact h.2
  exact hmono.monotoneOn ⟨le_rfl, hp.hHG⟩ hg hg.1

/-- 两次复制点 `p.pt 1 (p.pt 1 z)` 的半平面投影判据：
    若 `-0.55 < ⟪z - p.E, p.E - p.O⟫`，则 `p.R < dist p.O (p.pt 1 (p.pt 1 z))`。 -/
lemma clear0_pt2_of_inner_gt {p : Plan} (b : p.Bounds) {z : P}
    (hz : -0.55 < ⟪z - p.E, p.E - p.O⟫) :
    p.R < dist p.O (p.pt 1 (p.pt 1 z)) := by
  have hEO := eo_bounds b
  have hk_pos : 0 < p.k := p.pars.hk_pos
  have hk_hi : p.k < 0.038 := p.width.2
  have hdpos : 0 < dist p.E p.O := by linarith [hEO.2.2.2.2.1]
  have hinner_id : ⟪p.pt 1 (p.pt 1 z) - p.O, p.E - p.O⟫ =
      dist p.E p.O ^ 2 + p.k ^ 2 * ⟪z - p.E, p.E - p.O⟫ := by
    have hsplit : p.pt 1 (p.pt 1 z) - p.O = (p.E - p.O) + (p.k ^ 2) • (z - p.E) := by
      rw [← pt_one_pt_one_sub_E]; abel
    rw [hsplit, inner_add_left, real_inner_self_eq_norm_sq, ← dist_eq_norm, real_inner_smul_left]
  have hcs : ⟪p.pt 1 (p.pt 1 z) - p.O, p.E - p.O⟫ ≤
      dist (p.pt 1 (p.pt 1 z)) p.O * dist p.E p.O := by
    have h := real_inner_le_norm (p.pt 1 (p.pt 1 z) - p.O) (p.E - p.O)
    rwa [← dist_eq_norm, ← dist_eq_norm] at h
  have hk2_hi : p.k ^ 2 < (0.038 : ℝ) ^ 2 := by nlinarith
  have hk2_pos : 0 < p.k ^ 2 := sq_pos_of_pos hk_pos
  have hmargin : -(dist p.E p.O - p.R) * dist p.E p.O < p.k ^ 2 * ⟪z - p.E, p.E - p.O⟫ := by
    have h1 : -0.55 * p.k ^ 2 < p.k ^ 2 * ⟪z - p.E, p.E - p.O⟫ := by
      have h := mul_lt_mul_of_pos_left hz hk2_pos
      linarith
    have h2 : -0.55 * (0.038 : ℝ) ^ 2 < -0.55 * p.k ^ 2 := by nlinarith
    have h3 : -(dist p.E p.O - p.R) * dist p.E p.O < -1.80 * 0.000758 * 0.592 := by
      have hd_pos : 0 < dist p.E p.O - p.R := by linarith [b.diff, b.ml]
      nlinarith [b.diff, b.ml, hEO.2.2.2.2.1]
    linarith
  have hmul : p.R * dist p.E p.O < dist (p.pt 1 (p.pt 1 z)) p.O * dist p.E p.O := by
    nlinarith
  rw [dist_comm p.O (p.pt 1 (p.pt 1 z))]
  exact lt_of_mul_lt_mul_right hmul hdpos.le

/-- **`p.second`（第一次复制的上、下两段短轨）严格空性**。 -/
theorem clear0_second {p : Plan} (b : p.Bounds) :
    p.clear 0 (p.pt 1 '' ground p.second) := by
  have hp := p.pars
  have hEO := eo_bounds b
  have gw := DT.Lean20D.ideal_glue_and_width_eq p.ideal
  have hk_lo : (0.036 : ℝ) < p.k := p.width.1
  have hk_pos : 0 < p.k := hp.hk_pos
  have hex := b.ex; have hey := b.ey
  have htx := b.tx; have hty := b.ty
  have hwx := b.wx; have hwy := b.wy
  simp only [DT.Lean20D.QBox.mem, DT.Lean20D.E0Box, DT.Lean20D.E1Box,
    DT.Lean20D.T0Box, DT.Lean20D.T1Box, DT.Lean20D.W0Box, DT.Lean20D.W1Box] at hex hey htx hty hwx hwy
  norm_num at hex hey htx hty hwx hwy
  -- 从 `pt 1 ptH = W` 和 `pt 1 pbH = T` 反解端点坐标下界
  have hptH0_eq : p.k * (p.s.rail 1 p.H 0 - p.E 0) = p.W 0 - p.E 0 := by
    have h := congrArg (fun q : P => q 0 - p.E 0) gw.2.1
    change p.pt 1 (p.s.rail 1 p.H) 0 - p.E 0 = p.W 0 - p.E 0 at h
    rw [pt_one_eq_simStep] at h
    simpa [simStep, conjY_apply_zero, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using h
  have hpbH0_eq : p.k * (p.s.rail (-1) p.H 0 - p.E 0) = p.T 0 - p.E 0 := by
    have h := congrArg (fun q : P => q 0 - p.E 0) gw.1
    change p.pt 1 (p.s.rail (-1) p.H) 0 - p.E 0 = p.T 0 - p.E 0 at h
    rw [pt_one_eq_simStep] at h
    simpa [simStep, conjY_apply_zero, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using h
  have hpbH1_eq : -p.k * (p.s.rail (-1) p.H 1 - p.E 1) = p.T 1 - p.E 1 := by
    have h := congrArg (fun q : P => q 1 - p.E 1) gw.1
    change p.pt 1 (p.s.rail (-1) p.H) 1 - p.E 1 = p.T 1 - p.E 1 at h
    rw [pt_one_eq_simStep] at h
    simp only [simStep, conjY_apply_one, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] at h
    linarith
  have hptH0_sub : -0.022 ≤ p.s.rail 1 p.H 0 - p.E 0 := by nlinarith
  have hpbH0_sub : -0.397 ≤ p.s.rail (-1) p.H 0 - p.E 0 := by nlinarith
  have hpbH1_sub : -0.839 ≤ p.s.rail (-1) p.H 1 - p.E 1 := by nlinarith
  have htop_mono := (ideal_rail_top_x_strictMono p.ideal).1
  have htop_anti := (ideal_rail_top_y_strictAnti p.ideal).1
  have hbot_mono := (ideal_rail_bot_x_strictMono p.ideal).1
  intro z hz
  rcases hz with ⟨x, hx, rfl⟩
  rcases hx with ⟨s, hs, rfl⟩
  simp only [pow_zero, one_mul, Plan.pt, simIter_zero]
  rcases hs with ⟨q, hq, rfl⟩
  change p.R < dist p.O (p.pt 1 (p.pt 1 q.1))
  apply clear0_pt2_of_inner_gt b
  rw [inner_eq_coord]
  simp only [PiLp.sub_apply]
  rcases hq with ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩
  · -- 上轨 [H, G]
    have hgXG : g ∈ Icc (-p.X) p.G := ⟨hp.hXH.trans hg.1, hg.2⟩
    have hHX : p.H ∈ Icc (-p.X) p.G := ⟨hp.hXH, hp.hHG⟩
    have hGX : p.G ∈ Icc (-p.X) p.G := ⟨hp.hXG, le_rfl⟩
    have hx_ge : p.s.rail 1 p.H 0 ≤ p.s.rail 1 g 0 := htop_mono.monotoneOn hHX hgXG hg.1
    have hy_ge : p.T 1 ≤ p.s.rail 1 g 1 := htop_anti.antitoneOn hgXG hGX hg.2
    have hdx : -0.022 ≤ p.s.rail 1 g 0 - p.E 0 := by linarith
    have hdy : 0 ≤ p.s.rail 1 g 1 - p.E 1 := by linarith
    nlinarith [hEO.1, hEO.2.1, hEO.2.2.1, hEO.2.2.2.1]
  · -- 下轨 [H, G]
    have hgXG : g ∈ Icc (-p.X) p.G := ⟨hp.hXH.trans hg.1, hg.2⟩
    have hHX : p.H ∈ Icc (-p.X) p.G := ⟨hp.hXH, hp.hHG⟩
    have hx_ge : p.s.rail (-1) p.H 0 ≤ p.s.rail (-1) g 0 := hbot_mono.monotoneOn hHX hgXG hg.1
    have hy_ge : p.s.rail (-1) p.H 1 ≤ p.s.rail (-1) g 1 := rail_bot_y_mono_HG p hg
    have hdx : -0.397 ≤ p.s.rail (-1) g 0 - p.E 0 := by linarith
    have hdy : -0.839 ≤ p.s.rail (-1) g 1 - p.E 1 := by linarith
    nlinarith [hEO.1, hEO.2.1, hEO.2.2.1, hEO.2.2.2.1]

/-! ## 5. `p.turn`（换向圆弧）严格空性及总定理 `clear0_T0` -/

/-- 若 `a * cos t + b * sin t ≥ 0` 在 `[c, d]` 上恒成立，则其最小值在端点处取得。 -/
private lemma linear_trig_ge_min {a b c d m : ℝ} (hcd : c ≤ d)
    (hpos : ∀ t ∈ Icc c d, 0 ≤ a * cos t + b * sin t)
    (hc : m ≤ a * cos c + b * sin c)
    (hd : m ≤ a * cos d + b * sin d)
    {θ : ℝ} (hθ : θ ∈ Icc c d) :
    m ≤ a * cos θ + b * sin θ := by
  let f : ℝ → ℝ := fun t => a * cos t + b * sin t
  have hdf : ∀ t, HasDerivAt f (-a * sin t + b * cos t) t := fun t => by
    have h1 : HasDerivAt (fun u => a * cos u) (a * (-sin t)) t := (Real.hasDerivAt_cos t).const_mul a
    have h2 : HasDerivAt (fun u => b * sin u) (b * cos t) t := (Real.hasDerivAt_sin t).const_mul b
    convert h1.add h2 using 1
    ring
  have hddf : ∀ t, HasDerivAt (fun u => -a * sin u + b * cos u) (-f t) t := fun t => by
    have h1 : HasDerivAt (fun u => -a * sin u) (-a * cos t) t :=
      (Real.hasDerivAt_sin t).const_mul (-a)
    have h2 : HasDerivAt (fun u => b * cos u) (b * (-sin t)) t :=
      (Real.hasDerivAt_cos t).const_mul b
    convert h1.add h2 using 1
    dsimp [f]; ring
  have hderiv_eq : deriv f = fun u => -a * sin u + b * cos u :=
    funext fun u => (hdf u).deriv
  have hconc : ConcaveOn ℝ (Icc c d) f := by
    refine concaveOn_of_deriv2_nonpos (convex_Icc c d)
      (fun t _ => (hdf t).continuousAt.continuousWithinAt)
      (fun t _ => (hdf t).differentiableAt.differentiableWithinAt)
      (fun t _ => by
        rw [hderiv_eq]
        exact (hddf t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        change deriv (deriv f) t ≤ 0
        rw [hderiv_eq, (hddf t).deriv]
        linarith [hpos t (Ioo_subset_Icc_self ht)])
  by_cases hlen : c = d
  · subst hlen
    have : θ = c := le_antisymm hθ.2 hθ.1
    rw [this]; exact hc
  · have hlt : 0 < d - c := sub_pos.mpr (lt_of_le_of_ne hcd hlen)
    let w1 : ℝ := (d - θ) / (d - c)
    let w2 : ℝ := (θ - c) / (d - c)
    have hw1 : 0 ≤ w1 := div_nonneg (sub_nonneg.mpr hθ.2) hlt.le
    have hw2 : 0 ≤ w2 := div_nonneg (sub_nonneg.mpr hθ.1) hlt.le
    have hsum : w1 + w2 = 1 := by dsimp [w1, w2]; field_simp [hlt.ne']; ring
    have hconv : w1 * c + w2 * d = θ := by dsimp [w1, w2]; field_simp [hlt.ne']; ring
    have hkey := hconc.2 ⟨le_rfl, hcd⟩ ⟨hcd, le_rfl⟩ hw1 hw2 hsum
    simp only [smul_eq_mul] at hkey
    rw [hconv] at hkey
    calc m = (w1 + w2) * m := by rw [hsum, one_mul]
      _ = w1 * m + w2 * m := add_mul w1 w2 m
      _ ≤ w1 * f c + w2 * f d := add_le_add (mul_le_mul_of_nonneg_left hc hw1)
          (mul_le_mul_of_nonneg_left hd hw2)
      _ ≤ f θ := hkey

/-- **`p.turn`（换向圆弧 `[p.low, p.high]`）严格空性**。 -/
theorem clear0_turn {p : Plan} (b : p.Bounds) :
    p.clear 0 (p.pt 1 '' ground p.turn) := by
  have hp := p.pars
  have hEO := eo_bounds b
  have hlow_ge : (-1.01 : ℝ) ≤ p.low := by
    unfold Plan.low
    linarith [hp.hG_icc.1, hp.hB_ioo.2]
  have hhigh_le : p.high ≤ (0.41 : ℝ) := by
    have hH_lo : (-0.40 : ℝ) ≤ p.H := hp.hH_icc.1
    have hα_pos : 0 < p.α := hp.hα_pos
    unfold Plan.high
    linarith
  have hpos_on : ∀ t ∈ Icc (-1.01 : ℝ) 0.41, 0 ≤ normalVec p 0 * cos t + normalVec p 1 * sin t := by
    intro t ht
    rw [normalVec_zero, normalVec_one]
    have hcos_lb : (0.48 : ℝ) ≤ cos t := by
      have h1 : 1 - t ^ 2 / 2 ≤ cos t := Real.one_sub_sq_div_two_le_cos
      nlinarith [ht.1, ht.2]
    have hsin_ub : sin t ≤ 0.41 := by
      by_cases h0 : t ≤ 0
      · have hle : sin t ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le h0 (by linarith [ht.1, pi_gt_three])
        linarith
      · have hle : sin t ≤ t := Real.sin_le (by linarith)
        linarith [ht.2]
    nlinarith [hEO.1, hEO.2.2.2.1]
  have hcos_101 : (0.4899 : ℝ) ≤ cos (-1.01 : ℝ) := by
    have h := Real.one_sub_sq_div_two_le_cos (x := (-1.01 : ℝ))
    have h1 : (0.4899 : ℝ) ≤ 1 - (-1.01 : ℝ) ^ 2 / 2 := by norm_num
    linarith
  have hsin_101 : sin (-1.01 : ℝ) ≤ (-0.838 : ℝ) := by
    have h := Real.sin_gt_sub_cube (x := (1.01 : ℝ)) (by norm_num)
    have h1 : (0.838 : ℝ) ≤ (1.01 : ℝ) - (1.01 : ℝ) ^ 3 / 6 := by norm_num
    rw [Real.sin_neg]
    linarith
  have hcos_041 : (0.9159 : ℝ) ≤ cos (0.41 : ℝ) := by
    have h := Real.one_sub_sq_div_two_le_cos (x := (0.41 : ℝ))
    have h1 : (0.9159 : ℝ) ≤ 1 - (0.41 : ℝ) ^ 2 / 2 := by norm_num
    linarith
  have hsin_041 : sin (0.41 : ℝ) ≤ (0.41 : ℝ) := Real.sin_le (by norm_num)
  have hc_lb : (0.45 : ℝ) ≤ normalVec p 0 * cos (-1.01 : ℝ) + normalVec p 1 * sin (-1.01 : ℝ) := by
    rw [normalVec_zero, normalVec_one]
    nlinarith [hEO.1, hEO.2.2.1]
  have hd_lb : (0.417 : ℝ) ≤ normalVec p 0 * cos (0.41 : ℝ) + normalVec p 1 * sin (0.41 : ℝ) := by
    rw [normalVec_zero, normalVec_one]
    nlinarith [hEO.1, hEO.2.2.2.1]
  have hOE_inner : ⟪p.O - p.E, normalVec p⟫ =
      -(p.E 0 - p.O 0) ^ 2 + (p.E 1 - p.O 1) ^ 2 := by
    rw [inner_eq_coord, normalVec_zero, normalVec_one]
    simp only [PiLp.sub_apply]
    ring
  have hr_lo : (0.59134 : ℝ) ≤ p.R := by
    have h := b.rr
    simp only [DT.Lean20D.QBox.mem, DT.Lean20D.rStarBox] at h
    norm_num at h
    linarith
  intro z hz
  rcases hz with ⟨x, hx, rfl⟩
  rcases hx with ⟨s, hs, rfl⟩
  simp only [pow_zero, one_mul, Plan.pt, simIter_zero]
  rcases hs with ⟨θ, hθ, rfl⟩
  apply clear0_of_proj_gt b
  have hθ_wide : θ ∈ Icc (-1.01 : ℝ) 0.41 := ⟨hlow_ge.trans hθ.1, hθ.2.trans hhigh_le⟩
  have htrig : (0.417 : ℝ) ≤ normalVec p 0 * cos θ + normalVec p 1 * sin θ :=
    linear_trig_ge_min (by norm_num) hpos_on (by linarith) hd_lb hθ_wide
  have hproj_eq : ⟪switchArcPt p.O p.R θ - p.E, normalVec p⟫ =
      ⟪p.O - p.E, normalVec p⟫ + p.R * (normalVec p 0 * cos θ + normalVec p 1 * sin θ) := by
    unfold switchArcPt
    have hsplit : p.O + p.R • unitVec θ - p.E = (p.O - p.E) + p.R • unitVec θ := by abel
    rw [hsplit, inner_add_left, real_inner_smul_left, inner_eq_coord (unitVec θ)]
    simp only [unitVec_zero, unitVec_one]
    ring
  rw [hproj_eq, hOE_inner]
  nlinarith [hEO.1, hEO.2.1, hEO.2.2.1, hEO.2.2.2.1, b.ml, b.mh]

/-- **总定理**：在仅假设 `b : p.Bounds` 下，完整证明 `p.clear 0 (p.pt 1 '' p.T0)`。 -/
theorem clear0_T0 {p : Plan} (b : p.Bounds) :
    p.clear 0 (p.pt 1 '' p.T0) := by
  unfold Plan.T0 Plan.unit
  rw [ground_union, ground_union, ground_union,
      clear_pt1_union, clear_pt1_union, clear_pt1_union]
  exact ⟨⟨⟨clear0_turn b, clear0_topSite b⟩, clear0_second b⟩, clear0_inner b⟩

/-- 接入 `a : p.Data` 的总定理版本。 -/
theorem clear0_T0_of_data {p : Plan} (a : p.Data) :
    p.clear 0 (p.pt 1 '' p.T0) :=
  clear0_T0 (p.bounds a)

/-! ## 6. 公理审计 -/

#print axioms clear0_of_dist_E_le
#print axioms clear0_of_proj_gt
#print axioms clear0_topSite
#print axioms clear0_extra
#print axioms clear0_rw0
#print axioms clear0_rp0
#print axioms clear0_rr0
#print axioms clear0_inner
#print axioms clear0_second
#print axioms clear0_turn
#print axioms clear0_T0
#print axioms clear0_T0_of_data

end
end DT.Lean21N
