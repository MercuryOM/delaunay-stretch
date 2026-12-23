import Bounds20

/-!
# Lean21L：换向圆弧与复制换向圆的精确比较

独立命名空间：`DT.Lean21L`
唯一写入目录：`scratch/Lean21L`

本模块仅从 `p : Plan` 与 `b : p.Bounds`（结合 `p.ideal` 与 `p.width : 0.036 < p.k < 0.038`，
**无需 `a : p.Data`**）严格证明以下全部命题（无任何假命题，且两处 `touch` 均直接升级为严格 `clear`）：

1. **`clear_one_arc`**：`p.clear 1 p.arc`（进而 **`touch_one_arc`**：`p.touch 1 p.arc`）
   - 第 1 复制圆 `(p.pt 1 p.O, p.k * p.R)` 对原换向圆弧 `p.arc` 严格空。
   - 弧段 `[p.low, p.high]` 上的最小距离在右端点 `p.high`（即 `p.W`）取得（余量约 `0.146 m`），
     由无需导数/反三角的精确三角恒等式证明；尖点 `p.tip`（即 `p.T`）单独核验（余量约 `1.472 m`）。
   - 采用围绕不动点 `p.E` 展开的零相消平方差恒等式：
     `‖z - p.pt 1 p.O‖² - (p.k * p.R)² = ‖z - p.E‖² - 2 * p.k * ⟪z - p.E, conjY (p.O - p.E)⟫ + p.k² * (‖p.O - p.E‖² - p.R²)`，
     结合 `b.diff` 彻底消去 `k² * R²` 相消，使仅用 `p.width` 即可闭合。

2. **`clear_two_arc`**：`p.clear 2 p.arc`（进而 **`touch_two_arc`**：`p.touch 2 p.arc`）
   - 第 2 复制圆 `(p.pt 2 p.O, p.k ^ 2 * p.R)` 对原换向圆弧 `p.arc` 严格空。
   - 利用精确共线恒等式 `p.pt 2 p.O - p.O = (1 - p.k ^ 2) • (p.E - p.O)`，
     弧段 `[p.low, p.high]` 上的最小距离在 `p.high`（`p.W`）取得（余量约 `0.968 m`），
     尖点 `p.tip`（`p.T`）单独核验（余量约 `42.83 m`）。

3. **`clear_zero_fan1`**：`p.clear 0 (p.pt 1 '' p.arc)`
   - 第 0 换向圆 `(p.O, p.R)` 对第一次复制圆弧 `p.pt 1 '' p.arc` 严格空。
   - 利用正锥恒等式 `sin (h - l) * unitVec θ = sin (h - θ) * unitVec l + sin (θ - l) * unitVec h`
     及 `sin (h - l) ≤ sin (h - θ) + sin (θ - l)`（`0 < h - l < π`），
     证明内积 `⟪conjY (p.pt 1 p.O - p.O), unitVec θ⟫` 在 `[p.low, p.high]` 上的最小值在端点
     `p.low` 或 `p.high` 取得，故距离最小值在 `p.pt 1 (p.face.atAngle p.low)`（余量约 `4.792 m`）
     或 `p.pt 1 p.W`（余量约 `1.801 m`）取得；尖点 `p.pt 1 p.T` 单独核验（余量约 `0.620 m`）。

同时提供 `Data` 入口包装（通过 `p.bounds a`），零 `sorry`、零 `admit`、零 `native_decide`、零额外公理。
-/

open Real Set Filter Topology Metric DT DT.Layer20 DT.Path19 DT.Lean20M DT.Anchored19 DT.Lean13E
open scoped RealInnerProductSpace Classical

namespace DT.Lean21L

noncomputable section

/-! ## 第一部分：精确几何与零相消平方差恒等式 -/

lemma conjY_apply_zero (v : P) : conjY v 0 = v 0 := by simp [conjY]
lemma conjY_apply_one (v : P) : conjY v 1 = -v 1 := by simp [conjY]

lemma conjY_conjY (v : P) : conjY (conjY v) = v := by
  apply PiLp.ext; intro i; fin_cases i <;> simp [conjY]

lemma inner_eq_coords (x y : P) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

lemma inner_conjY_symm (x y : P) : ⟪x, conjY y⟫ = ⟪conjY x, y⟫ := by
  rw [inner_eq_coords, inner_eq_coords, conjY_apply_zero, conjY_apply_one,
    conjY_apply_zero, conjY_apply_one]
  ring

lemma face_atAngle_eq (p : Plan) (θ : ℝ) :
    p.face.atAngle θ = p.O + p.R • unitVec θ := by
  rw [Plan.face, DT.Lean15G.switchCircleChart_atAngle]
  rfl

lemma face_atAngle_high (p : Plan) : p.face.atAngle p.high = p.W := by
  rw [face_atAngle_eq, Plan.high, Plan.W, swW, switchExit]
  rfl

lemma face_atAngle_tip (p : Plan) : p.face.atAngle p.tip = p.T := by
  rw [face_atAngle_eq, Plan.tip, Plan.O, swO, switchCenter]
  change (p.T - p.R • unitVec (p.G + p.B)) + p.R • unitVec (p.G + p.B) = p.T
  exact sub_add_cancel _ _

lemma pt_one_sub_E (p : Plan) (z : P) :
    p.pt 1 z - p.E = p.k • conjY (z - p.E) := by
  rw [Plan.pt, simIter_succ, simIter_zero, simStep, add_sub_cancel_left]

lemma pt_two_sub_E (p : Plan) (z : P) :
    p.pt 2 z - p.E = p.k ^ 2 • (z - p.E) := by
  have h1 : p.pt 1 z - p.E = p.k • conjY (z - p.E) := pt_one_sub_E p z
  have h2 : p.pt 2 z - p.E = p.k • conjY (p.pt 1 z - p.E) := by
    change simIter p.E p.k (1 + 1) z - p.E = p.k • conjY (simIter p.E p.k 1 z - p.E)
    rw [simIter_succ, simStep, add_sub_cancel_left]
  rw [h2, h1]
  apply PiLp.ext; intro i; fin_cases i <;> simp [conjY] <;> ring

lemma pt1_O_sub_O_zero (p : Plan) :
    (p.pt 1 p.O - p.O) 0 = (1 - p.k) * (p.E 0 - p.O 0) := by
  have h : p.pt 1 p.O - p.O = (p.pt 1 p.O - p.E) + (p.E - p.O) := by abel
  rw [h, pt_one_sub_E]
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, conjY_apply_zero, smul_eq_mul]
  ring

lemma pt1_O_sub_O_one (p : Plan) :
    (p.pt 1 p.O - p.O) 1 = (1 + p.k) * (p.E 1 - p.O 1) := by
  have h : p.pt 1 p.O - p.O = (p.pt 1 p.O - p.E) + (p.E - p.O) := by abel
  rw [h, pt_one_sub_E]
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, conjY_apply_one, smul_eq_mul]
  ring

lemma pt2_O_sub_O (p : Plan) :
    p.pt 2 p.O - p.O = (1 - p.k ^ 2) • (p.E - p.O) := by
  have h : p.pt 2 p.O - p.O = (p.pt 2 p.O - p.E) + (p.E - p.O) := by abel
  rw [h, pt_two_sub_E]
  apply PiLp.ext; intro i; fin_cases i <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] <;> ring

/-- 围绕 `p.E` 展开的第 1 复制圆平方距离差（消除 `k² R²` 相消）。 -/
lemma dist_sq_sub_r1_sq (p : Plan) (z : P) :
    dist (p.pt 1 p.O) z ^ 2 - (p.k * p.R) ^ 2 =
      dist z p.E ^ 2 - 2 * p.k * ⟪z - p.E, conjY (p.O - p.E)⟫ +
        p.k ^ 2 * (dist p.E p.O ^ 2 - p.R ^ 2) := by
  have hsub : z - p.pt 1 p.O = (z - p.E) - p.k • conjY (p.O - p.E) := by
    rw [← pt_one_sub_E p p.O]; abel
  rw [dist_comm (p.pt 1 p.O) z, dist_eq_norm, hsub, norm_sub_sq_real, inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, conjY_norm,
    ← dist_eq_norm, ← dist_eq_norm, dist_comm p.O p.E]
  ring

/-- 围绕 `p.E` 展开的第 2 复制圆平方距离差（消除 `k⁴ R²` 相消）。 -/
lemma dist_sq_sub_r2_sq (p : Plan) (z : P) :
    dist (p.pt 2 p.O) z ^ 2 - (p.k ^ 2 * p.R) ^ 2 =
      dist z p.E ^ 2 - 2 * p.k ^ 2 * ⟪z - p.E, p.O - p.E⟫ +
        p.k ^ 4 * (dist p.E p.O ^ 2 - p.R ^ 2) := by
  have hsub : z - p.pt 2 p.O = (z - p.E) - p.k ^ 2 • (p.O - p.E) := by
    rw [← pt_two_sub_E p p.O]; abel
  rw [dist_comm (p.pt 2 p.O) z, dist_eq_norm, hsub, norm_sub_sq_real, inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    ← dist_eq_norm, ← dist_eq_norm, dist_comm p.O p.E]
  ring

/-- 围绕 `p.E` 展开的第 0 换向圆对 `p.pt 1 z` 的平方距离差（消除 `R²` 相消）。 -/
lemma dist_pt1_sq_sub_r0_sq (p : Plan) (z : P) :
    dist p.O (p.pt 1 z) ^ 2 - p.R ^ 2 =
      (dist p.E p.O ^ 2 - p.R ^ 2) + 2 * p.k * ⟪p.E - p.O, conjY (z - p.E)⟫ +
        p.k ^ 2 * dist z p.E ^ 2 := by
  have hsub : p.pt 1 z - p.O = (p.E - p.O) + p.k • conjY (z - p.E) := by
    rw [← pt_one_sub_E p z]; abel
  rw [dist_comm p.O (p.pt 1 z), dist_eq_norm, hsub, norm_add_sq_real, inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, conjY_norm,
    ← dist_eq_norm, ← dist_eq_norm]
  ring

/-! ## 第二部分：无导数、无反三角的圆弧距离极值引理 -/

/-- 若区间长度不超过 `π`，且向量 `v` 与右端点方向 `unitVec h` 的内积与正向叉积均非负，
    则 `⟪v, unitVec θ⟫` 在 `[l, h]` 上于右端点 `h` 达到最大值。 -/
lemma inner_unitVec_le_right {v : P} {l h θ : ℝ}
    (hθ : θ ∈ Icc l h) (hlen : h - l ≤ π)
    (hdot : 0 ≤ v 0 * cos h + v 1 * sin h)
    (hdet : 0 ≤ v 1 * cos h - v 0 * sin h) :
    ⟪v, unitVec θ⟫ ≤ ⟪v, unitVec h⟫ := by
  set δ := h - θ
  have hδ0 : 0 ≤ δ := sub_nonneg.mpr hθ.2
  have hδpi : δ ≤ π := (sub_le_sub_left hθ.1 h).trans hlen
  have hsin : 0 ≤ sin δ := sin_nonneg_of_nonneg_of_le_pi hδ0 hδpi
  have hcos : 0 ≤ 1 - cos δ := by linarith [cos_le_one δ]
  have hθeq : θ = h - δ := by simp [δ]
  have hdiff : ⟪v, unitVec h⟫ - ⟪v, unitVec θ⟫ =
      (v 0 * cos h + v 1 * sin h) * (1 - cos δ) +
      (v 1 * cos h - v 0 * sin h) * sin δ := by
    rw [inner_eq_coords, inner_eq_coords, hθeq]
    simp only [unitVec_zero, unitVec_one, cos_sub, sin_sub]
    ring
  nlinarith [mul_nonneg hdot hcos, mul_nonneg hdet hsin]

/-- 圆弧 `[l, h]` 上点到定点 `Q` 的距离在右端点 `h` 处取得最小值的充分判别式。 -/
lemma dist_circle_ge_right {Q O : P} {R l h θ : ℝ} (hR : 0 ≤ R)
    (hθ : θ ∈ Icc l h) (hlen : h - l ≤ π)
    (hdot : 0 ≤ (Q 0 - O 0) * cos h + (Q 1 - O 1) * sin h)
    (hdet : 0 ≤ (Q 1 - O 1) * cos h - (Q 0 - O 0) * sin h) :
    dist Q (O + R • unitVec h) ≤ dist Q (O + R • unitVec θ) := by
  have hinner : ⟪Q - O, unitVec θ⟫ ≤ ⟪Q - O, unitVec h⟫ := by
    refine inner_unitVec_le_right hθ hlen ?_ ?_ <;> (simp only [PiLp.sub_apply]; linarith)
  have hnorm_u : ∀ t : ℝ, ‖unitVec t‖ = 1 := DT.Lean20N.norm_unitVec_eq_one
  have hsq : dist Q (O + R • unitVec θ) ^ 2 - dist Q (O + R • unitVec h) ^ 2 =
      2 * R * (⟪Q - O, unitVec h⟫ - ⟪Q - O, unitVec θ⟫) := by
    have e1 : Q - (O + R • unitVec θ) = (Q - O) - R • unitVec θ := by abel
    have e2 : Q - (O + R • unitVec h) = (Q - O) - R • unitVec h := by abel
    rw [dist_eq_norm, dist_eq_norm, e1, e2,
      norm_sub_sq_real (Q - O) (R • unitVec θ),
      norm_sub_sq_real (Q - O) (R • unitVec h),
      inner_smul_right, inner_smul_right, norm_smul, norm_smul, hnorm_u θ, hnorm_u h]
    ring
  have hge : dist Q (O + R • unitVec h) ^ 2 ≤ dist Q (O + R • unitVec θ) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 2 * R by linarith) (sub_nonneg.mpr hinner)]
  exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp hge

/-- 正锥引理：当 `l < h` 且 `h - l < π` 时，`⟪u, unitVec θ⟫` 若在两端点均非负，
    则在 `[l, h]` 上不小于两端点的较小值。 -/
lemma inner_unitVec_ge_min_endpoints {u : P} {l h θ : ℝ}
    (hθ : θ ∈ Icc l h) (hlh : l < h) (hlen : h - l < π)
    (hl_nn : 0 ≤ ⟪u, unitVec l⟫) (hh_nn : 0 ≤ ⟪u, unitVec h⟫) :
    min ⟪u, unitVec l⟫ ⟪u, unitVec h⟫ ≤ ⟪u, unitVec θ⟫ := by
  have hshl_pos : 0 < sin (h - l) := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlh) hlen
  have h1 : 0 ≤ sin (h - θ) :=
    sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hθ.2) ((sub_le_sub_left hθ.1 h).trans hlen.le)
  have h2 : 0 ≤ sin (θ - l) :=
    sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hθ.1) ((sub_le_sub_right hθ.2 l).trans hlen.le)
  have hcomb_cos : sin (h - l) * cos θ = sin (h - θ) * cos l + sin (θ - l) * cos h := by
    have : sin (h - θ) * cos l + sin (θ - l) * cos h =
        ((sin h * cos θ - cos h * sin θ) * cos l) +
        ((sin θ * cos l - cos θ * sin l) * cos h) := by
      simp only [sin_sub]
    rw [this, sin_sub]
    ring
  have hcomb_sin : sin (h - l) * sin θ = sin (h - θ) * sin l + sin (θ - l) * sin h := by
    have : sin (h - θ) * sin l + sin (θ - l) * sin h =
        ((sin h * cos θ - cos h * sin θ) * sin l) +
        ((sin θ * cos l - cos θ * sin l) * sin h) := by
      simp only [sin_sub]
    rw [this, sin_sub]
    ring
  have hcomb : sin (h - l) * ⟪u, unitVec θ⟫ =
      sin (h - θ) * ⟪u, unitVec l⟫ + sin (θ - l) * ⟪u, unitVec h⟫ := by
    simp only [inner_eq_coords, unitVec_zero, unitVec_one]
    calc sin (h - l) * (u 0 * cos θ + u 1 * sin θ)
        = u 0 * (sin (h - l) * cos θ) + u 1 * (sin (h - l) * sin θ) := by ring
      _ = u 0 * (sin (h - θ) * cos l + sin (θ - l) * cos h) +
          u 1 * (sin (h - θ) * sin l + sin (θ - l) * sin h) := by rw [hcomb_cos, hcomb_sin]
      _ = sin (h - θ) * (u 0 * cos l + u 1 * sin l) +
          sin (θ - l) * (u 0 * cos h + u 1 * sin h) := by ring
  have hsum_ge : sin (h - l) ≤ sin (h - θ) + sin (θ - l) := by
    set d := (h - l) / 2
    set t := θ - (h + l) / 2
    have hd0 : 0 < d := by simp [d]; linarith
    have hdpi : d < π / 2 := by simp [d]; linarith
    have ht_abs : |t| ≤ d := by
      rw [abs_le]; constructor <;> simp [t, d] <;> linarith [hθ.1, hθ.2]
    have hcos_ge : cos d ≤ cos t := by
      rw [← cos_abs t]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg t, by linarith [ht_abs, hdpi]⟩
        ⟨hd0.le, by linarith [hdpi]⟩
        ht_abs
    have hsin_d_pos : 0 < sin d := sin_pos_of_pos_of_lt_pi hd0 (by linarith [hdpi, pi_pos])
    have heq_lhs : sin (h - θ) + sin (θ - l) = 2 * sin d * cos t := by
      have e1 : h - θ = d - t := by simp [d, t]; ring
      have e2 : θ - l = d + t := by simp [d, t]; ring
      rw [e1, e2, sin_sub, sin_add]; ring
    have heq_rhs : sin (h - l) = 2 * sin d * cos d := by
      have e : h - l = 2 * d := by simp [d]; ring
      rw [e, sin_two_mul]
    rw [heq_lhs, heq_rhs]
    exact mul_le_mul_of_nonneg_left hcos_ge (by linarith)
  have hm_nn : 0 ≤ min ⟪u, unitVec l⟫ ⟪u, unitVec h⟫ := le_min hl_nn hh_nn
  have hmul : sin (h - l) * min ⟪u, unitVec l⟫ ⟪u, unitVec h⟫ ≤ sin (h - l) * ⟪u, unitVec θ⟫ := by
    rw [hcomb]
    calc sin (h - l) * min ⟪u, unitVec l⟫ ⟪u, unitVec h⟫
        ≤ (sin (h - θ) + sin (θ - l)) * min ⟪u, unitVec l⟫ ⟪u, unitVec h⟫ :=
          mul_le_mul_of_nonneg_right hsum_ge hm_nn
      _ = sin (h - θ) * min ⟪u, unitVec l⟫ ⟪u, unitVec h⟫ +
          sin (θ - l) * min ⟪u, unitVec l⟫ ⟪u, unitVec h⟫ := by ring
      _ ≤ sin (h - θ) * ⟪u, unitVec l⟫ + sin (θ - l) * ⟪u, unitVec h⟫ :=
          add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) h1)
                     (mul_le_mul_of_nonneg_left (min_le_right _ _) h2)
  exact le_of_mul_le_mul_left hmul hshl_pos

/-- 第 0 圆到 `p.pt 1 (p.face.atAngle θ)` 的距离在 `[p.low, p.high]` 上的端点下界。 -/
lemma dist_pt1_arc_ge_min_endpoints (p : Plan) {θ : ℝ}
    (hθ : θ ∈ Icc p.low p.high) (hlen : p.high - p.low < π)
    (hl_nn : 0 ≤ ⟪conjY (p.pt 1 p.O - p.O), unitVec p.low⟫)
    (hh_nn : 0 ≤ ⟪conjY (p.pt 1 p.O - p.O), unitVec p.high⟫) :
    min (dist p.O (p.pt 1 (p.face.atAngle p.low))) (dist p.O (p.pt 1 (p.face.atAngle p.high))) ≤
      dist p.O (p.pt 1 (p.face.atAngle θ)) := by
  have hmin := inner_unitVec_ge_min_endpoints hθ p.corners.1 hlen hl_nn hh_nn
  have hsq_eq : ∀ t : ℝ, dist p.O (p.pt 1 (p.face.atAngle t)) ^ 2 =
      ‖p.pt 1 p.O - p.O‖ ^ 2 + (p.k * p.R) ^ 2 +
        2 * p.k * p.R * ⟪conjY (p.pt 1 p.O - p.O), unitVec t⟫ := by
    intro t
    have hsub : p.pt 1 (p.face.atAngle t) - p.O =
        (p.pt 1 p.O - p.O) + (p.k * p.R) • conjY (unitVec t) := by
      have h1 : p.pt 1 (p.face.atAngle t) - p.pt 1 p.O =
          p.k • conjY (p.face.atAngle t - p.O) := by
        have := pt_one_sub_E p (p.face.atAngle t)
        have := pt_one_sub_E p p.O
        have hdiff : p.pt 1 (p.face.atAngle t) - p.pt 1 p.O =
            (p.pt 1 (p.face.atAngle t) - p.E) - (p.pt 1 p.O - p.E) := by abel
        rw [hdiff, pt_one_sub_E, pt_one_sub_E, ← smul_sub, ← conjY_sub]
        congr 2; abel
      have h2 : p.face.atAngle t - p.O = p.R • unitVec t := by
        rw [face_atAngle_eq, add_sub_cancel_left]
      have h3 : p.k • conjY (p.R • unitVec t) = (p.k * p.R) • conjY (unitVec t) := by
        apply PiLp.ext; intro i; fin_cases i <;> simp [conjY] <;> ring
      have : p.pt 1 (p.face.atAngle t) - p.O =
          (p.pt 1 p.O - p.O) + (p.pt 1 (p.face.atAngle t) - p.pt 1 p.O) := by abel
      rw [this, h1, h2, h3]
    rw [dist_comm p.O, dist_eq_norm, hsub, norm_add_sq_real, inner_smul_right,
      inner_conjY_symm, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, conjY_norm,
      DT.Lean20N.norm_unitVec_eq_one]
    ring
  have hc_nn : 0 ≤ 2 * p.k * p.R := by
    have hk := p.width.1; have hR := p.rpos; positivity
  rcases le_total ⟪conjY (p.pt 1 p.O - p.O), unitVec p.low⟫
                  ⟪conjY (p.pt 1 p.O - p.O), unitVec p.high⟫ with hle | hle
  · refine (min_le_left _ _).trans ?_
    have hsq : dist p.O (p.pt 1 (p.face.atAngle p.low)) ^ 2 ≤
        dist p.O (p.pt 1 (p.face.atAngle θ)) ^ 2 := by
      rw [hsq_eq p.low, hsq_eq θ]
      rw [min_eq_left hle] at hmin
      nlinarith [mul_le_mul_of_nonneg_left hmin hc_nn]
    exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp hsq
  · refine (min_le_right _ _).trans ?_
    have hsq : dist p.O (p.pt 1 (p.face.atAngle p.high)) ^ 2 ≤
        dist p.O (p.pt 1 (p.face.atAngle θ)) ^ 2 := by
      rw [hsq_eq p.high, hsq_eq θ]
      rw [min_eq_right hle] at hmin
      nlinarith [mul_le_mul_of_nonneg_left hmin hc_nn]
    exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp hsq

/-! ## 第三部分：从 `p.ideal` 与 `p.Bounds` 提取基础角与三角包围 -/

lemma low_high_span_lt_pi (p : Plan) : p.high - p.low < π := by
  have d := DT.Lean20D.ideal_domains p.ideal
  have hg := d.1
  have hb := d.2.1
  have ha := d.2.2.1
  have hh := d.2.2.2.1
  simp only [DT.Anchored19.gTIv, DT.Anchored19.bTIv, DT.Anchored19.aTIv, DT.Anchored19.hTIv,
    DT.Anchored19.Iv.mem] at hg hb ha hh
  norm_num [DT.Anchored19.GGZ, DT.Anchored19.BBZ, DT.Anchored19.RTIGHTZ,
    DT.Anchored19.SR, DT.Anchored19.S] at hg hb ha hh
  change -p.H - p.α - (p.G - p.B) < π
  have hH_eq : p.H = hOf p.G p.B := rfl
  have ha_eq : p.α = switchA p.B := rfl
  linarith [hg.1, hb.2, ha.1, hh.1, pi_gt_three]

lemma R_mul_cos_high (p : Plan) : p.R * cos p.high = p.W 0 - p.O 0 := by
  have h := congrArg (fun q : P => q 0) (face_atAngle_high p)
  rw [face_atAngle_eq] at h
  simp only [PiLp.add_apply, PiLp.smul_apply, unitVec_zero, smul_eq_mul] at h
  linarith

lemma R_mul_sin_high (p : Plan) : p.R * sin p.high = p.W 1 - p.O 1 := by
  have h := congrArg (fun q : P => q 1) (face_atAngle_high p)
  rw [face_atAngle_eq] at h
  simp only [PiLp.add_apply, PiLp.smul_apply, unitVec_one, smul_eq_mul] at h
  linarith

lemma cos_sin_low_boxes (p : Plan) :
    (0.5435 : ℝ) ≤ cos p.low ∧ cos p.low ≤ 0.5436 ∧
    (-0.8394 : ℝ) ≤ sin p.low ∧ sin p.low ≤ (-0.8393 : ℝ) := by
  have t := DT.Lean20D.ideal_trig_and_x_boxes p.ideal
  have hcosG : DT.Lean20D.cosGBox.mem (cos p.G) := t.1
  have hsinG : DT.Lean20D.sinGBox.mem (sin p.G) := t.2.1
  have hsinB : DT.Lean20D.sinBBox.mem (sin p.B) := t.2.2.2.2.1
  simp only [DT.Lean20D.QBox.mem, DT.Lean20D.cosGBox, DT.Lean20D.sinGBox, DT.Lean20D.sinBBox]
    at hcosG hsinG hsinB
  norm_num at hcosG hsinG hsinB
  have hcosB_nn : 0 ≤ cos p.B :=
    cos_nonneg_of_mem_Icc ⟨by linarith [p.pars.hB_pos, pi_pos], p.pars.hB_lt_pi2.le⟩
  have hcosB_sq : cos p.B ^ 2 = 1 - sin p.B ^ 2 := by linarith [sin_sq_add_cos_sq p.B]
  have hcosB_lo : (0.756890 : ℝ) ≤ cos p.B := by nlinarith [hsinB.1, hsinB.2, hcosB_sq, hcosB_nn]
  have hcosB_hi : cos p.B ≤ (0.756892 : ℝ) := by nlinarith [hsinB.1, hsinB.2, hcosB_sq, hcosB_nn]
  have hc : cos p.low = cos p.G * cos p.B + sin p.G * sin p.B := by
    rw [Plan.low, cos_sub]
  have hs : sin p.low = sin p.G * cos p.B - cos p.G * sin p.B := by
    rw [Plan.low, sin_sub]
  rw [hc, hs]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    nlinarith [hcosG.1, hcosG.2, hsinG.1, hsinG.2, hsinB.1, hsinB.2, hcosB_lo, hcosB_hi]

lemma EO_sq_sub_R_sq_lb (p : Plan) (b : p.Bounds) :
    (0.001615 : ℝ) < dist p.E p.O ^ 2 - p.R ^ 2 := by
  have hR := b.rr
  unfold DT.Lean20D.QBox.mem DT.Lean20D.rStarBox at hR
  norm_num at hR
  have hdiff : (0.0013644 : ℝ) < dist p.E p.O - p.R := by linarith [b.diff, b.ml]
  have hpos : 0 < dist p.E p.O + p.R := by linarith [hR.1, dist_nonneg (x := p.E) (y := p.O)]
  have hfac : dist p.E p.O ^ 2 - p.R ^ 2 = (dist p.E p.O - p.R) * (dist p.E p.O + p.R) := by ring
  rw [hfac]
  nlinarith [hdiff, hR.1]

/-- 统一提取 `E, O, W, T, R` 的 `ℚ` 区间，便于干净的 `nlinarith` 闭合。 -/
private lemma bounds_nums (p : Plan) (b : p.Bounds) :
    (1.06117803 : ℝ) ≤ p.E 0 ∧ p.E 0 ≤ 1.06117858 ∧
    (-0.10599023 : ℝ) ≤ p.E 1 ∧ p.E 1 ≤ -0.10598971 ∧
    (0.50901968 : ℝ) ≤ p.O 0 ∧ p.O 0 ≤ 0.50902033 ∧
    (-0.32146707 : ℝ) ≤ p.O 1 ∧ p.O 1 ≤ -0.32146663 ∧
    (1.06042732 : ℝ) ≤ p.W 0 ∧ p.W 0 ≤ 1.06042777 ∧
    (-0.10783167 : ℝ) ≤ p.W 1 ∧ p.W 1 ≤ -0.10783133 ∧
    (1.04694035 : ℝ) ≤ p.T 0 ∧ p.T 0 ≤ 1.04694078 ∧
    (-0.07584167 : ℝ) ≤ p.T 1 ∧ p.T 1 ≤ -0.07584136 ∧
    (0.59134610 : ℝ) ≤ p.R ∧ p.R ≤ 0.59134631 := by
  have he0 := b.ex; have he1 := b.ey
  have ho0 := b.ox; have ho1 := b.oy
  have hw0 := b.wx; have hw1 := b.wy
  have ht0 := b.tx; have ht1 := b.ty
  have hrr := b.rr
  simp only [DT.Lean20D.QBox.mem, DT.Lean20D.E0Box, DT.Lean20D.E1Box,
    DT.Lean20D.OStar0Box, DT.Lean20D.OStar1Box, DT.Lean20D.W0Box, DT.Lean20D.W1Box,
    DT.Lean20D.T0Box, DT.Lean20D.T1Box, DT.Lean20D.rStarBox] at he0 he1 ho0 ho1 hw0 hw1 ht0 ht1 hrr
  norm_num at he0 he1 ho0 ho1 hw0 hw1 ht0 ht1 hrr ⊢
  exact ⟨he0.1, he0.2, he1.1, he1.2, ho0.1, ho0.2, ho1.1, ho1.2,
    hw0.1, hw0.2, hw1.1, hw1.2, ht0.1, ht0.2, ht1.1, ht1.2, hrr.1, hrr.2⟩

/-! ## 第四部分：主定理 — `clear 1`、`touch 1`、`clear 2`、`touch 2`、`clear 0 (pt 1 '' arc)` -/

/-- **主定理 1（升级 `touch 1 p.arc`）**：第 1 复制圆对原换向圆弧严格空。 -/
theorem clear_one_arc (p : Plan) (b : p.Bounds) : p.clear 1 p.arc := by
  have ⟨he0l, he0h, he1l, he1h, ho0l, ho0h, ho1l, ho1h,
    hw0l, hw0h, hw1l, hw1h, ht0l, ht0h, ht1l, ht1h, _, _⟩ := bounds_nums p b
  have ⟨hkl, hkh⟩ := p.width
  have hRpos := p.rpos
  have hEO := EO_sq_sub_R_sq_lb p b
  have hWE0_lo : (-0.0007513 : ℝ) ≤ p.W 0 - p.E 0 := by linarith
  have hWE0_hi : p.W 0 - p.E 0 ≤ (-0.0007502 : ℝ) := by linarith
  have hWE1_lo : (-0.0018420 : ℝ) ≤ p.W 1 - p.E 1 := by linarith
  have hWE1_hi : p.W 1 - p.E 1 ≤ (-0.0018411 : ℝ) := by linarith
  have hOE0_lo : (-0.5521589 : ℝ) ≤ p.O 0 - p.E 0 := by linarith
  have hOE0_hi : p.O 0 - p.E 0 ≤ (-0.5521577 : ℝ) := by linarith
  have hOE1_lo : (-0.2154774 : ℝ) ≤ p.O 1 - p.E 1 := by linarith
  have hOE1_hi : p.O 1 - p.E 1 ≤ (-0.2154764 : ℝ) := by linarith
  have hTE0_lo : (-0.0142383 : ℝ) ≤ p.T 0 - p.E 0 := by linarith
  have hTE0_hi : p.T 0 - p.E 0 ≤ (-0.0142372 : ℝ) := by linarith
  have hTE1_lo : (0.0301480 : ℝ) ≤ p.T 1 - p.E 1 := by linarith
  have hTE1_hi : p.T 1 - p.E 1 ≤ (0.0301489 : ℝ) := by linarith
  have hWO0_lo : (0.5514069 : ℝ) ≤ p.W 0 - p.O 0 := by linarith
  have hWO0_hi : p.W 0 - p.O 0 ≤ (0.5514081 : ℝ) := by linarith
  have hWO1_lo : (0.2136349 : ℝ) ≤ p.W 1 - p.O 1 := by linarith
  have hWO1_hi : p.W 1 - p.O 1 ≤ (0.2136358 : ℝ) := by linarith
  have hW_strict : p.k * p.R < dist (p.pt 1 p.O) p.W := by
    have hsq : 0 < dist (p.pt 1 p.O) p.W ^ 2 - (p.k * p.R) ^ 2 := by
      rw [dist_sq_sub_r1_sq]
      have hd : dist p.W p.E ^ 2 = (p.W 0 - p.E 0) ^ 2 + (p.W 1 - p.E 1) ^ 2 := by
        rw [dist_eq_norm, norm2]; simp [PiLp.sub_apply]; ring
      have hi : ⟪p.W - p.E, conjY (p.O - p.E)⟫ =
          (p.W 0 - p.E 0) * (p.O 0 - p.E 0) - (p.W 1 - p.E 1) * (p.O 1 - p.E 1) := by
        rw [inner_eq_coords]; simp [conjY, PiLp.sub_apply]; ring
      rw [hd, hi]
      have h1 : (0.00000394 : ℝ) < (p.W 0 - p.E 0) ^ 2 + (p.W 1 - p.E 1) ^ 2 := by
        have p1 : (0.000000562 : ℝ) < (p.W 0 - p.E 0) ^ 2 := by nlinarith only [hWE0_hi]
        have p2 : (0.000003389 : ℝ) < (p.W 1 - p.E 1) ^ 2 := by nlinarith only [hWE1_hi]
        linarith
      have h2 : (p.W 0 - p.E 0) * (p.O 0 - p.E 0) - (p.W 1 - p.E 1) * (p.O 1 - p.E 1) <
          (0.0000185 : ℝ) := by
        have q1 : (p.W 0 - p.E 0) * (p.O 0 - p.E 0) ≤ (-0.0007513) * (-0.5521589) := by
          nlinarith only [hWE0_lo, hWE0_hi, hOE0_lo, hOE0_hi]
        have q2 : (-0.0018411) * (-0.2154764) ≤ (p.W 1 - p.E 1) * (p.O 1 - p.E 1) := by
          nlinarith only [hWE1_lo, hWE1_hi, hOE1_lo, hOE1_hi]
        linarith
      have hcr : 2 * p.k * ((p.W 0 - p.E 0) * (p.O 0 - p.E 0) -
          (p.W 1 - p.E 1) * (p.O 1 - p.E 1)) ≤ 2 * (0.038 : ℝ) * (0.0000185 : ℝ) := by
        nlinarith only [hkh, hkl, h2]
      have hk2 : (0.001296 : ℝ) < p.k ^ 2 := by nlinarith only [hkl]
      have hterm : (0.001296 : ℝ) * (0.001615 : ℝ) ≤ p.k ^ 2 * (dist p.E p.O ^ 2 - p.R ^ 2) := by
        nlinarith only [hk2, hEO]
      linarith
    have hr_nn : 0 ≤ p.k * p.R := by positivity
    nlinarith only [dist_nonneg (x := p.pt 1 p.O) (y := p.W), hsq, hr_nn]
  have hT_strict : p.k * p.R < dist (p.pt 1 p.O) p.T := by
    have hsq : 0 < dist (p.pt 1 p.O) p.T ^ 2 - (p.k * p.R) ^ 2 := by
      rw [dist_sq_sub_r1_sq]
      have hd : dist p.T p.E ^ 2 = (p.T 0 - p.E 0) ^ 2 + (p.T 1 - p.E 1) ^ 2 := by
        rw [dist_eq_norm, norm2]; simp [PiLp.sub_apply]; ring
      have hi : ⟪p.T - p.E, conjY (p.O - p.E)⟫ =
          (p.T 0 - p.E 0) * (p.O 0 - p.E 0) - (p.T 1 - p.E 1) * (p.O 1 - p.E 1) := by
        rw [inner_eq_coords]; simp [conjY, PiLp.sub_apply]; ring
      rw [hd, hi]
      have h1 : (0.00110 : ℝ) < (p.T 0 - p.E 0) ^ 2 + (p.T 1 - p.E 1) ^ 2 := by
        have p1 : (0.00020 : ℝ) < (p.T 0 - p.E 0) ^ 2 := by nlinarith only [hTE0_hi]
        have p2 : (0.00090 : ℝ) < (p.T 1 - p.E 1) ^ 2 := by nlinarith only [hTE1_lo]
        linarith
      have h2 : (p.T 0 - p.E 0) * (p.O 0 - p.E 0) - (p.T 1 - p.E 1) * (p.O 1 - p.E 1) <
          (0.0145 : ℝ) := by
        have q1 : (p.T 0 - p.E 0) * (p.O 0 - p.E 0) ≤ (-0.0142383) * (-0.5521589) := by
          nlinarith only [hTE0_lo, hTE0_hi, hOE0_lo, hOE0_hi]
        have q2 : (0.0301489) * (-0.2154774) ≤ (p.T 1 - p.E 1) * (p.O 1 - p.E 1) := by
          nlinarith only [hTE1_lo, hTE1_hi, hOE1_lo, hOE1_hi]
        linarith
      have hcr : 2 * p.k * ((p.T 0 - p.E 0) * (p.O 0 - p.E 0) -
          (p.T 1 - p.E 1) * (p.O 1 - p.E 1)) ≤ 2 * (0.038 : ℝ) * (0.0145 : ℝ) := by
        nlinarith only [hkh, hkl, h2]
      have hk2 : (0.001296 : ℝ) < p.k ^ 2 := by nlinarith only [hkl]
      have hterm : (0.001296 : ℝ) * (0.001615 : ℝ) ≤ p.k ^ 2 * (dist p.E p.O ^ 2 - p.R ^ 2) := by
        nlinarith only [hk2, hEO]
      linarith
    have hr_nn : 0 ≤ p.k * p.R := by positivity
    nlinarith only [dist_nonneg (x := p.pt 1 p.O) (y := p.T), hsq, hr_nn]
  intro z hz
  simp only [pow_one]
  change z ∈ insert (p.face.atAngle p.tip) (p.face.atAngle '' Icc p.low p.high) at hz
  rcases hz with rfl | ⟨θ, hθ, rfl⟩
  · rw [face_atAngle_tip]; exact hT_strict
  · have hdot : 0 ≤ (p.pt 1 p.O 0 - p.O 0) * cos p.high + (p.pt 1 p.O 1 - p.O 1) * sin p.high := by
      have hm : 0 ≤ ((p.pt 1 p.O - p.O) 0 * (p.W 0 - p.O 0) +
          (p.pt 1 p.O - p.O) 1 * (p.W 1 - p.O 1)) := by
        rw [pt1_O_sub_O_zero, pt1_O_sub_O_one]
        have a1 : (0.53 : ℝ) ≤ (1 - p.k) * (p.E 0 - p.O 0) := by nlinarith only [hkh, hOE0_hi]
        have a2 : (0.22 : ℝ) ≤ (1 + p.k) * (p.E 1 - p.O 1) := by nlinarith only [hkl, hOE1_hi]
        nlinarith only [a1, a2, hWO0_lo, hWO1_lo]
      have hrew : (p.pt 1 p.O 0 - p.O 0) * (p.W 0 - p.O 0) +
          (p.pt 1 p.O 1 - p.O 1) * (p.W 1 - p.O 1) =
          p.R * ((p.pt 1 p.O 0 - p.O 0) * cos p.high + (p.pt 1 p.O 1 - p.O 1) * sin p.high) := by
        rw [← R_mul_cos_high p, ← R_mul_sin_high p]; ring
      rw [PiLp.sub_apply, PiLp.sub_apply, hrew] at hm
      exact nonneg_of_mul_nonneg_right hm hRpos
    have hdet : 0 ≤ (p.pt 1 p.O 1 - p.O 1) * cos p.high - (p.pt 1 p.O 0 - p.O 0) * sin p.high := by
      have hm : 0 ≤ ((p.pt 1 p.O - p.O) 1 * (p.W 0 - p.O 0) -
          (p.pt 1 p.O - p.O) 0 * (p.W 1 - p.O 1)) := by
        rw [pt1_O_sub_O_zero, pt1_O_sub_O_one]
        have a1 : (1 - p.k) * (p.E 0 - p.O 0) ≤ (0.533 : ℝ) := by
          nlinarith only [hkl, hkh, hOE0_lo, hOE0_hi]
        have a2 : (0.223 : ℝ) ≤ (1 + p.k) * (p.E 1 - p.O 1) := by nlinarith only [hkl, hOE1_hi]
        have p1 : (0.223 : ℝ) * (0.5514069 : ℝ) ≤
            (1 + p.k) * (p.E 1 - p.O 1) * (p.W 0 - p.O 0) := by nlinarith only [a2, hWO0_lo]
        have p2 : (1 - p.k) * (p.E 0 - p.O 0) * (p.W 1 - p.O 1) ≤
            (0.533 : ℝ) * (0.2136358 : ℝ) := by nlinarith only [a1, hWO1_hi, hWO1_lo, hkh, hOE0_hi]
        linarith
      have hrew : (p.pt 1 p.O 1 - p.O 1) * (p.W 0 - p.O 0) -
          (p.pt 1 p.O 0 - p.O 0) * (p.W 1 - p.O 1) =
          p.R * ((p.pt 1 p.O 1 - p.O 1) * cos p.high - (p.pt 1 p.O 0 - p.O 0) * sin p.high) := by
        rw [← R_mul_cos_high p, ← R_mul_sin_high p]; ring
      rw [PiLp.sub_apply, PiLp.sub_apply, hrew] at hm
      exact nonneg_of_mul_nonneg_right hm hRpos
    have hle := dist_circle_ge_right hRpos.le hθ (low_high_span_lt_pi p).le hdot hdet
    rw [← face_atAngle_eq, face_atAngle_high] at hle
    rw [← face_atAngle_eq] at hle
    exact hW_strict.trans_le hle

/-- 第 1 复制圆对原换向圆弧的 `touch` 结论（由严格 `clear_one_arc` 直接推出）。 -/
theorem touch_one_arc (p : Plan) (b : p.Bounds) : p.touch 1 p.arc :=
  circleEmptyWithBoundary_of_strict (clear_one_arc p b)

/-- **主定理 2（升级 `touch 2 p.arc`）**：第 2 复制圆对原换向圆弧严格空。 -/
theorem clear_two_arc (p : Plan) (b : p.Bounds) : p.clear 2 p.arc := by
  have ⟨he0l, he0h, he1l, he1h, ho0l, ho0h, ho1l, ho1h,
    hw0l, hw0h, hw1l, hw1h, ht0l, ht0h, ht1l, ht1h, _, _⟩ := bounds_nums p b
  have ⟨hkl, hkh⟩ := p.width
  have hRpos := p.rpos
  have hEO := EO_sq_sub_R_sq_lb p b
  have hk2l : (0.001296 : ℝ) < p.k ^ 2 := by nlinarith
  have hk2h : p.k ^ 2 < (0.001444 : ℝ) := by nlinarith
  have hk4l : (0 : ℝ) < p.k ^ 4 := by positivity
  have hWE0_lo : (-0.0007513 : ℝ) ≤ p.W 0 - p.E 0 := by linarith
  have hWE0_hi : p.W 0 - p.E 0 ≤ (-0.0007502 : ℝ) := by linarith
  have hWE1_lo : (-0.0018420 : ℝ) ≤ p.W 1 - p.E 1 := by linarith
  have hWE1_hi : p.W 1 - p.E 1 ≤ (-0.0018411 : ℝ) := by linarith
  have hOE0_lo : (-0.5521589 : ℝ) ≤ p.O 0 - p.E 0 := by linarith
  have hOE0_hi : p.O 0 - p.E 0 ≤ (-0.5521577 : ℝ) := by linarith
  have hOE1_lo : (-0.2154774 : ℝ) ≤ p.O 1 - p.E 1 := by linarith
  have hOE1_hi : p.O 1 - p.E 1 ≤ (-0.2154764 : ℝ) := by linarith
  have hTE0_lo : (-0.0142383 : ℝ) ≤ p.T 0 - p.E 0 := by linarith
  have hTE0_hi : p.T 0 - p.E 0 ≤ (-0.0142372 : ℝ) := by linarith
  have hTE1_lo : (0.0301480 : ℝ) ≤ p.T 1 - p.E 1 := by linarith
  have hTE1_hi : p.T 1 - p.E 1 ≤ (0.0301489 : ℝ) := by linarith
  have hW_strict : p.k ^ 2 * p.R < dist (p.pt 2 p.O) p.W := by
    have hsq : 0 < dist (p.pt 2 p.O) p.W ^ 2 - (p.k ^ 2 * p.R) ^ 2 := by
      rw [dist_sq_sub_r2_sq]
      have hd : dist p.W p.E ^ 2 = (p.W 0 - p.E 0) ^ 2 + (p.W 1 - p.E 1) ^ 2 := by
        rw [dist_eq_norm, norm2]; simp [PiLp.sub_apply]; ring
      have hi : ⟪p.W - p.E, p.O - p.E⟫ =
          (p.W 0 - p.E 0) * (p.O 0 - p.E 0) + (p.W 1 - p.E 1) * (p.O 1 - p.E 1) := by
        rw [inner_eq_coords]; simp [PiLp.sub_apply]
      rw [hd, hi]
      have h1 : (0.00000394 : ℝ) < (p.W 0 - p.E 0) ^ 2 + (p.W 1 - p.E 1) ^ 2 := by
        have p1 : (0.000000562 : ℝ) < (p.W 0 - p.E 0) ^ 2 := by nlinarith only [hWE0_hi]
        have p2 : (0.000003389 : ℝ) < (p.W 1 - p.E 1) ^ 2 := by nlinarith only [hWE1_hi]
        linarith
      have h2 : (p.W 0 - p.E 0) * (p.O 0 - p.E 0) + (p.W 1 - p.E 1) * (p.O 1 - p.E 1) <
          (0.000815 : ℝ) := by
        have q1 : (p.W 0 - p.E 0) * (p.O 0 - p.E 0) ≤ (-0.0007513) * (-0.5521589) := by
          nlinarith only [hWE0_lo, hWE0_hi, hOE0_lo, hOE0_hi]
        have q2 : (p.W 1 - p.E 1) * (p.O 1 - p.E 1) ≤ (-0.0018420) * (-0.2154774) := by
          nlinarith only [hWE1_lo, hWE1_hi, hOE1_lo, hOE1_hi]
        linarith
      have hcr : 2 * p.k ^ 2 * ((p.W 0 - p.E 0) * (p.O 0 - p.E 0) +
          (p.W 1 - p.E 1) * (p.O 1 - p.E 1)) ≤ 2 * (0.001444 : ℝ) * (0.000815 : ℝ) := by
        nlinarith only [hk2h, hk2l, h2]
      have hterm : 0 < p.k ^ 4 * (dist p.E p.O ^ 2 - p.R ^ 2) := by
        exact mul_pos hk4l (by linarith [hEO])
      linarith
    have hr_nn : 0 ≤ p.k ^ 2 * p.R := by positivity
    nlinarith only [dist_nonneg (x := p.pt 2 p.O) (y := p.W), hsq, hr_nn]
  have hT_strict : p.k ^ 2 * p.R < dist (p.pt 2 p.O) p.T := by
    have hsq : 0 < dist (p.pt 2 p.O) p.T ^ 2 - (p.k ^ 2 * p.R) ^ 2 := by
      rw [dist_sq_sub_r2_sq]
      have hd : dist p.T p.E ^ 2 = (p.T 0 - p.E 0) ^ 2 + (p.T 1 - p.E 1) ^ 2 := by
        rw [dist_eq_norm, norm2]; simp [PiLp.sub_apply]; ring
      have hi : ⟪p.T - p.E, p.O - p.E⟫ =
          (p.T 0 - p.E 0) * (p.O 0 - p.E 0) + (p.T 1 - p.E 1) * (p.O 1 - p.E 1) := by
        rw [inner_eq_coords]; simp [PiLp.sub_apply]
      rw [hd, hi]
      have h1 : (0.00110 : ℝ) < (p.T 0 - p.E 0) ^ 2 + (p.T 1 - p.E 1) ^ 2 := by
        have p1 : (0.00020 : ℝ) < (p.T 0 - p.E 0) ^ 2 := by nlinarith only [hTE0_hi]
        have p2 : (0.00090 : ℝ) < (p.T 1 - p.E 1) ^ 2 := by nlinarith only [hTE1_lo]
        linarith
      have h2 : (p.T 0 - p.E 0) * (p.O 0 - p.E 0) + (p.T 1 - p.E 1) * (p.O 1 - p.E 1) <
          (0.002 : ℝ) := by
        have q1 : (p.T 0 - p.E 0) * (p.O 0 - p.E 0) ≤ (-0.0142383) * (-0.5521589) := by
          nlinarith only [hTE0_lo, hTE0_hi, hOE0_lo, hOE0_hi]
        have q2 : (p.T 1 - p.E 1) * (p.O 1 - p.E 1) ≤ (0.0301480) * (-0.2154764) := by
          nlinarith only [hTE1_lo, hTE1_hi, hOE1_lo, hOE1_hi]
        linarith
      have hcr : 2 * p.k ^ 2 * ((p.T 0 - p.E 0) * (p.O 0 - p.E 0) +
          (p.T 1 - p.E 1) * (p.O 1 - p.E 1)) ≤ 2 * (0.001444 : ℝ) * (0.002 : ℝ) := by
        nlinarith only [hk2h, hk2l, h2]
      have hterm : 0 < p.k ^ 4 * (dist p.E p.O ^ 2 - p.R ^ 2) := by
        exact mul_pos hk4l (by linarith [hEO])
      linarith
    have hr_nn : 0 ≤ p.k ^ 2 * p.R := by positivity
    nlinarith only [dist_nonneg (x := p.pt 2 p.O) (y := p.T), hsq, hr_nn]
  intro z hz
  change z ∈ insert (p.face.atAngle p.tip) (p.face.atAngle '' Icc p.low p.high) at hz
  rcases hz with rfl | ⟨θ, hθ, rfl⟩
  · rw [face_atAngle_tip]; exact hT_strict
  · have h1k2_pos : 0 < 1 - p.k ^ 2 := by linarith
    have hc0 : p.pt 2 p.O 0 - p.O 0 = (1 - p.k ^ 2) * (p.E 0 - p.O 0) := by
      have := congrArg (fun q : P => q 0) (pt2_O_sub_O p)
      simpa [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using this
    have hc1 : p.pt 2 p.O 1 - p.O 1 = (1 - p.k ^ 2) * (p.E 1 - p.O 1) := by
      have := congrArg (fun q : P => q 1) (pt2_O_sub_O p)
      simpa [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using this
    have hdot : 0 ≤ (p.pt 2 p.O 0 - p.O 0) * cos p.high + (p.pt 2 p.O 1 - p.O 1) * sin p.high := by
      have hm : 0 ≤ (p.E 0 - p.O 0) * (p.W 0 - p.O 0) + (p.E 1 - p.O 1) * (p.W 1 - p.O 1) := by
        nlinarith only [he0l, ho0h, hw0l, ho0h, he1l, ho1h, hw1l, ho1h]
      have hrew : (p.E 0 - p.O 0) * (p.W 0 - p.O 0) + (p.E 1 - p.O 1) * (p.W 1 - p.O 1) =
          p.R * ((p.E 0 - p.O 0) * cos p.high + (p.E 1 - p.O 1) * sin p.high) := by
        rw [← R_mul_cos_high p, ← R_mul_sin_high p]; ring
      rw [hrew] at hm
      have hEdot := nonneg_of_mul_nonneg_right hm hRpos
      rw [hc0, hc1]
      nlinarith only [h1k2_pos, hEdot]
    have hdet : 0 ≤ (p.pt 2 p.O 1 - p.O 1) * cos p.high - (p.pt 2 p.O 0 - p.O 0) * sin p.high := by
      have hm : 0 ≤ (p.E 1 - p.O 1) * (p.W 0 - p.O 0) - (p.E 0 - p.O 0) * (p.W 1 - p.O 1) := by
        nlinarith only [he0l, he0h, ho0l, ho0h, he1l, he1h, ho1l, ho1h, hw0l, hw0h, hw1l, hw1h]
      have hrew : (p.E 1 - p.O 1) * (p.W 0 - p.O 0) - (p.E 0 - p.O 0) * (p.W 1 - p.O 1) =
          p.R * ((p.E 1 - p.O 1) * cos p.high - (p.E 0 - p.O 0) * sin p.high) := by
        rw [← R_mul_cos_high p, ← R_mul_sin_high p]; ring
      rw [hrew] at hm
      have hEdet := nonneg_of_mul_nonneg_right hm hRpos
      rw [hc0, hc1]
      nlinarith only [h1k2_pos, hEdet]
    have hle := dist_circle_ge_right hRpos.le hθ (low_high_span_lt_pi p).le hdot hdet
    rw [← face_atAngle_eq, face_atAngle_high] at hle
    rw [← face_atAngle_eq] at hle
    exact hW_strict.trans_le hle

/-- 第 2 复制圆对原换向圆弧的 `touch` 结论（由严格 `clear_two_arc` 直接推出）。 -/
theorem touch_two_arc (p : Plan) (b : p.Bounds) : p.touch 2 p.arc :=
  circleEmptyWithBoundary_of_strict (clear_two_arc p b)

/-- **主定理 3**：第 0 换向圆对第一次复制圆弧 `p.pt 1 '' p.arc` 严格空。 -/
theorem clear_zero_fan1 (p : Plan) (b : p.Bounds) : p.clear 0 (p.pt 1 '' p.arc) := by
  have ⟨he0l, he0h, he1l, he1h, ho0l, ho0h, ho1l, ho1h,
    hw0l, hw0h, hw1l, hw1h, ht0l, ht0h, ht1l, ht1h, hRl, hRh⟩ := bounds_nums p b
  have ⟨hkl, hkh⟩ := p.width
  have hRpos := p.rpos
  have hEO := EO_sq_sub_R_sq_lb p b
  have ⟨hcl_lo, hcl_hi, hsl_lo, hsl_hi⟩ := cos_sin_low_boxes p
  have hpt1_sq_gt : ∀ z : P,
      (-0.020 : ℝ) < ⟪p.E - p.O, conjY (z - p.E)⟫ →
      p.R < dist p.O (p.pt 1 z) := by
    intro z hcr
    have hsq : 0 < dist p.O (p.pt 1 z) ^ 2 - p.R ^ 2 := by
      rw [dist_pt1_sq_sub_r0_sq]
      have hd_nn : 0 ≤ p.k ^ 2 * dist z p.E ^ 2 := by positivity
      nlinarith only [hEO, hcr, hkl, hkh, hd_nn]
    nlinarith only [dist_nonneg (x := p.O) (y := p.pt 1 z), hRpos, hsq]
  have hW_strict : p.R < dist p.O (p.pt 1 p.W) := by
    refine hpt1_sq_gt p.W ?_
    rw [inner_eq_coords]; simp [conjY, PiLp.sub_apply]
    nlinarith only [he0l, he0h, he1l, he1h, ho0l, ho0h, ho1l, ho1h, hw0l, hw0h, hw1l, hw1h]
  have hT_strict : p.R < dist p.O (p.pt 1 p.T) := by
    refine hpt1_sq_gt p.T ?_
    rw [inner_eq_coords]; simp [conjY, PiLp.sub_apply]
    nlinarith only [he0l, he0h, he1l, he1h, ho0l, ho0h, ho1l, ho1h, ht0l, ht0h, ht1l, ht1h]
  have hEO0_lo : (0.5521577 : ℝ) ≤ p.E 0 - p.O 0 := by linarith
  have hEO0_hi : p.E 0 - p.O 0 ≤ (0.5521589 : ℝ) := by linarith
  have hEO1_lo : (0.2154764 : ℝ) ≤ p.E 1 - p.O 1 := by linarith
  have hEO1_hi : p.E 1 - p.O 1 ≤ (0.2154774 : ℝ) := by linarith
  have hWO0_lo : (0.5514069 : ℝ) ≤ p.W 0 - p.O 0 := by linarith
  have hWO1_hi : p.W 1 - p.O 1 ≤ (0.2136358 : ℝ) := by linarith
  have hB_strict : p.R < dist p.O (p.pt 1 (p.face.atAngle p.low)) := by
    refine hpt1_sq_gt (p.face.atAngle p.low) ?_
    rw [inner_eq_coords, face_atAngle_eq]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, conjY_apply_zero, conjY_apply_one,
      unitVec_zero, unitVec_one, smul_eq_mul]
    have hRcos_lo : (0.59134610 : ℝ) * (0.5435 : ℝ) ≤ p.R * cos p.low := by
      nlinarith only [hRl, hcl_lo]
    have hRsin_hi : p.R * sin p.low ≤ (0.59134610 : ℝ) * (-0.8393 : ℝ) := by
      nlinarith only [hRl, hsl_hi]
    have hdx_lo : (-0.231 : ℝ) ≤ p.O 0 + p.R * cos p.low - p.E 0 := by linarith [hEO0_hi, hRcos_lo]
    have hdy_hi : p.O 1 + p.R * sin p.low - p.E 1 ≤ (-0.711 : ℝ) := by linarith [hEO1_lo, hRsin_hi]
    have p1 : (-0.128 : ℝ) ≤ (p.E 0 - p.O 0) * (p.O 0 + p.R * cos p.low - p.E 0) := by
      nlinarith only [hEO0_lo, hEO0_hi, hdx_lo]
    have p2 : (0.153 : ℝ) ≤ (p.E 1 - p.O 1) * -(p.O 1 + p.R * sin p.low - p.E 1) := by
      nlinarith only [hEO1_lo, hdy_hi]
    linarith
  have hl_nn : 0 ≤ ⟪conjY (p.pt 1 p.O - p.O), unitVec p.low⟫ := by
    rw [inner_eq_coords, conjY_apply_zero, conjY_apply_one, pt1_O_sub_O_zero, pt1_O_sub_O_one]
    simp only [unitVec_zero, unitVec_one]
    have a1 : 0 ≤ (1 - p.k) * (p.E 0 - p.O 0) := by nlinarith only [hkh, hEO0_lo]
    have a2 : 0 ≤ (1 + p.k) * (p.E 1 - p.O 1) := by nlinarith only [hkl, hEO1_lo]
    have p1 : 0 ≤ (1 - p.k) * (p.E 0 - p.O 0) * cos p.low := by nlinarith only [a1, hcl_lo]
    have p2 : 0 ≤ -((1 + p.k) * (p.E 1 - p.O 1)) * sin p.low := by nlinarith only [a2, hsl_hi]
    linarith
  have hh_nn : 0 ≤ ⟪conjY (p.pt 1 p.O - p.O), unitVec p.high⟫ := by
    have hm : 0 ≤ ((p.pt 1 p.O - p.O) 0 * (p.W 0 - p.O 0) -
        (p.pt 1 p.O - p.O) 1 * (p.W 1 - p.O 1)) := by
      rw [pt1_O_sub_O_zero, pt1_O_sub_O_one]
      have a1 : (0.53 : ℝ) ≤ (1 - p.k) * (p.E 0 - p.O 0) := by nlinarith only [hkh, hEO0_lo]
      have a2_nn : 0 ≤ (1 + p.k) * (p.E 1 - p.O 1) := by nlinarith only [hkl, hEO1_lo]
      have a2 : (1 + p.k) * (p.E 1 - p.O 1) ≤ (0.224 : ℝ) := by
        nlinarith only [hkl, hkh, hEO1_lo, hEO1_hi]
      have p1 : (0.53 : ℝ) * (0.5514069 : ℝ) ≤
          (1 - p.k) * (p.E 0 - p.O 0) * (p.W 0 - p.O 0) := by nlinarith only [a1, hWO0_lo]
      have p2 : (1 + p.k) * (p.E 1 - p.O 1) * (p.W 1 - p.O 1) ≤
          (0.224 : ℝ) * (0.2136358 : ℝ) := by nlinarith only [a2_nn, a2, hWO1_hi]
      linarith
    have hrew : (p.pt 1 p.O - p.O) 0 * (p.W 0 - p.O 0) -
        (p.pt 1 p.O - p.O) 1 * (p.W 1 - p.O 1) =
        p.R * ⟪conjY (p.pt 1 p.O - p.O), unitVec p.high⟫ := by
      rw [← R_mul_cos_high p, ← R_mul_sin_high p, inner_eq_coords, conjY_apply_zero,
        conjY_apply_one, unitVec_zero, unitVec_one]
      ring
    rw [hrew] at hm
    exact nonneg_of_mul_nonneg_right hm hRpos
  intro w hw
  rcases hw with ⟨z, hz, rfl⟩
  simp only [pow_zero, one_mul, Plan.pt, simIter_zero]
  change z ∈ insert (p.face.atAngle p.tip) (p.face.atAngle '' Icc p.low p.high) at hz
  rcases hz with rfl | ⟨θ, hθ, rfl⟩
  · rw [face_atAngle_tip]; exact hT_strict
  · have hmin := dist_pt1_arc_ge_min_endpoints p hθ (low_high_span_lt_pi p) hl_nn hh_nn
    rw [face_atAngle_high] at hmin
    exact (lt_min hB_strict hW_strict).trans_le hmin

/-! ## 第五部分：`p.Data` 入口包装 -/

theorem clear_one_arc_of_data (p : Plan) (a : p.Data) : p.clear 1 p.arc :=
  clear_one_arc p (p.bounds a)

theorem touch_one_arc_of_data (p : Plan) (a : p.Data) : p.touch 1 p.arc :=
  touch_one_arc p (p.bounds a)

theorem clear_two_arc_of_data (p : Plan) (a : p.Data) : p.clear 2 p.arc :=
  clear_two_arc p (p.bounds a)

theorem touch_two_arc_of_data (p : Plan) (a : p.Data) : p.touch 2 p.arc :=
  touch_two_arc p (p.bounds a)

theorem clear_zero_fan1_of_data (p : Plan) (a : p.Data) : p.clear 0 (p.pt 1 '' p.arc) :=
  clear_zero_fan1 p (p.bounds a)

/-! ## 第六部分：公理核验 -/

#print axioms clear_one_arc
#print axioms touch_one_arc
#print axioms clear_two_arc
#print axioms touch_two_arc
#print axioms clear_zero_fan1
#print axioms clear_one_arc_of_data
#print axioms touch_one_arc_of_data
#print axioms clear_two_arc_of_data
#print axioms touch_two_arc_of_data
#print axioms clear_zero_fan1_of_data

end

end DT.Lean21L
