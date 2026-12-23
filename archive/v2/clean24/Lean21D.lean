import Bounds20

/-!
# Lean21D：换向圆弧 `p.circleBand` 与 `p.clear 1 p.arc`

命名空间：`DT.Lean21D`
唯一写入目录：`scratch/Lean21D`

## 主要结论
1. **通用圆弧凸锥内积下界引理（`inner_unitVec_ge_min`）**：
   若 `l ≤ θ ≤ r`、`r - l < π` 且 `0 ≤ ⟪v, unitVec l⟫`、`0 ≤ ⟪v, unitVec r⟫`，
   则 `min ⟪v, unitVec l⟫ ⟪v, unitVec r⟫ ≤ ⟪v, unitVec θ⟫`。
   由此零导数/零 `atan2` 一次性推出圆弧极值：
   - `dist_le_endpoint_of_inner_nonneg`（`dist q (switchArcPt O R θ) ≤ max (dist q (z l)) (dist q (z r))`）
   - `norm_ge_endpoint_of_inner_nonneg`（`min ‖z l‖ ‖z r‖ ≤ ‖z θ‖`）
   - `dist_ge_right_of_cross_nonneg`（当 `⟪(v 1, -(v 0)), unitVec l/r⟫ ≥ 0` 时，
     `dist q (z r) ≤ dist q (z θ)`）
2. **`circleBand_of_bounds`（仅需 `b : p.Bounds`）**：
   证明 `p.circleBand := p.poolBand p.arc`，即对所有 `z ∈ p.arc`：
   - `1.35 * p.m ≤ dist p.E z`（由 `b.diff`、`b.ml` 与三角不等式）
   - `dist p.E z ≤ 987 * p.m`（由 `inner_unitVec_ge_min` 归结到端点 `B` 与 `T`，再以精确有理盒闭合，余量 `> 1.89e-4`）
   - `0 < z 0`（由 `p.low, p.high, p.tip ∈ (-π/2, π/2)`、`b.op`、`p.rpos`）
   - `1 < dist (0 : P) z`（由 `inner_unitVec_ge_min` 归结到端点 `B, W` 与 `T`）
3. **`clear_one_arc_of_bounds_and_k`（`b : p.Bounds` + `kBox.mem p.k`）**：
   证明 `p.clear 1 p.arc`，即对所有 `z ∈ p.arc`，`p.k ^ 1 * p.R < dist (p.pt 1 p.O) z`。
   - 对弧段 `[p.low, p.high]`：由 `dist_ge_right_of_cross_nonneg` 归结到出口 `p.W`；
   - 在 `p.W` 处采用消相消圆幂恒等式
     `‖simStep E k O - W‖² - (k * R)² = ‖E - W‖² + 2 * k * ⟪E - W, conjY (O - E)⟫ + k² * (‖E - O‖² - R²)`，
     结合 `b.diff`、`b.ml` 与精确有理盒证得严格 `> 4.82e-6 > 0`；
   - 在孤立角点 `p.tip`（即 `p.T`）处直接以精确有理盒证得 `‖O₁ - T‖² - (k * R)² > 5.01e-5 > 0`。
4. **`circleBand_of_data` / `clear_one_arc_of_data` / `lean21D_main`**：
   仅需 `a : p.Data`（通过 `p.bounds a` 与 `scale_box_from_ideal_and_r p.ideal a.rg a.rh` 自动导出全部前提）。

零 `sorry`、零 `admit`、零 `native_decide`、零外加公理。
-/

open Real Set Filter Topology DT DT.Layer20 DT.Path19 DT.Lean20M DT.Anchored19 DT.Lean13E
open DT.Lean20D DT.Turn DT.Lean17J
open scoped RealInnerProductSpace Classical

namespace DT.Lean21D
noncomputable section

/-! ## 第一部分：通用圆弧几何引理（零数值假设） -/

/-- 二维内积的坐标展开。 -/
private lemma inner_eq_coords (u v : P) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  have h := EuclideanSpace.inner_eq_star_dotProduct u v
  rw [h]
  simp only [dotProduct, Fin.sum_univ_two, star_trivial]
  ring

/-- `unitVec θ` 与 `switchArcPt O R θ` 的坐标展开。 -/
private lemma unitVec_coords (θ : ℝ) :
    unitVec θ 0 = cos θ ∧ unitVec θ 1 = sin θ := by
  exact ⟨by simp [unitVec, vec2], by simp [unitVec, vec2]⟩

private lemma switchArcPt_coords (O : P) (R θ : ℝ) :
    switchArcPt O R θ 0 = O 0 + R * cos θ ∧
    switchArcPt O R θ 1 = O 1 + R * sin θ := by
  constructor <;> simp [switchArcPt, unitVec, vec2]

/-- 平面两点距离平方的坐标展开。 -/
private lemma dist_sq_eq_coords (x y : P) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, norm2]
  simp [PiLp.sub_apply]
  ring

/-- 原点到一点距离平方的坐标展开。 -/
private lemma norm_sq_eq_coords (x : P) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [norm2]
  ring

/-- **通用凸锥内积下界引理**：
    当 `l ≤ θ ≤ r`、`r - l < π` 且 `0 ≤ ⟪v, unitVec l⟫`、`0 ≤ ⟪v, unitVec r⟫` 时，
    `min ⟪v, unitVec l⟫ ⟪v, unitVec r⟫ ≤ ⟪v, unitVec θ⟫`。 -/
theorem inner_unitVec_ge_min {v : P} {l r θ : ℝ}
    (hl : l ≤ θ) (hr : θ ≤ r) (hw : r - l < π)
    (hvl : 0 ≤ ⟪v, unitVec l⟫) (hvr : 0 ≤ ⟪v, unitVec r⟫) :
    min ⟪v, unitVec l⟫ ⟪v, unitVec r⟫ ≤ ⟪v, unitVec θ⟫ := by
  rcases eq_or_lt_of_le (hl.trans hr) with heq | hlt
  · have hθl : θ = l := le_antisymm (hr.trans heq.symm.le) hl
    rw [hθl]
    exact min_le_left _ _
  · have hsin_pos : 0 < sin (r - l) :=
      sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt) hw
    have ha_nn : 0 ≤ sin (r - θ) :=
      sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hr) (by linarith)
    have hb_nn : 0 ≤ sin (θ - l) :=
      sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hl) (by linarith)
    let α : ℝ := sin (r - θ) / sin (r - l)
    let β : ℝ := sin (θ - l) / sin (r - l)
    have hα_nn : 0 ≤ α := div_nonneg ha_nn hsin_pos.le
    have hβ_nn : 0 ≤ β := div_nonneg hb_nn hsin_pos.le
    have hsum_ge : 1 ≤ α + β := by
      dsimp [α, β]
      rw [← add_div, one_le_div hsin_pos]
      have hprod : sin (r - θ) + sin (θ - l) =
          2 * sin ((r - l) / 2) * cos ((r + l - 2 * θ) / 2) := by
        rw [sin_add_sin]
        have h1 : ((r - θ) + (θ - l)) / 2 = (r - l) / 2 := by ring
        have h2 : ((r - θ) - (θ - l)) / 2 = (r + l - 2 * θ) / 2 := by ring
        rw [h1, h2]
      have hdouble : sin (r - l) = 2 * sin ((r - l) / 2) * cos ((r - l) / 2) := by
        have h := sin_two_mul ((r - l) / 2)
        have harg : 2 * ((r - l) / 2) = r - l := by ring
        rwa [harg] at h
      have hsin_half_nn : 0 ≤ sin ((r - l) / 2) :=
        sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have habs_le : |(r + l - 2 * θ) / 2| ≤ (r - l) / 2 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hcos_ge : cos ((r - l) / 2) ≤ cos ((r + l - 2 * θ) / 2) := by
        rw [← cos_abs ((r + l - 2 * θ) / 2)]
        exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) habs_le
      rw [hprod, hdouble]
      nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hsin_half_nn]
    have hlin : unitVec θ = α • unitVec l + β • unitVec r := by
      apply PiLp.ext
      intro i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          (unitVec_coords _).1]
        dsimp [α, β]
        have htrig : sin (r - θ) * cos l + sin (θ - l) * cos r = sin (r - l) * cos θ := by
          rw [sin_sub, sin_sub, sin_sub]
          ring
        field_simp [hsin_pos.ne']
        linarith
      · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          (unitVec_coords _).2]
        dsimp [α, β]
        have htrig : sin (r - θ) * sin l + sin (θ - l) * sin r = sin (r - l) * sin θ := by
          rw [sin_sub, sin_sub, sin_sub]
          ring
        field_simp [hsin_pos.ne']
        linarith
    have hmin_nn : 0 ≤ min ⟪v, unitVec l⟫ ⟪v, unitVec r⟫ := le_min hvl hvr
    calc
      min ⟪v, unitVec l⟫ ⟪v, unitVec r⟫
          = 1 * min ⟪v, unitVec l⟫ ⟪v, unitVec r⟫ := (one_mul _).symm
      _ ≤ (α + β) * min ⟪v, unitVec l⟫ ⟪v, unitVec r⟫ :=
            mul_le_mul_of_nonneg_right hsum_ge hmin_nn
      _ = α * min ⟪v, unitVec l⟫ ⟪v, unitVec r⟫ + β * min ⟪v, unitVec l⟫ ⟪v, unitVec r⟫ := by ring
      _ ≤ α * ⟪v, unitVec l⟫ + β * ⟪v, unitVec r⟫ :=
            add_le_add
              (mul_le_mul_of_nonneg_left (min_le_left _ _) hα_nn)
              (mul_le_mul_of_nonneg_left (min_le_right _ _) hβ_nn)
      _ = ⟪v, α • unitVec l + β • unitVec r⟫ := by
            rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      _ = ⟪v, unitVec θ⟫ := by rw [← hlin]

/-- 圆上一点到 `q` 的距离平方展开。 -/
private lemma dist_sq_switchArcPt (q O : P) (R θ : ℝ) :
    dist q (switchArcPt O R θ) ^ 2 =
      ‖q - O‖ ^ 2 + R ^ 2 - 2 * R * ⟪q - O, unitVec θ⟫ := by
  rw [dist_eq_norm]
  have hsub : q - switchArcPt O R θ = (q - O) - R • unitVec θ := by
    unfold switchArcPt; abel
  rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, norm_unitVec, mul_one, sq_abs,
    real_inner_smul_right]
  ring

/-- 圆上一点到 `q` 的距离上界：归结到圆弧两端点。 -/
theorem dist_switchArcPt_le_max_ends {q O : P} {R l r θ : ℝ}
    (hR : 0 ≤ R) (hl : l ≤ θ) (hr : θ ≤ r) (hw : r - l < π)
    (hvl : 0 ≤ ⟪q - O, unitVec l⟫) (hvr : 0 ≤ ⟪q - O, unitVec r⟫) :
    dist q (switchArcPt O R θ) ≤
      max (dist q (switchArcPt O R l)) (dist q (switchArcPt O R r)) := by
  have hdot := inner_unitVec_ge_min hl hr hw hvl hvr
  have hsq : dist q (switchArcPt O R θ) ^ 2 ≤
      max (dist q (switchArcPt O R l)) (dist q (switchArcPt O R r)) ^ 2 := by
    rcases le_total ⟪q - O, unitVec l⟫ ⟪q - O, unitVec r⟫ with hle | hle
    · have hmin : ⟪q - O, unitVec l⟫ ≤ ⟪q - O, unitVec θ⟫ := by
        simpa [min_eq_left hle] using hdot
      have h1 : dist q (switchArcPt O R θ) ^ 2 ≤ dist q (switchArcPt O R l) ^ 2 := by
        rw [dist_sq_switchArcPt, dist_sq_switchArcPt]
        nlinarith
      exact h1.trans (pow_le_pow_left₀ dist_nonneg (le_max_left _ _) 2)
    · have hmin : ⟪q - O, unitVec r⟫ ≤ ⟪q - O, unitVec θ⟫ := by
        simpa [min_eq_right hle] using hdot
      have h1 : dist q (switchArcPt O R θ) ^ 2 ≤ dist q (switchArcPt O R r) ^ 2 := by
        rw [dist_sq_switchArcPt, dist_sq_switchArcPt]
        nlinarith
      exact h1.trans (pow_le_pow_left₀ dist_nonneg (le_max_right _ _) 2)
  exact (sq_le_sq₀ dist_nonneg (le_trans dist_nonneg (le_max_left _ _))).mp hsq

/-- 圆上一点范数下界：归结到圆弧两端点。 -/
theorem norm_switchArcPt_ge_min_ends {O : P} {R l r θ : ℝ}
    (hR : 0 ≤ R) (hl : l ≤ θ) (hr : θ ≤ r) (hw : r - l < π)
    (hvl : 0 ≤ ⟪O, unitVec l⟫) (hvr : 0 ≤ ⟪O, unitVec r⟫) :
    min ‖switchArcPt O R l‖ ‖switchArcPt O R r‖ ≤ ‖switchArcPt O R θ‖ := by
  have hdot := inner_unitVec_ge_min hl hr hw hvl hvr
  have hnsq : ∀ t : ℝ, ‖switchArcPt O R t‖ ^ 2 = ‖O‖ ^ 2 + R ^ 2 + 2 * R * ⟪O, unitVec t⟫ := by
    intro t
    unfold switchArcPt
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, norm_unitVec, mul_one, sq_abs,
      real_inner_smul_right]
    ring
  have hsq : min ‖switchArcPt O R l‖ ‖switchArcPt O R r‖ ^ 2 ≤ ‖switchArcPt O R θ‖ ^ 2 := by
    rcases le_total ⟪O, unitVec l⟫ ⟪O, unitVec r⟫ with hle | hle
    · have hmin : ⟪O, unitVec l⟫ ≤ ⟪O, unitVec θ⟫ := by
        simpa [min_eq_left hle] using hdot
      have h1 : ‖switchArcPt O R l‖ ^ 2 ≤ ‖switchArcPt O R θ‖ ^ 2 := by
        rw [hnsq l, hnsq θ]; nlinarith
      exact (pow_le_pow_left₀ (le_min (norm_nonneg _) (norm_nonneg _)) (min_le_left _ _) 2).trans h1
    · have hmin : ⟪O, unitVec r⟫ ≤ ⟪O, unitVec θ⟫ := by
        simpa [min_eq_right hle] using hdot
      have h1 : ‖switchArcPt O R r‖ ^ 2 ≤ ‖switchArcPt O R θ‖ ^ 2 := by
        rw [hnsq r, hnsq θ]; nlinarith
      exact (pow_le_pow_left₀ (le_min (norm_nonneg _) (norm_nonneg _)) (min_le_right _ _) 2).trans h1
  exact (sq_le_sq₀ (le_min (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp hsq

/-- 圆上一点到 `q` 的距离下界：当导数 `⟪(q - O)⊥, unitVec θ⟫` 在两端点均非负时，
    最小值在右端点 `r` 处取得。 -/
theorem dist_switchArcPt_ge_right {q O : P} {R l r θ : ℝ}
    (hR : 0 ≤ R) (hl : l ≤ θ) (hr : θ ≤ r) (hw : r - l < π)
    (hdl : 0 ≤ (q 1 - O 1) * cos l - (q 0 - O 0) * sin l)
    (hdr : 0 ≤ (q 1 - O 1) * cos r - (q 0 - O 0) * sin r) :
    dist q (switchArcPt O R r) ≤ dist q (switchArcPt O R θ) := by
  let v : P := q - O
  let w : P := vec2 (v 1) (-(v 0))
  have hw_dot : ∀ t : ℝ, ⟪w, unitVec t⟫ = (q 1 - O 1) * cos t - (q 0 - O 0) * sin t := by
    intro t
    rw [inner_eq_coords, (unitVec_coords t).1, (unitVec_coords t).2]
    have hw0 : w 0 = q 1 - O 1 := by simp [w, v, vec2, PiLp.sub_apply]
    have hw1 : w 1 = -(q 0 - O 0) := by simp [w, v, vec2, PiLp.sub_apply]
    rw [hw0, hw1]; ring
  let f : ℝ → ℝ := fun t => ⟪v, unitVec t⟫
  have hf_eq : ∀ t : ℝ, f t = v 0 * cos t + v 1 * sin t := by
    intro t
    dsimp [f]
    rw [inner_eq_coords, (unitVec_coords t).1, (unitVec_coords t).2]
  have hdf : ∀ t : ℝ, HasDerivAt f ⟪w, unitVec t⟫ t := by
    intro t
    have hfun : f = fun s => v 0 * cos s + v 1 * sin s := funext hf_eq
    rw [hfun]
    have h := ((hasDerivAt_cos t).const_mul (v 0)).add ((hasDerivAt_sin t).const_mul (v 1))
    have hval : v 0 * -sin t + v 1 * cos t = ⟪w, unitVec t⟫ := by
      rw [hw_dot]
      simp only [v, PiLp.sub_apply]
      ring
    rwa [hval] at h
  have hmono : MonotoneOn f (Icc l r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc l r)
      (fun t _ => (hdf t).continuousAt.continuousWithinAt)
      (fun t _ => (hdf t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hdf t).deriv]
    have ht' : t ∈ Icc l r := interior_subset ht
    have hwl : 0 ≤ ⟪w, unitVec l⟫ := by rw [hw_dot]; exact hdl
    have hwr : 0 ≤ ⟪w, unitVec r⟫ := by rw [hw_dot]; exact hdr
    exact (le_min hwl hwr).trans (inner_unitVec_ge_min ht'.1 ht'.2 hw hwl hwr)
  have hf_le : f θ ≤ f r := hmono ⟨hl, hr⟩ ⟨hl.trans hr, le_rfl⟩ hr
  have hsq : dist q (switchArcPt O R r) ^ 2 ≤ dist q (switchArcPt O R θ) ^ 2 := by
    rw [dist_sq_switchArcPt, dist_sq_switchArcPt]
    change ‖v‖ ^ 2 + R ^ 2 - 2 * R * f r ≤ ‖v‖ ^ 2 + R ^ 2 - 2 * R * f θ
    nlinarith
  exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp hsq

/-- 消相消圆幂恒等式：用于 `p.clear 1 p.arc` 在出口点 `p.W` 处的下界验证。 -/
theorem simStep_dist_sq_sub_scaled_sq (E O W : P) (k R : ℝ) :
    dist (simStep E k O) W ^ 2 - (k * R) ^ 2 =
      ‖E - W‖ ^ 2 + 2 * k * ⟪E - W, conjY (O - E)⟫ + k ^ 2 * (dist E O ^ 2 - R ^ 2) := by
  have hsub : simStep E k O - W = (E - W) + k • conjY (O - E) := by
    unfold simStep; abel
  rw [dist_eq_norm, hsub, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    conjY_norm, real_inner_smul_right, ← dist_eq_norm (O : P) E, dist_comm O E]
  ring

/-- 两个非正盒的乘积引理。 -/
private lemma mem_mulNP {a b : QBox} {x y : ℝ}
    (hx : a.mem x) (hy : b.mem y) (ha : a.hi ≤ 0) (hb : b.hi ≤ 0) :
    QBox.mem ⟨a.hi * b.hi, a.lo * b.lo⟩ (x * y) := by
  have hnx : (-x) ∈ Icc ((-a.hi : ℚ) : ℝ) ((-a.lo : ℚ) : ℝ) := by
    constructor <;> push_cast <;> linarith [hx.1, hx.2]
  have hny : (-y) ∈ Icc ((-b.hi : ℚ) : ℝ) ((-b.lo : ℚ) : ℝ) := by
    constructor <;> push_cast <;> linarith [hy.1, hy.2]
  have h0a : (0 : ℝ) ≤ -a.hi := by exact_mod_cast (show (0 : ℚ) ≤ -a.hi by linarith)
  have h0b : (0 : ℝ) ≤ -b.hi := by exact_mod_cast (show (0 : ℚ) ≤ -b.hi by linarith)
  have hlo : (-a.hi : ℝ) * (-b.hi : ℝ) ≤ (-x) * (-y) :=
    mul_le_mul hnx.1 hny.1 h0b (h0a.trans hnx.1)
  have hhi : (-x) * (-y) ≤ (-a.lo : ℝ) * (-b.lo : ℝ) :=
    mul_le_mul hnx.2 hny.2 (h0b.trans hny.1) (le_trans (h0a.trans hnx.1) hnx.2)
  exact ⟨by push_cast; linarith, by push_cast; linarith⟩

/-! ## 第二部分：具体有理包围盒（由 `gen_constants.py` 精确有理外扩核对） -/

def cosBBox : QBox := ⟨756891253 / 10 ^ 9, 756891272 / 10 ^ 9⟩
def cosABox : QBox := ⟨999569076 / 10 ^ 9, 999569077 / 10 ^ 9⟩
def cosLowBox : QBox := ⟨543528875 / 10 ^ 9, 543528924 / 10 ^ 9⟩
def sinLowBox : QBox := ⟨-839390481 / 10 ^ 9, -839390429 / 10 ^ 9⟩
def cosHighBox : QBox := ⟨932461431 / 10 ^ 9, 932461458 / 10 ^ 9⟩
def sinHighBox : QBox := ⟨361269474 / 10 ^ 9, 361269532 / 10 ^ 9⟩
def B0Box : QBox := ⟨83043336 / 10 ^ 8, 83043416 / 10 ^ 8⟩
def B1Box : QBox := ⟨-81783754 / 10 ^ 8, -81783688 / 10 ^ 8⟩
def O1_0Box : QBox := ⟨104072455 / 10 ^ 8, 104072527 / 10 ^ 8⟩
def O1_1Box : QBox := ⟨-9800844 / 10 ^ 8, -9800784 / 10 ^ 8⟩

local syntax "qok" : tactic
macro_rules
  | `(tactic| qok) =>
    `(tactic| ((try simp only [QBox.add, QBox.sub, QBox.mulNN, QBox.mulNPNN, QBox.divPos,
        QBox.sqNN, QBox.sqNP, QBox.scalePos, QBox.oneSub, QBox.oneAdd,
        cosGBox, sinGBox, cosHBox, sinHBox, sinBBox, sinABox, cosGBBox, sinGBBox,
        T0Box, T1Box, E0Box, E1Box, mBox, rStarBox, OStar0Box, OStar1Box, W0Box, W1Box, kBox,
        cosBBox, cosABox, cosLowBox, sinLowBox, cosHighBox, sinHighBox,
        B0Box, B1Box, O1_0Box, O1_1Box]) <;>
      norm_num))

/-- 从 `p.ideal` 提取换向圆弧角区间范围及两端点单位向量紧包围。 -/
theorem arc_angle_and_trig_boxes (p : Plan) :
    -(π / 2) < p.low ∧ p.low < p.high ∧ p.high < p.tip ∧ p.tip < π / 2 ∧
    p.high - p.low < π ∧
    cosLowBox.mem (cos p.low) ∧ sinLowBox.mem (sin p.low) ∧
    cosHighBox.mem (cos p.high) ∧ sinHighBox.mem (sin p.high) := by
  have d := ideal_domains p.ideal
  have tr := ideal_trig_and_x_boxes p.ideal
  rcases tr with ⟨hcosG, hsinG, hcosH, hsinH, hsinB, hsinA, _, _, _, _, _, _⟩
  have hG : (-284 : ℝ) / 10 ^ 3 ≤ p.G ∧ p.G ≤ (-283 : ℝ) / 10 ^ 3 := by
    have h := d.1; unfold gTIv Iv.mem GGZ RTIGHTZ SR S at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hB : (712 : ℝ) / 10 ^ 3 ≤ p.B ∧ p.B ≤ (713 : ℝ) / 10 ^ 3 := by
    have h := d.2.1; unfold bTIv Iv.mem BBZ RTIGHTZ SR S at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hα : (29 : ℝ) / 10 ^ 3 ≤ p.α ∧ p.α ≤ (30 : ℝ) / 10 ^ 3 := by
    have h := d.2.2.1; unfold aTIv Iv.mem SR S at h
    change _ ≤ p.α ∧ p.α ≤ _ at h
    exact ⟨by norm_num at h ⊢; linarith [h.1], by norm_num at h ⊢; linarith [h.2]⟩
  have hH : (-40 : ℝ) / 10 ^ 2 ≤ p.H ∧ p.H ≤ (-39 : ℝ) / 10 ^ 2 := by
    have h := d.2.2.2.1; unfold hTIv Iv.mem SR S at h
    change _ ≤ p.H ∧ p.H ≤ _ at h
    exact ⟨by norm_num at h ⊢; linarith [h.1], by norm_num at h ⊢; linarith [h.2]⟩
  have hc := p.corners
  have hlow_gt : -(π / 2) < p.low := by
    unfold Plan.low; linarith [hG.1, hB.2, pi_gt_three]
  have htip_lt : p.tip < π / 2 := by
    unfold Plan.tip; linarith [hG.2, hB.2, pi_gt_three]
  have hw_lt : p.high - p.low < π := by
    unfold Plan.high Plan.low; linarith [hH.1, hα.1, hG.1, hB.2, pi_gt_three]
  have hcosB_nn : 0 ≤ cos p.B :=
    (cos_pos_of_mem_Ioo ⟨by linarith [hB.1, pi_pos], by linarith [hB.2, pi_gt_three]⟩).le
  have hcosA_nn : 0 ≤ cos p.α :=
    (cos_pos_of_mem_Ioo ⟨by linarith [hα.1, pi_pos], by linarith [hα.2, pi_gt_three]⟩).le
  have hcosB : cosBBox.mem (cos p.B) := by
    have hsq := QBox.mem_oneSub (QBox.mem_sqNN hsinB (by qok))
    have heq : 1 - sin p.B ^ 2 = cos p.B ^ 2 := by linarith [sin_sq_add_cos_sq p.B]
    exact QBox.mem_of_sq_mem hcosB_nn (by rw [← heq]; exact hsq)
      (by norm_num) (by norm_num) (by qok) (by qok)
  have hcosA : cosABox.mem (cos p.α) := by
    have hsq := QBox.mem_oneSub (QBox.mem_sqNN hsinA (by qok))
    have heq : 1 - sin p.α ^ 2 = cos p.α ^ 2 := by linarith [sin_sq_add_cos_sq p.α]
    exact QBox.mem_of_sq_mem hcosA_nn (by rw [← heq]; exact hsq)
      (by norm_num) (by norm_num) (by qok) (by qok)
  have hcosLow : cosLowBox.mem (cos p.low) := by
    unfold Plan.low; rw [cos_sub]
    have h1 := QBox.mem_mulNN hcosG hcosB (by qok) (by qok)
    have h2 := QBox.mem_mulNPNN hsinG hsinB (by qok) (by qok)
    exact QBox.mem_mono (QBox.mem_add h1 h2) (by qok) (by qok)
  have hsinLow : sinLowBox.mem (sin p.low) := by
    unfold Plan.low; rw [sin_sub]
    have h1 := QBox.mem_mulNPNN hsinG hcosB (by qok) (by qok)
    have h2 := QBox.mem_mulNN hcosG hsinB (by qok) (by qok)
    exact QBox.mem_mono (QBox.mem_sub h1 h2) (by qok) (by qok)
  have hcosHigh : cosHighBox.mem (cos p.high) := by
    have harg : p.high = -(p.H + p.α) := by unfold Plan.high; ring
    rw [harg, cos_neg, cos_add]
    have h1 := QBox.mem_mulNN hcosH hcosA (by qok) (by qok)
    have h2 := QBox.mem_mulNPNN hsinH hsinA (by qok) (by qok)
    exact QBox.mem_mono (QBox.mem_sub h1 h2) (by qok) (by qok)
  have hsinHigh : sinHighBox.mem (sin p.high) := by
    have harg : p.high = -(p.H + p.α) := by unfold Plan.high; ring
    rw [harg, sin_neg, sin_add]
    have h1 := QBox.mem_mulNPNN hsinH hcosA (by qok) (by qok)
    have h2 := QBox.mem_mulNN hcosH hsinA (by qok) (by qok)
    have hsum := QBox.mem_add h1 h2
    change QBox.mem _ (sin p.H * cos p.α + cos p.H * sin p.α) at hsum
    have hlo : (sinHighBox.lo : ℝ) ≤ -(((sinHBox.mulNPNN cosABox).add (cosHBox.mulNN sinABox)).hi : ℝ) := by
      qok
    have hhi : -(((sinHBox.mulNPNN cosABox).add (cosHBox.mulNN sinABox)).lo : ℝ) ≤ (sinHighBox.hi : ℝ) := by
      qok
    exact ⟨by linarith [hsum.2], by linarith [hsum.1]⟩
  exact ⟨hlow_gt, hc.1, hc.2.1, htip_lt, hw_lt, hcosLow, hsinLow, hcosHigh, hsinHigh⟩

/-- 端点识别：`p.face.atAngle p.high = p.W` 与 `p.face.atAngle p.tip = p.T`。 -/
private lemma face_at_high (p : Plan) : p.face.atAngle p.high = p.W := by
  rw [Plan.face, DT.Lean15G.switchCircleChart_atAngle]
  rfl

private lemma face_at_tip (p : Plan) : p.face.atAngle p.tip = p.T := by
  rw [Plan.face, DT.Lean15G.switchCircleChart_atAngle]
  unfold switchArcPt Plan.O swO switchCenter Plan.tip Plan.T Plan.R
  abel

private lemma face_at_angle (p : Plan) (θ : ℝ) :
    p.face.atAngle θ = switchArcPt p.O p.R θ :=
  DT.Lean15G.switchCircleChart_atAngle p.O p.rpos θ

/-! ## 第三部分：`p.circleBand` 主定理（仅需 `b : p.Bounds`） -/

/-- **主定理 1（仅依赖 `p.Bounds`）**：换向圆弧及扇心满足全部 `poolBand`。 -/
theorem circleBand_of_bounds (p : Plan) (b : p.Bounds) : p.circleBand := by
  obtain ⟨hlow_gt, hlh, hht, htip_lt, hw_lt, hcosLow, hsinLow, hcosHigh, hsinHigh⟩ :=
    arc_angle_and_trig_boxes p
  have hB0 : B0Box.mem (switchArcPt p.O p.R p.low 0) := by
    rw [(switchArcPt_coords p.O p.R p.low).1]
    exact QBox.mem_mono (QBox.mem_add b.ox (QBox.mem_mulNN b.rr hcosLow (by qok) (by qok)))
      (by qok) (by qok)
  have hB1 : B1Box.mem (switchArcPt p.O p.R p.low 1) := by
    rw [(switchArcPt_coords p.O p.R p.low).2]
    have hm : QBox.mem (sinLowBox.mulNPNN rStarBox) (p.R * sin p.low) := by
      rw [mul_comm]; exact QBox.mem_mulNPNN hsinLow b.rr (by qok) (by qok)
    exact QBox.mem_mono (QBox.mem_add b.oy hm) (by qok) (by qok)
  have hEO0 : QBox.mem (E0Box.sub OStar0Box) (p.E 0 - p.O 0) := QBox.mem_sub b.ex b.ox
  have hEO1 : QBox.mem (E1Box.sub OStar1Box) (p.E 1 - p.O 1) := QBox.mem_sub b.ey b.oy
  have hiEO_low : 0 ≤ ⟪p.E - p.O, unitVec p.low⟫ := by
    rw [inner_eq_coords, (unitVec_coords p.low).1, (unitVec_coords p.low).2]
    simp only [PiLp.sub_apply]
    have h1 := QBox.mem_mulNN hEO0 hcosLow (by qok) (by qok)
    have h2 := QBox.mem_mulNPNN hsinLow hEO1 (by qok) (by qok)
    have hlo : (0 : ℝ) ≤ ((E0Box.sub OStar0Box).mulNN cosLowBox).lo +
        (sinLowBox.mulNPNN (E1Box.sub OStar1Box)).lo := by qok
    linarith [h1.1, h2.1]
  have hiEO_high : 0 ≤ ⟪p.E - p.O, unitVec p.high⟫ := by
    rw [inner_eq_coords, (unitVec_coords p.high).1, (unitVec_coords p.high).2]
    simp only [PiLp.sub_apply]
    have h1 := QBox.mem_mulNN hEO0 hcosHigh (by qok) (by qok)
    have h2 := QBox.mem_mulNN hEO1 hsinHigh (by qok) (by qok)
    have hlo : (0 : ℝ) ≤ ((E0Box.sub OStar0Box).mulNN cosHighBox).lo +
        ((E1Box.sub OStar1Box).mulNN sinHighBox).lo := by qok
    linarith [h1.1, h2.1]
  have hiO_low : 0 ≤ ⟪p.O, unitVec p.low⟫ := by
    rw [inner_eq_coords, (unitVec_coords p.low).1, (unitVec_coords p.low).2]
    have h1 := QBox.mem_mulNN b.ox hcosLow (by qok) (by qok)
    have h2 := mem_mulNP b.oy hsinLow (by qok) (by qok)
    have hlo : (0 : ℝ) ≤ (OStar0Box.mulNN cosLowBox).lo +
        (OStar1Box.hi * sinLowBox.hi : ℚ) := by qok
    linarith [h1.1, h2.1]
  have hiO_high : 0 ≤ ⟪p.O, unitVec p.high⟫ := by
    rw [inner_eq_coords, (unitVec_coords p.high).1, (unitVec_coords p.high).2]
    have h1 := QBox.mem_mulNN b.ox hcosHigh (by qok) (by qok)
    have h2 := QBox.mem_mulNPNN b.oy hsinHigh (by qok) (by qok)
    have hlo : (0 : ℝ) ≤ (OStar0Box.mulNN cosHighBox).lo +
        (OStar1Box.mulNPNN sinHighBox).lo := by qok
    linarith [h1.1, h2.1]
  have hdEB_le : dist p.E (switchArcPt p.O p.R p.low) ≤ 987 * p.m := by
    have hdx := QBox.mem_sub b.ex hB0
    have hdy := QBox.mem_sub b.ey hB1
    have hsx := QBox.mem_sqNN hdx (by qok)
    have hsy := QBox.mem_sqNN hdy (by qok)
    have hm987 := QBox.mem_scalePos (c := 987) (by norm_num) b.mm
    have hmsq := QBox.mem_sqNN hm987 (by qok)
    have hcmp : ((E0Box.sub B0Box).sqNN.hi : ℝ) + ((E1Box.sub B1Box).sqNN.hi : ℝ) ≤
        ((mBox.scalePos 987).sqNN.lo : ℝ) := by qok
    have hsq : dist p.E (switchArcPt p.O p.R p.low) ^ 2 ≤ (987 * p.m) ^ 2 := by
      rw [dist_sq_eq_coords]
      have hmsq1 : ((mBox.scalePos 987).sqNN.lo : ℝ) ≤ (987 * p.m) ^ 2 := by
        simpa using hmsq.1
      linarith [hsx.2, hsy.2, hmsq1]
    exact (sq_le_sq₀ dist_nonneg (by linarith [b.ml])).mp hsq
  have hdEW_le : dist p.E (switchArcPt p.O p.R p.high) ≤ 987 * p.m := by
    have heqW : switchArcPt p.O p.R p.high = p.W := by
      rw [← face_at_angle, face_at_high]
    rw [heqW]
    have hdx := QBox.mem_sub b.ex b.wx
    have hdy := QBox.mem_sub b.ey b.wy
    have hsx := QBox.mem_sqNN hdx (by qok)
    have hsy := QBox.mem_sqNN hdy (by qok)
    have hm987 := QBox.mem_scalePos (c := 987) (by norm_num) b.mm
    have hmsq := QBox.mem_sqNN hm987 (by qok)
    have hcmp : ((E0Box.sub W0Box).sqNN.hi : ℝ) + ((E1Box.sub W1Box).sqNN.hi : ℝ) ≤
        ((mBox.scalePos 987).sqNN.lo : ℝ) := by qok
    have hsq : dist p.E p.W ^ 2 ≤ (987 * p.m) ^ 2 := by
      rw [dist_sq_eq_coords]
      have hmsq1 : ((mBox.scalePos 987).sqNN.lo : ℝ) ≤ (987 * p.m) ^ 2 := by
        simpa using hmsq.1
      linarith [hsx.2, hsy.2, hmsq1]
    exact (sq_le_sq₀ dist_nonneg (by linarith [b.ml])).mp hsq
  have hdET_le : dist p.E p.T ≤ 987 * p.m := by
    have hdx := QBox.mem_sub b.ex b.tx
    have hdy := QBox.mem_sub b.ey b.ty
    have hsx := QBox.mem_sqNN hdx (by qok)
    have hsy := QBox.mem_sqNP hdy (by qok)
    have hm987 := QBox.mem_scalePos (c := 987) (by norm_num) b.mm
    have hmsq := QBox.mem_sqNN hm987 (by qok)
    have hcmp : ((E0Box.sub T0Box).sqNN.hi : ℝ) + ((E1Box.sub T1Box).sqNP.hi : ℝ) ≤
        ((mBox.scalePos 987).sqNN.lo : ℝ) := by qok
    have hsq : dist p.E p.T ^ 2 ≤ (987 * p.m) ^ 2 := by
      rw [dist_sq_eq_coords]
      have hmsq1 : ((mBox.scalePos 987).sqNN.lo : ℝ) ≤ (987 * p.m) ^ 2 := by
        simpa using hmsq.1
      linarith [hsx.2, hsy.2, hmsq1]
    exact (sq_le_sq₀ dist_nonneg (by linarith [b.ml])).mp hsq
  have hnormB_gt : 1 < ‖switchArcPt p.O p.R p.low‖ := by
    have hsx := QBox.mem_sqNN hB0 (by qok)
    have hsy := QBox.mem_sqNP hB1 (by qok)
    have hcmp : (1 : ℝ) < (B0Box.sqNN.lo + B1Box.sqNP.lo : ℝ) := by qok
    have hsq : 1 < ‖switchArcPt p.O p.R p.low‖ ^ 2 := by
      rw [norm_sq_eq_coords]; linarith [hsx.1, hsy.1]
    nlinarith [norm_nonneg (switchArcPt p.O p.R p.low)]
  have hnormW_gt : 1 < ‖switchArcPt p.O p.R p.high‖ := by
    have heqW : switchArcPt p.O p.R p.high = p.W := by
      rw [← face_at_angle, face_at_high]
    rw [heqW]
    have hsx := QBox.mem_sqNN b.wx (by qok)
    have hsy := QBox.mem_sqNP b.wy (by qok)
    have hcmp : (1 : ℝ) < (W0Box.sqNN.lo + W1Box.sqNP.lo : ℝ) := by qok
    have hsq : 1 < ‖p.W‖ ^ 2 := by
      rw [norm_sq_eq_coords]; linarith [hsx.1, hsy.1]
    nlinarith [norm_nonneg p.W]
  have hnormT_gt : 1 < ‖p.T‖ := by
    have hsx := QBox.mem_sqNN b.tx (by qok)
    have hsy := QBox.mem_sqNP b.ty (by qok)
    have hcmp : (1 : ℝ) < (T0Box.sqNN.lo + T1Box.sqNP.lo : ℝ) := by qok
    have hsq : 1 < ‖p.T‖ ^ 2 := by
      rw [norm_sq_eq_coords]; linarith [hsx.1, hsy.1]
    nlinarith [norm_nonneg p.T]
  -- 统一证明 `1.35 * p.m ≤ dist p.E z`（对整个圆周成立）
  have hmin_dist : ∀ θ : ℝ, 1.35 * p.m ≤ dist p.E (switchArcPt p.O p.R θ) := by
    intro θ
    have hOz : dist p.O (switchArcPt p.O p.R θ) = p.R := by
      rw [dist_eq_norm]
      have hsub : p.O - switchArcPt p.O p.R θ = -(p.R • unitVec θ) := by
        unfold switchArcPt; abel
      rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos p.rpos, norm_unitVec, mul_one]
    have htri := dist_triangle p.E (switchArcPt p.O p.R θ) p.O
    rw [dist_comm (switchArcPt p.O p.R θ) p.O, hOz] at htri
    linarith [b.diff, b.ml]
  intro z hz
  simp only [Plan.arc, arcTarget, mem_insert_iff, mem_image] at hz
  rcases hz with rfl | ⟨θ, hθ, rfl⟩
  · rw [face_at_tip]
    refine ⟨?_, hdET_le, ?_, ?_⟩
    · rw [← face_at_tip, face_at_angle]; exact hmin_dist p.tip
    · have h0 : (0 : ℝ) < T0Box.lo := by qok
      linarith [b.tx.1]
    · rwa [dist_zero_left]
  · rw [face_at_angle]
    refine ⟨hmin_dist θ, ?_, ?_, ?_⟩
    · exact (dist_switchArcPt_le_max_ends p.rpos.le hθ.1 hθ.2 hw_lt hiEO_low hiEO_high).trans
        (max_le hdEB_le hdEW_le)
    · rw [(switchArcPt_coords p.O p.R θ).1]
      have hcos_pos : 0 < cos θ :=
        cos_pos_of_mem_Ioo ⟨by linarith [hlow_gt, hθ.1], by linarith [hht, htip_lt, hθ.2]⟩
      nlinarith [b.op, p.rpos]
    · rw [dist_zero_left]
      exact (lt_min hnormB_gt hnormW_gt).trans_le
        (norm_switchArcPt_ge_min_ends p.rpos.le hθ.1 hθ.2 hw_lt hiO_low hiO_high)

/-- 推论：由 `a : p.Data` 证明 `p.circleBand`。 -/
theorem circleBand_of_data (p : Plan) (a : p.Data) : p.circleBand :=
  circleBand_of_bounds p (p.bounds a)

/-! ## 第四部分：`p.clear 1 p.arc` 主定理（`b : p.Bounds` + `kBox.mem p.k`） -/

/-- **主定理 2（`b : p.Bounds` + `kBox.mem p.k`）**：第一复制换向圆对原换向圆弧严格空。 -/
theorem clear_one_arc_of_bounds_and_k (p : Plan) (b : p.Bounds) (hk : kBox.mem p.k) :
    p.clear 1 p.arc := by
  obtain ⟨_, _, _, _, hw_lt, hcosLow, hsinLow, hcosHigh, hsinHigh⟩ :=
    arc_angle_and_trig_boxes p
  have hO1_eq : p.pt 1 p.O = simStep p.E p.k p.O := by
    simp [Plan.pt, simIter]
  have hcOE0 : QBox.mem (OStar0Box.sub E0Box) (p.O 0 - p.E 0) := QBox.mem_sub b.ox b.ex
  have hcOE1 : QBox.mem (E1Box.sub OStar1Box) (-(p.O 1 - p.E 1)) := by
    have : -(p.O 1 - p.E 1) = p.E 1 - p.O 1 := by ring
    rw [this]; exact QBox.mem_sub b.ey b.oy
  have hO1_0 : O1_0Box.mem (simStep p.E p.k p.O 0) := by
    have hcoord : simStep p.E p.k p.O 0 = p.E 0 + (p.O 0 - p.E 0) * p.k := by
      simp [simStep, conjY]; ring
    rw [hcoord]
    have hm := QBox.mem_mulNPNN hcOE0 hk (by qok) (by qok)
    exact QBox.mem_mono (QBox.mem_add b.ex hm) (by qok) (by qok)
  have hO1_1 : O1_1Box.mem (simStep p.E p.k p.O 1) := by
    have hcoord : simStep p.E p.k p.O 1 = p.E 1 + p.k * (-(p.O 1 - p.E 1)) := by
      simp [simStep, conjY]
    rw [hcoord]
    have hm := QBox.mem_mulNN hk hcOE1 (by qok) (by qok)
    exact QBox.mem_mono (QBox.mem_add b.ey hm) (by qok) (by qok)
  have hv0 : QBox.mem (O1_0Box.sub OStar0Box) (simStep p.E p.k p.O 0 - p.O 0) :=
    QBox.mem_sub hO1_0 b.ox
  have hv1 : QBox.mem (O1_1Box.sub OStar1Box) (simStep p.E p.k p.O 1 - p.O 1) :=
    QBox.mem_sub hO1_1 b.oy
  have hdl : 0 ≤ (simStep p.E p.k p.O 1 - p.O 1) * cos p.low -
      (simStep p.E p.k p.O 0 - p.O 0) * sin p.low := by
    have h1 := QBox.mem_mulNN hv1 hcosLow (by qok) (by qok)
    have h2 := QBox.mem_mulNPNN hsinLow hv0 (by qok) (by qok)
    have hlo : (0 : ℝ) ≤ ((O1_1Box.sub OStar1Box).mulNN cosLowBox).lo -
        (sinLowBox.mulNPNN (O1_0Box.sub OStar0Box)).hi := by qok
    linarith [h1.1, h2.2]
  have hdr : 0 ≤ (simStep p.E p.k p.O 1 - p.O 1) * cos p.high -
      (simStep p.E p.k p.O 0 - p.O 0) * sin p.high := by
    have h1 := QBox.mem_mulNN hv1 hcosHigh (by qok) (by qok)
    have h2 := QBox.mem_mulNN hv0 hsinHigh (by qok) (by qok)
    have hlo : (0 : ℝ) ≤ ((O1_1Box.sub OStar1Box).mulNN cosHighBox).lo -
        ((O1_0Box.sub OStar0Box).mulNN sinHighBox).hi := by qok
    linarith [h1.1, h2.2]
  have hk_pos : 0 < p.k := lt_of_lt_of_le (by qok) hk.1
  have hkR_pos : 0 < p.k * p.R := mul_pos hk_pos p.rpos
  -- 在出口 W 处采用消相消圆幂恒等式证明严格空
  have hW_clear : p.k * p.R < dist (simStep p.E p.k p.O) p.W := by
    have hEW0 : QBox.mem (E0Box.sub W0Box) (p.E 0 - p.W 0) := QBox.mem_sub b.ex b.wx
    have hEW1 : QBox.mem (E1Box.sub W1Box) (p.E 1 - p.W 1) := QBox.mem_sub b.ey b.wy
    have hsEW0 := QBox.mem_sqNN hEW0 (by qok)
    have hsEW1 := QBox.mem_sqNN hEW1 (by qok)
    have hEW_sq : ((E0Box.sub W0Box).sqNN.lo : ℝ) + ((E1Box.sub W1Box).sqNN.lo : ℝ) ≤ ‖p.E - p.W‖ ^ 2 := by
      have : ‖p.E - p.W‖ ^ 2 = (p.E 0 - p.W 0) ^ 2 + (p.E 1 - p.W 1) ^ 2 := by
        rw [norm2]; simp [PiLp.sub_apply]; ring
      rw [this]; linarith [hsEW0.1, hsEW1.1]
    have hdot_lo : (((OStar0Box.sub E0Box).mulNPNN (E0Box.sub W0Box)).lo : ℝ) +
        (((E1Box.sub W1Box).mulNN (E1Box.sub OStar1Box)).lo : ℝ) ≤
        ⟪p.E - p.W, conjY (p.O - p.E)⟫ := by
      rw [inner_eq_coords]
      have h0 : conjY (p.O - p.E) 0 = p.O 0 - p.E 0 := by simp [conjY]
      have h1 : conjY (p.O - p.E) 1 = -(p.O 1 - p.E 1) := by simp [conjY]
      rw [h0, h1]
      simp only [PiLp.sub_apply]
      have hp0 := QBox.mem_mulNPNN hcOE0 hEW0 (by qok) (by qok)
      have hp1 := QBox.mem_mulNN hEW1 hcOE1 (by qok) (by qok)
      linarith [hp0.1, hp1.1]
    have hpow_EO : (1.80 * (mBox.lo : ℝ)) * (2 * (rStarBox.lo : ℝ)) ≤ dist p.E p.O ^ 2 - p.R ^ 2 := by
      have h1 : 1.80 * (mBox.lo : ℝ) ≤ dist p.E p.O - p.R := by linarith [b.diff, b.mm.1]
      have h2 : 2 * (rStarBox.lo : ℝ) ≤ dist p.E p.O + p.R := by
        have htri : p.R ≤ dist p.E p.O := by linarith [b.diff, b.ml]
        linarith [b.rr.1, htri]
      have hfact : dist p.E p.O ^ 2 - p.R ^ 2 = (dist p.E p.O - p.R) * (dist p.E p.O + p.R) := by
        ring
      rw [hfact]
      exact mul_le_mul h1 h2 (by qok) (by linarith [b.diff, b.ml])
    have hk_sq : (kBox.lo : ℝ) ^ 2 ≤ p.k ^ 2 :=
      pow_le_pow_left₀ (by qok) hk.1 2
    have hdot_term : 2 * (kBox.hi : ℝ) *
        ((((OStar0Box.sub E0Box).mulNPNN (E0Box.sub W0Box)).lo : ℝ) +
         (((E1Box.sub W1Box).mulNN (E1Box.sub OStar1Box)).lo : ℝ)) ≤
        2 * p.k * ⟪p.E - p.W, conjY (p.O - p.E)⟫ := by
      have hd_neg : (((OStar0Box.sub E0Box).mulNPNN (E0Box.sub W0Box)).lo : ℝ) +
         (((E1Box.sub W1Box).mulNN (E1Box.sub OStar1Box)).lo : ℝ) ≤ 0 := by qok
      have h1 : 2 * p.k * ((((OStar0Box.sub E0Box).mulNPNN (E0Box.sub W0Box)).lo : ℝ) +
          (((E1Box.sub W1Box).mulNN (E1Box.sub OStar1Box)).lo : ℝ)) ≤
          2 * p.k * ⟪p.E - p.W, conjY (p.O - p.E)⟫ :=
        mul_le_mul_of_nonneg_left hdot_lo (by linarith)
      have h2 : 2 * (kBox.hi : ℝ) * ((((OStar0Box.sub E0Box).mulNPNN (E0Box.sub W0Box)).lo : ℝ) +
          (((E1Box.sub W1Box).mulNN (E1Box.sub OStar1Box)).lo : ℝ)) ≤
          2 * p.k * ((((OStar0Box.sub E0Box).mulNPNN (E0Box.sub W0Box)).lo : ℝ) +
          (((E1Box.sub W1Box).mulNN (E1Box.sub OStar1Box)).lo : ℝ)) :=
        mul_le_mul_of_nonpos_right (by linarith [hk.2]) hd_neg
      exact h2.trans h1
    have hpos_q : (0 : ℝ) <
        (((E0Box.sub W0Box).sqNN.lo : ℝ) + ((E1Box.sub W1Box).sqNN.lo : ℝ)) +
        2 * (kBox.hi : ℝ) *
          ((((OStar0Box.sub E0Box).mulNPNN (E0Box.sub W0Box)).lo : ℝ) +
           (((E1Box.sub W1Box).mulNN (E1Box.sub OStar1Box)).lo : ℝ)) +
        (kBox.lo : ℝ) ^ 2 * ((1.80 * (mBox.lo : ℝ)) * (2 * (rStarBox.lo : ℝ))) := by qok
    have hk2_term : (kBox.lo : ℝ) ^ 2 * ((1.80 * (mBox.lo : ℝ)) * (2 * (rStarBox.lo : ℝ))) ≤
        p.k ^ 2 * (dist p.E p.O ^ 2 - p.R ^ 2) :=
      mul_le_mul hk_sq hpow_EO (by qok) (sq_nonneg _)
    have hpow_pos : 0 < dist (simStep p.E p.k p.O) p.W ^ 2 - (p.k * p.R) ^ 2 := by
      rw [simStep_dist_sq_sub_scaled_sq]
      linarith
    nlinarith [dist_nonneg (x := simStep p.E p.k p.O) (y := p.W)]
  -- 在孤立角点 T 处直接核对
  have hT_clear : p.k * p.R < dist (simStep p.E p.k p.O) p.T := by
    have hdx := QBox.mem_sub hO1_0 b.tx
    have hdy := QBox.mem_sub hO1_1 b.ty
    have hsx := QBox.mem_sqNP hdx (by qok)
    have hsy := QBox.mem_sqNP hdy (by qok)
    have hR1 := QBox.mem_mulNN hk b.rr (by qok) (by qok)
    have hR1_sq := QBox.mem_sqNN hR1 (by qok)
    have hcmp : ((kBox.mulNN rStarBox).sqNN.hi : ℝ) <
        ((O1_0Box.sub T0Box).sqNP.lo + (O1_1Box.sub T1Box).sqNP.lo : ℝ) := by qok
    have hsq : (p.k * p.R) ^ 2 < dist (simStep p.E p.k p.O) p.T ^ 2 := by
      rw [dist_sq_eq_coords]; linarith [hsx.1, hsy.1, hR1_sq.2]
    nlinarith [dist_nonneg (x := simStep p.E p.k p.O) (y := p.T)]
  intro z hz
  rw [pow_one, hO1_eq]
  simp only [Plan.arc, arcTarget, mem_insert_iff, mem_image] at hz
  rcases hz with rfl | ⟨θ, hθ, rfl⟩
  · rw [face_at_tip]; exact hT_clear
  · rw [face_at_angle]
    have hge := dist_switchArcPt_ge_right p.rpos.le hθ.1 hθ.2 hw_lt hdl hdr
    have heqW : switchArcPt p.O p.R p.high = p.W := by
      rw [← face_at_angle, face_at_high]
    rw [heqW] at hge
    exact lt_of_lt_of_le hW_clear hge

/-- 推论：由 `a : p.Data` 证明 `p.clear 1 p.arc`。 -/
theorem clear_one_arc_of_data (p : Plan) (a : p.Data) : p.clear 1 p.arc :=
  clear_one_arc_of_bounds_and_k p (p.bounds a) (scale_box_from_ideal_and_r p.ideal a.rg a.rh).2

/-- D 组汇总主定理。 -/
theorem lean21D_main (p : Plan) (a : p.Data) : p.circleBand ∧ p.clear 1 p.arc :=
  ⟨circleBand_of_data p a, clear_one_arc_of_data p a⟩

#print axioms inner_unitVec_ge_min
#print axioms dist_switchArcPt_le_max_ends
#print axioms norm_switchArcPt_ge_min_ends
#print axioms dist_switchArcPt_ge_right
#print axioms simStep_dist_sq_sub_scaled_sq
#print axioms arc_angle_and_trig_boxes
#print axioms circleBand_of_bounds
#print axioms circleBand_of_data
#print axioms clear_one_arc_of_bounds_and_k
#print axioms clear_one_arc_of_data
#print axioms lean21D_main

end
end DT.Lean21D
