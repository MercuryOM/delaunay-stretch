import FiniteRayApprox
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

open Filter Topology Set
open scoped RealInnerProductSpace Classical

namespace DT
noncomputable section

/-!
# Lean11B: 真实换向圆的全局空圆几何尾界、射线与切触排除及无穷壳层归约

本模块严格不把全局空性作为前提，完全从基本欧氏几何、微积分中值定理与自相似伸缩性质出发，形式化证明：
1. 竖直轴镜像 `mirrorX`（$z \mapsto -\bar{z}$）与交替收缩相似 `simStep` / `simIter` 的精确保距与空圆等价性，以及任意层对 $(j, j')$ 的偏移归约定理；
2. 几何递减保护射线 `GeoRay` 对全体 $l \in \mathbb{N}$（无截断）的严格圆外排除定理（4 种情形）及内向圆周基点射线反例定理；
3. 圆周切触 $C^1$ 曲线的严格外向导数排除定理（从根本上消除圆周邻域舍入误判）；
4. 中心圆尾界、换向圆内尾界（$j' \ge j + 2$ 与 $E$）、模板外尾界（$j' \le j - 3$）、核心外尾界（$j \ge 2$）、右半平面左臂隔离（$j \ge 1$）与 $C_{a_0}$ 左臂模板尾界，及本构型具体 Arb 参数的纯代数推演；
5. 全局空圆组装主定理（由有限核心/近邻窗口检验无条件导出全体换向圆 $C_{\mathrm{cent}}, C_{a_j}, -\overline{C_{a_j}}$（$\forall j \in \mathbb{N}$）的 `hempty` 与精确圆周点刻画 `hon`），并直接桥接至 `Lean10F` 的 `retriangulateArcSeq`。
-/

/-! ## 第一部分：镜像与交替收缩相似的空圆等价性 -/

/-- 关于虚轴（$x = 0$）的镜像反射：$z \mapsto -\bar{z}$，即 $(x, y) \mapsto (-x, y)$。 -/
def mirrorX (z : P) : P :=
  WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then -(z 0) else z 1)

/-- 关于实轴（$y = 0$）的复共轭反射：$(x, y) \mapsto (x, -y)$。 -/
def conjY (z : P) : P :=
  WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then z 0 else -(z 1))

theorem mirrorX_apply_zero (z : P) : mirrorX z 0 = -(z 0) := by
  simp [mirrorX]

theorem mirrorX_apply_one (z : P) : mirrorX z 1 = z 1 := by
  simp [mirrorX]

theorem mirrorX_involutive (z : P) : mirrorX (mirrorX z) = z := by
  apply PiLp.ext; intro i; fin_cases i <;> simp [mirrorX]

theorem mirrorX_zero : mirrorX 0 = 0 := by
  apply PiLp.ext; intro i; fin_cases i <;> simp [mirrorX]

theorem mirrorX_dist (x y : P) : dist (mirrorX x) (mirrorX y) = dist x y := by
  have hsq : dist (mirrorX x) (mirrorX y) ^ 2 = dist x y ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, norm2, norm2]
    simp only [PiLp.sub_apply, mirrorX_apply_zero, mirrorX_apply_one]
    ring
  nlinarith [dist_nonneg (x := mirrorX x) (y := mirrorX y), dist_nonneg (x := x) (y := y)]

theorem mirrorX_norm (x : P) : ‖mirrorX x‖ = ‖x‖ := by
  simpa [dist_zero_right, mirrorX_zero] using mirrorX_dist x 0

theorem conjY_apply_zero (z : P) : conjY z 0 = z 0 := by
  simp [conjY]

theorem conjY_apply_one (z : P) : conjY z 1 = -(z 1) := by
  simp [conjY]

theorem conjY_sub (x y : P) : conjY (x - y) = conjY x - conjY y := by
  apply PiLp.ext; intro i; fin_cases i <;> simp [conjY, sub_eq_add_neg, add_comm]

theorem conjY_norm (x : P) : ‖conjY x‖ = ‖x‖ := by
  have hsq : ‖conjY x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm2, norm2]
    simp only [conjY_apply_zero, conjY_apply_one]
    ring
  nlinarith [norm_nonneg (conjY x), norm_nonneg x]

theorem conjY_dist (x y : P) : dist (conjY x) (conjY y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← conjY_sub, conjY_norm]

/-- 单步交替收缩相似映射：$S(z) = E + k \cdot \overline{z - E}$。 -/
def simStep (E : P) (k : ℝ) (z : P) : P :=
  E + k • conjY (z - E)

/-- 第 `j` 次迭代相似映射：$S^j(z)$。 -/
def simIter (E : P) (k : ℝ) (j : ℕ) (z : P) : P :=
  (simStep E k)^[j] z

theorem simStep_fix (E : P) (k : ℝ) : simStep E k E = E := by
  unfold simStep
  have h0 : conjY (0 : P) = 0 := by
    apply PiLp.ext; intro i; fin_cases i <;> simp [conjY]
  rw [sub_self, h0, smul_zero, add_zero]

theorem simIter_zero (E : P) (k : ℝ) (z : P) : simIter E k 0 z = z := rfl

theorem simIter_succ (E : P) (k : ℝ) (j : ℕ) (z : P) :
    simIter E k (j + 1) z = simStep E k (simIter E k j z) :=
  Function.iterate_succ_apply' (simStep E k) j z

theorem simIter_add (E : P) (k : ℝ) (a b : ℕ) (z : P) :
    simIter E k (a + b) z = simIter E k a (simIter E k b z) :=
  Function.iterate_add_apply (simStep E k) a b z

theorem simIter_fix (E : P) (k : ℝ) (j : ℕ) : simIter E k j E = E := by
  induction j with
  | zero => rfl
  | succ n ih => rw [simIter_succ, ih, simStep_fix]

theorem simStep_dist {E : P} {k : ℝ} (hk : 0 ≤ k) (x y : P) :
    dist (simStep E k x) (simStep E k y) = k * dist x y := by
  unfold simStep
  rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hk, ← conjY_sub, conjY_norm, ← dist_eq_norm]
  rw [dist_sub_right]

theorem simIter_dist {E : P} {k : ℝ} (hk : 0 ≤ k) (j : ℕ) (x y : P) :
    dist (simIter E k j x) (simIter E k j y) = k ^ j * dist x y := by
  induction j with
  | zero => simp [simIter_zero]
  | succ n ih =>
    rw [simIter_succ, simIter_succ, simStep_dist hk, ih, pow_succ]
    ring

theorem simIter_dist_fix {E : P} {k : ℝ} (hk : 0 ≤ k) (j : ℕ) (z : P) :
    dist E (simIter E k j z) = k ^ j * dist E z := by
  have h := simIter_dist (E := E) hk j E z
  rwa [simIter_fix] at h

theorem simIter_zero_image (E : P) (k : ℝ) (B : Set P) :
    simIter E k 0 '' B = B := by
  ext z; simp [simIter_zero]

/-- 相似尺度不变性（开圆盘外 / 圆周上 / 严格圆外）。 -/
theorem simIter_strict_outside_iff {E O z : P} {k r : ℝ} (hk : 0 < k) (j : ℕ) :
    k ^ j * r < dist (simIter E k j O) (simIter E k j z) ↔ r < dist O z := by
  rw [simIter_dist hk.le]
  have hkj : 0 < k ^ j := pow_pos hk j
  exact mul_lt_mul_iff_right₀ hkj

theorem simIter_le_outside_iff {E O z : P} {k r : ℝ} (hk : 0 < k) (j : ℕ) :
    k ^ j * r ≤ dist (simIter E k j O) (simIter E k j z) ↔ r ≤ dist O z := by
  rw [simIter_dist hk.le]
  have hkj : 0 < k ^ j := pow_pos hk j
  exact mul_le_mul_iff_right₀ hkj

theorem simIter_on_circle_iff {E O z : P} {k r : ℝ} (hk : 0 < k) (j : ℕ) :
    dist (simIter E k j O) (simIter E k j z) = k ^ j * r ↔ dist O z = r := by
  rw [simIter_dist hk.le]
  have hkj : k ^ j ≠ 0 := (pow_pos hk j).ne'
  exact mul_right_inj' hkj

/-- 偏移归约（$j \le j'$）：层对 $(C_{a_j}, S^{j'}(z))$ 精确等价于 $(C_{a_0}, S^{j'-j}(z))$。 -/
theorem simIter_pair_reduce_le {E O z : P} {k r : ℝ} (hk : 0 < k) {j j' : ℕ} (hle : j ≤ j') :
    k ^ j * r < dist (simIter E k j O) (simIter E k j' z) ↔
      r < dist O (simIter E k (j' - j) z) := by
  have hsplit : j' = j + (j' - j) := (Nat.add_sub_of_le hle).symm
  conv_lhs => rw [hsplit, simIter_add]
  exact simIter_strict_outside_iff hk j

/-- 偏移归约（$j' \le j$）：层对 $(C_{a_j}, S^{j'}(z))$ 精确等价于 $(C_{a_{j-j'}}, z)$。 -/
theorem simIter_pair_reduce_ge {E O z : P} {k r : ℝ} (hk : 0 < k) {j j' : ℕ} (hle : j' ≤ j) :
    k ^ j * r < dist (simIter E k j O) (simIter E k j' z) ↔
      k ^ (j - j') * r < dist (simIter E k (j - j') O) z := by
  have hsplit : j = j' + (j - j') := (Nat.add_sub_of_le hle).symm
  conv_lhs =>
    rw [hsplit, pow_add, mul_assoc, simIter_add]
  exact simIter_strict_outside_iff hk j'

theorem simIter_pair_le_reduce_ge {E O z : P} {k r : ℝ} (hk : 0 < k) {j j' : ℕ} (hle : j' ≤ j) :
    k ^ j * r ≤ dist (simIter E k j O) (simIter E k j' z) ↔
      k ^ (j - j') * r ≤ dist (simIter E k (j - j') O) z := by
  have hsplit : j = j' + (j - j') := (Nat.add_sub_of_le hle).symm
  conv_lhs =>
    rw [hsplit, pow_add, mul_assoc, simIter_add]
  exact simIter_le_outside_iff hk j'

theorem simIter_pair_eq_reduce_ge {E O z : P} {k r : ℝ} (hk : 0 < k) {j j' : ℕ} (hle : j' ≤ j) :
    dist (simIter E k j O) (simIter E k j' z) = k ^ j * r ↔
      dist (simIter E k (j - j') O) z = k ^ (j - j') * r := by
  have hsplit : j = j' + (j - j') := (Nat.add_sub_of_le hle).symm
  conv_lhs =>
    rw [hsplit, pow_add, mul_assoc, simIter_add]
  exact simIter_on_circle_iff hk j'

/-! ## 第二部分：无穷几何递减保护射线的严格圆外排除定理（覆盖全体 $l \in \mathbb{N}$）与内向反例 -/

/-- 射线距离平方展开恒等式：$\|q + t v - O\|^2 = \|q - O\|^2 + 2t\langle q - O, v\rangle + t^2\|v\|^2$。 -/
theorem dist_sq_ray_add (O q v : P) (t : ℝ) :
    dist O (q + t • v) ^ 2 =
      dist O q ^ 2 + 2 * t * ⟪q - O, v⟫ + t ^ 2 * ‖v‖ ^ 2 := by
  rw [dist_comm O (q + t • v), dist_comm O q, dist_eq_norm, dist_eq_norm]
  have hre : (q + t • v) - O = (q - O) + t • v := by abel
  rw [hre, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- 情形 1（圆周基点 / 圆外基点 + 严格外向内积）：对一切 $l \in \mathbb{N}$，射线点严格在圆外。 -/
theorem geoRay_pt_strict_outside_of_base_ge_inner_pos
    {O : P} {r : ℝ} (hr : 0 < r) (R : GeoRay)
    (hrad : 0 < R.rad) (hratio : 0 < R.ratio)
    (hbase : r ≤ dist O R.base)
    (hinner : 0 < ⟪R.base - O, R.dir⟫) (l : ℕ) :
    r < dist O (R.pt l) := by
  have ht : 0 < R.rad * R.ratio ^ l := mul_pos hrad (pow_pos hratio l)
  have hsq : r ^ 2 < dist O (R.pt l) ^ 2 := by
    rw [GeoRay.pt, dist_sq_ray_add]
    have hbase2 : r ^ 2 ≤ dist O R.base ^ 2 :=
      pow_le_pow_left₀ hr.le hbase 2
    have hterm1 : 0 < 2 * (R.rad * R.ratio ^ l) * ⟪R.base - O, R.dir⟫ :=
      mul_pos (mul_pos (by norm_num) ht) hinner
    have hterm2 : 0 ≤ (R.rad * R.ratio ^ l) ^ 2 * ‖R.dir‖ ^ 2 := by positivity
    linarith
  nlinarith [dist_nonneg (x := O) (y := R.pt l), hr]

/-- 情形 1 推论（精确圆周刻画）：基点在圆周上且严格外向时，无圆内点且唯一圆周点为基点。 -/
theorem geoRay_limitSet_of_base_on_circle_outward
    {O : P} {r : ℝ} (hr : 0 < r) (R : GeoRay)
    (hrad : 0 < R.rad) (hratio : 0 < R.ratio)
    (hbase : dist O R.base = r)
    (hinner : 0 < ⟪R.base - O, R.dir⟫) :
    (∀ z ∈ R.limitSet, r ≤ dist O z) ∧
    (∀ z ∈ R.limitSet, dist O z = r → z = R.base) := by
  constructor
  · intro z hz
    rcases hz with rfl | ⟨l, rfl⟩
    · exact hbase.ge
    · exact (geoRay_pt_strict_outside_of_base_ge_inner_pos hr R hrad hratio hbase.ge hinner l).le
  · intro z hz heq
    rcases hz with rfl | ⟨l, rfl⟩
    · rfl
    · have hgt := geoRay_pt_strict_outside_of_base_ge_inner_pos hr R hrad hratio hbase.ge hinner l
      linarith

/-- 情形 2（严格圆外基点 + 非负外向内积）：整条极限射线严格在圆外。 -/
theorem geoRay_limitSet_strict_outside_of_base_gt_inner_nonneg
    {O : P} {r : ℝ} (hr : 0 < r) (R : GeoRay)
    (hbase : r < dist O R.base)
    (hinner : 0 ≤ ⟪R.base - O, R.dir⟫) :
    ∀ z ∈ R.limitSet, r < dist O z := by
  intro z hz
  rcases hz with rfl | ⟨l, rfl⟩
  · exact hbase
  · have ht : 0 ≤ R.rad * R.ratio ^ l := mul_nonneg R.rad_nonneg (pow_nonneg R.ratio_nonneg l)
    have hsq : r ^ 2 < dist O (R.pt l) ^ 2 := by
      rw [GeoRay.pt, dist_sq_ray_add]
      have hbase2 : r ^ 2 < dist O R.base ^ 2 :=
        pow_lt_pow_left₀ hbase hr.le (by norm_num)
      have hterm1 : 0 ≤ 2 * (R.rad * R.ratio ^ l) * ⟪R.base - O, R.dir⟫ :=
        mul_nonneg (mul_nonneg (by norm_num) ht) hinner
      have hterm2 : 0 ≤ (R.rad * R.ratio ^ l) ^ 2 * ‖R.dir‖ ^ 2 := by positivity
      linarith
    nlinarith [dist_nonneg (x := O) (y := R.pt l), hr]

/-- 情形 3（严格圆外基点 + 正二次判别式，允许内向射线）：整条极限射线严格在圆外。 -/
theorem geoRay_limitSet_strict_outside_of_disc_pos
    {O : P} {r : ℝ} (hr : 0 < r) (R : GeoRay)
    (hdir : 0 < ‖R.dir‖)
    (hdisc : ⟪R.base - O, R.dir⟫ ^ 2 < (dist O R.base ^ 2 - r ^ 2) * ‖R.dir‖ ^ 2) :
    ∀ z ∈ R.limitSet, r < dist O z := by
  have hdir2 : 0 < ‖R.dir‖ ^ 2 := pow_pos hdir 2
  have hbase_sq : r ^ 2 < dist O R.base ^ 2 := by
    have hnn : 0 ≤ ⟪R.base - O, R.dir⟫ ^ 2 := sq_nonneg _
    have hpos : 0 < (dist O R.base ^ 2 - r ^ 2) * ‖R.dir‖ ^ 2 := lt_of_le_of_lt hnn hdisc
    have : 0 < dist O R.base ^ 2 - r ^ 2 := pos_of_mul_pos_left hpos hdir2.le
    linarith
  intro z hz
  rcases hz with rfl | ⟨l, rfl⟩
  · nlinarith [dist_nonneg (x := O) (y := R.base), hr]
  · set t := R.rad * R.ratio ^ l
    have hsq : r ^ 2 < dist O (R.pt l) ^ 2 := by
      rw [GeoRay.pt, dist_sq_ray_add]
      have hident :
          ((dist O R.base ^ 2 + 2 * t * ⟪R.base - O, R.dir⟫ + t ^ 2 * ‖R.dir‖ ^ 2) - r ^ 2) * ‖R.dir‖ ^ 2 =
            (t * ‖R.dir‖ ^ 2 + ⟪R.base - O, R.dir⟫) ^ 2 +
              ((dist O R.base ^ 2 - r ^ 2) * ‖R.dir‖ ^ 2 - ⟪R.base - O, R.dir⟫ ^ 2) := by ring
      have hrhs : 0 < (t * ‖R.dir‖ ^ 2 + ⟪R.base - O, R.dir⟫) ^ 2 +
          ((dist O R.base ^ 2 - r ^ 2) * ‖R.dir‖ ^ 2 - ⟪R.base - O, R.dir⟫ ^ 2) := by
        linarith [sq_nonneg (t * ‖R.dir‖ ^ 2 + ⟪R.base - O, R.dir⟫)]
      have hlhs : 0 < ((dist O R.base ^ 2 + 2 * t * ⟪R.base - O, R.dir⟫ + t ^ 2 * ‖R.dir‖ ^ 2) - r ^ 2) * ‖R.dir‖ ^ 2 := by
        linarith
      have hsub : 0 < (dist O R.base ^ 2 + 2 * t * ⟪R.base - O, R.dir⟫ + t ^ 2 * ‖R.dir‖ ^ 2) - r ^ 2 :=
        pos_of_mul_pos_left hlhs hdir2.le
      linarith
    nlinarith [dist_nonneg (x := O) (y := R.pt l), hr]

/-- 情形 4（在 $[0, w]$ 上单调递减且首点 $l = 0$ 在圆外）：整条极限射线严格在圆外。 -/
theorem geoRay_limitSet_strict_outside_of_monotone_end
    {O : P} {r : ℝ} (hr : 0 < r) (R : GeoRay)
    (hmono : ⟪R.base - O, R.dir⟫ + R.rad * ‖R.dir‖ ^ 2 ≤ 0)
    (hpt0 : r < dist O (R.pt 0)) :
    ∀ z ∈ R.limitSet, r < dist O z := by
  have hpt0_sq : r ^ 2 < dist O (R.pt 0) ^ 2 :=
    pow_lt_pow_left₀ hpt0 hr.le (by norm_num)
  have hpt0_exp : dist O (R.pt 0) ^ 2 =
      dist O R.base ^ 2 + 2 * R.rad * ⟪R.base - O, R.dir⟫ + R.rad ^ 2 * ‖R.dir‖ ^ 2 := by
    simpa [GeoRay.pt] using dist_sq_ray_add O R.base R.dir R.rad
  have hquad_ge : ∀ t : ℝ, 0 ≤ t → t ≤ R.rad →
      dist O (R.pt 0) ^ 2 ≤ dist O R.base ^ 2 + 2 * t * ⟪R.base - O, R.dir⟫ + t ^ 2 * ‖R.dir‖ ^ 2 := by
    intro t ht0 htr
    rw [hpt0_exp]
    have hdiff :
        (dist O R.base ^ 2 + 2 * t * ⟪R.base - O, R.dir⟫ + t ^ 2 * ‖R.dir‖ ^ 2) -
          (dist O R.base ^ 2 + 2 * R.rad * ⟪R.base - O, R.dir⟫ + R.rad ^ 2 * ‖R.dir‖ ^ 2) =
        (R.rad - t) * (-(2 * ⟪R.base - O, R.dir⟫ + (R.rad + t) * ‖R.dir‖ ^ 2)) := by ring
    have h1 : 0 ≤ R.rad - t := sub_nonneg.mpr htr
    have h2 : 2 * ⟪R.base - O, R.dir⟫ + (R.rad + t) * ‖R.dir‖ ^ 2 ≤ 0 := by
      have hrt : (R.rad + t) * ‖R.dir‖ ^ 2 ≤ 2 * R.rad * ‖R.dir‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      linarith
    have hprod : 0 ≤ (R.rad - t) * (-(2 * ⟪R.base - O, R.dir⟫ + (R.rad + t) * ‖R.dir‖ ^ 2)) :=
      mul_nonneg h1 (by linarith)
    linarith
  intro z hz
  rcases hz with rfl | ⟨l, rfl⟩
  · have h0 := hquad_ge 0 le_rfl R.rad_nonneg
    have hsq : r ^ 2 < dist O R.base ^ 2 := by linarith
    nlinarith [dist_nonneg (x := O) (y := R.base), hr]
  · set t := R.rad * R.ratio ^ l
    have ht0 : 0 ≤ t := mul_nonneg R.rad_nonneg (pow_nonneg R.ratio_nonneg l)
    have hpow1 : R.ratio ^ l ≤ 1 := pow_le_one₀ R.ratio_nonneg R.ratio_lt_one.le
    have htr : t ≤ R.rad := by
      calc R.rad * R.ratio ^ l ≤ R.rad * 1 := mul_le_mul_of_nonneg_left hpow1 R.rad_nonneg
        _ = R.rad := mul_one _
    have hge := hquad_ge t ht0 htr
    have hsq : r ^ 2 < dist O (R.pt l) ^ 2 := by
      rw [GeoRay.pt, dist_sq_ray_add]
      linarith
    nlinarith [dist_nonneg (x := O) (y := R.pt l), hr]

/-- 反例定理：若圆周基点射线内积严格为负，则存在 $N$ 使一切 $l \ge N$ 的射线点严格落入开圆盘内。 -/
theorem inward_boundary_ray_violates_empty
    {O : P} {r : ℝ} (hr : 0 < r) (R : GeoRay)
    (hrad : 0 < R.rad) (hratio : 0 < R.ratio)
    (hbase : dist O R.base = r)
    (hinward : ⟪R.base - O, R.dir⟫ < 0) :
    ∃ N : ℕ, ∀ l ≥ N, dist O (R.pt l) < r := by
  have hneg : 0 < -2 * ⟪R.base - O, R.dir⟫ := by linarith
  have hlim : Tendsto (fun l : ℕ => (R.rad * R.ratio ^ l) * ‖R.dir‖ ^ 2) atTop (𝓝 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one R.ratio_nonneg R.ratio_lt_one
    simpa using ((hp.const_mul R.rad).mul_const (‖R.dir‖ ^ 2))
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds hneg)).exists_forall_of_atTop
  refine ⟨N, fun l hl => ?_⟩
  have ht : 0 < R.rad * R.ratio ^ l := mul_pos hrad (pow_pos hratio l)
  have hlt := hN l hl
  have hsq : dist O (R.pt l) ^ 2 < r ^ 2 := by
    rw [GeoRay.pt, dist_sq_ray_add, hbase]
    have hfac :
        2 * (R.rad * R.ratio ^ l) * ⟪R.base - O, R.dir⟫ +
          (R.rad * R.ratio ^ l) ^ 2 * ‖R.dir‖ ^ 2 =
        (R.rad * R.ratio ^ l) *
          (2 * ⟪R.base - O, R.dir⟫ + (R.rad * R.ratio ^ l) * ‖R.dir‖ ^ 2) := by ring
    have hneg_fac : 2 * ⟪R.base - O, R.dir⟫ + (R.rad * R.ratio ^ l) * ‖R.dir‖ ^ 2 < 0 := by
      linarith
    have hmul_neg :
        (R.rad * R.ratio ^ l) *
          (2 * ⟪R.base - O, R.dir⟫ + (R.rad * R.ratio ^ l) * ‖R.dir‖ ^ 2) < 0 :=
      mul_neg_of_pos_of_neg ht hneg_fac
    linarith
  nlinarith [dist_nonneg (x := O) (y := R.pt l), hr]

/-! ## 第三部分：圆周切触 $C^1$ 曲线的严格外向导数排除定理（消除圆周邻域舍入误判） -/

theorem hasDerivAt_dist_sq {γ : ℝ → P} {O v : P} {t : ℝ}
    (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s => dist O (γ s) ^ 2) (2 * ⟪γ t - O, v⟫) t := by
  have heq : (fun s => dist O (γ s) ^ 2) = fun s => ⟪γ s - O, γ s - O⟫ := by
    funext s
    rw [dist_comm, dist_eq_norm, real_inner_self_eq_norm_sq]
  rw [heq]
  have hsub : HasDerivAt (fun s => γ s - O) v t := hγ.sub_const O
  have hinner := hsub.inner ℝ hsub
  have hcomm : ⟪γ t - O, v⟫ + ⟪v, γ t - O⟫ = 2 * ⟪γ t - O, v⟫ := by
    rw [real_inner_comm v (γ t - O)]; ring
  simpa [hcomm] using hinner

theorem curve_strict_outside_from_left_deriv
    {γ : ℝ → P} {γ' : ℝ → P} {O : P} {r a b : ℝ} (hr : 0 < r) (hab : a < b)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt γ (γ' t) t)
    (ha : dist O (γ a) = r)
    (hpos : ∀ t ∈ Set.Icc a b, 0 < ⟪γ t - O, γ' t⟫) :
    ∀ t ∈ Set.Ioc a b, r < dist O (γ t) := by
  let f : ℝ → ℝ := fun s => dist O (γ s) ^ 2
  have hf_cont : ContinuousOn f (Set.Icc a b) := by
    intro t ht
    exact (hasDerivAt_dist_sq (hderiv t ht)).continuousAt.continuousWithinAt
  have hf_deriv : ∀ t ∈ interior (Set.Icc a b), 0 < deriv f t := by
    intro t ht
    have ht_icc : t ∈ Set.Icc a b := interior_subset ht
    have hd := hasDerivAt_dist_sq (O := O) (hderiv t ht_icc)
    rw [hd.deriv]
    exact mul_pos (by norm_num) (hpos t ht_icc)
  have hmono : StrictMonoOn f (Set.Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc a b) hf_cont hf_deriv
  intro t ht
  have hsq : r ^ 2 < dist O (γ t) ^ 2 := by
    have hlt := hmono ⟨le_rfl, hab.le⟩ ⟨ht.1.le, ht.2⟩ ht.1
    simpa [f, ha] using hlt
  nlinarith [dist_nonneg (x := O) (y := γ t), hr]

theorem curve_strict_outside_from_right_deriv
    {γ : ℝ → P} {γ' : ℝ → P} {O : P} {r a b : ℝ} (hr : 0 < r) (hab : a < b)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt γ (γ' t) t)
    (hb : dist O (γ b) = r)
    (hneg : ∀ t ∈ Set.Icc a b, ⟪γ t - O, γ' t⟫ < 0) :
    ∀ t ∈ Set.Ico a b, r < dist O (γ t) := by
  let f : ℝ → ℝ := fun s => dist O (γ s) ^ 2
  have hf_cont : ContinuousOn f (Set.Icc a b) := by
    intro t ht
    exact (hasDerivAt_dist_sq (hderiv t ht)).continuousAt.continuousWithinAt
  have hf_deriv : ∀ t ∈ interior (Set.Icc a b), deriv f t < 0 := by
    intro t ht
    have ht_icc : t ∈ Set.Icc a b := interior_subset ht
    have hd := hasDerivAt_dist_sq (O := O) (hderiv t ht_icc)
    rw [hd.deriv]
    exact mul_neg_of_pos_of_neg (by norm_num) (hneg t ht_icc)
  have hanti : StrictAntiOn f (Set.Icc a b) :=
    strictAntiOn_of_deriv_neg (convex_Icc a b) hf_cont hf_deriv
  intro t ht
  have hsq : r ^ 2 < dist O (γ t) ^ 2 := by
    have hlt := hanti ⟨ht.1, ht.2.le⟩ ⟨hab.le, le_rfl⟩ ht.2
    simpa [f, hb] using hlt
  nlinarith [dist_nonneg (x := O) (y := γ t), hr]

theorem curve_global_outside_split_left
    {γ τ : ℝ → P} {speed : ℝ → ℝ} {O : P} {r δ : ℝ}
    (hr : 0 < r) (hδ0 : 0 < δ)
    (hderiv : ∀ t ∈ Set.Icc 0 δ, HasDerivAt γ (speed t • τ t) t)
    (hspeed : ∀ t ∈ Set.Icc 0 δ, 0 < speed t)
    (h0 : dist O (γ 0) = r)
    (hout : ∀ t ∈ Set.Icc 0 δ, 0 < ⟪γ t - O, τ t⟫)
    (hrem : ∀ t ∈ Set.Icc δ 1, r < dist O (γ t)) :
    (∀ t ∈ Set.Icc 0 1, r ≤ dist O (γ t)) ∧
    (∀ t ∈ Set.Ioc 0 1, r < dist O (γ t)) := by
  have hleft : ∀ t ∈ Set.Ioc 0 δ, r < dist O (γ t) := by
    refine curve_strict_outside_from_left_deriv hr hδ0 hderiv h0 ?_
    intro t ht
    rw [real_inner_smul_right]
    exact mul_pos (hspeed t ht) (hout t ht)
  have hstrict : ∀ t ∈ Set.Ioc 0 1, r < dist O (γ t) := by
    intro t ht
    by_cases hle : t ≤ δ
    · exact hleft t ⟨ht.1, hle⟩
    · exact hrem t ⟨le_of_not_ge hle, ht.2⟩
  refine ⟨fun t ht => ?_, hstrict⟩
  rcases eq_or_lt_of_le ht.1 with rfl | hpos
  · exact h0.ge
  · exact (hstrict t ⟨hpos, ht.2⟩).le

theorem curve_global_outside_split_right
    {γ τ : ℝ → P} {speed : ℝ → ℝ} {O : P} {r δ : ℝ}
    (hr : 0 < r) (hδ1 : δ < 1)
    (hderiv : ∀ t ∈ Set.Icc δ 1, HasDerivAt γ (speed t • τ t) t)
    (hspeed : ∀ t ∈ Set.Icc δ 1, 0 < speed t)
    (h1 : dist O (γ 1) = r)
    (hout : ∀ t ∈ Set.Icc δ 1, 0 < ⟪γ t - O, -τ t⟫)
    (hrem : ∀ t ∈ Set.Icc 0 δ, r < dist O (γ t)) :
    (∀ t ∈ Set.Icc 0 1, r ≤ dist O (γ t)) ∧
    (∀ t ∈ Set.Ico 0 1, r < dist O (γ t)) := by
  have hright : ∀ t ∈ Set.Ico δ 1, r < dist O (γ t) := by
    refine curve_strict_outside_from_right_deriv hr hδ1 hderiv h1 ?_
    intro t ht
    rw [real_inner_smul_right]
    have hneg : ⟪γ t - O, τ t⟫ < 0 := by
      have := hout t ht
      rw [inner_neg_right] at this
      linarith
    exact mul_neg_of_pos_of_neg (hspeed t ht) hneg
  have hstrict : ∀ t ∈ Set.Ico 0 1, r < dist O (γ t) := by
    intro t ht
    by_cases hle : t ≤ δ
    · exact hrem t ⟨ht.1, hle⟩
    · exact hright t ⟨le_of_not_ge hle, ht.2⟩
  refine ⟨fun t ht => ?_, hstrict⟩
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · exact h1.ge
  · exact (hstrict t ⟨ht.1, hlt⟩).le

/-! ## 第四部分：无穷自相似壳层尾界与半平面隔离定理 -/

/-- 内尾界（深层 $j' \ge j + 2$ 与极限端点 $E$ 对 $C_{a_j}$）。 -/
theorem inner_tail_strict_outside
    {E O0 : P} {k m r0 Rmax : ℝ}
    (hk0 : 0 < k) (hk1 : k < 1) (hm : 0 < m) (hR : 0 ≤ Rmax)
    (hgap : Rmax * m * k ^ 2 < dist E O0 - r0) :
    (∀ j : ℕ, k ^ j * r0 < dist (simIter E k j O0) E) ∧
    (∀ j j' : ℕ, j + 2 ≤ j' → ∀ z : P, dist E z ≤ Rmax * m →
      k ^ j * r0 < dist (simIter E k j O0) (simIter E k j' z)) := by
  have hbase_gap : r0 < dist E O0 := by
    have hnn : 0 ≤ Rmax * m * k ^ 2 := by positivity
    linarith
  constructor
  · intro j
    rw [dist_comm, simIter_dist_fix hk0.le]
    exact mul_lt_mul_of_pos_left hbase_gap (pow_pos hk0 j)
  · intro j j' hle z hz
    rw [simIter_pair_reduce_le hk0 (by omega : j ≤ j')]
    have hdiff : 2 ≤ j' - j := by omega
    have hpow : k ^ (j' - j) ≤ k ^ 2 := pow_le_pow_of_le_one hk0.le hk1.le hdiff
    have hdz : dist E (simIter E k (j' - j) z) ≤ Rmax * m * k ^ 2 := by
      rw [simIter_dist_fix hk0.le]
      calc
        k ^ (j' - j) * dist E z ≤ k ^ 2 * (Rmax * m) :=
          mul_le_mul hpow hz dist_nonneg (pow_nonneg hk0.le 2)
        _ = Rmax * m * k ^ 2 := by ring
    have htri := dist_triangle E (simIter E k (j' - j) z) O0
    rw [dist_comm (simIter E k (j' - j) z) O0] at htri
    linarith

/-- 模板外尾界（浅层 $j' \le j - 3$ 对 $C_{a_j}$）。 -/
theorem outer_template_tail_strict_outside
    {E O0 : P} {k m r0 Rmin : ℝ}
    (hk0 : 0 < k) (hk1 : k < 1) (hr0 : 0 < r0)
    (hgap : (dist E O0 + r0) * k ^ 3 < Rmin * m)
    {j j' : ℕ} (hle : j' + 3 ≤ j) {z : P} (hz : Rmin * m ≤ dist E z) :
    k ^ j * r0 < dist (simIter E k j O0) (simIter E k j' z) := by
  rw [simIter_pair_reduce_ge hk0 (by omega : j' ≤ j)]
  have hdiff : 3 ≤ j - j' := by omega
  have hpow : k ^ (j - j') ≤ k ^ 3 := pow_le_pow_of_le_one hk0.le hk1.le hdiff
  have hpos_sum : 0 ≤ dist E O0 + r0 := by linarith [dist_nonneg (x := E) (y := O0)]
  have hbound : k ^ (j - j') * (dist E O0 + r0) < dist E z := by
    calc
      k ^ (j - j') * (dist E O0 + r0) ≤ k ^ 3 * (dist E O0 + r0) :=
        mul_le_mul_of_nonneg_right hpow hpos_sum
      _ = (dist E O0 + r0) * k ^ 3 := by ring
      _ < Rmin * m := hgap
      _ ≤ dist E z := hz
  have htri := dist_triangle E (simIter E k (j - j') O0) z
  rw [simIter_dist_fix hk0.le] at htri
  linarith

/-- 核心外尾界（Core 对一切 $C_{a_j}$，$j \ge 2$）。 -/
theorem outer_core_tail_strict_outside
    {E O0 : P} {k m r0 Rcore : ℝ}
    (hk0 : 0 < k) (hk1 : k < 1) (hr0 : 0 < r0)
    (hgap : (dist E O0 + r0) * k ^ 2 < Rcore * m)
    {j : ℕ} (hj : 2 ≤ j) {z : P} (hz : Rcore * m ≤ dist E z) :
    k ^ j * r0 < dist (simIter E k j O0) z := by
  have hpow : k ^ j ≤ k ^ 2 := pow_le_pow_of_le_one hk0.le hk1.le hj
  have hpos_sum : 0 ≤ dist E O0 + r0 := by linarith [dist_nonneg (x := E) (y := O0)]
  have hbound : k ^ j * (dist E O0 + r0) < dist E z := by
    calc
      k ^ j * (dist E O0 + r0) ≤ k ^ 2 * (dist E O0 + r0) :=
        mul_le_mul_of_nonneg_right hpow hpos_sum
      _ = (dist E O0 + r0) * k ^ 2 := by ring
      _ < Rcore * m := hgap
      _ ≤ dist E z := hz
  have htri := dist_triangle E (simIter E k j O0) z
  rw [simIter_dist_fix hk0.le] at htri
  linarith

/-- 中央圆尾界（深层 $j' \ge 1$ 与 $E$ 对 $C_{\mathrm{cent}} = B(0, 1)$）。 -/
theorem central_tail_strict_outside
    {E : P} {k m Rmax : ℝ}
    (hk0 : 0 < k) (hk1 : k < 1) (hm : 0 < m) (hR : 0 ≤ Rmax)
    (hgap : Rmax * m * k < ‖E‖ - 1) :
    1 < dist (0 : P) E ∧
    ∀ j' : ℕ, 1 ≤ j' → ∀ z : P, dist E z ≤ Rmax * m →
      1 < dist (0 : P) (simIter E k j' z) := by
  have hE1 : 1 < ‖E‖ := by
    have hnn : 0 ≤ Rmax * m * k := by positivity
    linarith
  constructor
  · simpa [dist_zero_left] using hE1
  · intro j' hj' z hz
    have hpow : k ^ j' ≤ k ^ 1 := pow_le_pow_of_le_one hk0.le hk1.le hj'
    rw [pow_one] at hpow
    have hdz : dist E (simIter E k j' z) ≤ Rmax * m * k := by
      rw [simIter_dist_fix hk0.le]
      calc
        k ^ j' * dist E z ≤ k * (Rmax * m) :=
          mul_le_mul hpow hz dist_nonneg hk0.le
        _ = Rmax * m * k := by ring
    have htri := dist_triangle (0 : P) (simIter E k j' z) E
    rw [dist_zero_left, dist_comm (simIter E k j' z) E] at htri
    linarith

/-- 右半平面隔离引理：若 $r < O_x$ 且 $z_x \le 0$，则严格有 $r < \operatorname{dist}(O, z)$。 -/
theorem right_halfplane_strict_outside {O z : P} {r : ℝ}
    (hO : r < O 0) (hz : z 0 ≤ 0) :
    r < dist O z := by
  have hcoord : |O 0 - z 0| ≤ dist O z := by
    have h1 : (O 0 - z 0) ^ 2 ≤ dist O z ^ 2 := by
      rw [dist_eq_norm, norm2]
      simp only [PiLp.sub_apply]
      nlinarith [sq_nonneg (O 1 - z 1)]
    have h2 : |O 0 - z 0| ^ 2 ≤ dist O z ^ 2 := by rwa [sq_abs]
    nlinarith [abs_nonneg (O 0 - z 0), dist_nonneg (x := O) (y := z)]
  have hpos : O 0 - z 0 ≤ |O 0 - z 0| := le_abs_self _
  linarith

/-- 对一切 $j \ge 1$ 的换向圆 $C_{a_j}$，只要 $k(\operatorname{dist}(E, O_0) + r_0) < E_x$，
    则 $k^j r_0 < (S^j(O_0))_x$。 -/
theorem switch_circle_right_halfplane
    {E O0 : P} {k r0 : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hr0 : 0 < r0)
    (hgap : k * (dist E O0 + r0) < E 0)
    {j : ℕ} (hj : 1 ≤ j) :
    k ^ j * r0 < (simIter E k j O0) 0 := by
  have hpow : k ^ j ≤ k := by
    simpa [pow_one] using pow_le_pow_of_le_one hk0.le hk1.le hj
  have hcoord : E 0 - (simIter E k j O0) 0 ≤ dist E (simIter E k j O0) := by
    have h1 : (E 0 - (simIter E k j O0) 0) ^ 2 ≤ dist E (simIter E k j O0) ^ 2 := by
      rw [dist_eq_norm, norm2]
      simp only [PiLp.sub_apply]
      nlinarith [sq_nonneg (E 1 - (simIter E k j O0) 1)]
    nlinarith [dist_nonneg (x := E) (y := simIter E k j O0)]
  rw [simIter_dist_fix hk0.le] at hcoord
  have hpos_sum : 0 ≤ dist E O0 + r0 := by linarith [dist_nonneg (x := E) (y := O0)]
  have hbound : k ^ j * (dist E O0 + r0) < E 0 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hpow hpos_sum) hgap
  linarith

/-- 左臂镜像模板尾界（对 $C_{a_0}$）。 -/
theorem mirror_template_tail_strict_outside_C0
    {E O0 : P} {k m r0 Rmax : ℝ}
    (hk0 : 0 < k) (hk1 : k < 1) (hm : 0 < m) (hR : 0 ≤ Rmax)
    (hgap : Rmax * m < dist O0 (mirrorX E) - r0) :
    r0 < dist O0 (mirrorX E) ∧
    ∀ j' : ℕ, ∀ z : P, dist E z ≤ Rmax * m →
      r0 < dist O0 (mirrorX (simIter E k j' z)) := by
  have hE : r0 < dist O0 (mirrorX E) := by
    have hnn : 0 ≤ Rmax * m := by positivity
    linarith
  refine ⟨hE, fun j' z hz => ?_⟩
  have hpow : k ^ j' ≤ 1 := pow_le_one₀ hk0.le hk1.le
  have hdm : dist (mirrorX E) (mirrorX (simIter E k j' z)) ≤ Rmax * m := by
    rw [mirrorX_dist, simIter_dist_fix hk0.le]
    calc
      k ^ j' * dist E z ≤ 1 * (Rmax * m) :=
        mul_le_mul hpow hz dist_nonneg (by norm_num)
      _ = Rmax * m := one_mul _
  have htri := dist_triangle O0 (mirrorX (simIter E k j' z)) (mirrorX E)
  rw [dist_comm (mirrorX (simIter E k j' z)) (mirrorX E)] at htri
  linarith

/-- 右臂深层半平面保持：$j \ge 1$ 的模板拷贝与 $E$ 均满足 $x \ge 0$。 -/
theorem right_arm_tail_x_nonneg
    {E : P} {k m Rmax : ℝ}
    (hk0 : 0 < k) (hk1 : k < 1) (hm : 0 < m) (hR : 0 ≤ Rmax)
    (hgap : Rmax * m * k < E 0) :
    0 ≤ E 0 ∧
    ∀ j : ℕ, 1 ≤ j → ∀ z : P, dist E z ≤ Rmax * m →
      0 ≤ (simIter E k j z) 0 := by
  have hE0 : 0 ≤ E 0 := by
    have hnn : 0 ≤ Rmax * m * k := by positivity
    linarith
  refine ⟨hE0, fun j hj z hz => ?_⟩
  have hpow : k ^ j ≤ k := by
    simpa [pow_one] using pow_le_pow_of_le_one hk0.le hk1.le hj
  have hcoord : E 0 - (simIter E k j z) 0 ≤ dist E (simIter E k j z) := by
    have h1 : (E 0 - (simIter E k j z) 0) ^ 2 ≤ dist E (simIter E k j z) ^ 2 := by
      rw [dist_eq_norm, norm2]
      simp only [PiLp.sub_apply]
      nlinarith [sq_nonneg (E 1 - (simIter E k j z) 1)]
    nlinarith [dist_nonneg (x := E) (y := simIter E k j z)]
  rw [simIter_dist_fix hk0.le] at hcoord
  have hdz : k ^ j * dist E z ≤ Rmax * m * k := by
    calc
      k ^ j * dist E z ≤ k * (Rmax * m) := mul_le_mul hpow hz dist_nonneg hk0.le
      _ = Rmax * m * k := by ring
  linarith

/-- 本构型具体 Arb 参数区间下全部 7 条尾界/半平面不等式的纯代数放电。 -/
theorem concrete_param_tail_ineqs
    {E O0 : P} {k m r0 : ℝ}
    (hk_lo : 0.036 < k) (hk_hi : k < 0.038)
    (hm_lo : 0.000758 < m) (hm_hi : m < 0.000759)
    (hEx : 1.06 < E 0) (hEnorm : 1.066 < ‖E‖)
    (hdiff : 1.80 * m < dist E O0 - r0)
    (hsum : dist E O0 + r0 < 1562 * m)
    (hmirrorE : 0.99 < dist O0 (mirrorX E) - r0) :
    (987 : ℝ) * m * k ^ 2 < dist E O0 - r0 ∧
    (dist E O0 + r0) * k ^ 3 < (1.35 : ℝ) * m ∧
    (dist E O0 + r0) * k ^ 2 < (33.4 : ℝ) * m ∧
    (987 : ℝ) * m * k < ‖E‖ - 1 ∧
    k * (dist E O0 + r0) < E 0 ∧
    (987 : ℝ) * m < dist O0 (mirrorX E) - r0 ∧
    (987 : ℝ) * m * k < E 0 := by
  have hm0 : 0 < m := by linarith
  have hk0 : 0 < k := by linarith
  have hk2 : k ^ 2 < (0.038 : ℝ) ^ 2 := by nlinarith
  have hk3 : k ^ 3 < (0.038 : ℝ) ^ 3 := by
    have : k ^ 2 * k < (0.038 : ℝ) ^ 2 * 0.038 := by nlinarith
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · have h1 : (dist E O0 + r0) * k ^ 3 < (1562 * m) * (0.038 : ℝ) ^ 3 := by
      have hk3_pos : 0 < k ^ 3 := pow_pos hk0 3
      calc
        (dist E O0 + r0) * k ^ 3 < (1562 * m) * k ^ 3 := mul_lt_mul_of_pos_right hsum hk3_pos
        _ < (1562 * m) * (0.038 : ℝ) ^ 3 := mul_lt_mul_of_pos_left hk3 (by linarith)
    nlinarith
  · have h1 : (dist E O0 + r0) * k ^ 2 < (1562 * m) * (0.038 : ℝ) ^ 2 := by
      have hk2_pos : 0 < k ^ 2 := pow_pos hk0 2
      calc
        (dist E O0 + r0) * k ^ 2 < (1562 * m) * k ^ 2 := mul_lt_mul_of_pos_right hsum hk2_pos
        _ < (1562 * m) * (0.038 : ℝ) ^ 2 := mul_lt_mul_of_pos_left hk2 (by linarith)
    nlinarith
  · nlinarith
  · have h1 : k * (dist E O0 + r0) < 0.038 * (1562 * m) := by
      calc
        k * (dist E O0 + r0) < k * (1562 * m) := mul_lt_mul_of_pos_left hsum hk0
        _ < 0.038 * (1562 * m) := mul_lt_mul_of_pos_right hk_hi (by linarith)
    nlinarith
  · nlinarith
  · nlinarith

/-! ## 第五部分：全构型全局空圆组装主定理与 `Lean10F` 桥接（绝不把全局空性当前提） -/

/-- 右臂全站点集合：非重复核心 `Core`、全体相似模板拷贝与极限端点 $E$。 -/
def rightArm (Core T0 : Set P) (E : P) (k : ℝ) : Set P :=
  Core ∪ (⋃ j : ℕ, simIter E k j '' T0) ∪ {E}

/-- 完整双臂自相似构型站点集：右臂及其虚轴镜像之并。 -/
def fullConfig (Core T0 : Set P) (E : P) (k : ℝ) : Set P :=
  rightArm Core T0 E k ∪ mirrorX '' rightArm Core T0 E k

/-- 开圆盘空性 + 精确圆周点刻画的组合谓词（由分片推导，不作为全局假设）。 -/
def CircleEmptyWithBoundary (O : P) (r : ℝ) (B S : Set P) : Prop :=
  (∀ z ∈ S, r ≤ dist O z) ∧ (∀ z ∈ S, dist O z = r → z ∈ B)

theorem circleEmptyWithBoundary_of_strict {O : P} {r : ℝ} {B S : Set P}
    (h : ∀ z ∈ S, r < dist O z) :
    CircleEmptyWithBoundary O r B S :=
  ⟨fun z hz => (h z hz).le, fun z hz heq => absurd heq (h z hz).ne'⟩

theorem circleEmptyWithBoundary_union {O : P} {r : ℝ} {B S₁ S₂ : Set P}
    (h1 : CircleEmptyWithBoundary O r B S₁)
    (h2 : CircleEmptyWithBoundary O r B S₂) :
    CircleEmptyWithBoundary O r B (S₁ ∪ S₂) :=
  ⟨fun z hz => hz.elim (h1.1 z) (h2.1 z),
   fun z hz heq => hz.elim (fun h => h1.2 z h heq) (fun h => h2.2 z h heq)⟩

theorem circleEmptyWithBoundary_mono_B {O : P} {r : ℝ} {B₁ B₂ S : Set P}
    (hsub : B₁ ⊆ B₂) (h : CircleEmptyWithBoundary O r B₁ S) :
    CircleEmptyWithBoundary O r B₂ S :=
  ⟨h.1, fun z hz heq => hsub (h.2 z hz heq)⟩

theorem circleEmptyWithBoundary_mirrorX {O : P} {r : ℝ} {B S : Set P}
    (h : CircleEmptyWithBoundary O r B S) :
    CircleEmptyWithBoundary (mirrorX O) r (mirrorX '' B) (mirrorX '' S) := by
  constructor
  · rintro _ ⟨z, hz, rfl⟩
    rw [mirrorX_dist]
    exact h.1 z hz
  · rintro _ ⟨z, hz, rfl⟩ heq
    rw [mirrorX_dist] at heq
    exact ⟨z, h.2 z hz heq, rfl⟩

/-- 主定理 A（中央换向圆 $C_{\mathrm{cent}} = B(0, 1)$ 全局空圆与精确圆周点刻画）。 -/
theorem global_empty_central
    {Core T0 B_cent : Set P} {E : P} {k m Rmax : ℝ}
    (hk0 : 0 < k) (hk1 : k < 1) (hm : 0 < m) (hR : 0 ≤ Rmax)
    (hT0_max : ∀ z ∈ T0, dist E z ≤ Rmax * m)
    (hgap_cent : Rmax * m * k < ‖E‖ - 1)
    (hCore : CircleEmptyWithBoundary 0 1 B_cent Core)
    (hT0 : ∀ z ∈ T0, 1 < dist (0 : P) z) :
    CircleEmptyWithBoundary 0 1 (B_cent ∪ mirrorX '' B_cent) (fullConfig Core T0 E k) := by
  have htail := central_tail_strict_outside hk0 hk1 hm hR hgap_cent
  have hright : CircleEmptyWithBoundary 0 1 B_cent (rightArm Core T0 E k) := by
    unfold rightArm
    refine circleEmptyWithBoundary_union (circleEmptyWithBoundary_union hCore ?_) ?_
    · refine circleEmptyWithBoundary_of_strict ?_
      intro z hz
      obtain ⟨j, ⟨w, hw, rfl⟩⟩ := Set.mem_iUnion.mp hz
      cases j with
      | zero => simpa [simIter_zero] using hT0 w hw
      | succ n => exact htail.2 (n + 1) (Nat.succ_pos n) w (hT0_max w hw)
    · refine circleEmptyWithBoundary_of_strict ?_
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact htail.1
  have hleft : CircleEmptyWithBoundary 0 1 (mirrorX '' B_cent) (mirrorX '' rightArm Core T0 E k) := by
    simpa [mirrorX_zero] using circleEmptyWithBoundary_mirrorX hright
  exact circleEmptyWithBoundary_union
    (circleEmptyWithBoundary_mono_B Set.subset_union_left hright)
    (circleEmptyWithBoundary_mono_B Set.subset_union_right hleft)

/-- 主定理 B（全体右臂换向圆 $C_{a_j}$ 与全体左臂镜像换向圆 $-\overline{C_{a_j}}$，$\forall j \in \mathbb{N}$）。 -/
theorem global_empty_all_switches
    {Core T0 B0 : Set P} {E O0 : P} {k m r0 Rmin Rmax Rcore : ℝ}
    (hk0 : 0 < k) (hk1 : k < 1) (hm : 0 < m) (hr0 : 0 < r0) (hRmax_nn : 0 ≤ Rmax)
    (hT0_min : ∀ z ∈ T0, Rmin * m ≤ dist E z)
    (hT0_max : ∀ z ∈ T0, dist E z ≤ Rmax * m)
    (hCore_min : ∀ z ∈ Core, Rcore * m ≤ dist E z)
    (hCore_x : ∀ z ∈ Core, 0 ≤ z 0)
    (hT0_x : ∀ z ∈ T0, 0 ≤ z 0)
    (hgap_in : Rmax * m * k ^ 2 < dist E O0 - r0)
    (hgap_out_T : (dist E O0 + r0) * k ^ 3 < Rmin * m)
    (hgap_out_C : (dist E O0 + r0) * k ^ 2 < Rcore * m)
    (hgap_hp : k * (dist E O0 + r0) < E 0)
    (hgap_mE : Rmax * m < dist O0 (mirrorX E) - r0)
    (hgap_rx : Rmax * m * k < E 0)
    (h0_Core : CircleEmptyWithBoundary O0 r0 B0 Core)
    (h0_MCore : ∀ z ∈ mirrorX '' Core, r0 < dist O0 z)
    (h0_T0 : CircleEmptyWithBoundary O0 r0 B0 T0)
    (h0_T1 : ∀ z ∈ T0, r0 < dist O0 (simIter E k 1 z))
    (h1_Core : CircleEmptyWithBoundary (simIter E k 1 O0) (k ^ 1 * r0) (simIter E k 1 '' B0) Core)
    (h1_T0 : CircleEmptyWithBoundary (simIter E k 1 O0) (k ^ 1 * r0) (simIter E k 1 '' B0) T0)
    (h2_T0 : CircleEmptyWithBoundary (simIter E k 2 O0) (k ^ 2 * r0) (simIter E k 2 '' B0) T0) :
    (∀ j : ℕ,
      CircleEmptyWithBoundary (simIter E k j O0) (k ^ j * r0) (simIter E k j '' B0)
        (fullConfig Core T0 E k)) ∧
    (∀ j : ℕ,
      CircleEmptyWithBoundary (mirrorX (simIter E k j O0)) (k ^ j * r0)
        (mirrorX '' (simIter E k j '' B0)) (fullConfig Core T0 E k)) := by
  have hinner := inner_tail_strict_outside hk0 hk1 hm hRmax_nn hgap_in
  have hmE_tail := mirror_template_tail_strict_outside_C0 hk0 hk1 hm hRmax_nn hgap_mE
  have hrx_tail := right_arm_tail_x_nonneg hk0 hk1 hm hRmax_nn hgap_rx
  have hright_x : ∀ z ∈ rightArm Core T0 E k, 0 ≤ z 0 := by
    intro z hz
    rcases hz with (hcore | hT) | hE
    · exact hCore_x z hcore
    · obtain ⟨j', ⟨w, hw, rfl⟩⟩ := Set.mem_iUnion.mp hT
      cases j' with
      | zero => simpa [simIter_zero] using hT0_x w hw
      | succ n => exact hrx_tail.2 (n + 1) (Nat.succ_pos n) w (hT0_max w hw)
    · rw [Set.mem_singleton_iff] at hE; subst hE; exact hrx_tail.1
  have hRightCircle : ∀ j : ℕ,
      CircleEmptyWithBoundary (simIter E k j O0) (k ^ j * r0) (simIter E k j '' B0)
        (fullConfig Core T0 E k) := by
    intro j
    have hCore_j : CircleEmptyWithBoundary (simIter E k j O0) (k ^ j * r0) (simIter E k j '' B0) Core := by
      match j with
      | 0 =>
        rw [simIter_zero, pow_zero, one_mul, simIter_zero_image]
        exact h0_Core
      | 1 => exact h1_Core
      | n + 2 =>
        exact circleEmptyWithBoundary_of_strict fun z hz =>
          outer_core_tail_strict_outside hk0 hk1 hr0 hgap_out_C (by omega) (hCore_min z hz)
    have hTemplates_j :
        CircleEmptyWithBoundary (simIter E k j O0) (k ^ j * r0) (simIter E k j '' B0)
          (⋃ j' : ℕ, simIter E k j' '' T0) := by
      constructor
      · intro z hz
        obtain ⟨j', ⟨w, hw, rfl⟩⟩ := Set.mem_iUnion.mp hz
        by_cases hbig : j + 2 ≤ j'
        · exact (hinner.2 j j' hbig w (hT0_max w hw)).le
        · by_cases hsmall : j' + 3 ≤ j
          · exact (outer_template_tail_strict_outside hk0 hk1 hr0 hgap_out_T hsmall (hT0_min w hw)).le
          · have hcases : j' = j + 1 ∨ j' = j ∨ j = j' + 1 ∨ j = j' + 2 := by omega
            rcases hcases with h1 | h0 | hm1 | hm2
            · subst h1
              have hlt : k ^ j * r0 < dist (simIter E k j O0) (simIter E k (j + 1) w) := by
                rw [simIter_pair_reduce_le hk0 (Nat.le_succ j)]
                simpa [Nat.add_sub_cancel_left] using h0_T1 w hw
              exact hlt.le
            · rw [h0]
              exact (simIter_le_outside_iff hk0 j).mpr (h0_T0.1 w hw)
            · subst hm1
              rw [simIter_pair_le_reduce_ge hk0 (Nat.le_succ j')]
              simpa [Nat.add_sub_cancel_left] using h1_T0.1 w hw
            · subst hm2
              rw [simIter_pair_le_reduce_ge hk0 (by omega : j' ≤ j' + 2)]
              simpa [Nat.add_sub_cancel_left] using h2_T0.1 w hw
      · intro z hz heq
        obtain ⟨j', ⟨w, hw, rfl⟩⟩ := Set.mem_iUnion.mp hz
        by_cases hbig : j + 2 ≤ j'
        · exact absurd heq (hinner.2 j j' hbig w (hT0_max w hw)).ne'
        · by_cases hsmall : j' + 3 ≤ j
          · exact absurd heq
              (outer_template_tail_strict_outside hk0 hk1 hr0 hgap_out_T hsmall (hT0_min w hw)).ne'
          · have hcases : j' = j + 1 ∨ j' = j ∨ j = j' + 1 ∨ j = j' + 2 := by omega
            rcases hcases with h1 | h0 | hm1 | hm2
            · subst h1
              have hlt : k ^ j * r0 < dist (simIter E k j O0) (simIter E k (j + 1) w) := by
                rw [simIter_pair_reduce_le hk0 (Nat.le_succ j)]
                simpa [Nat.add_sub_cancel_left] using h0_T1 w hw
              exact absurd heq hlt.ne'
            · rw [h0] at heq ⊢
              have hwB : w ∈ B0 := h0_T0.2 w hw ((simIter_on_circle_iff hk0 j).mp heq)
              exact ⟨w, hwB, rfl⟩
            · subst hm1
              rw [simIter_pair_eq_reduce_ge hk0 (Nat.le_succ j')] at heq
              have h1eq : dist (simIter E k 1 O0) w = k ^ 1 * r0 := by
                simpa [Nat.add_sub_cancel_left] using heq
              obtain ⟨b, hbB, hbw⟩ := h1_T0.2 w hw h1eq
              refine ⟨b, hbB, ?_⟩
              rw [simIter_add, hbw]
            · subst hm2
              rw [simIter_pair_eq_reduce_ge hk0 (by omega : j' ≤ j' + 2)] at heq
              have h2eq : dist (simIter E k 2 O0) w = k ^ 2 * r0 := by
                simpa [Nat.add_sub_cancel_left] using heq
              obtain ⟨b, hbB, hbw⟩ := h2_T0.2 w hw h2eq
              refine ⟨b, hbB, ?_⟩
              rw [simIter_add, hbw]
    have hE_j : CircleEmptyWithBoundary (simIter E k j O0) (k ^ j * r0) (simIter E k j '' B0) {E} := by
      refine circleEmptyWithBoundary_of_strict ?_
      intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz
      exact hinner.1 j
    have hLeft_j : CircleEmptyWithBoundary (simIter E k j O0) (k ^ j * r0) (simIter E k j '' B0)
        (mirrorX '' rightArm Core T0 E k) := by
      refine circleEmptyWithBoundary_of_strict ?_
      cases j with
      | zero =>
        simp only [simIter_zero, pow_zero, one_mul]
        rintro _ ⟨w, hw, rfl⟩
        rcases hw with (hc | hT) | hE
        · exact h0_MCore (mirrorX w) ⟨w, hc, rfl⟩
        · obtain ⟨j', ⟨u, hu, rfl⟩⟩ := Set.mem_iUnion.mp hT
          exact hmE_tail.2 j' u (hT0_max u hu)
        · rw [Set.mem_singleton_iff] at hE; subst hE; exact hmE_tail.1
      | succ n =>
        rintro _ ⟨w, hw, rfl⟩
        have hOx : k ^ (n + 1) * r0 < (simIter E k (n + 1) O0) 0 :=
          switch_circle_right_halfplane hk0 hk1 hr0 hgap_hp (Nat.succ_pos n)
        have hwx : (mirrorX w) 0 ≤ 0 := by
          rw [mirrorX_apply_zero]
          linarith [hright_x w hw]
        exact right_halfplane_strict_outside hOx hwx
    exact circleEmptyWithBoundary_union
      (circleEmptyWithBoundary_union (circleEmptyWithBoundary_union hCore_j hTemplates_j) hE_j)
      hLeft_j
  refine ⟨hRightCircle, fun j => ?_⟩
  have hfull_symm : mirrorX '' fullConfig Core T0 E k = fullConfig Core T0 E k := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rcases hw with hr | ⟨u, hu, rfl⟩
      · exact Or.inr ⟨w, hr, rfl⟩
      · rw [mirrorX_involutive]; exact Or.inl hu
    · intro hz
      refine ⟨mirrorX z, ?_, mirrorX_involutive z⟩
      rcases hz with hr | ⟨u, hu, rfl⟩
      · exact Or.inr ⟨z, hr, rfl⟩
      · rw [mirrorX_involutive]; exact Or.inl hu
  have hm_res := circleEmptyWithBoundary_mirrorX (hRightCircle j)
  rwa [hfull_symm] at hm_res

/-- 桥接定理：将推导得到的 `CircleEmptyWithBoundary` 自动放电为 `Lean10F.retriangulateArcSeq_spokes` 所需的 `hempty` 与 `hon`。 -/
theorem retriangulate_spokes_of_global_empty
    {T : ℕ → Mesh} {K B : Set P} (F : CircleChart) {l r apex : ℝ}
    (hlr : l < r) (rd : r < apex) (dl : apex < l + 2 * Real.pi)
    (hglobal : CircleEmptyWithBoundary F.center F.r B K)
    (hK : ∀ n, ∀ z ∈ (T n).sites, z ∈ K)
    (hsub : ∀ n, arcFinset F l r apex n ⊆ (T n).sites)
    (hB : ∀ n, ∀ z ∈ (T n).sites, z ∈ B → z ∈ arcFinset F l r apex n) :
    ∃ (hempty : ∀ n, ∀ z ∈ (T n).sites, F.r ≤ dist F.center z)
      (hon : ∀ n, ∀ z ∈ (T n).sites, dist F.center z = F.r → z ∈ arcFinset F l r apex n),
      Spokes (retriangulateArcSeq F hlr rd dl hempty hsub hon) F l r apex := by
  have hempty : ∀ n, ∀ z ∈ (T n).sites, F.r ≤ dist F.center z :=
    fun n z hz => hglobal.1 z (hK n z hz)
  have hon : ∀ n, ∀ z ∈ (T n).sites, dist F.center z = F.r → z ∈ arcFinset F l r apex n :=
    fun n z hz heq => hB n z hz (hglobal.2 z (hK n z hz) heq)
  exact ⟨hempty, hon, retriangulateArcSeq_spokes F hlr rd dl hempty hsub hon⟩

#print axioms mirrorX_dist
#print axioms simIter_dist
#print axioms simIter_pair_reduce_le
#print axioms simIter_pair_reduce_ge
#print axioms geoRay_pt_strict_outside_of_base_ge_inner_pos
#print axioms geoRay_limitSet_of_base_on_circle_outward
#print axioms geoRay_limitSet_strict_outside_of_base_gt_inner_nonneg
#print axioms geoRay_limitSet_strict_outside_of_disc_pos
#print axioms geoRay_limitSet_strict_outside_of_monotone_end
#print axioms inward_boundary_ray_violates_empty
#print axioms hasDerivAt_dist_sq
#print axioms curve_strict_outside_from_left_deriv
#print axioms curve_strict_outside_from_right_deriv
#print axioms curve_global_outside_split_left
#print axioms curve_global_outside_split_right
#print axioms inner_tail_strict_outside
#print axioms outer_template_tail_strict_outside
#print axioms outer_core_tail_strict_outside
#print axioms central_tail_strict_outside
#print axioms right_halfplane_strict_outside
#print axioms switch_circle_right_halfplane
#print axioms mirror_template_tail_strict_outside_C0
#print axioms right_arm_tail_x_nonneg
#print axioms concrete_param_tail_ineqs
#print axioms global_empty_central
#print axioms global_empty_all_switches
#print axioms retriangulate_spokes_of_global_empty

end
end DT
