import Lean17K
import Clean

/-!
# Lean18O: 从穿越三角形序列构造 `DT.Ladder.Measured` 有序圆链

独立命名空间 `DT.Lean18O`，基于 `DT.Lean17K`（上游只读）与 `DT.Ladder`（`Lean05/Lean/Clean.lean`）。
主要结果：
1. **保向等距轴化 `toAxis`**：将任意查询端点 `x ≠ y` 刚体变换到水平轴 `xy 0 0 = pole 0` 与
   `xy (dist x y) 0 = pole (dist x y)`，严格保持距离、定向（`turn`）与投影顺序，
   并将穿越边 `(a, b)` 映射为严格 `SplitGate` `gateOf x y a b`（`toll = dist a b`，
   轴截横坐标精确等于 `crossParam x y a b * dist x y`）。
2. **圆周角坐标反解与单调序**：对于任何跨轴圆（`|cy| < r`），定义半角 `diskHalf cy r`
   与轨角 `arcAngle cx cy r i p`，证明 `xyArc` 精确还原、左右轴截角值以及由 `0 < turn a b w`
   与 `DT.order_turn` 导出的上下轨严格角递增引理 `arcAngle_lt_of_turn_lower` /
   `arcAngle_lt_of_turn_upper`。
3. **真实三角形空圆见证 `TriDisk`**：每个 `DiskData` 均显式绑定到真实 `OrderedTri T`
   的网格顶点、真实网格边、真实空圆心与空圆半径，并证得 `0 < d.r ∧ 0 < d.a ∧ d.a < π`。
4. **有序 `Measured` 圆链与精确长度**：从 `IsCrossChain` 与 `fullTriSeq` 构造
   `Measured ss cs (pole 0) (pole (dist x y))`，证得：
   - `cs = (fullTriSeq s ts).map (fun t => (toAxis x y t.c) 0)` 且 `cs.Pairwise (· ≤ ·)`；
   - `ss.length = 1 + (crossedCutsPairs T x y).card ≤ 1 + T.sites.card * T.sites.card`；
   - 每个圆心横坐标严格落在 `(0, dist x y)`；
   - 相邻空圆心互异时严格递增 `cs.Pairwise (· < ·)`；
   - 直接衔接 `DT.Ladder.get_tape` 得到 `Tape false` 与 `Weak ys`。
5. **真实图路径上界与 `DT.Ladder.classify_violation` 衔接**：
   证明 `∃ w, Route T x y w ∧ w ≤ price ss`，从而由 `¬ Short T U x y` 直接推出
   `U * (dist x y - 0) < price ss`，并给出 `measured_chain_of_not_universal` 与
   `classify_violation_of_not_universal`！

剩余前提说明：
- 仅依赖网格有效性 `T : Mesh`、`hx, hy ∈ T.sites`、`Clear T.sites x y`（排除线段 `x–y`
  开区间上的共线中间站点，见 `Lean17K` C1）、`¬ T.edge x y` 与 `Crossed T x y`；
- **不需要四点不共圆等额外一般位置假设**（共圆块允许相邻空圆心重合，对应 `cs.Pairwise (· ≤ ·)`）；
  严格递增 `cs.Pairwise (· < ·)` 作为显式附加强化前提 `∀ k, k + 1 < seq.length → seq[k].c ≠ seq[k + 1].c`
  的推论单独给出；
- 对 `¬ Clear T.sites x y` 的共线中间点递归拆分查询段尚未在本模块实现。

零 `sorry` / `admit` / `native_decide` / 自定义公理。
-/

open scoped RealInnerProductSpace Classical
open Real DT DT.Ladder DT.Lean16K DT.Lean17K

namespace DT
namespace Lean18O
noncomputable section

/-! ## Section 1: 保向等距轴化 `toAxis` 与穿越门 `gateOf` -/

/-- 查询方向单位向量 `e₁ = (dist x y)⁻¹ • (y - x)`。 -/
def axisE1 (x y : P) : P := (dist x y)⁻¹ • (y - x)

/-- 与查询方向正交且成右手系的单位向量 `e₂ = perp e₁`。 -/
def axisE2 (x y : P) : P := Lean13B.perp (axisE1 x y)

/-- 保向等距轴化：把 `x` 送到 `(0, 0)`，把 `y` 送到 `(dist x y, 0)`。 -/
def toAxis (x y p : P) : P :=
  xy ⟪p - x, axisE1 x y⟫ ⟪p - x, axisE2 x y⟫

theorem axisE1_norm_sq {x y : P} (hne : x ≠ y) : ‖axisE1 x y‖ ^ 2 = 1 := by
  have hd : 0 < dist x y := dist_pos.mpr hne
  have hnorm : ‖y - x‖ = dist x y := by rw [← dist_eq_norm, dist_comm]
  rw [axisE1, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), hnorm,
      inv_mul_cancel₀ hd.ne', one_pow]

theorem axisE1_coord_sq {x y : P} (hne : x ≠ y) :
    (axisE1 x y) 0 ^ 2 + (axisE1 x y) 1 ^ 2 = 1 := by
  rw [← Lean13B.norm_sq_eq]
  exact axisE1_norm_sq hne

theorem toAxis_coord0 (x y p : P) :
    (toAxis x y p) 0 = ⟪p - x, y - x⟫ / dist x y := by
  simp only [toAxis, xy0, axisE1, real_inner_smul_right, div_eq_inv_mul]

theorem toAxis_coord1 (x y p : P) :
    (toAxis x y p) 1 = turn x y p / dist x y := by
  have hperp : axisE2 x y = (dist x y)⁻¹ • Lean13B.perp (y - x) := by
    apply PiLp.ext; intro i
    fin_cases i
    · simp [axisE2, axisE1, Lean13B.perp, PiLp.smul_apply, smul_eq_mul]; ring
    · simp [axisE2, axisE1, Lean13B.perp, PiLp.smul_apply, smul_eq_mul]
  simp only [toAxis, xy1, hperp, real_inner_smul_right, div_eq_inv_mul]
  rw [real_inner_comm, Lean15J.inner_perp_sub_eq_turn]

theorem toAxis_x (x y : P) : toAxis x y x = xy 0 0 := by
  apply PiLp.ext; intro i
  fin_cases i <;> simp [toAxis, xy, sub_self, inner_zero_left]

theorem toAxis_y {x y : P} (hne : x ≠ y) : toAxis x y y = xy (dist x y) 0 := by
  have hd : 0 < dist x y := dist_pos.mpr hne
  apply PiLp.ext; intro i
  fin_cases i
  · change (toAxis x y y) 0 = (xy (dist x y) 0) 0
    rw [xy0, toAxis_coord0, real_inner_self_eq_norm_sq]
    have hnorm : ‖y - x‖ = dist x y := by rw [← dist_eq_norm, dist_comm]
    rw [hnorm]; field_simp [hd.ne']
  · change (toAxis x y y) 1 = (xy (dist x y) 0) 1
    rw [xy1, toAxis_coord1]
    have ht : turn x y y = 0 := by unfold turn; ring
    rw [ht, zero_div]

theorem toAxis_sub_coord (x y p q : P) :
    (toAxis x y p) 0 - (toAxis x y q) 0 = ⟪p - q, axisE1 x y⟫ ∧
    (toAxis x y p) 1 - (toAxis x y q) 1 = ⟪p - q, axisE2 x y⟫ := by
  have hs : p - q = (p - x) - (q - x) := by abel
  constructor <;> simp only [toAxis, xy0, xy1, hs, inner_sub_left]

theorem toAxis_dist_sq_eq {x y : P} (hne : x ≠ y) (p q : P) :
    dist (toAxis x y p) (toAxis x y q) ^ 2 = dist p q ^ 2 := by
  have he := axisE1_coord_sq hne
  obtain ⟨h0, h1⟩ := toAxis_sub_coord x y p q
  rw [Lean13B.dist_sq_eq, Lean13B.dist_sq_eq, h0, h1, Lean13B.inner_eq, Lean13B.inner_eq]
  simp only [axisE2, Lean13B.perp_zero, Lean13B.perp_one, PiLp.sub_apply]
  nlinarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1)]

theorem toAxis_dist_eq {x y : P} (hne : x ≠ y) (p q : P) :
    dist (toAxis x y p) (toAxis x y q) = dist p q := by
  have h := toAxis_dist_sq_eq hne p q
  nlinarith [dist_nonneg (x := toAxis x y p) (y := toAxis x y q), dist_nonneg (x := p) (y := q)]

theorem toAxis_turn_eq {x y : P} (hne : x ≠ y) (a b c : P) :
    turn (toAxis x y a) (toAxis x y b) (toAxis x y c) = turn a b c := by
  have he := axisE1_coord_sq hne
  obtain ⟨hba0, hba1⟩ := toAxis_sub_coord x y b a
  obtain ⟨hca0, hca1⟩ := toAxis_sub_coord x y c a
  unfold turn
  rw [hba0, hba1, hca0, hca1, Lean13B.inner_eq, Lean13B.inner_eq,
      Lean13B.inner_eq, Lean13B.inner_eq]
  simp only [axisE2, Lean13B.perp_zero, Lean13B.perp_one, PiLp.sub_apply]
  linear_combination ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) * he

theorem toAxis_along {x y : P} (hne : x ≠ y) (s : ℝ) :
    toAxis x y (along x y s) = xy (s * dist x y) 0 := by
  have hd : 0 < dist x y := dist_pos.mpr hne
  have hdiff : along x y s - x = s • (y - x) := by unfold along; module
  apply PiLp.ext; intro i
  fin_cases i
  · change (toAxis x y (along x y s)) 0 = (xy (s * dist x y) 0) 0
    rw [xy0, toAxis_coord0, hdiff, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hnorm : ‖y - x‖ = dist x y := by rw [← dist_eq_norm, dist_comm]
    rw [hnorm]; field_simp [hd.ne']
  · change (toAxis x y (along x y s)) 1 = (xy (s * dist x y) 0) 1
    rw [xy1, toAxis_coord1]
    have ht : turn x y (along x y s) = 0 := by
      rw [turn_linear]; unfold turn; ring
    rw [ht, zero_div]

/-- 穿越有向边 `(a, b)` 在轴化坐标系下的门站点：`true ↦ a`（上方），`false ↦ b`（下方）。 -/
def gateOf (x y a b : P) : Sites :=
  fun i => if i then toAxis x y a else toAxis x y b

theorem gateOf_split {x y a b : P} (hne : x ≠ y) (hcuts : Cuts x y a b) :
    SplitGate (gateOf x y a b) := by
  have hd : 0 < dist x y := dist_pos.mpr hne
  refine ⟨?_, ?_⟩
  · simp only [gateOf, ite_true, toAxis_coord1]
    exact div_pos hcuts.1 hd
  · simp only [gateOf, Bool.false_eq_true, ite_false, toAxis_coord1]
    exact div_neg_of_neg_of_pos hcuts.2.1 hd

theorem toll_gateOf {x y : P} (hne : x ≠ y) (a b : P) :
    toll (gateOf x y a b) = dist a b := by
  simp only [toll, gateOf, ite_true, Bool.false_eq_true, ite_false]
  exact toAxis_dist_eq hne a b

theorem atX_gateOf_eq_crossParam {x y a b : P} (hne : x ≠ y) (hcuts : Cuts x y a b) :
    atX (gateOf x y a b) = crossParam x y a b * dist x y := by
  obtain ⟨_, _, hinside⟩ := cuts_inter_at_crossParam hcuts
  obtain ⟨u, hu0, hu1, hueq⟩ := param hinside
  have hlin : toAxis x y (along x y (crossParam x y a b)) =
      along (gateOf x y a b true) (gateOf x y a b false) u := by
    have hsub : along a b u - x = (1 - u) • (a - x) + u • (b - x) := by
      unfold along; module
    rw [hueq]
    apply PiLp.ext; intro i
    fin_cases i
    · change (toAxis x y (along a b u)) 0 =
          (along (gateOf x y a b true) (gateOf x y a b false) u) 0
      simp only [toAxis, gateOf, ite_true, Bool.false_eq_true, ite_false, along,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, xy0]
      change ⟪along a b u - x, axisE1 x y⟫ = _
      rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    · change (toAxis x y (along a b u)) 1 =
          (along (gateOf x y a b true) (gateOf x y a b false) u) 1
      simp only [toAxis, gateOf, ite_true, Bool.false_eq_true, ite_false, along,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, xy1]
      change ⟪along a b u - x, axisE2 x y⟫ = _
      rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rw [toAxis_along hne] at hlin
  have hsplit := gateOf_split hne hcuts
  have hy0 : (1 - u) * (gateOf x y a b true) 1 + u * (gateOf x y a b false) 1 = 0 := by
    have := congrArg (fun p : P => p 1) hlin
    simp only [xy1, along, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
    linarith
  have hx_eq : (1 - u) * (gateOf x y a b true) 0 + u * (gateOf x y a b false) 0 =
      crossParam x y a b * dist x y := by
    have := congrArg (fun p : P => p 0) hlin
    simp only [xy0, along, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
    linarith
  have hden : (gateOf x y a b true) 1 - (gateOf x y a b false) 1 ≠ 0 := by
    linarith [hsplit.1, hsplit.2]
  have hu_eq : u = (gateOf x y a b true) 1 / ((gateOf x y a b true) 1 - (gateOf x y a b false) 1) := by
    field_simp [hden]
    linarith
  have hnum : (gateOf x y a b true) 1 * (gateOf x y a b false) 0 -
      (gateOf x y a b false) 1 * (gateOf x y a b true) 0 =
      crossParam x y a b * dist x y * ((gateOf x y a b true) 1 - (gateOf x y a b false) 1) := by
    rw [hu_eq] at hx_eq
    field_simp [hden] at hx_eq
    linarith
  unfold atX
  field_simp [hden]
  linarith

/-! ## Section 2: 跨轴圆的半角、轨角反解与 `order_turn` 顺序引理 -/

/-- 严格跨轴圆（`|cy| < r`）对应的 `xyArc` 半角 `α = arccos (-cy / r) ∈ (0, π)`。 -/
def diskHalf (cy r : ℝ) : ℝ := Real.arccos (-cy / r)

/-- 圆上一点 `p` 在 `i` 轨（`true` 上弧 / `false` 下弧）上的参数角。 -/
def arcAngle (cx cy r : ℝ) (i : Bool) (p : P) : ℝ :=
  Real.arccos (((if i then (1 : ℝ) else -1) * (p 1 - cy)) / r) * (if cx ≤ p 0 then 1 else -1)

theorem abs_cy_lt_r_of_split {cx cy r : ℝ} {a b : P}
    (ha : dist a (xy cx cy) = r) (hb : dist b (xy cx cy) = r)
    (ha1 : 0 < a 1) (hb1 : b 1 < 0) : 0 < r ∧ |cy| < r := by
  have hr_nn : 0 ≤ r := ha ▸ dist_nonneg
  have hda : (a 0 - cx) ^ 2 + (a 1 - cy) ^ 2 = r ^ 2 := by
    have := congrArg (fun z : ℝ => z ^ 2) ha
    simpa [Lean13B.dist_sq_eq] using this
  have hdb : (b 0 - cx) ^ 2 + (b 1 - cy) ^ 2 = r ^ 2 := by
    have := congrArg (fun z : ℝ => z ^ 2) hb
    simpa [Lean13B.dist_sq_eq] using this
  have h1 : |a 1 - cy| ≤ r := by
    have : (a 1 - cy) ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (a 0 - cx)]
    exact (sq_le_sq₀ (abs_nonneg _) hr_nn).mp (by rwa [sq_abs])
  have h2 : |b 1 - cy| ≤ r := by
    have : (b 1 - cy) ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (b 0 - cx)]
    exact (sq_le_sq₀ (abs_nonneg _) hr_nn).mp (by rwa [sq_abs])
  have ha_le : a 1 - cy ≤ r := (abs_le.mp h1).2
  have hb_ge : -r ≤ b 1 - cy := (abs_le.mp h2).1
  refine ⟨by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

theorem diskHalf_pos {cy r : ℝ} (hr : 0 < r) (hcross : |cy| < r) :
    0 < diskHalf cy r := by
  unfold diskHalf
  apply Real.arccos_pos.mpr
  rw [div_lt_one hr]; linarith [(abs_lt.mp hcross).1]

theorem diskHalf_lt_pi {cy r : ℝ} (hr : 0 < r) (hcross : |cy| < r) :
    diskHalf cy r < π := by
  unfold diskHalf
  apply Real.arccos_lt_pi.mpr
  rw [lt_div_iff₀ hr]; linarith [(abs_lt.mp hcross).2]

theorem neg_r_cos_diskHalf {cy r : ℝ} (hr : 0 < r) (hcross : |cy| < r) :
    -r * cos (diskHalf cy r) = cy := by
  unfold diskHalf
  have hb : -1 ≤ -cy / r ∧ -cy / r ≤ 1 :=
    ⟨by rw [le_div_iff₀ hr]; linarith [(abs_lt.mp hcross).2],
     by rw [div_le_one hr]; linarith [(abs_lt.mp hcross).1]⟩
  rw [Real.cos_arccos hb.1 hb.2]; field_simp [hr.ne']

theorem r_sin_diskHalf_pos {cy r : ℝ} (hr : 0 < r) (hcross : |cy| < r) :
    0 < r * sin (diskHalf cy r) :=
  mul_pos hr (sin_pos_of_pos_of_lt_pi (diskHalf_pos hr hcross) (diskHalf_lt_pi hr hcross))

private theorem circle_coord_bounds {cx cy r : ℝ} {p : P} (hr : 0 < r)
    (hon : dist p (xy cx cy) = r) (i : Bool) :
    -1 ≤ ((if i then (1 : ℝ) else -1) * (p 1 - cy)) / r ∧
    ((if i then (1 : ℝ) else -1) * (p 1 - cy)) / r ≤ 1 := by
  have hsq : (p 0 - cx) ^ 2 + (p 1 - cy) ^ 2 = r ^ 2 := by
    have := congrArg (fun z : ℝ => z ^ 2) hon
    simpa [Lean13B.dist_sq_eq] using this
  have hle : (p 1 - cy) ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (p 0 - cx)]
  have habs : |p 1 - cy| ≤ r := (sq_le_sq₀ (abs_nonneg _) hr.le).mp (by rwa [sq_abs])
  have hp := abs_le.mp habs
  cases i <;> simp only [ite_true, Bool.false_eq_true, ite_false, one_mul, neg_one_mul]
  · exact ⟨by rw [le_div_iff₀ hr]; linarith, by rw [div_le_one hr]; linarith⟩
  · exact ⟨by rw [le_div_iff₀ hr]; linarith, by rw [div_le_one hr]; linarith⟩

theorem xyArc_arcAngle {cx cy r : ℝ} {p : P} (hr : 0 < r) (hcross : |cy| < r)
    (hon : dist p (xy cx cy) = r) (i : Bool) :
    xyArc cx r (diskHalf cy r) i (arcAngle cx cy r i p) = p := by
  have hb := circle_coord_bounds hr hon i
  have hsq : (p 0 - cx) ^ 2 + (p 1 - cy) ^ 2 = r ^ 2 := by
    have := congrArg (fun z : ℝ => z ^ 2) hon
    simpa [Lean13B.dist_sq_eq] using this
  have hcos_a : -r * cos (diskHalf cy r) = cy := neg_r_cos_diskHalf hr hcross
  set s : ℝ := if i then 1 else -1
  have hs_sq : s ^ 2 = 1 := by simp only [s]; cases i <;> norm_num
  have hcos_u : cos (arcAngle cx cy r i p) = (s * (p 1 - cy)) / r := by
    change cos (Real.arccos (s * (p 1 - cy) / r) * (if cx ≤ p 0 then 1 else -1)) = _
    split_ifs
    · rw [mul_one, Real.cos_arccos hb.1 hb.2]
    · rw [mul_neg_one, cos_neg, Real.cos_arccos hb.1 hb.2]
  have hsin_u : sin (arcAngle cx cy r i p) = (p 0 - cx) / r := by
    have hdiff : 1 - (s * (p 1 - cy) / r) ^ 2 = ((p 0 - cx) / r) ^ 2 := by
      field_simp [hr.ne']
      nlinarith [hs_sq]
    have hsr : Real.sqrt (1 - (s * (p 1 - cy) / r) ^ 2) = |p 0 - cx| / r := by
      rw [hdiff, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hr]
    change sin (Real.arccos (s * (p 1 - cy) / r) * (if cx ≤ p 0 then 1 else -1)) = _
    split_ifs with h
    · rw [mul_one, Real.sin_arccos, hsr, abs_of_nonneg (by linarith)]
    · rw [mul_neg_one, sin_neg, Real.sin_arccos, hsr, abs_of_neg (by linarith)]; ring
  apply PiLp.ext; intro k
  fin_cases k
  · change (xyArc cx r (diskHalf cy r) i (arcAngle cx cy r i p)) 0 = p 0
    simp only [xyArc, xy0, hsin_u]; field_simp [hr.ne']; ring
  · change (xyArc cx r (diskHalf cy r) i (arcAngle cx cy r i p)) 1 = p 1
    simp only [xyArc, xy1, hcos_u]
    cases i <;> simp only [s, radian, ite_true, Bool.false_eq_true, ite_false, cos_pi_sub]
    · field_simp [hr.ne']; linarith
    · field_simp [hr.ne']; linarith

theorem arcAngle_bounds_strict {cx cy r : ℝ} {p : P} (hr : 0 < r) (hcross : |cy| < r)
    (hon : dist p (xy cx cy) = r) (i : Bool)
    (hside : if i then 0 < p 1 else p 1 < 0) :
    -radian (diskHalf cy r) i < arcAngle cx cy r i p ∧
    arcAngle cx cy r i p < radian (diskHalf cy r) i := by
  have ha0 : 0 < diskHalf cy r := diskHalf_pos hr hcross
  have ha1 : diskHalf cy r < π := diskHalf_lt_pi hr hcross
  have hcos_a : -r * cos (diskHalf cy r) = cy := neg_r_cos_diskHalf hr hcross
  have hb := circle_coord_bounds hr hon i
  set s : ℝ := if i then 1 else -1
  have hcos_rad : cos (radian (diskHalf cy r) i) = s * (-cy) / r := by
    cases i <;> simp only [s, radian, ite_true, Bool.false_eq_true, ite_false, cos_pi_sub]
    · field_simp [hr.ne']; linarith
    · field_simp [hr.ne']; linarith
  have hcos_lt : cos (radian (diskHalf cy r) i) <
      cos (Real.arccos (s * (p 1 - cy) / r)) := by
    rw [Real.cos_arccos hb.1 hb.2, hcos_rad]
    cases i <;> simp only [s, ite_true, Bool.false_eq_true, ite_false] at hside ⊢
    · exact div_lt_div_of_pos_right (by linarith) hr
    · exact div_lt_div_of_pos_right (by linarith) hr
  have hrad_mem : radian (diskHalf cy r) i ∈ Set.Icc 0 π := by
    cases i <;> simp only [radian, ite_true, Bool.false_eq_true, ite_false] <;>
      exact ⟨by linarith, by linarith⟩
  have harc_mem : Real.arccos (s * (p 1 - cy) / r) ∈ Set.Icc 0 π :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hlt : Real.arccos (s * (p 1 - cy) / r) < radian (diskHalf cy r) i := by
    by_contra hge; push Not at hge
    exact hcos_lt.not_ge (strictAntiOn_cos.antitoneOn hrad_mem harc_mem hge)
  have hnn : 0 ≤ Real.arccos (s * (p 1 - cy) / r) := Real.arccos_nonneg _
  change -radian (diskHalf cy r) i <
      Real.arccos (s * (p 1 - cy) / r) * (if cx ≤ p 0 then 1 else -1) ∧
    Real.arccos (s * (p 1 - cy) / r) * (if cx ≤ p 0 then 1 else -1) <
      radian (diskHalf cy r) i
  split_ifs <;> constructor <;> linarith

theorem arcAngle_left_axis {cx cy r : ℝ} {p : P} (hr : 0 < r) (hcross : |cy| < r)
    (hy0 : p 1 = 0) (hx_lt : p 0 < cx) (i : Bool) :
    arcAngle cx cy r i p = -radian (diskHalf cy r) i := by
  have ha0 : 0 < diskHalf cy r := diskHalf_pos hr hcross
  have ha1 : diskHalf cy r < π := diskHalf_lt_pi hr hcross
  have hcos_a : -r * cos (diskHalf cy r) = cy := neg_r_cos_diskHalf hr hcross
  have hrad_mem : radian (diskHalf cy r) i ∈ Set.Icc 0 π := by
    cases i <;> simp only [radian, ite_true, Bool.false_eq_true, ite_false] <;>
      exact ⟨by linarith, by linarith⟩
  have harg : ((if i then (1 : ℝ) else -1) * (p 1 - cy)) / r =
      cos (radian (diskHalf cy r) i) := by
    cases i <;> simp only [radian, ite_true, Bool.false_eq_true, ite_false, cos_pi_sub, hy0]
    · field_simp [hr.ne']; linarith
    · field_simp [hr.ne']; linarith
  unfold arcAngle
  rw [ite_eq_right (not_le.mpr hx_lt), harg, Real.arccos_cos hrad_mem.1 hrad_mem.2]
  ring

theorem arcAngle_right_axis {cx cy r : ℝ} {p : P} (hr : 0 < r) (hcross : |cy| < r)
    (hy0 : p 1 = 0) (hx_gt : cx < p 0) (i : Bool) :
    arcAngle cx cy r i p = radian (diskHalf cy r) i := by
  have ha0 : 0 < diskHalf cy r := diskHalf_pos hr hcross
  have ha1 : diskHalf cy r < π := diskHalf_lt_pi hr hcross
  have hcos_a : -r * cos (diskHalf cy r) = cy := neg_r_cos_diskHalf hr hcross
  have hrad_mem : radian (diskHalf cy r) i ∈ Set.Icc 0 π := by
    cases i <;> simp only [radian, ite_true, Bool.false_eq_true, ite_false] <;>
      exact ⟨by linarith, by linarith⟩
  have harg : ((if i then (1 : ℝ) else -1) * (p 1 - cy)) / r =
      cos (radian (diskHalf cy r) i) := by
    cases i <;> simp only [radian, ite_true, Bool.false_eq_true, ite_false, cos_pi_sub, hy0]
    · field_simp [hr.ne']; linarith
    · field_simp [hr.ne']; linarith
  unfold arcAngle
  rw [ite_eq_left hx_gt.le, harg, Real.arccos_cos hrad_mem.1 hrad_mem.2]
  ring

/-- 标准圆周参数图 `θ ↦ (cx + r cos θ, cy + r sin θ)`，用于调用 `DT.order_turn`。 -/
def stdChart (cx cy r : ℝ) (hr : 0 < r) : CircleChart where
  atAngle θ := xy (cx + r * cos θ) (cy + r * sin θ)
  center := xy cx cy
  r := r
  pos := hr
  x _ := rfl
  y _ := rfl

private theorem xyArc_true_eq_stdChart {cx cy r t : ℝ} (hr : 0 < r) (hcross : |cy| < r) :
    xyArc cx r (diskHalf cy r) true t = (stdChart cx cy r hr).atAngle (π / 2 - t) := by
  have hcos_a := neg_r_cos_diskHalf hr hcross
  apply PiLp.ext; intro k
  fin_cases k
  · change (xyArc cx r (diskHalf cy r) true t) 0 =
        ((stdChart cx cy r hr).atAngle (π / 2 - t)) 0
    simp only [xyArc, stdChart, xy0, cos_pi_div_two_sub]
  · change (xyArc cx r (diskHalf cy r) true t) 1 =
        ((stdChart cx cy r hr).atAngle (π / 2 - t)) 1
    simp only [xyArc, stdChart, xy1, radian, ite_true, one_mul, sin_pi_div_two_sub]
    linarith

private theorem xyArc_false_eq_stdChart {cx cy r t : ℝ} (hr : 0 < r) (hcross : |cy| < r) :
    xyArc cx r (diskHalf cy r) false t = (stdChart cx cy r hr).atAngle (t - π / 2) := by
  have hcos_a := neg_r_cos_diskHalf hr hcross
  apply PiLp.ext; intro k
  fin_cases k
  · change (xyArc cx r (diskHalf cy r) false t) 0 =
        ((stdChart cx cy r hr).atAngle (t - π / 2)) 0
    simp only [xyArc, stdChart, xy0]
    rw [show t - π / 2 = -(π / 2 - t) by ring, cos_neg, cos_pi_div_two_sub]
  · change (xyArc cx r (diskHalf cy r) false t) 1 =
        ((stdChart cx cy r hr).atAngle (t - π / 2)) 1
    simp only [xyArc, stdChart, xy1, radian, Bool.false_eq_true, ite_false, cos_pi_sub]
    rw [show t - π / 2 = -(π / 2 - t) by ring, sin_neg, sin_pi_div_two_sub]
    linarith

/-- 下轨严格递增序：若圆上 `a` 在上半平面，`b, w` 在下半平面且 `0 < turn a b w`，
则下轨参数严格满足 `arcAngle cx cy r false b < arcAngle cx cy r false w`。 -/
theorem arcAngle_lt_of_turn_lower {cx cy r : ℝ} {a b w : P}
    (hr : 0 < r) (hcross : |cy| < r)
    (ha_on : dist a (xy cx cy) = r) (hb_on : dist b (xy cx cy) = r)
    (hw_on : dist w (xy cx cy) = r)
    (ha1 : 0 < a 1) (hb1 : b 1 < 0) (hw1 : w 1 < 0)
    (ht : 0 < turn a b w) :
    arcAngle cx cy r false b < arcAngle cx cy r false w := by
  set α := diskHalf cy r
  set sa := arcAngle cx cy r true a
  set tb := arcAngle cx cy r false b
  set tw := arcAngle cx cy r false w
  obtain ⟨hsa_lo, hsa_hi⟩ := arcAngle_bounds_strict hr hcross ha_on true ha1
  obtain ⟨htb_lo, htb_hi⟩ := arcAngle_bounds_strict hr hcross hb_on false hb1
  obtain ⟨htw_lo, htw_hi⟩ := arcAngle_bounds_strict hr hcross hw_on false hw1
  simp only [radian, ite_true, Bool.false_eq_true, ite_false] at hsa_lo hsa_hi htb_lo htb_hi htw_lo htw_hi
  let F := stdChart cx cy r hr
  have hFa : a = F.atAngle (π / 2 - sa) := by
    rw [← xyArc_true_eq_stdChart hr hcross]; exact (xyArc_arcAngle hr hcross ha_on true).symm
  have hFb : b = F.atAngle (tb - π / 2) := by
    rw [← xyArc_false_eq_stdChart hr hcross]; exact (xyArc_arcAngle hr hcross hb_on false).symm
  have hFw : w = F.atAngle (tw - π / 2) := by
    rw [← xyArc_false_eq_stdChart hr hcross]; exact (xyArc_arcAngle hr hcross hw_on false).symm
  by_contra hge; push Not at hge
  rcases eq_or_lt_of_le hge with heq | hlt
  · have hwb : w = b := by rw [hFw, hFb, heq]
    rw [hwb] at ht; unfold turn at ht; linarith
  · have hturn_neg : 0 < turn w b a := by
      rw [hFw, hFb, hFa]
      exact order_turn F (by linarith) (by linarith) (by linarith)
    have hsw : turn w b a = -turn a b w := by unfold turn; ring
    linarith

/-- 上轨严格递增序：若圆上 `b` 在下半平面，`a, w` 在上半平面且 `0 < turn a b w`，
则上轨参数严格满足 `arcAngle cx cy r true a < arcAngle cx cy r true w`。 -/
theorem arcAngle_lt_of_turn_upper {cx cy r : ℝ} {a b w : P}
    (hr : 0 < r) (hcross : |cy| < r)
    (ha_on : dist a (xy cx cy) = r) (hb_on : dist b (xy cx cy) = r)
    (hw_on : dist w (xy cx cy) = r)
    (ha1 : 0 < a 1) (hb1 : b 1 < 0) (hw1 : 0 < w 1)
    (ht : 0 < turn a b w) :
    arcAngle cx cy r true a < arcAngle cx cy r true w := by
  set α := diskHalf cy r
  set sa := arcAngle cx cy r true a
  set sw := arcAngle cx cy r true w
  set tb := arcAngle cx cy r false b
  obtain ⟨hsa_lo, hsa_hi⟩ := arcAngle_bounds_strict hr hcross ha_on true ha1
  obtain ⟨hsw_lo, hsw_hi⟩ := arcAngle_bounds_strict hr hcross hw_on true hw1
  obtain ⟨htb_lo, htb_hi⟩ := arcAngle_bounds_strict hr hcross hb_on false hb1
  simp only [radian, ite_true, Bool.false_eq_true, ite_false] at hsa_lo hsa_hi hsw_lo hsw_hi htb_lo htb_hi
  let F := stdChart cx cy r hr
  have hFa : a = F.atAngle (π / 2 - sa) := by
    rw [← xyArc_true_eq_stdChart hr hcross]; exact (xyArc_arcAngle hr hcross ha_on true).symm
  have hFw : w = F.atAngle (π / 2 - sw) := by
    rw [← xyArc_true_eq_stdChart hr hcross]; exact (xyArc_arcAngle hr hcross hw_on true).symm
  have hFb : b = F.atAngle (tb - π / 2) := by
    rw [← xyArc_false_eq_stdChart hr hcross]; exact (xyArc_arcAngle hr hcross hb_on false).symm
  by_contra hge; push Not at hge
  rcases eq_or_lt_of_le hge with heq | hlt
  · have hwa : w = a := by rw [hFw, hFa, heq]
    rw [hwa] at ht; unfold turn at ht; linarith
  · have hturn_neg : 0 < turn b a w := by
      rw [hFb, hFa, hFw]
      exact order_turn F (by linarith) (by linarith) (by linarith)
    have hsw : turn b a w = -turn a b w := by unfold turn; ring
    linarith

/-! ## Section 3: 真实三角形空圆见证 `TriDisk` 与三类 `DiskData` 构造 -/

/-- 将一个 `DiskData` 显式绑定到真实网格空圆三角形 `OrderedTri T` 的见证记录。 -/
structure TriDisk (T : Mesh) (x y : P) where
  tri : OrderedTri T
  p : Sites
  q : Sites
  d : DiskData p q
  cx_eq : d.x = (toAxis x y tri.c) 0
  cy_eq : -d.r * cos d.a = (toAxis x y tri.c) 1
  r_eq : d.r = dist tri.c tri.v0
  r_pos : 0 < d.r
  a_pos : 0 < d.a
  a_lt_pi : d.a < π

private theorem xy_toAxis_eq (x y c : P) :
    xy ((toAxis x y c) 0) ((toAxis x y c) 1) = toAxis x y c := by
  apply PiLp.ext; intro i; fin_cases i <;> rfl

/-- 起点三角形 `s`（`s.v0 = b₀, s.v1 = a₀, s.v2 = x`）对应的真实 `DiskData` 与 `TriDisk`。 -/
theorem startTriDisk {T : Mesh} {x y a₀ b₀ : P} (hne : x ≠ y)
    (hcuts₀ : Cuts x y a₀ b₀)
    (s : OrderedTri T) (hs0 : s.v0 = b₀) (hs1 : s.v1 = a₀) (hs2 : s.v2 = x)
    (hcx_pos : 0 < ⟪s.c - x, y - x⟫) :
    ∃ w : TriDisk T x y,
      w.tri = s ∧ w.p = pole 0 ∧ w.q = gateOf x y a₀ b₀ ∧ ∀ i, w.d.u i < w.d.v i := by
  let c' := toAxis x y s.c
  let cx := c' 0
  let cy := c' 1
  let r := dist s.c s.v0
  have hd_pos : 0 < dist x y := dist_pos.mpr hne
  have hcx_gt : 0 < cx := by
    change 0 < (toAxis x y s.c) 0
    rw [toAxis_coord0]; exact div_pos hcx_pos hd_pos
  have hc_xy : xy cx cy = c' := xy_toAxis_eq x y s.c
  have hda : dist (toAxis x y a₀) (xy cx cy) = r := by
    rw [hc_xy, toAxis_dist_eq hne, dist_comm, ← hs1, ← s.dist_01]
  have hdb : dist (toAxis x y b₀) (xy cx cy) = r := by
    rw [hc_xy, toAxis_dist_eq hne, dist_comm, ← hs0]
  have hdx : dist (toAxis x y x) (xy cx cy) = r := by
    rw [hc_xy, toAxis_dist_eq hne, dist_comm, ← hs2, ← s.dist_12, ← s.dist_01]
  have hsplit := gateOf_split hne hcuts₀
  obtain ⟨hr, hcross⟩ := abs_cy_lt_r_of_split hda hdb hsplit.1 hsplit.2
  let α := diskHalf cy r
  have ha0 : 0 < α := diskHalf_pos hr hcross
  have ha1 : α < π := diskHalf_lt_pi hr hcross
  have hon_q : ∀ i : Bool, dist (gateOf x y a₀ b₀ i) (xy cx cy) = r := fun i => by
    cases i
    · exact hdb
    · exact hda
  have hside_q : ∀ i : Bool, if i then 0 < gateOf x y a₀ b₀ i 1 else gateOf x y a₀ b₀ i 1 < 0 :=
    fun i => by
      cases i
      · exact hsplit.2
      · exact hsplit.1
  let d : DiskData (pole 0) (gateOf x y a₀ b₀) :=
    { x := cx
      r := r
      a := α
      hr := hr.le
      ha := ha0.le
      bound := ha1.le
      u := fun i => -radian α i
      v := fun i => arcAngle cx cy r i (gateOf x y a₀ b₀ i)
      lo := fun _ => le_rfl
      order := fun i => (arcAngle_bounds_strict hr hcross (hon_q i) i (hside_q i)).1.le
      hi := fun i => (arcAngle_bounds_strict hr hcross (hon_q i) i (hside_q i)).2.le
      start := fun i => by
        have hpx : pole 0 i = toAxis x y x := by
          rw [toAxis_x]; cases i <;> rfl
        have hu_eq : arcAngle cx cy r i (toAxis x y x) = -radian α i :=
          arcAngle_left_axis hr hcross
            (by rw [toAxis_x]; rfl) (by rw [toAxis_x]; exact hcx_gt) i
        rw [hpx, ← hu_eq]
        exact (xyArc_arcAngle hr hcross hdx i).symm
      stop := fun i => (xyArc_arcAngle hr hcross (hon_q i) i).symm }
  exact ⟨⟨s, pole 0, gateOf x y a₀ b₀, d, rfl, neg_r_cos_diskHalf hr hcross, rfl, hr, ha0, ha1⟩,
    rfl, rfl, rfl, fun i => (arcAngle_bounds_strict hr hcross (hon_q i) i (hside_q i)).1⟩

/-- 推进链中非末项 `τ₁`（下一项 `τ₂`）对应的真实 `DiskData` 与 `TriDisk`。 -/
theorem midTriDisk {T : Mesh} {x y : P} (hne : x ≠ y)
    (τ₁ τ₂ : CrossTri T x y)
    (hnext : (τ₂.a = τ₁.a ∧ τ₂.b = τ₁.w) ∨ (τ₂.a = τ₁.w ∧ τ₂.b = τ₁.b)) :
    ∃ w : TriDisk T x y,
      w.tri = triOfCross τ₁ ∧ w.p = gateOf x y τ₁.a τ₁.b ∧ w.q = gateOf x y τ₂.a τ₂.b := by
  let c' := toAxis x y τ₁.c
  let cx := c' 0
  let cy := c' 1
  let r := dist τ₁.c τ₁.a
  have hc_xy : xy cx cy = c' := xy_toAxis_eq x y τ₁.c
  have hda : dist (toAxis x y τ₁.a) (xy cx cy) = r := by
    rw [hc_xy, toAxis_dist_eq hne, dist_comm]
  have hdb : dist (toAxis x y τ₁.b) (xy cx cy) = r := by
    rw [hc_xy, toAxis_dist_eq hne, dist_comm, ← τ₁.dist_ab]
  have hdw : dist (toAxis x y τ₁.w) (xy cx cy) = r := by
    rw [hc_xy, toAxis_dist_eq hne, dist_comm, τ₁.dist_aw]
  have hs1 := gateOf_split hne τ₁.cuts_ab
  have hs2 := gateOf_split hne τ₂.cuts_ab
  obtain ⟨hr, hcross⟩ := abs_cy_lt_r_of_split hda hdb hs1.1 hs1.2
  let α := diskHalf cy r
  have ha0 : 0 < α := diskHalf_pos hr hcross
  have ha1 : α < π := diskHalf_lt_pi hr hcross
  have hturn' : 0 < turn (toAxis x y τ₁.a) (toAxis x y τ₁.b) (toAxis x y τ₁.w) := by
    rw [toAxis_turn_eq hne]; exact τ₁.turn_pos
  have hon_p : ∀ i, dist (gateOf x y τ₁.a τ₁.b i) (xy cx cy) = r := fun i => by
    cases i
    · exact hdb
    · exact hda
  have hon_q : ∀ i, dist (gateOf x y τ₂.a τ₂.b i) (xy cx cy) = r := fun i => by
    rcases hnext with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases i <;>
      simp only [gateOf, ite_true, Bool.false_eq_true, ite_false, h1, h2]
    · exact hdw
    · exact hda
    · exact hdb
    · exact hdw
  have hside_p : ∀ i : Bool, if i then 0 < gateOf x y τ₁.a τ₁.b i 1 else gateOf x y τ₁.a τ₁.b i 1 < 0 :=
    fun i => by cases i; exact hs1.2; exact hs1.1
  have hside_q : ∀ i : Bool, if i then 0 < gateOf x y τ₂.a τ₂.b i 1 else gateOf x y τ₂.a τ₂.b i 1 < 0 :=
    fun i => by cases i; exact hs2.2; exact hs2.1
  let d : DiskData (gateOf x y τ₁.a τ₁.b) (gateOf x y τ₂.a τ₂.b) :=
    { x := cx
      r := r
      a := α
      hr := hr.le
      ha := ha0.le
      bound := ha1.le
      u := fun i => arcAngle cx cy r i (gateOf x y τ₁.a τ₁.b i)
      v := fun i => arcAngle cx cy r i (gateOf x y τ₂.a τ₂.b i)
      lo := fun i => (arcAngle_bounds_strict hr hcross (hon_p i) i (hside_p i)).1.le
      order := fun i => by
        rcases hnext with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · cases i
          · simp only [gateOf, Bool.false_eq_true, ite_false, h2]
            have hw1 : (toAxis x y τ₁.w) 1 < 0 := by rw [← h2]; exact hs2.2
            exact (arcAngle_lt_of_turn_lower hr hcross hda hdb hdw hs1.1 hs1.2 hw1 hturn').le
          · simp only [gateOf, ite_true, h1, le_refl]
        · cases i
          · simp only [gateOf, Bool.false_eq_true, ite_false, h2, le_refl]
          · simp only [gateOf, ite_true, h1]
            have hw1 : 0 < (toAxis x y τ₁.w) 1 := by rw [← h1]; exact hs2.1
            exact (arcAngle_lt_of_turn_upper hr hcross hda hdb hdw hs1.1 hs1.2 hw1 hturn').le
      hi := fun i => (arcAngle_bounds_strict hr hcross (hon_q i) i (hside_q i)).2.le
      start := fun i => (xyArc_arcAngle hr hcross (hon_p i) i).symm
      stop := fun i => (xyArc_arcAngle hr hcross (hon_q i) i).symm }
  exact ⟨⟨triOfCross τ₁, gateOf x y τ₁.a τ₁.b, gateOf x y τ₂.a τ₂.b, d,
    rfl, neg_r_cos_diskHalf hr hcross, rfl, hr, ha0, ha1⟩, rfl, rfl, rfl⟩

/-- 推进链末项 `τ`（`τ.w = y`）对应的真实 `DiskData` 与 `TriDisk`。 -/
theorem lastTriDisk {T : Mesh} {x y : P} (hne : x ≠ y)
    (τ : CrossTri T x y) (hw : τ.w = y)
    (hcy_pos : 0 < ⟪τ.c - y, x - y⟫) :
    ∃ w : TriDisk T x y,
      w.tri = triOfCross τ ∧ w.p = gateOf x y τ.a τ.b ∧ w.q = pole (dist x y) ∧
      ∀ i, w.d.u i < w.d.v i := by
  let c' := toAxis x y τ.c
  let cx := c' 0
  let cy := c' 1
  let r := dist τ.c τ.a
  have hd_pos : 0 < dist x y := dist_pos.mpr hne
  have hcx_lt : cx < dist x y := by
    change (toAxis x y τ.c) 0 < dist x y
    rw [toAxis_coord0, div_lt_iff₀ hd_pos]
    have h1 : ⟪τ.c - x, y - x⟫ = ⟪y - x, y - x⟫ - ⟪τ.c - y, x - y⟫ := by
      have : τ.c - x = (y - x) + (τ.c - y) := by abel
      rw [this, inner_add_left]
      have : ⟪τ.c - y, y - x⟫ = -⟪τ.c - y, x - y⟫ := by
        rw [show y - x = -(x - y) by abel, inner_neg_right]
      linarith
    have hnorm : ‖y - x‖ = dist x y := by rw [← dist_eq_norm, dist_comm]
    rw [h1, real_inner_self_eq_norm_sq, hnorm]
    nlinarith
  have hc_xy : xy cx cy = c' := xy_toAxis_eq x y τ.c
  have hda : dist (toAxis x y τ.a) (xy cx cy) = r := by
    rw [hc_xy, toAxis_dist_eq hne, dist_comm]
  have hdb : dist (toAxis x y τ.b) (xy cx cy) = r := by
    rw [hc_xy, toAxis_dist_eq hne, dist_comm, ← τ.dist_ab]
  have hdy : dist (toAxis x y y) (xy cx cy) = r := by
    rw [hc_xy, toAxis_dist_eq hne, dist_comm]
    have h1 : dist τ.c τ.w = r := τ.dist_aw
    rw [hw] at h1
    exact h1
  have hsplit := gateOf_split hne τ.cuts_ab
  obtain ⟨hr, hcross⟩ := abs_cy_lt_r_of_split hda hdb hsplit.1 hsplit.2
  let α := diskHalf cy r
  have ha0 : 0 < α := diskHalf_pos hr hcross
  have ha1 : α < π := diskHalf_lt_pi hr hcross
  have hon_p : ∀ i, dist (gateOf x y τ.a τ.b i) (xy cx cy) = r := fun i => by
    cases i
    · exact hdb
    · exact hda
  have hside_p : ∀ i : Bool, if i then 0 < gateOf x y τ.a τ.b i 1 else gateOf x y τ.a τ.b i 1 < 0 :=
    fun i => by cases i; exact hsplit.2; exact hsplit.1
  let d : DiskData (gateOf x y τ.a τ.b) (pole (dist x y)) :=
    { x := cx
      r := r
      a := α
      hr := hr.le
      ha := ha0.le
      bound := ha1.le
      u := fun i => arcAngle cx cy r i (gateOf x y τ.a τ.b i)
      v := fun i => radian α i
      lo := fun i => (arcAngle_bounds_strict hr hcross (hon_p i) i (hside_p i)).1.le
      order := fun i => (arcAngle_bounds_strict hr hcross (hon_p i) i (hside_p i)).2.le
      hi := fun _ => le_rfl
      start := fun i => (xyArc_arcAngle hr hcross (hon_p i) i).symm
      stop := fun i => by
        have hpy : pole (dist x y) i = toAxis x y y := by
          rw [toAxis_y hne]; cases i <;> rfl
        have hv_eq : arcAngle cx cy r i (toAxis x y y) = radian α i :=
          arcAngle_right_axis hr hcross
            (by rw [toAxis_y hne]; rfl) (by rw [toAxis_y hne]; exact hcx_lt) i
        rw [hpy, ← hv_eq]
        exact (xyArc_arcAngle hr hcross hdy i).symm }
  exact ⟨⟨triOfCross τ, gateOf x y τ.a τ.b, pole (dist x y), d,
    rfl, neg_r_cos_diskHalf hr hcross, rfl, hr, ha0, ha1⟩,
    rfl, rfl, rfl, fun i => (arcAngle_bounds_strict hr hcross (hon_p i) i (hside_p i)).2⟩

/-! ## Section 4: 从 `IsCrossChain` 与 `fullTriSeq` 构造 `Measured` 有序圆链 -/

/-- `Bool` 索引选择有向边 `(a, b)` 的端点：`true ↦ a`，`false ↦ b`。 -/
def edgePt (a b : P) (i : Bool) : P := if i then a else b

/-- 推进链上某一步的两端点之间要么重合、要么为真实网格边 `T.edge`。 -/
private theorem step_route_le {T : Mesh} {x y w : P} {l : Pair}
    {p q : Sites} {a₁ b₁ a₂ b₂ : P} {d : DiskData p q}
    (hp : p = gateOf x y a₁ b₁) (hq : q = gateOf x y a₂ b₂)
    (hne : x ≠ y)
    (he₂ : T.edge a₂ b₂)
    (hnext : (a₂ = a₁ ∧ b₂ = w) ∨ (a₂ = w ∧ b₂ = b₁))
    (haw : T.edge a₁ w) (hbw : T.edge b₁ w)
    (hl : ∀ i, ∃ len, Route T x (edgePt a₁ b₁ i) len ∧ len ≤ l i) :
    ∀ i, ∃ len, Route T x (edgePt a₂ b₂ i) len ∧ len ≤ advance d.cost l i := by
  have hstay : ∀ i, ∃ len, Route T x (edgePt a₂ b₂ i) len ∧ len ≤ l i + d.cost.rail i := by
    intro i
    obtain ⟨len0, r0, hle0⟩ := hl i
    have hchord : dist (edgePt a₁ b₁ i) (edgePt a₂ b₂ i) ≤ d.cost.rail i := by
      have h1 := d.start i
      have h2 := d.stop i
      have hd_eq : dist (edgePt a₁ b₁ i) (edgePt a₂ b₂ i) = dist (p i) (q i) := by
        rw [hp, hq]
        cases i <;> simp only [edgePt, gateOf, ite_true, Bool.false_eq_true, ite_false] <;>
          exact (toAxis_dist_eq hne _ _).symm
      rw [hd_eq, h1, h2]
      exact chord_bound _ _ _ _ _ _ d.hr (d.order i) (by linarith [d.lo i, d.hi i, d.width i])
    by_cases heq : edgePt a₁ b₁ i = edgePt a₂ b₂ i
    · have hnn : 0 ≤ d.cost.rail i := dist_nonneg.trans hchord
      exact ⟨len0, heq ▸ r0, by linarith⟩
    · have hedge : T.edge (edgePt a₁ b₁ i) (edgePt a₂ b₂ i) := by
        rcases hnext with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases i
        · exact hbw
        · exact (heq rfl).elim
        · exact (heq rfl).elim
        · exact haw
      refine ⟨len0 + (dist (edgePt a₁ b₁ i) (edgePt a₂ b₂ i) + 0),
        r0.append (.cons hedge (.nil _)), by linarith⟩
  intro i
  unfold advance
  rcases le_total (l i + d.cost.rail i) (l (!i) + d.cost.rail (!i) + d.cost.gate) with h | h
  · rw [min_eq_left h]; exact hstay i
  · rw [min_eq_right h]
    obtain ⟨len0, r0, hle0⟩ := hstay (!i)
    have hgate_edge : T.edge (edgePt a₂ b₂ (!i)) (edgePt a₂ b₂ i) := by
      cases i <;> simp only [Bool.not_false, Bool.not_true, edgePt, ite_true, Bool.false_eq_true, ite_false]
      · exact he₂
      · exact T.symm he₂
    have hgate_len : d.cost.gate = dist (edgePt a₂ b₂ (!i)) (edgePt a₂ b₂ i) := by
      change toll q = _
      rw [hq, toll_gateOf hne]
      cases i <;> simp only [Bool.not_false, Bool.not_true, edgePt, ite_true, Bool.false_eq_true, ite_false]
      · exact dist_comm _ _
    exact ⟨len0 + (dist (edgePt a₂ b₂ (!i)) (edgePt a₂ b₂ i) + 0),
      r0.append (.cons hgate_edge (.nil _)), by linarith⟩

private theorem measured_cast_ends {ss : List Step} {cs : List ℝ} {p p' q q' : Sites}
    (h : Measured ss cs p q) (hp : p = p') (hq : q = q') :
    Measured ss cs p' q' := by
  subst hp hq; exact h

/-- 递归将 `IsCrossChain` 转化为 `Measured` 圆链、真实 `TriDisk` 列表以及真实图路径上界。 -/
theorem measured_of_crossChain {T : Mesh} {x y a b : P}
    (hx : x ∈ T.sites) (hy : y ∈ T.sites) (hne : x ≠ y)
    {ts : List (CrossTri T x y)} (hchain : IsCrossChain T x y ts a b) :
    ∃ (ss : List Step) (cs : List ℝ) (ws : List (TriDisk T x y)),
      Measured ss cs (gateOf x y a b) (pole (dist x y)) ∧
      cs = ts.map (fun τ => (toAxis x y τ.c) 0) ∧
      ws.map TriDisk.tri = ts.map triOfCross ∧
      ws.map (fun w => w.d.cost) = ss ∧
      ws.map (fun w => w.d.x) = cs ∧
      (∀ w ∈ ws, 0 < w.d.r ∧ 0 < w.d.a ∧ w.d.a < π) ∧
      (∀ l : Pair, (∀ i, ∃ len, Route T x (edgePt a b i) len ∧ len ≤ l i) →
        ∀ j, ∃ len, Route T x y len ∧ len ≤ finish ss l j) := by
  induction hchain with
  | @single τ hw =>
    have hcy_pos : 0 < ⟪τ.c - y, x - y⟫ :=
      (IsCrossChain.single τ hw |>.all_disk_proj_between hx hy τ (by simp)).2
    obtain ⟨w, htri, hp, hq, _⟩ := lastTriDisk hne τ hw hcy_pos
    have hmeas : Measured [w.d.cost] [w.d.x] (gateOf x y τ.a τ.b) (pole (dist x y)) :=
      measured_cast_ends (Measured.one w.d) hp hq
    refine ⟨[w.d.cost], [w.d.x], [w], hmeas,
      by simp [w.cx_eq, htri, triOfCross],
      by simp [htri],
      rfl,
      rfl,
      by intro z hz; rw [List.mem_singleton.mp hz]; exact ⟨w.r_pos, w.a_pos, w.a_lt_pi⟩,
      ?_⟩
    intro l hl j
    simp only [finish, advance]
    have hto_y : ∀ i, ∃ len, Route T x y len ∧ len ≤ l i + w.d.cost.rail i := by
      intro i
      obtain ⟨len0, r0, hle0⟩ := hl i
      have hedge : T.edge (edgePt τ.a τ.b i) y := by
        cases i <;> simp only [edgePt, ite_true, Bool.false_eq_true, ite_false]
        · have hb := τ.edge_bw; rw [hw] at hb; exact hb
        · have ha := τ.edge_aw; rw [hw] at ha; exact ha
      have hchord : dist (edgePt τ.a τ.b i) y ≤ w.d.cost.rail i := by
        have h1 := w.d.start i
        have h2 := w.d.stop i
        have hd_eq : dist (edgePt τ.a τ.b i) y = dist (w.p i) (w.q i) := by
          rw [hp, hq]
          cases i <;> simp only [edgePt, gateOf, pole, ite_true, Bool.false_eq_true, ite_false]
          · rw [← toAxis_y hne]; exact (toAxis_dist_eq hne _ _).symm
          · rw [← toAxis_y hne]; exact (toAxis_dist_eq hne _ _).symm
        rw [hd_eq, h1, h2]
        exact chord_bound _ _ _ _ _ _ w.d.hr (w.d.order i)
          (by linarith [w.d.lo i, w.d.hi i, w.d.width i])
      exact ⟨len0 + (dist (edgePt τ.a τ.b i) y + 0),
        r0.append (.cons hedge (.nil _)), by linarith⟩
    have hg0 : w.d.cost.gate = 0 := by
      change toll w.q = 0; rw [hq]; simp [toll, pole]
    rcases le_total (l j + w.d.cost.rail j) (l (!j) + w.d.cost.rail (!j) + w.d.cost.gate) with h | h
    · rw [min_eq_left h]; exact hto_y j
    · rw [min_eq_right h, hg0, add_zero]; exact hto_y (!j)
  | @cons τ₁ a₂ b₂ rest hnext ha₂ hb₂ hrest ih =>
    obtain ⟨τ₂, hhead₂, hτ₂a, hτ₂b⟩ := hrest.head_eq
    have hnext' : (τ₂.a = τ₁.a ∧ τ₂.b = τ₁.w) ∨ (τ₂.a = τ₁.w ∧ τ₂.b = τ₁.b) := by
      rw [hτ₂a, hτ₂b]; exact hnext
    obtain ⟨w₁, htri₁, hp₁, hq₁⟩ := midTriDisk hne τ₁ τ₂ hnext'
    obtain ⟨ss, cs, ws, hmeas, hcs, hws_tri, hws_cost, hws_x, hgood, hroute⟩ := ih
    have hq₁' : w₁.q = gateOf x y a₂ b₂ := by rw [hq₁, hτ₂a, hτ₂b]
    have hmeas' : Measured (w₁.d.cost :: ss) (w₁.d.x :: cs)
        (gateOf x y τ₁.a τ₁.b) (pole (dist x y)) :=
      measured_cast_ends (Measured.next w₁.d (measured_cast_ends hmeas hq₁'.symm rfl)) hp₁ rfl
    refine ⟨w₁.d.cost :: ss, w₁.d.x :: cs, w₁ :: ws, hmeas',
      by simp [w₁.cx_eq, htri₁, triOfCross, hcs],
      by simp [htri₁, hws_tri],
      by simp [hws_cost],
      by simp [hws_x],
      by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hmem
        · exact ⟨z.r_pos, z.a_pos, z.a_lt_pi⟩
        · exact hgood z hmem,
      ?_⟩
    intro l hl j
    simp only [finish]
    apply hroute (advance w₁.d.cost l) _ j
    have he₂ : T.edge a₂ b₂ := by rw [← hτ₂a, ← hτ₂b]; exact τ₂.edge_ab
    exact step_route_le hp₁ hq₁' hne he₂ hnext τ₁.edge_aw τ₁.edge_bw hl

/-! ## Section 5: 总装配定理、路径长度上界与 `DT.Ladder` 衔接 -/

/-- **Lean18O 主定理**：从任意 `T : Mesh`、`hx, hy ∈ T.sites`、`Clear T.sites x y`、
`¬ T.edge x y` 与 `Crossed T x y`（无四点不共圆等额外一般位置假设），构造：
1. 完整有限有序空圆三角形序列 `fullTriSeq s ts`（来自 `Lean17K`）；
2. 真实 `DT.Ladder.Measured ss cs (pole 0) (pole (dist x y))` 有序圆链；
3. 每个圆盘绑定到真实三角形与空圆（`ws.map TriDisk.tri = fullTriSeq s ts`），
   且满足 `0 < d.r ∧ 0 < d.a ∧ d.a < π ∧ 0 < d.x ∧ d.x < dist x y`；
4. 弱有序中心 `cs.Pairwise (· ≤ ·)`（允许共圆重合）；
5. 精确长度 `ss.length = 1 + (crossedCutsPairs T x y).card ≤ 1 + T.sites.card * T.sites.card`；
6. 真实图路径上界 `∃ w, Route T x y w ∧ w ≤ price ss`。 -/
theorem measured_chain_of_crossed {T : Mesh} {x y : P}
    (hx : x ∈ T.sites) (hy : y ∈ T.sites) (hclear : Clear T.sites x y) (hno : ¬ T.edge x y)
    (hcross : Crossed T x y) :
    ∃ (a₀ b₀ : P) (s : OrderedTri T) (ts : List (CrossTri T x y))
      (ss : List Step) (cs : List ℝ) (ws : List (TriDisk T x y)),
      let seq := fullTriSeq s ts
      x ≠ y ∧
      IsCrossChain T x y ts a₀ b₀ ∧
      Measured ss cs (pole 0) (pole (dist x y)) ∧
      cs = seq.map (fun t => (toAxis x y t.c) 0) ∧
      cs.Pairwise (· ≤ ·) ∧
      ws.map TriDisk.tri = seq ∧
      ws.map (fun w => w.d.cost) = ss ∧
      ws.map (fun w => w.d.x) = cs ∧
      (∀ w ∈ ws, 0 < w.d.r ∧ 0 < w.d.a ∧ w.d.a < π ∧ 0 < w.d.x ∧ w.d.x < dist x y) ∧
      seq.IsChain (fun t₁ t₂ => 0 < ⟪t₂.c - t₁.c, y - x⟫ ∨ t₁.c = t₂.c) ∧
      ss.length = 1 + (crossedCutsPairs T x y).card ∧
      ss.length ≤ 1 + T.sites.card * T.sites.card ∧
      (∃ len : ℝ, Route T x y len ∧ len ≤ price ss) := by
  obtain ⟨a₀, b₀, s, ts, e₀, hcuts₀, hs0, hs1, hs2, hxa, hxb, hchain,
    _, hdisk_step, hmono, hproj, _, _, hseq_len, hseq_le, _, _, _⟩ :=
    full_ordered_tri_chain_of_crossed hx hy hclear hno hcross
  have hne : x ≠ y := by
    intro heq
    have h1 : turn a₀ b₀ x < 0 := hcuts₀.2.2.1
    have h2 : 0 < turn a₀ b₀ y := hcuts₀.2.2.2
    rw [heq] at h1
    linarith
  have hd_pos : 0 < dist x y := dist_pos.mpr hne
  have hs_proj : 0 < ⟪s.c - x, y - x⟫ := (hproj s (by simp [fullTriSeq])).1
  obtain ⟨w₀, htri₀, hp₀, hq₀, _⟩ := startTriDisk hne hcuts₀ s hs0 hs1 hs2 hs_proj
  obtain ⟨ss_t, cs_t, ws_t, hmeas_t, hcs_t, hws_tri, hws_cost, hws_x, hgood_t, hroute_t⟩ :=
    measured_of_crossChain hx hy hne hchain
  have hmeas : Measured (w₀.d.cost :: ss_t) (w₀.d.x :: cs_t) (pole 0) (pole (dist x y)) :=
    measured_cast_ends (Measured.next w₀.d (measured_cast_ends hmeas_t hq₀.symm rfl)) hp₀ rfl
  have hcs_eq : w₀.d.x :: cs_t = (fullTriSeq s ts).map (fun t => (toAxis x y t.c) 0) := by
    simp [fullTriSeq, w₀.cx_eq, htri₀, hcs_t, triOfCross]
  have hcs_mono : (w₀.d.x :: cs_t).Pairwise (· ≤ ·) := by
    rw [hcs_eq, List.pairwise_map]
    apply List.Pairwise.imp _ hmono
    intro t₁ t₂ hle
    rw [toAxis_coord0, toAxis_coord0, div_le_div_iff_of_pos_right hd_pos]
    have hsp : t₂.c - x = (t₂.c - t₁.c) + (t₁.c - x) := by abel
    rw [hsp, inner_add_left]; linarith
  have hws_tri_eq : (w₀ :: ws_t).map TriDisk.tri = fullTriSeq s ts := by
    simp [fullTriSeq, htri₀, hws_tri]
  have hgood : ∀ w ∈ w₀ :: ws_t,
      0 < w.d.r ∧ 0 < w.d.a ∧ w.d.a < π ∧ 0 < w.d.x ∧ w.d.x < dist x y := by
    intro w hw
    have htri_mem : w.tri ∈ fullTriSeq s ts := by
      rw [← hws_tri_eq]; exact List.mem_map_of_mem hw
    obtain ⟨hp1, hp2⟩ := hproj w.tri htri_mem
    have hx_gt : 0 < w.d.x := by rw [w.cx_eq, toAxis_coord0]; exact div_pos hp1 hd_pos
    have hx_lt : w.d.x < dist x y := by
      rw [w.cx_eq, toAxis_coord0, div_lt_iff₀ hd_pos]
      have h1 : ⟪w.tri.c - x, y - x⟫ = ⟪y - x, y - x⟫ - ⟪w.tri.c - y, x - y⟫ := by
        have : w.tri.c - x = (y - x) + (w.tri.c - y) := by abel
        rw [this, inner_add_left]
        have : ⟪w.tri.c - y, y - x⟫ = -⟪w.tri.c - y, x - y⟫ := by
          rw [show y - x = -(x - y) by abel, inner_neg_right]
        linarith
      have hnorm : ‖y - x‖ = dist x y := by rw [← dist_eq_norm, dist_comm]
      rw [h1, real_inner_self_eq_norm_sq, hnorm]
      nlinarith
    rcases List.mem_cons.mp hw with rfl | hmem
    · exact ⟨w.r_pos, w.a_pos, w.a_lt_pi, hx_gt, hx_lt⟩
    · obtain ⟨hr, ha0, ha1⟩ := hgood_t w hmem
      exact ⟨hr, ha0, ha1, hx_gt, hx_lt⟩
  have hroute_start : ∀ i, ∃ len, Route T x (edgePt a₀ b₀ i) len ∧
      len ≤ advance w₀.d.cost (flat 0) i := by
    have hto : ∀ i, ∃ len, Route T x (edgePt a₀ b₀ i) len ∧ len ≤ w₀.d.cost.rail i := by
      intro i
      have hedge : T.edge x (edgePt a₀ b₀ i) := by
        cases i <;> simp only [edgePt, ite_true, Bool.false_eq_true, ite_false]
        · exact hxb
        · exact hxa
      have hchord : dist x (edgePt a₀ b₀ i) ≤ w₀.d.cost.rail i := by
        have h1 := w₀.d.start i
        have h2 := w₀.d.stop i
        have hd_eq : dist x (edgePt a₀ b₀ i) = dist (w₀.p i) (w₀.q i) := by
          rw [hp₀, hq₀]
          have hpx : pole 0 i = toAxis x y x := by rw [toAxis_x]; cases i <;> rfl
          rw [hpx]
          cases i <;> simp only [edgePt, gateOf, ite_true, Bool.false_eq_true, ite_false] <;>
            exact (toAxis_dist_eq hne _ _).symm
        rw [hd_eq, h1, h2]
        exact chord_bound _ _ _ _ _ _ w₀.d.hr (w₀.d.order i)
          (by linarith [w₀.d.lo i, w₀.d.hi i, w₀.d.width i])
      exact ⟨dist x (edgePt a₀ b₀ i) + 0, .cons hedge (.nil _), by linarith⟩
    intro i
    simp only [advance, flat, zero_add]
    rcases le_total (w₀.d.cost.rail i) (w₀.d.cost.rail (!i) + w₀.d.cost.gate) with h | h
    · rw [min_eq_left h]; exact hto i
    · rw [min_eq_right h]
      obtain ⟨len0, r0, hle0⟩ := hto (!i)
      have hge : T.edge (edgePt a₀ b₀ (!i)) (edgePt a₀ b₀ i) := by
        cases i <;> simp only [Bool.not_false, Bool.not_true, edgePt, ite_true, Bool.false_eq_true, ite_false]
        · exact e₀
        · exact T.symm e₀
      have hgl : w₀.d.cost.gate = dist (edgePt a₀ b₀ (!i)) (edgePt a₀ b₀ i) := by
        change toll w₀.q = _; rw [hq₀, toll_gateOf hne]
        cases i <;> simp only [Bool.not_false, Bool.not_true, edgePt, ite_true, Bool.false_eq_true, ite_false]
        · exact dist_comm _ _
      exact ⟨len0 + (dist (edgePt a₀ b₀ (!i)) (edgePt a₀ b₀ i) + 0),
        r0.append (.cons hge (.nil _)), by linarith⟩
  have hroute_end : ∃ len : ℝ, Route T x y len ∧ len ≤ price (w₀.d.cost :: ss_t) := by
    have hfin := hroute_t (advance w₀.d.cost (flat 0)) hroute_start
    unfold price finish
    rcases le_total (finish ss_t (advance w₀.d.cost (flat 0)) true)
        (finish ss_t (advance w₀.d.cost (flat 0)) false) with h | h
    · rw [min_eq_left h]; exact hfin true
    · rw [min_eq_right h]; exact hfin false
  have hlen_eq : (w₀.d.cost :: ss_t).length = (fullTriSeq s ts).length := by
    calc (w₀.d.cost :: ss_t).length
        = ((w₀ :: ws_t).map (fun w => w.d.cost)).length := by simp [hws_cost]
      _ = (w₀ :: ws_t).length := List.length_map _
      _ = ((w₀ :: ws_t).map TriDisk.tri).length := (List.length_map _).symm
      _ = (fullTriSeq s ts).length := by rw [hws_tri_eq]
  exact ⟨a₀, b₀, s, ts, w₀.d.cost :: ss_t, w₀.d.x :: cs_t, w₀ :: ws_t,
    hne, hchain, hmeas, hcs_eq, hcs_mono, hws_tri_eq,
    by simp [hws_cost], by simp [hws_x], hgood, hdisk_step,
    by rw [hlen_eq, hseq_len], by rw [hlen_eq]; exact hseq_le, hroute_end⟩

/-- **无相邻共圆强化推论**：若相邻空圆心互异，则轴化圆心横坐标严格递增 `cs.Pairwise (· < ·)`。 -/
theorem strict_centers_of_adj_ne {T : Mesh} {x y : P} (hne : x ≠ y)
    {seq : List (OrderedTri T)}
    (hstep : seq.IsChain (fun t₁ t₂ => 0 < ⟪t₂.c - t₁.c, y - x⟫ ∨ t₁.c = t₂.c))
    (hnc : ∀ k : ℕ, (hk : k + 1 < seq.length) →
      (seq[k]'(by omega)).c ≠ (seq[k + 1]'hk).c) :
    (seq.map (fun t => (toAxis x y t.c) 0)).Pairwise (· < ·) := by
  have hd_pos : 0 < dist x y := dist_pos.mpr hne
  have hchain_lt : (seq.map (fun t => (toAxis x y t.c) 0)).IsChain (· < ·) := by
    rw [List.isChain_iff_getElem]
    intro k hk
    rw [List.length_map] at hk
    have h1 := List.isChain_iff_getElem.mp hstep k hk
    have hpos : 0 < ⟪(seq[k + 1]'hk).c - (seq[k]'(by omega)).c, y - x⟫ :=
      h1.resolve_right (hnc k hk)
    simp only [List.getElem_map, toAxis_coord0]
    rw [div_lt_div_iff_of_pos_right hd_pos]
    have hsp : (seq[k + 1]'hk).c - x =
        ((seq[k + 1]'hk).c - (seq[k]'(by omega)).c) + ((seq[k]'(by omega)).c - x) := by abel
    rw [hsp, inner_add_left]; linarith
  exact List.isChain_iff_pairwise.mp hchain_lt

/-- **与 `DT.Ladder.get_tape` 衔接**：得到弱有序磁带 `Tape false` 与 `Weak ys`。 -/
theorem tape_of_crossed {T : Mesh} {x y : P}
    (hx : x ∈ T.sites) (hy : y ∈ T.sites) (hclear : Clear T.sites x y) (hno : ¬ T.edge x y)
    (hcross : Crossed T x y) :
    ∃ (ss : List Step) (cs : List ℝ) (ys : List Tile)
      (z : Gate (finish ss (flat 0)) (toll (pole (dist x y)))),
      let gl : Gate (flat 0) (toll (pole 0)) := fun _ => by simp [flat, toll, pole]
      Tape false ys (portOf (pole 0) (flat 0) gl)
        (portOf (pole (dist x y)) (finish ss (flat 0)) z) ∧
      ys.map Tile.bill = ss ∧
      ys.map (fun t => t.d.x) = cs ∧
      Weak ys ∧
      (∀ t ∈ ys, Back t) ∧
      (∃ len : ℝ, Route T x y len ∧ len ≤ price ss) := by
  obtain ⟨_, _, _, _, ss, cs, _, _, _, hmeas, _, hmono, _, _, _, _, _, _, _, hroute⟩ :=
    measured_chain_of_crossed hx hy hclear hno hcross
  have gl : Gate (flat 0) (toll (pole 0)) := fun _ => by simp [flat, toll, pole]
  obtain ⟨ys, hz, htape, hbill, hrank, hback⟩ := get_tape hmeas (flat 0) gl
  have hweak : Weak ys := by
    rw [← hrank] at hmono
    exact List.pairwise_map.mp hmono
  exact ⟨ss, cs, ys, hz, htape, hbill, hrank, hweak, hback, hroute⟩

/-- **与 `DT.counterexample` 衔接**：任意 `1 ≤ U` 与 `¬ Universal U` 的极小反例
直接产生合法 `Measured` 有序圆链，且满足 `U * (dist x y - 0) < price ss`。 -/
theorem measured_chain_of_not_universal {U : ℝ} (hu : 1 ≤ U) (bad : ¬ Universal U) :
    ∃ (T : Mesh) (x y : P) (ss : List Step) (cs : List ℝ),
      x ∈ T.sites ∧ y ∈ T.sites ∧ x ≠ y ∧
      Measured ss cs (pole 0) (pole (dist x y)) ∧
      cs.Pairwise (· ≤ ·) ∧
      U * (dist x y - 0) < price ss ∧
      ss.length ≤ 1 + T.sites.card * T.sites.card := by
  obtain ⟨T, x, hx, y, hy, hne, hclear, hno, hcross, hbad⟩ := counterexample hu bad
  obtain ⟨_, _, _, _, ss, cs, _, _, _, hmeas, _, hmono, _, _, _, _, _, _, hlen_le, len, hrt, hle⟩ :=
    measured_chain_of_crossed hx hy hclear hno hcross
  have hfail : U * (dist x y - 0) < price ss := by
    by_contra hng; push Not at hng
    apply hbad
    exact ⟨len, hrt, by linarith⟩
  exact ⟨T, x, y, ss, cs, hx, hy, hne, hmeas, hmono, hfail, hlen_le⟩

/-- **直接衔接 `DT.Ladder.classify_violation`**：
对任意 `π / 2 ≤ U` 与 `¬ Universal U`，可直接产出干净严格违例 `Tape true` 或更短归一化开块。 -/
theorem classify_violation_of_not_universal {U : ℝ} (hu : π / 2 ≤ U) (bad : ¬ Universal U) :
    ∃ (D : ℝ) (ss : List Step),
      0 < D ∧
      ((∃ ys a b, Tape true ys a b ∧ Clean ys ∧ ys.map Tile.bill = ss ∧
        a.pt = pole 0 ∧ b.pt = pole D) ∨
      (∃ a b mid, Tape true (a :: (mid ++ [b])) a.src b.dst ∧ Clean (a :: (mid ++ [b])) ∧
        Through (restore a b mid) (pole a.d.leftX) (pole b.d.rightX) ∧
        (restore a b mid).length < ss.length ∧
        U * (b.d.rightX - a.d.leftX) < price (restore a b mid))) := by
  have hu1 : 1 ≤ U := by linarith [Real.two_le_pi]
  obtain ⟨T, x, y, ss, cs, _, _, hne, hmeas, hmono, hfail, _⟩ :=
    measured_chain_of_not_universal hu1 bad
  exact ⟨dist x y, ss, dist_pos.mpr hne, classify_violation hu hmeas hmono hfail⟩

/-! ## Section 6: `#print axioms` 审计 -/

#print axioms toAxis_dist_eq
#print axioms toAxis_turn_eq
#print axioms gateOf_split
#print axioms toll_gateOf
#print axioms atX_gateOf_eq_crossParam
#print axioms abs_cy_lt_r_of_split
#print axioms xyArc_arcAngle
#print axioms arcAngle_bounds_strict
#print axioms arcAngle_lt_of_turn_lower
#print axioms arcAngle_lt_of_turn_upper
#print axioms startTriDisk
#print axioms midTriDisk
#print axioms lastTriDisk
#print axioms measured_of_crossChain
#print axioms measured_chain_of_crossed
#print axioms strict_centers_of_adj_ne
#print axioms tape_of_crossed
#print axioms measured_chain_of_not_universal
#print axioms classify_violation_of_not_universal

end
end Lean18O
end DT
