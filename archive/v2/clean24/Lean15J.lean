import MeshBridge
import SpokeApprox
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Lean15J: 网格到圆链 — 单边邻接空圆面与强制三角形选取

独立命名空间 `DT.Lean15J`，聚焦任意 `T : DT.Mesh` 中一条被查询线 `xy` 穿越的边 `T.edge a b`
的单边前侧邻接引理。核心要求：仅凭 `T.empty e` 存在空圆，不预设第三点、不指定共圆面对角线，
无一般位置假设（完整处理 `≥ 4` 点共圆、共线点、触边界与 `μ* = 0` 等退化）。

主要模块：
1. **Mesh 到 `Lean13B` / `Cuts` 的无条件桥接**：
   - `mesh_maxEmptySubfamily`、`mesh_edge_of_faceBoundary`
   - `crossed_orient_side`、`crossed_clear_cuts`
2. **前侧唯一极大空圆存在性（垂直平分线推进，不预设第三点）**：
   - `exists_forward_empty_circle`：由 `T.edge a b` 与任意 `y ∈ T.sites`（`0 < turn a b y`）
     构造过 `a, b` 的空圆心 `c`，证得 `forwardFace T.sites c a b` 非空、前侧极大且唯一。
   - `exists_forward_empty_circle_of_crossed`：针对被 `xy` 穿越的边直接导出。
3. **以 `a` 为反演中心的圆周全序参数化（纯代数、零三角函数）**：
   - `turn_a_circleParam`、`turn_circleParam_three`
   - 精确刻画 `forwardFace` 为 `0 < t(w)`（以 `t(b) = 0` 为基准）。
4. **无对角线假设的强制邻接三角形与精确步进定理**：
   - `exists_forward_boundary_edges`：由 `Lean13B.faceBoundary_mem_of_maxEmpty`
     强制得出 `T.edge a w_first` 与 `T.edge b w_last`。
   - `exists_adjacent_empty_triangle_in_mesh`：在 `A = {w ∈ forwardFace | T.edge a w}`
     中取 `t` 最小点 `w*`，无需预设对角线即可证明 **`T.edge a w* ∧ T.edge b w*`** 且
     `a, b, w*` 共空圆 `c`。
   - `adjacent_step_of_crossed_edge`：从被 `Clear` 查询线 `xy` 穿越的 `T.edge a b`
     出发，给出唯一前侧空圆 `c`、真实网格三角形 `△abw*`，以及查询线精确三分：
     到达终点 `w* = y`，或严格推进至 `T.edge a w*` / `T.edge b w*` 且交点参数 `t₀ < t₁`。
   - `adjacent_step_disk_advance`：结合 `Power.centers_ordered` / `Power.strict_or_common`
     证得下一条穿越边的空圆投影弱单调推进或共圆共享。
5. **与 `MeshBridge`、`SpokeApprox` 的衔接及共圆四点非唯一对角线验证**：
   - `circle_face_adjacent_triangle_of_mesh`
   - `exists_mesh_adjacent_step_for_sites`
   - `cocircular_quad_both_diagonals_yield_adjacent_triangle`
-/

open scoped RealInnerProductSpace Classical
open DT

namespace DT
namespace Lean15J
noncomputable section

/-! ## Section 1: Mesh → Lean13B / Cuts 桥接与单边定向 -/

/-- 任意 `T : DT.Mesh` 天然构成 `T.sites` 上的极大无交空圆边子族（无额外假设）。 -/
theorem mesh_maxEmptySubfamily (T : Mesh) :
    Lean13B.MaxEmptySubfamily T.sites T.edge where
  ends_empty := fun e =>
    let ⟨hu, hv, hne⟩ := T.ends e
    ⟨hu, hv, hne, T.empty e⟩
  symm := fun e => T.symm e
  max_empty := fun hu hv hne hed hcomp =>
    T.maximal hu hv hne (Lean13B.emptyDisk_clear hne hed) hcomp

/-- 任意空圆面边界边必然属于 `T : DT.Mesh`。 -/
theorem mesh_edge_of_faceBoundary (T : Mesh) {a b : P}
    (ha : a ∈ T.sites) (hb : b ∈ T.sites) (hab : a ≠ b)
    (hfb : Lean13B.FaceBoundary T.sites a b) :
    T.edge a b :=
  Lean13B.faceBoundary_mem_of_maxEmpty (mesh_maxEmptySubfamily T) ha hb hab hfb

/-- `turn` 对两个端点关于第三个参数的仿射展开（利用 `Lean13B.turn_along`）。 -/
theorem turn_along_pos_of_endpoints {a b x y z : P}
    (hz : Inside x z y) (htz : turn a b z = 0) (htx : turn a b x < 0) :
    0 < turn a b y := by
  obtain ⟨t, ht0, ht1, hzt⟩ := param hz
  have hlin : (1 - t) * turn a b x + t * turn a b y = 0 := by
    rw [← Lean13B.turn_along a b x y t, ← hzt, htz]
  nlinarith

/-- 干净无额外假设版本：给定 `hx, hy ∈ T.sites`、`¬ T.edge x y` 且 `Clear T.sites x y`，
被 `xy` 在内点处穿越的边 `T.edge a b` 在适当定向下严格满足 `Cuts x y a b`。 -/
theorem crossed_clear_cuts {T : Mesh} {x y a b z : P}
    (hx : x ∈ T.sites) (hy : y ∈ T.sites) (e : T.edge a b)
    (hclear : Clear T.sites x y) (hno : ¬ T.edge x y)
    (hxy : Inside x z y) (hab : Inside a z b) :
    Cuts x y a b ∨ Cuts x y b a := by
  obtain ⟨ha, hb, hab_ne⟩ := T.ends e
  have hxy_ne : x ≠ y := inside_ne_ends hxy
  have htz_ab : turn a b z = 0 := turn_eq_zero_of_inside hab
  have htz_xy : turn x y z = 0 := turn_eq_zero_of_inside hxy
  obtain ⟨tz, htz0, htz1, hzt⟩ := param hxy
  obtain ⟨sz, hsz0, hsz1, hzs⟩ := param hab
  have hnot_col : turn a b x ≠ 0 := by
    intro h0
    have hty0 : turn a b y = 0 := by
      have hlin : (1 - tz) * turn a b x + tz * turn a b y = 0 := by
        rw [← Lean13B.turn_along a b x y tz, ← hzt, htz_ab]
      rw [h0] at hlin; nlinarith
    obtain ⟨sx, hsx⟩ := Lean13B.collinear_eq_along hab_ne h0
    obtain ⟨sy, hsy⟩ := Lean13B.collinear_eq_along hab_ne hty0
    have hsz_eq : sz = (1 - tz) * sx + tz * sy := by
      have h1 : along a b sz = along a b ((1 - tz) * sx + tz * sy) := by
        calc along a b sz = z := hzs.symm
          _ = along x y tz := hzt
          _ = along (along a b sx) (along a b sy) tz := by rw [hsx, hsy]
          _ = along a b ((1 - tz) * sx + tz * sy) := by unfold along; module
      have hsub : (sz - ((1 - tz) * sx + tz * sy)) • (b - a) = 0 := by
        have := sub_eq_zero.mpr h1
        have heq : along a b sz - along a b ((1 - tz) * sx + tz * sy) =
            (sz - ((1 - tz) * sx + tz * sy)) • (b - a) := by unfold along; module
        rwa [heq] at this
      have hsc : sz - ((1 - tz) * sx + tz * sy) = 0 :=
        (smul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hab_ne.symm)
      linarith
    have hx_out : sx ≤ 0 ∨ 1 ≤ sx := by
      by_contra hc; push Not at hc
      exact T.clear e x hx (hsx ▸ inside_at hab_ne hc.1 hc.2)
    have hy_out : sy ≤ 0 ∨ 1 ≤ sy := by
      by_contra hc; push Not at hc
      exact T.clear e y hy (hsy ▸ inside_at hab_ne hc.1 hc.2)
    rcases hx_out with hsx0 | hsx1 <;> rcases hy_out with hsy0 | hsy1
    · nlinarith
    · by_cases hsx_lt : sx < 0
      · have ha_eq : a = along x y (-sx / (sy - sx)) := by
          rw [hsx, hsy]; unfold along; apply PiLp.ext; intro i
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have hd : sy - sx ≠ 0 := by linarith
          field_simp [hd]; ring
        exact hclear a ha (ha_eq ▸ inside_at hxy_ne (div_pos (by linarith) (by linarith))
          ((div_lt_one (by linarith)).mpr (by linarith)))
      · have hsx_eq0 : sx = 0 := le_antisymm hsx0 (not_lt.mp hsx_lt)
        by_cases hsy_gt : 1 < sy
        · have hb_eq : b = along x y (1 / sy) := by
            rw [hsx, hsx_eq0, hsy]; unfold along; apply PiLp.ext; intro i
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            have hd : sy ≠ 0 := by linarith
            field_simp [hd]; ring
          exact hclear b hb (hb_eq ▸ inside_at hxy_ne (div_pos one_pos (by linarith))
            ((div_lt_one (by linarith)).mpr hsy_gt))
        · have hsy_eq1 : sy = 1 := le_antisymm (not_lt.mp hsy_gt) hsy1
          have hxa : x = a := by rw [hsx, hsx_eq0]; unfold along; simp
          have hyb : y = b := by rw [hsy, hsy_eq1]; unfold along; simp
          exact hno (hxa ▸ hyb ▸ e)
    · by_cases hsy_lt : sy < 0
      · have ha_eq : a = along x y (sx / (sx - sy)) := by
          rw [hsx, hsy]; unfold along; apply PiLp.ext; intro i
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have hd : sx - sy ≠ 0 := by linarith
          field_simp [hd]; ring
        exact hclear a ha (ha_eq ▸ inside_at hxy_ne (div_pos (by linarith) (by linarith))
          ((div_lt_one (by linarith)).mpr (by linarith)))
      · have hsy_eq0 : sy = 0 := le_antisymm hsy0 (not_lt.mp hsy_lt)
        by_cases hsx_gt : 1 < sx
        · have hb_eq : b = along x y ((sx - 1) / sx) := by
            rw [hsx, hsy, hsy_eq0]; unfold along; apply PiLp.ext; intro i
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            have hd : sx ≠ 0 := by linarith
            field_simp [hd]; ring
          exact hclear b hb (hb_eq ▸ inside_at hxy_ne (div_pos (by linarith) (by linarith))
            ((div_lt_one (by linarith)).mpr (by linarith)))
        · have hsx_eq1 : sx = 1 := le_antisymm (not_lt.mp hsx_gt) hsx1
          have hxb : x = b := by rw [hsx, hsx_eq1]; unfold along; simp
          have hya : y = a := by rw [hsy, hsy_eq0]; unfold along; simp
          exact hno (hxb ▸ hya ▸ T.symm e)
    · nlinarith
  have hlin_ab : (1 - tz) * turn a b x + tz * turn a b y = 0 := by
    rw [← Lean13B.turn_along a b x y tz, ← hzt, htz_ab]
  have hlin_xy : (1 - sz) * turn x y a + sz * turn x y b = 0 := by
    rw [← Lean13B.turn_along x y a b sz, ← hzs, htz_xy]
  have hsum : turn x y a - turn x y b = turn a b y - turn a b x := by
    unfold turn; ring
  rcases lt_or_gt_of_ne hnot_col with hxneg | hxpos
  · left
    have hypos : 0 < turn a b y := by nlinarith
    have hdiff_pos : 0 < turn x y a - turn x y b := by linarith
    refine ⟨by nlinarith, by nlinarith, hxneg, hypos⟩
  · right
    have hyneg : turn a b y < 0 := by nlinarith
    have hdiff_neg : turn x y a - turn x y b < 0 := by linarith
    have hba_x : turn b a x < 0 := by rw [Lean13B.turn_swap]; linarith
    have hba_y : 0 < turn b a y := by rw [Lean13B.turn_swap]; linarith
    exact ⟨by nlinarith, by nlinarith, hba_x, hba_y⟩

/-! ## Section 2: 垂直平分线推进与前侧唯一极大空圆存在性 -/

/-- 线段 `a b` 的中点。 -/
def mid (a b : P) : P := along a b (1 / 2)

/-- 沿 `a b` 的垂直平分线参数化圆心：`n = perp (b - a)` 指向 `a → b` 的严格左侧（`turn a b · > 0`）。 -/
def perpCenter (a b : P) (lam : ℝ) : P := mid a b + lam • Lean13B.perp (b - a)

private theorem perp_zero (v : P) : Lean13B.perp v 0 = -(v 1) := rfl
private theorem perp_one (v : P) : Lean13B.perp v 1 = v 0 := rfl

theorem inner_perp_sub_eq_turn (a b w : P) :
    ⟪Lean13B.perp (b - a), w - a⟫ = turn a b w := by
  rw [Lean13B.inner_eq, perp_zero, perp_one]
  simp only [PiLp.sub_apply, turn]
  ring

theorem perpCenter_dist_sq_sub (a b w : P) (lam : ℝ) :
    dist (perpCenter a b lam) w ^ 2 - dist (perpCenter a b lam) a ^ 2 =
      (dist (mid a b) w ^ 2 - dist (mid a b) a ^ 2) - 2 * lam * turn a b w := by
  have h1 : dist (perpCenter a b lam) w ^ 2 - dist (perpCenter a b lam) a ^ 2 =
      (dist (mid a b) w ^ 2 - dist (mid a b) a ^ 2) -
        2 * lam * ⟪Lean13B.perp (b - a), w - a⟫ := by
    rw [Lean13B.inner_eq, perp_zero, perp_one]
    simp only [perpCenter, Lean13B.dist_sq_eq, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, perp_zero, perp_one]
    ring
  rw [h1, inner_perp_sub_eq_turn]

theorem perpCenter_dist_eq (a b : P) (lam : ℝ) :
    dist (perpCenter a b lam) a = dist (perpCenter a b lam) b := by
  have hsq : dist (perpCenter a b lam) b ^ 2 - dist (perpCenter a b lam) a ^ 2 = 0 := by
    rw [perpCenter_dist_sq_sub]
    have ht : turn a b b = 0 := by unfold turn; ring
    have hm : dist (mid a b) b ^ 2 = dist (mid a b) a ^ 2 := by
      simp only [mid, along, Lean13B.dist_sq_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [ht, hm]; ring
  nlinarith [dist_nonneg (x := perpCenter a b lam) (y := a),
             dist_nonneg (x := perpCenter a b lam) (y := b)]

theorem pow_shift_from_center {c a b : P} (w : P) (mu : ℝ) :
    dist (c + mu • Lean13B.perp (b - a)) w ^ 2 -
      dist (c + mu • Lean13B.perp (b - a)) a ^ 2 =
      (dist c w ^ 2 - dist c a ^ 2) - 2 * mu * turn a b w := by
  have h1 : dist (c + mu • Lean13B.perp (b - a)) w ^ 2 -
      dist (c + mu • Lean13B.perp (b - a)) a ^ 2 =
      (dist c w ^ 2 - dist c a ^ 2) - 2 * mu * ⟪Lean13B.perp (b - a), w - a⟫ := by
    rw [Lean13B.inner_eq, perp_zero, perp_one]
    simp only [Lean13B.dist_sq_eq, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, perp_zero, perp_one]
    ring
  rw [h1, inner_perp_sub_eq_turn]

theorem shift_center_dist_eq {c a b : P} (hcab : dist c a = dist c b) (mu : ℝ) :
    dist (c + mu • Lean13B.perp (b - a)) a = dist (c + mu • Lean13B.perp (b - a)) b := by
  have hsq : dist (c + mu • Lean13B.perp (b - a)) b ^ 2 -
      dist (c + mu • Lean13B.perp (b - a)) a ^ 2 = 0 := by
    rw [pow_shift_from_center b mu]
    have ht : turn a b b = 0 := by unfold turn; ring
    rw [hcab, ht]; ring
  nlinarith [dist_nonneg (x := c + mu • Lean13B.perp (b - a)) (y := a),
             dist_nonneg (x := c + mu • Lean13B.perp (b - a)) (y := b)]

private theorem perp_norm_sq (v : P) : ‖Lean13B.perp v‖ ^ 2 = ‖v‖ ^ 2 := by
  simp only [Lean13B.norm_sq_eq, perp_zero, perp_one]
  ring

/-- 任意两个经过 `a, b` 的圆心之差必平行于法向量 `perp (b - a)`。 -/
theorem center_diff_eq_smul_perp {c₁ c₂ a b : P} (hab : a ≠ b)
    (h₁ : dist c₁ a = dist c₁ b) (h₂ : dist c₂ a = dist c₂ b) :
    ∃ mu : ℝ, c₂ = c₁ + mu • Lean13B.perp (b - a) := by
  have hd_pos : 0 < ‖b - a‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)) 2
  have horth : ⟪c₂ - c₁, b - a⟫ = 0 := by
    have e1 : dist c₁ b ^ 2 = dist c₁ a ^ 2 := congrArg (· ^ 2) h₁.symm
    have e2 : dist c₂ b ^ 2 = dist c₂ a ^ 2 := congrArg (· ^ 2) h₂.symm
    simp only [Lean13B.dist_sq_eq, Lean13B.inner_eq, PiLp.sub_apply] at e1 e2 ⊢
    linarith
  let mu : ℝ := ⟪c₂ - c₁, Lean13B.perp (b - a)⟫ / ‖b - a‖ ^ 2
  refine ⟨mu, ?_⟩
  have hnorm_eq : ‖b - a‖ ^ 2 = (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := by
    simp only [Lean13B.norm_sq_eq, PiLp.sub_apply]
  have hdot_eq : ⟪c₂ - c₁, Lean13B.perp (b - a)⟫ =
      (c₂ 0 - c₁ 0) * -(b 1 - a 1) + (c₂ 1 - c₁ 1) * (b 0 - a 0) := by
    rw [Lean13B.inner_eq, perp_zero, perp_one]; simp only [PiLp.sub_apply]
  have horth' : (c₂ 0 - c₁ 0) * (b 0 - a 0) + (c₂ 1 - c₁ 1) * (b 1 - a 1) = 0 := by
    simpa only [Lean13B.inner_eq, PiLp.sub_apply] using horth
  have hden : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 ≠ 0 := by
    rw [← hnorm_eq]; exact hd_pos.ne'
  apply PiLp.ext
  intro i
  fin_cases i
  · change c₂ 0 = c₁ 0 + mu * Lean13B.perp (b - a) 0
    rw [perp_zero]; simp only [PiLp.sub_apply, mu, hdot_eq, hnorm_eq]
    field_simp [hden]
    linear_combination (b 0 - a 0) * horth'
  · change c₂ 1 = c₁ 1 + mu * Lean13B.perp (b - a) 1
    rw [perp_one]; simp only [PiLp.sub_apply, mu, hdot_eq, hnorm_eq]
    field_simp [hden]
    linear_combination (b 1 - a 1) * horth'

/-- 前侧共圆点集：`S` 中位于 `a → b` 严格左侧（`0 < turn a b w`）且落在圆 `(c, dist c a)` 上的点。 -/
def forwardFace (S : Finset P) (c a b : P) : Finset P :=
  S.filter (fun w => 0 < turn a b w ∧ dist c w = dist c a)

/-- **核心定理 1（前侧唯一极大空圆存在性）**：
不预设第三点！只要 `e : T.edge a b` 且存在任意点 `y ∈ T.sites` 满足 `0 < turn a b y`，
就将 `T.empty e` 的空圆心沿中垂线向 `y` 侧推至首次触及新点（允许 `μ* = 0` 与任意共圆退化），
得到**唯一极大前侧空圆心 `c`**，使 `forwardFace T.sites c a b` 非空。 -/
theorem exists_forward_empty_circle {T : Mesh} {a b y : P}
    (e : T.edge a b) (hy : y ∈ T.sites) (hside : 0 < turn a b y) :
    ∃ c : P,
      dist c a = dist c b ∧
      (∀ z ∈ T.sites, dist c a ≤ dist c z) ∧
      (forwardFace T.sites c a b).Nonempty ∧
      (∀ D : Disk T, D.On a b → ⟪D.center - c, Lean13B.perp (b - a)⟫ ≤ 0) ∧
      (∀ D : Disk T, D.On a b → ∀ w ∈ T.sites, 0 < turn a b w →
        D.powr w = 0 → D.center = c) := by
  have hab : a ≠ b := (T.ends e).2.2
  obtain ⟨c₀, hc₀_eq, hc₀_emp⟩ := T.empty e
  let Hpos : Finset P := T.sites.filter (fun w => 0 < turn a b w)
  have hHpos_ne : Hpos.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨hy, hside⟩⟩
  let f : P → ℝ := fun w => (dist c₀ w ^ 2 - dist c₀ a ^ 2) / (2 * turn a b w)
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := Finset.exists_min_image Hpos f hHpos_ne
  have hw₀S : w₀ ∈ T.sites := (Finset.mem_filter.mp hw₀_mem).1
  have hw₀t : 0 < turn a b w₀ := (Finset.mem_filter.mp hw₀_mem).2
  let mu : ℝ := f w₀
  have hmu_nn : 0 ≤ mu := by
    apply div_nonneg
    · exact sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg (hc₀_emp w₀ hw₀S) 2)
    · linarith
  let c : P := c₀ + mu • Lean13B.perp (b - a)
  have hcab : dist c a = dist c b := shift_center_dist_eq hc₀_eq mu
  have hc_emp : ∀ z ∈ T.sites, dist c a ≤ dist c z := by
    intro z hz
    have hpow : 0 ≤ dist c z ^ 2 - dist c a ^ 2 := by
      rw [pow_shift_from_center z mu]
      have h0 : 0 ≤ dist c₀ z ^ 2 - dist c₀ a ^ 2 :=
        sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg (hc₀_emp z hz) 2)
      rcases le_or_gt (turn a b z) 0 with htz | htz
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos hmu_nn htz]
      · have hle : mu ≤ f z := hw₀_min z (Finset.mem_filter.mpr ⟨hz, htz⟩)
        have hmul : mu * (2 * turn a b z) ≤ dist c₀ z ^ 2 - dist c₀ a ^ 2 :=
          (le_div_iff₀ (by linarith)).mp hle
        linarith
    nlinarith [dist_nonneg (x := c) (y := a), dist_nonneg (x := c) (y := z)]
  have hw₀_on : dist c w₀ = dist c a := by
    have hsq : dist c w₀ ^ 2 - dist c a ^ 2 = 0 := by
      rw [pow_shift_from_center w₀ mu]
      have hmul : 2 * mu * turn a b w₀ = dist c₀ w₀ ^ 2 - dist c₀ a ^ 2 := by
        dsimp [mu, f]
        have hd : 2 * turn a b w₀ ≠ 0 := by linarith
        field_simp [hd]
      linarith
    nlinarith [dist_nonneg (x := c) (y := w₀), dist_nonneg (x := c) (y := a)]
  have hFne : (forwardFace T.sites c a b).Nonempty :=
    ⟨w₀, Finset.mem_filter.mpr ⟨hw₀S, hw₀t, hw₀_on⟩⟩
  have hmax : ∀ D : Disk T, D.On a b → ⟪D.center - c, Lean13B.perp (b - a)⟫ ≤ 0 := by
    intro D hD
    have hD_eq : dist D.center a = dist D.center b := by
      have ha0 : dist D.center a ^ 2 - D.r2 = 0 := hD.1
      have hb0 : dist D.center b ^ 2 - D.r2 = 0 := hD.2
      nlinarith [dist_nonneg (x := D.center) (y := a), dist_nonneg (x := D.center) (y := b)]
    obtain ⟨nu, hnu⟩ := center_diff_eq_smul_perp hab hcab hD_eq
    have hD_w₀ : 0 ≤ dist D.center w₀ ^ 2 - dist D.center a ^ 2 := by
      have h1 : D.r2 ≤ dist D.center w₀ ^ 2 := D.empty w₀ hw₀S
      have h2 : dist D.center a ^ 2 - D.r2 = 0 := hD.1
      linarith
    rw [hnu, pow_shift_from_center w₀ nu, hw₀_on, sub_self] at hD_w₀
    have hnu_le : nu ≤ 0 := by nlinarith
    have hperp_sq : 0 ≤ ‖Lean13B.perp (b - a)‖ ^ 2 := sq_nonneg _
    rw [hnu, add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact mul_nonpos_of_nonpos_of_nonneg hnu_le hperp_sq
  have huniq : ∀ D : Disk T, D.On a b → ∀ w ∈ T.sites, 0 < turn a b w →
      D.powr w = 0 → D.center = c := by
    intro D hD w hw htw hDw
    have hD_eq : dist D.center a = dist D.center b := by
      have ha0 : dist D.center a ^ 2 - D.r2 = 0 := hD.1
      have hb0 : dist D.center b ^ 2 - D.r2 = 0 := hD.2
      nlinarith [dist_nonneg (x := D.center) (y := a), dist_nonneg (x := D.center) (y := b)]
    obtain ⟨nu, hnu⟩ := center_diff_eq_smul_perp hab hcab hD_eq
    have hnu_le : nu ≤ 0 := by
      have hle := hmax D hD
      rw [hnu, add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hle
      have hpos : 0 < ‖Lean13B.perp (b - a)‖ ^ 2 := by
        rw [perp_norm_sq]
        exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)) 2
      nlinarith
    have hDw_eq : dist D.center w ^ 2 - dist D.center a ^ 2 = 0 := by
      have ha0 : dist D.center a ^ 2 - D.r2 = 0 := hD.1
      have hw0 : dist D.center w ^ 2 - D.r2 = 0 := hDw
      linarith
    rw [hnu, pow_shift_from_center w nu] at hDw_eq
    have hc_w : 0 ≤ dist c w ^ 2 - dist c a ^ 2 :=
      sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg (hc_emp w hw) 2)
    have hnu_eq : nu = 0 := by nlinarith
    rw [hnu, hnu_eq, zero_smul, add_zero]
  exact ⟨c, hcab, hc_emp, hFne, hmax, huniq⟩

/-! ## Section 3: 以 `a` 为反演中心的圆周全序参数化（纯代数） -/

/-- 圆 `(c, dist c a)` 在以 `a` 为反演中心时的直线法向量 `w = 2(c - a)`。 -/
def invNormal (c a : P) : P := (2 : ℝ) • (c - a)

/-- 去掉点 `a` 后圆周上的实数全序参数：`t(z) = ⟪inv a z, perp (2(c - a))⟫`。 -/
def circleParam (c a z : P) : ℝ := ⟪Lean13B.inv a z, Lean13B.perp (invNormal c a)⟫

theorem invNormal_ne_zero {c a b : P} (hab : a ≠ b) (hcab : dist c a = dist c b) :
    invNormal c a ≠ 0 := by
  intro h0
  have hca : c = a := by
    have : c - a = 0 := (smul_eq_zero.mp h0).resolve_left (by norm_num)
    exact sub_eq_zero.mp this
  rw [hca, dist_self] at hcab
  exact hab (dist_eq_zero.mp hcab.symm)

theorem circle_inv_inner_eq_one {c a z : P} (hza : z ≠ a) (hcz : dist c z = dist c a) :
    ⟪Lean13B.inv a z, invNormal c a⟫ = 1 := by
  have hc_eq : a + (1 / 2 : ℝ) • invNormal c a = c := by
    unfold invNormal; module
  have hpow := Lean13B.inv_disk_power a (invNormal c a) z hza
  rw [hc_eq, hcz, sub_self] at hpow
  have hpos : ‖z - a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hza))
  have h0 : 1 - ⟪Lean13B.inv a z, invNormal c a⟫ = 0 := (mul_eq_zero.mp hpow.symm).resolve_left hpos
  linarith

theorem decomp_by_vec {w : P} (hw : w ≠ 0) (p : P) :
    p = (⟪p, w⟫ / ‖w‖ ^ 2) • w + (⟪p, Lean13B.perp w⟫ / ‖w‖ ^ 2) • Lean13B.perp w := by
  have hnorm_eq : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := Lean13B.norm_sq_eq w
  have hden : w 0 ^ 2 + w 1 ^ 2 ≠ 0 := by
    rw [← hnorm_eq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have hdot1 : ⟪p, w⟫ = p 0 * w 0 + p 1 * w 1 := Lean13B.inner_eq p w
  have hdot2 : ⟪p, Lean13B.perp w⟫ = p 0 * -(w 1) + p 1 * w 0 := by
    rw [Lean13B.inner_eq, perp_zero, perp_one]
  apply PiLp.ext
  intro i
  fin_cases i
  · change p 0 = (⟪p, w⟫ / ‖w‖ ^ 2) * w 0 + (⟪p, Lean13B.perp w⟫ / ‖w‖ ^ 2) * Lean13B.perp w 0
    rw [perp_zero, hdot1, hdot2, hnorm_eq]; field_simp [hden]; ring
  · change p 1 = (⟪p, w⟫ / ‖w‖ ^ 2) * w 1 + (⟪p, Lean13B.perp w⟫ / ‖w‖ ^ 2) * Lean13B.perp w 1
    rw [perp_one, hdot1, hdot2, hnorm_eq]; field_simp [hden]; ring

theorem circle_inv_decomp {c a z : P} (hw : invNormal c a ≠ 0)
    (hza : z ≠ a) (hcz : dist c z = dist c a) :
    Lean13B.inv a z =
      (‖invNormal c a‖ ^ 2)⁻¹ • invNormal c a +
      (circleParam c a z / ‖invNormal c a‖ ^ 2) • Lean13B.perp (invNormal c a) := by
  have h := decomp_by_vec hw (Lean13B.inv a z)
  rw [circle_inv_inner_eq_one hza hcz, one_div] at h
  exact h

theorem circle_inv_norm_sq {c a z : P} (hw : invNormal c a ≠ 0)
    (hza : z ≠ a) (hcz : dist c z = dist c a) :
    ‖Lean13B.inv a z‖ ^ 2 =
      (‖invNormal c a‖ ^ 2)⁻¹ * (1 + circleParam c a z ^ 2) := by
  have hnorm_eq : ‖invNormal c a‖ ^ 2 = invNormal c a 0 ^ 2 + invNormal c a 1 ^ 2 :=
    Lean13B.norm_sq_eq _
  have hden : invNormal c a 0 ^ 2 + invNormal c a 1 ^ 2 ≠ 0 := by
    rw [← hnorm_eq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  rw [circle_inv_decomp hw hza hcz]
  simp only [Lean13B.norm_sq_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    perp_zero, perp_one]
  field_simp [hden]
  ring

theorem turn_inv_circle_pair {c a u v : P} (hw : invNormal c a ≠ 0)
    (hu : u ≠ a) (hv : v ≠ a) (hcu : dist c u = dist c a) (hcv : dist c v = dist c a) :
    turn 0 (Lean13B.inv a u) (Lean13B.inv a v) =
      (‖invNormal c a‖ ^ 2)⁻¹ * (circleParam c a v - circleParam c a u) := by
  have hnorm_eq : ‖invNormal c a‖ ^ 2 = invNormal c a 0 ^ 2 + invNormal c a 1 ^ 2 :=
    Lean13B.norm_sq_eq _
  have hden : invNormal c a 0 ^ 2 + invNormal c a 1 ^ 2 ≠ 0 := by
    rw [← hnorm_eq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  rw [circle_inv_decomp hw hu hcu, circle_inv_decomp hw hv hcv]
  simp only [turn, PiLp.zero_apply, sub_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    perp_zero, perp_one]
  rw [hnorm_eq]
  field_simp [hden]
  ring

/-- 精确两点定向公式：`turn a u v` 与 `circleParam c a v - circleParam c a u` 同号。 -/
theorem turn_a_circleParam {c a u v : P} (hw : invNormal c a ≠ 0)
    (hu : u ≠ a) (hv : v ≠ a) (hcu : dist c u = dist c a) (hcv : dist c v = dist c a) :
    ‖Lean13B.inv a u‖ ^ 2 * ‖Lean13B.inv a v‖ ^ 2 * turn a u v =
      (‖invNormal c a‖ ^ 2)⁻¹ * (circleParam c a v - circleParam c a u) := by
  have hnu : ‖Lean13B.inv a u‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (Lean13B.inv_ne_zero hu))
  have hnv : ‖Lean13B.inv a v‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (Lean13B.inv_ne_zero hv))
  rw [Lean13B.turn_inv_orig hu hv, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hnu hnv), one_mul]
  exact turn_inv_circle_pair hw hu hv hcu hcv

theorem turn_a_pos_iff_param_lt {c a u v : P} (hw : invNormal c a ≠ 0)
    (hu : u ≠ a) (hv : v ≠ a) (hcu : dist c u = dist c a) (hcv : dist c v = dist c a) :
    0 < turn a u v ↔ circleParam c a u < circleParam c a v := by
  have h := turn_a_circleParam hw hu hv hcu hcv
  have hlhs_pos : 0 < ‖Lean13B.inv a u‖ ^ 2 * ‖Lean13B.inv a v‖ ^ 2 :=
    mul_pos (pow_pos (norm_pos_iff.mpr (Lean13B.inv_ne_zero hu)) 2)
            (pow_pos (norm_pos_iff.mpr (Lean13B.inv_ne_zero hv)) 2)
  have hw_pos : 0 < (‖invNormal c a‖ ^ 2)⁻¹ :=
    inv_pos.mpr (pow_pos (norm_pos_iff.mpr hw) 2)
  constructor
  · intro ht
    have hprod : 0 < (‖invNormal c a‖ ^ 2)⁻¹ * (circleParam c a v - circleParam c a u) :=
      h ▸ mul_pos hlhs_pos ht
    linarith [pos_of_mul_pos_right hprod hw_pos.le]
  · intro hlt
    have hprod : 0 < ‖Lean13B.inv a u‖ ^ 2 * ‖Lean13B.inv a v‖ ^ 2 * turn a u v :=
      h.symm ▸ mul_pos hw_pos (sub_pos.mpr hlt)
    exact pos_of_mul_pos_right hprod hlhs_pos.le

theorem turn_a_neg_iff_param_lt {c a u v : P} (hw : invNormal c a ≠ 0)
    (hu : u ≠ a) (hv : v ≠ a) (hcu : dist c u = dist c a) (hcv : dist c v = dist c a) :
    turn a u v < 0 ↔ circleParam c a v < circleParam c a u := by
  have hswap : turn a u v = -turn a v u := by unfold turn; ring
  rw [hswap]
  constructor
  · intro h; exact (turn_a_pos_iff_param_lt hw hv hu hcv hcu).mp (by linarith)
  · intro h; linarith [(turn_a_pos_iff_param_lt hw hv hu hcv hcu).mpr h]

theorem turn_a_nonpos_iff_param_le {c a u v : P} (hw : invNormal c a ≠ 0)
    (hu : u ≠ a) (hv : v ≠ a) (hcu : dist c u = dist c a) (hcv : dist c v = dist c a) :
    turn a u v ≤ 0 ↔ circleParam c a v ≤ circleParam c a u := by
  rw [← not_lt, ← not_lt]
  exact not_congr (turn_a_pos_iff_param_lt hw hu hv hcu hcv)

theorem circleParam_inj {c a u v : P} (hw : invNormal c a ≠ 0)
    (hu : u ≠ a) (hv : v ≠ a) (hcu : dist c u = dist c a) (hcv : dist c v = dist c a)
    (heq : circleParam c a u = circleParam c a v) : u = v := by
  apply Lean13B.inv_injective hu hv
  rw [circle_inv_decomp hw hu hcu, circle_inv_decomp hw hv hcv, heq]

/-- **精确三点 Vandermonde 定向公式**（均不等于 `a` 的圆上三点）：
`turn u v z` 与 `(t(v) - t(u)) * (t(z) - t(v)) * (t(z) - t(u))` 同号。 -/
theorem turn_circleParam_three {c a u v z : P} (hw : invNormal c a ≠ 0)
    (hu : u ≠ a) (hv : v ≠ a) (hz : z ≠ a)
    (hcu : dist c u = dist c a) (hcv : dist c v = dist c a) (hcz : dist c z = dist c a) :
    ‖Lean13B.inv a u‖ ^ 2 * ‖Lean13B.inv a v‖ ^ 2 * ‖Lean13B.inv a z‖ ^ 2 * turn u v z =
      ((‖invNormal c a‖ ^ 2)⁻¹) ^ 2 *
        ((circleParam c a v - circleParam c a u) *
         (circleParam c a z - circleParam c a v) *
         (circleParam c a z - circleParam c a u)) := by
  rw [Lean13B.turn_inv_three hu hv hz,
      turn_inv_circle_pair hw hu hv hcu hcv,
      turn_inv_circle_pair hw hv hz hcv hcz,
      turn_inv_circle_pair hw hz hu hcz hcu,
      circle_inv_norm_sq hw hu hcu,
      circle_inv_norm_sq hw hv hcv,
      circle_inv_norm_sq hw hz hcz]
  ring

theorem turn_three_sign {c a u v z : P} (hw : invNormal c a ≠ 0)
    (hu : u ≠ a) (hv : v ≠ a) (hz : z ≠ a)
    (hcu : dist c u = dist c a) (hcv : dist c v = dist c a) (hcz : dist c z = dist c a) :
    (0 < turn u v z ↔
      0 < (circleParam c a v - circleParam c a u) *
          (circleParam c a z - circleParam c a v) *
          (circleParam c a z - circleParam c a u)) ∧
    (turn u v z < 0 ↔
      (circleParam c a v - circleParam c a u) *
      (circleParam c a z - circleParam c a v) *
      (circleParam c a z - circleParam c a u) < 0) := by
  have h := turn_circleParam_three hw hu hv hz hcu hcv hcz
  have hlhs_pos : 0 < ‖Lean13B.inv a u‖ ^ 2 * ‖Lean13B.inv a v‖ ^ 2 * ‖Lean13B.inv a z‖ ^ 2 :=
    mul_pos (mul_pos (pow_pos (norm_pos_iff.mpr (Lean13B.inv_ne_zero hu)) 2)
                     (pow_pos (norm_pos_iff.mpr (Lean13B.inv_ne_zero hv)) 2))
            (pow_pos (norm_pos_iff.mpr (Lean13B.inv_ne_zero hz)) 2)
  have hw_pos : 0 < ((‖invNormal c a‖ ^ 2)⁻¹) ^ 2 :=
    pow_pos (inv_pos.mpr (pow_pos (norm_pos_iff.mpr hw) 2)) 2
  constructor
  · constructor
    · intro hp; exact pos_of_mul_pos_right (h ▸ mul_pos hlhs_pos hp) hw_pos.le
    · intro hp; exact pos_of_mul_pos_right (h.symm ▸ mul_pos hw_pos hp) hlhs_pos.le
  · constructor
    · intro hn
      have hneg : ((‖invNormal c a‖ ^ 2)⁻¹) ^ 2 *
          ((circleParam c a v - circleParam c a u) *
           (circleParam c a z - circleParam c a v) *
           (circleParam c a z - circleParam c a u)) < 0 :=
        h ▸ mul_neg_of_pos_of_neg hlhs_pos hn
      nlinarith
    · intro hn
      have hneg : ‖Lean13B.inv a u‖ ^ 2 * ‖Lean13B.inv a v‖ ^ 2 * ‖Lean13B.inv a z‖ ^ 2 *
          turn u v z < 0 :=
        h.symm ▸ mul_neg_of_pos_of_neg hw_pos hn
      nlinarith

/-! ## Section 4: 无对角线假设的强制邻接三角形与查询线步进定理 -/

/-- 圆上四点严格交叉判定：若 `t(u) < t(v) < t(w)`（均在 `∂C \ {a}` 上），则 `u w` 严格横截 `a v`。 -/
theorem cuts_a_v_of_param_order {c a u v w : P} (hw : invNormal c a ≠ 0)
    (hu : u ≠ a) (hv : v ≠ a) (hwn : w ≠ a)
    (hcu : dist c u = dist c a) (hcv : dist c v = dist c a) (hcw : dist c w = dist c a)
    (huv : circleParam c a u < circleParam c a v)
    (hvw : circleParam c a v < circleParam c a w) :
    Cuts a v w u := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (turn_a_pos_iff_param_lt hw hv hwn hcv hcw).mpr hvw
  · exact (turn_a_neg_iff_param_lt hw hv hu hcv hcu).mpr huv
  · rw [show turn w u a = turn a w u by exact Lean13B.turn_cyclic w u a]
    exact (turn_a_neg_iff_param_lt hw hwn hu hcw hcu).mpr (by linarith)
  · exact (turn_three_sign hw hwn hu hv hcw hcu hcv).1.mpr (by
      have h1 : circleParam c a u - circleParam c a w < 0 := by linarith
      have h2 : circleParam c a v - circleParam c a u > 0 := by linarith
      have h3 : circleParam c a v - circleParam c a w < 0 := by linarith
      exact mul_pos (mul_pos_of_neg_of_neg h1 h3) h2 |> fun hp => by linarith)

/-- 在任意 `T : Mesh` 中，给定 `a, b` 所在空圆 `c` 且 `forwardFace T.sites c a b` 非空，
`a` 到 `forwardFace` 中 `circleParam` 最大点 `w_first` 的边必为 `FaceBoundary`，从而强制属于 `T`。 -/
theorem exists_forward_edge_from_a {T : Mesh} {c a b : P}
    (ha : a ∈ T.sites) (hab : a ≠ b)
    (hcab : dist c a = dist c b)
    (hc_emp : ∀ z ∈ T.sites, dist c a ≤ dist c z)
    (hFne : (forwardFace T.sites c a b).Nonempty) :
    ∃ w ∈ forwardFace T.sites c a b, T.edge a w := by
  have hwn : invNormal c a ≠ 0 := invNormal_ne_zero hab hcab
  obtain ⟨wf, hwf_mem, hwf_max⟩ := Finset.exists_max_image (forwardFace T.sites c a b) (circleParam c a) hFne
  have hwfS : wf ∈ T.sites := (Finset.mem_filter.mp hwf_mem).1
  have hwf_pos : 0 < turn a b wf := (Finset.mem_filter.mp hwf_mem).2.1
  have hwf_on : dist c wf = dist c a := (Finset.mem_filter.mp hwf_mem).2.2
  have hwf_ne_a : wf ≠ a := fun h => by
    subst h
    have h0 : turn wf b wf = 0 := by unfold turn; ring
    linarith
  have htb_lt_twf : circleParam c a b < circleParam c a wf :=
    (turn_a_pos_iff_param_lt hwn hab.symm hwf_ne_a hcab.symm hwf_on).mp hwf_pos
  have hfb_side : Lean13B.FaceBoundarySide T.sites c a wf := by
    refine ⟨hwf_on.symm, hc_emp, ?_⟩
    intro z hz hcz
    by_cases hza : z = a
    · subst hza
      have h0 : turn z wf z = 0 := by unfold turn; ring
      linarith
    · by_cases hzwf : z = wf
      · subst hzwf
        have h0 : turn a z z = 0 := by unfold turn; ring
        linarith
      · have hle : circleParam c a z ≤ circleParam c a wf := by
          rcases le_or_gt (turn a b z) 0 with htz | htz
          · have hz_le_b := (turn_a_nonpos_iff_param_le hwn hab.symm hza hcab.symm hcz).mp htz
            linarith
          · exact hwf_max z (Finset.mem_filter.mpr ⟨hz, htz, hcz⟩)
        exact (turn_a_nonpos_iff_param_le hwn hwf_ne_a hza hwf_on hcz).mpr hle
  have hfb : Lean13B.FaceBoundary T.sites a wf := Lean13B.faceBoundary_of_side hfb_side
  exact ⟨wf, hwf_mem, mesh_edge_of_faceBoundary T ha hwfS hwf_ne_a.symm hfb⟩

/-- **核心定理 2（无对角线假设的邻接空圆三角形必存在）**：
给定任意 `T : DT.Mesh`、任意边 `e : T.edge a b` 与任意前侧点 `y ∈ T.sites`（`0 < turn a b y`），
无需预设第三点、无需指定共圆面对角线，必存在唯一极大前侧空圆心 `c` 与点 `w ∈ T.sites` 满足：
1. `0 < turn a b w`
2. `dist c a = dist c b ∧ dist c w = dist c a ∧ ∀ z ∈ T.sites, dist c a ≤ dist c z`
3. **`T.edge a w ∧ T.edge b w`**（真实网格三角形！）
4. 对任意过 `a, b` 的空圆 `D : Disk T`，`⟪D.center - c, perp (b - a)⟫ ≤ 0`（前侧唯一极大）。 -/
theorem exists_adjacent_empty_triangle_in_mesh {T : Mesh} {a b y : P}
    (e : T.edge a b) (hy : y ∈ T.sites) (hside : 0 < turn a b y) :
    ∃ c w : P,
      w ∈ T.sites ∧
      0 < turn a b w ∧
      dist c a = dist c b ∧
      dist c w = dist c a ∧
      (∀ z ∈ T.sites, dist c a ≤ dist c z) ∧
      T.edge a w ∧ T.edge b w ∧
      (∀ D : Disk T, D.On a b → ⟪D.center - c, Lean13B.perp (b - a)⟫ ≤ 0) := by
  obtain ⟨ha, hb, hab⟩ := T.ends e
  obtain ⟨c, hcab, hc_emp, hFne, hmax, _⟩ := exists_forward_empty_circle e hy hside
  have hwn : invNormal c a ≠ 0 := invNormal_ne_zero hab hcab
  obtain ⟨wf, hwf_F, hwf_edge⟩ := exists_forward_edge_from_a ha hab hcab hc_emp hFne
  let A : Finset P := (forwardFace T.sites c a b).filter (fun w => T.edge a w)
  have hA_ne : A.Nonempty := ⟨wf, Finset.mem_filter.mpr ⟨hwf_F, hwf_edge⟩⟩
  -- 关键选取：在所有连向 a 的前侧共圆点中取 circleParam 最小（最靠近 b）的点 w*！
  obtain ⟨w, hwA, hw_min⟩ := Finset.exists_min_image A (circleParam c a) hA_ne
  have hwF : w ∈ forwardFace T.sites c a b := (Finset.mem_filter.mp hwA).1
  have haw : T.edge a w := (Finset.mem_filter.mp hwA).2
  have hwS : w ∈ T.sites := (Finset.mem_filter.mp hwF).1
  have hw_pos : 0 < turn a b w := (Finset.mem_filter.mp hwF).2.1
  have hw_on : dist c w = dist c a := (Finset.mem_filter.mp hwF).2.2
  have hw_ne_a : w ≠ a := fun h => by subst h; unfold turn at hw_pos; linarith
  have hw_ne_b : w ≠ b := fun h => by subst h; unfold turn at hw_pos; linarith
  have htb_lt_tw : circleParam c a b < circleParam c a w :=
    (turn_a_pos_iff_param_lt hwn hab.symm hw_ne_a hcab.symm hw_on).mp hw_pos
  have hbw : T.edge b w := by
    by_contra hno
    have hed_bw : EmptyDisk T.sites b w :=
      ⟨c, hcab.symm.trans hw_on.symm, fun z hz => hcab ▸ hc_emp z hz⟩
    have hclear_bw : Clear T.sites b w := Lean13B.emptyDisk_clear hw_ne_b.symm hed_bw
    have hnot_comp : ¬ Compatible T.edge b w := fun hcomp =>
      hno (T.maximal hb hwS hw_ne_b.symm hclear_bw hcomp)
    unfold Compatible at hnot_comp
    push Not at hnot_comp
    obtain ⟨p, q, hpq, z, hz_bw, hz_pq⟩ := hnot_comp
    obtain ⟨hpS, hqS, hpq_ne⟩ := T.ends hpq
    obtain ⟨cpq, hcpq_eq, hcpq_emp⟩ := T.empty hpq
    obtain ⟨hcp, hcq, _, _⟩ := Lean13B.emptyDisk_cross_cocircular
      hb hwS hpS hqS (hcab.symm.trans hw_on.symm) (fun r hr => hcab ▸ hc_emp r hr)
      hcpq_eq hcpq_emp hz_bw hz_pq
    have hp_on : dist c p = dist c a := hcp.trans hcab.symm
    have hq_on : dist c q = dist c a := hcq.trans hcab.symm
    -- pq 严格穿过 bw，故 turn b w p 与 turn b w q 严格异号
    have htz_bw : turn b w z = 0 := turn_eq_zero_of_inside hz_bw
    obtain ⟨s, hs0, hs1, hzs⟩ := param hz_pq
    have hlin : (1 - s) * turn b w p + s * turn b w q = 0 := by
      rw [← Lean13B.turn_along b w p q s, ← hzs, htz_bw]
    have hneq_zero : turn b w p ≠ 0 := by
      intro h0
      have hq0 : turn b w q = 0 := by nlinarith
      have hp_bw := Lean13B.on_circle_and_line_eq hw_ne_b.symm (hcab.symm.trans hw_on.symm) hcp h0
      have hq_bw := Lean13B.on_circle_and_line_eq hw_ne_b.symm (hcab.symm.trans hw_on.symm) hcq hq0
      rcases hp_bw with rfl | rfl <;> rcases hq_bw with rfl | rfl
      · exact hpq_ne rfl
      · exact hno hpq
      · exact hno (T.symm hpq)
      · exact hpq_ne rfl
    -- 统一为 p₁, q₁ 使 T.edge p₁ q₁ 且 turn b w p₁ > 0 > turn b w q₁
    have hex_ord : ∃ p₁ q₁ : P, T.edge p₁ q₁ ∧ p₁ ∈ T.sites ∧ q₁ ∈ T.sites ∧
        dist c p₁ = dist c a ∧ dist c q₁ = dist c a ∧
        0 < turn b w p₁ ∧ turn b w q₁ < 0 := by
      rcases lt_or_gt_of_ne hneq_zero with hpn | hpp
      · exact ⟨q, p, T.symm hpq, hqS, hpS, hq_on, hp_on, by nlinarith, hpn⟩
      · exact ⟨p, q, hpq, hpS, hqS, hp_on, hq_on, hpp, by nlinarith⟩
    obtain ⟨p₁, q₁, hpq₁, hp₁S, hq₁S, hp₁_on, hq₁_on, hp₁_pos, hq₁_neg⟩ := hex_ord
    -- 排除 q₁ = a（因为 turn b w a = turn a b w > 0）
    have hq₁_ne_a : q₁ ≠ a := fun h => by
      subst h
      have : turn b w q₁ = turn q₁ b w := Lean13B.turn_cyclic b w q₁
      linarith
    have hq₁_ne_b : q₁ ≠ b := fun h => by
      subst h
      have h0 : turn q₁ w q₁ = 0 := by unfold turn; ring
      linarith
    have hq₁_ne_w : q₁ ≠ w := fun h => by
      subst h
      have h0 : turn b q₁ q₁ = 0 := by unfold turn; ring
      linarith
    -- 由 turn b w q₁ < 0 立刻得 t(b) < t(q₁) < t(w)！
    have hq₁_sign := (turn_three_sign hwn hab.symm hw_ne_a hq₁_ne_a hcab.symm hw_on hq₁_on).2.mp hq₁_neg
    have hq₁_range : circleParam c a b < circleParam c a q₁ ∧
        circleParam c a q₁ < circleParam c a w := by
      by_contra hnot
      have hge0 : 0 ≤ (circleParam c a w - circleParam c a b) *
          (circleParam c a q₁ - circleParam c a w) *
          (circleParam c a q₁ - circleParam c a b) := by
        rcases le_or_gt (circleParam c a q₁) (circleParam c a b) with h1 | h1
        · have h_1 : circleParam c a q₁ - circleParam c a w ≤ 0 := by linarith
          have h_2 : circleParam c a q₁ - circleParam c a b ≤ 0 := by linarith
          have h_3 : 0 ≤ circleParam c a w - circleParam c a b := by linarith
          exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos h_3 h_1) h_2
        · have h2 : circleParam c a w ≤ circleParam c a q₁ := by
            by_contra hlt; exact hnot ⟨h1, not_le.mp hlt⟩
          exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      linarith
    have hq₁_F : q₁ ∈ forwardFace T.sites c a b :=
      Finset.mem_filter.mpr ⟨hq₁S,
        (turn_a_pos_iff_param_lt hwn hab.symm hq₁_ne_a hcab.symm hq₁_on).mpr hq₁_range.1,
        hq₁_on⟩
    -- 分类讨论 p₁
    by_cases hp₁_a : p₁ = a
    · -- p₁ = a：直接矛盾 w 在 A 中 circleParam 最小！
      subst hp₁_a
      have hq₁_A : q₁ ∈ A := Finset.mem_filter.mpr ⟨hq₁_F, hpq₁⟩
      linarith [hw_min q₁ hq₁_A]
    · -- p₁ ≠ a：由 turn b w p₁ > 0，必有 t(p₁) < t(b) 或 t(w) < t(p₁)
      have hp₁_sign := (turn_three_sign hwn hab.symm hw_ne_a hp₁_a hcab.symm hw_on hp₁_on).1.mp hp₁_pos
      have hp₁_out : circleParam c a p₁ < circleParam c a b ∨
          circleParam c a w < circleParam c a p₁ := by
        by_contra hnot; push Not at hnot
        have hle0 : (circleParam c a w - circleParam c a b) *
            (circleParam c a p₁ - circleParam c a w) *
            (circleParam c a p₁ - circleParam c a b) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (by linarith)
        linarith
      rcases hp₁_out with hlt_b | hgt_w
      · -- t(p₁) < t(b) < t(q₁)：q₁ p₁ 严格穿过 T.edge a b！矛盾 T.plane！
        exact cuts_forbid e (T.symm hpq₁) (cuts_a_v_of_param_order hwn hp₁_a hab.symm hq₁_ne_a
          hp₁_on hcab.symm hq₁_on hlt_b hq₁_range.1)
      · -- t(q₁) < t(w) < t(p₁)：p₁ q₁ 严格穿过 T.edge a w！矛盾 T.plane！
        exact cuts_forbid haw hpq₁ (cuts_a_v_of_param_order hwn hq₁_ne_a hw_ne_a hp₁_a
          hq₁_on hw_on hp₁_on hq₁_range.2 hgt_w)
  exact ⟨c, w, hwS, hw_pos, hcab, hw_on, hc_emp, haw, hbw, hmax⟩

/-- 辅助引理：若 `a, b, w` 共圆于 `c` 且 `turn a b w > 0`，则任意满足
`turn b w y ≥ 0`、`turn w a y ≥ 0`、`turn a b y > 0` 且至少 `la > 0` 或 `lb > 0` 的点 `y`
必严格落在圆 `c` 内部（`dist c y ^ 2 < dist c a ^ 2`）。 -/
private theorem pow_neg_of_in_triangle {c a b w y : P}
    (hw_pos : 0 < turn a b w)
    (hcab : dist c a = dist c b) (hw_on : dist c w = dist c a)
    (hbw_nn : 0 ≤ turn b w y) (hwa_nn : 0 ≤ turn w a y) (hab_pos : 0 < turn a b y)
    (hpos_side : 0 < turn b w y ∨ 0 < turn w a y) :
    dist c y ^ 2 - dist c a ^ 2 < 0 := by
  let Δ : ℝ := turn a b w
  let la : ℝ := turn b w y / Δ
  let lb : ℝ := turn w a y / Δ
  let lw : ℝ := turn a b y / Δ
  have hsum_l : la + lb + lw = 1 := by
    dsimp [la, lb, lw, Δ]; field_simp [hw_pos.ne']; unfold turn; ring
  have hy_bary : y = la • a + lb • b + lw • w := by
    apply PiLp.ext; intro i
    have h1 := mul_div_cancel₀ (turn b w y) hw_pos.ne'
    have h2 := mul_div_cancel₀ (turn w a y) hw_pos.ne'
    have h3 := mul_div_cancel₀ (turn a b y) hw_pos.ne'
    have hcomb : Δ * (la * a i + lb * b i + lw * w i) = Δ * y i := by
      calc Δ * (la * a i + lb * b i + lw * w i)
          = (Δ * la) * a i + (Δ * lb) * b i + (Δ * lw) * w i := by ring
        _ = turn b w y * a i + turn w a y * b i + turn a b y * w i := by
              rw [show Δ * la = turn b w y from h1,
                  show Δ * lb = turn w a y from h2,
                  show Δ * lw = turn a b y from h3]
        _ = Δ * y i := by
              dsimp [Δ]; fin_cases i
              · change turn b w y * a 0 + turn w a y * b 0 + turn a b y * w 0 = turn a b w * y 0
                unfold turn; ring
              · change turn b w y * a 1 + turn w a y * b 1 + turn a b y * w 1 = turn a b w * y 1
                unfold turn; ring
    have heq := mul_left_cancel₀ hw_pos.ne' hcomb
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using heq.symm
  have hid : -(dist c y ^ 2 - dist c a ^ 2) =
      la * lb * dist a b ^ 2 + lb * lw * dist b w ^ 2 + lw * la * dist w a ^ 2 := by
    have hca2 : dist c b ^ 2 = dist c a ^ 2 := congrArg (· ^ 2) hcab.symm
    have hcw2 : dist c w ^ 2 = dist c a ^ 2 := congrArg (· ^ 2) hw_on
    have hpow : (la * (dist c a ^ 2 - dist c a ^ 2) +
        lb * (dist c b ^ 2 - dist c a ^ 2) +
        lw * (dist c w ^ 2 - dist c a ^ 2)) -
        (dist c y ^ 2 - dist c a ^ 2) =
        la * lb * dist a b ^ 2 + lb * lw * dist b w ^ 2 + lw * la * dist w a ^ 2 := by
      rw [hy_bary]
      simp only [Lean13B.dist_sq_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have : la = 1 - lb - lw := by linarith
      rw [this]; ring
    rw [hca2, hcw2] at hpow
    simpa only [sub_self, mul_zero, zero_add, zero_sub] using hpow
  have hla_nn : 0 ≤ la := div_nonneg hbw_nn hw_pos.le
  have hlb_nn : 0 ≤ lb := div_nonneg hwa_nn hw_pos.le
  have hlw_pos : 0 < lw := div_pos hab_pos hw_pos
  have h1 : 0 ≤ la * lb * dist a b ^ 2 :=
    mul_nonneg (mul_nonneg hla_nn hlb_nn) (sq_nonneg _)
  have h2 : 0 ≤ lb * lw * dist b w ^ 2 :=
    mul_nonneg (mul_nonneg hlb_nn hlw_pos.le) (sq_nonneg _)
  have h3 : 0 ≤ lw * la * dist w a ^ 2 :=
    mul_nonneg (mul_nonneg hlw_pos.le hla_nn) (sq_nonneg _)
  rcases hpos_side with hbw_pos | hwa_pos
  · have hla_pos : 0 < la := div_pos hbw_pos hw_pos
    have hwa_ne : w ≠ a := fun h => by subst h; unfold turn at hw_pos; linarith
    have h3p : 0 < lw * la * dist w a ^ 2 :=
      mul_pos (mul_pos hlw_pos hla_pos) (pow_pos (dist_pos.mpr hwa_ne) 2)
    linarith
  · have hlb_pos : 0 < lb := div_pos hwa_pos hw_pos
    have hbw_ne : b ≠ w := fun h => by subst h; unfold turn at hw_pos; linarith
    have h2p : 0 < lb * lw * dist b w ^ 2 :=
      mul_pos (mul_pos hlb_pos hlw_pos) (pow_pos (dist_pos.mpr hbw_ne) 2)
    linarith

/-- **核心定理 3（查询线穿越邻接三角形的精确步进定理）**：
从任意 `T : DT.Mesh` 中一条被 `Clear` 查询线 `xy` 穿越且满足 `Cuts x y a b` 的边 `T.edge a b`
出发（其中 `Inside x (along x y t₀) y ∧ Inside a (along x y t₀) b`），
必存在前侧唯一极大空圆心 `c` 与真实网格三角形顶点 `w ∈ T.sites`（`T.edge a w ∧ T.edge b w`），
使得查询线满足以下精确三分之一：
1. `w = y`（已到达查询终点，且直接有两步边 `T.edge a y ∧ T.edge b y`）；
2. 存在 `t₁ ∈ (t₀, 1)` 使 `Inside x (along x y t₁) y ∧ Inside a (along x y t₁) w`（推进至 `a w`）；
3. 存在 `t₁ ∈ (t₀, 1)` 使 `Inside x (along x y t₁) y ∧ Inside b (along x y t₁) w`（推进至 `b w`）。 -/
theorem adjacent_step_of_crossed_edge {T : Mesh} {x y a b : P} {t₀ : ℝ}
    (hy : y ∈ T.sites) (e : T.edge a b)
    (hclear : Clear T.sites x y)
    (hcuts : Cuts x y a b)
    (ht₀_lo : 0 < t₀) (ht₀_hi : t₀ < 1)
    (hz₀_ab : Inside a (along x y t₀) b) :
    ∃ c w : P,
      w ∈ T.sites ∧
      0 < turn a b w ∧
      dist c a = dist c b ∧
      dist c w = dist c a ∧
      (∀ z ∈ T.sites, dist c a ≤ dist c z) ∧
      T.edge a w ∧ T.edge b w ∧
      (∀ D : Disk T, D.On a b → ⟪D.center - c, Lean13B.perp (b - a)⟫ ≤ 0) ∧
      (w = y ∨
        (∃ t₁ : ℝ, t₀ < t₁ ∧ t₁ < 1 ∧ Inside a (along x y t₁) w ∧ Cuts x y a w) ∨
        (∃ t₁ : ℝ, t₀ < t₁ ∧ t₁ < 1 ∧ Inside b (along x y t₁) w ∧ Cuts x y w b)) := by
  have hxy_ne : x ≠ y := fun h => by subst h; have := hcuts.1; unfold turn at this; linarith
  obtain ⟨c, w, hwS, hw_pos, hcab, hw_on, hc_emp, haw, hbw, hmax⟩ :=
    exists_adjacent_empty_triangle_in_mesh e hy hcuts.2.2.2
  refine ⟨c, w, hwS, hw_pos, hcab, hw_on, hc_emp, haw, hbw, hmax, ?_⟩
  rcases lt_trichotomy (turn x y w) 0 with hw_neg | hw_zero | hw_pos_xy
  · -- w 与 b 同侧（turn x y w < 0）：查询线从 a b 穿出至 a w！
    right; left
    have hcuts_aw : Cuts x y a w := by
      have hwa_x : turn a w x < 0 := by
        have hrel : (turn x y a - turn x y b) * turn a w x =
            turn a b x * (turn x y a - turn x y w) - turn x y a * turn a b w := by
          unfold turn; ring
        have hD : 0 < turn x y a - turn x y b := by linarith [hcuts.1, hcuts.2.1]
        have hrhs : turn a b x * (turn x y a - turn x y w) - turn x y a * turn a b w < 0 := by
          nlinarith [hcuts.1, hcuts.2.2.1, hw_neg, hw_pos]
        nlinarith
      have hwa_y : 0 < turn a w y := by
        by_contra hle; push Not at hle
        have hbw_y : 0 < turn b w y := by
          have hplucker : turn x y w * turn a b y =
              -turn x y a * turn b w y + turn x y b * turn a w y := by
            unfold turn; ring
          nlinarith [hcuts.1, hcuts.2.1, hcuts.2.2.2, hw_neg, hle]
        have hy_pow_lt : dist c y ^ 2 - dist c a ^ 2 < 0 :=
          pow_neg_of_in_triangle hw_pos hcab hw_on hbw_y.le
            (by
              have hsw : turn w a y = -turn a w y := by unfold turn; ring
              linarith)
            hcuts.2.2.2 (Or.inl hbw_y)
        have hy_pow_ge : 0 ≤ dist c y ^ 2 - dist c a ^ 2 :=
          sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg (hc_emp y hy) 2)
        linarith
      exact ⟨hcuts.1, hw_neg, hwa_x, hwa_y⟩
    let D : ℝ := turn x y a - turn x y w
    have hD_pos : 0 < D := by dsimp [D]; linarith [hcuts_aw.1, hcuts_aw.2.1]
    let t₁ : ℝ := -turn a w x / D
    let u₁ : ℝ := turn x y a / D
    have ht₁_lo : 0 < t₁ := div_pos (neg_pos.mpr hcuts_aw.2.2.1) hD_pos
    have ht₁_hi : t₁ < 1 := (div_lt_one hD_pos).mpr (by
      have : D = turn a w y - turn a w x := by dsimp [D]; unfold turn; ring
      linarith [hcuts_aw.2.2.2])
    have hu₁_lo : 0 < u₁ := div_pos hcuts_aw.1 hD_pos
    have hu₁_hi : u₁ < 1 := (div_lt_one hD_pos).mpr (by dsimp [D]; linarith [hcuts_aw.2.1])
    have haw_ne : a ≠ w := fun h => by subst h; unfold turn at hw_pos; linarith
    have heq_pt : along x y t₁ = along a w u₁ := by
      apply PiLp.ext; intro i
      simp only [along, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t₁, u₁]
      apply mul_left_cancel₀ hD_pos.ne'
      have ht := mul_div_cancel₀ (-turn a w x) hD_pos.ne'
      have hu := mul_div_cancel₀ (turn x y a) hD_pos.ne'
      have geom : D * x i + (-turn a w x) * (y i - x i) =
          D * a i + turn x y a * (w i - a i) := by
        dsimp [D]; fin_cases i <;> simp [turn] <;> ring
      linarith [congrArg (fun v : ℝ => v * (y i - x i)) ht,
                congrArg (fun v : ℝ => v * (w i - a i)) hu]
    have ht₀_lt_t₁ : t₀ < t₁ := by
      have hpos : 0 < turn a w (along x y t₁) - turn a w (along x y t₀) := by
        have h1 : turn a w (along x y t₁) = 0 := by rw [heq_pt]; exact Lean13B.turn_self_along a w u₁
        have h0 : turn a w (along x y t₀) < 0 := by
          obtain ⟨u₀, hu₀0, hu₀1, hzu₀⟩ := param hz₀_ab
          rw [hzu₀, Lean13B.turn_along]
          have hself : turn a w a = 0 := by unfold turn; ring
          have htwb : turn a w b < 0 := by
            have : turn a w b = -turn a b w := by unfold turn; ring
            linarith
          rw [hself]; nlinarith
        linarith
      rw [Lean13B.turn_along, Lean13B.turn_along] at hpos
      have hslope : 0 < turn a w y - turn a w x := by linarith [hcuts_aw.2.2.1, hcuts_aw.2.2.2]
      nlinarith
    exact ⟨t₁, ht₀_lt_t₁, ht₁_hi, heq_pt ▸ inside_at haw_ne hu₁_lo hu₁_hi, hcuts_aw⟩
  · -- turn x y w = 0：在 Clear(xy) 与空圆 c 下唯一可能是 w = y！
    left
    have hxy_ne' : x ≠ y := hxy_ne
    obtain ⟨sw, hsw⟩ := Lean13B.collinear_eq_along hxy_ne' hw_zero
    have hsw_pos : 0 < sw := by
      have hlin : turn a b (along x y sw) = (1 - sw) * turn a b x + sw * turn a b y :=
        Lean13B.turn_along a b x y sw
      rw [← hsw] at hlin
      nlinarith [hcuts.2.2.1, hcuts.2.2.2, hw_pos]
    rcases lt_trichotomy sw 1 with hlt1 | heq1 | hgt1
    · exfalso; exact hclear w hwS (hsw ▸ inside_at hxy_ne' hsw_pos hlt1)
    · rw [hsw, heq1]; unfold along; simp
    · exfalso
      -- y 严格落在 z₀ 和 w 之间，故 y 在 △abw 内部，矛盾空圆 c！
      have hy_in_awb : dist c y ^ 2 - dist c a ^ 2 < 0 := by
        let α : ℝ := (1 - t₀) / (sw - t₀)
        have hα0 : 0 < α := div_pos (by linarith) (by linarith)
        have hα1 : α < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        have hy_eq : y = along (along x y t₀) w α := by
          rw [hsw]; unfold along; apply PiLp.ext; intro i
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, α]
          have hd : sw - t₀ ≠ 0 := by linarith
          field_simp [hd]; ring
        have hz₀_pow_lt : dist c (along x y t₀) ^ 2 - dist c a ^ 2 < 0 := by
          obtain ⟨u₀, hu₀0, hu₀1, hzu₀⟩ := param hz₀_ab
          have hv := variance a b c u₀
          rw [← hzu₀, ← hcab] at hv
          have hpos : 0 < u₀ * (1 - u₀) * dist a b ^ 2 :=
            mul_pos (mul_pos hu₀0 (sub_pos.mpr hu₀1)) (pow_pos (dist_pos.mpr (T.ends e).2.2) 2)
          have hlin : (1 - u₀) * dist c a ^ 2 + u₀ * dist c a ^ 2 = dist c a ^ 2 := by ring
          linarith
        have hv := variance (along x y t₀) w c α
        rw [← hy_eq, hw_on] at hv
        have hpos : 0 ≤ α * (1 - α) * dist (along x y t₀) w ^ 2 :=
          mul_nonneg (mul_nonneg hα0.le (sub_pos.mpr hα1).le) (sq_nonneg _)
        nlinarith
      have hy_pow_ge : 0 ≤ dist c y ^ 2 - dist c a ^ 2 :=
        sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg (hc_emp y hy) 2)
      linarith
  · -- w 与 a 同侧（turn x y w > 0）：对称地，查询线从 a b 穿出至 b w！
    right; right
    have hcuts_wb : Cuts x y w b := by
      have hwb_x : turn w b x < 0 := by
        have hrel : (turn x y a - turn x y b) * turn w b x =
            turn a b x * (turn x y w - turn x y b) + turn x y b * turn a b w := by
          unfold turn; ring
        have hrhs : turn a b x * (turn x y w - turn x y b) + turn x y b * turn a b w < 0 := by
          nlinarith [hcuts.2.1, hcuts.2.2.1, hw_pos_xy, hw_pos]
        nlinarith [hcuts.1, hcuts.2.1]
      have hwb_y : 0 < turn w b y := by
        by_contra hle; push Not at hle
        have hplucker : turn x y w * turn a b y =
            -turn x y a * turn b w y + turn x y b * turn a w y := by
          unfold turn; ring
        have hbw_y_nn : 0 ≤ turn b w y := by
          have hsw : turn b w y = -turn w b y := by unfold turn; ring
          linarith
        have hwa_y_pos : 0 < turn w a y := by
          have haw_y_neg : turn a w y < 0 := by
            nlinarith [hcuts.1, hcuts.2.1, hcuts.2.2.2, hw_pos_xy, hbw_y_nn]
          have hsw : turn w a y = -turn a w y := by unfold turn; ring
          linarith
        have hy_pow_lt : dist c y ^ 2 - dist c a ^ 2 < 0 :=
          pow_neg_of_in_triangle hw_pos hcab hw_on hbw_y_nn hwa_y_pos.le hcuts.2.2.2
            (Or.inr hwa_y_pos)
        have hy_pow_ge : 0 ≤ dist c y ^ 2 - dist c a ^ 2 :=
          sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg (hc_emp y hy) 2)
        linarith
      exact ⟨hw_pos_xy, hcuts.2.1, hwb_x, hwb_y⟩
    let D : ℝ := turn x y w - turn x y b
    have hD_pos : 0 < D := by dsimp [D]; linarith [hcuts_wb.1, hcuts_wb.2.1]
    let t₁ : ℝ := -turn w b x / D
    let u₁ : ℝ := turn x y w / D
    have ht₁_lo : 0 < t₁ := div_pos (neg_pos.mpr hcuts_wb.2.2.1) hD_pos
    have ht₁_hi : t₁ < 1 := (div_lt_one hD_pos).mpr (by
      have : D = turn w b y - turn w b x := by dsimp [D]; unfold turn; ring
      linarith [hcuts_wb.2.2.2])
    have hu₁_lo : 0 < u₁ := div_pos hcuts_wb.1 hD_pos
    have hu₁_hi : u₁ < 1 := (div_lt_one hD_pos).mpr (by dsimp [D]; linarith [hcuts_wb.2.1])
    have hwb_ne : w ≠ b := fun h => by subst h; unfold turn at hw_pos; linarith
    have heq_pt : along x y t₁ = along w b u₁ := by
      apply PiLp.ext; intro i
      simp only [along, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t₁, u₁]
      apply mul_left_cancel₀ hD_pos.ne'
      have ht := mul_div_cancel₀ (-turn w b x) hD_pos.ne'
      have hu := mul_div_cancel₀ (turn x y w) hD_pos.ne'
      have geom : D * x i + (-turn w b x) * (y i - x i) =
          D * w i + turn x y w * (b i - w i) := by
        dsimp [D]; fin_cases i <;> simp [turn] <;> ring
      linarith [congrArg (fun v : ℝ => v * (y i - x i)) ht,
                congrArg (fun v : ℝ => v * (b i - w i)) hu]
    have ht₀_lt_t₁ : t₀ < t₁ := by
      have hpos : 0 < turn w b (along x y t₁) - turn w b (along x y t₀) := by
        have h1 : turn w b (along x y t₁) = 0 := by rw [heq_pt]; exact Lean13B.turn_self_along w b u₁
        have h0 : turn w b (along x y t₀) < 0 := by
          obtain ⟨u₀, hu₀0, hu₀1, hzu₀⟩ := param hz₀_ab
          rw [hzu₀, Lean13B.turn_along]
          have hself : turn w b b = 0 := by unfold turn; ring
          have htwa : turn w b a < 0 := by
            have : turn w b a = -turn a b w := by unfold turn; ring
            linarith
          rw [hself]; nlinarith
        linarith
      rw [Lean13B.turn_along, Lean13B.turn_along] at hpos
      have hslope : 0 < turn w b y - turn w b x := by linarith [hcuts_wb.2.2.1, hcuts_wb.2.2.2]
      nlinarith
    exact ⟨t₁, ht₀_lt_t₁, ht₁_hi,
      inside_symm (heq_pt ▸ inside_at hwb_ne hu₁_lo hu₁_hi), hcuts_wb⟩

/-- **与 `Power.lean` 对接**：若下一条被 `xy` 穿越的边 `T.edge c₁ d₁` 在更靠前的参数 `t₁ > t₀`
相交，则其空圆心投影严格单调推进或两圆共圆共享同一空圆。 -/
theorem adjacent_step_disk_advance {T : Mesh} {a b c₁ d₁ x y : P} {t₀ t₁ : ℝ}
    {C D : Disk T}
    (e : T.edge a b) (f : T.edge c₁ d₁)
    (hC : C.On a b) (hD : D.On c₁ d₁)
    (p : Inside a (along x y t₀) b) (q : Inside c₁ (along x y t₁) d₁)
    (hlt : t₀ < t₁) :
    0 < ⟪D.center - C.center, y - x⟫ ∨ (D.On a b ∧ C.On c₁ d₁) :=
  strict_or_common e f hC hD p q hlt

/-! ## Section 5: 与 `MeshBridge`、`SpokeApprox` 衔接与共圆退化测试 -/

/-- **与 `SpokeApprox` 对接**：在任意包含空圆 `F : CircleChart`（开圆盘不含 `T.sites`）的
`Mesh` 中，对任意被查询线穿越的圆周弦 `T.edge a b`，若前侧存在圆周点 `y ∈ T.sites`，
则前侧唯一极大空圆心必等于 `F.center`（无需假设 `F` 上对角线的选取方式），
且 `T` 中必存在圆周点 `w` 构成真实网格三角形 `T.edge a w ∧ T.edge b w`。 -/
theorem circle_face_adjacent_triangle_of_mesh {T : Mesh} {F : CircleChart} {a b y : P}
    (hempty : ∀ z ∈ T.sites, F.r ≤ dist F.center z)
    (ha_on : dist F.center a = F.r) (hb_on : dist F.center b = F.r)
    (hy_mem : y ∈ T.sites) (hy_on : dist F.center y = F.r)
    (e : T.edge a b) (hside : 0 < turn a b y) :
    ∃ w ∈ T.sites,
      dist F.center w = F.r ∧
      0 < turn a b w ∧
      T.edge a w ∧ T.edge b w := by
  obtain ⟨c, w, hwS, hw_pos, hcab, hw_on, hc_emp, haw, hbw, hmax⟩ :=
    exists_adjacent_empty_triangle_in_mesh e hy_mem hside
  let DF : Disk T := ⟨F.center, F.r ^ 2, fun z hz => pow_le_pow_left₀ F.pos.le (hempty z hz) 2⟩
  have hDF_ab : DF.On a b := by
    exact ⟨by change dist F.center a ^ 2 - F.r ^ 2 = 0; rw [ha_on, sub_self],
           by change dist F.center b ^ 2 - F.r ^ 2 = 0; rw [hb_on, sub_self]⟩
  have hDF_y : DF.powr y = 0 := by
    change dist F.center y ^ 2 - F.r ^ 2 = 0; rw [hy_on, sub_self]
  have hab_ne : a ≠ b := (T.ends e).2.2
  have hDF_eq : dist F.center a = dist F.center b := ha_on.trans hb_on.symm
  obtain ⟨nu, hnu⟩ := center_diff_eq_smul_perp hab_ne hcab hDF_eq
  have hle : ⟪F.center - c, Lean13B.perp (b - a)⟫ ≤ 0 := hmax DF hDF_ab
  have hnu_le : nu ≤ 0 := by
    rw [hnu, add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hle
    have hpos : 0 < ‖Lean13B.perp (b - a)‖ ^ 2 := by
      rw [perp_norm_sq]
      exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab_ne.symm)) 2
    nlinarith
  have hpow_y : dist F.center y ^ 2 - dist F.center a ^ 2 = 0 := by rw [hy_on, ha_on, sub_self]
  rw [hnu, pow_shift_from_center y nu] at hpow_y
  have hc_y : 0 ≤ dist c y ^ 2 - dist c a ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg (hc_emp y hy_mem) 2)
  have hnu_eq : nu = 0 := by nlinarith
  have hc_eq : c = F.center := by rw [hnu, hnu_eq, zero_smul, add_zero]
  rw [hc_eq] at hw_on
  exact ⟨w, hwS, hw_on.trans ha_on, hw_pos, haw, hbw⟩

/-- **与 `MeshBridge` 对接**：不预设 `DT.Mesh`，对任意有限点集 `S : Finset P`，
由 `DT.mesh_exists_for_sites` 存在 `T : Mesh`（`T.sites = S`），且对其中任意边与前侧点均存在
真实相邻空圆三角形（无第三点/对角线假设）。 -/
theorem exists_mesh_with_adjacent_triangle (S : Finset P) :
    ∃ T : Mesh, T.sites = S ∧
      ∀ {a b y : P}, T.edge a b → y ∈ S → 0 < turn a b y →
        ∃ c w : P, w ∈ S ∧ 0 < turn a b w ∧
          dist c a = dist c b ∧ dist c w = dist c a ∧
          (∀ z ∈ S, dist c a ≤ dist c z) ∧
          T.edge a w ∧ T.edge b w := by
  obtain ⟨T, hT⟩ := DT.mesh_exists_for_sites S
  refine ⟨T, hT, ?_⟩
  intro a b y e hy hside
  have hyT : y ∈ T.sites := hT ▸ hy
  obtain ⟨c, w, hwS, hw_pos, hcab, hw_on, hc_emp, haw, hbw, _⟩ :=
    exists_adjacent_empty_triangle_in_mesh e hyT hside
  exact ⟨c, w, hT ▸ hwS, hw_pos, hcab, hw_on, fun z hz => hc_emp z (hT ▸ hz), haw, hbw⟩

/-- **共圆退化测试**：对 `SpokeApprox.quadCircleSample` 给出的任意 4 点共圆集合，
无论取哪种合法三角剖分（不指定对角线），每一条外边界弦的 `y` 侧都必然存在真实相邻空圆三角形。 -/
theorem cocircular_quad_both_diagonals_yield_adjacent_triangle (F : CircleChart) :
    ∀ a : Fin 4,
      let C := quadCircleSample F a
      let T := C.toMesh
      let i0 : Fin C.m := ⟨0, by change 0 < 4; decide⟩
      let i1 : Fin C.m := ⟨1, by change 1 < 4; decide⟩
      let i2 : Fin C.m := ⟨2, by change 2 < 4; decide⟩
      let p0 := C.pt i0; let p1 := C.pt i1; let p2 := C.pt i2
      0 < turn p0 p1 p2 →
      ∃ w ∈ T.sites, dist F.center w = F.r ∧ 0 < turn p0 p1 w ∧
        T.edge p0 w ∧ T.edge p1 w := by
  intro a C T i0 i1 i2 p0 p1 p2 hturn
  have hrim : T.edge p0 p1 := by
    have hnext : C.next i0 = i1 := by
      apply Fin.ext
      change (0 + 1) % 4 = 1
      decide
    simpa [hnext] using C.toMesh_rim i0
  exact circle_face_adjacent_triangle_of_mesh
    C.empty_sites (C.dist_center_pt i0) (C.dist_center_pt i1)
    (C.pt_mem_sites i2) (C.dist_center_pt i2) hrim hturn

/-! ## Section 6: `#print axioms` 审计 -/

#print axioms mesh_maxEmptySubfamily
#print axioms mesh_edge_of_faceBoundary
#print axioms crossed_clear_cuts
#print axioms exists_forward_empty_circle
#print axioms turn_a_circleParam
#print axioms turn_circleParam_three
#print axioms exists_forward_edge_from_a
#print axioms exists_adjacent_empty_triangle_in_mesh
#print axioms adjacent_step_of_crossed_edge
#print axioms adjacent_step_disk_advance
#print axioms circle_face_adjacent_triangle_of_mesh
#print axioms exists_mesh_with_adjacent_triangle
#print axioms cocircular_quad_both_diagonals_yield_adjacent_triangle

end
end Lean15J
end DT
