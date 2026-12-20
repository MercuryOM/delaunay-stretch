import Round21

/-!
# Lean24J：`p.central` 对 `Plan.rz` 的 `Tiles` 完整独立证明

命名空间：`DT.Lean24J`
交付目录：`scratch/Lean24J`

## 核心结论与证明思路

对于任意 `p : Plan`、`x ∈ p.central` 与 `y ∈ Plan.rz`：
- `x = (centralArcPt p.X u, 2 * p.X * u)`，`u ∈ [0, 1]`，记 `θ = 2 * p.X * u`。
  此时 `x.1 = (sin θ, cos θ)`，标签 `x.2 = θ`。
- `y = (centralZ + t • unitVec (-(π / 2)), 0)`，其中 `centralZ = (0, -1)`、`t ≥ 0`
  （基点 `t = 0`，第 `i` 个保护点 `t = 0.18 * (1.18 ^ i)⁻¹ > 0`），标签 `y.2 = 0`。

精确距离平方满足：
```
dist x.1 y.1 ^ 2 = sin θ ^ 2 + (cos θ + 1 + t) ^ 2
                 ≥ sin θ ^ 2 + (cos θ + 1) ^ 2
                 = 2 + 2 * cos θ
                 = 4 * cos (p.X * u) ^ 2.
```
另一方面，由 `0 < p.X`、`2 * p.X < π` 与 `cos p.X = p.X`，在 `[0, π]` 上 `cos` 严格递减，
因此对所有 `u ∈ [0, 1]` 有
```
0 ≤ p.X * u ≤ p.X = cos p.X ≤ cos (p.X * u),
```
乘以 `2` 并平方即得
```
|y.2 - x.2| ^ 2 = (2 * p.X * u) ^ 2 ≤ 4 * cos (p.X * u) ^ 2 ≤ dist x.1 y.1 ^ 2,
```
即 `|y.2 - x.2| ≤ dist x.1 y.1` 全域无条件成立！

而且我们还证得：
- 仅在端点对 `(centralC p.X, 2 * p.X)` 与 `(centralZ, 0)` 处取精确等号 `dist = |Δl| = 2 * p.X`；
- 其余所有点对（包括全部 `u < 1` 以及全部保护点 `i : ℕ`）均严格满足 `|y.2 - x.2| < dist x.1 y.1`；
- 所有点对坐标互不相同（`x.1 ≠ y.1`）；
- 因此无需依赖 `Support` 或挡点集合，对**任意** `W : Set P`（特别是 `p.built.K` 与 `p.pool`）均有双向
  `Tiles p.built W p.central Plan.rz` 与 `Tiles p.built W Plan.rz p.central`。

无 `sorry`、无 `admit`、无 `native_decide`、无新增公理。
-/

open Real Set DT DT.Layer20 DT.Lean13E
open scoped RealInnerProductSpace

namespace DT.Lean24J
noncomputable section

/-! ## 1. 标签差不超过距离时的空洞 `Agrees` -/

/-- 若 `|y.2 - x.2| ≤ dist x.1 y.1`，则 `Agrees D W x y` 对任意 `D, W` 空洞成立。 -/
theorem agrees_of_label_le_dist (D : RealConfigJointData) (W : Set P) {x y : Site}
    (h : |y.2 - x.2| ≤ dist x.1 y.1) : Agrees D W x y := by
  intro _ _ _ hlt
  linarith

/-- 对称版本：`|y.2 - x.2| ≤ dist x.1 y.1` 同样推出 `Agrees D W y x`。 -/
theorem agrees_symm_of_label_le_dist (D : RealConfigJointData) (W : Set P) {x y : Site}
    (h : |y.2 - x.2| ≤ dist x.1 y.1) : Agrees D W y x := by
  apply agrees_of_label_le_dist
  rw [abs_sub_comm, dist_comm]
  exact h

/-! ## 2. 中央弧点与负虚轴射线点的精确距离公式 -/

/-- `P` 中两点距离平方的坐标展开。 -/
lemma dist_sq_coords (a b : P) :
    dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- `unitVec (π / 2 - θ)` 与 `centralZ + t • unitVec (-(π / 2))` 的精确距离平方。 -/
theorem centralArcPt_dist_sq_axis_neg (θ t : ℝ) :
    dist (unitVec (π / 2 - θ)) (centralZ + t • unitVec (-(π / 2))) ^ 2 =
      Real.sin θ ^ 2 + (Real.cos θ + 1 + t) ^ 2 := by
  rw [dist_sq_coords]
  simp [unitVec, centralZ, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

/-- 基准三角恒等式：`sin θ ^ 2 + (cos θ + 1) ^ 2 = 4 * cos (θ / 2) ^ 2`。 -/
lemma sin_sq_add_cos_add_one_sq (θ : ℝ) :
    Real.sin θ ^ 2 + (Real.cos θ + 1) ^ 2 = 4 * Real.cos (θ / 2) ^ 2 := by
  have hcos : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    have h := Real.cos_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h
    exact h
  have hpyth := Real.sin_sq_add_cos_sq θ
  linarith

/-- 对任意 `t ≥ 0`，距离平方至少为 `4 * cos (θ / 2) ^ 2`。 -/
theorem four_cos_sq_half_le_central_rz_dist_sq (θ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    4 * Real.cos (θ / 2) ^ 2 ≤
      dist (unitVec (π / 2 - θ)) (centralZ + t • unitVec (-(π / 2))) ^ 2 := by
  rw [centralArcPt_dist_sq_axis_neg, ← sin_sq_add_cos_add_one_sq]
  have h1 : 0 ≤ Real.cos θ + 1 := by linarith [Real.neg_one_le_cos θ]
  nlinarith

/-- 若 `0 < t` 且 `0 < Real.cos θ + 1`，则距离平方严格大于 `4 * cos (θ / 2) ^ 2`。 -/
theorem four_cos_sq_half_lt_central_rz_dist_sq {θ t : ℝ}
    (hc : 0 < Real.cos θ + 1) (ht : 0 < t) :
    4 * Real.cos (θ / 2) ^ 2 <
      dist (unitVec (π / 2 - θ)) (centralZ + t • unitVec (-(π / 2))) ^ 2 := by
  rw [centralArcPt_dist_sq_axis_neg, ← sin_sq_add_cos_add_one_sq]
  nlinarith

/-! ## 3. `Plan.rz` 的射线参数化分解 -/

/-- `Plan.rz` 中每个点均为 `(centralZ + t • unitVec (-(π / 2)), 0)` 且 `0 ≤ t`，
    并仅在基点 `(centralZ, 0)` 处有 `t = 0`。 -/
theorem rz_mem_axis_neg {y : Site} (hy : y ∈ Plan.rz) :
    ∃ t : ℝ, 0 ≤ t ∧ y = (centralZ + t • unitVec (-(π / 2)), 0) ∧
      (y ≠ (centralZ, 0) → 0 < t) := by
  rcases hy with rfl | ⟨i, rfl⟩
  · refine ⟨0, le_rfl, ?_, fun h => (h rfl).elim⟩
    simp
  · let t : ℝ := (0.18 : ℝ) * ((1.18 : ℝ) ^ i)⁻¹
    have ht : 0 < t := by
      dsimp [t]
      positivity
    refine ⟨t, ht.le, ?_, fun _ => ht⟩
    simp [DT.Layer20.guard, DT.Lean13E.guardRayPt, t]

/-! ## 4. 全域距离-标签差不等式、唯一等号端点与坐标不相交 -/

/-- 对任意 `p : Plan`、`x ∈ p.central` 与 `y ∈ Plan.rz`，
    有 `|y.2 - x.2| ≤ dist x.1 y.1`。 -/
theorem central_rz_label_le_dist (p : Plan) {x y : Site}
    (hx : x ∈ p.central) (hy : y ∈ Plan.rz) :
    |y.2 - x.2| ≤ dist x.1 y.1 := by
  rcases hx with ⟨u, hu, rfl⟩
  obtain ⟨t, ht, rfl, _⟩ := rz_mem_axis_neg hy
  have hXpos : 0 < p.X := p.pars.hX_pos
  have hXltpi : p.X < π := by linarith [p.pars.hX_width]
  have hXu_nonneg : 0 ≤ p.X * u := mul_nonneg hXpos.le hu.1
  have hXu_le_X : p.X * u ≤ p.X := mul_le_of_le_one_right hXpos.le hu.2
  have hcos_ge : p.X ≤ Real.cos (p.X * u) := by
    have h := Real.cos_le_cos_of_nonneg_of_le_pi hXu_nonneg hXltpi.le hXu_le_X
    rwa [p.pars.hcosX] at h
  have hlabel_le : 2 * p.X * u ≤ 2 * Real.cos (p.X * u) := by linarith
  have hsq : (2 * p.X * u) ^ 2 ≤ dist (centralArcPt p.X u)
      (centralZ + t • unitVec (-(π / 2))) ^ 2 := by
    have h1 : (2 * p.X * u) ^ 2 ≤ 4 * Real.cos (p.X * u) ^ 2 := by nlinarith
    have h2 := four_cos_sq_half_le_central_rz_dist_sq (2 * p.X * u) ht
    have hhalf : 2 * p.X * u / 2 = p.X * u := by ring
    rw [hhalf] at h2
    exact h1.trans h2
  have habs : |(0 : ℝ) - centralArcLabel p.X u| = 2 * p.X * u := by
    simp only [centralArcLabel, zero_sub, abs_neg]
    exact abs_of_nonneg (by linarith)
  rw [habs]
  nlinarith [dist_nonneg (x := centralArcPt p.X u) (y := centralZ + t • unitVec (-(π / 2)))]

/-- 除唯一端点对 `((centralC p.X, 2 * p.X), (centralZ, 0))` 外，
    所有点对均严格满足 `|y.2 - x.2| < dist x.1 y.1`。 -/
theorem central_rz_label_lt_dist (p : Plan) {x y : Site}
    (hx : x ∈ p.central) (hy : y ∈ Plan.rz)
    (hne : x ≠ (centralC p.X, 2 * p.X) ∨ y ≠ (centralZ, 0)) :
    |y.2 - x.2| < dist x.1 y.1 := by
  rcases hx with ⟨u, hu, rfl⟩
  obtain ⟨t, ht, rfl, htpos⟩ := rz_mem_axis_neg hy
  have hXpos : 0 < p.X := p.pars.hX_pos
  have hXltpi : p.X < π := by linarith [p.pars.hX_width]
  have hXu_nonneg : 0 ≤ p.X * u := mul_nonneg hXpos.le hu.1
  have hXu_le_X : p.X * u ≤ p.X := mul_le_of_le_one_right hXpos.le hu.2
  have hcos_ge : p.X ≤ Real.cos (p.X * u) := by
    have h := Real.cos_le_cos_of_nonneg_of_le_pi hXu_nonneg hXltpi.le hXu_le_X
    rwa [p.pars.hcosX] at h
  have hsq : (2 * p.X * u) ^ 2 < dist (centralArcPt p.X u)
      (centralZ + t • unitVec (-(π / 2))) ^ 2 := by
    rcases hne with hneX | hneY
    · have hu_ne : u ≠ 1 := by
        intro hu1
        apply hneX
        subst hu1
        simp [centralArcPt_one, centralArcLabel]
      have hu_lt : u < 1 := lt_of_le_of_ne hu.2 hu_ne
      have hXu_lt_X : p.X * u < p.X := by nlinarith
      have h1 : (2 * p.X * u) ^ 2 < 4 * Real.cos (p.X * u) ^ 2 := by nlinarith
      have h2 := four_cos_sq_half_le_central_rz_dist_sq (2 * p.X * u) ht
      have hhalf : 2 * p.X * u / 2 = p.X * u := by ring
      rw [hhalf] at h2
      exact h1.trans_le h2
    · have ht' : 0 < t := htpos hneY
      have hθ_nonneg : 0 ≤ 2 * p.X * u := by linarith
      have hθ_lt_pi : 2 * p.X * u < π := by nlinarith [p.pars.hX_width, hu.2]
      have hcos_gt_neg1 : -1 < Real.cos (2 * p.X * u) := by
        rw [← Real.cos_pi]
        exact Real.strictAntiOn_cos
          ⟨hθ_nonneg, hθ_lt_pi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθ_lt_pi
      have h1 : (2 * p.X * u) ^ 2 ≤ 4 * Real.cos (p.X * u) ^ 2 := by nlinarith
      have h2 := four_cos_sq_half_lt_central_rz_dist_sq (θ := 2 * p.X * u) (by linarith) ht'
      have hhalf : 2 * p.X * u / 2 = p.X * u := by ring
      rw [hhalf] at h2
      exact h1.trans_lt h2
  have habs : |(0 : ℝ) - centralArcLabel p.X u| = 2 * p.X * u := by
    simp only [centralArcLabel, zero_sub, abs_neg]
    exact abs_of_nonneg (by linarith)
  rw [habs]
  nlinarith [dist_nonneg (x := centralArcPt p.X u) (y := centralZ + t • unitVec (-(π / 2)))]

/-- 唯一取等号的端点对：`(centralC p.X, 2 * p.X)` 与 `(centralZ, 0)` 精确满足
    `dist = |Δl| = 2 * p.X`。 -/
theorem central_rz_endpoint_eq (p : Plan) :
    dist (centralC p.X) centralZ = 2 * p.X ∧ |(0 : ℝ) - 2 * p.X| = 2 * p.X := by
  have hXpos : 0 < p.X := p.pars.hX_pos
  have hsq : dist (centralC p.X) centralZ ^ 2 = (2 * p.X) ^ 2 := by
    have h := centralArcPt_dist_sq_axis_neg (2 * p.X) 0
    simp only [zero_smul, add_zero] at h
    rw [show centralC p.X = unitVec (π / 2 - 2 * p.X) by rfl, h]
    have h2 := sin_sq_add_cos_add_one_sq (2 * p.X)
    have hhalf : 2 * p.X / 2 = p.X := by ring
    rw [hhalf, p.pars.hcosX] at h2
    linarith
  refine ⟨?_, ?_⟩
  · nlinarith [dist_nonneg (x := centralC p.X) (y := centralZ)]
  · rw [zero_sub, abs_neg, abs_of_pos (by linarith)]

/-- `p.central` 与 `Plan.rz` 的平面坐标完全不相交。 -/
theorem central_rz_fst_ne (p : Plan) {x y : Site}
    (hx : x ∈ p.central) (hy : y ∈ Plan.rz) : x.1 ≠ y.1 := by
  rcases hx with ⟨u, hu, rfl⟩
  obtain ⟨t, ht, rfl, _⟩ := rz_mem_axis_neg hy
  intro heq
  have hy1 := congrArg (fun q : P => q 1) heq
  simp only [centralArcPt, unitVec_one, Real.sin_pi_div_two_sub, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, centralZ, vec2, Real.sin_neg, Real.sin_pi_div_two] at hy1
  change Real.cos (2 * p.X * u) = -1 + t * -1 at hy1
  have hθ_nonneg : 0 ≤ 2 * p.X * u := mul_nonneg (by linarith [p.pars.hX_pos]) hu.1
  have hθ_lt_pi : 2 * p.X * u < π := by nlinarith [p.pars.hX_pos, p.pars.hX_width, hu.2]
  have hcos_gt_neg1 : -1 < Real.cos (2 * p.X * u) := by
    rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos
      ⟨hθ_nonneg, hθ_lt_pi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθ_lt_pi
  linarith

/-! ## 5. `Tiles` 主结论（任意 `W`、`p.built.K` 与 `p.pool`，双向） -/

/-- 主结论（任意挡点集 `W`）：`Tiles p.built W p.central Plan.rz`。 -/
theorem central_rz_tiles (p : Plan) (W : Set P) :
    Tiles p.built W p.central Plan.rz := fun _ hx _ hy =>
  agrees_of_label_le_dist p.built W (central_rz_label_le_dist p hx hy)

/-- 反向结论（任意挡点集 `W`）：`Tiles p.built W Plan.rz p.central`。 -/
theorem rz_central_tiles (p : Plan) (W : Set P) :
    Tiles p.built W Plan.rz p.central := fun _ hy _ hx =>
  agrees_symm_of_label_le_dist p.built W (central_rz_label_le_dist p hx hy)

/-- J 组目标主定理：`Tiles p.built p.built.K p.central Plan.rz`。 -/
theorem central_rz_tiles_K (p : Plan) :
    Tiles p.built p.built.K p.central Plan.rz :=
  central_rz_tiles p p.built.K

/-- J 组反向主定理：`Tiles p.built p.built.K Plan.rz p.central`。 -/
theorem rz_central_tiles_K (p : Plan) :
    Tiles p.built p.built.K Plan.rz p.central :=
  rz_central_tiles p p.built.K

/-- `p.pool` 版本：`Tiles p.built p.pool p.central Plan.rz`。 -/
theorem central_rz_tiles_pool (p : Plan) :
    Tiles p.built p.pool p.central Plan.rz :=
  central_rz_tiles p p.pool

/-- `p.pool` 反向版本：`Tiles p.built p.pool Plan.rz p.central`。 -/
theorem rz_central_tiles_pool (p : Plan) :
    Tiles p.built p.pool Plan.rz p.central :=
  rz_central_tiles p p.pool

/-! ## 6. 公理审计 -/

#print axioms agrees_of_label_le_dist
#print axioms centralArcPt_dist_sq_axis_neg
#print axioms four_cos_sq_half_le_central_rz_dist_sq
#print axioms four_cos_sq_half_lt_central_rz_dist_sq
#print axioms rz_mem_axis_neg
#print axioms central_rz_label_le_dist
#print axioms central_rz_label_lt_dist
#print axioms central_rz_endpoint_eq
#print axioms central_rz_fst_ne
#print axioms central_rz_tiles
#print axioms rz_central_tiles
#print axioms central_rz_tiles_K
#print axioms rz_central_tiles_K
#print axioms central_rz_tiles_pool
#print axioms rz_central_tiles_pool

end
end DT.Lean24J
