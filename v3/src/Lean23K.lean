import Mixed22
import Four

/-!
# Lean23K：`range p.extra` 内部两点比较与 `Tiles` 完整证明

命名空间：`DT.Lean23K`
工作目录：`scratch/Lean23K`

## 主要结论

1. 将 6 个辅助点 `extraZ i` 与斜率 `extraSlope i` 精确无损地写成整数坐标/整数分子：
   - `extraZIntX i, extraZIntY i : ℤ`（分母 `10 ^ 6`）
   - `extraSlopeInt i : ℤ`（分母 `10 ^ 17`）
2. 对全部 15 个无序异点对（及全部 30 个有序异点对）用**纯整数严格不等式**证得：
   `(extraSlopeInt j - extraSlopeInt i) ^ 2 < 10 ^ 22 * ((extraZIntX j - extraZIntX i) ^ 2 + (extraZIntY j - extraZIntY i) ^ 2)`
   以及所有 6 个点相对锚点 `W`（即相对原点 `(0, 0)`、斜率 `0`）同样严格满足：
   `extraSlopeInt i ^ 2 < 10 ^ 22 * (extraZIntX i ^ 2 + extraZIntY i ^ 2)`。
3. 因此**没有任何一对 `extra` 点违规**（无需 `Four` 阻挡）：对任意 `p : Plan` 与任意 `W : Set P`，
   均有
   - `extra_tiles : Tiles p.built W (range p.extra) (range p.extra)`
   - `extra_tiles_pool : Tiles p.built p.pool (range p.extra) (range p.extra)`
   - `extra_tiles_K : Tiles p.built p.built.K (range p.extra) (range p.extra)`
   - `extra_tiles_exitSite : Tiles p.built W (range p.extra) {p.exitSite}`
4. 同时提供真实隶属证明与可复用工具：
   - `extra_mem_inner`、`extra_mem_unit`、`extra_ground_sub_pool`、`pool_sub_built_K`、`extra_ground_sub_K`
   - `tiles_mono_witness`、`extra_fst_injective`、`four_scale_translate`。

零 `sorry`、零 `admit`、零 `native_decide`、零自定义公理。
-/

open Real Set Filter Topology DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open scoped RealInnerProductSpace Classical

namespace DT.Lean23K

noncomputable section

/-! ## 第一部分：精确整数表示与无损桥接 -/

/-- `extraZ i` 横坐标乘以 `10 ^ 6` 的精确整数值。 -/
def extraZIntX (i : Fin 6) : ℤ :=
  match i with
  | ⟨0, _⟩ => 1125559
  | ⟨1, _⟩ => 1962016
  | ⟨2, _⟩ => 2591740
  | ⟨3, _⟩ => 3333759
  | ⟨4, _⟩ => 751379
  | ⟨5, _⟩ => 6000000

/-- `extraZ i` 纵坐标乘以 `10 ^ 6` 的精确整数值。 -/
def extraZIntY (i : Fin 6) : ℤ :=
  match i with
  | ⟨0, _⟩ => 475346
  | ⟨1, _⟩ => -124644
  | ⟨2, _⟩ => 751475
  | ⟨3, _⟩ => -1292054
  | ⟨4, _⟩ => 321784
  | ⟨5, _⟩ => 120000

/-- `extraSlope i` 乘以 `10 ^ 17` 的精确整数值。 -/
def extraSlopeInt (i : Fin 6) : ℤ :=
  match i with
  | ⟨0, _⟩ => 83272869230044190
  | ⟨1, _⟩ => 10015251545373012
  | ⟨2, _⟩ => 54009007016004810
  | ⟨3, _⟩ => -163315539403689500
  | ⟨4, _⟩ => 42841802647133420
  | ⟨5, _⟩ => -146896799257537740

private lemma extraZ_apply_zero (i : Fin 6) :
    extraZ i 0 = (extraZIntX i : ℝ) / (10 ^ 6 : ℝ) := by
  fin_cases i <;> simp [extraZ, extraZIntX, vec2] <;> norm_num

private lemma extraZ_apply_one (i : Fin 6) :
    extraZ i 1 = (extraZIntY i : ℝ) / (10 ^ 6 : ℝ) := by
  fin_cases i <;> simp [extraZ, extraZIntY, vec2] <;> norm_num

private lemma extraSlope_eq (i : Fin 6) :
    extraSlope i = (extraSlopeInt i : ℝ) / (10 ^ 17 : ℝ) := by
  fin_cases i <;> simp [extraSlope, extraSlopeInt] <;> norm_num

private lemma dist_sq_eq (u v : P) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [dist_eq_norm, norm2]
  simp only [PiLp.sub_apply]
  ring

/-! ## 第二部分：纯整数严格比较 -/

/-- 对任意两个不同下标 `i, j : Fin 6`，精确整数严格不等式：
    `|Δslope|² < Δx² + Δy²`（通分至共同分母 `10 ^ 34`）。 -/
theorem extra_pair_int_strict (i j : Fin 6) (hne : i ≠ j) :
    (extraSlopeInt j - extraSlopeInt i) ^ 2 <
      (10 ^ 22 : ℤ) * ((extraZIntX j - extraZIntX i) ^ 2 + (extraZIntY j - extraZIntY i) ^ 2) := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hne
  · norm_num [extraSlopeInt, extraZIntX, extraZIntY]
  · norm_num [extraSlopeInt, extraZIntX, extraZIntY]
  · norm_num [extraSlopeInt, extraZIntX, extraZIntY]
  · norm_num [extraSlopeInt, extraZIntX, extraZIntY]
  · norm_num [extraSlopeInt, extraZIntX, extraZIntY]
  · norm_num [extraSlopeInt, extraZIntX, extraZIntY]
  · exact absurd rfl hne
  · norm_num [extraSlopeInt, extraZIntX, extraZIntY]
  · norm_num [extraSlopeInt, extraZIntX, extraZIntY]
  · norm_num [extraSlopeInt, extraZIntX, extraZIntY]
  · norm_num [extraSlopeInt, extraZIntX, extraZIntY]
  · norm_num [extraSlopeInt, extraZIntX, extraZIntY]
  · norm_num [extraSlopeInt, extraZIntX, extraZIntY]
  · exact absurd rfl hne
  · norm_num [extraSlopeInt, extraZIntX, extraZIntY]
  · norm_num [extraSlopeInt, extraZIntX, extraZIntY]
  · norm_num [extraSlopeInt, extraZIntX, extraZIntY]
  · norm_num [extraSlopeInt, extraZIntX, extraZIntY]
  · norm_num [extraSlopeInt, extraZIntX, extraZIntY]
  · norm_num [extraSlopeInt, extraZIntX, extraZIntY]
  · exact absurd rfl hne
  · norm_num [extraSlopeInt, extraZIntX, extraZIntY]
  · norm_num [extraSlopeInt, extraZIntX, extraZIntY]
  · norm_num [extraSlopeInt, extraZIntX, extraZIntY]
  · norm_num [extraSlopeInt, extraZIntX, extraZIntY]
  · norm_num [extraSlopeInt, extraZIntX, extraZIntY]
  · norm_num [extraSlopeInt, extraZIntX, extraZIntY]
  · exact absurd rfl hne
  · norm_num [extraSlopeInt, extraZIntX, extraZIntY]
  · norm_num [extraSlopeInt, extraZIntX, extraZIntY]
  · norm_num [extraSlopeInt, extraZIntX, extraZIntY]
  · norm_num [extraSlopeInt, extraZIntX, extraZIntY]
  · norm_num [extraSlopeInt, extraZIntX, extraZIntY]
  · norm_num [extraSlopeInt, extraZIntX, extraZIntY]
  · exact absurd rfl hne

/-- 对全部 6 个 `extra` 点相对锚点 `W`（即 `extraZ` 相对原点、斜率 `0`），
    精确整数严格不等式成立。 -/
theorem extra_origin_int_strict (i : Fin 6) :
    extraSlopeInt i ^ 2 <
      (10 ^ 22 : ℤ) * (extraZIntX i ^ 2 + extraZIntY i ^ 2) := by
  fin_cases i <;> norm_num [extraSlopeInt, extraZIntX, extraZIntY]

/-! ## 第三部分：实数距离与斜率差不等式 -/

theorem extraZ_pair_strict {i j : Fin 6} (hne : i ≠ j) :
    |extraSlope j - extraSlope i| < dist (extraZ i) (extraZ j) := by
  have hint :
      ((extraSlopeInt j - extraSlopeInt i : ℤ) : ℝ) ^ 2 <
        ((10 ^ 22 : ℤ) : ℝ) *
          (((extraZIntX j - extraZIntX i : ℤ) : ℝ) ^ 2 +
            ((extraZIntY j - extraZIntY i : ℤ) : ℝ) ^ 2) := by
    exact_mod_cast extra_pair_int_strict i j hne
  have hsq : |extraSlope j - extraSlope i| ^ 2 < dist (extraZ i) (extraZ j) ^ 2 := by
    rw [sq_abs, dist_sq_eq, extraSlope_eq, extraSlope_eq,
      extraZ_apply_zero, extraZ_apply_zero, extraZ_apply_one, extraZ_apply_one]
    push_cast at hint
    have hd : (0 : ℝ) < (10 : ℝ) ^ 34 := by norm_num
    have hL : ((extraSlopeInt j : ℝ) / 10 ^ 17 - (extraSlopeInt i : ℝ) / 10 ^ 17) ^ 2 =
        ((extraSlopeInt j : ℝ) - (extraSlopeInt i : ℝ)) ^ 2 / 10 ^ 34 := by ring
    have hR : ((extraZIntX i : ℝ) / 10 ^ 6 - (extraZIntX j : ℝ) / 10 ^ 6) ^ 2 +
        ((extraZIntY i : ℝ) / 10 ^ 6 - (extraZIntY j : ℝ) / 10 ^ 6) ^ 2 =
        ((10 : ℝ) ^ 22 * (((extraZIntX j : ℝ) - (extraZIntX i : ℝ)) ^ 2 +
          ((extraZIntY j : ℝ) - (extraZIntY i : ℝ)) ^ 2)) / 10 ^ 34 := by ring
    rw [hL, hR]
    apply div_lt_div_of_pos_right _ hd
    norm_num at hint ⊢
    exact hint
  nlinarith [abs_nonneg (extraSlope j - extraSlope i), dist_nonneg (x := extraZ i) (y := extraZ j)]

theorem extraZ_pair_le (i j : Fin 6) :
    |extraSlope j - extraSlope i| ≤ dist (extraZ i) (extraZ j) := by
  by_cases h : i = j
  · subst h; simp
  · exact (extraZ_pair_strict h).le

theorem extraZ_origin_strict (i : Fin 6) :
    |extraSlope i| < dist (extraZ i) (0 : P) := by
  have hint :
      ((extraSlopeInt i : ℤ) : ℝ) ^ 2 <
        ((10 ^ 22 : ℤ) : ℝ) *
          (((extraZIntX i : ℤ) : ℝ) ^ 2 + ((extraZIntY i : ℤ) : ℝ) ^ 2) := by
    exact_mod_cast extra_origin_int_strict i
  have hsq : |extraSlope i| ^ 2 < dist (extraZ i) (0 : P) ^ 2 := by
    rw [sq_abs, dist_sq_eq, extraSlope_eq, extraZ_apply_zero, extraZ_apply_one]
    simp only [PiLp.zero_apply, sub_zero]
    push_cast at hint
    have hd : (0 : ℝ) < (10 : ℝ) ^ 34 := by norm_num
    have hL : ((extraSlopeInt i : ℝ) / 10 ^ 17) ^ 2 =
        (extraSlopeInt i : ℝ) ^ 2 / 10 ^ 34 := by ring
    have hR : ((extraZIntX i : ℝ) / 10 ^ 6) ^ 2 + ((extraZIntY i : ℝ) / 10 ^ 6) ^ 2 =
        ((10 : ℝ) ^ 22 * ((extraZIntX i : ℝ) ^ 2 + (extraZIntY i : ℝ) ^ 2)) / 10 ^ 34 := by ring
    rw [hL, hR]
    apply div_lt_div_of_pos_right _ hd
    norm_num at hint ⊢
    exact hint
  nlinarith [abs_nonneg (extraSlope i), dist_nonneg (x := extraZ i) (y := (0 : P))]

/-! ## 第四部分：缩放到任意 `p : Plan` 与主定理 `Tiles` -/

lemma plan_m_pos (p : Plan) : 0 < p.m := by
  have hm := p.built.hm_lo
  change 0.000758 < p.m at hm
  linarith

theorem extra_dist (p : Plan) (i j : Fin 6) :
    dist (p.extra i).1 (p.extra j).1 = p.m * dist (extraZ i) (extraZ j) := by
  have hm : 0 < p.m := plan_m_pos p
  change dist (p.W + p.m • extraZ i) (p.W + p.m • extraZ j) = _
  rw [dist_add_left, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hm,
    ← dist_eq_norm]

theorem extra_label_diff (p : Plan) (i j : Fin 6) :
    |(p.extra j).2 - (p.extra i).2| = p.m * |extraSlope j - extraSlope i| := by
  have hm : 0 < p.m := plan_m_pos p
  change |(p.hw + p.m * extraSlope j) - (p.hw + p.m * extraSlope i)| = _
  have h : (p.hw + p.m * extraSlope j) - (p.hw + p.m * extraSlope i) =
      p.m * (extraSlope j - extraSlope i) := by ring
  rw [h, abs_mul, abs_of_pos hm]

theorem extra_label_lt_dist (p : Plan) {i j : Fin 6} (hne : i ≠ j) :
    |(p.extra j).2 - (p.extra i).2| < dist (p.extra i).1 (p.extra j).1 := by
  rw [extra_label_diff, extra_dist]
  exact mul_lt_mul_of_pos_left (extraZ_pair_strict hne) (plan_m_pos p)

theorem extra_label_le_dist (p : Plan) (i j : Fin 6) :
    |(p.extra j).2 - (p.extra i).2| ≤ dist (p.extra i).1 (p.extra j).1 := by
  rw [extra_label_diff, extra_dist]
  exact mul_le_mul_of_nonneg_left (extraZ_pair_le i j) (plan_m_pos p).le

theorem extra_fst_injective (p : Plan) :
    Function.Injective (fun i : Fin 6 => (p.extra i).1) := by
  intro i j heq
  dsimp only at heq
  by_contra hne
  have hlt := extra_label_lt_dist p hne
  rw [heq, dist_self] at hlt
  linarith [abs_nonneg ((p.extra j).2 - (p.extra i).2)]

/-- 支撑集合单调性：更大的挡点集 `W₂ ⊇ W₁` 蕴含更弱的支持关系，因而保留 `Tiles`。 -/
theorem tiles_mono_witness {D : RealConfigJointData} {W₁ W₂ : Set P} {A B : Part}
    (hsub : W₁ ⊆ W₂) (h : Tiles D W₁ A B) : Tiles D W₂ A B := by
  intro x hx y hy s v hsup hgap
  exact h x hx y hy s v ⟨hsup.1, hsup.2.1, hsup.2.2.1, fun z hz => hsup.2.2.2 z (hsub hz)⟩ hgap

/-- 任意两站点若满足 `|y.2 - x.2| ≤ dist x.1 y.1`，则对任意 `D, W` 均自动满足 `Agrees`。 -/
lemma agrees_of_label_le_dist {D : RealConfigJointData} {W : Set P} {x y : Site}
    (hle : |y.2 - x.2| ≤ dist x.1 y.1) : Agrees D W x y :=
  fun _ _ _ hlt => False.elim (not_lt_of_ge hle hlt)

/-- **K 组主定理（任意挡点集 `W`）**：
    对任意 `p : Plan` 与任意 `W : Set P`，`Tiles p.built W (range p.extra) (range p.extra)` 成立。 -/
theorem extra_tiles (p : Plan) (W : Set P) :
    Tiles p.built W (range p.extra) (range p.extra) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  exact agrees_of_label_le_dist (extra_label_le_dist p i j)

/-- 特化到 `W = p.pool`。 -/
theorem extra_tiles_pool (p : Plan) :
    Tiles p.built p.pool (range p.extra) (range p.extra) :=
  extra_tiles p p.pool

/-- 特化到 `W = p.built.K`。 -/
theorem extra_tiles_K (p : Plan) :
    Tiles p.built p.built.K (range p.extra) (range p.extra) :=
  extra_tiles p p.built.K

/-- 附加结论：`range p.extra` 与锚点 `p.exitSite = (p.W, p.hw)` 亦对任意 `W` 满足 `Tiles`。 -/
theorem extra_tiles_exitSite (p : Plan) (W : Set P) :
    Tiles p.built W (range p.extra) {p.exitSite} := by
  rintro _ ⟨i, rfl⟩ _ rfl
  apply agrees_of_label_le_dist
  have hm : 0 < p.m := plan_m_pos p
  have hd : dist (p.extra i).1 p.exitSite.1 = p.m * dist (extraZ i) (0 : P) := by
    change dist (p.W + p.m • extraZ i) p.W = _
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hm,
      dist_zero_right]
  have hs : |p.exitSite.2 - (p.extra i).2| = p.m * |extraSlope i| := by
    change |p.hw - (p.hw + p.m * extraSlope i)| = _
    rw [show p.hw - (p.hw + p.m * extraSlope i) = -(p.m * extraSlope i) by ring,
      abs_neg, abs_mul, abs_of_pos hm]
  rw [hd, hs]
  exact mul_le_mul_of_nonneg_left (extraZ_origin_strict i).le hm.le

/-! ## 第五部分：真实隶属证明与 `Four` 相似不变性工具 -/

theorem extra_mem_inner (p : Plan) (i : Fin 6) : p.extra i ∈ p.inner :=
  Or.inr ⟨i, rfl⟩

theorem extra_mem_unit (p : Plan) (i : Fin 6) : p.extra i ∈ p.unit :=
  Or.inr (extra_mem_inner p i)

theorem extra_ground_sub_pool (p : Plan) : ground (range p.extra) ⊆ p.pool := by
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  left
  refine mem_iUnion.mpr ⟨0, ?_⟩
  rw [Plan.pt, simIter_zero_image]
  exact ⟨p.extra i, extra_mem_unit p i, rfl⟩

theorem pool_sub_built_K (p : Plan) : p.pool ⊆ p.built.K :=
  rightPool_sub_K p.built

theorem extra_ground_sub_K (p : Plan) : ground (range p.extra) ⊆ p.built.K :=
  (extra_ground_sub_pool p).trans (pool_sub_built_K p)

private lemma turn_translate_scale (o : P) (m : ℝ) (p q a : P) :
    turn (o + m • p) (o + m • q) (o + m • a) = m ^ 2 * turn p q a := by
  simp only [turn, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma inc_translate_scale (o : P) (m : ℝ) (p q a b : P) :
    inc (o + m • p) (o + m • q) (o + m • a) (o + m • b) = m ^ 4 * inc p q a b := by
  simp only [inc, norm2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, turn]
  ring

/-- `Four` 在正相似变换 `x ↦ o + m • x`（`0 < m`）下保持不变，
    可供其他分组用偏移规范坐标验证 `Four` 阻挡。 -/
theorem four_translate_scale {K : Set P} {o : P} {m : ℝ} {p q a b : P}
    (hm : 0 < m)
    (ha : o + m • a ∈ K) (hb : o + m • b ∈ K)
    (hta : 0 < turn p q a) (htb : turn p q b < 0) (hinc : inc p q a b < 0) :
    Four K (o + m • p) (o + m • q) := by
  refine ⟨o + m • a, ha, o + m • b, hb, ?_, ?_, ?_⟩
  · rw [turn_translate_scale]; exact mul_pos (pow_pos hm 2) hta
  · rw [turn_translate_scale]; exact mul_neg_of_pos_of_neg (pow_pos hm 2) htb
  · rw [inc_translate_scale]; exact mul_neg_of_pos_of_neg (pow_pos hm 4) hinc

/-! ## 公理审计 -/

#print axioms extra_pair_int_strict
#print axioms extra_origin_int_strict
#print axioms extraZ_pair_strict
#print axioms extraZ_pair_le
#print axioms extraZ_origin_strict
#print axioms extra_dist
#print axioms extra_label_diff
#print axioms extra_label_lt_dist
#print axioms extra_label_le_dist
#print axioms extra_fst_injective
#print axioms tiles_mono_witness
#print axioms extra_tiles
#print axioms extra_tiles_pool
#print axioms extra_tiles_K
#print axioms extra_tiles_exitSite
#print axioms extra_mem_inner
#print axioms extra_mem_unit
#print axioms extra_ground_sub_pool
#print axioms pool_sub_built_K
#print axioms extra_ground_sub_K
#print axioms four_translate_scale

end

end DT.Lean23K
