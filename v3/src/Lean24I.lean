import Lean23M
import Lean23N

/-!
# Lean24I：外保护射线 `p.rz` 对 `p.rc / p.rb / p.rt / p.ru` 的完整 `Tiles` 证明

命名空间：`DT.Lean24I`
依赖：`import Lean23M`、`import Lean23N`

本模块对任意 `p : Plan`（无额外假设）完整闭合 `p.rz` 对其余四条外保护射线 `p.rc`、`p.rb`、`p.rt`、`p.ru` 的 `Tiles` 关系：

1. **`tiles_rz_rc_any` / `tiles_rz_rc` / `tiles_rz_rc_pool`**：
   对任意障碍集 `W : Set P`（包括 `p.built.K` 与 `p.pool`），成立 `Tiles p.built W p.rz p.rc`。
   证明：取单位向量 `u = (sin p.X, cos p.X)`。利用 `cos p.X = p.X`、`0 ≤ coeffC j ≤ 0.32 < sin (0.21 + p.X)` 及 Cauchy-Schwarz 不等式，一次性覆盖两射线的基点与全部无穷尾部：
   `|y.2 - x.2| = 2 p.X + t · coeffC j ≤ 2 p.X + s · p.X + t · sin (0.21 + p.X) = ⟪y.1 - x.1, u⟫ ≤ dist x.1 y.1`。

2. **射线参数化双线性/双二次 Bernstein 阻挡检查器（`checkRayFourZ`）**：
   设 `p(u) = (0, -1 - s · u)`、`q(v) = q₀ + v · d`（`u, v ∈ [0, 1]`）：
   - `turn (p(u)) (q(v)) a` 对 `(u, v)` 双线性，4 个角点同号即对全体 `(u, v) ∈ [0, 1]²` 同号；
   - `inc (p(u)) (q(v)) a b` 对 `(u, v)` 至多双二次（且 `u² v²` 项恒为零），用 Laplace 展开化为 9 个幂基系数再转为 9 个 Bernstein 系数（乘 4 消去分母），全部严格为负即对全体 `(u, v) ∈ [0, 1]²` 成立 `inc < 0`。
   不需对两射线做任何分段，直接覆盖两射线基点与全部无穷尾部。

3. **`tiles_rz_rb` / `tiles_rz_rt` / `tiles_rz_ru`**（及对称版本 `tiles_rc_rz` / `tiles_rb_rz` / `tiles_rt_rz` / `tiles_ru_rz`）：
   全部使用真实核心站点 `a = p.s.rail 1 p.H ∈ p.built.K` 与 `b = p.s.rail (-1) p.H ∈ p.built.K` 作为统一挡点对，在 `p.built.K` 下一次性闭合 `Tiles`。

零 `sorry`、零 `admit`、零 `native_decide`、零自定义公理。
-/

open Real Set Filter Topology DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23M DT.Lean23N
open scoped RealInnerProductSpace Classical

namespace DT.Lean24I
noncomputable section

set_option maxRecDepth 4096

/-! ## 1. 通用工具：射线参数化、`Tiles` 对称性与挡点归属 -/

/-- 若 `∀ x ∈ A, ∀ y ∈ B, |y.2 - x.2| ≤ dist x.1 y.1`，则双向均成立 `Tiles`。 -/
lemma tiles_of_dist_ge {D : RealConfigJointData} {W : Set P} {A B : Part}
    (h : ∀ x ∈ A, ∀ y ∈ B, |y.2 - x.2| ≤ dist x.1 y.1) :
    Tiles D W A B ∧ Tiles D W B A :=
  ⟨fun x hx y hy => agrees_of_dist_ge (h x hx y hy),
   fun y hy x hx => agrees_of_dist_ge (by rw [dist_comm, abs_sub_comm]; exact h x hx y hy)⟩

/-- `Four` 在两端点对称：交换 `p, q` 同时交换两挡点 `a, b`，`turn` 与 `inc` 均保持原符号。 -/
lemma four_symm {K : Set P} {p q : P} (h : Four K p q) : Four K q p := by
  obtain ⟨a, ha, b, hb, ta, tb, det⟩ := h
  refine ⟨b, hb, a, ha, ?_, ?_, ?_⟩
  · unfold DT.turn at tb ⊢; linarith
  · unfold DT.turn at ta ⊢; linarith
  · unfold DT.inc DT.turn at det ⊢
    rw [norm2, norm2, norm2, norm2] at det ⊢
    linarith

/-- 若 `∀ x ∈ A, ∀ y ∈ B, Four W x.1 y.1`，则双向均成立 `Tiles`。 -/
lemma tiles_of_four {D : RealConfigJointData} {W : Set P} {A B : Part}
    (h : ∀ x ∈ A, ∀ y ∈ B, Four W x.1 y.1) :
    Tiles D W A B ∧ Tiles D W B A :=
  ⟨fun x hx y hy => agrees_of_four (h x hx y hy),
   fun y hy x hx => agrees_of_four (four_symm (h x hx y hy))⟩

/-- `Plan.rz` 上任意站点具有形式 `((0, -1 - s), 0)`，其中 `0 ≤ s ≤ 0.18`。 -/
lemma mem_rz_param {x : Site} (hx : x ∈ Plan.rz) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 0.18 ∧ x.1 0 = 0 ∧ x.1 1 = -1 - s ∧ x.2 = 0 := by
  have hunit : unitVec (-(π / 2)) = vec2 0 (-1) := by
    apply PiLp.ext; intro i; fin_cases i <;> simp [unitVec, vec2, Real.cos_neg, Real.sin_neg]
  rcases hx with rfl | ⟨i, rfl⟩
  · exact ⟨0, le_rfl, by norm_num, by simp [centralZ, vec2], by simp [centralZ, vec2], rfl⟩
  · refine ⟨0.18 * ((1.18 : ℝ) ^ i)⁻¹, ?_, ?_, ?_, ?_, by simp [DT.Layer20.guard]⟩
    · positivity
    · have h1 : (1 : ℝ) ≤ (1.18 : ℝ) ^ i := one_le_pow₀ (by norm_num)
      have h2 : ((1.18 : ℝ) ^ i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
      linarith
    · simp [DT.Layer20.guard, guardRayPt, hunit, centralZ, vec2]
    · simp [DT.Layer20.guard, guardRayPt, hunit, centralZ, vec2]; ring

/-- 任意射线 `ray q θ w σ`（`0 ≤ w`）上任意点均满足 `y.1 = q.1 + t • unitVec θ`、`0 ≤ t ≤ w`。 -/
lemma mem_ray_param {q : Site} {θ w : ℝ} {σ : ℕ → ℝ} (hw : 0 ≤ w)
    {y : Site} (hy : y ∈ ray q θ w σ) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ w ∧
      y.1 0 = q.1 0 + t * cos θ ∧ y.1 1 = q.1 1 + t * sin θ ∧
      (y.2 = q.2 ∨ ∃ i : ℕ, t = w * ((1.18 : ℝ) ^ i)⁻¹ ∧ y.2 = q.2 + t * σ i) := by
  rcases hy with rfl | ⟨i, rfl⟩
  · exact ⟨0, le_rfl, hw, by simp, by simp, Or.inl rfl⟩
  · have h1 : (1 : ℝ) ≤ (1.18 : ℝ) ^ i := one_le_pow₀ (by norm_num)
    have h2 : ((1.18 : ℝ) ^ i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    refine ⟨w * ((1.18 : ℝ) ^ i)⁻¹, mul_nonneg hw (inv_nonneg.mpr (by linarith)),
      by nlinarith,
      by simp [DT.Layer20.guard, guardRayPt, unitVec],
      by simp [DT.Layer20.guard, guardRayPt, unitVec],
      Or.inr ⟨i, rfl, rfl⟩⟩

/-- `p.H ∈ Icc (-p.X) p.G`。 -/
lemma H_mem_Icc (p : Plan) : p.H ∈ Icc (-p.X) p.G := by
  have hg := (goodH p).1
  have hH_hi : p.H ≤ (intervalH.hi : ℝ) / SR := (goodH p).2.2.2
  have hG_lo : (intervalG.lo : ℝ) / SR ≤ p.G := (goodG p).2.2.1
  have hcmp : (intervalH.hi : ℝ) / SR ≤ (intervalG.lo : ℝ) / SR :=
    div_le_div_of_nonneg_right (by exact_mod_cast (by decide : intervalH.hi ≤ intervalG.lo)) SR_pos.le
  exact ⟨hg.1, (hH_hi.trans hcmp).trans hG_lo⟩

/-- 核心挡点归属：`p.s.rail 1 p.H ∈ p.built.K` 与 `p.s.rail (-1) p.H ∈ p.built.K`。 -/
lemma railH_mem_K (p : Plan) :
    p.s.rail 1 p.H ∈ p.built.K ∧ p.s.rail (-1) p.H ∈ p.built.K := by
  have hH := H_mem_Icc p
  constructor
  · exact Or.inl (Or.inl (Or.inl ⟨(p.s.rail 1 p.H, p.u p.H),
      Or.inl (Or.inl (Or.inr ⟨p.H, hH, rfl⟩)), rfl⟩))
  · exact Or.inl (Or.inl (Or.inl ⟨(p.s.rail (-1) p.H, p.v p.H),
      Or.inl (Or.inr ⟨p.H, hH, rfl⟩), rfl⟩))

/-! ## 2. `p.rz` 对 `p.rc`：单位向量投影（Cauchy-Schwarz）全覆盖 -/

/-- `coeffC n ∈ [0, 0.32]` 对所有 `n : ℕ` 成立。 -/
lemma coeffC_bounds (n : ℕ) : 0 ≤ coeffC n ∧ coeffC n ≤ 0.32 := by
  unfold coeffC
  have hm : min n 45 < 46 := by omega
  generalize min n 45 = k at hm ⊢
  interval_cases k <;> norm_num

/-- `0.32 ≤ sin (0.21 + p.X)`。 -/
lemma sin_rc_dir_ge (p : Plan) : (0.32 : ℝ) ≤ sin (0.21 + p.X) := by
  have hX : XIv.mem p.X := dottie_X_tight p.ideal.sel.a.hx p.pars.hcosX
  have h021 : (Iv.ofIntScaled (21 * 10 ^ 18)).mem (0.21 : ℝ) := by
    simp only [Iv.mem, Iv.ofIntScaled]; norm_num [SR, S]
  have hsum : ((Iv.ofIntScaled (21 * 10 ^ 18)).add XIv).mem (0.21 + p.X) := Iv.mem_add h021 hX
  have hnn : 0 ≤ 0.21 + p.X := by linarith [p.pars.hX_pos]
  have hsin := Iv.mem_sinMacPos hnn hsum
  have hlo : (32 * 10 ^ 18 : ℤ) ≤ (Iv.sinMacPos ((Iv.ofIntScaled (21 * 10 ^ 18)).add XIv)).lo := by
    decide
  have h1 : (0.32 : ℝ) ≤ ((Iv.sinMacPos ((Iv.ofIntScaled (21 * 10 ^ 18)).add XIv)).lo : ℝ) / SR :=
    (by norm_num [SR, S] : (0.32 : ℝ) ≤ ((32 * 10 ^ 18 : ℤ) : ℝ) / SR).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hlo) SR_pos.le)
  exact h1.trans hsin.1

/-- `Plan.rz` 对 `p.rc` 任意点对均满足 `|y.2 - x.2| ≤ dist x.1 y.1`（基点处取等号）。 -/
theorem rz_rc_dist_ge (p : Plan) {x y : Site} (hx : x ∈ Plan.rz) (hy : y ∈ p.rc) :
    |y.2 - x.2| ≤ dist x.1 y.1 := by
  obtain ⟨s, hs0, _, hx0, hx1, hx2⟩ := mem_rz_param hx
  obtain ⟨t, ht0, _, hy0, hy1, hyt⟩ := mem_ray_param (by norm_num : (0 : ℝ) ≤ 0.04) hy
  have hC0 : (centralC p.X) 0 = sin (2 * p.X) := by
    simp [centralC, unitVec, Real.cos_pi_div_two_sub]
  have hC1 : (centralC p.X) 1 = cos (2 * p.X) := by
    simp [centralC, unitVec, Real.sin_pi_div_two_sub]
  rw [hC0] at hy0; rw [hC1] at hy1
  have hdh_bounds : 0 ≤ y.2 - x.2 ∧ y.2 - x.2 ≤ 2 * p.X + 0.32 * t := by
    rw [hx2, sub_zero]
    rcases hyt with hbase | ⟨i, rfl, hval⟩
    · rw [hbase]
      exact ⟨by linarith [p.pars.hX_pos], by linarith⟩
    · rw [hval]
      obtain ⟨hc0, hc1⟩ := coeffC_bounds i
      exact ⟨by nlinarith [p.pars.hX_pos], by nlinarith⟩
  rw [abs_of_nonneg hdh_bounds.1]
  have hsin_ge := sin_rc_dir_ge p
  have hcosX : cos p.X = p.X := p.pars.hcosX
  -- Cauchy-Schwarz: ⟨y.1 - x.1, u⟩ ≤ ‖y.1 - x.1‖ = dist x.1 y.1
  let u : P := vec2 (sin p.X) (cos p.X)
  have hu0 : u 0 = sin p.X := by simp [u, vec2]
  have hu1 : u 1 = cos p.X := by simp [u, vec2]
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [norm2, hu0, hu1]; nlinarith [Real.sin_sq_add_cos_sq p.X]
    nlinarith [norm_nonneg u]
  have hcs : ⟪u, y.1 - x.1⟫ ≤ dist x.1 y.1 := by
    calc ⟪u, y.1 - x.1⟫
        ≤ ‖u‖ * ‖y.1 - x.1‖ := real_inner_le_norm u (y.1 - x.1)
      _ = ‖y.1 - x.1‖ := by rw [hu_norm, one_mul]
      _ = dist x.1 y.1 := by rw [dist_comm, dist_eq_norm]
  have hinner_eq : ⟪u, y.1 - x.1⟫ = 2 * p.X + s * p.X + t * sin (0.21 + p.X) := by
    rw [dot2, hu0, hu1]
    simp only [PiLp.sub_apply, hy0, hy1, hx0, hx1]
    rw [Real.sin_two_mul, Real.cos_two_mul, Real.sin_add]
    have hsc := Real.sin_sq_add_cos_sq p.X
    nlinarith [hcosX]
  calc y.2 - x.2
      ≤ 2 * p.X + 0.32 * t := hdh_bounds.2
    _ ≤ 2 * p.X + s * p.X + t * sin (0.21 + p.X) := by nlinarith [p.pars.hX_pos]
    _ = ⟪u, y.1 - x.1⟫ := hinner_eq.symm
    _ ≤ dist x.1 y.1 := hcs

/-- 主定理（任意障碍集）：`Tiles p.built W Plan.rz p.rc`。 -/
theorem tiles_rz_rc_any (p : Plan) (W : Set P) : Tiles p.built W Plan.rz p.rc :=
  (tiles_of_dist_ge (fun _ hx _ hy => rz_rc_dist_ge p hx hy)).1

/-- 主定理：`Tiles p.built p.built.K Plan.rz p.rc`。 -/
theorem tiles_rz_rc (p : Plan) : Tiles p.built p.built.K Plan.rz p.rc :=
  tiles_rz_rc_any p p.built.K

/-- 推论：`Tiles p.built p.pool Plan.rz p.rc`。 -/
theorem tiles_rz_rc_pool (p : Plan) : Tiles p.built p.pool Plan.rz p.rc :=
  tiles_rz_rc_any p p.pool

/-- 对称推论：`Tiles p.built p.built.K p.rc Plan.rz`。 -/
theorem tiles_rc_rz (p : Plan) : Tiles p.built p.built.K p.rc Plan.rz :=
  (tiles_of_dist_ge (fun _ hx _ hy => rz_rc_dist_ge p hx hy)).2

/-! ## 3. 射线参数化 3×3 Bernstein `Four` 阻挡检查器（基于 `DT.Lean23N.ZIv`） -/

/-- `ZIv` 整数标量乘。 -/
def zsc (k : ℤ) (I : ZIv) : ZIv :=
  if 0 ≤ k then ⟨k * I.lo, k * I.hi⟩ else ⟨k * I.hi, k * I.lo⟩

lemma zsc_mem {k : ℤ} {I : ZIv} {x : ℝ} (hx : I.mem x) :
    (zsc k I).mem ((k : ℝ) * x) := by
  unfold zsc
  split_ifs with hk
  · have hkr : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact ⟨by push_cast; exact mul_le_mul_of_nonneg_left hx.1 hkr,
           by push_cast; exact mul_le_mul_of_nonneg_left hx.2 hkr⟩
  · have hkr : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hk)
    exact ⟨by push_cast; exact mul_le_mul_of_nonpos_left hx.2 hkr,
           by push_cast; exact mul_le_mul_of_nonpos_left hx.1 hkr⟩

/-- 4 倍 `3×3` Bernstein 系数（输入均相对于原点 `p₀ = (0, -1)` 缩放 `SR` 倍；输出缩放 `SR⁴` 倍）。 -/
def bern4IncZ (s qx qy dx dy ax ay bx by2 : ZIv) :
    List ZIv :=
  let na := ax.sq.add ay.sq
  let nb := bx.sq.add by2.sq
  let nq0 := qx.sq.add qy.sq
  let qd := (qx.mul dx).add (qy.mul dy)
  let nd := dx.sq.add dy.sq
  let m01 := bx.sub ax
  let m02 := by2.sub ay
  let m03 := nb.sub na
  let m12 := (ax.mul by2).sub (ay.mul bx)
  let m13 := (ax.mul nb).sub (na.mul bx)
  let m23 := (ay.mul nb).sub (na.mul by2)
  let c00 := ((qx.mul m23).sub (qy.mul m13)).add (nq0.mul m12)
  let c01 := ((dx.mul m23).sub (dy.mul m13)).add (zsc 2 (qd.mul m12))
  let c02 := nd.mul m12
  let c10 := s.mul (((zsc (-1) m13).add (qx.mul m03)).sub (nq0.mul m01))
  let c11 := s.mul ((dx.mul m03).sub (zsc 2 (qd.mul m01)))
  let c12 := s.mul (zsc (-1) (nd.mul m01))
  let s2 := s.sq
  let c20 := s2.mul (((zsc (-1) m12).add (qx.mul m02)).sub (qy.mul m01))
  let c21 := s2.mul ((dx.mul m02).sub (dy.mul m01))
  let b00 := zsc 4 c00
  let b01 := (zsc 4 c00).add (zsc 2 c01)
  let b02 := ((zsc 4 c00).add (zsc 4 c01)).add (zsc 4 c02)
  let b10 := (zsc 4 c00).add (zsc 2 c10)
  let b11 := ((zsc 4 c00).add (zsc 2 c10)).add ((zsc 2 c01).add c11)
  let b12 := (((zsc 4 c00).add (zsc 2 c10)).add ((zsc 4 c01).add (zsc 2 c11))).add
    ((zsc 4 c02).add (zsc 2 c12))
  let b20 := ((zsc 4 c00).add (zsc 4 c10)).add (zsc 4 c20)
  let b21 := (((zsc 4 c00).add (zsc 4 c10)).add (zsc 4 c20)).add
    (((zsc 2 c01).add (zsc 2 c11)).add (zsc 2 c21))
  let b22 := (((zsc 4 c00).add (zsc 4 c10)).add (zsc 4 c20)).add
    (((zsc 4 c01).add (zsc 4 c11)).add ((zsc 4 c21).add ((zsc 4 c02).add (zsc 4 c12))))
  [b00, b01, b02, b10, b11, b12, b20, b21, b22]

/-- 4 个角点上的 `turn (0, -s*u) (q0 + v*d) r` 检查。 -/
def turnCornersPosZ (s qx qy dx dy rx ry : ZIv) : Bool :=
  let t00 := (qx.mul ry).sub (qy.mul rx)
  let t01 := ((qx.add dx).mul ry).sub ((qy.add dy).mul rx)
  let t10 := (qx.mul (ry.add s)).sub ((qy.add s).mul rx)
  let t11 := ((qx.add dx).mul (ry.add s)).sub (((qy.add dy).add s).mul rx)
  t00.pos && t01.pos && t10.pos && t11.pos

def turnCornersNegZ (s qx qy dx dy rx ry : ZIv) : Bool :=
  let t00 := (qx.mul ry).sub (qy.mul rx)
  let t01 := ((qx.add dx).mul ry).sub ((qy.add dy).mul rx)
  let t10 := (qx.mul (ry.add s)).sub ((qy.add s).mul rx)
  let t11 := ((qx.add dx).mul (ry.add s)).sub (((qy.add dy).add s).mul rx)
  t00.negB && t01.negB && t10.negB && t11.negB

/-- 完整射线 `Four` 检查器（针对 `u, v ∈ [0, 1]`，零分段）。 -/
def checkRayFourZ (s qx qy dx dy ax ay bx by2 : ZIv) : Bool :=
  turnCornersPosZ s qx qy dx dy ax ay &&
  turnCornersNegZ s qx qy dx dy bx by2 &&
  (bern4IncZ s qx qy dx dy ax ay bx by2).all ZIv.negB

/-- `turn` 双线性凸组合引理：4 个角点严格正（负）⇒ 全体 `(u, v) ∈ [0, 1]²` 严格正（负）。 -/
lemma turn_bilinear_eq_alt (s qx qy dx dy rx ry u v : ℝ) :
    turnRel (qx + v * dx) (qy + v * dy + s * u) rx (ry + s * u) =
      (1 - u) * (1 - v) * turnRel qx qy rx ry +
      (1 - u) * v * turnRel (qx + dx) (qy + dy) rx ry +
      u * (1 - v) * turnRel qx (qy + s) rx (ry + s) +
      u * v * turnRel (qx + dx) (qy + dy + s) rx (ry + s) := by
  unfold turnRel; ring

/-- `inc` 精确 3×3 Bernstein 恒等式（乘 4 消去分母）。 -/
lemma inc_bern4_identity (s qx qy dx dy ax ay bx by2 u v : ℝ) :
    let na := ax ^ 2 + ay ^ 2
    let nb := bx ^ 2 + by2 ^ 2
    let nq0 := qx ^ 2 + qy ^ 2
    let qd := qx * dx + qy * dy
    let nd := dx ^ 2 + dy ^ 2
    let m01 := bx - ax
    let m02 := by2 - ay
    let m03 := nb - na
    let m12 := ax * by2 - ay * bx
    let m13 := ax * nb - na * bx
    let m23 := ay * nb - na * by2
    let c00 := qx * m23 - qy * m13 + nq0 * m12
    let c01 := dx * m23 - dy * m13 + 2 * (qd * m12)
    let c02 := nd * m12
    let c10 := s * (-1 * m13 + qx * m03 - nq0 * m01)
    let c11 := s * (dx * m03 - 2 * (qd * m01))
    let c12 := s * (-1 * (nd * m01))
    let c20 := s ^ 2 * (-1 * m12 + qx * m02 - qy * m01)
    let c21 := s ^ 2 * (dx * m02 - dy * m01)
    let b00 := 4 * c00
    let b01 := 4 * c00 + 2 * c01
    let b02 := 4 * c00 + 4 * c01 + 4 * c02
    let b10 := 4 * c00 + 2 * c10
    let b11 := 4 * c00 + 2 * c10 + (2 * c01 + c11)
    let b12 := 4 * c00 + 2 * c10 + (4 * c01 + 2 * c11) + (4 * c02 + 2 * c12)
    let b20 := 4 * c00 + 4 * c10 + 4 * c20
    let b21 := 4 * c00 + 4 * c10 + 4 * c20 + (2 * c01 + 2 * c11 + 2 * c21)
    let b22 := 4 * c00 + 4 * c10 + 4 * c20 + (4 * c01 + 4 * c11 + (4 * c21 + (4 * c02 + 4 * c12)))
    4 * incRel (qx + v * dx) (qy + v * dy + s * u) ax (ay + s * u) bx (by2 + s * u) =
      (1 - u) ^ 2 * (1 - v) ^ 2 * b00 +
      (1 - u) ^ 2 * (2 * v * (1 - v)) * b01 +
      (1 - u) ^ 2 * v ^ 2 * b02 +
      (2 * u * (1 - u)) * (1 - v) ^ 2 * b10 +
      (2 * u * (1 - u)) * (2 * v * (1 - v)) * b11 +
      (2 * u * (1 - u)) * v ^ 2 * b12 +
      u ^ 2 * (1 - v) ^ 2 * b20 +
      u ^ 2 * (2 * v * (1 - v)) * b21 +
      u ^ 2 * v ^ 2 * b22 := by
  unfold incRel; ring

private lemma pos_convex4 {w1 w2 w3 w4 a1 a2 a3 a4 : ℝ}
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3) (hw4 : 0 ≤ w4)
    (hsum : w1 + w2 + w3 + w4 = 1)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3) (ha4 : 0 < a4) :
    0 < w1 * a1 + w2 * a2 + w3 * a3 + w4 * a4 := by
  let m := min (min a1 a2) (min a3 a4)
  have hm : 0 < m := lt_min (lt_min ha1 ha2) (lt_min ha3 ha4)
  have h1 := mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_left _ _) : m ≤ a1) hw1
  have h2 := mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _) : m ≤ a2) hw2
  have h3 := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _) : m ≤ a3) hw3
  have h4 := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _) : m ≤ a4) hw4
  have hms : (w1 + w2 + w3 + w4) * m = m := by rw [hsum, one_mul]
  linarith

private lemma neg_convex9
    {w0 w1 w2 w3 w4 w5 w6 w7 w8 a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℝ}
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2)
    (hw3 : 0 ≤ w3) (hw4 : 0 ≤ w4) (hw5 : 0 ≤ w5)
    (hw6 : 0 ≤ w6) (hw7 : 0 ≤ w7) (hw8 : 0 ≤ w8)
    (hsum : w0 + w1 + w2 + w3 + w4 + w5 + w6 + w7 + w8 = 1)
    (ha0 : a0 < 0) (ha1 : a1 < 0) (ha2 : a2 < 0)
    (ha3 : a3 < 0) (ha4 : a4 < 0) (ha5 : a5 < 0)
    (ha6 : a6 < 0) (ha7 : a7 < 0) (ha8 : a8 < 0) :
    w0 * a0 + w1 * a1 + w2 * a2 + w3 * a3 + w4 * a4 + w5 * a5 + w6 * a6 + w7 * a7 + w8 * a8 < 0 := by
  let M := max (max (max a0 a1) (max a2 a3)) (max (max (max a4 a5) (max a6 a7)) a8)
  have hM : M < 0 :=
    max_lt (max_lt (max_lt ha0 ha1) (max_lt ha2 ha3))
           (max_lt (max_lt (max_lt ha4 ha5) (max_lt ha6 ha7)) ha8)
  have h0 := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)) : a0 ≤ M) hw0
  have h1 := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)) : a1 ≤ M) hw1
  have h2 := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)) : a2 ≤ M) hw2
  have h3 := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)) : a3 ≤ M) hw3
  have h4 := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))) : a4 ≤ M) hw4
  have h5 := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))) : a5 ≤ M) hw5
  have h6 := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))) : a6 ≤ M) hw6
  have h7 := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))) : a7 ≤ M) hw7
  have h8 := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _) : a8 ≤ M) hw8
  have hMs : (w0 + w1 + w2 + w3 + w4 + w5 + w6 + w7 + w8) * M = M := by rw [hsum, one_mul]
  linarith

/-- `turnCornersPosZ` Soundness。 -/
lemma turnCornersPosZ_sound {sZ qxZ qyZ dxZ dyZ rxZ ryZ : ZIv}
    {s qx qy dx dy rx ry u v : ℝ}
    (hs : sZ.mem s) (hqx : qxZ.mem qx) (hqy : qyZ.mem qy)
    (hdx : dxZ.mem dx) (hdy : dyZ.mem dy) (hrx : rxZ.mem rx) (hry : ryZ.mem ry)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (hok : turnCornersPosZ sZ qxZ qyZ dxZ dyZ rxZ ryZ = true) :
    0 < turnRel (qx + v * dx) (qy + v * dy + s * u) rx (ry + s * u) := by
  unfold turnCornersPosZ at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨h00, h01⟩, h10⟩, h11⟩
  have t00 : 0 < turnRel qx qy rx ry :=
    ZIv.mem.pos ((hqx.mul hry).sub (hqy.mul hrx)) h00
  have t01 : 0 < turnRel (qx + dx) (qy + dy) rx ry :=
    ZIv.mem.pos (((hqx.add hdx).mul hry).sub ((hqy.add hdy).mul hrx)) h01
  have t10 : 0 < turnRel qx (qy + s) rx (ry + s) :=
    ZIv.mem.pos ((hqx.mul (hry.add hs)).sub ((hqy.add hs).mul hrx)) h10
  have t11 : 0 < turnRel (qx + dx) (qy + dy + s) rx (ry + s) :=
    ZIv.mem.pos (((hqx.add hdx).mul (hry.add hs)).sub (((hqy.add hdy).add hs).mul hrx)) h11
  rw [turn_bilinear_eq_alt]
  have hu0 : 0 ≤ 1 - u := by linarith [hu.2]
  have hv0 : 0 ≤ 1 - v := by linarith [hv.2]
  exact pos_convex4 (mul_nonneg hu0 hv0) (mul_nonneg hu0 hv.1)
    (mul_nonneg hu.1 hv0) (mul_nonneg hu.1 hv.1) (by ring) t00 t01 t10 t11

/-- `turnCornersNegZ` Soundness。 -/
lemma turnCornersNegZ_sound {sZ qxZ qyZ dxZ dyZ rxZ ryZ : ZIv}
    {s qx qy dx dy rx ry u v : ℝ}
    (hs : sZ.mem s) (hqx : qxZ.mem qx) (hqy : qyZ.mem qy)
    (hdx : dxZ.mem dx) (hdy : dyZ.mem dy) (hrx : rxZ.mem rx) (hry : ryZ.mem ry)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (hok : turnCornersNegZ sZ qxZ qyZ dxZ dyZ rxZ ryZ = true) :
    turnRel (qx + v * dx) (qy + v * dy + s * u) rx (ry + s * u) < 0 := by
  unfold turnCornersNegZ at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨h00, h01⟩, h10⟩, h11⟩
  have t00 : turnRel qx qy rx ry < 0 :=
    ZIv.mem.negB ((hqx.mul hry).sub (hqy.mul hrx)) h00
  have t01 : turnRel (qx + dx) (qy + dy) rx ry < 0 :=
    ZIv.mem.negB (((hqx.add hdx).mul hry).sub ((hqy.add hdy).mul hrx)) h01
  have t10 : turnRel qx (qy + s) rx (ry + s) < 0 :=
    ZIv.mem.negB ((hqx.mul (hry.add hs)).sub ((hqy.add hs).mul hrx)) h10
  have t11 : turnRel (qx + dx) (qy + dy + s) rx (ry + s) < 0 :=
    ZIv.mem.negB (((hqx.add hdx).mul (hry.add hs)).sub (((hqy.add hdy).add hs).mul hrx)) h11
  rw [turn_bilinear_eq_alt]
  have hu0 : 0 ≤ 1 - u := by linarith [hu.2]
  have hv0 : 0 ≤ 1 - v := by linarith [hv.2]
  have hpos := pos_convex4 (mul_nonneg hu0 hv0) (mul_nonneg hu0 hv.1)
    (mul_nonneg hu.1 hv0) (mul_nonneg hu.1 hv.1) (by ring)
    (neg_pos.mpr t00) (neg_pos.mpr t01) (neg_pos.mpr t10) (neg_pos.mpr t11)
  linarith

/-- `bern4IncZ` Soundness：9 个 Bernstein 系数全负 ⇒ `incRel < 0`。 -/
lemma bern4IncZ_sound {sZ qxZ qyZ dxZ dyZ axZ ayZ bxZ byZ : ZIv}
    {s qx qy dx dy ax ay bx by2 u v : ℝ}
    (hs : sZ.mem s) (hqx : qxZ.mem qx) (hqy : qyZ.mem qy)
    (hdx : dxZ.mem dx) (hdy : dyZ.mem dy)
    (hax : axZ.mem ax) (hay : ayZ.mem ay) (hbx : bxZ.mem bx) (hby : byZ.mem by2)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (hok : (bern4IncZ sZ qxZ qyZ dxZ dyZ axZ ayZ bxZ byZ).all ZIv.negB = true) :
    incRel (qx + v * dx) (qy + v * dy + s * u) ax (ay + s * u) bx (by2 + s * u) < 0 := by
  unfold bern4IncZ at hok
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hok
  rcases hok with ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
  have hna := hax.sq.add hay.sq
  have hnb := hbx.sq.add hby.sq
  have hnq0 := hqx.sq.add hqy.sq
  have hqd := (hqx.mul hdx).add (hqy.mul hdy)
  have hnd := hdx.sq.add hdy.sq
  have hm01 := hbx.sub hax
  have hm02 := hby.sub hay
  have hm03 := hnb.sub hna
  have hm12 := (hax.mul hby).sub (hay.mul hbx)
  have hm13 := (hax.mul hnb).sub (hna.mul hbx)
  have hm23 := (hay.mul hnb).sub (hna.mul hby)
  have hc00 := ((hqx.mul hm23).sub (hqy.mul hm13)).add (hnq0.mul hm12)
  have hc01 := ((hdx.mul hm23).sub (hdy.mul hm13)).add (zsc_mem (k := 2) (hqd.mul hm12))
  have hc02 := hnd.mul hm12
  have hc10 := hs.mul (((zsc_mem (k := -1) hm13).add (hqx.mul hm03)).sub (hnq0.mul hm01))
  have hc11 := hs.mul ((hdx.mul hm03).sub (zsc_mem (k := 2) (hqd.mul hm01)))
  have hc12 := hs.mul (zsc_mem (k := -1) (hnd.mul hm01))
  have hs2 := hs.sq
  have hc20 := hs2.mul (((zsc_mem (k := -1) hm12).add (hqx.mul hm02)).sub (hqy.mul hm01))
  have hc21 := hs2.mul ((hdx.mul hm02).sub (hdy.mul hm01))
  have hb00 := ZIv.mem.negB (zsc_mem (k := 4) hc00) h00
  have hb01 := ZIv.mem.negB ((zsc_mem (k := 4) hc00).add (zsc_mem (k := 2) hc01)) h01
  have hb02 := ZIv.mem.negB (((zsc_mem (k := 4) hc00).add (zsc_mem (k := 4) hc01)).add (zsc_mem (k := 4) hc02)) h02
  have hb10 := ZIv.mem.negB ((zsc_mem (k := 4) hc00).add (zsc_mem (k := 2) hc10)) h10
  have hb11 := ZIv.mem.negB (((zsc_mem (k := 4) hc00).add (zsc_mem (k := 2) hc10)).add ((zsc_mem (k := 2) hc01).add hc11)) h11
  have hb12 := ZIv.mem.negB ((((zsc_mem (k := 4) hc00).add (zsc_mem (k := 2) hc10)).add ((zsc_mem (k := 4) hc01).add (zsc_mem (k := 2) hc11))).add ((zsc_mem (k := 4) hc02).add (zsc_mem (k := 2) hc12))) h12
  have hb20 := ZIv.mem.negB (((zsc_mem (k := 4) hc00).add (zsc_mem (k := 4) hc10)).add (zsc_mem (k := 4) hc20)) h20
  have hb21 := ZIv.mem.negB ((((zsc_mem (k := 4) hc00).add (zsc_mem (k := 4) hc10)).add (zsc_mem (k := 4) hc20)).add (((zsc_mem (k := 2) hc01).add (zsc_mem (k := 2) hc11)).add (zsc_mem (k := 2) hc21))) h21
  have hb22 := ZIv.mem.negB ((((zsc_mem (k := 4) hc00).add (zsc_mem (k := 4) hc10)).add (zsc_mem (k := 4) hc20)).add (((zsc_mem (k := 4) hc01).add (zsc_mem (k := 4) hc11)).add ((zsc_mem (k := 4) hc21).add ((zsc_mem (k := 4) hc02).add (zsc_mem (k := 4) hc12))))) h22
  push_cast at hb00 hb01 hb02 hb10 hb11 hb12 hb20 hb21 hb22
  have hid := inc_bern4_identity s qx qy dx dy ax ay bx by2 u v
  dsimp only at hid
  have hu0 : 0 ≤ 1 - u := by linarith [hu.2]
  have hv0 : 0 ≤ 1 - v := by linarith [hv.2]
  have hlt := neg_convex9
    (w0 := (1 - u) ^ 2 * (1 - v) ^ 2)
    (w1 := (1 - u) ^ 2 * (2 * v * (1 - v)))
    (w2 := (1 - u) ^ 2 * v ^ 2)
    (w3 := (2 * u * (1 - u)) * (1 - v) ^ 2)
    (w4 := (2 * u * (1 - u)) * (2 * v * (1 - v)))
    (w5 := (2 * u * (1 - u)) * v ^ 2)
    (w6 := u ^ 2 * (1 - v) ^ 2)
    (w7 := u ^ 2 * (2 * v * (1 - v)))
    (w8 := u ^ 2 * v ^ 2)
    (mul_nonneg (sq_nonneg (1 - u)) (sq_nonneg (1 - v)))
    (mul_nonneg (sq_nonneg (1 - u)) (mul_nonneg (by linarith [hv.1]) hv0))
    (mul_nonneg (sq_nonneg (1 - u)) (sq_nonneg v))
    (mul_nonneg (mul_nonneg (by linarith [hu.1]) hu0) (sq_nonneg (1 - v)))
    (mul_nonneg (mul_nonneg (by linarith [hu.1]) hu0) (mul_nonneg (by linarith [hv.1]) hv0))
    (mul_nonneg (mul_nonneg (by linarith [hu.1]) hu0) (sq_nonneg v))
    (mul_nonneg (sq_nonneg u) (sq_nonneg (1 - v)))
    (mul_nonneg (sq_nonneg u) (mul_nonneg (by linarith [hv.1]) hv0))
    (mul_nonneg (sq_nonneg u) (sq_nonneg v))
    (by ring)
    hb00 hb01 hb02 hb10 hb11 hb12 hb20 hb21 hb22
  linarith

/-- 主桥接引理：由 `checkRayFourZ = true` 直接推出对任意 `p_pt ∈ Plan.rz`、`q_pt` 在射线 `ray q θ w σ` 上成立 `Four p.built.K p_pt.1 q_pt.1`。 -/
theorem checkRayFourZ_to_four {p : Plan} {q : Site} {θ w : ℝ} {σ : ℕ → ℝ}
    {a b : P} (ha : a ∈ p.built.K) (hb : b ∈ p.built.K)
    {sZ qxZ qyZ dxZ dyZ axZ ayZ bxZ byZ : ZIv}
    (hS : sZ.mem ((0.18 : ℝ) * SR))
    (hqx : qxZ.mem (q.1 0 * SR)) (hqy : qyZ.mem ((q.1 1 + 1) * SR))
    (hdx : dxZ.mem ((w * cos θ) * SR)) (hdy : dyZ.mem ((w * sin θ) * SR))
    (hax : axZ.mem (a 0 * SR)) (hay : ayZ.mem ((a 1 + 1) * SR))
    (hbx : bxZ.mem (b 0 * SR)) (hby : byZ.mem ((b 1 + 1) * SR))
    (hok : checkRayFourZ sZ qxZ qyZ dxZ dyZ axZ ayZ bxZ byZ = true)
    (hw : 0 < w) {x y : Site} (hx : x ∈ Plan.rz) (hy : y ∈ ray q θ w σ) :
    Four p.built.K x.1 y.1 := by
  unfold checkRayFourZ at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨hta, htb⟩, hinc⟩
  obtain ⟨sx, hsx0, hsx1, hx0, hx1, _⟩ := mem_rz_param hx
  obtain ⟨ty, hty0, hty1, hy0, hy1, _⟩ := mem_ray_param hw.le hy
  let u := sx / 0.18
  let v := ty / w
  have hu : 0 ≤ u ∧ u ≤ 1 := ⟨div_nonneg hsx0 (by norm_num), (div_le_one (by norm_num)).mpr hsx1⟩
  have hv : 0 ≤ v ∧ v ≤ 1 := ⟨div_nonneg hty0 hw.le, (div_le_one hw).mpr hty1⟩
  have hsu : 0.18 * u = sx := mul_div_cancel₀ sx (by norm_num)
  have htv : w * v = ty := mul_div_cancel₀ ty hw.ne'
  have hqx_eq : (y.1 0 - x.1 0) * SR = q.1 0 * SR + v * ((w * cos θ) * SR) := by
    rw [hy0, hx0]; linear_combination -SR * cos θ * htv
  have hqy_eq : (y.1 1 - x.1 1) * SR = (q.1 1 + 1) * SR + v * ((w * sin θ) * SR) + (0.18 * SR) * u := by
    rw [hy1, hx1]; linear_combination -SR * sin θ * htv - SR * hsu
  have hax_eq : (a 0 - x.1 0) * SR = a 0 * SR := by rw [hx0]; ring
  have hay_eq : (a 1 - x.1 1) * SR = (a 1 + 1) * SR + (0.18 * SR) * u := by
    rw [hx1]; linear_combination -SR * hsu
  have hbx_eq : (b 0 - x.1 0) * SR = b 0 * SR := by rw [hx0]; ring
  have hby_eq : (b 1 - x.1 1) * SR = (b 1 + 1) * SR + (0.18 * SR) * u := by
    rw [hx1]; linear_combination -SR * hsu
  have hta_scaled := turnCornersPosZ_sound hS hqx hqy hdx hdy hax hay hu hv hta
  have htb_scaled := turnCornersNegZ_sound hS hqx hqy hdx hdy hbx hby hu hv htb
  have hinc_scaled := bern4IncZ_sound hS hqx hqy hdx hdy hax hay hbx hby hu hv hinc
  rw [← hqx_eq, ← hqy_eq, ← hay_eq] at hta_scaled
  rw [← hqx_eq, ← hqy_eq, ← hby_eq] at htb_scaled
  rw [← hqx_eq, ← hqy_eq, ← hay_eq, ← hby_eq] at hinc_scaled
  have hSR2 : 0 < SR ^ 2 := by positivity [SR_pos]
  have hSR4 : 0 < SR ^ 4 := by positivity [SR_pos]
  refine ⟨a, ha, b, hb, ?_, ?_, ?_⟩
  · rw [turn_eq_turnRel]
    have hs := turnRel_scale SR (y.1 0 - x.1 0) (y.1 1 - x.1 1) (a 0 - x.1 0) (a 1 - x.1 1)
    rw [show SR * (y.1 0 - x.1 0) = (y.1 0 - x.1 0) * SR by ring,
        show SR * (y.1 1 - x.1 1) = (y.1 1 - x.1 1) * SR by ring,
        show SR * (a 0 - x.1 0) = a 0 * SR by rw [hx0]; ring,
        show SR * (a 1 - x.1 1) = (a 1 - x.1 1) * SR by ring] at hs
    nlinarith
  · rw [turn_eq_turnRel]
    have hs := turnRel_scale SR (y.1 0 - x.1 0) (y.1 1 - x.1 1) (b 0 - x.1 0) (b 1 - x.1 1)
    rw [show SR * (y.1 0 - x.1 0) = (y.1 0 - x.1 0) * SR by ring,
        show SR * (y.1 1 - x.1 1) = (y.1 1 - x.1 1) * SR by ring,
        show SR * (b 0 - x.1 0) = b 0 * SR by rw [hx0]; ring,
        show SR * (b 1 - x.1 1) = (b 1 - x.1 1) * SR by ring] at hs
    nlinarith
  · rw [inc_eq_incRel]
    have hs : incRel ((y.1 0 - x.1 0) * SR) ((y.1 1 - x.1 1) * SR)
        (a 0 * SR) ((a 1 - x.1 1) * SR) (b 0 * SR) ((b 1 - x.1 1) * SR) =
      SR ^ 4 * incRel (y.1 0 - x.1 0) (y.1 1 - x.1 1)
        (a 0 - x.1 0) (a 1 - x.1 1) (b 0 - x.1 0) (b 1 - x.1 1) := by
      unfold incRel; rw [hx0]; ring
    nlinarith

/-! ## 4. 关键点的紧有理 `ZIv` 包围（直接复用 `Lean23M` 与 `Lean20D`） -/

/-- `SR` 缩放后点坐标的简便 `ZIv` 构造（`[lo, hi]` 单位 `10⁻⁸` 转为 `10²⁰`）。 -/
def z8 (lo hi : ℤ) : ZIv := ⟨lo * 10 ^ 12, hi * 10 ^ 12⟩

lemma z8_mem_of_rat {lo hi : ℤ} {x : ℝ}
    (h1 : (lo : ℝ) / 10 ^ 8 ≤ x) (h2 : x ≤ (hi : ℝ) / 10 ^ 8) :
    (z8 lo hi).mem (x * SR) := by
  have hSR : SR = (10 ^ 8 : ℝ) * (10 ^ 12 : ℝ) := by norm_num [SR, S]
  constructor
  · simp only [z8, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    have := mul_le_mul_of_nonneg_right h1 SR_pos.le
    rw [hSR] at this ⊢; linarith
  · simp only [z8, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    have := mul_le_mul_of_nonneg_right h2 SR_pos.le
    rw [hSR] at this ⊢; linarith

lemma z8_shift_mem_of_rat {lo hi lo' hi' : ℤ} {x : ℝ}
    (h1 : (lo : ℝ) / 10 ^ 8 ≤ x) (h2 : x ≤ (hi : ℝ) / 10 ^ 8)
    (e1 : lo' = lo + 10 ^ 8) (e2 : hi' = hi + 10 ^ 8) :
    (z8 lo' hi').mem ((x + 1) * SR) := by
  subst e1 e2
  apply z8_mem_of_rat
  · push_cast; linarith
  · push_cast; linarith

/-- `Mx, My` 在 `intervalG` 与 `intervalH` 处的紧 `Iv` 界（由 `frameG p` / `frameH p` 一次收紧）。 -/
def MxGTightIv : Iv := ⟨93868600000000000000, 93868800000000000000⟩
def MyGTightIv : Iv := ⟨-44684100000000000000, -44683800000000000000⟩
def MxHTightIv : Iv := ⟨85886300000000000000, 85886600000000000000⟩
def MyHTightIv : Iv := ⟨-48807700000000000000, -48807400000000000000⟩

lemma MxG_tight_mem (p : Plan) : MxGTightIv.mem (Mx p p.G) :=
  Iv.mem_mono (frameG p).2.2.1 (by decide) (by decide)

lemma MyG_tight_mem (p : Plan) : MyGTightIv.mem (My p p.G) :=
  Iv.mem_mono (frameG p).2.2.2 (by decide) (by decide)

lemma MxH_tight_mem (p : Plan) : MxHTightIv.mem (Mx p p.H) :=
  Iv.mem_mono (frameH p).2.2.1 (by decide) (by decide)

lemma MyH_tight_mem (p : Plan) : MyHTightIv.mem (My p p.H) :=
  Iv.mem_mono (frameH p).2.2.2 (by decide) (by decide)

def frameGTight : Frame := ⟨rhoGTightIv, lGTightIv, MxGTightIv, MyGTightIv⟩
def frameHTight : Frame := ⟨rhoHTightIv, lHTightIv, MxHTightIv, MyHTightIv⟩

lemma frameGTight_holds (p : Plan) : frameGTight.Holds p p.G :=
  ⟨rhoG_tight_mem p, lG_tight_mem p, MxG_tight_mem p, MyG_tight_mem p⟩

lemma frameHTight_holds (p : Plan) : frameHTight.Holds p p.H :=
  ⟨rhoH_tight_mem p, lH_tight_mem p, MxH_tight_mem p, MyH_tight_mem p⟩

/-- `p.s.rail 1 p.H`、`p.s.rail (-1) p.H`、`p.bot`、`p.T`、`p.rep 1 p.botSite` 的 `z8` 包围。 -/
def ptHxZ : ZIv := z8 104090800 104091400
def ptHyZ : ZIv := z8 94372000 94372800     -- y + 1
def pbHxZ : ZIv := z8 67681400 67682100
def pbHyZ : ZIv := z8 8012100 8012900       -- y + 1
def botxZ : ZIv := z8 83043100 83043700
def botyZ : ZIv := z8 18215900 18216700     -- y + 1
def TxZ : ZIv := z8 104694035 104694078
def TyZ : ZIv := z8 92415833 92415864       -- y + 1
def uxZ : ZIv := z8 105262900 105263300
def uyZ : ZIv := z8 92037700 92038100       -- y + 1

private lemma z8_of_iv_mem {lo hi : ℤ} {I : Iv} {x : ℝ} (hx : I.mem x)
    (h1 : lo * 10 ^ 12 ≤ I.lo) (h2 : I.hi ≤ hi * 10 ^ 12) :
    (z8 lo hi).mem (x * SR) := by
  have hm := ZIv.mem_ofIv hx
  exact ⟨(show ((z8 lo hi).lo : ℝ) ≤ (I.lo : ℝ) by exact_mod_cast h1).trans hm.1,
         hm.2.trans (show (I.hi : ℝ) ≤ ((z8 lo hi).hi : ℝ) by exact_mod_cast h2)⟩

private lemma z8_shift_of_iv_mem {lo hi : ℤ} {I : Iv} {x : ℝ} (hx : I.mem x)
    (h1 : (lo - 10 ^ 8) * 10 ^ 12 ≤ I.lo) (h2 : I.hi ≤ (hi - 10 ^ 8) * 10 ^ 12) :
    (z8 lo hi).mem ((x + 1) * SR) := by
  have hm := z8_of_iv_mem hx h1 h2
  have hSR : SR = (10 ^ 8 : ℝ) * (10 ^ 12 : ℝ) := by norm_num [SR, S]
  have hlo : ((lo - 10 ^ 8 : ℤ) : ℝ) * (10 ^ 12 : ℝ) ≤ x * SR := by
    have := hm.1; simp only [z8, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at this ⊢; exact this
  have hhi : x * SR ≤ ((hi - 10 ^ 8 : ℤ) : ℝ) * (10 ^ 12 : ℝ) := by
    have := hm.2; simp only [z8, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at this ⊢; exact this
  push_cast at hlo hhi
  constructor
  · simp only [z8, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]; linarith [hlo, hSR]
  · simp only [z8, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]; linarith [hhi, hSR]

private lemma z8_unscale {lo hi : ℤ} {x : ℝ} (h : (z8 lo hi).mem (x * SR)) :
    (lo : ℝ) / 10 ^ 8 ≤ x ∧ x ≤ (hi : ℝ) / 10 ^ 8 := by
  have hSR : SR = (10 ^ 8 : ℝ) * (10 ^ 12 : ℝ) := by norm_num [SR, S]
  have h1 := h.1; have h2 := h.2
  simp only [z8, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at h1 h2
  rw [hSR] at h1 h2
  constructor <;> linarith

lemma ptH_mem_z8 (p : Plan) : ptHxZ.mem (p.s.rail 1 p.H 0 * SR) ∧ ptHyZ.mem ((p.s.rail 1 p.H 1 + 1) * SR) := by
  obtain ⟨_, _, hc⟩ := goodH p
  have hm := upper_mem_of_frame (goodH p).1 (frameHTight_holds p) hc
  exact ⟨z8_of_iv_mem hm.1 (by decide) (by decide), z8_shift_of_iv_mem hm.2.1 (by decide) (by decide)⟩

lemma pbH_mem_z8 (p : Plan) : pbHxZ.mem (p.s.rail (-1) p.H 0 * SR) ∧ pbHyZ.mem ((p.s.rail (-1) p.H 1 + 1) * SR) := by
  obtain ⟨_, _, hc⟩ := goodH p
  have hm := lower_mem_of_frame (goodH p).1 (frameHTight_holds p) hc
  exact ⟨z8_of_iv_mem hm.1 (by decide) (by decide), z8_shift_of_iv_mem hm.2.1 (by decide) (by decide)⟩

lemma bot_mem_z8 (p : Plan) : botxZ.mem (p.bot 0 * SR) ∧ botyZ.mem ((p.bot 1 + 1) * SR) := by
  obtain ⟨_, _, hc⟩ := goodG p
  have hm := lower_mem_of_frame (goodG p).1 (frameGTight_holds p) hc
  exact ⟨z8_of_iv_mem hm.1 (by decide) (by decide), z8_shift_of_iv_mem hm.2.1 (by decide) (by decide)⟩

lemma T_mem_z8 (p : Plan) : TxZ.mem (p.T 0 * SR) ∧ TyZ.mem ((p.T 1 + 1) * SR) := by
  have hx := (layout p).numbers.tx
  have hy := (layout p).numbers.ty
  unfold DT.Lean20D.QBox.mem DT.Lean20D.T0Box at hx
  unfold DT.Lean20D.QBox.mem DT.Lean20D.T1Box at hy
  exact ⟨z8_mem_of_rat (by linarith [hx.1]) (by linarith [hx.2]),
         z8_shift_mem_of_rat (lo := -7584167) (hi := -7584136)
           (by push_cast; linarith [hy.1]) (by push_cast; linarith [hy.2]) (by decide) (by decide)⟩

private lemma k_tight_bounds (p : Plan) :
    (3704253 : ℝ) / 10 ^ 8 ≤ p.k ∧ p.k ≤ (3704273 : ℝ) / 10 ^ 8 := by
  have hk : DT.Lean20C.scaleIv.mem p.k := DT.Lean20C.scale_mem_of_ideal p.ideal
  have h1 : (3704253 * 10 ^ 12 : ℤ) ≤ DT.Lean20C.scaleIv.lo := by decide
  have h2 : DT.Lean20C.scaleIv.hi ≤ (3704273 * 10 ^ 12 : ℤ) := by decide
  exact z8_unscale (z8_of_iv_mem hk h1 h2)

lemma rep1_bot_mem_z8 (p : Plan) :
    uxZ.mem ((p.rep 1 p.botSite).1 0 * SR) ∧ uyZ.mem (((p.rep 1 p.botSite).1 1 + 1) * SR) := by
  have hEx := (layout p).numbers.ex
  have hEy := (layout p).numbers.ey
  have hE0_lo : (106117803 : ℝ) / 10 ^ 8 ≤ p.E 0 := by
    unfold DT.Lean20D.QBox.mem DT.Lean20D.E0Box at hEx; linarith [hEx.1]
  have hE0_hi : p.E 0 ≤ (106117858 : ℝ) / 10 ^ 8 := by
    unfold DT.Lean20D.QBox.mem DT.Lean20D.E0Box at hEx; linarith [hEx.2]
  have hE1_lo : (-10599023 : ℝ) / 10 ^ 8 ≤ p.E 1 := by
    unfold DT.Lean20D.QBox.mem DT.Lean20D.E1Box at hEy; linarith [hEy.1]
  have hE1_hi : p.E 1 ≤ (-10598971 : ℝ) / 10 ^ 8 := by
    unfold DT.Lean20D.QBox.mem DT.Lean20D.E1Box at hEy; linarith [hEy.2]
  obtain ⟨hk_lo, hk_hi⟩ := k_tight_bounds p
  have hb := bot_mem_z8 p
  obtain ⟨hb0_lo, hb0_hi⟩ := z8_unscale hb.1
  obtain ⟨hb1_lo', hb1_hi'⟩ := z8_unscale hb.2
  have hu0 : (p.rep 1 p.botSite).1 0 = p.E 0 + p.k * (p.bot 0 - p.E 0) := by
    simp [Plan.rep, Plan.botSite, simIter, simStep, conjY, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
  have hu1 : (p.rep 1 p.botSite).1 1 = p.E 1 - p.k * (p.bot 1 - p.E 1) := by
    simp [Plan.rep, Plan.botSite, simIter, simStep, conjY, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]; ring
  have hb1_lo : (-81784100 : ℝ) / 10 ^ 8 ≤ p.bot 1 := by
    have : (18215900 : ℝ) / 10 ^ 8 ≤ p.bot 1 + 1 := by simpa using hb1_lo'
    linarith
  have hb1_hi : p.bot 1 ≤ (-81783300 : ℝ) / 10 ^ 8 := by
    have : p.bot 1 + 1 ≤ (18216700 : ℝ) / 10 ^ 8 := by simpa using hb1_hi'
    linarith
  have hb0_l : (83043100 : ℝ) / 10 ^ 8 ≤ p.bot 0 := by simpa using hb0_lo
  have hb0_h : p.bot 0 ≤ (83043700 : ℝ) / 10 ^ 8 := by simpa using hb0_hi
  have h1 : (105262900 : ℝ) / 10 ^ 8 ≤ p.E 0 + p.k * (p.bot 0 - p.E 0) := by nlinarith
  have h2 : p.E 0 + p.k * (p.bot 0 - p.E 0) ≤ (105263300 : ℝ) / 10 ^ 8 := by nlinarith
  have h3 : (-7962300 : ℝ) / 10 ^ 8 ≤ p.E 1 - p.k * (p.bot 1 - p.E 1) := by nlinarith
  have h4 : p.E 1 - p.k * (p.bot 1 - p.E 1) ≤ (-7961900 : ℝ) / 10 ^ 8 := by nlinarith
  constructor
  · rw [hu0]; exact z8_mem_of_rat h1 h2
  · rw [hu1]; exact z8_shift_mem_of_rat h3 h4 (by decide) (by decide)

/-! ## 5. 方向向量（`rb / rt / ru`）的紧 `z8` 包围 -/

private lemma iv_unscale_6 {I : Iv} {x : ℝ} {lo hi : ℤ} (hx : I.mem x)
    (h1 : lo * 10 ^ 14 ≤ I.lo) (h2 : I.hi ≤ hi * 10 ^ 14) :
    (lo : ℝ) / 10 ^ 6 ≤ x ∧ x ≤ (hi : ℝ) / 10 ^ 6 := by
  have hm := ZIv.mem_ofIv hx
  have hSR : SR = (10 ^ 6 : ℝ) * (10 ^ 14 : ℝ) := by norm_num [SR, S]
  have a : ((lo * 10 ^ 14 : ℤ) : ℝ) ≤ x * SR :=
    (show ((lo * 10 ^ 14 : ℤ) : ℝ) ≤ (I.lo : ℝ) by exact_mod_cast h1).trans hm.1
  have b : x * SR ≤ ((hi * 10 ^ 14 : ℤ) : ℝ) :=
    hm.2.trans (show (I.hi : ℝ) ≤ ((hi * 10 ^ 14 : ℤ) : ℝ) by exact_mod_cast h2)
  push_cast at a b
  rw [hSR] at a b
  constructor <;> linarith

private lemma cos_sin_0938 :
    (591401 : ℝ) / 10 ^ 6 ≤ cos 0.938 ∧ cos 0.938 ≤ (591403 : ℝ) / 10 ^ 6 ∧
    (806376 : ℝ) / 10 ^ 6 ≤ sin 0.938 ∧ sin 0.938 ≤ (806378 : ℝ) / 10 ^ 6 := by
  have ha : (Iv.ofIntScaled (938 * 10 ^ 17)).mem (0.938 : ℝ) := by
    simp only [Iv.mem, Iv.ofIntScaled]; norm_num [SR, S]
  have hc := iv_unscale_6 (Iv.mem_cosMac ha) (lo := 591401) (hi := 591403) (by decide) (by decide)
  have hs := iv_unscale_6 (Iv.mem_sinMacPos (by norm_num : (0 : ℝ) ≤ 0.938) ha)
    (lo := 806376) (hi := 806378) (by decide) (by decide)
  exact ⟨hc.1, hc.2, hs.1, hs.2⟩

private lemma cos_sin_0688 :
    (772517 : ℝ) / 10 ^ 6 ≤ cos 0.688 ∧ cos 0.688 ≤ (772519 : ℝ) / 10 ^ 6 ∧
    (634992 : ℝ) / 10 ^ 6 ≤ sin 0.688 ∧ sin 0.688 ≤ (634994 : ℝ) / 10 ^ 6 := by
  have ha : (Iv.ofIntScaled (688 * 10 ^ 17)).mem (0.688 : ℝ) := by
    simp only [Iv.mem, Iv.ofIntScaled]; norm_num [SR, S]
  have hc := iv_unscale_6 (Iv.mem_cosMac ha) (lo := 772517) (hi := 772519) (by decide) (by decide)
  have hs := iv_unscale_6 (Iv.mem_sinMacPos (by norm_num : (0 : ℝ) ≤ 0.688) ha)
    (lo := 634992) (hi := 634994) (by decide) (by decide)
  exact ⟨hc.1, hc.2, hs.1, hs.2⟩

def sRzZ : ZIv := z8 18000000 18000000
def dbxZ : ZIv := z8 2365600 2365620
def dbyZ : ZIv := z8 (-3225520) (-3225500)
def dtxZ : ZIv := z8 13905300 13905350
def dtyZ : ZIv := z8 11429850 11429900
def duxZ : ZIv := z8 24200 25000
def duyZ : ZIv := z8 33000 34100

lemma sRz_mem_z8 : sRzZ.mem ((0.18 : ℝ) * SR) :=
  z8_mem_of_rat (by norm_num) (by norm_num)

lemma db_mem_z8 :
    dbxZ.mem ((0.04 * cos (-0.938)) * SR) ∧ dbyZ.mem ((0.04 * sin (-0.938)) * SR) := by
  obtain ⟨c1, c2, s1, s2⟩ := cos_sin_0938
  rw [Real.cos_neg, Real.sin_neg]
  exact ⟨z8_mem_of_rat (by linarith) (by linarith), z8_mem_of_rat (by linarith) (by linarith)⟩

lemma dt_mem_z8 :
    dtxZ.mem ((0.18 * cos 0.688) * SR) ∧ dtyZ.mem ((0.18 * sin 0.688) * SR) := by
  obtain ⟨c1, c2, s1, s2⟩ := cos_sin_0688
  exact ⟨z8_mem_of_rat (by linarith) (by linarith), z8_mem_of_rat (by linarith) (by linarith)⟩

lemma wu_bounds (p : Plan) : 0 < 0.02 * p.m / p.k ∧ 0.02 * p.m / p.k ≤ 0.000422 := by
  have hm_lo := (layout p).numbers.ml
  have hm_hi := (layout p).numbers.mh
  have hk_lo := p.width.1
  constructor
  · positivity
  · rw [div_le_iff₀ (by linarith)]
    nlinarith

lemma du_mem_z8 (p : Plan) :
    duxZ.mem ((0.02 * p.m / p.k * cos 0.938) * SR) ∧
    duyZ.mem ((0.02 * p.m / p.k * sin 0.938) * SR) := by
  obtain ⟨c1, c2, s1, s2⟩ := cos_sin_0938
  have hm := (layout p).numbers.mm
  unfold DT.Lean20D.QBox.mem DT.Lean20D.mBox at hm
  dsimp only at hm
  have hm_lo : (75836 : ℝ) / 10 ^ 8 ≤ p.m := by push_cast at hm; exact hm.1
  have hm_hi : p.m ≤ (75841 : ℝ) / 10 ^ 8 := by push_cast at hm; exact hm.2
  obtain ⟨hk_lo, hk_hi⟩ := k_tight_bounds p
  have hk_pos : 0 < p.k := by linarith
  have hw_lo : (0.0004094 : ℝ) ≤ 0.02 * p.m / p.k := by
    rw [le_div_iff₀ hk_pos]; nlinarith
  have hw_hi : 0.02 * p.m / p.k ≤ (0.0004095 : ℝ) := by
    rw [div_le_iff₀ hk_pos]; nlinarith
  exact ⟨z8_mem_of_rat (by push_cast; nlinarith) (by push_cast; nlinarith),
         z8_mem_of_rat (by push_cast; nlinarith) (by push_cast; nlinarith)⟩

/-! ## 6. 三条内核 `by decide` Bernstein 证书与最终 `Tiles` 定理 -/

theorem cert_rz_rb : checkRayFourZ sRzZ botxZ botyZ dbxZ dbyZ ptHxZ ptHyZ pbHxZ pbHyZ = true := by
  decide

theorem cert_rz_rt : checkRayFourZ sRzZ TxZ TyZ dtxZ dtyZ ptHxZ ptHyZ pbHxZ pbHyZ = true := by
  decide

theorem cert_rz_ru : checkRayFourZ sRzZ uxZ uyZ duxZ duyZ ptHxZ ptHyZ pbHxZ pbHyZ = true := by
  decide

/-- 主定理：`Four p.built.K x.1 y.1` 对任意 `x ∈ Plan.rz`、`y ∈ p.rb` 成立。 -/
theorem four_rz_rb (p : Plan) {x y : Site} (hx : x ∈ Plan.rz) (hy : y ∈ p.rb) :
    Four p.built.K x.1 y.1 :=
  checkRayFourZ_to_four (railH_mem_K p).1 (railH_mem_K p).2
    sRz_mem_z8 (bot_mem_z8 p).1 (bot_mem_z8 p).2
    db_mem_z8.1 db_mem_z8.2
    (ptH_mem_z8 p).1 (ptH_mem_z8 p).2
    (pbH_mem_z8 p).1 (pbH_mem_z8 p).2
    cert_rz_rb (by norm_num) hx hy

/-- 主定理：`Four p.built.K x.1 y.1` 对任意 `x ∈ Plan.rz`、`y ∈ p.rt` 成立。 -/
theorem four_rz_rt (p : Plan) {x y : Site} (hx : x ∈ Plan.rz) (hy : y ∈ p.rt) :
    Four p.built.K x.1 y.1 :=
  checkRayFourZ_to_four (railH_mem_K p).1 (railH_mem_K p).2
    sRz_mem_z8 (T_mem_z8 p).1 (T_mem_z8 p).2
    dt_mem_z8.1 dt_mem_z8.2
    (ptH_mem_z8 p).1 (ptH_mem_z8 p).2
    (pbH_mem_z8 p).1 (pbH_mem_z8 p).2
    cert_rz_rt (by norm_num) hx hy

/-- 主定理：`Four p.built.K x.1 y.1` 对任意 `x ∈ Plan.rz`、`y ∈ p.ru` 成立。 -/
theorem four_rz_ru (p : Plan) {x y : Site} (hx : x ∈ Plan.rz) (hy : y ∈ p.ru) :
    Four p.built.K x.1 y.1 :=
  checkRayFourZ_to_four (railH_mem_K p).1 (railH_mem_K p).2
    sRz_mem_z8 (rep1_bot_mem_z8 p).1 (rep1_bot_mem_z8 p).2
    (du_mem_z8 p).1 (du_mem_z8 p).2
    (ptH_mem_z8 p).1 (ptH_mem_z8 p).2
    (pbH_mem_z8 p).1 (pbH_mem_z8 p).2
    cert_rz_ru (wu_bounds p).1 hx hy

theorem tiles_rz_rb (p : Plan) : Tiles p.built p.built.K Plan.rz p.rb :=
  (tiles_of_four (fun _ hx _ hy => four_rz_rb p hx hy)).1

theorem tiles_rb_rz (p : Plan) : Tiles p.built p.built.K p.rb Plan.rz :=
  (tiles_of_four (fun _ hx _ hy => four_rz_rb p hx hy)).2

theorem tiles_rz_rt (p : Plan) : Tiles p.built p.built.K Plan.rz p.rt :=
  (tiles_of_four (fun _ hx _ hy => four_rz_rt p hx hy)).1

theorem tiles_rt_rz (p : Plan) : Tiles p.built p.built.K p.rt Plan.rz :=
  (tiles_of_four (fun _ hx _ hy => four_rz_rt p hx hy)).2

theorem tiles_rz_ru (p : Plan) : Tiles p.built p.built.K Plan.rz p.ru :=
  (tiles_of_four (fun _ hx _ hy => four_rz_ru p hx hy)).1

theorem tiles_ru_rz (p : Plan) : Tiles p.built p.built.K p.ru Plan.rz :=
  (tiles_of_four (fun _ hx _ hy => four_rz_ru p hx hy)).2

/-- I 组汇总定理：`Plan.rz` 对 `p.rc / p.rb / p.rt / p.ru`（含双向）在 `p.built.K` 下全部成立 `Tiles`。 -/
theorem tiles_rz_other_rays (p : Plan) :
    Tiles p.built p.built.K Plan.rz p.rc ∧
    Tiles p.built p.built.K Plan.rz p.rb ∧
    Tiles p.built p.built.K Plan.rz p.rt ∧
    Tiles p.built p.built.K Plan.rz p.ru :=
  ⟨tiles_rz_rc p, tiles_rz_rb p, tiles_rz_rt p, tiles_rz_ru p⟩

theorem tiles_rz_other_rays_symm (p : Plan) :
    Tiles p.built p.built.K p.rc Plan.rz ∧
    Tiles p.built p.built.K p.rb Plan.rz ∧
    Tiles p.built p.built.K p.rt Plan.rz ∧
    Tiles p.built p.built.K p.ru Plan.rz :=
  ⟨tiles_rc_rz p, tiles_rb_rz p, tiles_rt_rz p, tiles_ru_rz p⟩

#print axioms rz_rc_dist_ge
#print axioms tiles_rz_rc_any
#print axioms tiles_rz_rc
#print axioms tiles_rz_rc_pool
#print axioms tiles_rc_rz
#print axioms cert_rz_rb
#print axioms cert_rz_rt
#print axioms cert_rz_ru
#print axioms four_rz_rb
#print axioms four_rz_rt
#print axioms four_rz_ru
#print axioms tiles_rz_rb
#print axioms tiles_rb_rz
#print axioms tiles_rz_rt
#print axioms tiles_rt_rz
#print axioms tiles_rz_ru
#print axioms tiles_ru_rz
#print axioms tiles_rz_other_rays
#print axioms tiles_rz_other_rays_symm

end
end DT.Lean24I
