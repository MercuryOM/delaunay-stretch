import Mixed22

open Real Set Filter Topology DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open scoped RealInnerProductSpace Classical

namespace DT.Lean23R
noncomputable section

/-! # Lean23R：相同起点的保护射线与光滑弧/轨线

内容分为五部分：
1. **抽象切向锥与单位速率标签-距离模板**：直接从 `HasDerivAt` 与单位速率推导弦长上界、投影上界、弦长下界与尺度不变标签-距离判据（不假定标签满足 Lipschitz）。
2. **抽象无支撑阻挡模板**：光滑曲线内点法向正交 `support_normal_perp_tangent`、二维正交基分解、法向负内积排支撑、两点阻挡行列式 `blockDet`、保护射线精确因式分解 `blockDet_ray_eq`、单位圆线性化恒等式 `blockDet_unit_circle_eq`、单位圆前驱保护点阻挡推论及统一 `Agrees` 模板。
3. **实际保护射线系数 `coeffC / coeffB / coeffT` 的严格有理界**：全量满足 `|σ| ≤ 0.38`，以及尾段 `n ≥ 39` 精确常数与紧界。
4. **真实案例 C：`p.central` 对 `p.rc`**——完全消除同时逼近公共端点 `C` 时的尺度奇异性，完整闭合：
   - 退化端点 `q = C`（`central_vs_rc_anchor_t0`）与 `p = C`（`central_vs_rc_anchor_s0`）；
   - 尾段 `l ≥ 39`（`central_vs_rc_tail`，纯 Taylor 无分片）；
   - 有限段 `1 ≤ l ≤ 38`（`central_vs_rc_l1_38`，38 个 3 位小数 `r0`）；
   - 首点 `l = 0`（`central_vs_rc_l0`，由 `p.rt 0` 的线性化 `blockDet` + 法向符号 + 距离三段闭合）；
   - 汇总 `tiles_central_rc_ge1` 与完整 `tiles_central_rc : p.Bounds → Tiles p.built p.built.K p.central p.rc`。
5. **真实案例 T（`p.upper (-p.X)` 对 `p.rt`）与 B（`p.lower (-p.X)` 对 `p.rb`）**：
   - 从 `StripData.hasDerivAt_rail` 与 `hasDerivAt_arcLen` 导出真实弧长-速率-标签关系（不假定 Lipschitz）；
   - 借助 `Lean20D.ideal_trig_and_x_boxes` 严格核实锚点 `T` 与 `B` 的法向对齐、切向锥投影及与 `1/√1.18` 的尾段重叠余量；
   - 无条件闭合锚点 `g = p.G` 对整条 `p.rt` / `p.rb`；
   - 将抽象切向锥模板实例化到两条真实轨线，明确标出唯一剩余的可核实切向锥条件。
-/

/-! ## 0. 初等三角与向量辅助引理 -/

private lemma sin_ge_sub_cube {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ sin x := by
  have hmono : MonotoneOn (fun t : ℝ => sin t - (t - t ^ 3 / 6)) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · intro t _
      exact ((hasDerivAt_sin t).sub ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6))).differentiableAt.differentiableWithinAt
    · intro t _
      have hd : HasDerivAt (fun u : ℝ => sin u - (u - u ^ 3 / 6))
          (cos t - (1 - 3 * t ^ 2 / 6)) t := by
        have h1 := (hasDerivAt_sin t).sub ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6))
        exact h1.congr_deriv (by ring)
      rw [hd.deriv]
      linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
  have h := hmono (show (0 : ℝ) ∈ Ici 0 by simp) hx hx
  simp only [sin_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_zero] at h
  linarith

private lemma cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hmono : MonotoneOn (fun t : ℝ => 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · intro t _
      exact ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub (hasDerivAt_cos t)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hd : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24 - cos u)
          (sin t - (t - t ^ 3 / 6)) t := by
        have h1 := (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub (hasDerivAt_cos t)
        exact h1.congr_deriv (by ring)
      rw [hd.deriv]
      linarith [sin_ge_sub_cube (show 0 ≤ t from mem_Ici.mp (interior_subset ht))]
  have h := hmono (show (0 : ℝ) ∈ Ici 0 by simp) hx hx
  simp only [cos_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0),
    zero_div, sub_zero, add_zero] at h
  linarith

private lemma sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have hmono : MonotoneOn (fun t : ℝ => t - t ^ 3 / 6 + t ^ 5 / 120 - sin t) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · intro t _
      exact ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub (hasDerivAt_sin t)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hd : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6 + u ^ 5 / 120 - sin u)
          (1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t) t := by
        have h1 := (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub (hasDerivAt_sin t)
        exact h1.congr_deriv (by ring)
      rw [hd.deriv]
      linarith [cos_le_taylor4 (show 0 ≤ t from mem_Ici.mp (interior_subset ht))]
  have h := hmono (show (0 : ℝ) ∈ Ici 0 by simp) hx hx
  simp only [sin_zero, zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 5 ≠ 0),
    zero_div, sub_zero, add_zero] at h
  linarith

private lemma cos_ge_taylor6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ cos x := by
  have hmono : MonotoneOn (fun t : ℝ => cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · intro t _
      exact ((hasDerivAt_cos t).sub ((((hasDerivAt_const t (1 : ℝ)).sub
        ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24)).sub
        ((hasDerivAt_pow 6 t).div_const 720))).differentiableAt.differentiableWithinAt
    · intro t ht
      have hd : HasDerivAt (fun u : ℝ => cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720))
          (t - t ^ 3 / 6 + t ^ 5 / 120 - sin t) t := by
        have h1 := (hasDerivAt_cos t).sub ((((hasDerivAt_const t (1 : ℝ)).sub
          ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24)).sub
          ((hasDerivAt_pow 6 t).div_const 720))
        exact h1.congr_deriv (by ring)
      rw [hd.deriv]
      linarith [sin_le_taylor5 (show 0 ≤ t from mem_Ici.mp (interior_subset ht))]
  have h := hmono (show (0 : ℝ) ∈ Ici 0 by simp) hx hx
  simp only [cos_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0),
    zero_pow (by norm_num : 6 ≠ 0), zero_div, sub_zero, add_zero] at h
  linarith

private lemma sin_ge_taylor7 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ sin x := by
  have hmono : MonotoneOn (fun t : ℝ => sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · intro t _
      exact ((hasDerivAt_sin t).sub ((((hasDerivAt_id t).sub
        ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 5 t).div_const 120)).sub
        ((hasDerivAt_pow 7 t).div_const 5040))).differentiableAt.differentiableWithinAt
    · intro t ht
      have hd : HasDerivAt (fun u : ℝ => sin u - (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040))
          (cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) t := by
        have h1 := (hasDerivAt_sin t).sub ((((hasDerivAt_id t).sub
          ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 5 t).div_const 120)).sub
          ((hasDerivAt_pow 7 t).div_const 5040))
        exact h1.congr_deriv (by ring)
      rw [hd.deriv]
      linarith [cos_ge_taylor6 (show 0 ≤ t from mem_Ici.mp (interior_subset ht))]
  have h := hmono (show (0 : ℝ) ∈ Ici 0 by simp) hx hx
  simp only [sin_zero, zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 5 ≠ 0),
    zero_pow (by norm_num : 7 ≠ 0), zero_div, sub_zero, add_zero] at h
  linarith

private lemma cos_le_taylor8 {x : ℝ} (hx : 0 ≤ x) :
    cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have hmono : MonotoneOn (fun t : ℝ =>
      1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - cos t) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · intro t _
      exact (((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
        ((hasDerivAt_pow 8 t).div_const 40320) |>.sub (hasDerivAt_cos t)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hd : HasDerivAt (fun u : ℝ =>
          1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 - cos u)
          (sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)) t := by
        have h1 := ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
          ((hasDerivAt_pow 8 t).div_const 40320) |>.sub (hasDerivAt_cos t)
        exact h1.congr_deriv (by ring)
      rw [hd.deriv]
      linarith [sin_ge_taylor7 (show 0 ≤ t from mem_Ici.mp (interior_subset ht))]
  have h := hmono (show (0 : ℝ) ∈ Ici 0 by simp) hx hx
  simp only [cos_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0),
    zero_pow (by norm_num : 6 ≠ 0), zero_pow (by norm_num : 8 ≠ 0), zero_div, sub_zero, add_zero] at h
  linarith

private lemma sin_le_taylor9 {x : ℝ} (hx : 0 ≤ x) :
    sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  have hmono : MonotoneOn (fun t : ℝ =>
      t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - sin t) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · intro t _
      exact (((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)).add
        ((hasDerivAt_pow 9 t).div_const 362880) |>.sub (hasDerivAt_sin t)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hd : HasDerivAt (fun u : ℝ =>
          u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880 - sin u)
          (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - cos t) t := by
        have h1 := ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)).add
          ((hasDerivAt_pow 9 t).div_const 362880) |>.sub (hasDerivAt_sin t)
        exact h1.congr_deriv (by ring)
      rw [hd.deriv]
      linarith [cos_le_taylor8 (show 0 ≤ t from mem_Ici.mp (interior_subset ht))]
  have h := hmono (show (0 : ℝ) ∈ Ici 0 by simp) hx hx
  simp only [sin_zero, zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 5 ≠ 0),
    zero_pow (by norm_num : 7 ≠ 0), zero_pow (by norm_num : 9 ≠ 0), zero_div, sub_zero, add_zero] at h
  linarith

private lemma sin_ge_of_nonpos {x : ℝ} (hx : x ≤ 0) : x ≤ sin x := by
  have h := Real.sin_le (x := -x) (by linarith)
  rw [sin_neg] at h
  linarith

private lemma inner_unitVec_unitVec (a b : ℝ) :
    ⟪unitVec a, unitVec b⟫ = cos (a - b) := by
  rw [dot2]
  change cos a * cos b + sin a * sin b = cos (a - b)
  rw [cos_sub]

private lemma norm_unitVec_sub_unitVec_sq (a b : ℝ) :
    dist (unitVec a) (unitVec b) ^ 2 = 4 * sin ((a - b) / 2) ^ 2 := by
  rw [dist_eq_norm, norm_sub_sq_real, norm_unitVec, norm_unitVec, inner_unitVec_unitVec]
  have hcos : cos (a - b) = 1 - 2 * sin ((a - b) / 2) ^ 2 := by
    have := Real.cos_two_mul ((a - b) / 2)
    have hsc := Real.sin_sq_add_cos_sq ((a - b) / 2)
    rw [show 2 * ((a - b) / 2) = a - b by ring] at this
    linarith
  linarith

private lemma cos_021_bounds :
    (0.978030914 : ℝ) < cos 0.21 ∧ cos 0.21 < (0.978030916 : ℝ) ∧
    (0.208459899 : ℝ) < sin 0.21 ∧ sin 0.21 < (0.208459901 : ℝ) := by
  have hnn : (0 : ℝ) ≤ 0.21 := by norm_num
  exact ⟨by linarith [cos_ge_taylor6 hnn], by linarith [cos_le_taylor8 hnn],
    by linarith [sin_ge_taylor7 hnn], by linarith [sin_le_taylor9 hnn]⟩

private lemma trig_0688_bounds :
    (0.772516 : ℝ) < cos 0.688 ∧ cos 0.688 < (0.772518 : ℝ) ∧
    (0.634993 : ℝ) < sin 0.688 ∧ sin 0.688 < (0.634994 : ℝ) := by
  have hnn : (0 : ℝ) ≤ 0.688 := by norm_num
  exact ⟨by linarith [cos_ge_taylor6 hnn], by linarith [cos_le_taylor8 hnn],
    by linarith [sin_ge_taylor7 hnn], by linarith [sin_le_taylor9 hnn]⟩

private lemma trig_0938_bounds :
    (0.59138 : ℝ) < cos (-0.938) ∧ cos (-0.938) < (0.59141 : ℝ) ∧
    (-0.80638 : ℝ) < sin (-0.938) ∧ sin (-0.938) < (-0.80637 : ℝ) := by
  have hnn : (0 : ℝ) ≤ 0.938 := by norm_num
  rw [cos_neg, sin_neg]
  exact ⟨by linarith [cos_ge_taylor6 hnn], by linarith [cos_le_taylor8 hnn],
    by linarith [sin_le_taylor9 hnn], by linarith [sin_ge_taylor7 hnn]⟩

/-! ## 1. 抽象几何模板：单位速率曲线与同起点保护射线（无 Lipschitz 假定） -/

/-- 由单位速率导数直接推出弦长 `≤` 弧长（不使用 Lipschitz 假定）。 -/
theorem chord_le_arcLen {γ τ : ℝ → P} {s : ℝ} (hs : 0 ≤ s)
    (hd : ∀ u ∈ Icc (0 : ℝ) s, HasDerivAt γ (τ u) u)
    (hunit : ∀ u ∈ Icc (0 : ℝ) s, ‖τ u‖ ≤ 1) :
    dist (γ s) (γ 0) ≤ s := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := γ) (f' := τ) (s := Icc (0 : ℝ) s) (C := 1)
    (fun u hu => (hd u hu).hasDerivWithinAt)
    hunit
    (convex_Icc 0 s)
    ⟨le_rfl, hs⟩
    ⟨hs, le_rfl⟩
  rw [dist_eq_norm]
  simpa [Real.norm_eq_abs, abs_of_nonneg hs] using h

/-- 由切向锥上界 `⟪τ u, d⟫ ≤ c` 直接推出弦向量在 `d` 上投影 `⟪γ s - γ 0, d⟫ ≤ c * s`。 -/
theorem chord_proj_le_of_deriv_cone {γ τ : ℝ → P} {d : P} {c s : ℝ} (hs : 0 ≤ s)
    (hd : ∀ u ∈ Icc (0 : ℝ) s, HasDerivAt γ (τ u) u)
    (hcone : ∀ u ∈ Icc (0 : ℝ) s, ⟪τ u, d⟫ ≤ c) :
    ⟪γ s - γ 0, d⟫ ≤ c * s := by
  let g : ℝ → ℝ := fun u => c * u - ⟪γ u - γ 0, d⟫
  have hg_deriv : ∀ u ∈ Icc (0 : ℝ) s, HasDerivAt g (c - ⟪τ u, d⟫) u := by
    intro u hu
    have hsub : HasDerivAt (fun t => γ t - γ 0) (τ u) u := (hd u hu).sub_const (γ 0)
    have hlin : HasDerivAt (fun t => c * t) c u := by simpa using (hasDerivAt_id u).const_mul c
    have hin : HasDerivAt (fun t => ⟪γ t - γ 0, d⟫) ⟪τ u, d⟫ u := by
      have := hsub.inner ℝ (hasDerivAt_const u d)
      simpa using this
    exact hlin.sub hin
  have hmono : MonotoneOn g (Icc 0 s) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
    · exact fun u hu => (hg_deriv u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hg_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hmem := interior_subset hu
      rw [(hg_deriv u hmem).deriv]
      linarith [hcone u hmem]
  have h0s := hmono ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
  simp only [g, mul_zero, sub_self, inner_zero_left] at h0s
  linarith

/-- 由切向锥下界 `μ ≤ ⟪τ u, τ₀⟫`（`‖τ₀‖ = 1`）直接推出弦长下界 `μ * s ≤ ‖γ s - γ 0‖`。 -/
theorem chord_norm_ge_of_deriv_cone {γ τ : ℝ → P} {τ₀ : P} {μ s : ℝ} (hs : 0 ≤ s)
    (hτ₀ : ‖τ₀‖ = 1)
    (hd : ∀ u ∈ Icc (0 : ℝ) s, HasDerivAt γ (τ u) u)
    (hcone : ∀ u ∈ Icc (0 : ℝ) s, μ ≤ ⟪τ u, τ₀⟫) :
    μ * s ≤ ‖γ s - γ 0‖ := by
  have h1 : ⟪γ s - γ 0, -τ₀⟫ ≤ (-μ) * s :=
    chord_proj_le_of_deriv_cone hs hd (fun u hu => by rw [inner_neg_right]; linarith [hcone u hu])
  have h2 : μ * s ≤ ⟪γ s - γ 0, τ₀⟫ := by rw [inner_neg_right] at h1; linarith
  have hcs : ⟪γ s - γ 0, τ₀⟫ ≤ ‖γ s - γ 0‖ := by
    calc ⟪γ s - γ 0, τ₀⟫ ≤ |⟪γ s - γ 0, τ₀⟫| := le_abs_self _
      _ ≤ ‖γ s - γ 0‖ * ‖τ₀‖ := abs_real_inner_le_norm _ _
      _ = ‖γ s - γ 0‖ := by rw [hτ₀, mul_one]
  exact h2.trans hcs

/-- 公共锚点处 `s = 0` 的退化情况：只要 `|σ| ≤ 1`，标签差 `≤` 距离。 -/
theorem abs_label_le_dist_at_anchor {P₀ d : P} {hP σ t : ℝ}
    (hd : ‖d‖ = 1) (ht : 0 ≤ t) (hσ : |σ| ≤ 1) :
    |(hP + σ * t) - hP| ≤ dist P₀ (P₀ + t • d) := by
  rw [add_sub_cancel_left, abs_mul, abs_of_nonneg ht,
    dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, hd, mul_one]
  nlinarith

/-- **纯投影尺度不变模板**：只需 `⟪q_curve - P₀, d⟫ ≤ c * s` 且 `(1 + c) * s ≤ (1 - |σ|) * t`，
    无需任何弦长下界或 Lipschitz 假定，即可得出 `|标签差| ≤ 距离`。 -/
theorem abs_label_le_dist_of_proj_cone {P₀ q_curve d : P} {hP η σ s t c : ℝ}
    (hd : ‖d‖ = 1) (hη : |η| ≤ 1) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hproj : ⟪q_curve - P₀, d⟫ ≤ c * s)
    (hratio : (1 + c) * s ≤ (1 - |σ|) * t) :
    |(hP + η * s) - (hP + σ * t)| ≤ dist q_curve (P₀ + t • d) := by
  have hdist : t - c * s ≤ dist q_curve (P₀ + t • d) := by
    have hcs := (le_abs_self _).trans (abs_real_inner_le_norm ((P₀ + t • d) - q_curve) d)
    rw [← dist_eq_norm, dist_comm, hd, mul_one] at hcs
    have heq : ⟪(P₀ + t • d) - q_curve, d⟫ = t - ⟪q_curve - P₀, d⟫ := by
      rw [show (P₀ + t • d) - q_curve = t • d - (q_curve - P₀) by module,
        inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hd]
      ring
    linarith
  have hlab : |(hP + η * s) - (hP + σ * t)| ≤ s + |σ| * t := by
    calc |(hP + η * s) - (hP + σ * t)| = |η * s - σ * t| := by ring_nf
      _ ≤ |η * s| + |σ * t| := abs_sub _ _
      _ = |η| * s + |σ| * t := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      _ ≤ 1 * s + |σ| * t := by nlinarith
      _ = s + |σ| * t := by ring
  linarith

/-- `|σ| ≤ 0.38` 的纯投影特化版：`(1 + c) * s ≤ 0.62 * t` 即得 `|标签差| ≤ 距离`。 -/
theorem abs_label_le_dist_of_proj_cone_038 {P₀ q_curve d : P} {hP η σ s t c : ℝ}
    (hd : ‖d‖ = 1) (hη : η ^ 2 = 1) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hσ : |σ| ≤ (0.38 : ℝ))
    (hproj : ⟪q_curve - P₀, d⟫ ≤ c * s)
    (hratio : (1 + c) * s ≤ (0.62 : ℝ) * t) :
    |(hP + η * s) - (hP + σ * t)| ≤ dist q_curve (P₀ + t • d) := by
  have hη_abs : |η| ≤ 1 := by nlinarith [sq_abs η, abs_nonneg η]
  exact abs_label_le_dist_of_proj_cone hd hη_abs hs ht hproj (by nlinarith)

/-- **锐利二次切向锥模板**（尺度不变，区分符号 `η * σ`）：
    若 `μ * s ≤ ‖q_curve - P₀‖` 且 `⟪q_curve - P₀, d⟫ ≤ c * s`，
    只需 `(1 - μ ^ 2) * s ^ 2 + 2 * (c - η * σ) * s * t ≤ (1 - σ ^ 2) * t ^ 2`。 -/
theorem abs_label_le_dist_of_quad_cone {P₀ q_curve d : P} {hP η σ s t c μ : ℝ}
    (hd : ‖d‖ = 1) (hη : η ^ 2 = 1) (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 ≤ μ)
    (hnorm : μ * s ≤ ‖q_curve - P₀‖)
    (hproj : ⟪q_curve - P₀, d⟫ ≤ c * s)
    (hquad : (1 - μ ^ 2) * s ^ 2 + 2 * (c - η * σ) * s * t ≤ (1 - σ ^ 2) * t ^ 2) :
    |(hP + η * s) - (hP + σ * t)| ≤ dist q_curve (P₀ + t • d) := by
  have hsq : ((hP + η * s) - (hP + σ * t)) ^ 2 ≤ dist q_curve (P₀ + t • d) ^ 2 := by
    have hdist_sq : dist q_curve (P₀ + t • d) ^ 2 =
        ‖q_curve - P₀‖ ^ 2 - 2 * t * ⟪q_curve - P₀, d⟫ + t ^ 2 := by
      rw [dist_eq_norm, show q_curve - (P₀ + t • d) = (q_curve - P₀) - t • d by module,
        norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, hd, mul_one,
        real_inner_smul_right]
      ring
    have hnorm_sq : μ ^ 2 * s ^ 2 ≤ ‖q_curve - P₀‖ ^ 2 := by
      nlinarith [mul_nonneg hμ hs, norm_nonneg (q_curve - P₀)]
    have hlab_sq : ((hP + η * s) - (hP + σ * t)) ^ 2 =
        s ^ 2 - 2 * η * σ * s * t + σ ^ 2 * t ^ 2 := by
      calc ((hP + η * s) - (hP + σ * t)) ^ 2
          = η ^ 2 * s ^ 2 - 2 * η * σ * s * t + σ ^ 2 * t ^ 2 := by ring
        _ = s ^ 2 - 2 * η * σ * s * t + σ ^ 2 * t ^ 2 := by rw [hη, one_mul]
    nlinarith
  have hsq' : |(hP + η * s) - (hP + σ * t)| ^ 2 ≤ dist q_curve (P₀ + t • d) ^ 2 := by
    rwa [sq_abs]
  nlinarith [abs_nonneg ((hP + η * s) - (hP + σ * t)), dist_nonneg (x := q_curve) (y := P₀ + t • d)]

/-- **端到端抽象主定理**：输入单位速率曲线的真实导数 `HasDerivAt γ (τ u) u` 与切向锥界，
    完全不假定标签 Lipschitz，直接推出 `|h(γ s) - h(γ 0 + t • d)| ≤ dist (γ s) (γ 0 + t • d)`。 -/
theorem abs_label_le_dist_unit_speed_cone {γ τ : ℝ → P} {τ₀ d : P}
    {hP η σ s t c μ : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 ≤ μ)
    (hτ₀ : ‖τ₀‖ = 1) (hd_norm : ‖d‖ = 1) (hη : η ^ 2 = 1)
    (hd : ∀ u ∈ Icc (0 : ℝ) s, HasDerivAt γ (τ u) u)
    (hcone_d : ∀ u ∈ Icc (0 : ℝ) s, ⟪τ u, d⟫ ≤ c)
    (hcone_τ : ∀ u ∈ Icc (0 : ℝ) s, μ ≤ ⟪τ u, τ₀⟫)
    (hquad : (1 - μ ^ 2) * s ^ 2 + 2 * (c - η * σ) * s * t ≤ (1 - σ ^ 2) * t ^ 2) :
    |(hP + η * s) - (hP + σ * t)| ≤ dist (γ s) (γ 0 + t • d) :=
  abs_label_le_dist_of_quad_cone hd_norm hη hs ht hμ
    (chord_norm_ge_of_deriv_cone hs hτ₀ hd hcone_τ)
    (chord_proj_le_of_deriv_cone hs hd hcone_d)
    hquad

/-- `η = -1` 时的渐近阈值形式（对应 C/T/B 三个真实案例）：
    若 `|σ| < 1`、`0 ≤ c + σ`、`μ = 1` 且 `2 * (c + σ) * s ≤ (1 - σ ^ 2) * t`，即成立 `label ≤ dist`。 -/
theorem abs_label_le_dist_unit_speed_cone_neg {γ τ : ℝ → P} {τ₀ d : P}
    {hP σ s t c μ : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 ≤ μ)
    (hτ₀ : ‖τ₀‖ = 1) (hd_norm : ‖d‖ = 1)
    (hd : ∀ u ∈ Icc (0 : ℝ) s, HasDerivAt γ (τ u) u)
    (hcone_d : ∀ u ∈ Icc (0 : ℝ) s, ⟪τ u, d⟫ ≤ c)
    (hcone_τ : ∀ u ∈ Icc (0 : ℝ) s, μ ≤ ⟪τ u, τ₀⟫)
    (hquad : (1 - μ ^ 2) * s ^ 2 + 2 * (c + σ) * s * t ≤ (1 - σ ^ 2) * t ^ 2) :
    |(hP - s) - (hP + σ * t)| ≤ dist (γ s) (γ 0 + t • d) := by
  have h := abs_label_le_dist_unit_speed_cone (hP := hP) (η := -1) (σ := σ)
    hs ht hμ hτ₀ hd_norm (by norm_num) hd hcone_d hcone_τ (by linarith)
  simpa [sub_eq_add_neg] using h

/-! ## 2. 抽象无支撑阻挡模板：法向正交 + 第二保护点行列式 -/

/-- 在 `K` 内光滑曲线内点处，任意支撑函数 `(a, v)` 的内法向量 `v - a • γ s` 必与切向量 `τ` 正交。 -/
theorem support_normal_perp_tangent {K : Set P} {γ : ℝ → P} {q τ : P} {a s : ℝ} {v : P}
    (hsup : Support K (γ s) q a v)
    (hd : HasDerivAt γ τ s)
    (hmem : ∀ᶠ u in 𝓝 s, γ u ∈ K) :
    ⟪v - a • γ s, τ⟫ = 0 := by
  let f : ℝ → ℝ := fun u => val a v (γ u)
  have hf_min : IsLocalMin f s := hmem.mono fun u hu => hsup.2.2.2 (γ u) hu
  have hf_deriv : HasDerivAt f (-2 * ⟪v - a • γ s, τ⟫) s := by
    have hnorm2 : HasDerivAt (fun u => ‖γ u‖ ^ 2) (2 * ⟪γ s, τ⟫) s := by
      have h1 := hd.inner ℝ hd
      have heq : (fun u => ‖γ u‖ ^ 2) = (fun u => ⟪γ u, γ u⟫) := by
        funext u; exact (real_inner_self_eq_norm_sq (γ u)).symm
      rw [heq]
      convert h1 using 1
      rw [real_inner_comm τ (γ s)]
      ring
    have hin : HasDerivAt (fun u => ⟪v, γ u⟫) ⟪v, τ⟫ s := by
      have h1 := (hasDerivAt_const s v).inner ℝ hd
      simpa using h1
    have hval := (hnorm2.const_mul a).sub (hin.const_mul 2)
    have hf_eq : f = (fun y => a * ‖γ y‖ ^ 2) - fun y => 2 * ⟪v, γ y⟫ := by
      funext y; simp [f, val]
    rw [hf_eq]
    convert hval using 1
    rw [inner_sub_left, real_inner_smul_left]
    ring
  have hzero : -2 * ⟪v - a • γ s, τ⟫ = 0 := hf_min.hasDerivAt_eq_zero hf_deriv
  linarith

/-- 二维平面内正交基分解：若 `‖ν‖ = ‖τ‖ = 1` 且 `⟪ν, τ⟫ = 0`、`⟪n, τ⟫ = 0`，则 `n = ⟪n, ν⟫ • ν`。 -/
theorem eq_smul_of_perp_unit {ν τ n : P}
    (hν : ‖ν‖ = 1) (hτ : ‖τ‖ = 1) (hντ : ⟪ν, τ⟫ = 0) (hnτ : ⟪n, τ⟫ = 0) :
    n = ⟪n, ν⟫ • ν := by
  have hν_sq : ν 0 ^ 2 + ν 1 ^ 2 = 1 := by
    have := norm2 ν; rw [hν] at this; nlinarith
  have hτ_sq : τ 0 ^ 2 + τ 1 ^ 2 = 1 := by
    have := norm2 τ; rw [hτ] at this; nlinarith
  have hdot : ν 0 * τ 0 + ν 1 * τ 1 = 0 := by rwa [dot2] at hντ
  have hndot : n 0 * τ 0 + n 1 * τ 1 = 0 := by rwa [dot2] at hnτ
  have hdet_sq : (ν 0 * τ 1 - ν 1 * τ 0) ^ 2 = 1 := by
    nlinarith [sq_nonneg (ν 0 * τ 0 + ν 1 * τ 1)]
  -- 先证 τ 与 (n - ⟪n, ν⟫ • ν) 正交，再用 (ν, τ) 线性无关得零
  let r : P := n - ⟪n, ν⟫ • ν
  have hrν : r 0 * ν 0 + r 1 * ν 1 = 0 := by
    have : r 0 * ν 0 + r 1 * ν 1 = ⟪r, ν⟫ := (dot2 r ν).symm
    rw [this]; dsimp only [r]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν]
    ring
  have hrτ : r 0 * τ 0 + r 1 * τ 1 = 0 := by
    have : r 0 * τ 0 + r 1 * τ 1 = ⟪r, τ⟫ := (dot2 r τ).symm
    rw [this]; dsimp only [r]
    rw [inner_sub_left, real_inner_smul_left, hnτ, hντ]; ring
  have hr0 : r 0 = 0 := by
    have : (ν 0 * τ 1 - ν 1 * τ 0) * r 0 = τ 1 * (r 0 * ν 0 + r 1 * ν 1) - ν 1 * (r 0 * τ 0 + r 1 * τ 1) := by ring
    rw [hrν, hrτ] at this
    have hsq : (ν 0 * τ 1 - ν 1 * τ 0) ^ 2 * r 0 = 0 := by
      rw [pow_two, mul_assoc, this]; ring
    rw [hdet_sq, one_mul] at hsq; exact hsq
  have hr1 : r 1 = 0 := by
    have : (ν 0 * τ 1 - ν 1 * τ 0) * r 1 = ν 0 * (r 0 * τ 0 + r 1 * τ 1) - τ 0 * (r 0 * ν 0 + r 1 * ν 1) := by ring
    rw [hrν, hrτ] at this
    have hsq : (ν 0 * τ 1 - ν 1 * τ 0) ^ 2 * r 1 = 0 := by
      rw [pow_two, mul_assoc, this]; ring
    rw [hdet_sq, one_mul] at hsq; exact hsq
  apply sub_eq_zero.mp
  apply PiLp.ext; intro i
  fin_cases i
  · exact hr0
  · exact hr1

/-- 若支撑点满足 `v - a • p = c • ν`（`0 ≤ c`）且 `q ≠ p`，则 `⟪ν, q - p⟫ < 0` 必矛盾。 -/
theorem no_support_of_normal_neg {K : Set P} {p q ν : P} {a c : ℝ} {v : P}
    (hsup : Support K p q a v) (hne : p ≠ q)
    (hn : v - a • p = c • ν) (hc : 0 ≤ c) (hneg : ⟪ν, q - p⟫ < 0) : False := by
  have heq : a * dist q p ^ 2 = 2 * c * ⟪ν, q - p⟫ := by
    have hsh := shifted a v q p
    rw [hsup.2.2.1, sub_self, hn, real_inner_smul_left] at hsh
    linarith
  have hdpos : 0 < dist q p ^ 2 := sq_pos_of_pos (dist_pos.mpr hne.symm)
  have ha0 : a = 0 := by nlinarith [hsup.1]
  have hc0 : c = 0 := by nlinarith
  have hv0 : v = 0 := by
    rw [ha0, zero_smul, sub_zero, hc0, zero_smul] at hn
    exact hn
  have hsum := hsup.2.1
  rw [ha0, hv0, norm_zero] at hsum
  norm_num at hsum

/-- 两点无支撑阻挡行列式：`blockDet ν p q z < 0` 排除以 `p` 处法向 `ν` 为方向的支撑圆。 -/
def blockDet (ν p q z : P) : ℝ :=
  dist z p ^ 2 * ⟪ν, q - p⟫ - dist q p ^ 2 * ⟪ν, z - p⟫

/-- **单位圆上的线性化恒等式**：当 `‖p‖ = 1` 时，`blockDet p p q z` 关于 `p` 完全线性！ -/
theorem blockDet_unit_circle_eq {p q z : P} (hp : ‖p‖ = 1) :
    blockDet p p q z =
      ⟪p, (‖z‖ ^ 2 - 1) • q - (‖q‖ ^ 2 - 1) • z⟫ + (‖q‖ ^ 2 - ‖z‖ ^ 2) := by
  unfold blockDet
  have hdz : dist z p ^ 2 = ‖z‖ ^ 2 + 1 - 2 * ⟪p, z⟫ := by
    rw [dist_eq_norm, norm_sub_sq_real, hp, real_inner_comm z p]; ring
  have hdq : dist q p ^ 2 = ‖q‖ ^ 2 + 1 - 2 * ⟪p, q⟫ := by
    rw [dist_eq_norm, norm_sub_sq_real, hp, real_inner_comm q p]; ring
  have hiq : ⟪p, q - p⟫ = ⟪p, q⟫ - 1 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hp]; ring
  have hiz : ⟪p, z - p⟫ = ⟪p, z⟫ - 1 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hp]; ring
  rw [hdz, hdq, hiq, hiz, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  ring

/-- **阻挡主定理**：若 `z ∈ K` 满足 `blockDet ν p q z < 0`（且 `0 ≤ c`、`0 < ⟪ν, q - p⟫`），
    则不可能存在 `Support K p q a v`。 -/
theorem no_support_of_blocker_det {K : Set P} {p q z ν : P} {a c : ℝ} {v : P}
    (hsup : Support K p q a v) (hz : z ∈ K) (hne : p ≠ q)
    (hn : v - a • p = c • ν) (hc : 0 ≤ c) (hpos : 0 < ⟪ν, q - p⟫)
    (hdet : blockDet ν p q z < 0) : False := by
  have heq : a * dist q p ^ 2 = 2 * c * ⟪ν, q - p⟫ := by
    have hsh := shifted a v q p
    rw [hsup.2.2.1, sub_self, hn, real_inner_smul_left] at hsh
    linarith
  have hge : 2 * c * ⟪ν, z - p⟫ ≤ a * dist z p ^ 2 := by
    have hsh := shifted a v z p
    have hle := hsup.2.2.2 z hz
    rw [hn, real_inner_smul_left] at hsh
    linarith
  have hdpos : 0 < dist q p ^ 2 := sq_pos_of_pos (dist_pos.mpr hne.symm)
  have hapos : 0 < a := by
    rcases hsup.1.eq_or_lt with ha0 | hap
    · subst ha0
      have hc0 : c = 0 := by nlinarith
      have hv0 : v = 0 := by simpa [hc0] using hn
      have hsum := hsup.2.1
      rw [hv0, norm_zero] at hsum
      norm_num at hsum
    · exact hap
  unfold blockDet at hdet
  have hmul : a * (dist z p ^ 2 * ⟪ν, q - p⟫ - dist q p ^ 2 * ⟪ν, z - p⟫) < 0 :=
    mul_neg_of_pos_of_neg hapos hdet
  have hnn : 0 ≤ a * (dist z p ^ 2 * ⟪ν, q - p⟫ - dist q p ^ 2 * ⟪ν, z - p⟫) := by
    calc a * (dist z p ^ 2 * ⟪ν, q - p⟫ - dist q p ^ 2 * ⟪ν, z - p⟫)
        = (a * dist z p ^ 2) * ⟪ν, q - p⟫ - (a * dist q p ^ 2) * ⟪ν, z - p⟫ := by ring
      _ ≥ (2 * c * ⟪ν, z - p⟫) * ⟪ν, q - p⟫ - (2 * c * ⟪ν, q - p⟫) * ⟪ν, z - p⟫ := by
          rw [heq]; nlinarith
      _ = 0 := by ring
  linarith

/-- **保护射线精确因式分解**：`z = P₀ + (lam * t) • d` 与 `q = P₀ + t • d` 的 `blockDet` 恒等式。 -/
theorem blockDet_ray_eq (ν p P₀ d : P) (hd : ‖d‖ = 1) (t lam : ℝ) :
    blockDet ν p (P₀ + t • d) (P₀ + (lam * t) • d) =
      (lam - 1) * t *
        (2 * ⟪P₀ - p, d⟫ * ⟪ν, P₀ - p⟫ - dist P₀ p ^ 2 * ⟪ν, d⟫
          + (lam + 1) * t * ⟪ν, P₀ - p⟫ + lam * t ^ 2 * ⟪ν, d⟫) := by
  unfold blockDet
  have hq : dist (P₀ + t • d) p ^ 2 = dist P₀ p ^ 2 + 2 * t * ⟪P₀ - p, d⟫ + t ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, show P₀ + t • d - p = (P₀ - p) + t • d by module,
      norm_add_sq_real, norm_smul, Real.norm_eq_abs, hd, mul_one, sq_abs, real_inner_smul_right]
    ring
  have hz : dist (P₀ + (lam * t) • d) p ^ 2 =
      dist P₀ p ^ 2 + 2 * (lam * t) * ⟪P₀ - p, d⟫ + (lam * t) ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, show P₀ + (lam * t) • d - p = (P₀ - p) + (lam * t) • d by module,
      norm_add_sq_real, norm_smul, Real.norm_eq_abs, hd, mul_one, sq_abs, real_inner_smul_right]
    ring
  have hiq : ⟪ν, (P₀ + t • d) - p⟫ = ⟪ν, P₀ - p⟫ + t * ⟪ν, d⟫ := by
    rw [show (P₀ + t • d) - p = (P₀ - p) + t • d by module, inner_add_right, real_inner_smul_right]
  have hiz : ⟪ν, (P₀ + (lam * t) • d) - p⟫ = ⟪ν, P₀ - p⟫ + (lam * t) * ⟪ν, d⟫ := by
    rw [show (P₀ + (lam * t) • d) - p = (P₀ - p) + (lam * t) • d by module, inner_add_right, real_inner_smul_right]
  rw [hq, hz, hiq, hiz]
  ring

/-- **单位圆弧内点支撑法向正性与阻挡推论**：
    若 `‖p‖ = 1`、`1 < ‖q‖`、`‖p₀‖ = 1` (`p₀ ≠ p`, `p₀ ∈ K`) 且 `v - a • p = c • p`，
    则必有 `0 < c`、`0 ≤ ⟪p, q - p⟫` 及 `∀ z ∈ K, 0 ≤ blockDet p p q z`
    （`⟪p, q - p⟫ = 0` 对应切线支撑 `a = 0, v = c • p`，此时 `blockDet = -dist q p ^ 2 * ⟪p, z - p⟫ ≥ 0` 同样成立！）。 -/
theorem circle_support_pos_and_block {K : Set P} {p q p₀ : P} {a c : ℝ} {v : P}
    (hsup : Support K p q a v)
    (hp : ‖p‖ = 1) (hq : 1 < ‖q‖)
    (hp₀_mem : p₀ ∈ K) (hp₀_norm : ‖p₀‖ = 1) (hp₀_ne : p₀ ≠ p)
    (hn : v - a • p = c • p) :
    0 < c ∧ 0 ≤ ⟪p, q - p⟫ ∧ ∀ z ∈ K, 0 ≤ blockDet p p q z := by
  have hne : p ≠ q := by intro h; rw [h] at hp; linarith
  have hq_id : 2 * ⟪p, q - p⟫ = (‖q‖ ^ 2 - 1) - dist q p ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, hp, inner_sub_right, real_inner_self_eq_norm_sq, hp,
      real_inner_comm q p]
    ring
  have hp₀_id : 2 * ⟪p, p₀ - p⟫ = -(dist p₀ p ^ 2) := by
    rw [dist_eq_norm, norm_sub_sq_real, hp₀_norm, hp, inner_sub_right, real_inner_self_eq_norm_sq, hp,
      real_inner_comm p₀ p]
    ring
  have hq_eq : a * dist q p ^ 2 = 2 * c * ⟪p, q - p⟫ := by
    have hsh := shifted a v q p
    rw [hsup.2.2.1, sub_self, hn, real_inner_smul_left] at hsh
    linarith
  have hp₀_le : 2 * c * ⟪p, p₀ - p⟫ ≤ a * dist p₀ p ^ 2 := by
    have hsh := shifted a v p₀ p
    have hle := hsup.2.2.2 p₀ hp₀_mem
    rw [hn, real_inner_smul_left] at hsh
    linarith
  have hd0 : 0 < dist p₀ p ^ 2 := sq_pos_of_pos (dist_pos.mpr hp₀_ne)
  have hdq : 0 < dist q p ^ 2 := sq_pos_of_pos (dist_pos.mpr hne.symm)
  have hac : 0 ≤ a + c := by
    have h1 : -(c * dist p₀ p ^ 2) ≤ a * dist p₀ p ^ 2 := by
      calc -(c * dist p₀ p ^ 2) = c * (-(dist p₀ p ^ 2)) := by ring
        _ = c * (2 * ⟪p, p₀ - p⟫) := by rw [← hp₀_id]
        _ = 2 * c * ⟪p, p₀ - p⟫ := by ring
        _ ≤ a * dist p₀ p ^ 2 := hp₀_le
    nlinarith
  have hrel : (a + c) * dist q p ^ 2 = c * (‖q‖ ^ 2 - 1) := by
    calc (a + c) * dist q p ^ 2 = a * dist q p ^ 2 + c * dist q p ^ 2 := by ring
      _ = c * (2 * ⟪p, q - p⟫) + c * dist q p ^ 2 := by rw [hq_eq]; ring
      _ = c * (2 * ⟪p, q - p⟫ + dist q p ^ 2) := by ring
      _ = c * (‖q‖ ^ 2 - 1) := by rw [hq_id]; ring
  have hq2 : 0 < ‖q‖ ^ 2 - 1 := by nlinarith
  have hc_pos : 0 < c := by
    have hc_nn : 0 ≤ c := by nlinarith
    rcases hc_nn.eq_or_lt with hc0 | hcp
    · exfalso
      have ha0 : a = 0 := by nlinarith
      have hv0 : v = 0 := by simpa [ha0, ← hc0] using hn
      have hsum := hsup.2.1
      rw [ha0, hv0, norm_zero] at hsum
      norm_num at hsum
    · exact hcp
  have hinner_nn : 0 ≤ ⟪p, q - p⟫ := by
    by_contra! hneg
    exact no_support_of_normal_neg hsup hne hn hc_pos.le hneg
  refine ⟨hc_pos, hinner_nn, fun z hz => ?_⟩
  rcases hinner_nn.eq_or_lt with h0 | hpos
  · have ha0 : a = 0 := by rw [← h0, mul_zero] at hq_eq; nlinarith
    have hz_le : 2 * c * ⟪p, z - p⟫ ≤ 0 := by
      have hsh := shifted a v z p
      have hle := hsup.2.2.2 z hz
      rw [hn, real_inner_smul_left, ha0, zero_mul, zero_sub] at hsh
      rw [ha0] at hle
      linarith
    have hiz : ⟪p, z - p⟫ ≤ 0 := by nlinarith
    unfold blockDet
    rw [← h0, mul_zero, zero_sub]
    nlinarith
  · by_contra! hneg
    exact no_support_of_blocker_det hsup hz hne hn hc_pos.le hpos hneg

/-- **单位圆对保护射线前驱 `q_{l-1} = C + (ρ * t) • d` 的无支撑阻挡推论**。 -/
theorem circle_no_support_of_prev_guard {K : Set P} {p C d p₀ : P} {a c t ρ : ℝ} {v : P}
    (hsup : Support K p (C + t • d) a v)
    (hp : ‖p‖ = 1) (hC : ‖C‖ = 1) (hd : ‖d‖ = 1)
    (hq_out : 1 < ‖C + t • d‖)
    (hp₀_mem : p₀ ∈ K) (hp₀_norm : ‖p₀‖ = 1) (hp₀_ne : p₀ ≠ p)
    (hprev_mem : C + (ρ * t) • d ∈ K)
    (hn : v - a • p = c • p)
    (ht : 0 < t) (hρ : 1 < ρ)
    (hquad : ρ * ⟪p, d⟫ * t ^ 2 < ((ρ + 1) / 2) * dist C p ^ 2 * t + dist C p ^ 2 * ⟪C, d⟫) :
    False := by
  have hblk := (circle_support_pos_and_block hsup hp hq_out hp₀_mem hp₀_norm hp₀_ne hn).2.2 _ hprev_mem
  rw [blockDet_ray_eq p p C d hd t ρ] at hblk
  have hE : ⟪p, C - p⟫ = -(dist C p ^ 2) / 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, hC, hp, inner_sub_right, real_inner_self_eq_norm_sq, hp,
      real_inner_comm C p]
    ring
  have hBF : ⟪C - p, d⟫ + ⟪p, d⟫ = ⟪C, d⟫ := by
    rw [← inner_add_left, sub_add_cancel]
  have hsimp :
      2 * ⟪C - p, d⟫ * ⟪p, C - p⟫ - dist C p ^ 2 * ⟪p, d⟫
        + (ρ + 1) * t * ⟪p, C - p⟫ + ρ * t ^ 2 * ⟪p, d⟫
      = ρ * ⟪p, d⟫ * t ^ 2 - ((ρ + 1) / 2) * dist C p ^ 2 * t - dist C p ^ 2 * ⟪C, d⟫ := by
    rw [hE]
    linear_combination -dist C p ^ 2 * hBF
  rw [hsimp] at hblk
  have hpos : 0 < (ρ - 1) * t := mul_pos (sub_pos.mpr hρ) ht
  nlinarith

/-- 统一尺度拆分模板：若 `label ≤ dist` 与 `no_support` 互补覆盖 `(s, t)`，直接得到 `Agrees`。 -/
theorem agrees_of_label_or_no_support {D : RealConfigJointData} {W : Set P} {x y : Site}
    (h : |y.2 - x.2| ≤ dist x.1 y.1 ∨ ∀ s v, ¬ Support W x.1 y.1 s v) :
    Agrees D W x y := by
  intro s v hsup hlt
  rcases h with hle | hno
  · linarith
  · exact (hno s v hsup).elim

/-! ## 3. 实际保护射线斜率严格有理界（`Slopes20.lean`） -/

private lemma list_getD_le_of_forall {l : List ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ x ∈ l, x ≤ b) (n : ℕ) : l.getD n 0 ≤ b := by
  rw [List.getD_eq_getElem?_getD]
  cases hx : l[n]? with
  | none => exact hb
  | some a => exact h a (List.mem_of_getElem? hx)

private lemma list_getD_ge_of_forall {l : List ℝ} {b : ℝ} (hb : b ≤ 0)
    (h : ∀ x ∈ l, b ≤ x) (n : ℕ) : b ≤ l.getD n 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases hx : l[n]? with
  | none => exact hb
  | some a => exact h a (List.mem_of_getElem? hx)

theorem coeffC_bounds (n : ℕ) : 0 ≤ coeffC n ∧ coeffC n ≤ (0.3173 : ℝ) := by
  unfold coeffC
  constructor
  · apply list_getD_ge_of_forall (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> norm_num
  · apply list_getD_le_of_forall (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> norm_num

theorem coeffC_tail_eq {n : ℕ} (hn : 39 ≤ n) : coeffC n = (0.28814954763250206 : ℝ) := by
  have hm : min n 45 ∈ ({39, 40, 41, 42, 43, 44, 45} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  unfold coeffC
  rcases hm with h|h|h|h|h|h|h <;> rw [h] <;> norm_num

theorem coeffC_tail_bounds {n : ℕ} (hn : 39 ≤ n) : 0 ≤ coeffC n ∧ coeffC n ≤ (0.2882 : ℝ) := by
  rw [coeffC_tail_eq hn]; norm_num

theorem coeffC_le_038 (n : ℕ) : |coeffC n| ≤ (0.38 : ℝ) := by
  have ⟨h0, h1⟩ := coeffC_bounds n
  rw [abs_of_nonneg h0]; linarith

theorem coeffB_bounds (n : ℕ) : 0 ≤ coeffB n ∧ coeffB n ≤ (0.3646 : ℝ) := by
  unfold coeffB
  constructor
  · apply list_getD_ge_of_forall (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> norm_num
  · apply list_getD_le_of_forall (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> norm_num

theorem coeffB_tail_eq {n : ℕ} (hn : 39 ≤ n) : coeffB n = (0.33303454371876795 : ℝ) := by
  have hm : min n 45 ∈ ({39, 40, 41, 42, 43, 44, 45} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  unfold coeffB
  rcases hm with h|h|h|h|h|h|h <;> rw [h] <;> norm_num

theorem coeffB_tail_bounds {n : ℕ} (hn : 39 ≤ n) : 0 ≤ coeffB n ∧ coeffB n ≤ (0.3331 : ℝ) := by
  rw [coeffB_tail_eq hn]; norm_num

theorem coeffB_le_038 (n : ℕ) : |coeffB n| ≤ (0.38 : ℝ) := by
  have ⟨h0, h1⟩ := coeffB_bounds n
  rw [abs_of_nonneg h0]; linarith

theorem coeffT_bounds (n : ℕ) : (-0.2538 : ℝ) ≤ coeffT n ∧ coeffT n ≤ (0.0886 : ℝ) := by
  unfold coeffT
  constructor
  · apply list_getD_ge_of_forall (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> norm_num
  · apply list_getD_le_of_forall (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> norm_num

theorem coeffT_tail_eq {n : ℕ} (hn : 39 ≤ n) : coeffT n = (0.07779388949422088 : ℝ) := by
  have hm : min n 45 ∈ ({39, 40, 41, 42, 43, 44, 45} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  unfold coeffT
  rcases hm with h|h|h|h|h|h|h <;> rw [h] <;> norm_num

theorem coeffT_tail_bounds {n : ℕ} (hn : 39 ≤ n) : 0 ≤ coeffT n ∧ coeffT n ≤ (0.0778 : ℝ) := by
  rw [coeffT_tail_eq hn]; norm_num

theorem coeffT_le_038 (n : ℕ) : |coeffT n| ≤ (0.38 : ℝ) := by
  have ⟨h0, h1⟩ := coeffT_bounds n
  rw [abs_le]; constructor <;> linarith

/-! ## 4. 真实案例 C：`p.central` 对 `p.rc` -/

private lemma core_subset_K (p : Plan) : p.Core ⊆ p.built.K := fun _ hz =>
  Or.inl (Or.inl (Or.inl hz))

private lemma mirrorX_core_subset_K (p : Plan) : mirrorX '' p.Core ⊆ p.built.K := by
  rintro _ ⟨z, hz, rfl⟩
  exact Or.inr ⟨z, Or.inl (Or.inl hz), rfl⟩

private lemma central_pt_mem_Core (p : Plan) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    centralArcPt p.X u ∈ p.Core := by
  have h1 : centralArcPt p.X u ∈ ground p.central :=
    ⟨(centralArcPt p.X u, centralArcLabel p.X u), ⟨u, hu, rfl⟩, rfl⟩
  unfold Plan.Core Plan.head Plan.primary
  simp only [ground_union]
  exact Or.inl (Or.inl (Or.inl h1))

private lemma central_pt_mem_K (p : Plan) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    centralArcPt p.X u ∈ p.built.K :=
  core_subset_K p (central_pt_mem_Core p hu)

private lemma full_central_arc_mem_K (p : Plan) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (4 * p.X)) :
    unitVec (π / 2 - 2 * p.X + s) ∈ p.built.K := by
  have hX := p.pars.hX_pos
  rcases le_total s (2 * p.X) with h | h
  · let u := 1 - s / (2 * p.X)
    have hu : u ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [(div_le_one (by linarith : (0 : ℝ) < 2 * p.X)).mpr h],
       by linarith [div_nonneg hs.1 (by linarith : (0 : ℝ) ≤ 2 * p.X)]⟩
    have heq : unitVec (π / 2 - 2 * p.X + s) = centralArcPt p.X u := by
      unfold centralArcPt u; congr 1; field_simp; ring
    rw [heq]; exact central_pt_mem_K p hu
  · let u := (s - 2 * p.X) / (2 * p.X)
    have hu : u ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) (by linarith),
       (div_le_one (by linarith : (0 : ℝ) < 2 * p.X)).mpr (by linarith [hs.2])⟩
    have hang : π / 2 - 2 * p.X + s = π - (π / 2 - 2 * p.X * u) := by
      unfold u; field_simp; ring
    have heq : unitVec (π / 2 - 2 * p.X + s) = mirrorX (centralArcPt p.X u) := by
      apply PiLp.ext; intro i
      fin_cases i
      · change cos (π / 2 - 2 * p.X + s) = mirrorX (centralArcPt p.X u) 0
        rw [mirrorX_apply_zero, hang, Real.cos_pi_sub]; rfl
      · change sin (π / 2 - 2 * p.X + s) = mirrorX (centralArcPt p.X u) 1
        rw [mirrorX_apply_one, hang, Real.sin_pi_sub]; rfl
    rw [heq]
    exact mirrorX_core_subset_K p ⟨centralArcPt p.X u, central_pt_mem_Core p hu, rfl⟩

private lemma rc_guard_mem_K (p : Plan) (l : ℕ) :
    guardRayPt (centralC p.X) 0.21 0.04 1.18 l ∈ p.built.K := by
  apply core_subset_K p
  unfold Plan.Core Plan.head Plan.outer Plan.rc
  simp only [ground_union, ground_ray]
  exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr ⟨l, rfl⟩)))))

private lemma rt_guard_mem_K (p : Plan) (l : ℕ) :
    guardRayPt p.T 0.688 0.18 1.18 l ∈ p.built.K := by
  apply core_subset_K p
  unfold Plan.Core Plan.head Plan.outer Plan.rt Plan.topSite
  simp only [ground_union, ground_ray]
  exact Or.inr (Or.inl (Or.inr (Or.inr ⟨l, rfl⟩)))

private lemma plan_X_sharp (p : Plan) :
    (0.739085 : ℝ) < p.X ∧ p.X < (0.739086 : ℝ) := by
  have h := dottie_X_tight p.pars.hX_ioo p.pars.hcosX
  unfold XIv Iv.mem XLoZ XHiZ SR S at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma caseC_alpha_bounds (p : Plan) :
    let α := 2 * p.X + 0.21 - π / 2
    (0.11737 : ℝ) < α ∧ α < (0.11738 : ℝ) ∧
    (0.99311 : ℝ) < cos α ∧ cos α < (0.99313 : ℝ) ∧
    (0.11710 : ℝ) < sin α ∧ sin α < (0.11712 : ℝ) := by
  intro α
  have ⟨hXlo, hXhi⟩ := plan_X_sharp p
  have hπlo : (3.141592 : ℝ) < π := Real.pi_gt_d6
  have hπhi : π < (3.141593 : ℝ) := Real.pi_lt_d6
  have hαlo : (0.11737 : ℝ) < α := by unfold α; linarith
  have hαhi : α < (0.11738 : ℝ) := by unfold α; linarith
  have hαnn : 0 ≤ α := by linarith
  have hc1 := Real.one_sub_sq_div_two_le_cos (x := α)
  have hc2 := cos_le_taylor4 hαnn
  have hs1 := sin_ge_sub_cube hαnn
  have hs2 := sin_le_taylor5 hαnn
  have hsq_lo : (0.11737 : ℝ) ^ 2 ≤ α ^ 2 := by nlinarith
  have hsq_hi : α ^ 2 ≤ (0.11738 : ℝ) ^ 2 := by nlinarith
  have hcu_lo : (0.11737 : ℝ) ^ 3 ≤ α ^ 3 := by nlinarith
  have hcu_hi : α ^ 3 ≤ (0.11738 : ℝ) ^ 3 := by nlinarith
  have hqu_hi : α ^ 4 ≤ (0.11738 : ℝ) ^ 4 := by nlinarith
  have hfi_hi : α ^ 5 ≤ (0.11738 : ℝ) ^ 5 := by nlinarith
  exact ⟨hαlo, hαhi, by linarith, by linarith, by linarith, by linarith⟩

/-- 中央圆弧内点支撑必推出内法向共线（供 `l ≥ 1` 与 `l = 0` 共用）。 -/
private lemma caseC_support_normal_collinear (p : Plan) {s : ℝ} {q : P} {a : ℝ} {v : P}
    (hs : s ∈ Ioc (0 : ℝ) (2 * p.X))
    (hsup : Support p.built.K (unitVec (π / 2 - 2 * p.X + s)) q a v) :
    v - a • unitVec (π / 2 - 2 * p.X + s) =
      ⟪v - a • unitVec (π / 2 - 2 * p.X + s), unitVec (π / 2 - 2 * p.X + s)⟫ •
        unitVec (π / 2 - 2 * p.X + s) := by
  let θC := π / 2 - 2 * p.X
  let γ : ℝ → P := fun u => unitVec (θC + u)
  let τ : P := normalVec (θC + s)
  have hγ_deriv : HasDerivAt γ τ s := by
    have h1 : HasDerivAt (fun u : ℝ => θC + u) 1 s := (hasDerivAt_id s).const_add θC
    have h2 : HasDerivAt unitVec (normalVec (θC + s)) (θC + s) := hasDerivAt_unitVec (θC + s)
    exact (h2.scomp s h1).congr_deriv (by simp [τ])
  have hγ_mem : ∀ᶠ u in 𝓝 s, γ u ∈ p.built.K := by
    have hopen : Ioo (0 : ℝ) (4 * p.X) ∈ 𝓝 s :=
      Ioo_mem_nhds hs.1 (by linarith [hs.2, p.pars.hX_pos])
    exact Filter.mem_of_superset hopen fun u hu => full_central_arc_mem_K p (Ioo_subset_Icc_self hu)
  have hperp : ⟪v - a • γ s, τ⟫ = 0 := support_normal_perp_tangent hsup hγ_deriv hγ_mem
  have hντ : ⟪γ s, τ⟫ = 0 := by
    rw [dot2]
    change cos (θC + s) * (-sin (θC + s)) + sin (θC + s) * cos (θC + s) = 0
    ring
  have hτ_norm : ‖τ‖ = 1 := by
    have h := norm2 τ
    have h0 : τ 0 = -sin (θC + s) := rfl
    have h1 : τ 1 = cos (θC + s) := rfl
    rw [h0, h1] at h
    have hsc := Real.sin_sq_add_cos_sq (θC + s)
    nlinarith [norm_nonneg τ]
  exact eq_smul_of_perp_unit (norm_unitVec _) hτ_norm hντ hperp

private lemma caseC_C_ne_arc (p : Plan) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) (2 * p.X)) :
    centralC p.X ≠ unitVec (π / 2 - 2 * p.X + s) := by
  intro heq
  have hd := norm_unitVec_sub_unitVec_sq (π / 2 - 2 * p.X) (π / 2 - 2 * p.X + s)
  change dist (centralC p.X) (unitVec (π / 2 - 2 * p.X + s)) ^ 2 = _ at hd
  rw [heq, dist_self, zero_pow (by norm_num : 2 ≠ 0),
    show (π / 2 - 2 * p.X - (π / 2 - 2 * p.X + s)) / 2 = -(s / 2) by ring, sin_neg, neg_sq] at hd
  have hsp : 0 < sin (s / 2) :=
    sin_pos_of_pos_of_lt_pi (by linarith [hs.1])
      (by linarith [hs.2, (plan_X_sharp p).2, pi_gt_three])
  nlinarith

private lemma caseC_q_out (p : Plan) {t : ℝ} (ht_pos : 0 < t) :
    1 < ‖centralC p.X + t • unitVec 0.21‖ := by
  have ⟨_, _, hCd_lo, _, _, _⟩ := caseC_alpha_bounds p
  have hCd_eq : ⟪centralC p.X, unitVec 0.21⟫ = cos (2 * p.X + 0.21 - π / 2) := by
    unfold centralC
    rw [inner_unitVec_unitVec, show π / 2 - 2 * p.X - 0.21 = -(2 * p.X + 0.21 - π / 2) by ring, cos_neg]
  have hsq : ‖centralC p.X + t • unitVec 0.21‖ ^ 2 =
      1 + 2 * t * ⟪centralC p.X, unitVec 0.21⟫ + t ^ 2 := by
    rw [norm_add_sq_real, show ‖centralC p.X‖ = 1 from norm_unitVec _, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht_pos, norm_unitVec, mul_one, real_inner_smul_right]
    ring
  nlinarith [norm_nonneg (centralC p.X + t • unitVec 0.21)]

private lemma caseC_support_prev_quad (p : Plan) {s t a : ℝ} {v : P} {l : ℕ}
    (hs : s ∈ Ioc (0 : ℝ) (2 * p.X)) (hl : 1 ≤ l)
    (ht_eq : t = 0.04 * ((1.18 : ℝ) ^ l)⁻¹)
    (hsup : Support p.built.K (unitVec (π / 2 - 2 * p.X + s))
      (centralC p.X + t • unitVec 0.21) a v) :
    (1.09 : ℝ) * (4 * sin (s / 2) ^ 2) * t +
      (4 * sin (s / 2) ^ 2) * cos (2 * p.X + 0.21 - π / 2) ≤
      (1.18 : ℝ) * cos (s - (2 * p.X + 0.21 - π / 2)) * t ^ 2 := by
  have ht_pos : 0 < t := by rw [ht_eq]; positivity
  have hn_eq := caseC_support_normal_collinear p hs hsup
  have hC_mem : centralC p.X ∈ p.built.K := by
    rw [← centralArcPt_one p.X]; exact central_pt_mem_K p ⟨zero_le_one, le_rfl⟩
  have hprev_eq : centralC p.X + ((1.18 : ℝ) * t) • unitVec 0.21 =
      guardRayPt (centralC p.X) 0.21 0.04 1.18 (l - 1) := by
    unfold guardRayPt; congr 1; congr 1; rw [ht_eq]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
    change (1.18 : ℝ) * (0.04 * ((1.18 : ℝ) ^ (k + 1))⁻¹) = 0.04 * ((1.18 : ℝ) ^ k)⁻¹
    rw [pow_succ']; field_simp
  have hprev_mem : centralC p.X + ((1.18 : ℝ) * t) • unitVec 0.21 ∈ p.built.K := by
    rw [hprev_eq]; exact rc_guard_mem_K p (l - 1)
  have hA : dist (centralC p.X) (unitVec (π / 2 - 2 * p.X + s)) ^ 2 = 4 * sin (s / 2) ^ 2 := by
    unfold centralC
    rw [norm_unitVec_sub_unitVec_sq,
      show (π / 2 - 2 * p.X - (π / 2 - 2 * p.X + s)) / 2 = -(s / 2) by ring, sin_neg, neg_sq]
  have hF : ⟪unitVec (π / 2 - 2 * p.X + s), unitVec 0.21⟫ =
      cos (s - (2 * p.X + 0.21 - π / 2)) := by
    rw [inner_unitVec_unitVec]; congr 1; ring
  have hCd_eq : ⟪centralC p.X, unitVec 0.21⟫ = cos (2 * p.X + 0.21 - π / 2) := by
    unfold centralC
    rw [inner_unitVec_unitVec, show π / 2 - 2 * p.X - 0.21 = -(2 * p.X + 0.21 - π / 2) by ring, cos_neg]
  by_contra! hlt
  apply circle_no_support_of_prev_guard hsup (norm_unitVec _) (norm_unitVec _) (norm_unitVec _)
    (caseC_q_out p ht_pos) hC_mem (norm_unitVec _) (caseC_C_ne_arc p hs) hprev_mem hn_eq
    ht_pos (by norm_num)
  rw [hA, hF, hCd_eq]; linarith

private lemma caseC_dist_sq_eq (p : Plan) (s t : ℝ) :
    let α := 2 * p.X + 0.21 - π / 2
    dist (unitVec (π / 2 - 2 * p.X + s)) (centralC p.X + t • unitVec 0.21) ^ 2 =
      4 * sin (s / 2) ^ 2 + 2 * t * (2 * sin (s / 2) * sin (s / 2 - α)) + t ^ 2 := by
  intro α
  have hA : dist (centralC p.X) (unitVec (π / 2 - 2 * p.X + s)) ^ 2 = 4 * sin (s / 2) ^ 2 := by
    unfold centralC
    rw [norm_unitVec_sub_unitVec_sq,
      show (π / 2 - 2 * p.X - (π / 2 - 2 * p.X + s)) / 2 = -(s / 2) by ring, sin_neg, neg_sq]
  have hB : ⟪centralC p.X - unitVec (π / 2 - 2 * p.X + s), unitVec 0.21⟫ =
      2 * sin (s / 2) * sin (s / 2 - α) := by
    rw [inner_sub_left]
    unfold centralC
    rw [inner_unitVec_unitVec, inner_unitVec_unitVec,
      show π / 2 - 2 * p.X - 0.21 = -α by unfold α; ring, cos_neg,
      show π / 2 - 2 * p.X + s - 0.21 = s - α by unfold α; ring]
    have htrig : cos α - cos (s - α) = 2 * sin (s / 2) * sin (s / 2 - α) := by
      have h1 := Real.cos_add (s / 2) (α - s / 2)
      have h2 := Real.cos_sub (s / 2) (α - s / 2)
      rw [show s / 2 + (α - s / 2) = α by ring] at h1
      rw [show s / 2 - (α - s / 2) = s - α by ring] at h2
      have hsn : sin (α - s / 2) = -sin (s / 2 - α) := by
        rw [show α - s / 2 = -(s / 2 - α) by ring, sin_neg]
      rw [hsn] at h1 h2
      linarith
    exact htrig
  rw [dist_comm, dist_eq_norm,
    show (centralC p.X + t • unitVec 0.21) - unitVec (π / 2 - 2 * p.X + s) =
      (centralC p.X - unitVec (π / 2 - 2 * p.X + s)) + t • unitVec 0.21 by module,
    norm_add_sq_real, norm_smul, Real.norm_eq_abs, norm_unitVec, mul_one, sq_abs,
    real_inner_smul_right, ← dist_eq_norm, hA, hB]
  ring

private lemma four_sin_half_sq_ge {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2) :
    s ^ 2 - s ^ 4 / 12 ≤ 4 * sin (s / 2) ^ 2 := by
  have hu : 0 ≤ s / 2 := by linarith
  have h1 := sin_ge_sub_cube hu
  have hsq_le : (s / 2) ^ 2 ≤ 1 := by nlinarith
  have hpos : 0 ≤ s / 2 - (s / 2) ^ 3 / 6 := by nlinarith
  have hsq : (s / 2 - (s / 2) ^ 3 / 6) ^ 2 ≤ sin (s / 2) ^ 2 := by nlinarith
  nlinarith [sq_nonneg (s ^ 3)]

/-- 真实案例 C 的统一弧长参数化引理：对 `u ∈ [0, 1]` 令 `s = 2 * p.X * (1 - u)`。 -/
private lemma tail_prev_ineq {s t α : ℝ}
    (hs_pos : 0 < s) (hs_148 : s ≤ 1.48) (ht_pos : 0 < t)
    (hsmall : t ≤ 0.905 * s) (hαlo : 0.11737 < α) (hαhi : α < 0.11738) :
    (1.18 : ℝ) * (1 - (max 0 (s - α)) ^ 2 / 2 + (max 0 (s - α)) ^ 4 / 24) * t ^ 2 <
      ((1.09 : ℝ) * t + (0.99311 : ℝ)) * (s ^ 2 - s ^ 4 / 12) := by
  let w := max (0 : ℝ) (s - α)
  have hw_nn : 0 ≤ w := le_max_left _ _
  have hw_hi : w ≤ 1.37 := max_le (by norm_num) (by linarith)
  have hw2_le : w ^ 2 ≤ (1.37 : ℝ) ^ 2 := by nlinarith
  have hF_nn : 0 ≤ 1 - w ^ 2 / 2 + w ^ 4 / 24 := by
    have : 1 - w ^ 2 / 2 + w ^ 4 / 24 = (1 - w ^ 2 / 4) ^ 2 - w ^ 4 / 48 := by ring
    nlinarith [sq_nonneg (w ^ 2)]
  have ht_max : t ^ 2 ≤ (0.905 * s) ^ 2 := by
    have := mul_le_mul hsmall hsmall ht_pos.le (by linarith)
    linarith
  have hmid : (1.18 : ℝ) * (1 - w ^ 2 / 2 + w ^ 4 / 24) * t ^ 2 ≤
      (1.18 : ℝ) * (1 - w ^ 2 / 2 + w ^ 4 / 24) * (0.905 * s) ^ 2 := by
    exact mul_le_mul_of_nonneg_left ht_max (mul_nonneg (by norm_num) hF_nn)
  have hmono4 : ∀ w₁ w₂ : ℝ, 0 ≤ w₁ → w₁ ≤ w₂ → w₂ ≤ 1.37 →
      1 - w₂ ^ 2 / 2 + w₂ ^ 4 / 24 ≤ 1 - w₁ ^ 2 / 2 + w₁ ^ 4 / 24 := by
    intro w₁ w₂ h1 h12 h2
    have hd : (1 - w₁ ^ 2 / 2 + w₁ ^ 4 / 24) - (1 - w₂ ^ 2 / 2 + w₂ ^ 4 / 24) =
        (w₂ - w₁) * (w₂ + w₁) * (1 - (w₂ ^ 2 + w₁ ^ 2) / 12) / 2 := by ring
    have hsq1 : w₁ ^ 2 ≤ (1.37 : ℝ) ^ 2 := by nlinarith
    have hsq2 : w₂ ^ 2 ≤ (1.37 : ℝ) ^ 2 := by nlinarith
    have hfac : 0 ≤ (w₂ - w₁) * (w₂ + w₁) * (1 - (w₂ ^ 2 + w₁ ^ 2) / 12) / 2 :=
      div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by norm_num)
    linarith
  have hkey : (1.18 : ℝ) * (1 - w ^ 2 / 2 + w ^ 4 / 24) * (0.905 : ℝ) ^ 2 <
      (0.99311 : ℝ) * (1 - s ^ 2 / 12) := by
    have hs2_hi : s ^ 2 ≤ (1.48 : ℝ) ^ 2 := by nlinarith
    rcases le_total s 0.5 with h1 | h1
    · have hs2 : s ^ 2 ≤ (0.5 : ℝ) ^ 2 := by nlinarith
      have hf1 : 1 - w ^ 2 / 2 + w ^ 4 / 24 ≤ 1 := by
        have := hmono4 0 w le_rfl hw_nn hw_hi; norm_num at this; exact this
      have hnum : (1.18 : ℝ) * 1 * (0.905 : ℝ) ^ 2 < (0.99311 : ℝ) * (1 - (0.5 : ℝ) ^ 2 / 12) := by norm_num
      nlinarith
    · rcases le_total s 0.9 with h2 | h2
      · have hs2 : s ^ 2 ≤ (0.9 : ℝ) ^ 2 := by nlinarith
        have hwl : (0.382 : ℝ) ≤ w := le_max_iff.mpr (Or.inr (by linarith))
        have hf1 := hmono4 0.382 w (by norm_num) hwl hw_hi
        have hnum : (1.18 : ℝ) * (1 - (0.382 : ℝ) ^ 2 / 2 + (0.382 : ℝ) ^ 4 / 24) * (0.905 : ℝ) ^ 2 <
            (0.99311 : ℝ) * (1 - (0.9 : ℝ) ^ 2 / 12) := by norm_num
        nlinarith
      · have hwl : (0.782 : ℝ) ≤ w := le_max_iff.mpr (Or.inr (by linarith))
        have hf1 := hmono4 0.782 w (by norm_num) hwl hw_hi
        have hnum : (1.18 : ℝ) * (1 - (0.782 : ℝ) ^ 2 / 2 + (0.782 : ℝ) ^ 4 / 24) * (0.905 : ℝ) ^ 2 <
            (0.99311 : ℝ) * (1 - (1.48 : ℝ) ^ 2 / 12) := by norm_num
        nlinarith
  have hterm1 : (1.18 : ℝ) * (1 - w ^ 2 / 2 + w ^ 4 / 24) * (0.905 * s) ^ 2 <
      (0.99311 : ℝ) * (s ^ 2 - s ^ 4 / 12) := by
    have hmul := mul_lt_mul_of_pos_right hkey (sq_pos_of_pos hs_pos)
    linarith
  have hs2_le : s ^ 2 ≤ (1.48 : ℝ) ^ 2 := by nlinarith
  have hA_nn : 0 ≤ s ^ 2 - s ^ 4 / 12 := by nlinarith [sq_nonneg s]
  have ht_nn : 0 ≤ (1.09 : ℝ) * t * (s ^ 2 - s ^ 4 / 12) := mul_nonneg (by linarith) hA_nn
  change (1.18 : ℝ) * (1 - w ^ 2 / 2 + w ^ 4 / 24) * t ^ 2 < _
  linarith

private lemma r0_small_dist_ineq {s t σ r0 : ℝ}
    (hs_pos : 0 < s) (ht_pos : 0 < t) (hσ0 : 0 ≤ σ)
    (hsmall : s ≤ r0 * t) (hr0_s : r0 * t ≤ 0.05)
    (hdist_ok : 0 ≤ (1 - σ ^ 2) - 2 * (σ + 0.11712) * r0 + (0.99311 : ℝ) * t * r0 ^ 2 -
        (1 / 12 + (0.99311 : ℝ) * t / 12) * (t ^ 2 * r0 ^ 4)) :
    0 ≤ (1 - σ ^ 2) * t ^ 2 - 2 * (σ + 0.11712) * t * s + (0.99311 : ℝ) * t * s ^ 2 -
        (1 / 12 + (0.99311 : ℝ) * t / 12) * s ^ 4 := by
  have hdiff_s : 0 ≤ r0 * t - s := by linarith
  have hs_sq_le : s ^ 2 ≤ (r0 * t) ^ 2 := by nlinarith
  have h2 : s ^ 4 ≤ (r0 * t) ^ 4 := by nlinarith [sq_nonneg s, sq_nonneg (r0 * t)]
  have hle1 : (0.99311 : ℝ) * (r0 * t + s) ≤ 2 * (σ + 0.11712) := by linarith
  have hle2 : 0 ≤ (r0 * t - s) * t := mul_nonneg hdiff_s ht_pos.le
  have h3 : (0.99311 : ℝ) * (r0 * t - s) * (r0 * t + s) * t ≤
      2 * (σ + 0.11712) * t * (r0 * t - s) := by
    calc (0.99311 : ℝ) * (r0 * t - s) * (r0 * t + s) * t
        = (0.99311 * (r0 * t + s)) * ((r0 * t - s) * t) := by ring
      _ ≤ (2 * (σ + 0.11712)) * ((r0 * t - s) * t) := mul_le_mul_of_nonneg_right hle1 hle2
      _ = 2 * (σ + 0.11712) * t * (r0 * t - s) := by ring
  have h4 : 0 ≤ (1 / 12 + (0.99311 : ℝ) * t / 12) * ((r0 * t) ^ 4 - s ^ 4) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr h2)
  have hident :
      ((1 - σ ^ 2) * t ^ 2 - 2 * (σ + 0.11712) * t * s + (0.99311 : ℝ) * t * s ^ 2 -
        (1 / 12 + (0.99311 : ℝ) * t / 12) * s ^ 4) -
      t ^ 2 * ((1 - σ ^ 2) - 2 * (σ + 0.11712) * r0 + (0.99311 : ℝ) * t * r0 ^ 2 -
        (1 / 12 + (0.99311 : ℝ) * t / 12) * (t ^ 2 * r0 ^ 4)) =
      (2 * (σ + 0.11712) * t * (r0 * t - s) - (0.99311 : ℝ) * (r0 * t - s) * (r0 * t + s) * t) +
      (1 / 12 + (0.99311 : ℝ) * t / 12) * ((r0 * t) ^ 4 - s ^ 4) := by ring
  have hpos_t2 := mul_nonneg (sq_nonneg t) hdist_ok
  linarith

private lemma thetaC_trig_bounds {θC : ℝ} (hlo : 0.092624 < θC) (hhi : θC < 0.092627) :
    (0.9957131 : ℝ) < cos θC ∧ cos θC < (0.9957135 : ℝ) ∧
    (0.0924915 : ℝ) < sin θC ∧ sin θC < (0.0924947 : ℝ) := by
  have hnn : 0 ≤ θC := by linarith
  have hsq_lo : (0.092624 : ℝ) ^ 2 ≤ θC ^ 2 := by
    have := mul_le_mul hlo.le hlo.le (by norm_num) hnn; linarith
  have hsq_hi : θC ^ 2 ≤ (0.092627 : ℝ) ^ 2 := by
    have := mul_le_mul hhi.le hhi.le hnn (by norm_num); linarith
  have hcu_lo : (0.092624 : ℝ) ^ 3 ≤ θC ^ 3 := by
    have := mul_le_mul hsq_lo hlo.le (by norm_num) (sq_nonneg θC); linarith
  have hcu_hi : θC ^ 3 ≤ (0.092627 : ℝ) ^ 3 := by
    have := mul_le_mul hsq_hi hhi.le hnn (by norm_num); linarith
  have hqu_lo : (0.092624 : ℝ) ^ 4 ≤ θC ^ 4 := by
    have := mul_le_mul hsq_lo hsq_lo (by norm_num) (sq_nonneg θC); linarith
  have hqu_hi : θC ^ 4 ≤ (0.092627 : ℝ) ^ 4 := by
    have := mul_le_mul hsq_hi hsq_hi (sq_nonneg θC) (by norm_num); linarith
  have hfi_hi : θC ^ 5 ≤ (0.092627 : ℝ) ^ 5 := by
    have := mul_le_mul hqu_hi hhi.le hnn (by norm_num); linarith
  have hsi_hi : θC ^ 6 ≤ (0.092627 : ℝ) ^ 6 := by
    have := mul_le_mul hqu_hi hsq_hi (sq_nonneg θC) (by norm_num); linarith
  exact ⟨by linarith [cos_ge_taylor6 hnn],
    by linarith [cos_le_taylor4 hnn],
    by linarith [sin_ge_sub_cube hnn],
    by linarith [sin_le_taylor5 hnn]⟩

private lemma tail_large_dist_ineq {s t σ α : ℝ}
    (hs_pos : 0 < s) (hs_148 : s ≤ 1.48) (ht_pos : 0 < t)
    (hlarge : 0.905 * s ≤ t) (hσ0 : 0 ≤ σ) (hσhi : σ ≤ 0.2882)
    (hαlo : 0.11737 < α) (hαhi : α < 0.11738) :
    (s + σ * t) ^ 2 ≤ 4 * sin (s / 2) ^ 2 + 2 * t * (2 * sin (s / 2) * sin (s / 2 - α)) + t ^ 2 := by
  have hA_lo : s ^ 2 - s ^ 4 / 12 ≤ 4 * sin (s / 2) ^ 2 := four_sin_half_sq_ge hs_pos.le (by linarith)
  have hquad_pos : ∀ B_lb : ℝ,
      B_lb ≤ 2 * sin (s / 2) * sin (s / 2 - α) →
      0 ≤ ((1 - (0.2882 : ℝ) ^ 2) * (0.905 : ℝ) ^ 2 + 2 * (B_lb / s - 0.2882) * 0.905 - s ^ 2 / 12) →
      0 ≤ B_lb / s - 0.2882 + (1 - (0.2882 : ℝ) ^ 2) * 0.905 →
      (s + σ * t) ^ 2 ≤ 4 * sin (s / 2) ^ 2 + 2 * t * (2 * sin (s / 2) * sin (s / 2 - α)) + t ^ 2 := by
    intro B_lb hBlb hq0 hslope
    have hstep1 : (s + σ * t) ^ 2 ≤ (s + 0.2882 * t) ^ 2 := by
      have ha : 0 ≤ s + σ * t := by linarith [mul_nonneg hσ0 ht_pos.le]
      have hb : s + σ * t ≤ s + 0.2882 * t := by linarith [mul_le_mul_of_nonneg_right hσhi ht_pos.le]
      have := mul_le_mul hb hb ha (by linarith)
      linarith
    have hsne : s ≠ 0 := hs_pos.ne'
    have hident : ((s ^ 2 - s ^ 4 / 12) + 2 * t * B_lb + t ^ 2) - (s + 0.2882 * t) ^ 2 =
        s ^ 2 * ((1 - (0.2882 : ℝ) ^ 2) * (0.905 : ℝ) ^ 2 + 2 * (B_lb / s - 0.2882) * 0.905 - s ^ 2 / 12) +
        2 * (t - 0.905 * s) * s * (B_lb / s - 0.2882 + (1 - (0.2882 : ℝ) ^ 2) * 0.905) +
        (1 - (0.2882 : ℝ) ^ 2) * (t - 0.905 * s) ^ 2 := by
      field_simp [hsne]; ring
    have h1 : 0 ≤ s ^ 2 * ((1 - (0.2882 : ℝ) ^ 2) * (0.905 : ℝ) ^ 2 + 2 * (B_lb / s - 0.2882) * 0.905 - s ^ 2 / 12) :=
      mul_nonneg (sq_nonneg s) hq0
    have h2 : 0 ≤ 2 * (t - 0.905 * s) * s * (B_lb / s - 0.2882 + (1 - (0.2882 : ℝ) ^ 2) * 0.905) :=
      mul_nonneg (mul_nonneg (by linarith) hs_pos.le) hslope
    have h3 : 0 ≤ (1 - (0.2882 : ℝ) ^ 2) * (t - 0.905 * s) ^ 2 :=
      mul_nonneg (by norm_num) (sq_nonneg _)
    have hB2 : 2 * t * B_lb ≤ 2 * t * (2 * sin (s / 2) * sin (s / 2 - α)) :=
      mul_le_mul_of_nonneg_left hBlb (by linarith)
    linarith
  rcases le_total (s / 2) 0.118 with h | h
  · have h1 : s / 2 - 0.118 ≤ sin (s / 2 - α) := by
      rcases le_total (s / 2) α with hv | hv
      · linarith [sin_ge_of_nonpos (x := s / 2 - α) (by linarith)]
      · have := sin_nonneg_of_nonneg_of_le_pi (x := s / 2 - α) (by linarith) (by linarith [pi_gt_three])
        linarith
    have h2 : sin (s / 2) ≤ s / 2 := Real.sin_le (by linarith)
    have h3 : 0 ≤ sin (s / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_gt_three])
    have hBlb : s * (s / 2 - 0.118) ≤ 2 * sin (s / 2) * sin (s / 2 - α) := by
      have hmid1 : 2 * sin (s / 2) * (s / 2 - 0.118) ≤ 2 * sin (s / 2) * sin (s / 2 - α) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      have hmid2 : s * (s / 2 - 0.118) ≤ 2 * sin (s / 2) * (s / 2 - 0.118) := by
        have := mul_le_mul_of_nonpos_right (show 2 * sin (s / 2) ≤ s by linarith) (show s / 2 - 0.118 ≤ 0 by linarith)
        linarith
      linarith
    apply hquad_pos (s * (s / 2 - 0.118)) hBlb
    · rw [show s * (s / 2 - 0.118) / s = s / 2 - 0.118 by field_simp [hs_pos.ne']]
      have hs2 : s ^ 2 ≤ (0.236 : ℝ) ^ 2 := by nlinarith
      linarith
    · rw [show s * (s / 2 - 0.118) / s = s / 2 - 0.118 by field_simp [hs_pos.ne']]
      linarith
  · have hv0 : 0 ≤ s / 2 - 0.118 := by linarith
    have hv_hi : s / 2 - 0.118 ≤ 0.622 := by linarith
    have h1 : s / 2 - (s / 2) ^ 3 / 6 ≤ sin (s / 2) := sin_ge_sub_cube (by linarith)
    have h2 : (s / 2 - 0.118) - (s / 2 - 0.118) ^ 3 / 6 ≤ sin (s / 2 - 0.118) := sin_ge_sub_cube hv0
    have h3 : sin (s / 2 - 0.118) ≤ sin (s / 2 - α) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_gt_three])
        (by linarith [pi_gt_three]) (by linarith)
    have hs2_sq : (s / 2) ^ 2 ≤ (0.74 : ℝ) ^ 2 := by nlinarith
    have hv_sq : (s / 2 - 0.118) ^ 2 ≤ (0.622 : ℝ) ^ 2 := by nlinarith
    have hf1 : (0.9 : ℝ) * (s / 2) ≤ s / 2 - (s / 2) ^ 3 / 6 := by nlinarith
    have hf2 : (0.85 : ℝ) * (s / 2 - 0.118) ≤ (s / 2 - 0.118) - (s / 2 - 0.118) ^ 3 / 6 := by nlinarith
    have hBlb : (s / 2 - 0.118) * (0.75 : ℝ) * s ≤ 2 * sin (s / 2) * sin (s / 2 - α) := by
      have ha : (0.9 : ℝ) * (s / 2) ≤ sin (s / 2) := hf1.trans h1
      have hb : (0.85 : ℝ) * (s / 2 - 0.118) ≤ sin (s / 2 - α) := (hf2.trans h2).trans h3
      have hm := mul_le_mul ha hb (by linarith) (by linarith [ha])
      nlinarith
    apply hquad_pos ((s / 2 - 0.118) * (0.75 : ℝ) * s) hBlb
    · rw [show (s / 2 - 0.118) * 0.75 * s / s = (s / 2 - 0.118) * 0.75 by field_simp [hs_pos.ne']]
      have hs2 : s ^ 2 ≤ (1.48 : ℝ) ^ 2 := by nlinarith
      rcases le_total s 0.7 with h7 | h7
      · have : s ^ 2 ≤ (0.7 : ℝ) ^ 2 := by nlinarith
        linarith
      · linarith
    · rw [show (s / 2 - 0.118) * 0.75 * s / s = (s / 2 - 0.118) * 0.75 by field_simp [hs_pos.ne']]
      linarith

private lemma r0_large_prev_ineq {s t α r0 : ℝ}
    (hs_pos : 0 < s) (hs_148 : s ≤ 1.48) (ht_pos : 0 < t) (ht_le : t ≤ 0.04)
    (hr0_pos : 0 < r0) (hr0_s : r0 * t ≤ 0.05) (hlarge : r0 * t ≤ s)
    (_hαlo : 0.11737 < α) (_hαhi : α < 0.11738)
    (hCd_lo : 0.99311 < cos α) (hCd_hi : cos α < 0.99313) (hsa_hi : sin α < 0.11712)
    (hprev_ok :
      let s0 := r0 * t
      let Fhi := min (1 : ℝ) (0.99313 + s0 * 0.11712)
      (1.18 : ℝ) * Fhi * t ^ 2 < ((1.09 : ℝ) * t + 0.99311) * (s0 ^ 2 - s0 ^ 4 / 12))
    (hprev_alpha :
      (1.18 : ℝ) * t ^ 2 < ((1.09 : ℝ) * t + 0.99311) * ((0.11738 : ℝ) ^ 2 - (0.11738 : ℝ) ^ 4 / 12)) :
    (1.18 : ℝ) * cos (s - α) * t ^ 2 < ((1.09 : ℝ) * t + cos α) * (4 * sin (s / 2) ^ 2) := by
  have hA_lo : s ^ 2 - s ^ 4 / 12 ≤ 4 * sin (s / 2) ^ 2 := four_sin_half_sq_ge hs_pos.le (by linarith)
  have hA_inc : ∀ u₁ u₂ : ℝ, 0 ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ 1.48 →
      u₁ ^ 2 - u₁ ^ 4 / 12 ≤ u₂ ^ 2 - u₂ ^ 4 / 12 := by
    intro u₁ u₂ hu1 h12 hu2
    have hd : (u₂ ^ 2 - u₂ ^ 4 / 12) - (u₁ ^ 2 - u₁ ^ 4 / 12) =
        (u₂ - u₁) * (u₂ + u₁) * (1 - (u₂ ^ 2 + u₁ ^ 2) / 12) := by ring
    have hsq1 : u₁ ^ 2 ≤ (1.48 : ℝ) ^ 2 := by nlinarith
    have hsq2 : u₂ ^ 2 ≤ (1.48 : ℝ) ^ 2 := by nlinarith
    have hfac : 0 ≤ (u₂ - u₁) * (u₂ + u₁) * (1 - (u₂ ^ 2 + u₁ ^ 2) / 12) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  have hmain : (1.18 : ℝ) * cos (s - α) * t ^ 2 < ((1.09 : ℝ) * t + 0.99311) * (s ^ 2 - s ^ 4 / 12) := by
    rcases le_total s 0.11738 with hs_small | hs_big
    · have hF_le : cos (s - α) ≤ 0.99313 + s * 0.11712 := by
        rw [show s - α = -(α - s) by ring, cos_neg, Real.cos_sub α s]
        have hcs : cos s ≤ 1 := Real.cos_le_one s
        have hss : sin s ≤ s := Real.sin_le hs_pos.le
        have hsn : 0 ≤ sin s := sin_nonneg_of_nonneg_of_le_pi hs_pos.le (by linarith [pi_gt_three])
        have hca : 0 ≤ cos α := by linarith
        have h1 : cos α * cos s ≤ 0.99313 := by
          have := mul_le_mul hCd_hi.le hcs (by
            exact cos_nonneg_of_mem_Icc ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩) (by norm_num)
          linarith
        have h2 : sin α * sin s ≤ s * 0.11712 := by
          have := mul_le_mul hsa_hi.le hss hsn (by norm_num)
          linarith
        linarith
      have hs0_ge : (1.18 : ℝ) * (0.99313 + (r0 * t) * 0.11712) * t ^ 2 <
          ((1.09 : ℝ) * t + 0.99311) * ((r0 * t) ^ 2 - (r0 * t) ^ 4 / 12) := by
        have hmin : min (1 : ℝ) (0.99313 + (r0 * t) * 0.11712) = 0.99313 + (r0 * t) * 0.11712 :=
          min_eq_right (by linarith)
        dsimp only at hprev_ok
        rwa [hmin] at hprev_ok
      have hfac : (s ^ 2 - s ^ 4 / 12) - ((r0 * t) ^ 2 - (r0 * t) ^ 4 / 12) =
          (s - r0 * t) * (s + r0 * t) * (1 - (s ^ 2 + (r0 * t) ^ 2) / 12) := by ring
      have hsq_s : s ^ 2 ≤ (0.11738 : ℝ) ^ 2 := by nlinarith
      have hsq_s0 : (r0 * t) ^ 2 ≤ (0.05 : ℝ) ^ 2 := by nlinarith [mul_pos hr0_pos ht_pos]
      have h12 : 0.99 ≤ 1 - (s ^ 2 + (r0 * t) ^ 2) / 12 := by linarith
      have hslope : 1.18 * 0.11712 * t ^ 2 ≤
          ((1.09 : ℝ) * t + 0.99311) * (r0 * t) * 0.99 := by
        have hr0_ge1 : (1 : ℝ) ≤ r0 := by
          by_contra! hlt
          have hr0t_pos : 0 < r0 * t := mul_pos hr0_pos ht_pos
          have hr0_sq : (r0 * t) ^ 2 < t ^ 2 := by
            have h1 : r0 * t < t := by simpa using mul_lt_mul_of_pos_right hlt ht_pos
            have := mul_lt_mul h1 h1.le hr0t_pos ht_pos.le
            linarith
          have hcoef : (1.09 : ℝ) * t + 0.99311 ≤ (1.18 : ℝ) * 0.99313 := by linarith
          have hlhs : ((1.09 : ℝ) * t + 0.99311) * ((r0 * t) ^ 2 - (r0 * t) ^ 4 / 12) ≤
              ((1.09 : ℝ) * t + 0.99311) * (r0 * t) ^ 2 := by
            have : 0 ≤ ((1.09 : ℝ) * t + 0.99311) * ((r0 * t) ^ 4 / 12) :=
              mul_nonneg (by linarith) (by positivity)
            linarith
          have hmid : ((1.09 : ℝ) * t + 0.99311) * (r0 * t) ^ 2 < (1.18 : ℝ) * 0.99313 * t ^ 2 := by
            calc ((1.09 : ℝ) * t + 0.99311) * (r0 * t) ^ 2
                ≤ ((1.18 : ℝ) * 0.99313) * (r0 * t) ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
              _ < ((1.18 : ℝ) * 0.99313) * t ^ 2 := mul_lt_mul_of_pos_left hr0_sq (by norm_num)
          have hrhs : (1.18 : ℝ) * 0.99313 * t ^ 2 ≤ (1.18 : ℝ) * (0.99313 + (r0 * t) * 0.11712) * t ^ 2 := by
            have : 0 ≤ (1.18 : ℝ) * ((r0 * t) * 0.11712) * t ^ 2 := by positivity
            linarith
          linarith
        have hlin1 : (1.18 : ℝ) * 0.11712 ≤ (0.99311 : ℝ) * 1 * 0.99 := by norm_num
        have hlin2 : (0.99311 : ℝ) * 1 * 0.99 ≤ ((1.09 : ℝ) * t + 0.99311) * r0 * 0.99 := by
          have : (0.99311 : ℝ) ≤ (1.09 : ℝ) * t + 0.99311 := by linarith
          have := mul_le_mul this hr0_ge1 (by norm_num) (by linarith)
          linarith
        have h1 : (1.18 : ℝ) * 0.11712 * t ^ 2 ≤ ((1.09 : ℝ) * t + 0.99311) * r0 * 0.99 * t ^ 2 :=
          mul_le_mul_of_nonneg_right (hlin1.trans hlin2) (sq_nonneg t)
        have h2 : t ^ 2 ≤ t := by
          have := mul_le_mul_of_nonneg_left (show t ≤ 1 by linarith) ht_pos.le
          simpa [pow_two] using this
        have h3 : ((1.09 : ℝ) * t + 0.99311) * r0 * 0.99 * t ^ 2 ≤
            ((1.09 : ℝ) * t + 0.99311) * r0 * 0.99 * t :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg (by linarith) hr0_pos.le) (by norm_num))
        linarith
      have hdiff : 1.18 * 0.11712 * t ^ 2 * (s - r0 * t) ≤
          ((1.09 : ℝ) * t + 0.99311) * ((s ^ 2 - s ^ 4 / 12) - ((r0 * t) ^ 2 - (r0 * t) ^ 4 / 12)) := by
        have ha : 0 ≤ s - r0 * t := sub_nonneg.mpr hlarge
        have hb : (r0 * t) * 0.99 ≤ (s + r0 * t) * (1 - (s ^ 2 + (r0 * t) ^ 2) / 12) :=
          mul_le_mul (by linarith only [hs_pos, hlarge]) h12 (by norm_num)
            (by linarith only [hs_pos, mul_pos hr0_pos ht_pos])
        have hc : (s - r0 * t) * ((r0 * t) * 0.99) ≤
            (s - r0 * t) * ((s + r0 * t) * (1 - (s ^ 2 + (r0 * t) ^ 2) / 12)) :=
          mul_le_mul_of_nonneg_left hb ha
        have hd : 1.18 * 0.11712 * t ^ 2 * (s - r0 * t) ≤
            (((1.09 : ℝ) * t + 0.99311) * (r0 * t) * 0.99) * (s - r0 * t) :=
          mul_le_mul_of_nonneg_right hslope ha
        have he : ((1.09 : ℝ) * t + 0.99311) * ((s - r0 * t) * ((r0 * t) * 0.99)) ≤
            ((1.09 : ℝ) * t + 0.99311) * ((s - r0 * t) * ((s + r0 * t) * (1 - (s ^ 2 + (r0 * t) ^ 2) / 12))) :=
          mul_le_mul_of_nonneg_left hc (by linarith only [ht_pos])
        rw [hfac]
        linarith only [hd, he]
      have hstep : (1.18 : ℝ) * cos (s - α) * t ^ 2 ≤ (1.18 : ℝ) * (0.99313 + s * 0.11712) * t ^ 2 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hF_le (by norm_num)) (sq_nonneg t)
      linarith only [hstep, hs0_ge, hdiff]
    · have hstep1 : (1.18 : ℝ) * cos (s - α) * t ^ 2 ≤ (1.18 : ℝ) * t ^ 2 := by
        have h1 : (1.18 : ℝ) * cos (s - α) ≤ 1.18 := by
          simpa using mul_le_mul_of_nonneg_left (Real.cos_le_one (s - α)) (by norm_num : (0 : ℝ) ≤ 1.18)
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg t)
      have hAm := hA_inc 0.11738 s (by norm_num) hs_big hs_148
      have hstep2 : ((1.09 : ℝ) * t + 0.99311) * ((0.11738 : ℝ) ^ 2 - (0.11738 : ℝ) ^ 4 / 12) ≤
          ((1.09 : ℝ) * t + 0.99311) * (s ^ 2 - s ^ 4 / 12) :=
        mul_le_mul_of_nonneg_left hAm (by linarith only [ht_pos])
      exact (hstep1.trans_lt hprev_alpha).trans_le hstep2
  have h1 : 0 ≤ s ^ 2 - s ^ 4 / 12 := by
    have hs2 : s ^ 2 ≤ (1.48 : ℝ) ^ 2 := by
      have := mul_le_mul hs_148 hs_148 hs_pos.le (by norm_num)
      rwa [← pow_two, ← pow_two] at this
    have hfac : s ^ 2 - s ^ 4 / 12 = s ^ 2 * (1 - s ^ 2 / 12) := by ring
    rw [hfac]
    exact mul_nonneg (sq_nonneg s) (sub_nonneg.mpr (by linarith only [hs2]))
  have h2 : ((1.09 : ℝ) * t + 0.99311) * (s ^ 2 - s ^ 4 / 12) ≤
      ((1.09 : ℝ) * t + cos α) * (4 * sin (s / 2) ^ 2) :=
    mul_le_mul (by linarith only [hCd_lo]) hA_lo h1 (by linarith only [ht_pos, hCd_lo])
  exact hmain.trans_le h2

private lemma caseC_l0_mid_core {θC s q0_0 q0_1 z0_0 z0_1 nq nz : ℝ}
    (hθC_lo : 0.092624 < θC) (hθC_hi : θC < 0.092627)
    (hs1 : 0.1145 ≤ s) (hs2 : s ≤ 0.285)
    (hq0_0 : 1.034834 < q0_0 ∧ q0_0 < 1.034835)
    (hq0_1 : 0.100829 < q0_1 ∧ q0_1 < 0.100834)
    (hz0_0 : 1.185993 < z0_0 ∧ z0_0 < 1.185995)
    (hz0_1 : 0.038457 < z0_1 ∧ z0_1 < 0.038458)
    (hnq_eq : nq = q0_0 ^ 2 + q0_1 ^ 2)
    (hnz_eq : nz = z0_0 ^ 2 + z0_1 ^ 2) :
    ((nz - 1) * q0_0 - (nq - 1) * z0_0) * cos (θC + s) +
      ((nz - 1) * q0_1 - (nq - 1) * z0_1) * sin (θC + s) + (nq - nz) < 0 := by
  let w0 := (nz - 1) * q0_0 - (nq - 1) * z0_0
  let w1 := (nz - 1) * q0_1 - (nq - 1) * z0_1
  have hnq_lo : (1.081047 : ℝ) < nq := by rw [hnq_eq]; nlinarith
  have hnq_hi : nq < (1.081051 : ℝ) := by rw [hnq_eq]; nlinarith
  have hnz_lo : (1.408058 : ℝ) < nz := by rw [hnz_eq]; nlinarith
  have hnz_hi : nz < (1.408064 : ℝ) := by rw [hnz_eq]; nlinarith
  have hw0_lo : (0.326 : ℝ) < w0 := by unfold w0; nlinarith
  have hw1_hi : w1 < (0.039 : ℝ) := by unfold w1; nlinarith
  have hθ_lo : (0.207124 : ℝ) ≤ θC + s := by linarith
  have hθ_hi : θC + s ≤ (0.3777 : ℝ) := by linarith
  have hanti : AntitoneOn (fun φ : ℝ => w0 * cos φ + w1 * sin φ) (Icc 0.207124 0.3777) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0.207124 0.3777)
    · fun_prop
    · intro φ _
      exact (((hasDerivAt_cos φ).const_mul w0).add ((hasDerivAt_sin φ).const_mul w1)).differentiableAt.differentiableWithinAt
    · intro φ hφ
      have hm := interior_subset hφ
      have hd : HasDerivAt (fun ψ : ℝ => w0 * cos ψ + w1 * sin ψ) (-w0 * sin φ + w1 * cos φ) φ :=
        (((hasDerivAt_cos φ).const_mul w0).add ((hasDerivAt_sin φ).const_mul w1)).congr_deriv (by ring)
      rw [hd.deriv]
      have hφ_nn : 0 ≤ φ := by linarith [hm.1]
      have hsin_lo : (0.19 : ℝ) < sin φ := by
        have h1 := sin_ge_sub_cube hφ_nn
        have hsq : φ ^ 2 ≤ (0.3777 : ℝ) ^ 2 := by
          have := mul_le_mul hm.2 hm.2 hφ_nn (by norm_num); linarith
        have hcu : φ ^ 3 ≤ (0.3777 : ℝ) ^ 3 := by
          have := mul_le_mul hsq hm.2 hφ_nn (by norm_num); linarith
        linarith [hm.1]
      have hcos_hi : cos φ ≤ 1 := Real.cos_le_one φ
      have h1 : w1 * cos φ ≤ w1 * 1 := by
        have hw1_nn : 0 ≤ w1 := by unfold w1; nlinarith
        exact mul_le_mul_of_nonneg_left hcos_hi hw1_nn
      have h2 : (0.326 : ℝ) * 0.19 < w0 * sin φ :=
        mul_lt_mul hw0_lo hsin_lo.le (by norm_num) (by linarith)
      linarith
  have hle_left := hanti ⟨le_rfl, by norm_num⟩ ⟨hθ_lo, hθ_hi⟩ hθ_lo
  have hnnL : (0 : ℝ) ≤ 0.207124 := by norm_num
  have hcL_lo : (0.978626 : ℝ) < cos 0.207124 := by linarith [cos_ge_taylor6 hnnL]
  have hcL_hi : cos 0.207124 < (0.978627 : ℝ) := by linarith [cos_le_taylor4 hnnL]
  have hsL_lo : (0.205646 : ℝ) < sin 0.207124 := by linarith [sin_ge_taylor7 hnnL]
  have hsL_hi : sin 0.207124 < (0.205647 : ℝ) := by linarith [sin_le_taylor5 hnnL]
  have hqp_hi : q0_0 * cos 0.207124 + q0_1 * sin 0.207124 - 1 < (0.033454 : ℝ) := by nlinarith
  have hzp_lo : (0.168551 : ℝ) < z0_0 * cos 0.207124 + z0_1 * sin 0.207124 - 1 := by nlinarith
  have hfact : w0 * cos 0.207124 + w1 * sin 0.207124 + (nq - nz) =
      (nz - 1) * (q0_0 * cos 0.207124 + q0_1 * sin 0.207124 - 1) -
      (nq - 1) * (z0_0 * cos 0.207124 + z0_1 * sin 0.207124 - 1) := by
    unfold w0 w1; ring
  have hneg : w0 * cos 0.207124 + w1 * sin 0.207124 + (nq - nz) < 0 := by
    rw [hfact]; nlinarith
  linarith

private lemma central_arc_reparam (p : Plan) (u : ℝ) :
    let s := 2 * p.X * (1 - u)
    centralArcPt p.X u = unitVec (π / 2 - 2 * p.X + s) ∧
    centralArcLabel p.X u = 2 * p.X - s := by
  intro s
  constructor
  · unfold centralArcPt s; congr 1; ring
  · unfold centralArcLabel s; ring

/-- **真实案例 C 端点 1**：`q = centralC p.X`（`t = 0`）对整个 `p.central` 成立 `Agrees`（同弧不同点）。 -/
theorem central_vs_rc_anchor_t0 (p : Plan) :
    ∀ x ∈ p.central, Agrees p.built p.built.K x (centralC p.X, 2 * p.X) := by
  rintro _ ⟨u, hu, rfl⟩ s v _ hlt
  have hu_lt : u < 1 := by
    rcases hu.2.eq_or_lt with rfl | h
    · exfalso
      simp only [centralArcPt_one, centralArcLabel, mul_one, dist_self, sub_self, abs_zero] at hlt
      exact lt_irrefl 0 hlt
    · exact h
  have hX := p.pars.hX_pos
  have hXpi := p.pars.hX_width
  refine ⟨?_, Or.inl ?_⟩
  · intro heq
    rw [← centralArcPt_one p.X] at heq
    have := centralArcPt_injOn hX hXpi hu ⟨zero_le_one, le_rfl⟩ heq
    linarith
  · let a := π / 2 - 2 * p.X * u
    let c := π / 2 - 2 * p.X
    have hl : p.built.l .center = π / 2 - 2 * p.X := rfl
    have hr : p.built.r .center = π / 2 + 2 * p.X := rfl
    refine ⟨a, c, ?_, ?_, ?_, rfl, rfl⟩
    · rw [hl, hr]
      have h1 : 0 ≤ 2 * p.X * u := by nlinarith [hu.1, hX]
      have h2 : 2 * p.X * u ≤ 2 * p.X := by nlinarith [hu.2, hX]
      exact ⟨by unfold a; linarith, by unfold a; linarith⟩
    · rw [hl, hr]
      exact ⟨le_rfl, by unfold c; linarith⟩
    · intro hac; unfold a c at hac; nlinarith

/-- **真实案例 C 端点 2**：锚点 `(centralC p.X, 2 * p.X)`（`s = 0`）对整条 `p.rc` 成立 `Agrees`。 -/
theorem central_vs_rc_anchor_s0 (p : Plan) :
    ∀ y ∈ p.rc, Agrees p.built p.built.K (centralC p.X, 2 * p.X) y := by
  intro y hy
  have hy' : y = (centralC p.X, 2 * p.X) ∨
      ∃ l : ℕ, guard (centralC p.X, 2 * p.X) 0.21 0.04 coeffC l = y := hy
  rcases hy' with rfl | ⟨l, rfl⟩
  · exact agrees_of_label_or_no_support (Or.inl (by simp))
  · apply agrees_of_label_or_no_support; left
    have hle := abs_label_le_dist_at_anchor (P₀ := centralC p.X) (d := unitVec 0.21)
      (hP := 2 * p.X) (σ := coeffC l) (t := 0.04 * ((1.18 : ℝ) ^ l)⁻¹)
      (norm_unitVec 0.21) (by positivity) (by linarith [coeffC_le_038 l])
    change |(2 * p.X + 0.04 * ((1.18 : ℝ) ^ l)⁻¹ * coeffC l) - 2 * p.X| ≤
      dist (centralC p.X) (centralC p.X + (0.04 * ((1.18 : ℝ) ^ l)⁻¹) • unitVec 0.21)
    rwa [mul_comm (0.04 * ((1.18 : ℝ) ^ l)⁻¹) (coeffC l)]

/-- **真实案例 C 尾段全闭合（`l ≥ 39`）**：纯 Taylor 证明，无分片，无 `p.Bounds` 依赖，
    完全消除同时逼近公共端点 `C` 时的尺度奇异性（阈值分界 `r₀ = 0.905`）。 -/
theorem central_vs_rc_tail (p : Plan) {l : ℕ} (hl : 39 ≤ l) :
    ∀ x ∈ p.central, Agrees p.built p.built.K x (guard (centralC p.X, 2 * p.X) 0.21 0.04 coeffC l) := by
  rintro _ ⟨u, hu, rfl⟩
  let s := 2 * p.X * (1 - u)
  let t := 0.04 * ((1.18 : ℝ) ^ l)⁻¹
  let σ := coeffC l
  let α := 2 * p.X + 0.21 - π / 2
  have ⟨hpt, hlab⟩ := central_arc_reparam p u
  have ⟨hαlo, hαhi, hCd_lo, _, _, _⟩ := caseC_alpha_bounds p
  have ⟨hσ0, hσhi⟩ := coeffC_tail_bounds hl
  have ht_pos : 0 < t := by unfold t; positivity
  have hs_nn : 0 ≤ s := by unfold s; nlinarith [hu.2, p.pars.hX_pos]
  have hs_hi : s ≤ 2 * p.X := by unfold s; nlinarith [hu.1, p.pars.hX_pos]
  have hs_148 : s ≤ (1.48 : ℝ) := by linarith [(plan_X_sharp p).2]
  dsimp only
  rw [hpt]
  rcases hs_nn.eq_or_lt with hs0 | hs_pos
  · apply agrees_of_label_or_no_support; left
    change |(2 * p.X + t * σ) - centralArcLabel p.X u| ≤
      dist (unitVec (π / 2 - 2 * p.X + s)) (centralC p.X + t • unitVec 0.21)
    have hlab0 : centralArcLabel p.X u = 2 * p.X := by rw [hlab]; linarith
    rw [hlab0, ← hs0, add_zero, show t * σ = σ * t by ring]
    exact abs_label_le_dist_at_anchor (norm_unitVec 0.21) ht_pos.le (by rw [abs_of_nonneg hσ0]; linarith)
  have hs_mem : s ∈ Ioc (0 : ℝ) (2 * p.X) := ⟨hs_pos, hs_hi⟩
  -- 尺度切分：t ≤ 0.905 * s 用前驱保护点阻挡；t ≥ 0.905 * s 用 label ≤ dist
  rcases le_total t ((0.905 : ℝ) * s) with hsmall | hlarge
  · apply agrees_of_label_or_no_support; right
    intro a v hsup
    have hprev := caseC_support_prev_quad p hs_mem (by omega) rfl hsup
    have hA_lo : s ^ 2 - s ^ 4 / 12 ≤ 4 * sin (s / 2) ^ 2 := four_sin_half_sq_ge hs_pos.le (by linarith)
    have hF_hi : cos (s - α) ≤ 1 - (max 0 (s - α)) ^ 2 / 2 + (max 0 (s - α)) ^ 4 / 24 := by
      rcases le_total s α with hsa | hsa
      · rw [max_eq_left (by linarith)]; norm_num; exact Real.cos_le_one _
      · rw [max_eq_right (by linarith)]
        exact cos_le_taylor4 (by linarith)
    have hprev' : ((1.09 : ℝ) * t + (0.99311 : ℝ)) * (s ^ 2 - s ^ 4 / 12) ≤
        (1.18 : ℝ) * (1 - (max 0 (s - α)) ^ 2 / 2 + (max 0 (s - α)) ^ 4 / 24) * t ^ 2 := by
      have hCd_lo' : (0.99311 : ℝ) < cos α := hCd_lo
      have h1 : (1.09 : ℝ) * (4 * sin (s / 2) ^ 2) * t + (4 * sin (s / 2) ^ 2) * cos α =
          ((1.09 : ℝ) * t + cos α) * (4 * sin (s / 2) ^ 2) := by ring
      have h2 : 0 ≤ (1.09 : ℝ) * t + (0.99311 : ℝ) := by linarith
      have hs2_le : s ^ 2 ≤ (1.48 : ℝ) ^ 2 := by nlinarith
      have h3 : 0 ≤ s ^ 2 - s ^ 4 / 12 := by nlinarith
      have h4 : (1.09 * t + 0.99311) * (s ^ 2 - s ^ 4 / 12) ≤ (1.09 * t + cos α) * (4 * sin (s / 2) ^ 2) := by
        nlinarith
      have h5 : (1.18 : ℝ) * cos (s - α) * t ^ 2 ≤
          (1.18 : ℝ) * (1 - (max 0 (s - α)) ^ 2 / 2 + (max 0 (s - α)) ^ 4 / 24) * t ^ 2 := by
        nlinarith [sq_nonneg t]
      have hprev_eq : (1.09 : ℝ) * (4 * sin (s / 2) ^ 2) * t + (4 * sin (s / 2) ^ 2) * cos α ≤
          (1.18 : ℝ) * cos (s - α) * t ^ 2 := hprev
      linarith
    have hst_bound : ((1.09 : ℝ) * t + (0.99311 : ℝ)) * (s ^ 2 - s ^ 4 / 12) >
        (1.18 : ℝ) * (1 - (max 0 (s - α)) ^ 2 / 2 + (max 0 (s - α)) ^ 4 / 24) * t ^ 2 :=
      tail_prev_ineq hs_pos hs_148 ht_pos hsmall hαlo hαhi
    linarith
  · apply agrees_of_label_or_no_support; left
    change |(2 * p.X + t * σ) - centralArcLabel p.X u| ≤
      dist (unitVec (π / 2 - 2 * p.X + s)) (centralC p.X + t • unitVec 0.21)
    have hlab_eq : (2 * p.X + t * σ) - centralArcLabel p.X u = s + σ * t := by
      rw [hlab]; ring
    rw [hlab_eq, abs_of_nonneg (by nlinarith)]
    have hsq : (s + σ * t) ^ 2 ≤
        dist (unitVec (π / 2 - 2 * p.X + s)) (centralC p.X + t • unitVec 0.21) ^ 2 := by
      rw [caseC_dist_sq_eq p s t]
      exact tail_large_dist_ineq hs_pos hs_148 ht_pos hlarge hσ0 hσhi hαlo hαhi
    nlinarith [dist_nonneg (x := unitVec (π / 2 - 2 * p.X + s)) (y := centralC p.X + t • unitVec 0.21)]

/-- `l = 1..38` 通用闭合引理：只要给出 3 位小数临界比 `r0` 满足两个数值不等式，即得整段 `Agrees`。 -/
private lemma central_vs_rc_of_r0 (p : Plan) {l : ℕ} (hl : 1 ≤ l) (r0 : ℝ)
    (hr0_pos : 0 < r0) (hr0_s : r0 * (0.04 * ((1.18 : ℝ) ^ l)⁻¹) ≤ (0.05 : ℝ))
    (hprev_ok :
      let t := 0.04 * ((1.18 : ℝ) ^ l)⁻¹
      let s0 := r0 * t
      let Fhi := min (1 : ℝ) (0.99313 + s0 * 0.11712)
      (1.18 : ℝ) * Fhi * t ^ 2 < ((1.09 : ℝ) * t + 0.99311) * (s0 ^ 2 - s0 ^ 4 / 12))
    (hprev_alpha :
      let t := 0.04 * ((1.18 : ℝ) ^ l)⁻¹
      (1.18 : ℝ) * t ^ 2 < ((1.09 : ℝ) * t + 0.99311) * ((0.11738 : ℝ) ^ 2 - (0.11738 : ℝ) ^ 4 / 12))
    (hdist_ok :
      let t := 0.04 * ((1.18 : ℝ) ^ l)⁻¹
      let σ := coeffC l
      0 ≤ (1 - σ ^ 2) - 2 * (σ + 0.11712) * r0 + (0.99311 : ℝ) * t * r0 ^ 2 -
        (1 / 12 + (0.99311 : ℝ) * t / 12) * (t ^ 2 * r0 ^ 4)) :
    ∀ x ∈ p.central, Agrees p.built p.built.K x (guard (centralC p.X, 2 * p.X) 0.21 0.04 coeffC l) := by
  rintro _ ⟨u, hu, rfl⟩
  let s := 2 * p.X * (1 - u)
  let t := 0.04 * ((1.18 : ℝ) ^ l)⁻¹
  let σ := coeffC l
  let α := 2 * p.X + 0.21 - π / 2
  have ⟨hpt, hlab⟩ := central_arc_reparam p u
  have ⟨hαlo, hαhi, hCd_lo, hCd_hi, hsa_lo, hsa_hi⟩ := caseC_alpha_bounds p
  change (0.99311 : ℝ) < cos α at hCd_lo
  change cos α < (0.99313 : ℝ) at hCd_hi
  change (0.11710 : ℝ) < sin α at hsa_lo
  change sin α < (0.11712 : ℝ) at hsa_hi
  have ⟨hσ0, hσhi⟩ := coeffC_bounds l
  have ht_pos : 0 < t := by unfold t; positivity
  have hs_nn : 0 ≤ s := by unfold s; nlinarith [hu.2, p.pars.hX_pos]
  have hs_hi : s ≤ 2 * p.X := by unfold s; nlinarith [hu.1, p.pars.hX_pos]
  dsimp only
  rw [hpt]
  rcases hs_nn.eq_or_lt with hs0 | hs_pos
  · apply agrees_of_label_or_no_support; left
    change |(2 * p.X + t * σ) - centralArcLabel p.X u| ≤
      dist (unitVec (π / 2 - 2 * p.X + s)) (centralC p.X + t • unitVec 0.21)
    have hlab0 : centralArcLabel p.X u = 2 * p.X := by rw [hlab]; linarith
    rw [hlab0, ← hs0, add_zero, show t * σ = σ * t by ring]
    exact abs_label_le_dist_at_anchor (norm_unitVec 0.21) ht_pos.le (by rw [abs_of_nonneg hσ0]; linarith)
  have hs_mem : s ∈ Ioc (0 : ℝ) (2 * p.X) := ⟨hs_pos, hs_hi⟩
  rcases le_total s (r0 * t) with hsmall | hlarge
  · apply agrees_of_label_or_no_support; left
    change |(2 * p.X + t * σ) - centralArcLabel p.X u| ≤
      dist (unitVec (π / 2 - 2 * p.X + s)) (centralC p.X + t • unitVec 0.21)
    have hlab_eq : (2 * p.X + t * σ) - centralArcLabel p.X u = s + σ * t := by rw [hlab]; ring
    rw [hlab_eq, abs_of_nonneg (by nlinarith)]
    have hsq : (s + σ * t) ^ 2 ≤
        dist (unitVec (π / 2 - 2 * p.X + s)) (centralC p.X + t • unitVec 0.21) ^ 2 := by
      rw [caseC_dist_sq_eq p s t]
      have hs005 : s ≤ 0.05 := hsmall.trans hr0_s
      have hA_lo : s ^ 2 - s ^ 4 / 12 ≤ 4 * sin (s / 2) ^ 2 := four_sin_half_sq_ge hs_pos.le (by linarith)
      have hB_lo : 0.99311 * (s ^ 2 / 2 - s ^ 4 / 24) - 0.11712 * s ≤
          2 * sin (s / 2) * sin (s / 2 - α) := by
        have htrig : 2 * sin (s / 2) * sin (s / 2 - α) = cos α - cos (α - s) := by
          have h1 := Real.cos_add (s / 2) (α - s / 2)
          have h2 := Real.cos_sub (s / 2) (α - s / 2)
          rw [show s / 2 + (α - s / 2) = α by ring] at h1
          rw [show s / 2 - (α - s / 2) = s - α by ring] at h2
          have hsn : sin (α - s / 2) = -sin (s / 2 - α) := by
            rw [show α - s / 2 = -(s / 2 - α) by ring, sin_neg]
          have hcn : cos (α - s) = cos (s - α) := by
            rw [show α - s = -(s - α) by ring, cos_neg]
          rw [hsn] at h1 h2; rw [hcn]; linarith
        rw [htrig, Real.cos_sub α s]
        have hcs : cos s ≤ 1 := Real.cos_le_one s
        have hss : sin s ≤ s := Real.sin_le hs_pos.le
        have hcs_lo : 1 - s ^ 2 / 2 ≤ cos s := Real.one_sub_sq_div_two_le_cos
        have hss_pos : 0 ≤ sin α := by linarith
        have hcos_pos : 0 ≤ cos α := by linarith
        have h1mcs : 0 ≤ 1 - cos s := by linarith
        have h3 : cos α - (cos α * cos s + sin α * sin s) = cos α * (1 - cos s) - sin α * sin s := by ring
        have h4 : s ^ 2 / 2 - s ^ 4 / 24 ≤ 1 - cos s := by linarith [cos_le_taylor4 hs_pos.le]
        have hs2_le : s ^ 2 ≤ (0.05 : ℝ) ^ 2 := by nlinarith [hs_pos, hs005]
        have hnn : 0 ≤ s ^ 2 / 2 - s ^ 4 / 24 := by nlinarith [hs2_le, sq_nonneg s]
        have h5 : 0.99311 * (s ^ 2 / 2 - s ^ 4 / 24) ≤ cos α * (1 - cos s) :=
          mul_le_mul hCd_lo.le h4 hnn hcos_pos
        have h6 : sin α * sin s ≤ 0.11712 * s := by
          have hs_nn0 : 0 ≤ sin s := sin_nonneg_of_nonneg_of_le_pi hs_pos.le (by linarith [pi_gt_three])
          exact mul_le_mul hsa_hi.le hss hs_nn0 (by norm_num)
        linarith
      have hq_lb : (1 - σ ^ 2) * t ^ 2 - 2 * (σ + 0.11712) * t * s + (0.99311 : ℝ) * t * s ^ 2 -
          (1 / 12 + (0.99311 : ℝ) * t / 12) * s ^ 4 ≤
          (4 * sin (s / 2) ^ 2 + 2 * t * (2 * sin (s / 2) * sin (s / 2 - α)) + t ^ 2) - (s + σ * t) ^ 2 := by
        have hB2 : 2 * t * (0.99311 * (s ^ 2 / 2 - s ^ 4 / 24) - 0.11712 * s) ≤
            2 * t * (2 * sin (s / 2) * sin (s / 2 - α)) :=
          mul_le_mul_of_nonneg_left hB_lo (by linarith)
        have hring : (s ^ 2 - s ^ 4 / 12) + 2 * t * (0.99311 * (s ^ 2 / 2 - s ^ 4 / 24) - 0.11712 * s) + t ^ 2 -
            (s + σ * t) ^ 2 =
            (1 - σ ^ 2) * t ^ 2 - 2 * (σ + 0.11712) * t * s + (0.99311 : ℝ) * t * s ^ 2 -
            (1 / 12 + (0.99311 : ℝ) * t / 12) * s ^ 4 := by ring
        calc (1 - σ ^ 2) * t ^ 2 - 2 * (σ + 0.11712) * t * s + (0.99311 : ℝ) * t * s ^ 2 -
              (1 / 12 + (0.99311 : ℝ) * t / 12) * s ^ 4
            = (s ^ 2 - s ^ 4 / 12) + 2 * t * (0.99311 * (s ^ 2 / 2 - s ^ 4 / 24) - 0.11712 * s) + t ^ 2 -
              (s + σ * t) ^ 2 := hring.symm
          _ ≤ (4 * sin (s / 2) ^ 2 + 2 * t * (2 * sin (s / 2) * sin (s / 2 - α)) + t ^ 2) - (s + σ * t) ^ 2 := by
              have h1 : (s ^ 2 - s ^ 4 / 12) + 2 * t * (0.99311 * (s ^ 2 / 2 - s ^ 4 / 24) - 0.11712 * s) ≤
                  4 * sin (s / 2) ^ 2 + 2 * t * (2 * sin (s / 2) * sin (s / 2 - α)) := add_le_add hA_lo hB2
              have h2 : ((s ^ 2 - s ^ 4 / 12) + 2 * t * (0.99311 * (s ^ 2 / 2 - s ^ 4 / 24) - 0.11712 * s)) + t ^ 2 ≤
                  (4 * sin (s / 2) ^ 2 + 2 * t * (2 * sin (s / 2) * sin (s / 2 - α))) + t ^ 2 :=
                add_le_add h1 le_rfl
              exact sub_le_sub_right h2 ((s + σ * t) ^ 2)
      have hge0 : 0 ≤ (1 - σ ^ 2) * t ^ 2 - 2 * (σ + 0.11712) * t * s + (0.99311 : ℝ) * t * s ^ 2 -
          (1 / 12 + (0.99311 : ℝ) * t / 12) * s ^ 4 :=
        r0_small_dist_ineq hs_pos ht_pos hσ0 hsmall hr0_s hdist_ok
      change (s + σ * t) ^ 2 ≤
        4 * sin (s / 2) ^ 2 + 2 * t * (2 * sin (s / 2) * sin (s / 2 - α)) + t ^ 2
      exact sub_nonneg.mp (hge0.trans hq_lb)
    exact (sq_le_sq₀ (add_nonneg hs_pos.le (mul_nonneg hσ0 ht_pos.le)) dist_nonneg).mp hsq
  · apply agrees_of_label_or_no_support; right
    intro a v hsup
    have hprev := caseC_support_prev_quad p hs_mem hl rfl hsup
    have hs_148 : s ≤ 1.48 := by linarith only [hs_hi, (plan_X_sharp p).2]
    have ht_le : t ≤ 0.04 := by
      have h1 : (1 : ℝ) ≤ (1.18 : ℝ) ^ l := one_le_pow₀ (by norm_num)
      have h2 : ((1.18 : ℝ) ^ l)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
      change 0.04 * ((1.18 : ℝ) ^ l)⁻¹ ≤ 0.04
      linarith only [h2]
    have hcontra := r0_large_prev_ineq hs_pos hs_148 ht_pos ht_le hr0_pos hr0_s hlarge
      hαlo hαhi hCd_lo hCd_hi hsa_hi hprev_ok hprev_alpha
    have hprev' : (1.09 : ℝ) * (4 * sin (s / 2) ^ 2) * t + (4 * sin (s / 2) ^ 2) * cos α ≤
        (1.18 : ℝ) * cos (s - α) * t ^ 2 := hprev
    have hcontra' : (1.18 : ℝ) * cos (s - α) * t ^ 2 < ((1.09 : ℝ) * t + cos α) * (4 * sin (s / 2) ^ 2) := hcontra
    linarith only [hprev', hcontra']

/-- **真实案例 C 首段闭合（`1 ≤ l ≤ 38`）**。 -/
theorem central_vs_rc_l1_38 (p : Plan) {l : ℕ} (hl1 : 1 ≤ l) (hl38 : l ≤ 38) :
    ∀ x ∈ p.central, Agrees p.built p.built.K x (guard (centralC p.X, 2 * p.X) 0.21 0.04 coeffC l) := by
  let r0s : List ℕ :=
    [1079, 1072, 1074, 1076, 1078, 1079, 1080, 1081, 1082, 1083, 1084, 1084, 1085, 1085, 1085,
     1086, 1086, 1086, 1086, 1086, 1086, 1086, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087,
     1087, 1087, 1087, 1087, 1087, 1087, 1090, 1087]
  let r0 : ℝ := (r0s.getD (l - 1) 1087 : ℕ) / 1000
  apply central_vs_rc_of_r0 p hl1 r0
  · unfold r0 r0s; interval_cases l <;> norm_num
  · unfold r0 r0s; interval_cases l <;> norm_num
  · unfold r0 r0s; interval_cases l <;> norm_num
  · interval_cases l <;> norm_num
  · unfold r0 r0s coeffC; interval_cases l <;> norm_num

/-- **真实案例 C 主定理（无 `p.Bounds` 依赖）**：`q = C` 及全部 `l ≥ 1` 一致闭合！ -/
theorem central_vs_rc_ge1 (p : Plan) {l : ℕ} (hl : 1 ≤ l) :
    ∀ x ∈ p.central, Agrees p.built p.built.K x (guard (centralC p.X, 2 * p.X) 0.21 0.04 coeffC l) := by
  by_cases h : l ≤ 38
  · exact central_vs_rc_l1_38 p hl h
  · exact central_vs_rc_tail p (by omega)

/-- **真实案例 C 首点闭合（`l = 0`）**：
    - `s ∈ [0, 0.1145]`：标签差 `≤` 距离；
    - `s ∈ [0.1145, 0.285]`：由 `p.rt 0` 的单位圆线性化 `blockDet` 严格阻挡（依赖 `p.Bounds` 的 `T0Box/T1Box`）；
    - `s ∈ [0.285, 2 * p.X]`：由法向符号 `⟪p(s), q₀ - p(s)⟫ < 0` 直接排支撑。 -/
theorem central_vs_rc_l0 (p : Plan) (hb : p.Bounds) :
    ∀ x ∈ p.central, Agrees p.built p.built.K x (guard (centralC p.X, 2 * p.X) 0.21 0.04 coeffC 0) := by
  rintro _ ⟨u, hu, rfl⟩
  let s := 2 * p.X * (1 - u)
  let t : ℝ := 0.04
  let σ : ℝ := coeffC 0
  let α := 2 * p.X + 0.21 - π / 2
  have ⟨hpt, hlab⟩ := central_arc_reparam p u
  have ⟨hαlo, hαhi, hCd_lo, hCd_hi, hsa_lo, hsa_hi⟩ := caseC_alpha_bounds p
  change (0.99311 : ℝ) < cos α at hCd_lo
  change cos α < (0.99313 : ℝ) at hCd_hi
  change (0.11710 : ℝ) < sin α at hsa_lo
  change sin α < (0.11712 : ℝ) at hsa_hi
  have hσ_eq : σ = (0.1101409583972227 : ℝ) := by unfold σ coeffC; norm_num
  have ht_eq : (0.04 : ℝ) * ((1.18 : ℝ) ^ 0)⁻¹ = t := by unfold t; norm_num
  have hs_nn : 0 ≤ s := by unfold s; nlinarith [hu.2, p.pars.hX_pos]
  have hs_hi : s ≤ 2 * p.X := by unfold s; nlinarith [hu.1, p.pars.hX_pos]
  have hs_148 : s ≤ (1.48 : ℝ) := by linarith [(plan_X_sharp p).2]
  dsimp only
  rw [hpt]
  change Agrees p.built p.built.K
    (unitVec (π / 2 - 2 * p.X + s), centralArcLabel p.X u)
    (centralC p.X + ((0.04 : ℝ) * ((1.18 : ℝ) ^ 0)⁻¹) • unitVec 0.21,
      2 * p.X + ((0.04 : ℝ) * ((1.18 : ℝ) ^ 0)⁻¹) * σ)
  rw [ht_eq]
  rcases le_total s (0.1145 : ℝ) with hs1 | hs1
  · apply agrees_of_label_or_no_support; left
    have hlab_eq : (2 * p.X + t * σ) - centralArcLabel p.X u = s + σ * t := by rw [hlab]; ring
    rw [hlab_eq, abs_of_nonneg (by rw [hσ_eq]; unfold t; nlinarith)]
    have hsq : (s + σ * t) ^ 2 ≤
        dist (unitVec (π / 2 - 2 * p.X + s)) (centralC p.X + t • unitVec 0.21) ^ 2 := by
      rw [caseC_dist_sq_eq p s t]
      have hA_lo : s ^ 2 - s ^ 4 / 12 ≤ 4 * sin (s / 2) ^ 2 := four_sin_half_sq_ge hs_nn (by linarith)
      have hB_lo : 0.99311 * (s ^ 2 / 2 - s ^ 4 / 24) - 0.11712 * s ≤
          2 * sin (s / 2) * sin (s / 2 - α) := by
        have htrig : 2 * sin (s / 2) * sin (s / 2 - α) = cos α - cos (α - s) := by
          have h1 := Real.cos_add (s / 2) (α - s / 2)
          have h2 := Real.cos_sub (s / 2) (α - s / 2)
          rw [show s / 2 + (α - s / 2) = α by ring] at h1
          rw [show s / 2 - (α - s / 2) = s - α by ring] at h2
          have hsn : sin (α - s / 2) = -sin (s / 2 - α) := by
            rw [show α - s / 2 = -(s / 2 - α) by ring, sin_neg]
          have hcn : cos (α - s) = cos (s - α) := by
            rw [show α - s = -(s - α) by ring, cos_neg]
          rw [hsn] at h1 h2; rw [hcn]; linarith
        rw [htrig, Real.cos_sub α s]
        have hcs : cos s ≤ 1 - s ^ 2 / 2 + s ^ 4 / 24 := cos_le_taylor4 hs_nn
        have hss : sin s ≤ s := Real.sin_le hs_nn
        have h1mcs : s ^ 2 / 2 - s ^ 4 / 24 ≤ 1 - cos s := by linarith
        have hs2_le : s ^ 2 ≤ (0.1145 : ℝ) ^ 2 := by nlinarith
        have hnn : 0 ≤ s ^ 2 / 2 - s ^ 4 / 24 := by nlinarith
        have h1 : 0.99311 * (s ^ 2 / 2 - s ^ 4 / 24) ≤ cos α * (1 - cos s) := by nlinarith
        have h2 : sin α * sin s ≤ 0.11712 * s := by
          have hsin_nn : 0 ≤ sin s := sin_nonneg_of_nonneg_of_le_pi hs_nn (by linarith [pi_gt_three])
          nlinarith
        have h3 : cos α - (cos α * cos s + sin α * sin s) = cos α * (1 - cos s) - sin α * sin s := by ring
        linarith
      rw [hσ_eq]; unfold t
      have hpoly : 0 ≤ (1 - (0.1101409583972227 : ℝ) ^ 2) * (0.04 : ℝ) ^ 2 -
          2 * 0.04 * (0.1101409583972227 + 0.11712) * s +
          0.04 * 0.99311 * s ^ 2 - (1 / 12 + 0.04 * 0.99311 / 12) * s ^ 4 := by
        -- 函数在 [0, 0.1145] 递减，只需检查 s = 0.1145！
        have hs0 : 0 ≤ (0.1145 : ℝ) - s := by linarith
        have hs2_le : s ^ 2 ≤ (0.1145 : ℝ) ^ 2 := by nlinarith
        have hs4 : s ^ 4 ≤ (0.1145 : ℝ) ^ 4 := by nlinarith [sq_nonneg s]
        have hlin : 0 ≤ (0.1145 - s) * (2 * 0.04 * (0.1101409583972227 + 0.11712) - 0.04 * 0.99311 * (0.1145 + s)) := by
          nlinarith
        have hend : (0 : ℝ) ≤ (1 - (0.1101409583972227 : ℝ) ^ 2) * (0.04 : ℝ) ^ 2 -
            2 * 0.04 * (0.1101409583972227 + 0.11712) * 0.1145 +
            0.04 * 0.99311 * (0.1145 : ℝ) ^ 2 - (1 / 12 + 0.04 * 0.99311 / 12) * (0.1145 : ℝ) ^ 4 := by
          norm_num
        nlinarith
      have hring : (s ^ 2 - s ^ 4 / 12) + 2 * 0.04 * (0.99311 * (s ^ 2 / 2 - s ^ 4 / 24) - 0.11712 * s) +
          (0.04 : ℝ) ^ 2 - (s + 0.1101409583972227 * 0.04) ^ 2 =
          (1 - (0.1101409583972227 : ℝ) ^ 2) * (0.04 : ℝ) ^ 2 -
          2 * 0.04 * (0.1101409583972227 + 0.11712) * s +
          0.04 * 0.99311 * s ^ 2 - (1 / 12 + 0.04 * 0.99311 / 12) * s ^ 4 := by ring
      change 4 * sin (s / 2) ^ 2 + 2 * 0.04 * (2 * sin (s / 2) * sin (s / 2 - α)) + (0.04 : ℝ) ^ 2 ≥ _
      linarith
    nlinarith [dist_nonneg (x := unitVec (π / 2 - 2 * p.X + s)) (y := centralC p.X + t • unitVec 0.21)]
  have hs_mem : s ∈ Ioc (0 : ℝ) (2 * p.X) := ⟨by linarith, hs_hi⟩
  apply agrees_of_label_or_no_support; right
  intro a v hsup
  have hn_eq := caseC_support_normal_collinear p hs_mem hsup
  have hC_mem : centralC p.X ∈ p.built.K := by
    rw [← centralArcPt_one p.X]; exact central_pt_mem_K p ⟨zero_le_one, le_rfl⟩
  have hpos_blk := circle_support_pos_and_block hsup (norm_unitVec _) (caseC_q_out p (by norm_num : (0 : ℝ) < t))
    hC_mem (norm_unitVec _) (caseC_C_ne_arc p hs_mem) hn_eq
  rcases le_total s (0.285 : ℝ) with hs2 | hs2
  · -- 中段 [0.1145, 0.285]：由 p.rt 0 的线性化 blockDet 严格阻挡
    let q0 : P := centralC p.X + t • unitVec 0.21
    let z0 : P := guardRayPt p.T 0.688 0.18 1.18 0
    have hz0_mem : z0 ∈ p.built.K := rt_guard_mem_K p 0
    have hdet_nn : 0 ≤ blockDet (unitVec (π / 2 - 2 * p.X + s)) (unitVec (π / 2 - 2 * p.X + s)) q0 z0 :=
      hpos_blk.2.2 z0 hz0_mem
    rw [blockDet_unit_circle_eq (norm_unitVec _)] at hdet_nn
    have ⟨hc21_lo, hc21_hi, hs21_lo, hs21_hi⟩ := cos_021_bounds
    have ⟨hc688_lo, hc688_hi, hs688_lo, hs688_hi⟩ := trig_0688_bounds
    have ⟨hXlo, hXhi⟩ := plan_X_sharp p
    have hπlo : (3.14159265 : ℝ) < π := by linarith [Real.pi_gt_d20]
    have hπhi : π < (3.14159266 : ℝ) := by linarith [Real.pi_lt_d20]
    let θC := π / 2 - 2 * p.X
    have hθC_lo : (0.092624 : ℝ) < θC := by unfold θC; linarith
    have hθC_hi : θC < (0.092627 : ℝ) := by unfold θC; linarith
    have ⟨hcC_lo, hcC_hi, hsC_lo, hsC_hi⟩ := thetaC_trig_bounds hθC_lo hθC_hi
    have hq0_0 : (1.034834 : ℝ) < q0 0 ∧ q0 0 < (1.034835 : ℝ) := by
      have hq0_eq : q0 0 = cos θC + 0.04 * cos 0.21 := rfl
      rw [hq0_eq]
      exact ⟨by linarith only [hcC_lo, hc21_lo], by linarith only [hcC_hi, hc21_hi]⟩
    have hq0_1 : (0.100829 : ℝ) < q0 1 ∧ q0 1 < (0.100834 : ℝ) := by
      have hq1_eq : q0 1 = sin θC + 0.04 * sin 0.21 := rfl
      rw [hq1_eq]
      exact ⟨by linarith only [hsC_lo, hs21_lo], by linarith only [hsC_hi, hs21_hi]⟩
    have hT0 : (1.04694035 : ℝ) ≤ p.T 0 ∧ p.T 0 ≤ (1.04694078 : ℝ) := by
      have h := hb.tx; unfold DT.Lean20D.T0Box DT.Lean20D.QBox.mem at h
      have h1 : (1.04694035 : ℝ) = (104694035 : ℚ) / 10 ^ 8 := by norm_num
      have h2 : (1.04694078 : ℝ) = (104694078 : ℚ) / 10 ^ 8 := by norm_num
      rw [h1, h2]; exact ⟨by push_cast at h; exact h.1, by push_cast at h; exact h.2⟩
    have hT1 : (-0.07584167 : ℝ) ≤ p.T 1 ∧ p.T 1 ≤ (-0.07584136 : ℝ) := by
      have h := hb.ty; unfold DT.Lean20D.T1Box DT.Lean20D.QBox.mem at h
      have h1 : (-0.07584167 : ℝ) = (-7584167 : ℚ) / 10 ^ 8 := by norm_num
      have h2 : (-0.07584136 : ℝ) = (-7584136 : ℚ) / 10 ^ 8 := by norm_num
      rw [h1, h2]; exact ⟨by push_cast at h; exact h.1, by push_cast at h; exact h.2⟩
    have hz0_0 : (1.185993 : ℝ) < z0 0 ∧ z0 0 < (1.185995 : ℝ) := by
      have hz0_eq : z0 0 = p.T 0 + 0.18 * cos 0.688 := by
        show p.T 0 + 0.18 * ((1.18 : ℝ) ^ (0 : ℕ))⁻¹ * cos 0.688 = p.T 0 + 0.18 * cos 0.688
        rw [pow_zero, inv_one, mul_one]
      rw [hz0_eq]
      exact ⟨by linarith only [hT0.1, hc688_lo], by linarith only [hT0.2, hc688_hi]⟩
    have hz0_1 : (0.038457 : ℝ) < z0 1 ∧ z0 1 < (0.038458 : ℝ) := by
      have hz1_eq : z0 1 = p.T 1 + 0.18 * sin 0.688 := by
        show p.T 1 + 0.18 * ((1.18 : ℝ) ^ (0 : ℕ))⁻¹ * sin 0.688 = p.T 1 + 0.18 * sin 0.688
        rw [pow_zero, inv_one, mul_one]
      rw [hz1_eq]
      exact ⟨by linarith only [hT1.1, hs688_lo], by linarith only [hT1.2, hs688_hi]⟩
    have hneg_final := caseC_l0_mid_core hθC_lo hθC_hi hs1 hs2 hq0_0 hq0_1 hz0_0 hz0_1
      (nq := ‖q0‖ ^ 2) (nz := ‖z0‖ ^ 2)
      (by simpa only [pow_two] using norm2 q0) (by simpa only [pow_two] using norm2 z0)
    have hdet_eq : ⟪unitVec (π / 2 - 2 * p.X + s), (‖z0‖ ^ 2 - 1) • q0 - (‖q0‖ ^ 2 - 1) • z0⟫ + (‖q0‖ ^ 2 - ‖z0‖ ^ 2) =
        ((‖z0‖ ^ 2 - 1) * q0 0 - (‖q0‖ ^ 2 - 1) * z0 0) * cos (θC + s) +
        ((‖z0‖ ^ 2 - 1) * q0 1 - (‖q0‖ ^ 2 - 1) * z0 1) * sin (θC + s) + (‖q0‖ ^ 2 - ‖z0‖ ^ 2) := by
      rw [dot2]
      change cos (θC + s) * ((‖z0‖ ^ 2 - 1) * q0 0 - (‖q0‖ ^ 2 - 1) * z0 0) +
          sin (θC + s) * ((‖z0‖ ^ 2 - 1) * q0 1 - (‖q0‖ ^ 2 - 1) * z0 1) +
          (‖q0‖ ^ 2 - ‖z0‖ ^ 2) = _
      ring
    linarith only [hdet_nn, hdet_eq, hneg_final]
  · -- 远段 [0.285, 2*X]：法向内积 ⟪p(s), q0 - p(s)⟫ < 0 直接矛盾！
    have hpos_in : 0 ≤ ⟪unitVec (π / 2 - 2 * p.X + s),
        (centralC p.X + t • unitVec 0.21) - unitVec (π / 2 - 2 * p.X + s)⟫ := hpos_blk.2.1
    rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_unitVec, one_pow,
      inner_add_right, real_inner_smul_right] at hpos_in
    unfold centralC at hpos_in
    rw [inner_unitVec_unitVec, inner_unitVec_unitVec,
      show π / 2 - 2 * p.X + s - (π / 2 - 2 * p.X) = s by ring,
      show π / 2 - 2 * p.X + s - 0.21 = s - α by unfold α; ring] at hpos_in
    have hs_pi : s ≤ π := by linarith only [hs_hi, (plan_X_sharp p).2, Real.pi_gt_three]
    have hcs_hi : cos s ≤ cos 0.285 :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) hs_pi hs2
    have h0285_hi : cos 0.285 < (0.9597 : ℝ) := by
      have h4 := cos_le_taylor4 (by norm_num : (0 : ℝ) ≤ 0.285)
      linarith only [h4]
    have hcos_sa : cos (s - α) ≤ 1 := Real.cos_le_one _
    change 0 ≤ cos s + 0.04 * cos (s - α) - 1 at hpos_in
    linarith only [hpos_in, hcs_hi, h0285_hi, hcos_sa]

/-- **真实案例 C 总定理**：对任意 `p : Plan`（带 `p.Bounds`），`Tiles p.built p.built.K p.central p.rc` 完全闭合！ -/
theorem tiles_central_rc (p : Plan) (hb : p.Bounds) :
    Tiles p.built p.built.K p.central p.rc := by
  intro x hx y hy
  rw [Plan.rc, ray, mem_insert_iff] at hy
  rcases hy with rfl | ⟨l, rfl⟩
  · exact central_vs_rc_anchor_t0 p x hx
  · cases l with
    | zero => exact central_vs_rc_l0 p hb x hx
    | succ k => exact central_vs_rc_ge1 p (Nat.succ_pos k) x hx

/-! ## 5. 真实案例 T（`p.upper (-p.X)` 对 `p.rt`）与 B（`p.lower (-p.X)` 对 `p.rb`） -/

/-- **真实上轨弧长参数化导数关系（无需 Lipschitz 假定）**：
    `p.s.rail 1` 在 `(p.s.lo, p.s.hi)` 内具有精确导数 `speed • tangent`（`‖tangent‖ = 1`），
    且上轨标签 `p.u` 精确具有导数 `speed`！ -/
theorem upper_unit_speed_and_label (p : Plan) {g : ℝ} (hg : g ∈ Ioo p.s.lo p.s.hi) :
    HasDerivAt (p.s.rail 1) (p.s.speed 1 g • p.s.tangent 1 g) g ∧
    HasDerivAt p.u (p.s.speed 1 g) g := by
  have h1 := p.s.hasDerivAt_rail (σ := 1) (by norm_num) (Ioo_subset_Icc_self hg)
  have h2 : HasDerivAt p.u (p.s.speed 1 g) g := by
    have ha := p.s.hasDerivAt_arcLen (σ := 1) p.pars.hX_mem hg
    change HasDerivAt (fun t => 2 * p.X + p.s.arcLen 1 (-p.X) t) (p.s.speed 1 g) g
    simpa using ha.const_add (2 * p.X)
  exact ⟨h1, h2⟩

/-- **真实下轨弧长参数化导数关系（无需 Lipschitz 假定）**：
    `p.s.rail (-1)` 具有精确导数 `speed • tangent`，下轨标签 `p.v` 具有精确导数 `speed`！ -/
theorem lower_unit_speed_and_label (p : Plan) {g : ℝ} (hg : g ∈ Ioo p.s.lo p.s.hi) :
    HasDerivAt (p.s.rail (-1)) (p.s.speed (-1) g • p.s.tangent (-1) g) g ∧
    HasDerivAt p.v (p.s.speed (-1) g) g := by
  have h1 := p.s.hasDerivAt_rail (σ := -1) (by norm_num) (Ioo_subset_Icc_self hg)
  have h2 : HasDerivAt p.v (p.s.speed (-1) g) g :=
    p.s.hasDerivAt_arcLen (σ := -1) p.pars.hX_mem hg
  exact ⟨h1, h2⟩

/-- **真实案例 T 锚点几何严格验证**：
    从 `Lean20D.ideal_trig_and_x_boxes` 无额外假设推出：
    1. 外法向对齐 `⟪p.s.normal 1 p.G, unitVec 0.688⟫ > 0.93`（`p.rt` 严格向带外伸出）；
    2. 后向切向投影 `⟪-p.s.tangent 1 p.G, unitVec 0.688⟫ < 0.368`；
    3. 与尾段斜率 `coeffT n ≤ 0.0778` 结合，渐近阈值 `2*(c+σ)/(1-σ²) < 0.90 < 1/√1.18`。 -/
theorem caseT_anchor_geometry (p : Plan) :
    (0.93 : ℝ) < ⟪p.s.normal 1 p.G, unitVec 0.688⟫ ∧
    ⟪-p.s.tangent 1 p.G, unitVec 0.688⟫ < (0.368 : ℝ) ∧
    (2 * ((0.368 : ℝ) + 0.0778) / (1 - (0.0778 : ℝ) ^ 2)) ^ 2 < (1.18 : ℝ)⁻¹ := by
  have hbox := DT.Lean20D.ideal_trig_and_x_boxes p.ideal
  have hcg := hbox.1; unfold DT.Lean20D.cosGBox DT.Lean20D.QBox.mem at hcg; push_cast at hcg
  have hsg := hbox.2.1; unfold DT.Lean20D.sinGBox DT.Lean20D.QBox.mem at hsg; push_cast at hsg
  have hxg := hbox.2.2.2.2.2.2.2.2.1; unfold DT.Lean20D.xGBox DT.Lean20D.QBox.mem at hxg; push_cast at hxg
  have hcc := hbox.2.2.2.2.2.2.2.2.2.2.1; unfold DT.Lean20D.cGBox DT.Lean20D.QBox.mem at hcc; push_cast at hcc
  have ⟨hd0_lo, hd0_hi, hd1_lo, hd1_hi⟩ := trig_0688_bounds
  have hgm := p.pars.hG_mem
  have hcos_ang : cos (p.s.normalAngle 1 p.G) = cos p.G * p.s.c p.G - sin p.G * p.s.x p.G := by
    unfold StripData.normalAngle; rw [one_mul, cos_add, p.s.cos_angle hgm, p.s.sin_angle hgm]
  have hsin_ang : sin (p.s.normalAngle 1 p.G) = sin p.G * p.s.c p.G + cos p.G * p.s.x p.G := by
    unfold StripData.normalAngle; rw [one_mul, sin_add, p.s.cos_angle hgm, p.s.sin_angle hgm]
  have hn0 : (0.95175 : ℝ) < p.s.normal 1 p.G 0 ∧ p.s.normal 1 p.G 0 < (0.95177 : ℝ) := by
    rw [StripData.normal, eVec_zero, hcos_ang]
    have hc_eq : p.s.c p.G = sqrt (1 - p.s.x p.G ^ 2) := rfl
    rw [hc_eq]; constructor <;> nlinarith
  have hn1 : (0.30684 : ℝ) < p.s.normal 1 p.G 1 ∧ p.s.normal 1 p.G 1 < (0.30686 : ℝ) := by
    rw [StripData.normal, eVec_one, hsin_ang]
    have hc_eq : p.s.c p.G = sqrt (1 - p.s.x p.G ^ 2) := rfl
    rw [hc_eq]; constructor <;> nlinarith
  have hnorm_in : (0.93 : ℝ) < ⟪p.s.normal 1 p.G, unitVec 0.688⟫ := by
    rw [dot2]
    have h0 : unitVec 0.688 0 = cos 0.688 := rfl
    have h1 : unitVec 0.688 1 = sin 0.688 := rfl
    rw [h0, h1]; nlinarith
  have htan_eq : -p.s.tangent 1 p.G = rot90 (p.s.normal 1 p.G) := by
    unfold StripData.tangent railTangent StripData.normal StripData.normalAngle StripData.angle
    simp [rot90]
  have htan_in : ⟪-p.s.tangent 1 p.G, unitVec 0.688⟫ < (0.368 : ℝ) := by
    rw [htan_eq, dot2, rot90_zero, rot90_one]
    have h0 : unitVec 0.688 0 = cos 0.688 := rfl
    have h1 : unitVec 0.688 1 = sin 0.688 := rfl
    rw [h0, h1]; nlinarith
  exact ⟨hnorm_in, htan_in, by norm_num⟩

/-- **真实案例 B 锚点几何严格验证**：
    从 `Lean20D.ideal_trig_and_x_boxes` 无额外假设推出：
    1. 外法向对齐 `⟪p.s.normal (-1) p.G, unitVec (-0.938)⟫ > 0.998`（`p.rb` 几乎沿正外法向伸出！）；
    2. 后向切向投影 `⟪-p.s.tangent (-1) p.G, unitVec (-0.938)⟫ < 0.059`；
    3. 与尾段斜率 `coeffB n ≤ 0.3331` 结合，渐近阈值 `2*(c+σ)/(1-σ²) < 0.89 < 1/√1.18`。 -/
theorem caseB_anchor_geometry (p : Plan) :
    (0.998 : ℝ) < ⟪p.s.normal (-1) p.G, unitVec (-0.938)⟫ ∧
    ⟪-p.s.tangent (-1) p.G, unitVec (-0.938)⟫ < (0.059 : ℝ) ∧
    (2 * ((0.059 : ℝ) + 0.3331) / (1 - (0.3331 : ℝ) ^ 2)) ^ 2 < (1.18 : ℝ)⁻¹ := by
  have hbox := DT.Lean20D.ideal_trig_and_x_boxes p.ideal
  have hcg := hbox.1; unfold DT.Lean20D.cosGBox DT.Lean20D.QBox.mem at hcg; push_cast at hcg
  have hsg := hbox.2.1; unfold DT.Lean20D.sinGBox DT.Lean20D.QBox.mem at hsg; push_cast at hsg
  have hxg := hbox.2.2.2.2.2.2.2.2.1; unfold DT.Lean20D.xGBox DT.Lean20D.QBox.mem at hxg; push_cast at hxg
  have hcc := hbox.2.2.2.2.2.2.2.2.2.2.1; unfold DT.Lean20D.cGBox DT.Lean20D.QBox.mem at hcc; push_cast at hcc
  have ⟨hd0_lo, hd0_hi, hd1_lo, hd1_hi⟩ := trig_0938_bounds
  have hgm := p.pars.hG_mem
  have hcos_ang : cos (p.s.normalAngle (-1) p.G) = cos p.G * p.s.c p.G + sin p.G * p.s.x p.G := by
    unfold StripData.normalAngle; rw [neg_one_mul, ← sub_eq_add_neg, cos_sub, p.s.cos_angle hgm, p.s.sin_angle hgm]
  have hsin_ang : sin (p.s.normalAngle (-1) p.G) = sin p.G * p.s.c p.G - cos p.G * p.s.x p.G := by
    unfold StripData.normalAngle; rw [neg_one_mul, ← sub_eq_add_neg, sin_sub, p.s.cos_angle hgm, p.s.sin_angle hgm]
  have hn0 : (0.63737 : ℝ) < p.s.normal (-1) p.G 0 ∧ p.s.normal (-1) p.G 0 < (0.63740 : ℝ) := by
    rw [StripData.normal, eVec_zero, hcos_ang]
    have hc_eq : p.s.c p.G = sqrt (1 - p.s.x p.G ^ 2) := rfl
    rw [hc_eq]; constructor <;> nlinarith
  have hn1 : (-0.77056 : ℝ) < p.s.normal (-1) p.G 1 ∧ p.s.normal (-1) p.G 1 < (-0.77053 : ℝ) := by
    rw [StripData.normal, eVec_one, hsin_ang]
    have hc_eq : p.s.c p.G = sqrt (1 - p.s.x p.G ^ 2) := rfl
    rw [hc_eq]; constructor <;> nlinarith
  have hnorm_in : (0.998 : ℝ) < ⟪p.s.normal (-1) p.G, unitVec (-0.938)⟫ := by
    rw [dot2]
    have h0 : unitVec (-0.938) 0 = cos (-0.938) := rfl
    have h1 : unitVec (-0.938) 1 = sin (-0.938) := rfl
    rw [h0, h1]; nlinarith
  have htan_eq : -p.s.tangent (-1) p.G = -rot90 (p.s.normal (-1) p.G) := by
    unfold StripData.tangent railTangent StripData.normal StripData.normalAngle StripData.angle
    simp [rot90]
  have htan_in : ⟪-p.s.tangent (-1) p.G, unitVec (-0.938)⟫ < (0.059 : ℝ) := by
    rw [htan_eq, inner_neg_left, dot2, rot90_zero, rot90_one]
    have h0 : unitVec (-0.938) 0 = cos (-0.938) := rfl
    have h1 : unitVec (-0.938) 1 = sin (-0.938) := rfl
    rw [h0, h1]; nlinarith
  exact ⟨hnorm_in, htan_in, by norm_num⟩

/-- **真实案例 T 锚点闭合**：`p.topSite` 对整条 `p.rt` 无条件满足 `Agrees`。 -/
theorem upper_vs_rt_anchor_s0 (p : Plan) :
    ∀ y ∈ p.rt, Agrees p.built p.built.K p.topSite y := by
  intro y hy
  have hy' : y = p.topSite ∨ ∃ l : ℕ, guard p.topSite 0.688 0.18 coeffT l = y := hy
  rcases hy' with rfl | ⟨l, rfl⟩
  · exact agrees_of_label_or_no_support (Or.inl (by simp))
  · apply agrees_of_label_or_no_support; left
    have hle := abs_label_le_dist_at_anchor (P₀ := p.T) (d := unitVec 0.688)
      (hP := p.u p.G) (σ := coeffT l) (t := 0.18 * ((1.18 : ℝ) ^ l)⁻¹)
      (norm_unitVec 0.688) (by positivity) (by linarith [coeffT_le_038 l])
    change |(p.u p.G + 0.18 * ((1.18 : ℝ) ^ l)⁻¹ * coeffT l) - p.u p.G| ≤
      dist p.T (p.T + (0.18 * ((1.18 : ℝ) ^ l)⁻¹) • unitVec 0.688)
    rwa [mul_comm (0.18 * ((1.18 : ℝ) ^ l)⁻¹) (coeffT l)]

/-- **真实案例 B 锚点闭合**：`p.botSite` 对整条 `p.rb` 无条件满足 `Agrees`。 -/
theorem lower_vs_rb_anchor_s0 (p : Plan) :
    ∀ y ∈ p.rb, Agrees p.built p.built.K p.botSite y := by
  intro y hy
  have hy' : y = p.botSite ∨ ∃ l : ℕ, guard p.botSite (-0.938) 0.04 coeffB l = y := hy
  rcases hy' with rfl | ⟨l, rfl⟩
  · exact agrees_of_label_or_no_support (Or.inl (by simp))
  · apply agrees_of_label_or_no_support; left
    have hle := abs_label_le_dist_at_anchor (P₀ := p.bot) (d := unitVec (-0.938))
      (hP := p.v p.G) (σ := coeffB l) (t := 0.04 * ((1.18 : ℝ) ^ l)⁻¹)
      (norm_unitVec (-0.938)) (by positivity) (by linarith [coeffB_le_038 l])
    change |(p.v p.G + 0.04 * ((1.18 : ℝ) ^ l)⁻¹ * coeffB l) - p.v p.G| ≤
      dist p.bot (p.bot + (0.04 * ((1.18 : ℝ) ^ l)⁻¹) • unitVec (-0.938))
    rwa [mul_comm (0.04 * ((1.18 : ℝ) ^ l)⁻¹) (coeffB l)]

/-- **真实案例 T 抽象切向锥模板实例化**：
    给定上轨 `[g, p.G]` 上的切向锥投影界 `⟪p.s.rail 1 g - p.T, unitVec 0.688⟫ ≤ c * (p.u p.G - p.u g)`
    （无需预先假定标签 Lipschitz），结合 `|coeffT l| ≤ 0.38` 即可直接得出 `Agrees`。 -/
theorem upper_vs_rt_of_cone (p : Plan) {g c : ℝ} {l : ℕ}
    (_hg : g ∈ Icc (-p.X) p.G)
    (hs_nn : 0 ≤ p.u p.G - p.u g)
    (hcone : ⟪p.s.rail 1 g - p.T, unitVec 0.688⟫ ≤ c * (p.u p.G - p.u g))
    (hratio : (1 + c) * (p.u p.G - p.u g) ≤ (0.62 : ℝ) * (0.18 * ((1.18 : ℝ) ^ l)⁻¹)) :
    Agrees p.built p.built.K (p.s.rail 1 g, p.u g) (guard p.topSite 0.688 0.18 coeffT l) := by
  apply agrees_of_label_or_no_support; left
  let s := p.u p.G - p.u g
  have := abs_label_le_dist_of_proj_cone_038 (P₀ := p.T) (q_curve := p.s.rail 1 g)
    (d := unitVec 0.688) (hP := p.u p.G) (η := -1) (σ := coeffT l)
    (s := s) (t := 0.18 * ((1.18 : ℝ) ^ l)⁻¹) (c := c)
    (norm_unitVec 0.688) (by norm_num) hs_nn (by positivity) (coeffT_le_038 l) hcone hratio
  have h1 : p.u p.G + (-1) * s = p.u g := by unfold s; ring
  have h2 : p.u p.G + coeffT l * (0.18 * ((1.18 : ℝ) ^ l)⁻¹) =
      p.u p.G + 0.18 * ((1.18 : ℝ) ^ l)⁻¹ * coeffT l := by ring
  rw [h1, h2, abs_sub_comm] at this
  exact this

/-- **真实案例 B 抽象切向锥模板实例化**：
    给定下轨 `[g, p.G]` 上的切向锥投影界 `⟪p.s.rail (-1) g - p.bot, unitVec (-0.938)⟫ ≤ c * (p.v p.G - p.v g)`，
    结合 `|coeffB l| ≤ 0.38` 即可直接得出 `Agrees`。 -/
theorem lower_vs_rb_of_cone (p : Plan) {g c : ℝ} {l : ℕ}
    (_hg : g ∈ Icc (-p.X) p.G)
    (hs_nn : 0 ≤ p.v p.G - p.v g)
    (hcone : ⟪p.s.rail (-1) g - p.bot, unitVec (-0.938)⟫ ≤ c * (p.v p.G - p.v g))
    (hratio : (1 + c) * (p.v p.G - p.v g) ≤ (0.62 : ℝ) * (0.04 * ((1.18 : ℝ) ^ l)⁻¹)) :
    Agrees p.built p.built.K (p.s.rail (-1) g, p.v g) (guard p.botSite (-0.938) 0.04 coeffB l) := by
  apply agrees_of_label_or_no_support; left
  let s := p.v p.G - p.v g
  have := abs_label_le_dist_of_proj_cone_038 (P₀ := p.bot) (q_curve := p.s.rail (-1) g)
    (d := unitVec (-0.938)) (hP := p.v p.G) (η := -1) (σ := coeffB l)
    (s := s) (t := 0.04 * ((1.18 : ℝ) ^ l)⁻¹) (c := c)
    (norm_unitVec (-0.938)) (by norm_num) hs_nn (by positivity) (coeffB_le_038 l) hcone hratio
  have h1 : p.v p.G + (-1) * s = p.v g := by unfold s; ring
  have h2 : p.v p.G + coeffB l * (0.04 * ((1.18 : ℝ) ^ l)⁻¹) =
      p.v p.G + 0.04 * ((1.18 : ℝ) ^ l)⁻¹ * coeffB l := by ring
  rw [h1, h2, abs_sub_comm] at this
  exact this

/-! ## 公理核检 -/

#print axioms abs_label_le_dist_unit_speed_cone
#print axioms support_normal_perp_tangent
#print axioms no_support_of_blocker_det
#print axioms circle_support_pos_and_block
#print axioms circle_no_support_of_prev_guard
#print axioms coeffC_le_038
#print axioms coeffB_le_038
#print axioms coeffT_le_038
#print axioms central_vs_rc_anchor_t0
#print axioms central_vs_rc_anchor_s0
#print axioms central_vs_rc_tail
#print axioms central_vs_rc_l1_38
#print axioms central_vs_rc_ge1
#print axioms central_vs_rc_l0
#print axioms tiles_central_rc
#print axioms upper_unit_speed_and_label
#print axioms lower_unit_speed_and_label
#print axioms caseT_anchor_geometry
#print axioms caseB_anchor_geometry
#print axioms upper_vs_rt_anchor_s0
#print axioms lower_vs_rb_anchor_s0
#print axioms upper_vs_rt_of_cone
#print axioms lower_vs_rb_of_cone

end
end DT.Lean23R
