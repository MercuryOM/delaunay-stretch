import Lean23D

open DT.Path19 DT.Lean17J Real Set

/-!
# Lean24E：有效扇形与接触几何基本界

在 `Touching b α g h y v`、`0 < X < 1`、`cos X = X`、`b ≤ π / 2 + X`（记 `L = π / 2`）条件下，
独立证明并导出以下可复用结论（零 `sorry`、零 `admit`、零 `native_decide`、零额外公理）：

1. 初等正弦界：
   - `sin_ge_sub_cube_div_six`：`0 ≤ x → x - x ^ 3 / 6 ≤ sin x`
   - `sin_ge_mul_31_div_100`：`0 ≤ b ≤ 231 / 100 → (31 / 100) * b ≤ sin b`
   - `sin_ge_mul_85_div_100`：`0 ≤ α ≤ 84 / 100 → (85 / 100) * α ≤ sin α`
   - `sin_ge_mul_81_div_100`：`0 ≤ α ≤ 84 / 100 → (81 / 100) * α ≤ sin α`
2. 恒等式与角度范围：
   - `touching_identities`：`g + sin b = -h - sin α ∧ b + g = α - h`
   - `touching_alpha_mem`：`α ∈ Ioc 0 (π / 2 - X)`
   - `b_le_147052_mul_L`：`b ≤ (147052 / 100000) * (π / 2)`
   - `touching_b_le_231_div_100` 与 `touching_alpha_le_84_div_100`
3. 角度差核心界：
   - `touching_b_sub_alpha_gt`：`(3 / 5) * b < b - α`（且更强 `(116 / 185) * b ≤ b - α`）
   - `touching_alpha_lt_two_fifths_b`：`α < (2 / 5) * b`
4. 有效扇形主定理及伴随推论：
   - `effective_sector_left`：`0 < 1 + g / (π / 2) + (3 / 20) * (b / (π / 2))`
   - `effective_sector_right`：`0 < 1 - g / (π / 2) - (3 / 5) * (b / (π / 2))`
   - `effective_sector_pos`：`0 < (1 + g / (π / 2) + (3 / 20) * (b / (π / 2))) * (1 - g / (π / 2) - (3 / 5) * (b / (π / 2)))`
   - 对称的 `h` 扇形推论 `effective_sector_left_h`、`effective_sector_right_h`、`effective_sector_pos_h`
-/

namespace DT.Lean24E
noncomputable section

/-! ## 1. 初等正弦上下界 -/

/-- 对 `x ≥ 0`，有 `1 - x ^ 2 / 2 ≤ cos x`。 -/
theorem cos_ge_one_sub_sq_div_two {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ cos x := by
  have hmono : MonotoneOn (fun t : ℝ => cos t - (1 - t ^ 2 / 2)) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro t ht
      have ht0 : 0 ≤ t := (interior_subset ht : 0 ≤ t)
      have hd : HasDerivAt (fun u : ℝ => cos u - (1 - u ^ 2 / 2)) (-sin t + t) t := by
        have h1 : HasDerivAt cos (-sin t) t := hasDerivAt_cos t
        have h2 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2) (-t) t := by
          convert (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2) using 1
          ring
        convert h1.sub h2 using 1
        ring
      rw [hd.deriv]
      linarith [Real.sin_le ht0]
  have h0 := hmono (show (0 : ℝ) ∈ Ici 0 by simp) hx hx
  simp at h0
  linarith

/-- 对 `x ≥ 0`，有 `x - x ^ 3 / 6 ≤ sin x`。 -/
theorem sin_ge_sub_cube_div_six {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ sin x := by
  have hmono : MonotoneOn (fun t : ℝ => sin t - (t - t ^ 3 / 6)) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro t ht
      have ht0 : 0 ≤ t := (interior_subset ht : 0 ≤ t)
      have hd : HasDerivAt (fun u : ℝ => sin u - (u - u ^ 3 / 6)) (cos t - (1 - t ^ 2 / 2)) t := by
        have h1 : HasDerivAt sin (cos t) t := hasDerivAt_sin t
        have h2 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6) (1 - t ^ 2 / 2) t :=
          ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).congr_deriv (by norm_num; ring)
        exact h1.sub h2
      rw [hd.deriv]
      linarith [cos_ge_one_sub_sq_div_two ht0]
  have h0 := hmono (show (0 : ℝ) ∈ Ici 0 by simp) hx hx
  simp at h0
  linarith

/-- 在 `b ∈ [0, 2.31]` 上，分段用三次泰勒下界与单调性得 `(31 / 100) * b ≤ sin b`。 -/
theorem sin_ge_mul_31_div_100 {b : ℝ} (hb0 : 0 ≤ b) (hb_hi : b ≤ 231 / 100) :
    (31 / 100 : ℝ) * b ≤ sin b := by
  rcases le_total b (17 / 10 : ℝ) with hb1 | hb2
  · have htaylor := sin_ge_sub_cube_div_six hb0
    have hsq : b ^ 2 ≤ (17 / 10 : ℝ) ^ 2 := by nlinarith
    have hpoly : (31 / 100 : ℝ) * b ≤ b - b ^ 3 / 6 := by nlinarith
    linarith
  · have hpi_lo : (3.1415 : ℝ) < π := Real.pi_gt_d4
    have hpi_hi : π < (3.1416 : ℝ) := Real.pi_lt_d4
    have hsub : sin (π - b) = sin b := Real.sin_pi_sub b
    have h83_le : (83 / 100 : ℝ) ≤ π - b := by linarith
    have hpib_le : π - b ≤ π / 2 := by linarith
    have hmono : sin (83 / 100 : ℝ) ≤ sin (π - b) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hpib_le h83_le
    have htaylor : (83 / 100 : ℝ) - (83 / 100 : ℝ) ^ 3 / 6 ≤ sin (83 / 100 : ℝ) :=
      sin_ge_sub_cube_div_six (by norm_num)
    have hnum : (31 / 100 : ℝ) * b ≤ (83 / 100 : ℝ) - (83 / 100 : ℝ) ^ 3 / 6 := by
      linarith
    rw [← hsub]
    linarith

/-- 在 `α ∈ [0, 0.84]` 上，有 `(85 / 100) * α ≤ sin α`。 -/
theorem sin_ge_mul_85_div_100 {α : ℝ} (hα0 : 0 ≤ α) (hα_hi : α ≤ 84 / 100) :
    (85 / 100 : ℝ) * α ≤ sin α := by
  have htaylor := sin_ge_sub_cube_div_six hα0
  have hsq : α ^ 2 ≤ (84 / 100 : ℝ) ^ 2 := by nlinarith
  have hpoly : (85 / 100 : ℝ) * α ≤ α - α ^ 3 / 6 := by nlinarith
  linarith

/-- 在 `α ∈ [0, 0.84]` 上，有 `(81 / 100) * α ≤ sin α`（由 `85 / 100` 版直接推出）。 -/
theorem sin_ge_mul_81_div_100 {α : ℝ} (hα0 : 0 ≤ α) (hα_hi : α ≤ 84 / 100) :
    (81 / 100 : ℝ) * α ≤ sin α := by
  linarith [sin_ge_mul_85_div_100 hα0 hα_hi]

/-! ## 2. 接触恒等式与角度上界 -/

/-- 接触几何的两个基本恒等式：`g + sin b = -h - sin α` 与 `b + g = α - h`。 -/
theorem touching_identities {b α g h y v : ℝ} (ht : Touching b α g h y v) :
    g + sin b = -h - sin α ∧ b + g = α - h := by
  constructor <;> linarith [ht.angle, ht.root]

/-- `α ∈ (0, π / 2 - X]`。 -/
theorem touching_alpha_mem {X b α g h y v : ℝ}
    (ht : Touching b α g h y v)
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hb_hi : b ≤ π / 2 + X) :
    α ∈ Ioc 0 (π / 2 - X) :=
  ⟨ht.right.1, alpha_le_A_of_touching ht hX0 hX1 hdot hb_hi⟩

/-- `b ≤ π / 2 + X` 蕴含 `b ≤ (147052 / 100000) * (π / 2)`。 -/
theorem b_le_147052_mul_L {X b : ℝ}
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hb_hi : b ≤ π / 2 + X) :
    b ≤ (147052 / 100000 : ℝ) * (π / 2) := by
  have hX_hi : X < (739086 / 1000000 : ℝ) := (DT.Lean17J.dottie_X_bounds hX0 hX1 hdot).2
  have hpi_lo : (3.141592 : ℝ) < π := Real.pi_gt_d6
  linarith

/-- `b ≤ π / 2 + X` 蕴含 `b ≤ 2.31`。 -/
theorem b_le_231_div_100 {X b : ℝ}
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hb_hi : b ≤ π / 2 + X) :
    b ≤ 231 / 100 := by
  have hX_hi : X < (739086 / 1000000 : ℝ) := (DT.Lean17J.dottie_X_bounds hX0 hX1 hdot).2
  have hpi_hi : π < (3.1416 : ℝ) := Real.pi_lt_d4
  linarith

/-- `α ≤ π / 2 - X` 蕴含 `α ≤ 0.84`。 -/
theorem alpha_le_84_div_100 {X α : ℝ}
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hα_hi : α ≤ π / 2 - X) :
    α ≤ 84 / 100 := by
  have hX_lo : (739085 / 1000000 : ℝ) < X := (DT.Lean17J.dottie_X_bounds hX0 hX1 hdot).1
  have hpi_hi : π < (3.1416 : ℝ) := Real.pi_lt_d4
  linarith

/-! ## 3. 角度差核心界：`b - α > (3 / 5) * b` -/

/-- 更紧的线性下界：`(116 / 185) * b ≤ b - α`（即 `α ≤ (69 / 185) * b`）。 -/
theorem touching_b_sub_alpha_ge_tight {X b α g h y v : ℝ}
    (ht : Touching b α g h y v)
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hb_hi : b ≤ π / 2 + X) :
    (116 / 185 : ℝ) * b ≤ b - α := by
  have hb_ub : b ≤ 231 / 100 := b_le_231_div_100 hX0 hX1 hdot hb_hi
  have hα_mem : α ∈ Ioc 0 (π / 2 - X) := touching_alpha_mem ht hX0 hX1 hdot hb_hi
  have hα_ub : α ≤ 84 / 100 := alpha_le_84_div_100 hX0 hX1 hdot hα_mem.2
  have hsin_b : (31 / 100 : ℝ) * b ≤ sin b := sin_ge_mul_31_div_100 ht.left.1.le hb_ub
  have hsin_α : (85 / 100 : ℝ) * α ≤ sin α := sin_ge_mul_85_div_100 hα_mem.1.le hα_ub
  have hroot : α + sin α = b - sin b := ht.root
  linarith

/-- 核心严格界：`(3 / 5) * b < b - α`（即 `0.6 * b < b - α`）。 -/
theorem touching_b_sub_alpha_gt {X b α g h y v : ℝ}
    (ht : Touching b α g h y v)
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hb_hi : b ≤ π / 2 + X) :
    (3 / 5 : ℝ) * b < b - α := by
  have htight := touching_b_sub_alpha_ge_tight ht hX0 hX1 hdot hb_hi
  have hb_pos : 0 < b := ht.left.1
  linarith

/-- 等价推论：`α < (2 / 5) * b`。 -/
theorem touching_alpha_lt_two_fifths_b {X b α g h y v : ℝ}
    (ht : Touching b α g h y v)
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hb_hi : b ≤ π / 2 + X) :
    α < (2 / 5 : ℝ) * b := by
  linarith [touching_b_sub_alpha_gt ht hX0 hX1 hdot hb_hi]

/-! ## 4. 有效扇形主定理及伴随推论 -/

/-- `g` 扇形左因子严格为正（甚至有更强的 `0 < 1 + g / (π / 2)`）。 -/
theorem effective_sector_left {b α g h y v : ℝ}
    (ht : Touching b α g h y v) :
    0 < 1 + g / (π / 2) + (3 / 20) * (b / (π / 2)) := by
  have hL : 0 < π / 2 := Real.pi_div_two_pos
  have hg_lo : -(π / 2) < g := ht.left.2.2.1
  have hb_pos : 0 < b := ht.left.1
  have hsum : 0 < π / 2 + g + (3 / 20) * b := by linarith
  have heq : 1 + g / (π / 2) + (3 / 20) * (b / (π / 2)) =
      (π / 2 + g + (3 / 20) * b) / (π / 2) := by
    field_simp [hL.ne']
  rw [heq]
  exact div_pos hsum hL

/-- `g` 扇形右因子严格为正：`0 < 1 - g / (π / 2) - (3 / 5) * (b / (π / 2))`。 -/
theorem effective_sector_right {X b α g h y v : ℝ}
    (ht : Touching b α g h y v)
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hb_hi : b ≤ π / 2 + X) :
    0 < 1 - g / (π / 2) - (3 / 5) * (b / (π / 2)) := by
  have hL : 0 < π / 2 := Real.pi_div_two_pos
  have hdiff := touching_b_sub_alpha_gt ht hX0 hX1 hdot hb_hi
  have hh_lo : -(π / 2) < h := ht.right.2.2.1
  have hang : h = -g - (b - α) := ht.angle
  have hsum : 0 < π / 2 - g - (3 / 5) * b := by linarith
  have heq : 1 - g / (π / 2) - (3 / 5) * (b / (π / 2)) =
      (π / 2 - g - (3 / 5) * b) / (π / 2) := by
    field_simp [hL.ne']
  rw [heq]
  exact div_pos hsum hL

/-- E 组主定理：有效扇形乘积严格为正。 -/
theorem effective_sector_pos {X b α g h y v : ℝ}
    (ht : Touching b α g h y v)
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hb_hi : b ≤ π / 2 + X) :
    0 < (1 + g / (π / 2) + (3 / 20) * (b / (π / 2))) *
      (1 - g / (π / 2) - (3 / 5) * (b / (π / 2))) :=
  mul_pos (effective_sector_left ht) (effective_sector_right ht hX0 hX1 hdot hb_hi)

/-- 对称结论：`h` 扇形左因子严格为正。 -/
theorem effective_sector_left_h {b α g h y v : ℝ}
    (ht : Touching b α g h y v) :
    0 < 1 + h / (π / 2) + (3 / 20) * (b / (π / 2)) := by
  have hL : 0 < π / 2 := Real.pi_div_two_pos
  have hh_lo : -(π / 2) < h := ht.right.2.2.1
  have hb_pos : 0 < b := ht.left.1
  have hsum : 0 < π / 2 + h + (3 / 20) * b := by linarith
  have heq : 1 + h / (π / 2) + (3 / 20) * (b / (π / 2)) =
      (π / 2 + h + (3 / 20) * b) / (π / 2) := by
    field_simp [hL.ne']
  rw [heq]
  exact div_pos hsum hL

/-- 对称结论：`h` 扇形右因子严格为正。 -/
theorem effective_sector_right_h {X b α g h y v : ℝ}
    (ht : Touching b α g h y v)
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hb_hi : b ≤ π / 2 + X) :
    0 < 1 - h / (π / 2) - (3 / 5) * (b / (π / 2)) := by
  have hL : 0 < π / 2 := Real.pi_div_two_pos
  have hdiff := touching_b_sub_alpha_gt ht hX0 hX1 hdot hb_hi
  have hg_lo : -(π / 2) < g := ht.left.2.2.1
  have hang : h = -g - (b - α) := ht.angle
  have hsum : 0 < π / 2 - h - (3 / 5) * b := by linarith
  have heq : 1 - h / (π / 2) - (3 / 5) * (b / (π / 2)) =
      (π / 2 - h - (3 / 5) * b) / (π / 2) := by
    field_simp [hL.ne']
  rw [heq]
  exact div_pos hsum hL

/-- 对称结论：`h` 有效扇形乘积严格为正。 -/
theorem effective_sector_pos_h {X b α g h y v : ℝ}
    (ht : Touching b α g h y v)
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hb_hi : b ≤ π / 2 + X) :
    0 < (1 + h / (π / 2) + (3 / 20) * (b / (π / 2))) *
      (1 - h / (π / 2) - (3 / 5) * (b / (π / 2))) :=
  mul_pos (effective_sector_left_h ht) (effective_sector_right_h ht hX0 hX1 hdot hb_hi)

/-! ## 5. 公理审计 -/

#print axioms cos_ge_one_sub_sq_div_two
#print axioms sin_ge_sub_cube_div_six
#print axioms sin_ge_mul_31_div_100
#print axioms sin_ge_mul_85_div_100
#print axioms sin_ge_mul_81_div_100
#print axioms touching_identities
#print axioms touching_alpha_mem
#print axioms b_le_147052_mul_L
#print axioms b_le_231_div_100
#print axioms alpha_le_84_div_100
#print axioms touching_b_sub_alpha_ge_tight
#print axioms touching_b_sub_alpha_gt
#print axioms touching_alpha_lt_two_fifths_b
#print axioms effective_sector_left
#print axioms effective_sector_right
#print axioms effective_sector_pos
#print axioms effective_sector_left_h
#print axioms effective_sector_right_h
#print axioms effective_sector_pos_h

end
end DT.Lean24E
