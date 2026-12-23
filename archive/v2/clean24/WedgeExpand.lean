import Wedge
open scoped RealInnerProductSpace
namespace DT
noncomputable section

/-- 2D determinant of two vectors in P. -/
def det2 (x y : P) : ℝ :=
  x 0 * y 1 - x 1 * y 0

/-- Cauchy-Schwarz / Lagrange bound: |det2 x y| ≤ ‖x‖ * ‖y‖. -/
theorem abs_det2_le_mul_norm (x y : P) : |det2 x y| ≤ ‖x‖ * ‖y‖ := by
  have hsq : (det2 x y) ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 := by
    rw [mul_pow, norm2, norm2]
    unfold det2
    nlinarith [sq_nonneg (x 0 * y 0 + x 1 * y 1)]
  have hnn : 0 ≤ ‖x‖ * ‖y‖ := mul_nonneg (norm_nonneg x) (norm_nonneg y)
  have habs : |det2 x y| ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 := by simpa [sq_abs] using hsq
  exact (sq_le_sq₀ (abs_nonneg _) hnn).mp habs

/-- Determinant perturbation bound: if ‖u0‖ = 1, ‖w0‖ = 1, ‖u - u0‖ ≤ 0.0005, ‖w - w0‖ ≤ 0.0005,
    then |det2 u w - det2 u0 w0| ≤ 0.001001. -/
theorem det2_perturb_le {u u0 w w0 : P}
    (hu0 : ‖u0‖ = 1) (hw0 : ‖w0‖ = 1)
    (hu : ‖u - u0‖ ≤ 0.0005) (hw : ‖w - w0‖ ≤ 0.0005) :
    |det2 u w - det2 u0 w0| ≤ 0.001001 := by
  have hdecomp : det2 u w - det2 u0 w0 =
      det2 (u - u0) w0 + det2 u0 (w - w0) + det2 (u - u0) (w - w0) := by
    unfold det2
    simp only [PiLp.sub_apply]
    ring
  have h1 : |det2 (u - u0) w0| ≤ 0.0005 := by
    calc |det2 (u - u0) w0| ≤ ‖u - u0‖ * ‖w0‖ := abs_det2_le_mul_norm _ _
      _ = ‖u - u0‖ := by rw [hw0, mul_one]
      _ ≤ 0.0005 := hu
  have h2 : |det2 u0 (w - w0)| ≤ 0.0005 := by
    calc |det2 u0 (w - w0)| ≤ ‖u0‖ * ‖w - w0‖ := abs_det2_le_mul_norm _ _
      _ = ‖w - w0‖ := by rw [hu0, one_mul]
      _ ≤ 0.0005 := hw
  have h3 : |det2 (u - u0) (w - w0)| ≤ 0.0005 * 0.0005 := by
    calc |det2 (u - u0) (w - w0)| ≤ ‖u - u0‖ * ‖w - w0‖ := abs_det2_le_mul_norm _ _
      _ ≤ 0.0005 * 0.0005 := mul_le_mul hu hw (norm_nonneg _) (by norm_num)
  rw [hdecomp]
  have htri1 := abs_add_le (det2 (u - u0) w0 + det2 u0 (w - w0)) (det2 (u - u0) (w - w0))
  have htri2 := abs_add_le (det2 (u - u0) w0) (det2 u0 (w - w0))
  linarith

/-- One-sided determinant perturbation against a unit guard ray v (‖v‖ = 1). -/
theorem det2_perturb_left {u u0 v : P} (hv : ‖v‖ = 1) (hu : ‖u - u0‖ ≤ 0.0005) :
    |det2 u v - det2 u0 v| ≤ 0.0005 := by
  have hdecomp : det2 u v - det2 u0 v = det2 (u - u0) v := by
    unfold det2; simp only [PiLp.sub_apply]; ring
  rw [hdecomp]
  calc |det2 (u - u0) v| ≤ ‖u - u0‖ * ‖v‖ := abs_det2_le_mul_norm _ _
    _ = ‖u - u0‖ := by rw [hv, mul_one]
    _ ≤ 0.0005 := hu

theorem det2_perturb_right {v w w0 : P} (hv : ‖v‖ = 1) (hw : ‖w - w0‖ ≤ 0.0005) :
    |det2 v w - det2 v w0| ≤ 0.0005 := by
  have hdecomp : det2 v w - det2 v w0 = det2 v (w - w0) := by
    unfold det2; simp only [PiLp.sub_apply]; ring
  rw [hdecomp]
  calc |det2 v (w - w0)| ≤ ‖v‖ * ‖w - w0‖ := abs_det2_le_mul_norm _ _
    _ = ‖w - w0‖ := by rw [hv, one_mul]
    _ ≤ 0.0005 := hw

/-- Bilinear scaling of `turn` from normalized displacements. -/
theorem turn_smul_add (o u w : P) (s t : ℝ) :
    turn o (o + s • u) (o + t • w) = s * t * det2 u w := by
  unfold turn det2
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Complete expansion feeding `Wedge.wedge` and `Wedge.pick_guard` from
    normalized displacements (u, w) close to initial unit tangents (u0, w0)
    and a unit guard ray v. -/
theorem wedge_expand {K : Set P} {o u u0 w w0 v : P} {s t w0_rad : ℝ}
    (ho : o ∈ K)
    (hray : ∀ i : ℕ, o + (w0_rad * (1 / 1.18 : ℝ) ^ i) • v ∈ K)
    (hs : 0 < s) (ht : 0 < t)
    (hfirst : 0.55 * max s t ≤ w0_rad)
    (hu0 : ‖u0‖ = 1) (hw0 : ‖w0‖ = 1) (hv : ‖v‖ = 1)
    (hu : ‖u - u0‖ ≤ 0.0005) (hw : ‖w - w0‖ ≤ 0.0005)
    (hnorm_u : 0.999 ≤ ‖u‖ ^ 2) (hnorm_w : 0.999 ≤ ‖w‖ ^ 2)
    (hdet_lo : 0.002 < det2 u0 w0) (hdet_hi : det2 u0 w0 < 0.748)
    (huv : 0.782 < det2 u0 v) (hvw : 0.782 < det2 v w0) :
    Four K (o + s • u) (o + t • w) := by
  have hm : 0 < max s t := lt_of_lt_of_le hs (le_max_left s t)
  obtain ⟨i, hr_lo, hr_hi⟩ := pick_guard hm hfirst
  set r := w0_rad * (1 / 1.18 : ℝ) ^ i
  have hr_pos : 0 < r := by
    have : 0 < 0.55 * max s t := by positivity
    linarith
  have hpert := det2_perturb_le hu0 hw0 hu hw
  have hpert_u := det2_perturb_left hv hu
  have hpert_w := det2_perturb_right hv hw
  have hduw_pos : 0 < det2 u w := by linarith [(abs_le.mp hpert).1]
  have hduw_hi : det2 u w ≤ 0.75 := by linarith [(abs_le.mp hpert).2]
  have hduv_lo : 0.78 ≤ det2 u v := by linarith [(abs_le.mp hpert_u).1]
  have hdvw_lo : 0.78 ≤ det2 v w := by linarith [(abs_le.mp hpert_w).1]
  refine wedge ho (hray i) hs ht hr_lo hr_hi ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [turn_smul_add]
    exact mul_pos (mul_pos hs ht) hduw_pos
  · rw [turn_smul_add]
    have := mul_le_mul_of_nonneg_left hduw_hi (mul_pos hs ht).le
    linarith
  · rw [turn_smul_add]
    have hmul := mul_le_mul_of_nonneg_left hduv_lo (mul_pos hs hr_pos).le
    have hreq : s * (w0_rad * (1 / 1.18 : ℝ) ^ i) * det2 u v = s * r * det2 u v := rfl
    linarith
  · rw [turn_smul_add]
    have hmul := mul_le_mul_of_nonneg_left hdvw_lo (mul_pos hr_pos ht).le
    have hreq : (w0_rad * (1 / 1.18 : ℝ) ^ i) * t * det2 v w = r * t * det2 v w := rfl
    linarith
  · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have := mul_le_mul_of_nonneg_left hnorm_u (sq_nonneg s)
    linarith
  · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have := mul_le_mul_of_nonneg_left hnorm_w (sq_nonneg t)
    linarith
  · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hv, one_pow, mul_one]

#print axioms abs_det2_le_mul_norm
#print axioms det2_perturb_le
#print axioms det2_perturb_left
#print axioms det2_perturb_right
#print axioms turn_smul_add
#print axioms wedge_expand
end
end DT
