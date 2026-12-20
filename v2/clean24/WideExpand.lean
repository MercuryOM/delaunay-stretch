import Wide
import WedgeExpand
open scoped RealInnerProductSpace
namespace DT
noncomputable section

/-- Connects the normalized chord cone bounds from R8 Item 1 (cone.py), unit guard ray
    direction `e`, B-ray membership in `K`, and arclength bound `0.22 * max s t ≤ w0_rad`
    directly to `Wide.pick_wide` and `Wide.wide_wedge`, yielding `Four K (o + s • U) (o + t • V)`.
    Reuses `turn_smul_add` and `det2` from R6 `WedgeExpand`. Does NOT assume `Four`. -/
theorem wide_expand {K : Set P} {o U V e : P} {s t w0_rad : ℝ}
    (ho : o ∈ K)
    (hray : ∀ i : ℕ, o + (w0_rad * (1 / 1.18 : ℝ) ^ i) • e ∈ K)
    (hs : 0 < s) (ht : 0 < t)
    (hfirst : 0.22 * max s t ≤ w0_rad)
    (he : ‖e‖ = 1)
    (hdet_pos : 0 < det2 U V)
    (hdet_hi : det2 U V ≤ 0.2)
    (hUe : 0.9 ≤ det2 U e)
    (heV : 0.9 ≤ det2 e V)
    (hU2 : 0.9 ≤ ‖U‖ ^ 2)
    (hV2 : 0.9 ≤ ‖V‖ ^ 2) :
    Four K (o + s • U) (o + t • V) := by
  have hm : 0 < max s t := lt_of_lt_of_le hs (le_max_left s t)
  obtain ⟨i, hr_lo, hr_hi⟩ := pick_wide hm hfirst
  set r := w0_rad * (1 / 1.18 : ℝ) ^ i
  have hr_pos : 0 < r := by
    have : 0 < 0.22 * max s t := by positivity
    linarith
  refine wide_wedge ho (hray i) hs ht hr_lo hr_hi ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [turn_smul_add]
    exact mul_pos (mul_pos hs ht) hdet_pos
  · rw [turn_smul_add]
    have := mul_le_mul_of_nonneg_left hdet_hi (mul_pos hs ht).le
    linarith
  · rw [turn_smul_add]
    have hmul := mul_le_mul_of_nonneg_left hUe (mul_pos hs hr_pos).le
    have hreq : s * (w0_rad * (1 / 1.18 : ℝ) ^ i) * det2 U e = s * r * det2 U e := rfl
    linarith
  · rw [turn_smul_add]
    have hmul := mul_le_mul_of_nonneg_left heV (mul_pos hr_pos ht).le
    have hreq : (w0_rad * (1 / 1.18 : ℝ) ^ i) * t * det2 e V = r * t * det2 e V := rfl
    linarith
  · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have := mul_le_mul_of_nonneg_left hU2 (sq_nonneg s)
    linarith
  · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have := mul_le_mul_of_nonneg_left hV2 (sq_nonneg t)
    linarith
  · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he, one_pow, mul_one]

/-- Specialized wrapper for arbitrary arclength upper bound `M_len` (e.g. `0.18`) when
    `s ≤ M_len`, `t ≤ M_len`, and `0.22 * M_len ≤ w0_rad`. -/
theorem wide_expand_of_len_bound {K : Set P} {o U V e : P} {s t M_len w0_rad : ℝ}
    (ho : o ∈ K)
    (hray : ∀ i : ℕ, o + (w0_rad * (1 / 1.18 : ℝ) ^ i) • e ∈ K)
    (hs : 0 < s) (ht : 0 < t)
    (hs_le : s ≤ M_len) (ht_le : t ≤ M_len)
    (hfirst : 0.22 * M_len ≤ w0_rad)
    (he : ‖e‖ = 1)
    (hdet_pos : 0 < det2 U V)
    (hdet_hi : det2 U V ≤ 0.2)
    (hUe : 0.9 ≤ det2 U e)
    (heV : 0.9 ≤ det2 e V)
    (hU2 : 0.9 ≤ ‖U‖ ^ 2)
    (hV2 : 0.9 ≤ ‖V‖ ^ 2) :
    Four K (o + s • U) (o + t • V) := by
  have hmax : max s t ≤ M_len := max_le hs_le ht_le
  have hfirst' : 0.22 * max s t ≤ w0_rad := by linarith
  exact wide_expand ho hray hs ht hfirst' he hdet_pos hdet_hi hUe heV hU2 hV2

#print axioms wide_expand
#print axioms wide_expand_of_len_bound
end
end DT
