import Corner
open scoped RealInnerProductSpace
namespace DT
noncomputable section

/-- General expansion of `Corner.Row` for p = o + L • P0 and z = o + (L * r) • v
    with unit vector v (‖v‖ = 1). Does not assume `Row` as a hypothesis. -/
theorem row_of_ray {o n P0 v : P} {L r : ℝ} (hv : ‖v‖ = 1) :
    Row (o + L • P0) n (o + (L * r) • v) ⟪n, v⟫ ⟪n, P0⟫ (‖P0‖ ^ 2) ⟪P0, v⟫ r L := by
  have hsub : (o + (L * r) • v) - (o + L • P0) = L • (r • v - P0) := by
    rw [smul_sub, ← mul_smul]
    module
  constructor
  · rw [hsub, real_inner_smul_right, inner_sub_right, real_inner_smul_right]
    unfold numR
    ring
  · rw [hsub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hsq : ‖r • v - P0‖ ^ 2 = ‖P0‖ ^ 2 - 2 * r * ⟪P0, v⟫ + r ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hv, one_pow, mul_one,
        real_inner_smul_left, real_inner_comm]
      ring
    rw [hsq]
    unfold denR
    ring

/-- The three `Corner.Row` instances (r = 0, r, 1.18 * r) directly feed `far_bracket`
    without taking `Row` as a hypothesis. -/
theorem row_expand_far_bracket {K : Set P} {o n P0 v : P} {L r : ℝ}
    (hv : ‖v‖ = 1)
    (reg : NormalAt K (o + L • P0) n)
    (ho : o ∈ K)
    (hw : o + (L * (1.18 * r)) • v ∈ K)
    (length : 0 < L)
    (ha : 0.7 ≤ ⟪n, v⟫)
    (hb : |⟪n, P0⟫| ≤ 0.0005)
    (hc : 0.999 ≤ ‖P0‖ ^ 2)
    (hd : |⟪P0, v⟫| ≤ 1)
    (pos : 0 < r)
    (small : r ≤ 10 / 11) :
    Bracket K (o + L • P0) (o + (L * r) • v) := by
  have hbase : Row (o + L • P0) n o ⟪n, v⟫ ⟪n, P0⟫ (‖P0‖ ^ 2) ⟪P0, v⟫ 0 L := by
    have h0 := row_of_ray (o := o) (n := n) (P0 := P0) (v := v) (L := L) (r := 0) hv
    simpa using h0
  have hguard : Row (o + L • P0) n (o + (L * r) • v) ⟪n, v⟫ ⟪n, P0⟫ (‖P0‖ ^ 2) ⟪P0, v⟫ r L :=
    row_of_ray (o := o) (n := n) (P0 := P0) (v := v) (L := L) (r := r) hv
  have hnext : Row (o + L • P0) n (o + (L * (1.18 * r)) • v)
      ⟪n, v⟫ ⟪n, P0⟫ (‖P0‖ ^ 2) ⟪P0, v⟫ (1.18 * r) L :=
    row_of_ray (o := o) (n := n) (P0 := P0) (v := v) (L := L) (r := 1.18 * r) hv
  exact far_bracket reg ho hw length hbase hguard hnext ha hb hc hd pos small

#print axioms row_of_ray
#print axioms row_expand_far_bracket
end
end DT
