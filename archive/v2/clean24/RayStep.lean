import Guards
open scoped RealInnerProductSpace
namespace DT
noncomputable section

/-- Stepwise label bound along a geometric ray with decay factor 1.18:
    from r(i+1) = r(i) / 1.18, r(i) ≥ 0, and |1.18 * σ_i - σ_(i+1)| ≤ 0.18,
    the labels h_i = h0 + r_i * σ_i satisfy the step hypothesis of `ray_labels`. -/
theorem ray_step_bound {r σ : ℕ → ℝ} {h0 : ℝ}
    (rnonneg : ∀ i, 0 ≤ r i)
    (rdecay : ∀ i, r (i + 1) = r i / (1.18 : ℝ))
    (sstep : ∀ i, |(1.18 : ℝ) * σ i - σ (i + 1)| ≤ (0.18 : ℝ)) :
    ∀ i, |(h0 + r i * σ i) - (h0 + r (i + 1) * σ (i + 1))| ≤ r i - r (i + 1) := by
  intro i
  have h118 : (0 : ℝ) < (1.18 : ℝ) := by norm_num
  have hri : 0 ≤ r i := rnonneg i
  have hrnext : 0 ≤ r (i + 1) := rnonneg (i + 1)
  have hdiff_eq : (h0 + r i * σ i) - (h0 + r (i + 1) * σ (i + 1)) =
      r (i + 1) * ((1.18 : ℝ) * σ i - σ (i + 1)) := by
    rw [rdecay i]
    ring
  have hr_diff : r i - r (i + 1) = r (i + 1) * (0.18 : ℝ) := by
    rw [rdecay i]
    ring
  rw [hdiff_eq, hr_diff, abs_mul, abs_of_nonneg hrnext]
  exact mul_le_mul_of_nonneg_left (sstep i) hrnext

/-- Full-ray label bound for arbitrary indices i, j along a unit direction u:
    |h_i - h_j| ≤ dist (q + r_i • u) (q + r_j • u). -/
theorem ray_full_labels {q u : P} {r σ : ℕ → ℝ} {h0 : ℝ}
    (hu : ‖u‖ = 1)
    (rnonneg : ∀ i, 0 ≤ r i)
    (rdecay : ∀ i, r (i + 1) = r i / (1.18 : ℝ))
    (sstep : ∀ i, |(1.18 : ℝ) * σ i - σ (i + 1)| ≤ (0.18 : ℝ))
    (i j : ℕ) :
    |(h0 + r i * σ i) - (h0 + r j * σ j)| ≤ dist (q + r i • u) (q + r j • u) := by
  have hstep := ray_step_bound (h0 := h0) rnonneg rdecay sstep
  have hdist : ∀ a b : ℕ, dist (q + r a • u) (q + r b • u) = |r a - r b| := by
    intro a b
    rw [dist_eq_norm, show (q + r a • u) - (q + r b • u) = (r a - r b) • u by module,
      norm_smul, Real.norm_eq_abs, hu, mul_one]
  have hanti : Antitone r := by
    refine antitone_nat_of_succ_le ?_
    intro n
    rw [rdecay n]
    exact div_le_self (rnonneg n) (by norm_num)
  rw [hdist i j]
  rcases le_total i j with hij | hji
  · have hle : r j ≤ r i := hanti hij
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact ray_labels hstep hij
  · have hle : r i ≤ r j := hanti hji
    rw [abs_sub_comm (h0 + r i * σ i), abs_sub_comm (r i), abs_of_nonneg (sub_nonneg.mpr hle)]
    exact ray_labels hstep hji

/-- Derives the `small` hypothesis of `gate_abs` from radius upper bounds S_max, T_max
    and slope upper bounds |x|, |y| via S_max * |x| + T_max * |y| ≤ ‖q - p‖,
    and directly applies `gate_abs`. -/
theorem gate_abs_from_bounds {p q u w : P} {a b x y s t Smax Tmax : ℝ}
    (base : |b - a| = ‖q - p‖)
    (lo : ⟪q - p, u⟫ ≤ (b - a) * x)
    (hi : (b - a) * y ≤ ⟪q - p, w⟫)
    (nz : 0 < ‖q - p‖)
    (hs0 : 0 ≤ s) (hsmax : s ≤ Smax)
    (ht0 : 0 ≤ t) (htmax : t ≤ Tmax)
    (hb : Smax * |x| + Tmax * |y| ≤ ‖q - p‖) :
    |(b + t * y) - (a + s * x)| ≤ dist (p + s • u) (q + t • w) := by
  have hsmall : |t * y - s * x| ≤ ‖q - p‖ := by
    have h1 : |t * y - s * x| ≤ |t * y| + |s * x| := abs_sub (t * y) (s * x)
    have h2 : |t * y| = t * |y| := by rw [abs_mul, abs_of_nonneg ht0]
    have h3 : |s * x| = s * |x| := by rw [abs_mul, abs_of_nonneg hs0]
    have h4 : t * |y| ≤ Tmax * |y| := mul_le_mul_of_nonneg_right htmax (abs_nonneg y)
    have h5 : s * |x| ≤ Smax * |x| := mul_le_mul_of_nonneg_right hsmax (abs_nonneg x)
    linarith
  exact gate_abs base lo hi nz hs0 ht0 hsmall

#print axioms ray_step_bound
#print axioms ray_full_labels
#print axioms gate_abs_from_bounds
end
end DT
