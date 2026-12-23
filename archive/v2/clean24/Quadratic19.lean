import Final19
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
namespace DT.Path19
noncomputable section

lemma mono_aux {f d : ℝ → ℝ} (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (d t) t)
    (nn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ d t) : MonotoneOn f (Icc (0:ℝ) 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
  · exact fun t m => (hd t m).continuousAt.continuousWithinAt
  · exact fun t m => (hd t (interior_subset m)).differentiableAt.differentiableWithinAt
  · intro t m
    rw [(hd t (interior_subset m)).deriv]
    exact nn t (interior_subset m)

lemma taylor_lower {f d e : ℝ → ℝ} {m : ℝ}
    (h : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (d t) t ∧ HasDerivAt d (e t) t ∧ m ≤ e t) :
    f 0 + d 0 + m / 2 ≤ f 1 := by
  have k : MonotoneOn (fun t => d t - m*t) (Icc (0:ℝ) 1) :=
    mono_aux (d:=fun t => e t - m) (fun t u => by
      exact ((h t u).2.1.sub ((hasDerivAt_id' t).const_mul m)).congr_deriv (by ring)) (fun t u => sub_nonneg.mpr (h t u).2.2)
  have v : MonotoneOn (fun t => f t - d 0*t - m / 2*t^2) (Icc (0:ℝ) 1) := by
    apply mono_aux (d:=fun t => d t - d 0 - m*t)
    · intro t u
      exact (((h t u).1.sub ((hasDerivAt_id' t).const_mul (d 0))).sub
        (((hasDerivAt_id' t).pow 2).const_mul (m / 2))).congr_deriv (by ring)
    · intro t u
      have p := k (show (0:ℝ) ∈ Icc (0:ℝ) 1 by simp) u u.1
      dsimp at p
      linarith
  have q := v (show (0:ℝ) ∈ Icc (0:ℝ) 1 by simp) (by simp : (1:ℝ) ∈ Icc 0 1) zero_le_one
  dsimp at q
  linarith

lemma hess_bound {a b c μ : ℝ} (ha : μ < a) (hd : 0 < (a-μ)*(c-μ)-b^2) (p q : ℝ) :
    μ * (p^2 + q^2) ≤ a*p^2 + 2*b*p*q + c*q^2 := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ha)
  linear_combination sq_nonneg ((a-μ)*p+b*q) + mul_nonneg hd.le (sq_nonneg q)

lemma along_mem {l u a b t : ℝ} (ha : l ≤ a ∧ a ≤ u) (hb : l ≤ b ∧ b ≤ u)
    (ht : t ∈ Icc (0:ℝ) 1) : l ≤ a + t*(b-a) ∧ a + t*(b-a) ≤ u := by
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha.1),
      mul_nonneg ht.1 (sub_nonneg.mpr hb.1)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha.2),
      mul_nonneg ht.1 (sub_nonneg.mpr hb.2)]

end
end DT.Path19

