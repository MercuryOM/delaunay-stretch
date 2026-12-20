import WindowClosed
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
namespace DT.Path19
noncomputable section

variable {U b α z w : ℝ} {K0 : ℝ → ℝ}
def Far (U : ℝ) (K0 : ℝ → ℝ) : Prop :=
  ∀ b α z w : ℝ, 2/100 ≤ b → b ≤ π/2 → 0 < α → α < b →
    α + sin α = b - sin b → z+w = -(b-α) → z ∈ ZDom → w ∈ ZOutDom →
    F_0 U K0 b z + (38/10)*sin b * max 0 (-763/1000-z) ≥ F_0 U K0 α w

theorem near_zero (hub : U ≤ 16/10) (hu : 0 ≤ U)
    (bl : 0<b) (bs : b ≤ 2/100) (la : 0<α) (ab : α < b)
    (root : α+sin α=b-sin b) (ang : z+w = -(b-α))
    (margin : 1+U*sin z+4/1000 ≤ K0 z) (cap : K0 w ≤ 3) :
    F_0 U K0 b z + (38/10)*sin b * max 0 (-763/1000-z) ≥ F_0 U K0 α w := by
  have id := switch_cos_diff_identity (show w= -z-(b-α) by linarith)
  have ap := sin_pos_of_pos_of_lt_pi la (by linarith [pi_gt_three])
  have bp := sin_pos_of_pos_of_lt_pi bl (by linarith [pi_gt_three])
  have small : b^3 ≤ (4/10000)*b := by
    have s : b^2 ≤ 4/10000 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right s bl.le]
  have lhs := mul_le_mul_of_nonneg_left margin bp.le
  have rhs := mul_le_mul_of_nonneg_left cap ap.le
  have extra := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hu (sin_le_one w)) ap.le
  have gap : F_0 U K0 b z - F_0 U K0 α w =
      sin b*(K0 z-1-U*sin z) - sin α*(K0 w+1+U*sin w) := by
    unfold F_0
    linear_combination U*id + root
  have pos : 0 ≤ (38/10)*sin b * max 0 (-763/1000-z) := by positivity
  linarith [sin_gt_sub_cube bl,mul_le_mul_of_nonneg_left hub ap.le]

theorem prop_two (hu : 0 ≤ U) (hub : U ≤ 16/10)
    (gap : ∀ z ∈ ZDom, 1+U*sin z+4/1000 ≤ K0 z)
    (cap : ∀ z ∈ ZOutDom, K0 z ≤ 3) (far : Far U K0) : Prop2 U K0 := by
  intro b α z w bl bh la ab root ang g h
  rcases le_total b (2/100) with sm|lg
  · exact near_zero hub hu bl sm la ab root ang (gap z g) (cap w h)
  exact far _ _ _ _ lg bh la ab root ang g h
#print axioms prop_two

end
end DT.Path19

