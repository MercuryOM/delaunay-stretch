import Final19
import Lean19J
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
namespace DT.Path19
noncomputable section

lemma cj_mono {u U : ℝ} (le : u ≤ U) (c : CJ u) : CJ U := by
  intro t m g h y a
  have ct : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [m.1, pi_pos], m.2⟩
  have s := sin_nonneg_of_nonneg_of_le_pi m.1 (by linarith [m.2, pi_pos])
  have b : 0 ≤ 1 - cos t * y := by
    linarith [mul_le_mul_of_nonneg_left a.2 ct, cos_le_one t]
  specialize c t m g h y a
  simp only [outerCJ, outerB] at c ⊢
  linear_combination c + mul_nonneg (mul_nonneg s b) (sub_nonneg.mpr le)

lemma switch_slope {b α g h y v : ℝ} (t : Touching b α g h y v) :
    0 < cos α * cos h - cos b * cos g + sin b * y * sin g - sin α * v * sin h := by
  have d := sin_pos_of_pos_of_lt_pi (sub_pos.mpr t.lt) (by linarith [t.left.2.1,t.right.1])
  have p := mul_pos (touching_eq7_pos t).1 d
  have e : sin (b-α) = -(sin g * cos h + cos g * sin h) := by
    rw [show b-α = -(g+h) by linarith [t.angle], sin_neg, sin_add]
  rw [e] at p
  apply pos_of_mul_pos_left _ (mul_pos t.cos_left_pos t.cos_right_pos).le
  rw [switch_cos_diff_identity t.angle]
  linear_combination p - (cos g * sin h) * touching_eq7 t

lemma base_mono {u U X : ℝ} (le : u ≤ U) (bs : BaseSwitch u X) : BaseSwitch U X := by
  intro b α g h y v t k r
  have h₁ := bs b α g h y v t k r
  have h₂ := mul_nonneg (sub_nonneg.mpr le) (switch_slope t).le
  unfold F_K B_prof at h₁ ⊢
  linear_combination h₁ + h₂

open DT.Lean19J
theorem upper_from_certificates {U X : ℝ} {x : ℝ → ℝ}
    (wide : U ∈ Icc UWideLo UWideHi) (hx : 0<X) (hx' : X<1)
    (eq : cos X=X) (traj : Trajectory U x) (i : profile U x (-X) = U*sin X-1)
    (gap : ∀ z ∈ ZDom, 1+U*sin z+4/1000 ≤ profile U x z)
    (cap : ∀ z ∈ ZOutDom, profile U x z ≤ 3)
    (tr : CyclicTree) (test : checkTreeCyclic 0 initCoef tr = true) (cj : CJ UOut)
    (seam : Seam U (profile U x)) (edges : Edges U (profile U x))
    (far : Far U (profile U x)) (central : CentralTest U X x)
    (mix : MixCheck U (profile U x)) (base : BaseSwitch UOut X) :
    DT.Universal U := by
  have le : UOut ≤ U := le_trans (by norm_num [UOut,UWideLo]) wide.1
  exact finite_upper wide hx hx' eq traj i gap cap (derivativeBox_of_certTreeCyclic tr test)
    (cj_mono le cj) seam edges far central mix (base_mono le base)

#print axioms upper_from_certificates

end
end DT.Path19

