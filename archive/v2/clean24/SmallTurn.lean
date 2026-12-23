import Reduction
open Real Filter Topology
namespace DT.Penalty
noncomputable section
def co (t : ℝ) := (1-t^2)/(1+t^2)
def si (t : ℝ) := 2*t/(1+t^2)

theorem unit_param (t : ℝ) : si t ^ 2 + co t ^ 2 = 1 := by
  unfold si co
  have h : 0 < 1+t^2 := by positivity
  field_simp
  ring

theorem eventual_pair {x y : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    ∀ᶠ t in 𝓝 (0 : ℝ), t ≠ 0 → ∀ dp dm : ℝ, dp^2 = rotSq x y (co t) (si t) →
      dm^2 = rotSq x y (co t) (-si t) → dp + dm < 2 := by
  have c : Continuous co := by unfold co; fun_prop (disch := intro t; positivity)
  have s : Continuous si := by unfold si; fun_prop (disch := intro t; positivity)
  have small : ∀ᶠ t in 𝓝 (0 : ℝ), y^2*(1-co t) < 2*x*(1-x) :=
    (show Continuous (fun t => y^2*(1-co t)) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simp [co]; exact mul_pos (by positivity) (sub_pos.mpr hx1)))
  have pos : ∀ᶠ t in 𝓝 (0 : ℝ), |y*si t| < 1 :=
    (show Continuous (fun t => |y*si t|) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simp [si]))
  filter_upwards [small,pos] with t sm po
  intro ne dp dm hp hm
  have hc : co t < 1 := (div_lt_one (by positivity : 0 < 1+t^2)).mpr (by nlinarith [sq_pos_of_ne_zero ne])
  obtain ⟨l,r⟩ := abs_lt.mp po
  have a := rot_lt (unit_param t) hc sm (by linarith) hp
  have b := rot_lt (by rw [neg_sq];exact unit_param t) hc sm (by linarith) hm
  linarith

theorem eventual_single {x y : ℝ} (hy : 0 < y) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → ∀ d : ℝ, d^2 = rotSq x y (co t) (-si t) → d < 1 := by
  let a := y^2-x*(1-x)
  have small : ∀ᶠ t in 𝓝 (0 : ℝ), a*t < y :=
    (show Continuous (fun t : ℝ => a*t) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hy))
  filter_upwards [small] with t h
  intro ht d hd
  have b : a*(1-co t) < y*si t := by
    unfold co si
    have h1 : 0 < 1+t^2 := by positivity
    field_simp
    nlinarith [mul_lt_mul_of_pos_right h ht]
  by_contra! ge
  exact contact_impossible (unit_param t) b hd (le_refl (0:ℝ))
    (p:=1) (a:=0) (by norm_num) le_rfl le_rfl (by simpa using ge)

#print axioms eventual_pair
#print axioms eventual_single
end
end DT.Penalty
