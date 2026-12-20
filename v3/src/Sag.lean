import Normal
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open Set
namespace DT
noncomputable section
variable {d : ℝ}

theorem growth {f : ℝ → ℝ} (hd : 0 < d)
    (h : ∀ t ∈ Icc 0 d, ∃ v, HasDerivAt f v t ∧ (0 < t → t < d → 0 < v)) :
    f 0 < f d := by
  have c : ContinuousOn f (Icc 0 d) := fun x hx =>
    (h x hx).choose_spec.1.continuousAt.continuousWithinAt
  have inc := strictMonoOn_of_deriv_pos (convex_Icc (0:ℝ) d) c (by
    rw [interior_Icc]
    intro x hx
    obtain ⟨v,a,b⟩ := h x (Ioo_subset_Icc_self hx)
    rw [a.deriv];exact b hx.1 hx.2)
  exact inc (left_mem_Icc.mpr hd.le) (right_mem_Icc.mpr hd.le) hd

-- Parameter t is positive arclength from the contact, in either direction.
theorem sag {y u : ℝ → ℝ} {C : ℝ} (hd : 0 < d)
    (start : y 0 = 0) (flat : u 0 = 0)
    (dy : ∀ t ∈ Icc 0 d, HasDerivAt y (u t) t)
    (du : ∀ t ∈ Icc 0 d, ∃ v, HasDerivAt u v t ∧ v < 2*C) :
    y d < C*d^2 := by
  have h (t : ℝ) (ht : t ∈ Icc 0 d) (pos : 0 < t) : u t < 2*C*t := by
    have g := growth (f:=fun z => 2*C*z-u z) pos (by
      intro z hz
      obtain ⟨v,a,b⟩ := du z ⟨hz.1,hz.2.trans ht.2⟩
      exact ⟨_,((hasDerivAt_id' z).const_mul (2*C)).sub a,fun _ _ => by linarith⟩)
    simp only [flat,mul_zero] at g;linarith
  have g := growth (f:=fun z => C*z^2-y z) hd (by
    intro z hz
    exact ⟨_,(((hasDerivAt_id' z).pow 2).const_mul C).sub (dy z hz),
      fun pos _ => by norm_num;linarith [h z hz pos]⟩)
  simp only [start,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero] at g
  linarith

theorem length_proj {x : ℝ → ℝ} (hd : 0 < d) (start : x 0 = 0)
    (dx : ∀ t ∈ Icc 0 d, ∃ v, HasDerivAt x v t ∧ 0.8 < v) :
    0.8*d < x d := by
  have g := growth (f:=fun z => x z-0.8*z) hd (by
    intro z hz
    obtain ⟨v,a,b⟩ := dx z hz
    exact ⟨_,a.sub ((hasDerivAt_id' z).const_mul 0.8),fun _ _ => by linarith⟩)
  simp [start] at g
  linarith
#print axioms sag
end
end DT
