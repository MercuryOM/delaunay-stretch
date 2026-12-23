import Tangent
open scoped RealInnerProductSpace
namespace DT
noncomputable section
-- Axis coordinates supplied by the construction.
def Wall (K : Set P) (l u : ℝ) :=
  ∃ a ∈ K, ∃ b ∈ K, a 0 = 0 ∧ b 0 = 0 ∧ a 1 = l ∧ b 1 = u

def Outside (p : P) (l u : ℝ) := (l+u)*p 1-l*u ≤ ‖p‖^2
def Beyond (p : P) (l u : ℝ) := (l+u)*p 1-l*u < ‖p‖^2

theorem norm2 (x : P) : ‖x‖^2=x 0*x 0+x 1*x 1 :=
  (real_inner_self_eq_norm_sq x).symm.trans (dot2 x x)

variable {K : Set P} {p q v : P} {s t l u y : ℝ}
theorem wall_le (h : Support K p q s v) (wall : Wall K l u)
    (lt : l < u) (lo : l ≤ y) (hi : y ≤ u) :
    val s v p ≤ s*((l+u)*y-l*u)-2*v 1*y := by
  obtain ⟨a,ha,b,hb,a0,b0,a1,b1⟩ := wall
  have A := h.2.2.2 a ha
  have B := h.2.2.2 b hb
  have ea : val s v a = s*(l*l)-2*v 1*l := by
    simp [val,dot2,norm2,a0,a1];ring
  have eb : val s v b = s*(u*u)-2*v 1*u := by
    simp [val,dot2,norm2,b0,b1];ring
  rw [ea] at A
  rw [eb] at B
  apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
  linarith [mul_le_mul_of_nonneg_left A (sub_nonneg.mpr hi),
    mul_le_mul_of_nonneg_left B (sub_nonneg.mpr lo)]

theorem at_axis (h : Support K p q s v) (zero : (1-t)*p 0+t*q 0=0)
    (height : (1-t)*p 1+t*q 1=y) :
    val s v p=s*((1-t)*‖p‖^2+t*‖q‖^2)-2*v 1*y := by
  have H := h.2.2.1
  simp only [val,dot2] at H ⊢
  linarith [congrArg (fun z : ℝ => t*z) H,congrArg (fun z : ℝ => v 0*z) zero,
    congrArg (fun z : ℝ => v 1*z) height]

theorem inner_axis (h : Support K p q s v) (wall : Wall K l u)
    (lo : l < y) (hi : y < u) (px : p 0 ≠ 0)
    (zero : (1-t)*p 0+t*q 0=0) (height : (1-t)*p 1+t*q 1=y) : 0 < s := by
  rcases h.1.eq_or_lt with hs|hs
  · subst s
    have eq := at_axis h zero height
    have A := wall_le h wall (lo.trans hi) le_rfl (lo.trans hi).le
    have B := wall_le h wall (lo.trans hi) (lo.trans hi).le le_rfl
    have vy : v 1 = 0 := by
      rcases lt_trichotomy (v 1) 0 with neg|e|pos
      · linarith [mul_neg_of_neg_of_pos neg (sub_pos.mpr lo)]
      · exact e
      · linarith [mul_pos pos (sub_pos.mpr hi)]
    have vx : v 0 = 0 := by
      simp only [val,dot2,vy] at eq
      exact (mul_eq_zero.mp (show v 0*p 0=0 by linarith)).resolve_right px
    have zv : v = 0 := by
      apply PiLp.ext;intro i;fin_cases i
      · exact vx
      · exact vy
    have := h.2.1
    simp [zv] at this
  · exact hs

theorem wall_stop (h : Support K p q s v) (pos : 0 < s)
    (wall : Wall K l u) (lt : l < u) (lo : l ≤ y) (hi : y ≤ u)
    (ta : 0 < t) (tb : t < 1) (zero : (1-t)*p 0+t*q 0=0)
    (height : (1-t)*p 1+t*q 1=y)
    (a : Outside p l u) (b : Outside q l u)
    (gap : Beyond p l u ∨ Beyond q l u) : False := by
  have small := wall_le h wall lt lo hi
  rw [at_axis h zero height] at small
  have large : (l+u)*y-l*u < (1-t)*‖p‖^2+t*‖q‖^2 := by
    rw [← height]
    unfold Beyond at gap
    unfold Outside at a b
    rcases gap with g|g
    · linarith [mul_lt_mul_of_pos_left g (sub_pos.mpr tb), mul_le_mul_of_nonneg_left b ta.le]
    · linarith [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr tb.le),mul_lt_mul_of_pos_left g ta]
  linarith [mul_lt_mul_of_pos_left large pos]
#print axioms inner_axis
#print axioms wall_stop
end
end DT
