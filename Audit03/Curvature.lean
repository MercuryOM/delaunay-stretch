import Mathlib.Tactic
namespace Audit
-- Exact strict Cauchy bound. The last two parameters may be signed.
theorem cross {a b c x y : ℝ} (A : 0 < a) (B : 0 < b) (ny : y ≠ 0)
    (gap : c*(a+b) < a*b) :
    c*(x+y)^2 < a*x^2 + b*y^2 := by
  have E : 0 < a*x^2+b*y^2 := by positivity
  have L := mul_lt_mul_of_pos_right gap E
  by_cases sign : c ≤ 0
  · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg sign (sq_nonneg _)) E
  have id : (a+b)*(a*x^2+b*y^2) - a*b*(x+y)^2 = (a*x-b*y)^2 := by ring
  have h := mul_nonneg (le_of_not_ge sign) (sq_nonneg (a*x-b*y))
  apply lt_of_mul_lt_mul_left _ (mul_pos A B).le
  rw [← id] at h
  linarith

theorem sidePos {X W K p f : ℝ} (hx : 0 < X) (hw : 0 < W)
    (hk : 0 < K) (hp : 0 < p) (ineq : W*f/X+f/K < 1) (t : ℝ) :
    W*f*t^2 < X*(t-p)^2 + W*K*p^2 := by
  have gap : W*f*(X+W*K) < X*(W*K) := by
    field_simp at ineq
    nlinarith [mul_lt_mul_of_pos_left ineq hw]
  have := cross hx (mul_pos hw hk) hp.ne' gap (x := t-p)
  rwa [sub_add_cancel] at this

theorem sideNeg {X W K p d : ℝ} (hd : d < 0) (hw : 0 < W)
    (hk : 0 < K) (hp : 0 < p) (ineq : (-X)*(1/(W*K)+1/(-d)) < 1) (t : ℝ) :
    (-X)*(t-p)^2 < (-d)*t^2 + W*K*p^2 := by
  have gap : (-X)*(-d+W*K) < (-d)*(W*K) := by
    have h := neg_pos.mpr hd
    have j := mul_pos hw hk
    rw [one_div,one_div,inv_add_inv j.ne' h.ne'] at ineq
    rw [← mul_div_assoc,div_lt_iff₀ (mul_pos j h)] at ineq
    linarith
  have := cross (neg_pos.mpr hd) (mul_pos hw hk) (neg_ne_zero.mpr hp.ne') gap (x := t)
  rw [neg_sq,← sub_eq_add_neg] at this
  exact this

theorem curvature {X Y d D p q A B : ℝ} (pos : 0 < D) (eq : X+Y = D+d)
    (all : ∀ t : ℝ, d*t^2 < X*(t-p)^2+A*p^2+Y*(t-q)^2+B*q^2) :
    (X*p+Y*q)^2/D - ((X+A)*p^2+(Y+B)*q^2) < 0 := by
  have h := all ((X*p+Y*q)/D)
  rw [show d = X+Y-D by linarith] at h
  field_simp at h ⊢
  nlinarith
theorem both {X Y d D p q W V K L f g : ℝ}
    (pos : 0 < D) (eq : X+Y = D+d) (bal : d = W*f+V*g)
    (hw : 0 < W) (hv : 0 < V) (hk : 0 < K) (hl : 0 < L) (hp : 0 < p) (hq : 0 < q)
    (signs : (X < 0 → 0 ≤ Y ∧ d < 0 ∧ (-X)*(1/(W*K)+1/(-d)) < 1) ∧
             (Y < 0 → 0 ≤ X ∧ d < 0 ∧ (-Y)*(1/(V*L)+1/(-d)) < 1))
    (plus : 0 < d → 0 ≤ X → 0 ≤ Y →
       (0 < f → 0 < X ∧ W*f/X+f/K < 1) ∧ (0 < g → 0 < Y ∧ V*g/Y+g/L < 1)) :
    (X*p+Y*q)^2/D - ((X+W*K)*p^2+(Y+V*L)*q^2) < 0 := by
  apply curvature pos eq
  intro t
  have a : 0 < W*K*p^2 := by positivity
  have b : 0 < V*L*q^2 := by positivity
  rcases lt_or_ge X 0 with nx|xx
  · obtain ⟨yy,nd,ineq⟩ := signs.1 nx
    linarith [sideNeg nd hw hk hp ineq t, mul_nonneg yy (sq_nonneg (t-q))]
  rcases lt_or_ge Y 0 with ny|yy
  · obtain ⟨_,nd,ineq⟩ := signs.2 ny
    linarith [sideNeg nd hv hl hq ineq t, mul_nonneg xx (sq_nonneg (t-p))]
  have u := mul_nonneg xx (sq_nonneg (t-p))
  have v := mul_nonneg yy (sq_nonneg (t-q))
  rcases le_or_gt d 0 with nd|pd
  · linarith [mul_nonpos_of_nonpos_of_nonneg nd (sq_nonneg t)]
  obtain ⟨left,right⟩ := plus pd xx yy
  have bound (x w k s r : ℝ) (w0 : 0 < w) (k0 : 0 < k) (r0 : 0 < r)
      (non : 0 ≤ x*(t-r)^2) (test : 0 < s → 0 < x ∧ w*s/x+s/k < 1) :
      w*s*t^2 < x*(t-r)^2+w*k*r^2 := by
    rcases le_or_gt s 0 with ns|ps
    · have H : 0 < w*k*r^2 := by positivity
      linarith [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos w0.le ns) (sq_nonneg t)]
    exact sidePos (test ps).1 w0 k0 r0 (test ps).2 t
  rw [bal,add_mul]
  linarith [bound X W K f p hw hk hp u left, bound Y V L g q hv hl hq v right]
#print axioms both
#print axioms sidePos
#print axioms sideNeg
#print axioms curvature
end Audit
