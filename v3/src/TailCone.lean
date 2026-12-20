import Verify
namespace DT
noncomputable section
-- Divide lengths by the positive arclength to the shared endpoint.
def numR (a b r : ℝ) := r*a-b
def denR (c d r : ℝ) := c-2*r*d+r^2

theorem far_ray {a b c d r : ℝ} (ha : 0.7 ≤ a)
    (hb : |b| ≤ 0.0005) (hc : 0.999 ≤ c) (hd : |d| ≤ 1)
    (pos : 0 < r) (small : r ≤ 10/11) :
    numR a b 0 * denR c d r < numR a b r * denR c d 0 ∧
    numR a b r * denR c d (1.18*r) < numR a b (1.18*r) * denR c d r := by
  have aux (x : ℝ) (h : |x| ≤ 4) : -0.002 ≤ b*x := by
    have t := mul_le_mul hb h (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at t
    linarith [(abs_le.mp t).1]
  have lim : 0.02 ≤ c-1.18*r^2 := by
    nlinarith [mul_self_le_mul_self pos.le small]
  have H : 0 < a*(c-1.18*r^2)+b*(2.18*r-2*d) := by
    have h := aux (2.18*r-2*d) (abs_le.mpr (by
      obtain ⟨l,u⟩ := abs_le.mp hd;constructor <;> linarith))
    linarith [mul_le_mul ha lim (by norm_num) (by linarith)]
  have J : 0 < a*c+b*(r-2*d) := by
    have h := aux (r-2*d) (abs_le.mpr (by
      obtain ⟨l,u⟩ := abs_le.mp hd;constructor <;> linarith))
    linarith [mul_le_mul ha hc (by norm_num) (by linarith)]
  unfold numR denR
  constructor
  · linarith only [mul_pos pos J]
  · linarith only [mul_pos pos H]

-- Here divide lengths by the distance of the guard to the shared endpoint.
theorem near_ray {z c d u f : ℝ} (lo : 0 ≤ z) (hi : z ≤ 1.1)
    (c0 : 0.999*z^2 ≤ c) (d0 : d ≤ z*(u+0.0005))
    (start : 0.004 ≤ 1-f^2) (stop : 0.004 ≤ 1-f^2-2*1.1*(u-f)) :
    (z-f)^2 < c+1-2*d := by
  have margin : 0.004 ≤ 1-f^2-2*z*(u-f) := by
    rcases le_total u f with h|h
    · nlinarith
    · nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr h)]
  nlinarith [mul_self_le_mul_self lo hi]
#print axioms near_ray
#print axioms far_ray
end
end DT
