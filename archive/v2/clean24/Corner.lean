import TailCone
open scoped RealInnerProductSpace
namespace DT
noncomputable section
variable {K : Set P} {p q n o w : P} {a b c d r : ℝ}

def Row (p n z : P) (a b c d r L : ℝ) :=
  ⟪n,z-p⟫=L*numR a b r ∧ ‖z-p‖^2=L^2*denR c d r

theorem far_bracket {L : ℝ} (reg : NormalAt K p n) (ho : o ∈ K) (hw : w ∈ K)
    (length : 0 < L)
    (base : Row p n o a b c d 0 L) (guard : Row p n q a b c d r L)
    (next : Row p n w a b c d (1.18*r) L)
    (ha : 0.7 ≤ a) (hb : |b| ≤ 0.0005) (hc : 0.999 ≤ c) (hd : |d| ≤ 1)
    (pos : 0 < r) (small : r ≤ 10/11) : Bracket K p q := by
  obtain ⟨x,y⟩ := far_ray ha hb hc hd pos small
  refine ⟨n,reg,.inr ⟨w,hw,?_⟩,.inr ⟨o,ho,?_⟩⟩
  · rw [guard.1,guard.2,next.1,next.2]
    linarith only [mul_lt_mul_of_pos_left y (pow_pos length 3)]
  · rw [guard.1,guard.2,base.1,base.2]
    linarith only [mul_lt_mul_of_pos_left x (pow_pos length 3)]

theorem near_label {h : P → ℝ} {z u f L : ℝ}
    (len : 0 < L) (lab : (h q-h p)^2=L^2*(z-f)^2)
    (dist2 : dist p q ^ 2=L^2*(c+1-2*d))
    (lo : 0 ≤ z) (hi : z ≤ 1.1)
    (c0 : 0.999*z^2 ≤ c) (d0 : d ≤ z*(u+0.0005))
    (start : 0.004 ≤ 1-f^2) (stop : 0.004 ≤ 1-f^2-2*1.1*(u-f)) :
    |h q-h p| < dist p q := by
  apply (sq_lt_sq₀ (abs_nonneg _) dist_nonneg).mp
  rw [sq_abs,lab,dist2]
  exact mul_lt_mul_of_pos_left (near_ray lo hi c0 d0 start stop) (pow_pos len 2)
#print axioms near_label
#print axioms far_bracket
end
end DT
