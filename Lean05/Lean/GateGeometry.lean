import Fans
open scoped RealInnerProductSpace
namespace DT
noncomputable section
theorem turn_linear (a b x y : P) (t : ℝ) :
    turn a b (along x y t) = (1-t)*turn a b x+t*turn a b y := by
  simp only [turn,along,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

theorem turn_zero {a b z : P} (h : Inside a z b) : turn a b z = 0 := by
  obtain ⟨t,_,_,rfl⟩ := param h
  rw [turn_linear]
  unfold turn
  ring

-- Order around a common disk is a,b,c,d. The two gates are a-d and b-c.
theorem identical_gates (F : CircleChart) {a b c d : ℝ} {z : P}
    (ab : a ≤ b) (bc : b < c) (cd : c ≤ d) (da : d < a+2*Real.pi)
    (left : Inside (F.atAngle a) z (F.atAngle d))
    (right : Inside (F.atAngle b) z (F.atAngle c)) : a=b ∧ c=d := by
  have line := turn_zero left
  obtain ⟨t,lo,hi,rfl⟩ := param right
  rw [turn_linear] at line
  have neg (i : ℝ) (h : a < i) (k : i < d) :
      turn (F.atAngle a) (F.atAngle d) (F.atAngle i) < 0 := by
    have := order_turn F h k da
    unfold turn at *
    linarith
  have bsign : turn (F.atAngle a) (F.atAngle d) (F.atAngle b) ≤ 0 := by
    rcases ab.eq_or_lt with rfl|lt
    · simp [turn]
    · exact (neg b lt (bc.trans_le cd)).le
  have csign : turn (F.atAngle a) (F.atAngle d) (F.atAngle c) ≤ 0 := by
    rcases cd.eq_or_lt with rfl|lt
    · simp [turn,mul_comm]
    · exact (neg c (ab.trans_lt bc) lt).le
  constructor
  · by_contra ne
    have := mul_neg_of_pos_of_neg (sub_pos.mpr hi) (neg b (lt_of_le_of_ne ab ne) (bc.trans_le cd))
    linarith [mul_nonpos_of_nonneg_of_nonpos lo.le csign]
  · by_contra ne
    have := mul_neg_of_pos_of_neg lo (neg c (ab.trans_lt bc) (lt_of_le_of_ne cd ne))
    linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hi.le) bsign]

-- On an axis crossing, a vertical center difference is impossible unless zero.
theorem equal_centers {a b c d : P}
    (up : 0 < a 1) (down : b 1 < 0) (tie : c 0 = d 0)
    (one : dist c a = dist c b) (two : dist d a = dist d b) : c=d := by
  have h1 := congrArg (fun r : ℝ => r^2) one
  have h2 := congrArg (fun r : ℝ => r^2) two
  simp only [dist_eq_norm,norm_sub_sq_real,dot2,tie] at h1 h2
  have pr : (c 1-d 1)*(a 1-b 1)=0 := by linarith
  have v := (mul_eq_zero.mp pr).resolve_right (show a 1-b 1 ≠ 0 by linarith)
  apply PiLp.ext; intro i; fin_cases i
  · exact tie
  · exact sub_eq_zero.mp v

#print axioms identical_gates
#print axioms equal_centers
end
end DT
