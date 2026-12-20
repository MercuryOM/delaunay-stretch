import UpperRedTeam
open Real
namespace DT.UpperRedTeam
theorem other_distance_strict {φ ρ : ℝ} (A B : ContactSide φ ρ)
    (bal : A.W + B.W = 2 / ρ) (ha : A.X < 0) : 0 < B.X := by
  have hw := (A.neg_X_implies_Y_and_W ha).2.2
  have hb : B.W < 1 / ρ := by
    rw [show (2:ℝ) / ρ = 1 / ρ + 1 / ρ by ring] at bal
    linarith
  have hy : B.Y < 0 := by linarith [B.W_sub_Y]
  have hp : 0 < B.α * sin B.a := mul_pos B.hα B.s_pos
  rw [B.hα_eq] at hp
  have hsq : cos (φ+B.a)^2 < 1 - B.Y^2 := by
    nlinarith [sin_sq_add_cos_sq (φ+B.a),
      mul_pos hp (show 0 < sin (φ+B.a) - B.Y by linarith)]
  have hc : -cos (φ+B.a) < Real.sqrt (1-B.Y^2) := by
    apply Real.lt_sqrt_of_sq_lt
    rwa [neg_sq]
  exact lt_of_lt_of_le (div_pos (by linarith) B.s_pos) B.hX_ge
#print axioms other_distance_strict
end DT.UpperRedTeam
