import UpperRedTeam
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
open Real
namespace DT.UpperRedTeam

theorem peak_angle_of_rails {a b p m : ℝ} (hp : 0 < p)
    (ls : 0 ≤ p * (m - (b-a))) (rs : 0 ≤ p * (m + (b-a)))
    (opp : sin a * sin b ≤ 0) : |sin a| + |sin b| ≤ m := by
  have hl := nonneg_of_mul_nonneg_right ls hp
  have hr := nonneg_of_mul_nonneg_right rs hp
  have hd : |b-a| ≤ m := abs_le.mpr ⟨by linarith, by linarith⟩
  have lip : |sin b - sin a| ≤ |b-a| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul b a
  have bound := abs_le.mp (lip.trans hd)
  rcases le_total (sin a) 0 with ha | ha <;> rcases le_total (sin b) 0 with hb | hb
  · rw [abs_of_nonpos ha, abs_of_nonpos hb]
    rcases eq_or_lt_of_le ha with ha'|ha'
    · linarith
    · have := nonneg_of_mul_nonpos_right opp ha'
      linarith
  · rw [abs_of_nonpos ha, abs_of_nonneg hb]; linarith
  · rw [abs_of_nonneg ha, abs_of_nonpos hb]; linarith
  · rw [abs_of_nonneg ha, abs_of_nonneg hb]
    rcases eq_or_lt_of_le ha with ha'|ha'
    · linarith
    · have := nonpos_of_mul_nonpos_right opp ha'
      linarith
#print axioms peak_angle_of_rails
end DT.UpperRedTeam
open Real
namespace DT.UpperRedTeam
theorem peak_radius_from_rails {a b p m D H M w v h k : ℝ}
    (hp : 0 < p) (ls : 0 ≤ p * (m - (b-a))) (rs : 0 ≤ p * (m + (b-a)))
    (opp : sin a * sin b ≤ 0) (cost : p*m ≤ M)
    (hh : 0 ≤ h) (hk : 0 ≤ k) (hH : h ≤ H) (kH : k ≤ H)
    (pa : p^2 = w^2 + h^2) (pb : p^2 = v^2 + k^2)
    (xa : |w*cos a| ≤ D+h) (xb : |v*cos b| ≤ D+k) :
    2*p ≤ 2*D + 4*H + M := by
  rw [abs_mul] at xa xb
  exact radius_bound_peak hp.le hh hk hH kH
    (abs_nonneg (cos a)) (abs_nonneg (sin a)) (abs_nonneg (cos b)) (abs_nonneg (sin b))
    (by rw [sq_abs,sq_abs]; linarith [sin_sq_add_cos_sq a])
    (by rw [sq_abs,sq_abs]; linarith [sin_sq_add_cos_sq b])
    (by rwa [sq_abs]) (by rwa [sq_abs]) (abs_nonneg w) (abs_nonneg v)
    xa xb (peak_angle_of_rails hp ls rs opp) cost
#print axioms peak_radius_from_rails
end DT.UpperRedTeam
