import Lean15C_RadiusBoundTail
import Lean15D
import PeakAngle
open Real
namespace DT.PeakDisk
open DT.Ladder DT.Lean15C DT.Lean15D

theorem projection {g : Sites} {c x w φ D : ℝ} (hc : AxisCrossing g c)
    (box : |c-x| ≤ D) (mid : gateMid g 0 = x + w*cos φ) :
    |w*cos φ| ≤ D + toll g / 2 := by
  obtain ⟨t,ht,hu,eq⟩ := hc
  have h := congrArg (fun p : P => p 0) eq
  simp only [along, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, xy0] at h
  have coord : |g true 0 - g false 0| ≤ toll g := by
    apply (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp
    rw [sq_abs, dist_eq_norm, norm2]
    simp only [PiLp.sub_apply]
    nlinarith [sq_nonneg (g true 1 - g false 1)]
  have e : gateMid g 0 - c = (t - 1/2)*(g true 0 - g false 0) := by
    simp only [gateMid, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    linarith
  have bd : |gateMid g 0 - c| ≤ toll g / 2 := by
    rw [e, abs_mul]
    have k : |t - 1/2| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
    linarith [mul_le_mul_of_nonneg_right k (abs_nonneg (g true 0 - g false 0))]
  rw [show w*cos φ = (c-x)+(gateMid g 0-c) by linarith]
  exact (abs_add_le _ _).trans (add_le_add box bd)

theorem peak {p q : Sites} (d : DiskData p q) {D H M c e : ℝ}
    (hc : AxisCrossing p c) (he : AxisCrossing q e)
    (cx : |c-d.x| ≤ D) (ex : |e-d.x| ≤ D)
    (hp : toll p / 2 ≤ H) (hq : toll q / 2 ≤ H)
    (opp : sin (phiIn d) * sin (phiOut d) ≤ 0)
    (cost : (d.cost.rail true + d.cost.rail false)/2 ≤ M) :
    2*d.r ≤ 2*D + 4*H + M := by
  have l := projection (w := d.r * cos (halfIn d)) (φ := phiIn d) hc cx
    (by rw [gateMid_start_eq d]; simp [DiskData.ctr,normalOf,xy0])
  have r := projection (w := d.r * cos (halfOut d)) (φ := phiOut d) he ex
    (by rw [gateMid_stop_eq d]; simp [DiskData.ctr,normalOf,xy0])
  obtain ⟨_,_,hm,_,hd⟩ := rail_costs_eq_mean_pm_d d
  rw [hm] at cost
  obtain ⟨lo,hi⟩ := abs_le.mp hd
  have pa : 0 ≤ toll p/2 := div_nonneg dist_nonneg (by norm_num)
  have pb : 0 ≤ toll q/2 := div_nonneg dist_nonneg (by norm_num)
  apply UpperRedTeam.radius_bound_peak d.hr pa pb hp hq
    (abs_nonneg (cos (phiIn d))) (abs_nonneg (sin (phiIn d)))
    (abs_nonneg (cos (phiOut d))) (abs_nonneg (sin (phiOut d)))
    _ _ _ _ (abs_nonneg (d.r * cos (halfIn d))) (abs_nonneg (d.r * cos (halfOut d)))
    (by rwa [abs_mul] at l) (by rwa [abs_mul] at r) _ cost
  · rw [sq_abs,sq_abs];linarith [sin_sq_add_cos_sq (phiIn d)]
  · rw [sq_abs,sq_abs];linarith [sin_sq_add_cos_sq (phiOut d)]
  · rw [sq_abs,half_toll_start d,mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one]
  · rw [sq_abs,half_toll_stop d,mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one]
  · exact UpperRedTeam.peak_angle_of_rails (p:=1) one_pos
      (by rw [one_mul];linarith) (by rw [one_mul];linarith) opp
#print axioms peak
end DT.PeakDisk


