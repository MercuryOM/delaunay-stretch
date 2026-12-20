import Fork
open DelaunayLean.Section6 DT.UpperRedTeam DT.Lean15K DT.Lean16E Real Filter Topology DT.Ladder DT.Lean17E DT.Penalty
namespace DT.Turn
noncomputable section

open DT.Lean18R

theorem quotient_bend {s v : ℝ → ℝ} {x w : ℝ}
    (hs : 0 < s x) (d : ∀ t, HasDerivAt s (v t) t)
    (dd : HasDerivAt v w x)
    (h : 0 < 2*x*(v x)^2 - 2*s x*v x - x*s x*w) :
    ∀ᶠ t in 𝓝 (0:ℝ), t ≠ 0 →
      2 * (x/s x) < (x+t)/s (x+t) + (x-t)/s (x-t) := by
  let f := fun t => -((x+t)/s (x+t))
  let g := fun t => -((s t - t*v t)/(s t)^2)
  have ok : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt f (g (x+t)) t := by
    have c : ContinuousAt (fun t : ℝ => s (x+t)) 0 :=
      (d _).continuousAt.comp (continuousAt_const.add continuousAt_id)
    filter_upwards [c.eventually (lt_mem_nhds (show 0 < s (x+0) by simpa using hs))] with t ht
    have a : HasDerivAt (fun t : ℝ => x+t) 1 t := (hasDerivAt_id' t).const_add x
    have b : HasDerivAt (fun t : ℝ => s (x+t)) (v (x+t)) t := by
      simpa using! (d (x+t)).scomp t a
    simpa [f,g] using! (a.div b ht.ne').neg
  have dx := ((d x).sub ((hasDerivAt_id' x).mul dd)).div ((d x).pow 2) (pow_ne_zero 2 hs.ne')
  let k := -(2*x*(v x)^2 - 2*s x*v x - x*s x*w)/(s x)^3
  have dg : HasDerivAt g k x := by
    convert dx.neg using 1
    unfold k
    simp only [Pi.pow_apply,Pi.sub_apply,Pi.mul_apply]
    field_simp;ring
  have hg : HasDerivAt (deriv f) k 0 := by
    have z : HasDerivAt (fun t : ℝ => g (x+t)) k 0 := by
      simpa using! (show HasDerivAt g k (x+0) by simpa using dg).scomp 0 ((hasDerivAt_id' (0:ℝ)).const_add x)
    exact z.congr_of_eventuallyEq (ok.mono fun t u => u.deriv)
  have kn : k < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos h) (by positivity)
  filter_upwards [finite_diff_lt_of_second_deriv_neg (ok.mono fun t u => u.differentiableAt) hg kn] with t lt
  intro ne
  have u := lt ne
  simp only [f,add_zero,← sub_eq_add_neg] at u
  linarith

theorem bend_sin {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) π) :
    ∀ᶠ t in 𝓝 (0:ℝ), t ≠ 0 →
      2 * (x/sin x) < (x+t)/sin (x+t) + (x-t)/sin (x-t) := by
  have hs := sin_pos_of_pos_of_lt_pi hx.1 hx.2
  apply quotient_bend hs hasDerivAt_sin (hasDerivAt_cos x)
  have e := congrArg (fun z => x*z) (sin_sq_add_cos_sq x)
  by_cases k : 0 < cos x
  · have a := mul_pos k (sub_pos.mpr (Real.sin_lt hx.1))
    nlinarith [mul_nonneg hx.1.le (sq_nonneg (1-cos x))]
  · have b := mul_nonpos_of_nonneg_of_nonpos hs.le (le_of_not_gt k)
    nlinarith [hx.1,mul_nonneg hx.1.le (sq_nonneg (cos x))]

theorem bend_cos {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) π) :
    ∀ᶠ t in 𝓝 (0:ℝ), t ≠ 0 →
      2 * (x/cos (x/2)) < (x+t)/cos ((x+t)/2) + (x-t)/cos ((x-t)/2) := by
  have hc := Real.cos_pos_of_mem_Ioo (x:=x/2) ⟨by linarith [hx.1,pi_pos],by linarith [hx.2]⟩
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < x/2 by linarith [hx.1]) (by linarith [hx.2,pi_pos])
  have d (t : ℝ) : HasDerivAt (fun u => cos (u/2)) (-sin (t/2) * (1/2)) t :=
    ((hasDerivAt_id' t).div_const 2).cos
  have dd : HasDerivAt (fun u => -sin (u/2)*(1/2)) (-(cos (x/2)*(1/2))*(1/2)) x :=
    (((hasDerivAt_id' x).div_const 2).sin.neg).mul_const _
  apply quotient_bend (s:=fun u => cos (u/2)) hc d dd
  have := hx.1
  nlinarith [mul_pos hc hs, mul_pos hx.1 (sq_pos_of_pos hc),mul_nonneg hx.1.le (sq_nonneg (sin (x/2)))]

end
end DT.Turn

