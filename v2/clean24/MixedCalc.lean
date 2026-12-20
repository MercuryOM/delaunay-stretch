import OppGate
import Lean16F_OneContact
open DelaunayLean.Section6 DT.UpperRedTeam DT.Lean15K DT.Lean16E Real Filter Topology DT.Ladder DT.Lean17E DT.Penalty
namespace DT.Turn
noncomputable section

open DT.Lean16F

theorem m_ident {h R b m : ℝ} (hh : 0 < h) (h0 : 0 < m) (h1 : m < π) :
    rGeom h (R*sin b) m = r_fn h R (m+b) m := by
  have s := sin_pos_of_pos_of_lt_pi h0 h1
  have xx : x_fn h R (m+b) m = (h*cos m - R*sin b)/sin m := by
    unfold x_fn
    rw [sin_add,cos_add]
    field_simp
    linear_combination -(R*sin b)*sin_sq_add_cos_sq m
  have sq := r_fn_sq h R (m+b) m
  rw [xx] at sq
  have rr := r_fn_pos (R:=R) (θ:=m+b) (m:=m) hh
  rw [rGeom_eq_chordHalf_div_sin,div_eq_iff s.ne']
  have nn : 0 ≤ h^2+(R*sin b)^2-2*h*(R*sin b)*cos m := by
    have x : h^2+(R*sin b)^2-2*h*(R*sin b)*cos m = (r_fn h R (m+b) m *sin m)^2 := by
      rw [mul_pow (r_fn h R (m+b) m),sq]
      field_simp
      linear_combination -(h^2)*sin_sq_add_cos_sq m
    rw [x];positivity
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_pos rr s).le).mp
  rw [Real.sq_sqrt nn,mul_pow (r_fn h R (m+b) m),sq]
  field_simp
  linear_combination -(h^2)*sin_sq_add_cos_sq m

theorem mixed_gain {h k a b m r R : ℝ}
    (hh : 0<h) (ha : 0<a) (hm : 0<m) (ham : a+m<π) (hr : 0<r)
    (hh0 : h = r*sin (a+m)) (hk : k = r*sin a) (hR : k = R*sin b)
    (sep : 0 < r*cos a-R*cos b)
    (le : ∀ᶠ t in 𝓝 (0:ℝ), lenAt h (R*sin (b-t)) (m+t) - 2*R*t ≤ lenAt h k m) : False := by
  let θ := m+b
  let f : ℝ → ℝ := fun t => M_fn h R θ (m+t) - R*t
  let g : ℝ → ℝ := fun t => Mp_fn h R θ (m+t) - R
  have hm1 : m < π := by linarith
  have sm : ∀ᶠ t in 𝓝 (0:ℝ), m+t ∈ Set.Ioo 0 π :=
    (show ContinuousAt (fun t : ℝ => m+t) 0 by fun_prop).eventually
      (isOpen_Ioo.mem_nhds (by simpa using (show m ∈ Set.Ioo 0 π from ⟨hm,hm1⟩)))
  have maximal : IsLocalMax f 0 := by
    change ∀ᶠ t in 𝓝 (0:ℝ), f t ≤ f 0
    filter_upwards [sm,le] with t u v
    unfold lenAt at v
    rw [m_ident hh u.1 u.2,hR,m_ident hh hm hm1,show m+t+(b-t)=m+b by ring] at v
    simp only [f,M_fn,θ,add_zero,mul_zero,sub_zero]
    linarith
  have der : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt f (g t) t := by
    filter_upwards [sm] with t u
    have d := (hasDerivAt_M_fn (R:=R) (θ:=θ) hh u.1 u.2).scomp t ((hasDerivAt_id' t).const_add m)
    simpa [g,f,Function.comp_def] using! d.sub ((hasDerivAt_id' t).const_mul R)
  have stat := maximal.hasDerivAt_eq_zero der.self_of_nhds
  have dd : HasDerivAt (deriv f) (Mpp_fn h R θ m) 0 := by
    have derg : HasDerivAt g (Mpp_fn h R θ m) 0 := by
      have d : HasDerivAt (Mp_fn h R θ) (Mpp_fn h R θ m) (m+0) := by
        rw [add_zero];exact hasDerivAt_Mp_fn hh hm hm1
      simpa [g,Function.comp_def] using! (d.scomp 0 ((hasDerivAt_id' (0:ℝ)).const_add m)).sub_const R
    exact derg.congr_of_eventuallyEq (der.mono fun t u => u.deriv)
  have neg := second_deriv_nonpos_of_isLocalMax' (der.mono fun _ t => t.differentiableAt)
    (der.self_of_nhds.deriv.trans stat) dd maximal
  have formulas := section4_1_funcs_at_geom ha hm ham hr (hk.symm.trans hR) rfl
  simp only [g,θ,add_zero,hh0] at stat
  rw [formulas.2.2.2.2.2.1] at stat
  unfold θ at neg
  rw [hh0,formulas.2.2.2.2.2.2] at neg
  exact (not_lt_of_ge neg) (section4_1_Mpp_pos_all ha hm ham hr sep (hk.symm.trans hR) rfl (sub_eq_zero.mp stat))
#print axioms mixed_gain

end
end DT.Turn

