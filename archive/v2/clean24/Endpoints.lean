import ArcBridge
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
namespace DT.Path19
noncomputable section

variable {θ Z a b : ℝ}

lemma closed_arc (h : goodArc θ Z a b) {t : ℝ} (m : t ∈ Icc a b) :
    phase θ t ∈ Icc (-(π/2)) (π/2) ∧
    |Z - cos t * sin (phase θ t)| ≤ sin t * cos (phase θ t) := by
  have c : Continuous (phase θ) := by unfold phase;fun_prop
  let P := {s | phase θ s ∈ Icc (-(π/2)) (π/2) ∧
    |Z - cos s * sin (phase θ s)| ≤ sin s * cos (phase θ s)}
  have cl : IsClosed P :=
    (isClosed_Icc.preimage c).inter
      (isClosed_le (continuous_const.sub (continuous_cos.mul (continuous_sin.comp c))).abs (continuous_sin.mul (continuous_cos.comp c)))
  have sub : Ioo a b ⊆ P := by
    intro s hs
    obtain ⟨l,r,u⟩ := h.2.2.2 s hs
    have den := mul_pos (sin_pos_of_pos_of_lt_pi (h.1.trans_lt hs.1) (hs.2.trans_le h.2.2.1))
      (cos_pos_of_mem_Ioo ⟨l,r⟩)
    unfold ht at u
    rw [abs_div,abs_of_pos den,div_lt_one den] at u
    exact ⟨⟨l.le,r.le⟩,u.le⟩
  have p := closure_minimal sub cl
  rw [closure_Ioo h.2.1.ne] at p
  exact p m

lemma inv (h : goodArc θ Z a b) {t : ℝ} (m : t ∈ Icc a b) :
    Z_inv t (phase θ t) (ht θ Z t) = Z ∧ |ht θ Z t| ≤ 1 := by
  have e := (closed_arc h m).2
  let u := Z - cos t * sin (phase θ t)
  let d := sin t * cos (phase θ t)
  change |u| ≤ d at e
  change cos t * sin (phase θ t) + d*(u/d) = Z ∧ |u/d| ≤ 1
  rcases ((abs_nonneg u).trans e).eq_or_lt with z|p
  · have q : u = 0 := abs_nonpos_iff.mp (e.trans z.ge)
    unfold u at q;rw [← z];simp;linarith
  rw [mul_div_cancel₀ _ p.ne',abs_div,abs_of_pos p,div_le_one p]
  exact ⟨by unfold u;ring,e⟩

lemma bounds_inner (h : goodArc θ Z a b) {t : ℝ} (m : t ∈ Ioo a b) :
    sin (phase θ t - t) < Z ∧ Z < sin (phase θ t + t) := by
  have e := squeeze_z (a:=t) (g:=phase θ t) (y:=ht θ Z t)
    ⟨h.1.trans_lt m.1,m.2.trans_le h.2.2.1,h.2.2.2 t m⟩
  rwa [(inv h (Ioo_subset_Icc_self m)).1] at e

lemma cos_pos_ends (h : goodArc θ Z a b) {t : ℝ} (m : t ∈ Icc a b) :
    0 < cos (phase θ t) := by
  obtain ⟨⟨l,r⟩,_⟩ := closed_arc h m
  obtain ⟨x,xl,xr⟩ := exists_between h.2.1
  obtain ⟨p,q,_⟩ := h.2.2.2 x ⟨xl,xr⟩
  obtain ⟨u,v⟩ := bounds_inner h ⟨xl,xr⟩
  have xpos := h.1.trans_lt xl
  have xpi := xr.trans_le h.2.2.1
  have t0 := h.1.trans m.1
  have tpi := m.2.trans h.2.2.1
  have eq := (inv h m).1
  unfold Z_inv at eq
  rcases le_total t x with tx|xt
  · have e : phase θ x + x ≥ phase θ t + t := by unfold phase;linarith [(steps tx).2]
    have f : phase θ x - x ≤ phase θ t - t := by unfold phase;linarith [(steps tx).1]
    apply cos_pos_of_mem_Ioo
    constructor
    · by_contra! ne
      have a := le_antisymm ne l
      have ge := strictMonoOn_sin.monotoneOn
        (a:= -π-(phase θ t-t)) (b:= -π-(phase θ x-x))
        ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)
      simp only [sin_sub,sin_neg,sin_pi,cos_pi,cos_neg,neg_one_mul,neg_zero,zero_mul,zero_sub,neg_neg] at ge
      rw [a,cos_neg,cos_pi_div_two,sin_neg,sin_pi_div_two] at eq
      simp only [a,sin_neg,cos_neg,sin_pi_div_two,cos_pi_div_two] at ge
      rw [sin_sub] at u
      linarith
    · by_contra! ne
      have a := le_antisymm r ne
      have ge := strictMonoOn_sin.monotoneOn
        (a:=π-(phase θ x+x)) (b:=π-(phase θ t+t))
        ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)
      rw [sin_pi_sub,sin_pi_sub] at ge
      rw [a,cos_pi_div_two,sin_pi_div_two] at eq
      rw [a,sin_add (π/2) t,cos_pi_div_two,sin_pi_div_two] at ge
      linarith
  · have e : phase θ x + x ≤ phase θ t + t := by unfold phase;linarith [(steps xt).2]
    have f : phase θ x - x ≥ phase θ t - t := by unfold phase;linarith [(steps xt).1]
    apply cos_pos_of_mem_Ioo
    constructor
    · by_contra! ne
      have a := le_antisymm ne l
      have ge := strictMonoOn_sin.monotoneOn (a:=phase θ x+x) (b:=phase θ t+t)
        ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ e
      rw [a,cos_neg,cos_pi_div_two,sin_neg,sin_pi_div_two] at eq
      rw [a,sin_add (-(π/2)) t,sin_neg,cos_neg,sin_pi_div_two,cos_pi_div_two] at ge
      linarith
    · by_contra! ne
      have a := le_antisymm r ne
      have ge := strictMonoOn_sin.monotoneOn (a:=phase θ t-t) (b:=phase θ x-x)
        ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ f
      rw [a,cos_pi_div_two,sin_pi_div_two] at eq
      rw [a,sin_sub,cos_pi_div_two,sin_pi_div_two] at ge
      linarith

end
end DT.Path19

