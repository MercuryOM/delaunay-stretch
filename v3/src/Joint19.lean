import Bridge19
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
namespace DT.Path19
noncomputable section
open DT.Anchored19
open DT.Transfer19
open DT DT.Lean13E

variable {U X G B : ℝ} {x : ℝ → ℝ}

structure Ideal (U X G B : ℝ) (s : StripData) : Prop where
  sel : Selected U X s.x G B
  lo : s.lo = -X - 0.001
  hi : s.hi = -0.282
  ode : ∀ z ∈ Icc s.lo s.hi, s.x' z = DT.odeR U z (s.x z)
  top : s.rail 1 (-X) = centralC X
  bot : s.rail (-1) (-X) = centralZ
  k : scale s G B ∈ Ioo (0:ℝ) 1
  positive : 0 < point s G B 0
  calibration : valStar s X G B = U * point s G B 0
  gap : 0 < dist (mirrorX (point s G B)) (point s G B)
  ratio : (valStar s X G B - (-valStar s X G B)) /
    dist (mirrorX (point s G B)) (point s G B) = U

set_option maxHeartbeats 700000 in
theorem Selected.ideal (a : Selected U X x G B) : ∃ s, Ideal U X G B s := by
  obtain ⟨Y,y,s,hy,cy,_,iv,init,_,lo,hi,start,d,ode,_,top,bot,_⟩ :=
    ode_x_tight_enclosure_from_barrier a.a.u
  obtain rfl := dottie_X_eq_of_spec a.a.hx a.a.eq hy cy
  subst y
  have c : Central U X s.x := ⟨a.a.u,hy,cy,iv,init,
    fun z h => d z ⟨by linarith [h.1],by linarith [h.2]⟩⟩
  have e := a.transfer c
  have gg := e.stat.1
  have bb := e.stat.2.1
  have rg : G ∈ Icc (-0.284:ℝ) (-0.283) := by
    norm_num [Iv.mem,gBIv,GGZ,RBOXZ,SR,S] at gg
    exact ⟨by linarith [gg.1],by linarith [gg.2]⟩
  have hb := b_range bb
  have hh := hOf_mem_Icc_of_box gg bb
  have w : -X ≤ hOf G B := by linarith [hh.1,(DT.dottie_X_bounds hy cy).1]
  have v : hOf G B ≤ G := by linarith [rg.1,hh.2]
  have m : s.lo < -X := by linarith
  have n : G < s.hi := by linarith [rg.2]
  obtain ⟨ra,eq⟩ := switchA_spec (Ioo_subset_Icc_self hb)
  have al : 0 < switchA B := by
    by_contra! h
    rw [show switchA B = 0 by linarith [ra.1],sin_zero] at eq
    linarith [sin_lt (show 0 < B by linarith [hb.1])]
  have sa := sin_pos_of_pos_of_lt_pi al (by linarith [ra.2,pi_gt_three])
  have sb : sin (switchA B) < sin B := sin_lt_sin_of_lt_of_le_pi_div_two
    (by linarith [pi_pos]) (by linarith [hb.2,pi_gt_three]) (by linarith [ra.2,hb.1])
  have k := contract s (m.le.trans w) n.le v sa sb
  obtain ⟨rr,oo⟩ := DT.Lean18N.central_init_from_rails s ⟨m.le,by linarith⟩ hy.1 cy top bot
  have op : s.O (-X) = (cos (π/2-X) - s.r (-X) * s.c (-X)) • eVec (-X) := by
    rw [cos_pi_div_two_sub]
    exact oo
  have ode' : ∀ g ∈ Icc (-X) G, DT.odeDen U g (s.x g) * s.x' g = DT.odeNum U g (s.x g) := by
    intro g z
    have u : g ∈ times X := ⟨z.1,z.2.trans rg.2⟩
    have den := DT.odeDen_le_neg_on_admissibleTube (UIv_subset_tube c.u)
      (in_tube_time hy cy u) (c.tube u)
    rw [ode g ⟨m.le.trans z.1,z.2.trans n.le⟩,DT.odeR,mul_div_cancel₀ _ (by linarith)]
  have cal := exact_calibration_of_stripODE (G:=G) (D:=B) (α:=switchA B) s m n cy w v rfl eq
    (sa.trans sb) sa rr op init ode' e.zero k.2
  have pos := label_positive s m n w v rr k
  have z : valStar s X G B = U * point s G B 0 := cal.2.2.1
  have u : 0 < U := by linarith [(UIv_subset_wide c.u).1]
  have p : 0 < point s G B 0 := pos_of_mul_pos_right (z ▸ pos) u.le
  have q : valStar s X G B - (-valStar s X G B) = U * dist (mirrorX (point s G B)) (point s G B) :=
    cal.2.2.2 p.le
  have distpos : 0 < dist (mirrorX (point s G B)) (point s G B) :=
    pos_of_mul_pos_right (by linarith [q] : 0 < U * dist (mirrorX (point s G B)) (point s G B)) u.le
  exact ⟨s,e,lo,hi,ode,top,bot,k,p,z,distpos,(div_eq_iff distpos.ne').mpr q⟩

theorem ideal_from_signs (hx : X ∈ Ioo (0:ℝ) 1) (eq : cos X = X)
    (lo : left_sign X) (hi : right_sign X) :
    ∃ U G B s, U ∈ Ioo ULoR UHiR ∧ Ideal U X G B s := by
  obtain ⟨u,f,g,b,m,a⟩ := select_parameter hx eq lo hi
  obtain ⟨s,c⟩ := a.ideal
  exact ⟨u,g,b,s,m,c⟩

theorem joint19 (hx : X ∈ Ioo (0:ℝ) 1) (eq : cos X = X)
    (lo : left_sign X) (hi : right_sign X)
    (test : DT.Fast19.test = true) (cj : CJ UOut) (base : BaseSwitch UOut X)
    (rest : ∀ u g b s, Ideal u X g b s → ∃ y, Remaining u X y) :
    ∃ U G B s, U ∈ Ioo ULoR UHiR ∧ Ideal U X G B s ∧ DT.Universal U := by
  obtain ⟨u,g,b,s,m,a⟩ := ideal_from_signs hx eq lo hi
  obtain ⟨y,r⟩ := rest u g b s a
  exact ⟨u,g,b,s,m,a,(selected_upper a.sel r test cj base).2⟩
#print axioms Selected.ideal
#print axioms ideal_from_signs
#print axioms joint19
#check ideal_from_signs
#check joint19
#print Ideal

end
end DT.Path19

