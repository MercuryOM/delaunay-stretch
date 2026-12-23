import MixedGeometry
open DelaunayLean.Section6 DT.UpperRedTeam DT.Lean15K DT.Lean16E Real Filter Topology DT.Ladder DT.Lean17E DT.Penalty
namespace DT.Turn
noncomputable section

variable {p q z : Sites} (d : DiskData p q) (e : DiskData q z)
def mr (t : ℝ) := rGeom (toll p/2) (heightK e t) (midAng d+t)
def ma (t : ℝ) := π/2-av d.v - aGeom (toll p/2) (heightK e t) (midAng d+t) - t
def mu (t : ℝ) : Pair := fun i => d.u i + ma d e t
def mv (t : ℝ) : Pair := fun i => d.v i + ma d e t + if i then 0 else 2*t
def mo (t : ℝ) := anchor (ofP (p true)) (mr d e t) (mu d e t true)

variable {d e}
namespace Mixed
variable (h : Mixed d e)
include h

lemma k0 : heightK e 0 = toll q / 2 := by rw [heightK,sub_zero,h.k_sin]
lemma r0 : mr d e 0 = d.r := by
  rw [mr,h.k0,add_zero]
  exact (upper_contact_r_eq_rGeom d h.a.hp h.a.hq h.a.g h.a.ht h.a.hb).symm
lemma a0 : ma d e 0 = 0 := by
  rw [ma,h.k0,add_zero,av,upper_angle_eq_of_rail_zero d h.a.g h.a.ht,midAng,
      upper_contact_aGeom_eq d h.a.hp h.a.hq h.a.g h.a.ht h.a.hb]; ring
lemma u0 : mu d e 0 = d.u := by funext i;simp [mu,h.a0]
lemma v0 : mv d e 0 = d.v := by funext i;simp [mv,h.a0]
lemma o0 : mo d e 0 = center d := by
  rw [mo,h.u0,h.r0,(good_raw d h.a.g).src true]
  simp [anchor,point]
lemma kc : ContinuousAt (heightK e) 0 := by unfold heightK;fun_prop
lemma rc : ContinuousAt (mr d e) 0 :=
  continuousAt_rGeom (u:=fun t => midAng d+t) (by simpa using h.a.angles.1)
    (by simpa using h.a.angles.2) h.kc (continuousAt_const.add continuousAt_id)
lemma ac : ContinuousAt (ma d e) 0 :=
  (continuousAt_const.sub (continuousAt_aGeom (u:=fun t => midAng d+t)
    (half_toll_pos_of_splitGate h.a.hp) (by rw [h.k0];exact half_toll_pos_of_splitGate h.a.hq)
    (by simpa using h.a.angles.1) (by simpa using h.a.angles.2) h.kc
    (continuousAt_const.add continuousAt_id))).sub continuousAt_id
lemma uc (i : Bool) : ContinuousAt (fun t => mu d e t i) 0 := continuousAt_const.add h.ac
lemma vc (i : Bool) : ContinuousAt (fun t => mv d e t i) 0 :=
  (continuousAt_const.add h.ac).add (by cases i <;> simp <;> fun_prop)
lemma oc : ContinuousAt (mo d e) 0 := by
  have a := h.uc true
  have b := h.rc
  unfold mo anchor
  fun_prop

lemma gate_top (t : ℝ) : gateM e t true = p true := by
  have a := (good_raw e h.b).src true
  change toP (point _ _ _ (e.u true)) = _
  rw [← a,toP_ofP,upper_site_eq_of_rail_zero d h.a.g h.a.ht]

lemma left_bot {t : ℝ} (hm : midAng d + t ∈ Set.Ioo 0 π) (hk : 0 < heightK e t) :
    ofP (p false) = point (mo d e t) (mr d e t) false (mu d e t false) := by
  obtain ⟨⟨x,y⟩,_⟩ := upper_contact_vecs_after_turn d h.a.hp h.a.hq h.a.g h.a.ht t
  apply anchor_bot (h:=toll p/2)
  · have eq : (mu d e t true + mu d e t false)/2 =
        π/2 - (aGeom (toll p/2) (heightK e t) (midAng d+t) + (midAng d+t)) := by
      unfold mu ma av midAng
      rw [upper_angle_eq_of_rail_zero d h.a.g h.a.ht]; ring
    rw [eq,cos_pi_div_two_sub]
    exact rGeom_mul_sin_au (half_toll_pos_of_splitGate h.a.hp) hk hm.1 hm.2
  · simp only [mu,add_sub_add_right_eq_sub];exact x
  · simp only [mu,add_sub_add_right_eq_sub];exact y

lemma right_bot {t : ℝ} (hm : midAng d + t ∈ Set.Ioo 0 π) (hk : 0 < heightK e t) :
    ofP (gateM e t false) = point (mo d e t) (mr d e t) false (mv d e t false) := by
  have eq : (mu d e t true + mv d e t false)/2 =
      π/2 - aGeom (toll p/2) (heightK e t) (midAng d+t) := by
    simp [mu,mv,ma,av,upper_angle_eq_of_rail_zero d h.a.g h.a.ht];ring
  have dv : (mv d e t false - mu d e t true)/2 = th d.v + t := by
    simp [mv,mu,th,upper_angle_eq_of_rail_zero d h.a.g h.a.ht];ring
  obtain ⟨x,y,_⟩ := chord_id (moved_point e t) (moved_k e t)
  have w : th (moveIn e.u t) = th e.u + t := by simp [th,moveIn];ring
  rw [h.gate_top,w,sin_add,← h.aligned.1,← h.aligned.2,← sin_add] at x
  rw [h.gate_top,w,cos_add,← h.aligned.1,← h.aligned.2,← cos_add] at y
  apply anchor_bot (h:=heightK e t)
  · rw [eq,cos_pi_div_two_sub]
    exact rGeom_mul_sin_a (half_toll_pos_of_splitGate h.a.hp) hk hm.1 hm.2
  · rw [dv];exact x
  · rw [dv];exact y

lemma raw : ∀ᶠ t in 𝓝 (0:ℝ), Raw p (gateM e t) (mo d e t) (mr d e t) (mu d e t) (mv d e t) := by
  have z := good_raw d h.a.g
  have l : ∀ᶠ t in 𝓝 (0:ℝ), Inner (mu d e t) := by
    unfold Inner; rw [Filter.eventually_all]
    exact fun i => (h.uc i).eventually (isOpen_Ioo.mem_nhds (by simpa [h.u0] using z.left i))
  have r : ∀ᶠ t in 𝓝 (0:ℝ), Inner (mv d e t) := by
    unfold Inner; rw [Filter.eventually_all]
    exact fun i => (h.vc i).eventually (isOpen_Ioo.mem_nhds (by simpa [h.v0] using z.right i))
  have sm : ∀ᶠ t in 𝓝 (0:ℝ), midAng d+t ∈ Set.Ioo 0 π :=
    (show ContinuousAt (fun t : ℝ => midAng d + t) 0 by fun_prop).eventually
      (isOpen_Ioo.mem_nhds (by simpa using h.a.angles))
  have cr := h.oc.snd.abs.eventually_lt h.rc
    (show |(mo d e 0).2| < mr d e 0 by rw [h.o0,h.r0];exact z.cut)
  have tv := upper_angle_eq_of_rail_zero d h.a.g h.a.ht
  filter_upwards [l,r,sm,cr,h.kc.eventually (lt_mem_nhds
    (show 0 < heightK e 0 by rw [h.k0];exact half_toll_pos_of_splitGate h.a.hq))] with t lt rt m c k
  refine ⟨(abs_nonneg _).trans_lt c,c,lt,rt,?_,?_,?_⟩
  · intro i; cases i
    · have a := m.1
      unfold midAng at a
      simp only [mu,mv,Bool.false_eq_true,ite_false];linarith
    · simp [mu,mv,tv]
  · intro i; cases i
    · exact h.left_bot m k
    · exact anchor_top _ _ _
  · intro i; cases i
    · exact h.right_bot m k
    · rw [h.gate_top,show mv d e t true = mu d e t true by simp [mv,mu,tv]]
      exact anchor_top _ _ _
#print axioms raw
end Mixed

end
end DT.Turn

