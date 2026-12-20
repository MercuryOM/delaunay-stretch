import Stable
open DelaunayLean.Section6 DT.UpperRedTeam DT.Lean15K DT.Lean16E Real Filter Topology DT.Ladder DT.Lean17E DT.Penalty
namespace DT.Turn
noncomputable section


variable {p q z : Sites} {d : DiskData p q} {e : DiskData q z}
lemma end_signed {s : Sites} (h : Ends s) : Signed s := by
  rcases h with k|⟨_,rfl⟩
  · exact split_signed k
  · exact ⟨le_rfl,le_rfl⟩

namespace Mixed
variable (h : Mixed d e)
include h

lemma gate_zero : gateM e 0 = q := by
  funext i
  have a : moveIn e.u 0 i = e.u i := by cases i <;> simp [moveIn]
  unfold gateM
  rw [a,← (good_raw e h.b).src,toP_ofP]

omit h in
lemma gate_cont (e : DiskData q z) (i : Bool) : ContinuousAt (fun t => ofP (gateM e t i)) 0 := by
  simp only [gateM,ofP_toP,point]
  cases i <;> simp only [moveIn,Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

omit h in
lemma gate_fee_cont (e : DiskData q z) : ContinuousAt (fun t => toll (gateM e t)) 0 := by
  have b := continuousAt_dist2 (gate_cont e true) (gate_cont e false)
  simpa only [← dist_toP,toP_ofP,toll] using b

theorem gate_sign : ∀ᶠ t in 𝓝 (0:ℝ), Signed (gateM e t) := by
  filter_upwards [(gate_cont e true).snd.eventually (lt_mem_nhds
      (show 0 < (ofP (gateM e 0 true)).2 by rw [h.gate_zero];exact h.a.hq.1)),
    (gate_cont e false).snd.eventually (gt_mem_nhds
      (show (ofP (gateM e 0 false)).2 < 0 by rw [h.gate_zero];exact h.a.hq.2))] with t l r
  exact ⟨l.le,r.le⟩

lemma other_raw : ∀ᶠ t in 𝓝 (0:ℝ), Raw (gateM e t) z (center e) e.r (moveIn e.u t) e.v := by
  have b := good_raw e h.b
  have c i : ContinuousAt (fun t => moveIn e.u t i) 0 := by cases i <;> simp [moveIn] <;> fun_prop
  have a : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, moveIn e.u t i ∈ Set.Ioo (-π) π ∧ moveIn e.u t i < e.v i := by
    rw [Filter.eventually_all]
    intro i
    have z : moveIn e.u 0 i = e.u i := by cases i <;> simp [moveIn]
    have w : e.u i < e.v i :=
      sub_pos.mp (pos_of_mul_pos_right (show 0 < e.r * (e.v i-e.u i) from h.reg i) e.hr)
    exact ((c i).eventually (isOpen_Ioo.mem_nhds (by dsimp only;rw [z];exact b.left i))).and
      ((c i).eventually (gt_mem_nhds (by dsimp only;rw [z];exact w)))
  filter_upwards [a] with t u
  exact ⟨b.hr,b.cut,fun i => (u i).1,b.right,fun i => (u i).2.le,moved_point e t,b.dst⟩

theorem moves (sz : Signed z) :
    ∀ᶠ t in 𝓝 (0:ℝ), Change d e (mo d e t).1 e.x (toll (gateM e t))
      (d.cost.rail false - 2*(midAng d+t)*mr d e t) (2*e.r*t) := by
  filter_upwards [h.raw,h.other_raw,h.gate_sign] with t l r g
  obtain ⟨f,fx,fr,fu,fv⟩ := raw_disk l (split_signed h.a.hp) g
  obtain ⟨b,bx,br,bu,bv⟩ := raw_disk r g sz
  refine ⟨gateM e t,f,b,fx,bx,rfl,?_,?_,?_,?_⟩
  · rw [h.a.ht]
    simp [DiskData.cost,fu,fv,mu,mv,upper_angle_eq_of_rail_zero d h.a.g h.a.ht]
  · simp [DiskData.cost,bu,bv,br,moveIn]
  · simp [DiskData.cost,fu,fv,fr,mu,mv,midAng];ring
  · simp [DiskData.cost,bu,bv,br,moveIn];ring

theorem impossible (sz : Signed z) (st : Stable d e) : False := by
  have f : d.cost.rail false = lenAt (toll p/2) (toll q/2) (midAng d) := by
    rw [lenAt,show rGeom (toll p/2) (toll q/2) (midAng d) = d.r from
      (upper_contact_r_eq_rGeom d h.a.hp h.a.hq h.a.g h.a.ht h.a.hb).symm]
    unfold midAng DiskData.cost;dsimp;ring
  have b := h.rc
  have le := st _ _ _ _ _ h.oc.fst continuousAt_const (gate_fee_cont e)
    (by fun_prop) (by fun_prop) (by rw [h.o0];rfl) rfl (by rw [h.gate_zero])
    (by rw [f,add_zero,mr,add_zero,h.k0];exact sub_self _) (by ring) (h.moves sz)
  have hp := half_toll_pos_of_splitGate h.a.hp
  have hq := half_toll_pos_of_splitGate h.a.hq
  have m := h.a.angles
  have ar := aGeom_pos hp hq m.1 m.2
  have am := aGeom_add_lt_pi hp hq m.1 m.2
  have u := rGeom_mul_sin_au hp hq m.1 m.2
  have v := rGeom_mul_sin_a hp hq m.1 m.2
  have rr : rGeom (toll p/2) (toll q/2) (midAng d) = d.r :=
    (upper_contact_r_eq_rGeom d h.a.hp h.a.hq h.a.g h.a.ht h.a.hb).symm
  rw [rr] at u v
  apply mixed_gain hp ar m.1 am h.a.g.1 u.symm v.symm h.k_sin.symm h.sep
  filter_upwards [le] with t ht
  rw [f] at ht
  unfold mr heightK at ht
  unfold lenAt at *
  linarith
#print axioms impossible
end Mixed

end
end DT.Turn

