import Contact
open DelaunayLean.Section6 DT.UpperRedTeam DT.Lean15K DT.Lean16E Real Filter Topology DT.Ladder DT.Lean17E DT.Penalty
namespace DT.Turn
noncomputable section

variable {p q : Sites} {d : DiskData p q}
namespace Touch

theorem bill (h : Touch d) (t : ℝ) :
    charge (trimArc d.cost false (dropAt d t)) (radiusAt d t) (uAt d t) (vAt d t) := by
  intro i
  have rad := upper_contact_r_eq_rGeom d h.hp h.hq h.g h.ht h.hb
  cases i
  · simp only [trimArc,ite_true,dropAt,DiskData.cost,uAt,vAt,Bool.false_eq_true,ite_false,midAng]
    rw [← rad]
    ring
  · simp [trimArc,h.ht,vAt,uAt,upper_angle_eq_of_rail_zero d h.g h.ht]

theorem raw_ev (h : Touch d) :
    ∀ᶠ t in 𝓝 (0:ℝ), Raw p (spin (ofP (p true)) (-t) q) (oAt d t) (radiusAt d t) (uAt d t) (vAt d t) := by
  have z := good_raw d h.g
  have l : ∀ᶠ t in 𝓝 (0:ℝ), Inner (uAt d t) := by
    unfold Inner
    rw [Filter.eventually_all]
    exact fun i => (h.uc i).eventually (isOpen_Ioo.mem_nhds (by simpa [h.uu] using z.left i))
  have r : ∀ᶠ t in 𝓝 (0:ℝ), Inner (vAt d t) := by
    unfold Inner
    rw [Filter.eventually_all]
    exact fun i => (h.vc i).eventually (isOpen_Ioo.mem_nhds (by simpa [h.vv] using z.right i))
  have small : ∀ᶠ t in 𝓝 (0:ℝ), midAng d-t ∈ Set.Ioo 0 π :=
    (show ContinuousAt (fun t : ℝ => midAng d - t) 0 by fun_prop).eventually
      (isOpen_Ioo.mem_nhds (by simpa using h.angles))
  have cr := h.oc.snd.abs.eventually_lt h.rcont
    (show |(oAt d 0).2| < radiusAt d 0 by rw [h.oo,h.rad0];exact z.cut)
  have tv := upper_angle_eq_of_rail_zero d h.g h.ht
  filter_upwards [l,r,small,cr] with t lt rt sm c
  refine ⟨(abs_nonneg _).trans_lt c,c,lt,rt,?_,?_,?_⟩
  · intro i; cases i
    · have a := sm.1
      unfold midAng at a
      simp only [uAt,vAt,Bool.false_eq_true,ite_false];linarith
    · simp [uAt,vAt,tv]
  · intro i; cases i
    · exact h.botL sm
    · exact anchor_top _ _ _
  · intro i; cases i
    · exact h.botR sm
    · have eq : vAt d t true = uAt d t true := by simp [vAt,uAt,tv]
      rw [eq]
      have w : ofP (spin (ofP (p true)) (-t) q true) = ofP (p true) := by
        simp [spin, upper_site_eq_of_rail_zero d h.g h.ht,rotAround,rot2]
      rw [w]
      exact anchor_top _ _ _

def patch (h : Touch d) : Patch d (hingeTop p) (fun t => trimArc d.cost false (dropAt d t)) where
  o := oAt d
  r := radiusAt d
  u := uAt d
  v := vAt d
  c0 := h.oo
  r0 := h.rad0
  u0 := h.uu
  v0 := h.vv
  co := h.oc
  cr := h.rcont
  cu := h.uc
  cv := h.vc
  law := h.raw_ev.mono fun t a => ⟨a,h.bill t,rfl⟩

theorem possible {xs ys : List Step} {U : ℝ} (h : Touch d)
    (c : Cut xs ys d) (mn : Minimal (xs ++ d.cost::ys).length U)
    (bad : U < price (xs ++ d.cost::ys))
    (sl : advance d.cost (finish xs (flat 0)) false < finish xs (flat 0) false + d.cost.rail false) :
    ∃ δ D : ℝ, 0 < δ ∧
      advance d.cost (finish xs (flat 0)) false + δ ≤ finish xs (flat 0) false + d.cost.rail false ∧
      Fits (xs ++ trimArc d.cost false δ::ys) D ∧ D ≤ 1 := by
  have f := sweep_fit c h.patch mn bad (fun _ => 0) continuousAt_const rfl
  have t := turn_single (ofP (p true)) h.hp.1
  have room := eventually_arcLen_drop_mem_Ioo (half_toll_pos_of_splitGate h.hp)
    (half_toll_pos_of_splitGate h.hq) h.angles (sub_pos.mpr sl)
  obtain ⟨a,dlt,⟨pos,small⟩,ff⟩ := (t.and (room.and (f.filter_mono nhdsWithin_le_nhds))).exists
  have b := (lt_sub_iff_add_lt.mp (show dropAt d a < _ from small))
  refine ⟨dropAt d a,_,pos,by linarith,ff ?_,dlt.le⟩
  refine edit_price xs ys d.cost (trimArc d.cost false (dropAt d a)) 0 dist_nonneg rfl ?_
  intro i
  cases i
  · simp only [trimArc,ite_true];linarith
  · simp only [trimArc,Bool.true_eq_false,ite_false,add_zero]
    exact (tight _ d.cost dist_nonneg).2 true
#print axioms possible
end Touch

end
end DT.Turn

