import Pieces20
open Real Set Filter Topology DT DT.Lean13K DT.Lean16H DT.CoverageLedger
open scoped RealInnerProductSpace Classical
namespace DT.Layer20
noncomputable section
open DT.Lean13E DT.Path19 DT.Anchored19
open DT.Lean20M

namespace Plan
variable (p : Plan)
lemma turn_well : Well p.turn := by
  have ctr : Continuous (switchArcPt p.O p.R) := by
    have u : Continuous DT.unitVec := continuous_iff_continuousAt.mpr fun x => (hasDerivAt_unitVec x).continuousAt
    exact (continuous_const (y:=p.O)).add (u.const_smul p.R)
  have ct : Continuous (switchArcLabel (p.v p.G) p.R p.G p.B) := by
    unfold switchArcLabel
    fun_prop
  refine ⟨isCompact_Icc.image (ctr.prodMk ct),?_⟩
  intro h a
  unfold turn at a ⊢
  rw [ground_graph]
  have i := p.pars
  have xp := p.s.x_pos i.hG_mem
  have xm : p.s.x p.G ∈ Icc (-1:ℝ) 1 := ⟨by linarith,by linarith [p.s.hx_hi _ i.hG_mem]⟩
  unfold O swO at a ⊢
  rw [p.s.rail_top_eq_stripTop] at a ⊢
  exact Charted.regular
    (Lean15G.regular_switchArc_actual (O:=p.s.O) (r:=p.s.r) (ξ:=p.s.x)
      (hB:=p.v p.G) i.hH_eq i.hB_pos i.hB_lt_pi2 i.hα_pos xm
      (p.s.hr_pos _ i.hG_mem) xp (graph_label a)) (by simp)
lemma well_primary : Well p.primary := by
  obtain ⟨u,v⟩ := p.rails_well p.pars.hlo
  exact (p.center_well.union u).union v
lemma well_second : Well p.second := by
  obtain ⟨u,v⟩ := p.rails_well (a:=p.H) (p.pars.hlo.trans_le p.pars.hXH)
  exact p.rep_well 1 (u.union v)
lemma well_outer (mp : 0 < p.m) : Well p.outer := by
  have z : Well rz := ray_well _ _ _ _ (by norm_num) (by simp)
  have c : Well p.rc := ray_well _ _ _ _ (by norm_num) (by intro i k;unfold coeffC;rw [min_eq_right k,min_self])
  have b : Well p.rb := ray_well _ _ _ _ (by norm_num) (by intro i k;unfold coeffB;rw [min_eq_right k,min_self])
  have t : Well p.rt := ray_well _ _ _ _ (by norm_num) (by intro i k;unfold coeffT;rw [min_eq_right k,min_self])
  have kp : 0 < p.k := p.ideal.k.1
  have u : Well p.ru := ray_well _ _ _ _ (by positivity) (by intro i k;unfold coeffU;rw [min_eq_right k,min_self])
  exact (((z.union c).union b).union t).union u
lemma well_inner (mp : 0 < p.m) : Well p.inner := by
  have a : Well p.rw0 := ray_well _ _ _ _ (by positivity) (by intro i k;unfold coeffW0;rw [min_eq_right k,min_self])
  have b : Well p.rp0 := ray_well _ _ _ _ (by positivity) (by intro i k;unfold coeffP0;rw [min_eq_right k,min_self])
  have c : Well p.rr0 := ray_well _ _ _ _ (by positivity) (by intro i k;unfold coeffR0;rw [min_eq_right k,min_self])
  exact ((a.union b).union c).union (Well.finite (finite_range _))
lemma head_unit (mp : 0 < p.m) : Well p.head ∧ Well p.unit :=
  ⟨p.well_primary.union (p.well_outer mp), ((p.turn_well.union (Well.finite (finite_singleton _))).union
    p.well_second).union (p.well_inner mp)⟩
#print axioms head_unit
end Plan
end
end DT.Layer20
