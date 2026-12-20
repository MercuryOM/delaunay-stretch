import Well20
import Lean14C_CoreGuards
open Real Set Filter Topology DT DT.Lean13K DT.Lean16H DT.CoverageLedger
open scoped RealInnerProductSpace Classical
namespace DT.Layer20
noncomputable section
open DT.Lean13E DT.Path19 DT.Anchored19
open DT.Lean20M

lemma ground_one (z : Site) : ground {z} = {z.1} := image_singleton
lemma ground_ray (q : Site) (θ w : ℝ) (σ : ℕ → ℝ) :
    ground (ray q θ w σ) = guardRaySet q.1 θ w 1.18 := by
  unfold ground ray guardRaySet
  rw [image_insert_eq,singleton_union]
  congr 1
  ext z
  constructor
  · rintro ⟨_,⟨n,rfl⟩,e⟩; exact ⟨n,e⟩
  · rintro ⟨n,rfl⟩;exact ⟨_,⟨n,rfl⟩,rfl⟩
namespace Plan
variable (p : Plan)
lemma base_corner : centralZ = zCorner := by
  ext i
  fin_cases i <;> simp [centralZ,vec2,zCorner]
lemma main_axis : atAxis p.primary := by
  rintro _ ((⟨t,m,rfl⟩|⟨g,m,rfl⟩)|⟨g,m,rfl⟩) e
  · have k := ((ideal_centralArc_axis p.pars.hX_pos p.pars.hX_width m).2.mp e)
    change centralArcLabel p.X t = 0
    simp [centralArcLabel,k]
  · exact ((ideal_rail_top_x_strictMono p.ideal).2 g m).ne' e |>.elim
  · have k := ((ideal_rail_bot_x_strictMono p.ideal).2 g m).2.mp e
    change p.v g = 0
    simp [v,labelBot,k]
lemma central_ground : ground p.central = cArc p.X '' Icc 0 1 := by
  unfold central;rw [ground_graph]
  exact congrArg (fun f => f '' Icc (0:ℝ) 1) (funext (centralArcPt_eq_cArc p.X))
lemma corners_in : insert zCorner (cArc p.X '' Icc 0 1) ⊆ p.Core := by
  unfold Core head primary
  rw [ground_union,ground_union,ground_union,p.central_ground]
  rintro z (rfl|n)
  · left;right
    unfold lower
    rw [ground_graph]
    exact ⟨-p.X,⟨le_rfl,p.pars.hXG⟩,p.ideal.bot.trans base_corner⟩
  exact .inl (.inl (.inl n))

lemma guards_core (n : ℕ) : Axial p.Core (Zheight n) := by
  apply Lean14C.hguards_core_of_ZRay_subset _ n
  unfold Core head outer rz
  simp only [ground_union,ground_ray]
  exact fun z hz => Or.inr (Or.inl (Or.inl (Or.inl (Or.inl hz))))

lemma front_empty : CircleEmptyWithBoundary 0 1 (insert zCorner (cArc p.X '' Icc 0 1)) (ground p.primary) := by
  have pointwise : ∀ z ∈ ground p.primary,
      1 < dist (0:P) z ∨ (1 = dist (0:P) z ∧ z ∈ insert zCorner (cArc p.X '' Icc 0 1)) := by
    unfold primary central upper lower
    simp only [ground_union,ground_graph,dist_zero_left]
    rintro _ ((⟨t,m,rfl⟩|⟨g,m,rfl⟩)|⟨g,m,rfl⟩)
    · exact Or.inr ⟨(norm_unitVec _).symm,Or.inr ⟨t,m,(centralArcPt_eq_cArc p.X t).symm⟩⟩
    · rcases m.1.eq_or_lt with rfl|l
      · right
        refine ⟨(Lean20N.top_rail_norm_at_start p.ideal).symm,Or.inr ⟨1,by simp,?_⟩⟩
        rw [p.ideal.top,← centralArcPt_eq_cArc]
        simp [centralArcPt,centralC]
      · exact Or.inl (Lean20N.top_rail_norm_gt_one p.ideal ⟨l,m.2⟩)
    · rcases m.1.eq_or_lt with rfl|l
      · exact Or.inr ⟨(Lean20N.bot_rail_norm_at_start p.ideal).symm,Or.inl (p.ideal.bot.trans base_corner)⟩
      exact Or.inl (Lean20N.bot_rail_norm_gt_one p.ideal ⟨l,m.2⟩)
  exact ⟨fun z hz => (pointwise z hz).elim (·.le) (fun w => w.1.le),
    fun z hz k => (pointwise z hz).resolve_left k.symm.not_lt |>.2⟩

lemma tip_eq : p.face.atAngle p.tip = p.T := by
  change p.T - p.R • unitVec p.tip + p.R • unitVec p.tip = _
  exact sub_add_cancel _ _
lemma low_eq : p.face.atAngle p.low = p.bot := by
  have a := p.s.x_pos p.pars.hG_mem
  have b := p.s.hx_hi _ p.pars.hG_mem
  have k := switch_entry_B_eq (O:=p.s.O) (r:=p.s.r) (ξ:=p.s.x) (G:=p.G)
    p.pars.hsinB_pos.ne' ⟨by linarith,by linarith⟩
  rw [← p.s.rail_top_eq_stripTop,← p.s.rail_bot_eq_stripBot] at k
  exact k
lemma high_eq : p.face.atAngle p.high = p.W := rfl
lemma unit_ground : p.T0 = p.arc ∪ ground p.second ∪ ground p.inner := by
  unfold T0 unit arc arcTarget turn
  rw [ground_union,ground_union,ground_union,ground_graph,ground_one,p.tip_eq,union_comm _ ({_}:Set P),singleton_union]
  rfl
lemma ends_subset : p.ends ⊆ p.arc := by
  have k := p.corners.1.le
  rintro z (rfl|rfl|h)
  · exact .inr ⟨p.low,⟨le_rfl,k⟩,rfl⟩
  · exact .inr ⟨p.high,⟨k,le_rfl⟩,rfl⟩
  exact .inl h

lemma main_zero (h : p.touch 0 (ground p.central)) : p.touch 0 (ground p.primary) := by
  have a : ∀ z ∈ ground p.primary, p.R ≤ dist p.O z ∧ (dist p.O z = p.R → z ∈ p.ends) := by
    unfold touch apexes pt at h
    rw [pow_zero,one_mul,simIter_zero,simIter_zero_image] at h
    unfold primary upper lower
    rw [ground_union,ground_union,ground_graph,ground_graph]
    rintro z ((d|⟨g,m,rfl⟩)|⟨g,m,rfl⟩)
    · exact ⟨h.1 z d,h.2 z d⟩
    · have q := Lean20O.ideal_switch0_empty_iff p.ideal (σ:=1) (by norm_num) m
      rw [dist_comm]
      refine ⟨q.1,fun t => ?_⟩
      rw [q.2.mp t]
      exact Or.inr (Or.inr p.tip_eq.symm)
    · have q := Lean20O.ideal_switch0_empty_iff p.ideal (σ:=-1) (by norm_num) m
      rw [dist_comm]
      refine ⟨q.1,fun t => ?_⟩
      rw [q.2.mp t]
      exact Or.inl p.low_eq.symm
  unfold touch apexes pt
  rw [pow_zero,one_mul,simIter_zero,simIter_zero_image]
  exact ⟨fun z k => (a z k).1,fun z k => (a z k).2⟩
end Plan
end
end DT.Layer20
