import Bounds20
open Real Set Filter Topology DT DT.Lean13K DT.Lean16H DT.CoverageLedger
open scoped RealInnerProductSpace Classical
namespace DT.Layer20
noncomputable section
open DT.Lean13E DT.Path19 DT.Anchored19
open DT.Lean20M

variable {A B : Part} {h : P → ℝ}
lemma assign.left (t : assign (A∪B) h) : assign A h := fun _ m => t _ (.inl m)
lemma assign.right (t : assign (A∪B) h) : assign B h := fun _ m => t _ (.inr m)
@[simp] lemma ground_union : ground (A∪B) = ground A ∪ ground B := image_union _ _ _
@[simp] lemma ground_graph {α : Type} {I : Set α} {f : α → P} {v : α → ℝ} :
    ground (graphPart I f v) = f '' I := by unfold ground graphPart;rw [image_image]
lemma graph_label {α : Type} {I : Set α} {f : α → P} {v : α → ℝ} (a : assign (graphPart I f v) h)
    (t : α) (u : t ∈ I) : h (f t) = v t := a _ ⟨t,u,rfl⟩

structure Well (A : Part) : Prop where
  c : IsCompact A
  w : Piecewise A
lemma Well.union (a : Well A) (b : Well B) : Well (A ∪ B) := by
  refine ⟨a.c.union b.c,fun h m => ?_⟩
  rw [ground_union]
  exact (a.w h m.left).union (b.w h m.right)
lemma Well.countable (c : IsCompact A) (a : A.Countable) : Well A :=
  ⟨c,fun _ _ => Charted.countable (a.image _)⟩
lemma Well.finite (a : A.Finite) : Well A := Well.countable a.isCompact a.countable
lemma Well.ground_compact (a : Well A) : IsCompact (ground A) := a.c.image continuous_fst

lemma ray_well (q : Site) (θ w : ℝ) (s : ℕ → ℝ) (hw : 0<w)
    (stable : ∀ i ≥ 45, s i = s 45) : Well (ray q θ w s) := by
  apply Well.countable _ ((countable_range _).insert _)
  have t1 := guardRayPt_tendsto q.1 θ hw (show (1:ℝ) < 1.18 by norm_num)
  have a : Tendsto (fun i : ℕ => ((1.18:ℝ)^i)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (r:=(1.18:ℝ)⁻¹) (by norm_num) (by norm_num))
  have t2 : Tendsto (fun i => (guard q θ w s i).2) atTop (𝓝 q.2) := by
    have l := (((a.const_mul w).mul_const (s 45)).const_add q.2)
    simp only [mul_zero,zero_mul,add_zero] at l
    apply l.congr'
    filter_upwards [eventually_ge_atTop 45] with i hi
    simp only [guard,stable i hi]
  exact (show Tendsto (guard q θ w s) atTop (𝓝 q) from t1.prodMk_nhds t2).isCompact_insert_range

namespace Plan
variable (p : Plan)
lemma rep_well (i : ℕ) (a : Well A) : Well (p.rep i '' A) := by
  have w : Continuous (p.rep i) :=
    ((continuous_simIter p.E p.k i).comp continuous_fst).prodMk
      ((continuous_labelIter p.L p.k i).comp continuous_snd)
  have kp : 0 < p.k^i := pow_pos p.ideal.k.1 _
  refine ⟨a.c.image w,?_⟩
  intro h m c e
  let f (x : P) := (h (p.pt i x)-p.L)/(p.k^i)+p.L
  have asn : assign A f := by
    intro x hx
    have v : h (p.pt i x.1) = labelIter p.L p.k i x.2 := m _ ⟨x,hx,rfl⟩
    unfold f
    rw [v]
    unfold labelIter
    field_simp
    <;> ring
  obtain ⟨ι,ci,V,cov,k⟩ := a.w f asn c e
  refine ⟨ι,ci,fun j => p.pt i '' V j,?_,?_⟩
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    obtain ⟨j,hj⟩ := cov x.1 ⟨x,hx,rfl⟩
    exact ⟨j,x.1,hj,rfl⟩
  · rintro j _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    have l := k j x hx y hy
    change _ ≤ c*dist (simIter p.E p.k i x) (simIter p.E p.k i y)
    rw [simIter_dist (show 0 ≤ p.k from p.ideal.k.1.le)]
    unfold f at l
    field_simp at l
    linarith

lemma center_well : Well p.central := by
  refine ⟨isCompact_Icc.image_of_continuousOn ((centralArcPt_continuous p.X).continuousOn.prodMk
    (show ContinuousOn (centralArcLabel p.X) _ by unfold centralArcLabel; fun_prop)),?_⟩
  intro h u
  unfold central at u ⊢
  rw [ground_graph]
  exact Charted.regular (Lean15G.regular_centralArc_right p.pars.hX_pos p.pars.hX_width
    (graph_label u)) (by simp)
lemma rails_well {a : ℝ} (lt : p.s.lo < a) : Well (p.upper a) ∧ Well (p.lower a) := by
  have sub : Icc a p.G ⊆ Ioo p.s.lo p.s.hi :=
    fun z hz => ⟨lt.trans_le hz.1,hz.2.trans_lt p.pars.hhi⟩
  have rail {σ : ℝ} (hp : σ^2=1) : ContinuousOn (p.s.rail σ) (Icc a p.G) :=
    fun z m => (p.s.hasDerivAt_rail hp (Ioo_subset_Icc_self (sub m))).continuousAt.continuousWithinAt
  have arc (σ : ℝ) : ContinuousOn (p.s.arcLen σ (-p.X)) (Icc a p.G) :=
    fun z m => (p.s.hasDerivAt_arcLen p.pars.hX_mem (sub m)).continuousAt.continuousWithinAt
  constructor
  · refine ⟨isCompact_Icc.image_of_continuousOn ((rail (σ:=1) (by norm_num)).prodMk
      (continuousOn_const.add (arc 1))),?_⟩
    intro h u
    unfold upper at u ⊢
    rw [ground_graph]
    exact Charted.regular (Lean15G.regular_strip_top_actual p.s lt p.pars.hhi
      p.pars.hX_mem (graph_label u)) (by simp)
  · refine ⟨isCompact_Icc.image_of_continuousOn ((rail (σ:=-1) (by norm_num)).prodMk (arc (-1))),?_⟩
    intro h u
    unfold lower at u ⊢
    rw [ground_graph]
    exact Charted.regular (Lean15G.regular_strip_bot_actual p.s lt p.pars.hhi
      p.pars.hX_mem (graph_label u)) (by simp)
end Plan
end
end DT.Layer20
