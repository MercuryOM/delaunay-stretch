import Labeled20
open Real Set Filter Topology DT DT.Lean13K DT.Lean16H DT.CoverageLedger
open scoped RealInnerProductSpace Classical
namespace DT.Layer20
noncomputable section
open DT.Lean13E DT.Path19 DT.Anchored19

variable {D : RealConfigJointData} {A B : Part} {z : ℝ} {lag : ℕ}
lemma pos_of (U : Part) {h : P → ℝ} (a : assign U h) {x : P} (m : x ∈ ground U) :
    (x,h x) ∈ U := by
  obtain ⟨p,k,rfl⟩ := m
  rw [a p k]
  exact k

lemma step_agree {W : Set P} {j : ℕ} {f g : P → ℝ}
    (t : Tiles D W A (liftCopy D z j '' B)) (a : assign A f) (b : assign B g)
    {x : P} (m : x ∈ ground B) (n : simIter D.E D.k j x ∈ ground A) :
    f (simIter D.E D.k j x) = labelIter z D.k j (g x) :=
  (t _ (pos_of A a n) _ ⟨(x,g x),pos_of B b m,rfl⟩).coincide rfl
lemma zero_axis {f : P → ℝ} (a : assign A f) (u : atAxis A) (x : P) (m : x ∈ ground A) (e : x 0=0) :
    f x = 0 := u _ (pos_of A a m) e

set_option maxHeartbeats 500000 in
theorem Tests.labels (t : Tests D z A B lag) (ca : IsCompact A) (cb : IsCompact B)
    (ua : atAxis A) (ub : atAxis B) :
    ∃ h : P → ℝ, ContinuousOn h D.K ∧ assign A h ∧
      (∀ j, assign (liftCopy D z j '' B) h) ∧ selfScale D h ∧ MirrorLabels D h ∧
      h D.E = z ∧ h (mirrorX D.E) = -z := by
  obtain ⟨f,a,cf⟩ := labels_of_diagonal ca t.base
  obtain ⟨g,b,cg⟩ := labels_of_diagonal cb t.self_tpl
  have A0 := zero_axis a ua
  have B0 := zero_axis b ub
  have first := @step_agree D A B z D.K 0 f g (t.start 0 (by decide)) a b
  have next := @step_agree D A B z D.K 1 f g (t.start 1 (by decide)) a b
  have step0 (j : ℕ) (pj : j < 5) : Tiles D D.K B (liftCopy D z j '' B) := by
    simpa only [zero_add,lift_set_zero] using t.early 0 t.pos j pj
  have bb1 := @step_agree D B B z D.K 1 g g (step0 1 (by decide)) b b
  have bb2 := @step_agree D B B z D.K 2 g g (step0 2 (by decide)) b b
  simp only [t.a,t.b,simIter_zero,labelIter_zero,labelIter_one] at first next bb1 bb2 A0 B0 cf cg
  have aC : IsCompact D.Core := t.a ▸ ca.image continuous_fst
  have bC : IsCompact D.T0 := t.b ▸ cb.image continuous_fst
  have ab := r12k_annulus_disjoint_thresholds D.hk0 D.hk_hi D.hm0
  let L : SelfSimLabelSpec := {
    Core := D.Core, T0 := D.T0, E := D.E, k := D.k, P_star := z, hCore := f, hT0 := g,
    rCore := 33.4 * D.m, rMin := 1.35 * D.m, rMax := 987 * D.m,
    hk0 := D.hk0, hk1 := D.hk1, hEx_pos := by linarith [D.hEx],
    hCore_compact := aC, hT0_compact := bC, hCore_cont := cf, hT0_cont := cg,
    hrCore_pos := by linarith [D.hm0], hrMin_pos := by linarith [D.hm0],
    hCore_min := D.hCore_min, hT0_min := D.hT0_min, hT0_max := D.hT0_max,
    hgap_T0 := ab.1, hgap_Core := ab.2, hCore_x := D.hCore_x, hT0_x := D.hT0_x,
    hCore_T0 := fun _ n m => first m n,
    hCore_S1 := fun _ m n => next m n, hT0_S1 := fun _ m n => bb1 m n,
    hT0_S2 := fun _ m n => bb2 m n, hCore_axis := A0, hT0_axis := B0 }
  refine ⟨L.hF,L.hF_continuousOn,?_,?_,?_,?_,L.hF_at_ends⟩
  · intro p m
    have r : p.1 ∈ D.Core := t.a ▸ (show p.1 ∈ ground A from ⟨p,m,rfl⟩)
    exact (L.hF_on_Core r).trans (a _ m)
  · rintro j _ ⟨p,m,rfl⟩
    have r : p.1 ∈ D.T0 := t.b ▸ (show p.1 ∈ ground B from ⟨p,m,rfl⟩)
    exact (L.hF_on_layer j r).trans (congrArg (labelIter z D.k j) (b p m))
  · intro x hx y hy
    have stepF {p} (u : p ∈ rightPool D) : L.hF (D.g.f p) = labelStep z D.k (L.hF p) := by
      rw [show D.g.f p = simStep D.E D.k p from realSim_f _ _ _]
      exact L.hF_self_similar u
    rw [stepF hx,stepF hy]
    unfold labelStep
    rw [show z+D.k*(L.hF y-z)-(z+D.k*(L.hF x-z))=D.k*(L.hF y-L.hF x) by ring,
      abs_mul,abs_of_pos D.hk0]
  · intro p m q n
    rw [L.hF_antisymm m,L.hF_antisymm n,neg_sub_neg,abs_sub_comm]

def Piecewise (A : Part) := ∀ h, assign A h → Charted (ground A) h

theorem Tests.lower {U : ℝ} (t : Tests D z A B lag) (ca : IsCompact A) (cb : IsCompact B)
    (ua : atAxis A) (ub : atAxis B) (a : Piecewise A) (b : Piecewise B)
    (bd : BoundaryData D) (cal : z-(-z)=U*dist (mirrorX D.E) D.E) :
    Witnesses U ∧ (∀ u : ℝ, Universal u → U ≤ u) := by
  obtain ⟨h,cont,x,y,k,m,r,s⟩ := t.labels ca cb ua ub
  have core := a h x
  have tpl := b h (by simpa using y 0)
  rw [t.a] at core
  rw [t.b] at tpl
  exact from_templates bd (t.blocks x y) k m core tpl cont (by rw [r,s,cal])
#print axioms Tests.lower
end
end DT.Layer20
