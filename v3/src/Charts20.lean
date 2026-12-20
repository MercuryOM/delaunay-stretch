import RouteLimit20
import AllEdges20
import Lean15G_Regularity
open Real Set Filter Topology DT DT.Lean13K DT.Lean16H DT.CoverageLedger
open scoped RealInnerProductSpace Classical
namespace DT.Layer20
noncomputable section

open TopologicalSpace
namespace Charted
variable {A B K : Set P} {h : P → ℝ}
lemma countable (ha : A.Countable) : Charted A h := by
  intro c _
  refine ⟨A,countable_coe_iff.mpr ha,fun x => {x.val},?_,?_⟩
  · exact fun x m => ⟨⟨x,m⟩,rfl⟩
  · intro i x m y n
    rw [mem_singleton_iff] at m n
    simp [m,n]
lemma sub (hB : Charted B h) (s : A ⊆ B) : Charted A h := by
  intro c e
  obtain ⟨ι,u,V,v,k⟩ := hB c e
  exact ⟨ι,u,V,fun _ m => v _ (s m),k⟩
lemma union (ha : Charted A h) (hb : Charted B h) : Charted (A ∪ B) h := by
  intro c e
  obtain ⟨ι,u,V,v,k⟩ := ha c e
  obtain ⟨κ,t,W,w,p⟩ := hb c e
  let z : ι ⊕ κ → Set P := Sum.elim V W
  refine ⟨ι ⊕ κ,inferInstance,z,?_,?_⟩
  · rintro x (a|b)
    · obtain ⟨i,m⟩ := v x a; exact ⟨.inl i,m⟩
    · obtain ⟨i,m⟩ := w x b; exact ⟨.inr i,m⟩
  · rintro (i|j)
    · exact k i
    · exact p j
lemma iUnion {ι : Type} [Countable ι] {W : ι → Set P} (hw : ∀ i, Charted (W i) h) :
    Charted (⋃ i, W i) h := by
  intro c e
  choose κ z v cov lip using fun i => hw i c e
  let (i : ι) : Countable (κ i) := z i
  refine ⟨Σ i, κ i,inferInstance,fun a => v a.1 a.2,?_,fun a => lip a.1 a.2⟩
  intro x m
  obtain ⟨i,m⟩ := mem_iUnion.mp m
  obtain ⟨j,t⟩ := cov i x m
  exact ⟨⟨i,j⟩,t⟩

lemma regular (a : Regular K A h) (s : A.Countable) : Charted K h := by
  have c1 : Charted (K \ A) h := by
    intro c e
    let good := {V ∈ countableBasis P | ∀ x ∈ K ∩ V, ∀ y ∈ K ∩ V, h y - h x ≤ c * dist x y}
    have cg : good.Countable := (countable_countableBasis P).mono fun _ m => m.1
    refine ⟨good,countable_coe_iff.mpr cg, fun V => K ∩ V.val,?_,fun V => V.property.2⟩
    intro p m
    obtain ⟨W,n,w⟩ := a p m.1 m.2 (c-1) (by linarith)
    obtain ⟨V,hV,v,sub⟩ := (isBasis_countableBasis P).mem_nhds_iff.mp n
    have g : V ∈ good := by
      refine ⟨hV,?_⟩
      intro x u y k
      simpa only [show 1+(c-1)=c by ring] using w _ u.1 _ k.1 (sub u.2) (sub k.2)
    exact ⟨⟨V,g⟩,m.1,v⟩
  exact (c1.union (countable s)).sub (by intro x m; by_cases r : x ∈ A;exact Or.inr r;exact Or.inl ⟨m,r⟩)

lemma copy {k : ℝ} {f : P → P} (a : Charted K h) (kp : 0 ≤ k)
    (d : ∀ x y, dist (f x) (f y) = k*dist x y)
    (labels : ∀ x ∈ K, ∀ y ∈ K, |h (f y)-h (f x)|=k*|h y-h x|) : Charted (f '' K) h := by
  intro c e
  obtain ⟨ι,u,V,v,k'⟩ := a c e
  refine ⟨ι,u,fun i => f '' (K ∩ V i),?_,?_⟩
  · rintro _ ⟨x,m,rfl⟩;obtain ⟨i,p⟩ := v x m;exact ⟨i,x,⟨m,p⟩,rfl⟩
  · rintro i _ ⟨x,⟨mx,vx⟩,rfl⟩ _ ⟨y,⟨my,vy⟩,rfl⟩
    apply le_trans (le_abs_self _)
    rw [labels x mx y my,d,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ kp
    exact abs_sub_le_iff.mpr ⟨k' _ _ vx _ vy,(k' _ _ vy _ vx).trans_eq (by rw [dist_comm])⟩
end Charted

lemma full_charted {D : RealConfigJointData} {h : P → ℝ}
    (k : selfScale D h) (m : MirrorLabels D h)
    (core : Charted D.Core h) (tpl : Charted D.T0 h) : Charted D.K h := by
  have layerwise : ∀ i, Charted (layer D i) h := by
    intro i
    induction i with
    | zero => rw [zero]; exact tpl
    | succ i ih =>
      rw [step]
      apply ih.copy D.hk0.le
      · exact fun x y => D.g.scale x y
      exact fun _ a _ b => k _ (inside D i a) _ (inside D i b)
  have r : Charted (rightArm D.Core D.T0 D.E D.k) h :=
    (core.union (Charted.iUnion layerwise)).union (Charted.countable (countable_singleton D.E))
  exact r.union (r.copy (k:=1) zero_le_one (f:=mirrorX)
    (fun x y => by rw [mirrorX_dist,one_mul])
    (fun x a y b => by rw [one_mul];exact m _ (Or.inl a) _ (Or.inl b)))
#print axioms full_charted
end
end DT.Layer20
