import Block26
import Mathlib.Topology.TietzeExtension
open Real Set Filter Topology Metric DT
open scoped RealInnerProductSpace Classical
namespace DT.GP26
noncomputable section
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1800000

open DT.Lean13K DT.Layer20
variable {D : RealConfigJointData} {i j : Idx} {x y : P}
variable {T : ℕ → Mesh} {p q : P} {j' : ℕ → ℕ} {u v : ℕ → P}

def ambient (D : RealConfigJointData) (T : ℕ → Mesh) : Set P :=
  D.K ∪ (⋃ n, ↑(T n).sites)
lemma inside (D : RealConfigJointData) (T : ℕ → Mesh) (n : ℕ) :
    ∀ x ∈ (T n).sites, x ∈ ambient D T :=
  fun _ k => Or.inr (mem_iUnion.mpr ⟨n,k⟩)

lemma ambient_compact (b : BoundaryData D) (f : ∀ n, Frame D n (T n)) :
    IsCompact (ambient D T) := by
  rw [isCompact_iff_finite_subcover]
  intro ι U o v
  have q : D.K ⊆ ⋃ i, U i := fun _ k => v (Or.inl k)
  obtain ⟨A,s⟩ := (compactK b).elim_finite_subcover U o q
  have u : IsOpen (⋃ i ∈ A, U i) := isOpen_iUnion fun i => isOpen_iUnion fun _ => o i
  obtain ⟨ε,e,r⟩ := (compactK b).exists_thickening_subset_open u s
  obtain ⟨N,hN⟩ := eventually_atTop.1 (radius_lim.eventually (gt_mem_nhds e))
  let L := (Finset.range N).biUnion (fun n => (T n).sites)
  have k : (L:Set P) ⊆ ambient D T := by
    intro z hz
    obtain ⟨n,_,a⟩ := Finset.mem_biUnion.mp hz
    exact inside D T _ z a
  obtain ⟨B,t⟩ := L.finite_toSet.isCompact.elim_finite_subcover U o (k.trans v)
  refine ⟨A ∪ B,?_⟩
  have sub {C : Finset ι} (h : C ⊆ A ∪ B) : (⋃ i ∈ C, U i) ⊆ ⋃ i ∈ A ∪ B, U i := by
    intro z hz
    obtain ⟨i,ic,wi⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion₂.mpr ⟨i,h ic,wi⟩
  have sA := sub (Finset.subset_union_left (s₁:=A) (s₂:=B))
  have sB := sub (Finset.subset_union_right (s₁:=A) (s₂:=B))
  rintro z (l|l)
  · exact sA (s l)
  obtain ⟨n,k⟩ := mem_iUnion.mp l
  rcases lt_or_ge n N with a|a
  · exact sB (t (Finset.mem_biUnion.mpr ⟨n,Finset.mem_range.mpr a,k⟩))
  obtain ⟨y,d,m⟩ := (f n).close z k
  exact sA (r (mem_thickening_iff.mpr ⟨y,d,m.trans (hN n a)⟩))

lemma extend {h : P → ℝ} (b : BoundaryData D) (cts : ContinuousOn h D.K) :
    ∃ H : P → ℝ, Continuous H ∧ EqOn H h D.K := by
  let g : C(D.K,ℝ) := ⟨_,cts.restrict⟩
  obtain ⟨H,k⟩ := ContinuousMap.exists_restrict_eq (compactK b).isClosed g
  exact ⟨H,H.continuous,fun x hx => DFunLike.congr_fun k ⟨x,hx⟩⟩

lemma ambient_charted {h H : P → ℝ} (T : ℕ → Mesh)
    (c : Charted D.K h) (d : EqOn H h D.K) : Charted (ambient D T) H := by
  apply Charted.union _ (Charted.iUnion (fun n => Charted.countable (T n).sites.finite_toSet.countable))
  intro a p
  obtain ⟨ι,m,V,v,k⟩ := c a p
  refine ⟨ι,m,fun i => D.K ∩ V i,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi⟩ := v z hz
    exact ⟨i,hz,hi⟩
  intro i x hx y hy
  rw [d hx.1,d hy.1]
  exact k _ _ hx.2 _ hy.2
#print axioms ambient_compact
#print axioms extend
#print axioms ambient_charted

end
end DT.GP26

