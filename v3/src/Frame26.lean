import Separate26
open Real Set Filter Topology Metric DT
open scoped RealInnerProductSpace Classical
namespace DT.GP26
noncomputable section
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1800000

open DT.Lean13K DT.Layer20
variable {D : RealConfigJointData} {i j : Idx} {x y : P}

abbrev radius (n : ℕ) : ℝ := 1/((n:ℝ)+1)
lemma radius_pos (n : ℕ) : 0 < radius n := by unfold radius;positivity
lemma radius_lim : Tendsto radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
def active (n : ℕ) : Finset Idx :=
  insert .center (((Finset.range n).image RealConfigIdx.right) ∪ ((Finset.range n).image RealConfigIdx.left))
lemma activates (i : Idx) : ∀ᶠ n in atTop, i ∈ active n := by
  cases i with
  | center => exact Eventually.of_forall (fun n => Finset.mem_insert_self ..)
  | right j =>
    filter_upwards [eventually_gt_atTop j] with n h
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr h)))
  | left j =>
    filter_upwards [eventually_gt_atTop j] with n h
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr h)))

lemma compactK (b : BoundaryData D) : IsCompact D.K :=
  isCompact_fullConfig b.hCore_compact b.hT0_compact D.hk0 D.hk1 D.hm0 (by norm_num : (0:ℝ) ≤ 987) D.hT0_max
lemma right_terminal (D : RealConfigJointData) : D.E ∈ D.K := Or.inl (Or.inr rfl)
lemma left_terminal (D : RealConfigJointData) : mirrorX D.E ∈ D.K := mirrorX_mem_K D (right_terminal D)

lemma finite_approx (b : BoundaryData D) (I : Finset Idx) {ε : ℝ} (e : 0 < ε) :
    ∃ S : Finset P, (S:Set P) ⊆ D.K ∧ D.E ∈ S ∧ mirrorX D.E ∈ S ∧
      (∀ x ∈ D.K, ∃ z ∈ S, dist x z < ε) ∧
      (∀ i ∈ I, tip D i ∈ S ∧ ∀ x ∈ circle D i, ∃ z ∈ S, Rim D i z ∧ dist x z < ε) := by
  have k := (compactK b).totallyBounded
  obtain ⟨A,hA,hK⟩ := Lean20K.exists_finite_net_subset k e
  choose U sub close using fun i => Lean20K.exists_finite_net_subset (k.subset (subset_K b i)) e
  let S := insert D.E (insert (mirrorX D.E) (A ∪ (I.image (tip D)) ∪ I.biUnion U))
  refine ⟨S,?_,by simp [S],by simp [S],?_,?_⟩
  · intro x hx
    simp only [S,Finset.mem_coe,Finset.mem_insert,Finset.mem_union,Finset.mem_image,Finset.mem_biUnion] at hx
    rcases hx with rfl|rfl|(l|⟨i,_,rfl⟩)|⟨i,_,m⟩
    · exact right_terminal _
    · exact left_terminal _
    · exact hA l
    · exact subset_K b i (tip_mem D i)
    exact subset_K b i (sub i m)
  · intro x hx
    obtain ⟨z,k,m⟩ := hK x hx
    exact ⟨z,by simp [S,k],m⟩
  intro i hi
  refine ⟨by simp only [S, Finset.mem_insert, Finset.mem_union];exact Or.inr (Or.inr (Or.inl (Or.inr (Finset.mem_image_of_mem _ hi)))),?_⟩
  intro x hx
  obtain ⟨z,k,m⟩ := close i x hx
  have a : z ∈ I.biUnion U := Finset.mem_biUnion.mpr ⟨i,hi,k⟩
  exact ⟨z,by simp [S,a],on_rim (sub i k),m⟩

structure Frame (D : RealConfigJointData) (n : ℕ) (T : Mesh) : Prop where
  gen : General T.sites
  ends : mirrorX D.E ∈ T.sites ∧ D.E ∈ T.sites
  close : ∀ x ∈ T.sites, ∃ z ∈ D.K, dist x z < radius n
  dense : ∀ z ∈ D.K, ∃ x ∈ T.sites, dist x z < 2*radius n
  guard : ∀ i ∈ active n, ∀ z ∈ circle D i, radius n ≤ dist z (tip D i) →
    ∃ x y, dist x (tip D i) < radius n ∧ dist y z < 2*radius n ∧ T.edge x y

lemma frame (b : BoundaryData D) (n : ℕ) : ∃ T : Mesh, Frame D n T := by
  obtain ⟨S,v,rt,lt,c,d⟩ := finite_approx b (active n) (radius_pos n)
  obtain ⟨T,f,p,g,r,l,s,k⟩ := protect (separated b) v (active n) (radius_pos n)
  have m : ∀ x ∈ S, f x ∈ T.sites := fun x hx => p.symm ▸ Finset.mem_image_of_mem _ hx
  refine ⟨T,g,⟨l ▸ m _ lt,r ▸ m _ rt⟩,?_,?_,?_⟩
  · intro x hx
    rw [p] at hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨y,v hy,s _ hy⟩
  · intro z hz
    obtain ⟨x,hx,dx⟩ := c z hz
    exact ⟨f x,m _ hx,by linarith [s _ hx,dist_triangle (f x) x z,dist_comm x z]⟩
  intro i hi z hz h
  obtain ⟨a,w⟩ := d i hi
  obtain ⟨u,hu,ru,du⟩ := w z hz
  have ne : u ≠ tip D i := fun p => h.not_gt (p ▸ du)
  exact ⟨_,_,s _ a,by linarith [s _ hu,dist_triangle (f u) u z,dist_comm u z],k i hi a u hu ru ne⟩
#print axioms frame

end
end DT.GP26

