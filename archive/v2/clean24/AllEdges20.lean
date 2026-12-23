import Levels20
open Real Set Filter Topology DT DT.Lean13K DT.Lean16H DT.CoverageLedger
open scoped RealInnerProductSpace Classical
namespace DT.Layer20
noncomputable section

def MirrorLabels (D : RealConfigJointData) (h : P → ℝ) :=
  ∀ x ∈ D.K, ∀ y ∈ D.K, |h (mirrorX y) - h (mirrorX x)| = |h y - h x|
variable {D : RealConfigJointData} {h : P → ℝ}
lemma left_check (f : FiniteBands D h) (k : selfScale D h) (m : MirrorLabels D h) :
    CellOK D.K (leftTag D) h (left D.K) (left D.K) := by
  rw [← mirrorX_image_right]
  rintro _ ⟨p,a,rfl⟩ _ ⟨q,b,rfl⟩ s v c e
  rw [mirrorX_dist, m p a.1 q b.1] at e
  rw [← WindowMirror.mirror_f_eq_mirrorX p,← WindowMirror.mirror_f_eq_mirrorX q] at c
  obtain ⟨l,w,cc⟩ := support_pull_preimage WindowMirror.mirror c
  have sub : D.K ⊆ WindowMirror.mirror.f ⁻¹' D.K := by
    intro z hz
    change WindowMirror.mirror.f z ∈ D.K
    rw [WindowMirror.mirror_f_eq_mirrorX]
    exact mirrorX_mem_K D hz
  exact rightTag_mirror D p q (right_check f k p a q b l w (shrink_support cc sub) e)

theorem all_long {T : ℕ → Mesh} (f : FiniteBands D h) (k : selfScale D h) (m : MirrorLabels D h)
    (center : Center T D.K) (comp : IsCompact D.K)
    (sub : ∀ n, ∀ z ∈ (T n).sites, z ∈ D.K) (dense : Sample T D.K)
    (sp : ∀ idx : RealConfigIdx, Spokes T (D.F idx) (D.l idx) (D.r idx) (D.apex idx)) :
    Long T h := by
  intro j hj x y p q edge xp yq ne
  have pk := comp.isClosed.mem_of_tendsto xp (Eventually.of_forall
    (fun n => sub _ _ ((T (j n)).ends (edge n)).1))
  have qk := comp.isClosed.mem_of_tendsto yq (Eventually.of_forall
    (fun n => sub _ _ ((T (j n)).ends (edge n)).2.1))
  obtain ⟨s,v,supp⟩ := limit_support dense hj edge xp yq
  by_contra! gap
  have same := common_side center dense hj edge xp yq pk qk
  apply barrier_excludes hj edge xp yq
  have e := gap.trans_le (le_abs_self _)
  rcases mul_nonneg_iff.mp same with ⟨a,b⟩|⟨a,b⟩
  · exact rightTag_fan_of_spokes D sp p q (right_check f k p ⟨pk,a⟩ q ⟨qk,b⟩ s v supp e)
  · exact leftTag_fan_of_spokes D sp p q (left_check f k m p ⟨pk,a⟩ q ⟨qk,b⟩ s v supp e)
#print axioms all_long
end
end DT.Layer20
