import Selection19
import Calibrated19
import Tree19
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
namespace DT.Path19
noncomputable section
open DT.Anchored19
open DT.Transfer19

variable {U X G B : ℝ} {x y : ℝ → ℝ}

lemma Central.unique (a : Central U X x) (b : Central U X y) : EqOn x y (times X) := by
  have start := (DT.existsUnique_central_x0 (UIv_subset_wide a.u) a.hx a.eq).unique
    ⟨a.ix,a.init⟩ ⟨b.ix,b.init⟩
  have m := DT.dottie_X_bounds a.hx a.eq
  exact DT.odeR_unique_on_admissibleTube (UIv_subset_tube a.u) (in_tube_time a.hx a.eq)
    (show -X ∈ times X from ⟨le_rfl,by linarith [m.1]⟩)
    (fun z h => (a.ode z h).continuousAt.continuousWithinAt)
    (fun z h => (a.ode z h).hasDerivWithinAt) (fun _ h => a.tube h)
    (fun z h => (b.ode z h).continuousAt.continuousWithinAt)
    (fun z h => (b.ode z h).hasDerivWithinAt) (fun _ h => b.tube h) start

lemma Selected.transfer (a : Selected U X x G B) (b : Central U X y) : Selected U X y G B := by
  have e : EqOn x y coreI := fun _ m => a.a.unique b (in_time b.hx b.eq m)
  have r := hOf_mem_Icc_of_box a.stat.1 a.stat.2.1
  refine ⟨b,rootTableCore_transfer_of_eqOn e a.stat,?_⟩
  have k := a.zero
  unfold M KF F_0 profile at k ⊢
  rw [e (g_mem_Icc_of_box a.stat.1),e (show hOf G B ∈ coreI from ⟨r.1,by linarith [r.2]⟩)] at k
  exact k

def Exterior (U : ℝ) (K : ℝ → ℝ) :=
  ∀ b α z w : ℝ, 2/100 ≤ b → b ≤ π/2 → 0 < α → α < b →
    α + sin α = b - sin b → z+w = -(b-α) → z ∈ ZDom → w ∈ ZOutDom →
    (z,b) ∉ Q →
    F_0 U K b z + (38/10)*sin b * max 0 (-763/1000-z) ≥ F_0 U K α w

lemma Selected.far (a : Selected U X x G B) (out : Exterior U (profile U x)) : Far U (profile U x) := by
  intro b α z w l r s t root angle zm wm
  by_cases h : (z,b) ∈ Q
  · have f := a.unique_min (g:=z) (b:=b) h.1 h.2
    have c := switchA_spec (Ioo_subset_Icc_self (b_range h.2))
    have e : α = switchA b := add_sin_strictMonoOn.injOn ⟨s.le,by linarith [pi_pos]⟩
      ⟨c.1.1,by linarith [c.1.2,pi_gt_three]⟩ (root.trans c.2.symm)
    have j : w = hOf z b := by unfold hOf; linarith
    rw [e,j]
    have sb := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ b by linarith) (by linarith [pi_pos])
    exact le_trans (sub_nonneg.mp f.1) (le_add_of_nonneg_right (by positivity))
  exact out b α z w l r s t root angle zm wm h

structure Remaining (U X : ℝ) (x : ℝ → ℝ) : Prop where
  traj : Trajectory U x
  ix : x (-X) ∈ Ioo (0.875:ℝ) 0.879
  init : profile U x (-X) = U*sin X-1
  gap : ∀ z ∈ ZDom, 1+U*sin z+4/1000 ≤ profile U x z
  cap : ∀ z ∈ ZOutDom, profile U x z ≤ 3
  seam : Seam U (profile U x)
  edges : Edges U (profile U x)
  out : Exterior U (profile U x)
  central : CentralTest U X x
  mix : MixCheck U (profile U x)

theorem selected_upper (sel : Selected U X x G B) (r : Remaining U X y)
    (test : DT.Fast19.test = true) (cj : CJ UOut) (base : BaseSwitch UOut X) :
    Selected U X y G B ∧ DT.Universal U := by
  have a := sel.a
  have u := is_wide a.u
  have e := sel.transfer (central_from_outer a.u a.hx a.eq r.traj r.ix r.init)
  have le : UOut ≤ U := le_trans (by norm_num [UOut,UWideLo]) u.1
  exact ⟨e,finite_upper u a.hx.1 a.hx.2 a.eq r.traj r.init r.gap r.cap
    (DT.Fast19.box_of_test test) (cj_mono le cj) r.seam r.edges (e.far r.out)
    r.central r.mix (base_mono le base)⟩

theorem round19 (hx : X ∈ Ioo (0:ℝ) 1) (eq : cos X = X)
    (lo : left_sign X) (hi : right_sign X)
    (test : DT.Fast19.test = true) (cj : CJ UOut) (base : BaseSwitch UOut X)
    (rest : ∀ u f g b, Selected u X f g b → ∃ y, Remaining u X y) :
    ∃ (U : ℝ) (x : ℝ → ℝ) (G B : ℝ), U ∈ Ioo ULoR UHiR ∧ Selected U X x G B ∧ DT.Universal U := by
  obtain ⟨u,f,g,b,m,s⟩ := select_parameter hx eq lo hi
  obtain ⟨y,r⟩ := rest u f g b s
  exact ⟨u,y,g,b,m,selected_upper s r test cj base⟩

#print axioms round19
#print axioms select_parameter
#print axioms valley_lower
#print axioms window_verified
#print axioms exact_end
#print axioms DT.Fast19.box_of_test
#check round19
#check selected_upper
#check select_parameter
#check DT.Universal
#print DT.Universal
#print Remaining
#print Selected
#print left_sign
#print right_sign

end
end DT.Path19

