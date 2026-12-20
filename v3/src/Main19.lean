import Switch19
import Lean19G
import Curve19H
import Anchored19
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
namespace DT.Path19
noncomputable section

def profile (U : ℝ) (x : ℝ → ℝ) (z : ℝ) := DT.odeK0 U z (x z)
structure Trajectory (U : ℝ) (x : ℝ → ℝ) : Prop where
  ode : ∀ z ∈ boxI, HasDerivAt x (DT.odeR U z (x z)) z
  range : ∀ z ∈ boxI, x z ∈ Ico (0:ℝ) 1
  den : ∀ z ∈ boxI, DT.odeDen U z (x z) < 0
  intercept : ∀ z ∈ boxI, 1+U*sin z ≤ profile U x z

variable {U X : ℝ} {x : ℝ → ℝ}
lemma profile_deriv (a : Trajectory U x) {z : ℝ} (m : z ∈ boxI) :
    HasDerivAt (profile U x) (-b0Deriv U z (x z)) z := by
  have e : -b0Deriv U z (x z) = DT.Anchored19.odeD0 U z (x z) := by
    unfold b0Deriv DT.Anchored19.odeD0;ring
  obtain ⟨l,r⟩ := a.range z m
  rw [e]
  exact DT.Anchored19.hasDerivAt_odeK0_along_ODE (by nlinarith) (a.den z m).ne (a.ode z m)

lemma trajectory_cts (a : Trajectory U x) : ContinuousOn (profile U x) boxI :=
  fun _ h => (profile_deriv a h).continuousAt.continuousWithinAt
lemma cts_shift (a : Trajectory U x) : Cts (profile U x) := by
  intro g hm
  apply (trajectory_cts a).mono
  intro z hz
  change gLo ≤ g ∧ g ≤ gHi at hm
  unfold gLo gHi at hm
  change g-qMax ≤ z ∧ z ≤ g+qMax at hz
  unfold qMax at hz
  exact ⟨by linarith [hm.1,hz.1],by linarith [hm.2,hz.2]⟩

lemma prop_one (a : Trajectory U x) (u : UWideLo ≤ U) (lo : 0 ≤ U) (hi : U ≤ 16/10) :
    P1 U (profile U x) := by
  intro b c g h p q r l m e
  apply DT.CurveH.prop1_F_0_mono_convex (K0':=fun z => -b0Deriv U z (x z))
    (convex_Icc _ _) p q r e l m (trajectory_cts a)
  · exact fun _ z => profile_deriv a (interior_subset z)
  intro z hz t ht
  have k : z ∈ boxI := interior_subset hz
  have h1 : z ∈ Icc (-891/1000:ℝ) (891/1000) := ⟨k.1,k.2.trans (by norm_num)⟩
  have lead : 0 ≤ 2 + U*sin z := by nlinarith [mul_le_mul_of_nonneg_left (neg_one_le_sin z) lo]
  exact b0_tangent_dom_of_odeK0 lead (a.range z k) (a.den z k) (odeDen_at_one_neg_paper u h1)
    (a.intercept z k) t ht

theorem upper19 (low : π/2 ≤ U) (u : UWideLo ≤ U) (hi : U ≤ 16/10)
    (hx : 0<X) (hx' : X<1) (dot : cos X=X)
    (traj : Trajectory U x)
    (box : DerivativeBox) (cj : CJ U)
    (seam : Seam U (profile U x)) (edges : Edges U (profile U x))
    (p2 : Prop2 U (profile U x)) (p3 : Property3 U X (profile U x))
    (mix : MixCheck U (profile U x)) (base : BaseSwitch U X)
    (win : WindowCheck U X) : DT.Universal U := by
  have lo : 0 ≤ U := by linarith [pi_pos]
  have ct := cts_shift traj
  exact upper_of_boxes low seam box (disk_tests
    (same_main lo hi box cj ct seam edges (prop_one traj u lo hi))
    (contact_main lo hi hx hx' dot ct seam p2 p3 mix base win))
#print axioms upper19
#check upper19

end
end DT.Path19

