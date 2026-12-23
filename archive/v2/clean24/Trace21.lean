import Shift21
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
namespace DT.Path19
noncomputable section


structure TraceZ (U : ℝ) (x : ℝ → ℝ) : Prop where
  cts : ContinuousOn x ZDom
  ode : ∀ z ∈ interior ZDom, HasDerivAt x (DT.odeR U z (x z)) z
  range : ∀ z ∈ ZDom, x z ∈ Ico (0:ℝ) 1
  den : ∀ z ∈ ZDom, DT.odeDen U z (x z) < 0

variable {U X : ℝ} {x : ℝ → ℝ}
lemma TraceZ.ct (a : TraceZ U x) : ContinuousOn (profile U x) ZDom := by
  have c := a.cts
  unfold profile DT.odeK0
  refine ContinuousOn.div
    (f:=fun z : ℝ => 1-2*x z^2 + U*(x z^3*cos z+(1-x z^2)*sin z))
    (g:=fun z : ℝ => (√(1-x z^2))^3) (by fun_prop)
    ((continuous_sqrt.comp_continuousOn (continuousOn_const.sub (c.pow 2))).pow 3) ?_
  intro z hz
  obtain ⟨v,w⟩ := a.range _ hz
  exact pow_ne_zero 3 (sqrt_pos.mpr (by nlinarith : 0 < 1-x z^2)).ne'

lemma TraceZ.jet (a : TraceZ U x) {z : ℝ} (m : z ∈ interior ZDom) :
    HasDerivAt (profile U x) (D1 U x z) z ∧ HasDerivAt (D1 U x) (D2 U x z) z := by
  have n : z ∈ ZDom := interior_subset m
  obtain ⟨l,r⟩ := a.range z n
  have h : 0 < 1-(x z)^2 := by nlinarith
  exact ⟨hasDerivAt_odeK0_along_ODE h (a.den z n).ne (a.ode z m),
    hasDerivAt_odeD0_along_ODE h (a.den z n).ne (a.ode z m)⟩

lemma TraceZ.deriv (a : TraceZ U x) {z : ℝ} (m : z ∈ interior ZDom) :
    HasDerivAt (profile U x) (-b0Deriv U z (x z)) z := by
  rw [show -b0Deriv U z (x z) = D1 U x z by unfold D1 b0Deriv prop3OdeD0;ring]
  exact (a.jet m).1

def GapZ (U : ℝ) (x : ℝ → ℝ) := ∀ z ∈ ZDom, 1+U*sin z+4/1000 ≤ profile U x z
def CapZ (U : ℝ) (x : ℝ → ℝ) := ∀ z ∈ ZOutDom, profile U x z ≤ 3

lemma TraceZ.prop_one (a : TraceZ U x) (u : UWideLo ≤ U) (lo : 0 ≤ U) (hi : U ≤ 16/10)
    (gap : GapZ U x) : P1Z U (profile U x) := by
  intro b c g h p q r l m e
  apply DT.CurveH.prop1_F_0_mono_convex (K0':=fun z => -b0Deriv U z (x z))
    (convex_Icc _ _) p q r e l m a.ct
  · exact fun _ z => a.deriv z
  intro z hz t ht
  have k : z ∈ ZDom := interior_subset hz
  have h1 : z ∈ Icc (-891/1000:ℝ) (891/1000) := ⟨by linarith [k.1],by linarith [k.2]⟩
  have lead : 0 ≤ 2 + U*sin z := by nlinarith [mul_le_mul_of_nonneg_left (neg_one_le_sin z) lo]
  exact b0_tangent_dom_of_odeK0 lead (a.range z k) (a.den z k) (odeDen_at_one_neg_paper u h1)
    (by change 1+U*sin z ≤ profile U x z; linarith [gap z k]) t ht

lemma TraceZ.cts_shift (a : TraceZ U x) : Cts (profile U x) := by
  intro g hm
  apply a.ct.mono
  intro z hz
  change gLo ≤ g ∧ g ≤ gHi at hm
  unfold gLo gHi at hm
  change g-qMax ≤ z ∧ z ≤ g+qMax at hz
  unfold qMax at hz
  exact ⟨by linarith [hm.1,hz.1],by linarith [hm.2,hz.2]⟩

theorem prop_threeZ (hx : 0<X) (hx' : X<1) (eq : cos X=X) (traj : TraceZ U x)
    (i : profile U x (-X) = U*sin X-1) (c : CentralTest U X x) :
    Property3 U X (profile U x) := by
  obtain ⟨b,⟨l,r⟩,d,t⟩ := c
  have j {z : ℝ} (m : z ∈ Icc (-763/1000:ℝ) 0) : z ∈ interior ZDom := by
    rw [ZDom, interior_Icc];exact ⟨by linarith [m.1],by linarith [m.2]⟩
  have good {a : ℝ} (ha : a ∈ Icc (prop3A X) b) := prop3_angles_in_no_kink_dom hx hx' eq
    (show a ∈ Icc (prop3A X) (prop3A X+prop3Rad) from ⟨ha.1,ha.2.trans r⟩)
  have u := prop3Phi_nonpos_of_split hx hx' eq i l r
    (fun _ h => (traj.jet (j (good h).1)).1) (fun _ h => (traj.jet (j (good h).1)).2)
    (fun _ h => (traj.jet (j (good h).2)).1) (fun _ h => (traj.jet (j (good h).2)).2) d t
  intro a α ha hb hα hπ root
  have m : a ∈ Icc (prop3A X) (prop3A X+prop3Rad) := ⟨ha,hb⟩
  obtain ⟨s,ee⟩ := prop3Alpha_spec (Ioo_subset_Icc_self (prop3_dom_subset hx hx' eq m))
  have same : α = prop3Alpha a := add_sin_strictMonoOn.injOn
    ⟨hα.le,hπ.le⟩ ⟨by linarith [s.1],by linarith [s.2,pi_gt_three]⟩ (root.trans ee.symm)
  subst α
  simpa only [prop3Phi,prop3G,prop3H,prop3Slope,prop3A,neg_mul] using u a m

theorem upperZ (low : π/2 ≤ U) (u : UWideLo ≤ U) (hi : U ≤ 16/10)
    (hx : 0<X) (hx' : X<1) (dot : cos X=X)
    (traj : TraceZ U x) (gap : GapZ U x)
    (box : DerivativeBox) (cj : CJ U)
    (seam : Seam U (profile U x)) (edges : Edges U (profile U x))
    (p2 : Prop2 U (profile U x)) (p3 : Property3 U X (profile U x))
    (mix : MixCheck U (profile U x)) (base : BaseSwitch U X)
    (win : WindowCheck U X) : DT.Universal U := by
  have lo : 0 ≤ U := by linarith [pi_pos]
  have ct := traj.cts_shift
  exact upper_of_boxes low seam box (disk_tests
    (same_mainZ lo hi box cj ct seam edges (traj.prop_one u lo hi gap))
    (contact_main lo hi hx hx' dot ct seam p2 p3 mix base win))
theorem finite_upperZ (wide : U ∈ Icc UWideLo UWideHi) (hx : 0<X) (hx' : X<1)
    (eq : cos X=X) (traj : TraceZ U x) (i : profile U x (-X) = U*sin X-1)
    (gap : ∀ z ∈ ZDom, 1+U*sin z+4/1000 ≤ profile U x z)
    (cap : ∀ z ∈ ZOutDom, profile U x z ≤ 3)
    (box : DerivativeBox) (cj : CJ U)
    (seam : Seam U (profile U x)) (edges : Edges U (profile U x))
    (far : Far U (profile U x)) (central : CentralTest U X x)
    (mix : MixCheck U (profile U x)) (base : BaseSwitch U X) :
    DT.Universal U := by
  have v := wide
  unfold UWideLo UWideHi at v
  have u : π/2 ≤ U := by linarith [v.1,Real.pi_lt_d20]
  have hi : U ≤ 16/10 := by linarith [v.2]
  exact upperZ u wide.1 hi hx hx' eq traj gap box cj seam edges
    (prop_two (by linarith [pi_pos]) hi gap cap far)
    (prop_threeZ hx hx' eq traj i central) mix base (window_verified wide.1 hx hx' eq)

#print axioms finite_upperZ
end
end DT.Path19
