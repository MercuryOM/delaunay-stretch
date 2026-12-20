import ShortSwitch
import Lean19M
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
namespace DT.Path19
noncomputable section

def D1 (U : ℝ) (x : ℝ → ℝ) := fun z => prop3OdeD0 U z (x z)
def D2 (U : ℝ) (x : ℝ → ℝ) := fun z => prop3OdeH0 U z (x z)

variable {U X : ℝ} {x : ℝ → ℝ}
lemma jet (a : Trajectory U x) {z : ℝ} (m : z ∈ boxI) :
    HasDerivAt (profile U x) (D1 U x z) z ∧ HasDerivAt (D1 U x) (D2 U x z) z := by
  obtain ⟨l,r⟩ := a.range z m
  have h : 0 < 1-(x z)^2 := by nlinarith
  exact ⟨hasDerivAt_odeK0_along_ODE h (a.den z m).ne (a.ode z m),
    hasDerivAt_odeD0_along_ODE h (a.den z m).ne (a.ode z m)⟩

theorem exact_end (wide : U ∈ Icc UWideLo UWideHi)
    (hx : 0<X) (hx' : X<1) (eq : cos X=X) (traj : Trajectory U x)
    (x0 : 0 < x (-X)) (i : profile U x (-X) = U*sin X - 1) :
    ∃ δ : ℝ, 0 < δ ∧ prop3A X + δ ≤ prop3A X + prop3Rad ∧
      ∀ a ∈ Ioc (prop3A X) (prop3A X + δ), prop3Phi U (profile U x) prop3Slope X a < 0 := by
  obtain ⟨l,r⟩ := DT.Lean17J.dottie_X_bounds hx hx' eq
  have m : -X ∈ Ioo (-891/1000:ℝ) (592/1000) := ⟨by linarith,by linarith⟩
  have far : ∀ᶠ z in 𝓝 (-X), z ∈ boxI := Filter.mem_of_superset (isOpen_Ioo.mem_nhds m) Ioo_subset_Icc_self
  have mid : -X ∈ boxI := Ioo_subset_Icc_self m
  have k := (traj.range _ mid).2
  have hh := prop3PhiPP_at_A_neg_of_ODE (K1:=D1 U x) (K2:=D2 U x)
    wide hx hx' eq x0 k (traj.den _ mid) i i rfl rfl
  have co : ContinuousAt (D2 U x) (-X) := by
    have c := (traj.ode _ mid).continuousAt
    have p : 0 < 1-(x (-X))^2 := by nlinarith
    unfold D2 prop3OdeH0
    refine ContinuousAt.div (f:=fun z => (2-(x z)^2)*U*x z*cos z-1) (g:=fun z => (√(1-(x z)^2))^3) ?_ ?_ ?_
    · fun_prop
    · exact ((continuous_sqrt.continuousAt.comp (continuousAt_const.sub (c.pow 2))).pow 3)
    · exact pow_ne_zero 3 (sqrt_pos.mpr p).ne'
  exact prop3Phi_neg_near_A_of_continuous hx hx' eq i
    (far.mono (fun _ u => (jet traj u).1)) (far.mono (fun _ u => (jet traj u).2)) co (by linarith)

def CentralTest (U X : ℝ) (x : ℝ → ℝ) :=
  ∃ b ∈ Icc (prop3A X) (prop3A X + prop3Rad),
    (∀ a ∈ Icc (prop3A X) b,
      prop3PhiPP U (profile U x) (D1 U x) (D2 U x) prop3Slope X a ≤ 0) ∧
    (∀ a ∈ Icc b (prop3A X + prop3Rad), prop3Phi U (profile U x) prop3Slope X a ≤ 0)

set_option maxHeartbeats 800000 in
theorem prop_three (hx : 0<X) (hx' : X<1) (eq : cos X=X) (traj : Trajectory U x)
    (i : profile U x (-X) = U*sin X-1) (c : CentralTest U X x) :
    Property3 U X (profile U x) := by
  obtain ⟨b,⟨l,r⟩,d,t⟩ := c
  have j {z : ℝ} (m : z ∈ Icc (-763/1000:ℝ) 0) : z ∈ boxI := by
    unfold boxI;exact ⟨by linarith [m.1],by linarith [m.2]⟩
  have good {a : ℝ} (ha : a ∈ Icc (prop3A X) b) := prop3_angles_in_no_kink_dom hx hx' eq
    (show a ∈ Icc (prop3A X) (prop3A X+prop3Rad) from ⟨ha.1,ha.2.trans r⟩)
  have u := prop3Phi_nonpos_of_split hx hx' eq i l r
    (fun _ h => (jet traj (j (good h).1)).1) (fun _ h => (jet traj (j (good h).1)).2)
    (fun _ h => (jet traj (j (good h).2)).1) (fun _ h => (jet traj (j (good h).2)).2) d t
  intro a α ha hb hα hπ root
  have m : a ∈ Icc (prop3A X) (prop3A X+prop3Rad) := ⟨ha,hb⟩
  obtain ⟨s,ee⟩ := prop3Alpha_spec (Ioo_subset_Icc_self (prop3_dom_subset hx hx' eq m))
  have same : α = prop3Alpha a := add_sin_strictMonoOn.injOn
    ⟨hα.le,hπ.le⟩ ⟨by linarith [s.1],by linarith [s.2,pi_gt_three]⟩ (root.trans ee.symm)
  subst α
  simpa only [prop3Phi,prop3G,prop3H,prop3Slope,prop3A,neg_mul] using u a m

theorem finite_upper (wide : U ∈ Icc UWideLo UWideHi) (hx : 0<X) (hx' : X<1)
    (eq : cos X=X) (traj : Trajectory U x) (i : profile U x (-X) = U*sin X-1)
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
  exact upper19 u wide.1 hi hx hx' eq traj box cj seam edges
    (prop_two (by linarith [pi_pos]) hi gap cap far)
    (prop_three hx hx' eq traj i central) mix base (window_verified wide.1 hx hx' eq)
#print axioms exact_end
#print axioms finite_upper
#check finite_upper

end
end DT.Path19

