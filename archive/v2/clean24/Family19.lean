import Quadratic19
import Transfer19
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
namespace DT.Path19
noncomputable section
open DT.Anchored19
open DT.Transfer19

def us := Icc ULoR UHiR
def times (X : ℝ) := Icc (-X) (-0.283:ℝ)
def coreI := Icc (-0.40:ℝ) (-0.283)
structure Central (U X : ℝ) (x : ℝ → ℝ) : Prop where
  u : UIv.mem U
  hx : X ∈ Ioo (0:ℝ) 1
  eq : cos X = X
  ix : x (-X) ∈ Ioo (0.875 : ℝ) 0.879
  init : profile U x (-X) = U*sin X-1
  ode : ∀ z ∈ times X, HasDerivAt x (DT.odeR U z (x z)) z
variable {U X z : ℝ} {x : ℝ → ℝ}
lemma us_nonempty : ULoR ≤ UHiR := by norm_num [ULoR,UHiR,ULoZ,UHiZ,SR,S]
lemma is_wide (u : UIv.mem U) : U ∈ Icc UWideLo UWideHi := by
  norm_num [Iv.mem,UIv,ULoZ,UHiZ,SR,S] at u
  unfold UWideLo UWideHi
  exact ⟨by linarith [u.1],by linarith [u.2]⟩
lemma family_exists (hx : X ∈ Ioo (0:ℝ) 1) (eq : cos X = X) :
    ∃ f : ℝ → ℝ → ℝ, ∀ u ∈ us, Central u X (f u) := by
  have k : ∀ u ∈ us, ∃ x, Central u X x := by
    intro u hu
    obtain ⟨Y,y,s,hy,e,_,r,k,_,lo,hi,st,d,_⟩ := ode_x_tight_enclosure_from_barrier (U:=u) hu
    obtain rfl := dottie_X_eq_of_spec hx eq hy e
    subst y
    exact ⟨s.x,hu,hx,eq,r,k,fun z h => d z ⟨by linarith [h.1],by linarith [h.2]⟩⟩
  choose! f hf using k
  exact ⟨f,hf⟩
lemma Central.tube (a : Central U X x) (m : z ∈ times X) : x z ∈ DT.admissibleSlice z :=
  ode_x_mem_admissibleSlice_of_ode a.u a.hx a.eq a.ix a.init rfl a.ode z m
lemma in_time (hx : X ∈ Ioo (0:ℝ) 1) (eq : cos X = X) : coreI ⊆ times X := by
  intro z m
  exact ⟨by linarith [(DT.dottie_X_bounds hx eq).1,m.1], m.2⟩
lemma in_tube_time (hx : X ∈ Ioo (0:ℝ) 1) (eq : cos X = X) :
    times X ⊆ Icc (-0.75:ℝ) (-0.28) := by
  intro z m
  exact ⟨by linarith [(DT.dottie_X_bounds hx eq).2,m.1],by linarith [m.2]⟩
lemma tube_range {z y : ℝ} (h : y ∈ DT.admissibleSlice z) :
    0 ≤ y ∧ y < 1 := ⟨le_trans (le_max_of_le_left (by norm_num)) h.1,by linarith [h.2]⟩
def LocalJet (U : ℝ) (x : ℝ → ℝ) := ∀ z ∈ coreI,
    HasDerivAt (profile U x) (D1 U x z) z ∧ HasDerivAt (D1 U x) (D2 U x z) z
lemma Central.jet (a : Central U X x) : LocalJet U x := by
  intro z m
  have h := in_time a.hx a.eq m
  obtain ⟨l,r⟩ := tube_range (a.tube h)
  have p : 0 < 1-(x z)^2 := by nlinarith
  have d := DT.odeDen_le_neg_on_admissibleTube (UIv_subset_tube a.u)
    (in_tube_time a.hx a.eq h) (a.tube h)
  have nz : DT.odeDen U z (x z) ≠ 0 := by linarith
  exact ⟨hasDerivAt_odeK0_along_ODE p nz (a.ode z h),hasDerivAt_odeD0_along_ODE p nz (a.ode z h)⟩
lemma central_from_outer (u : UIv.mem U) (hx : X ∈ Ioo (0:ℝ) 1) (eq : cos X=X)
    (a : Trajectory U x) (ix : x (-X) ∈ Ioo (0.875 : ℝ) 0.879)
    (i : profile U x (-X) = U*sin X-1) : Central U X x := by
  refine ⟨u,hx,eq,ix,i,fun z m => a.ode z ?_⟩
  have h := in_tube_time hx eq m
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

end
end DT.Path19

