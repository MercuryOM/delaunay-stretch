import Direction19
import Transfer19
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
namespace DT.Path19
noncomputable section
open DT.Anchored19

open DT.Transfer19
variable {U X g b G B : ℝ} {x : ℝ → ℝ}

lemma Central.root (a : Central U X x) :
    ∃ G B, rootTableCore U x G B := by
  obtain ⟨u,hx,eq,ix,i,ode⟩ := a
  obtain ⟨Y,y,s,G,B,hy,cy,_,r,k,_,lo,hi,start,d,_,_,_,_,core⟩ :=
    root_table_existsUnique_and_tight u
  obtain ⟨rfl,rfl⟩ := central_X_x0_eq_of_spec (UIv_subset_wide u) hx eq hy cy ix i r k
  have m := DT.dottie_X_bounds hx eq
  have s1 : ∀ z ∈ Icc (-X) (-0.283:ℝ), HasDerivAt s.x (DT.odeR U z (s.x z)) z :=
    fun z h => d z ⟨by linarith [h.1],by linarith [h.2]⟩
  have s2 : ∀ z ∈ Icc (-X) (-0.283:ℝ), HasDerivAt x (DT.odeR U z (x z)) z :=
    ode
  have t1 := ode_x_mem_admissibleSlice_of_ode u hx eq ix i start s1
  have t2 := ode_x_mem_admissibleSlice_of_ode u hx eq ix i (rfl : x (-X) = x (-X)) s2
  have same : EqOn s.x x (Icc (-X) (-0.283:ℝ)) :=
    DT.odeR_unique_on_admissibleTube (UIv_subset_tube u)
      (fun z h => ⟨by linarith [h.1,m.2],by linarith [h.2]⟩)
      (show -X ∈ Icc (-X) (-0.283:ℝ) from ⟨le_rfl,by linarith [m.1]⟩)
      (fun z h => (s1 z h).continuousAt.continuousWithinAt)
      (fun z h => (s1 z h).hasDerivWithinAt) t1
      (fun z h => (s2 z h).continuousAt.continuousWithinAt)
      (fun z h => (s2 z h).hasDerivWithinAt) t2 start
  exact ⟨G,B,rootTableCore_transfer_of_eqOn
    (x₁:=s.x) (fun {z} h => same ⟨by linarith [h.1,m.1],h.2⟩) core⟩

lemma b_range (m : bBIv.mem b) : b ∈ Ioo (0.70 : ℝ) 0.72 := by
  unfold Iv.mem bBIv BBZ RBOXZ SR S at m
  norm_num at m
  exact ⟨by linarith [m.1],by linarith [m.2]⟩

lemma valley_taylor (a : LocalJet U x) {G₀ B₀ : ℝ} (c : rootTableCore U x G₀ B₀)
    (k : gBIv.mem G) (l : bBIv.mem B) (r : gBIv.mem g) (s : bBIv.mem b) :
    M U x G B + MD U x (g-G) (b-B) G B + (0.0005:ℝ)*((g-G)^2+(b-B)^2)/2 ≤ M U x g b := by
  let f := fun t : ℝ => G + t*(g-G)
  let j := fun t : ℝ => B + t*(b-B)
  let p := g-G
  let q := b-B
  have h : ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun z => M U x (f z) (j z)) (MD U x p q (f t) (j t)) t ∧
      HasDerivAt (fun z => MD U x p q (f z) (j z)) (MDD U x p q (f t) (j t)) t ∧
      (0.0005:ℝ)*(p^2+q^2) ≤ MDD U x p q (f t) (j t) := by
    intro t ht
    have df : HasDerivAt f p t := (((hasDerivAt_id' t).mul_const p).const_add G).congr_deriv (by ring)
    have dj : HasDerivAt j q t := (((hasDerivAt_id' t).mul_const q).const_add B).congr_deriv (by ring)
    have x1 : gBIv.mem (f t) := along_mem k r ht
    have x2 : bBIv.mem (j t) := along_mem l s ht
    have m := g_mem_Icc_of_box x1
    have n := hOf_mem_Icc_of_box x1 x2
    have m1 : f t ∈ coreI := ⟨by linarith [m.1],by linarith [m.2]⟩
    have m2 : hOf (f t) (j t) ∈ coreI := ⟨by linarith [n.1],by linarith [n.2]⟩
    have e := m_jet (g:=f) (b:=j) a m1 m2 (b_range x2) df dj
    obtain ⟨d,w⟩ := c.2.2.2.2.2.2.2.1 _ _ x1 x2
    exact ⟨e.1,e.2,hess_bound d w p q⟩
  have e := taylor_lower (f:=fun z => M U x (f z) (j z))
    (d:=fun z => MD U x p q (f z) (j z)) (e:=fun z => MDD U x p q (f z) (j z)) h
  simpa [f,j,p,q] using e

theorem valley_lower (a : LocalJet U x) (c : rootTableCore U x G B)
    (r : gBIv.mem g) (s : bBIv.mem b) :
    M U x G B + 0.00025*((g-G)^2+(b-B)^2) ≤ M U x g b := by
  have h := valley_taylor a c c.1 c.2.1 r s
  simp only [MD,c.2.2.1,c.2.2.2.1] at h
  linarith
#print axioms Central.root
#print axioms valley_lower

end
end DT.Path19

