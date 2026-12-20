import Shift26
open Real Set Filter Topology Metric DT
open scoped RealInnerProductSpace Classical
namespace DT.GP26
noncomputable section
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1800000

open DT.Lean13K DT.Layer20
variable {D : RealConfigJointData} {i j : Idx} {x y : P}

def Armed (D : RealConfigJointData) (I : Finset Idx) (S : Finset P) (f : P → P) :=
  ∀ i ∈ I, ∀ z ∈ S, Rim D i z → z ≠ tip D i → Strict S f (tip D i) z

variable {S : Finset P} {I : Finset Idx} {ε : ℝ}

lemma park (m : Separated D) (v : (S:Set P) ⊆ D.K) (I : Finset Idx) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Armed D I S (move D t) := by
  simp only [Armed,Finset.eventually_all]
  intro i hi z hz
  by_cases u : Rim D i z ∧ z ≠ tip D i
  · exact (strict_at m v i u.1 u.2).mono fun _ a _ _ => a
  exact Eventually.of_forall (fun _ a b => (u ⟨a,b⟩).elim)

lemma Armed.stable {f : P → P} (g : P → P) (h : Armed D I S f) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Armed D I S (slide f g t) := by
  simp only [Armed,Finset.eventually_all]
  intro i hi z hz
  by_cases u : Rim D i z ∧ z ≠ tip D i
  · exact ((h i hi z hz u.1 u.2).near g).mono fun _ a _ _ => a
  exact Eventually.of_forall (fun _ a b => (u ⟨a,b⟩).elim)

lemma nearby (f g : P → P) (h : ∀ z ∈ S, dist (f z) z < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z ∈ S, dist (slide f g t z) z < ε := by
  rw [Finset.eventually_all]
  intro z hz
  exact ((slide_lim f g z).dist tendsto_const_nhds).eventually (gt_mem_nhds (h z hz))

theorem protect (m : Separated D) (v : (S:Set P) ⊆ D.K) (I : Finset Idx) (e : 0 < ε) :
    ∃ (T : Mesh) (f : P → P), T.sites = S.image f ∧ General T.sites ∧
      f D.E=D.E ∧ f (mirrorX D.E)=mirrorX D.E ∧ (∀ z ∈ S, dist (f z) z < ε) ∧
      (∀ i ∈ I, tip D i ∈ S → ∀ z ∈ S, Rim D i z → z ≠ tip D i → T.edge (f (tip D i)) (f z)) := by
  have x : ∀ z ∈ S, dist (id z) z < ε := fun _ _ => by simpa using e
  obtain ⟨t,k,u⟩ := ((park m v I).and (nearby id (aim D) x)).exists
  obtain ⟨g,gr,gl,gs⟩ := parabola S (a:=D.E) (by linarith [D.hEx])
  obtain ⟨r,a,b,c⟩ := ((eventually_safe (move D t) g gs).and
    ((k.stable g).and (nearby (move D t) g u))).exists
  let f := slide (move D t) g r
  obtain ⟨T,d⟩ := mesh_exists_for_sites (S.image f)
  have p : General T.sites := d.symm ▸ a.general
  refine ⟨T,f,d,p,?_,?_,c,?_⟩
  · simp [f,slide,gr,move_fixed D m.rt]
  · simp [f,slide,gl,move_fixed D m.lt]
  exact fun i hi z y hy o n => (b i hi y hy o n).edge d p z hy

#print axioms protect

end
end DT.GP26

