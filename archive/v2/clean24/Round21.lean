import StripSweep21
import Centers21
import Round20
import Branch21
import Work20H

open Real Set Filter Topology DT DT.Lean13K DT.Lean16H DT.CoverageLedger
open scoped RealInnerProductSpace Classical
namespace DT.Layer20
noncomputable section
open DT.Lean13E DT.Path19 DT.Anchored19
open DT.Lean20M

open DT.Radial21 DT.Lean17J

namespace Plan
variable (p : Plan)
def built := p.config (layout p)
def group (i : ℕ) := p.rep i '' p.unit

structure Compare (lag : ℕ) : Prop where
  base : Tiles p.built p.built.K p.head p.head
  start : ∀ i < 4, Tiles p.built p.built.K p.head (p.group i)
  early : ∀ i < lag, ∀ d < 5, Tiles p.built p.built.K (p.group i) (p.group (i+d))
  periodic : ∀ d < 5, Tiles p.built p.pool (p.group lag) (p.group (lag+d))

lemma comparisons {lag : ℕ} (m : 0 < lag) (c : p.Compare lag) : p.Checked :=
  ⟨layout p,lag,m,rfl,rfl,defenses p,c.base,c.start,c.early,c.periodic⟩

theorem lower_of {lag : ℕ} (m : 0 < lag) (c : p.Compare lag) :
    Witnesses p.U ∧ (∀ u, Universal u → p.U ≤ u) := by
  obtain ⟨w,i,h⟩ := p.comparisons m c
  exact p.lower_bound w h

theorem upper_of (cj : CJ UOut) (base : BaseSwitch UOut p.X)
    (h : ∀ x, Branch p.U p.X x → Supplement p.U p.X x) : Universal p.U :=
  p.ideal.sel.global_of Lean20H.test_eq_true cj base h

theorem sharp21 {lag : ℕ} (m : 0 < lag) (c : p.Compare lag)
    (cj : CJ UOut) (base : BaseSwitch UOut p.X)
    (h : ∀ x, Branch p.U p.X x → Supplement p.U p.X x) : Sharp p.U :=
  p.sharp_of_checked (p.comparisons m c) (p.upper_of cj base h)
end Plan

theorem reduce21 {lag : ℕ} (m : 0 < lag) (c : fixed.Compare lag)
    (cj : CJ UOut) (base : BaseSwitch UOut fixed.X)
    (h : ∀ x, Branch fixed.U fixed.X x → Supplement fixed.U fixed.X x) : DT.Target :=
  ⟨fixed.U,fixed_bound.1,fixed_bound.2,fixed.sharp21 m c cj base h⟩

#print axioms reduce21
#print axioms Plan.lower_of
#print axioms Plan.upper_of
#print axioms DT.Radial21.layout
#print axioms DT.Lean20H.test_eq_true
#check reduce21
#check DT.Radial21.approximation
#print Plan.Compare
#print Supplement
#print Branch
#print DT.Target
end
end DT.Layer20

