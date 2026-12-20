import Round21
import GateP21
import Edges21
import Cap21
open Real Set Filter Topology DT.Lean17J DT.Lean17J.Data DT.Turn DelaunayLean.ExactUpper
open DT.Path19 DT.Lean20E DT.Lean18J DT.Anchored19
namespace DT.Outer21
noncomputable section

open DT.Lean20F
variable {U X : ℝ} {x : ℝ → ℝ}
theorem seam (a : Branch U X x) : Seam U (profile U x) := by
  apply Lean21P.job0_seam_holds (is_wide a.a.u)
  intro i hi
  have h : odeSegCerts.getD i odeSeg0 ∈ odeSegCerts := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
    exact List.getElem_mem hi
  exact physical a _ h

structure Inner (U X : ℝ) (x : ℝ → ℝ) : Prop where
  out : Exterior U (profile U x)
  central : CentralTest U X x
  mix : MixCheck U (profile U x)

theorem route (a : Branch U X x) (h : Inner U X x) : Supplement U X x :=
  ⟨gap a, cap a, seam a, edges a, h.out, h.central, h.mix⟩

open DT.Layer20

theorem upper (p : Plan) (c : CJ UOut) (s : BaseSwitch UOut p.X)
    (e : ∀ x, Branch p.U p.X x → Inner p.U p.X x) : Universal p.U :=
  p.upper_of c s fun x a => route a (e x a)

theorem target {lag : ℕ} (h : 0 < lag) (lo : fixed.Compare lag) (c : CJ UOut)
    (s : BaseSwitch UOut fixed.X) (e : ∀ x, Branch fixed.U fixed.X x → Inner fixed.U fixed.X x) :
    DT.Target :=
  ⟨fixed.U,fixed_bound.1,fixed_bound.2,
    fixed.sharp_of_checked (fixed.comparisons h lo) (upper fixed c s e)⟩

#print axioms seam
#print axioms edges
#print axioms gap
#print axioms cap
#print axioms target
#check upper
#check target
#print Inner
#print DT.Target
end
end DT.Outer21
