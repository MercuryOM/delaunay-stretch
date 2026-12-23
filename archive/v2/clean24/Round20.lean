import Lower20
import ExactParameter20
open Real Set Filter Topology DT DT.Lean13K DT.Lean16H DT.CoverageLedger
open scoped RealInnerProductSpace Classical
namespace DT.Layer20
noncomputable section
open DT.Lean13E DT.Path19 DT.Anchored19
open DT.Lean20M


noncomputable def fixed : Plan := ideal_exists.choose
theorem fixed_bound : fixed.U ∈ Ioo (1.59349860184618149760:ℝ) 1.59349860184618149764 :=
  ideal_exists.choose_spec
theorem ideal_ratio : 0 < dist (mirrorX fixed.E) fixed.E ∧
    (fixed.L - (-fixed.L))/dist (mirrorX fixed.E) fixed.E = fixed.U :=
  ⟨fixed.ideal.gap,fixed.ideal.ratio⟩

theorem reduce20
    (w : fixed.Layout) {lag : ℕ} (pairs : Tests (fixed.config w) fixed.L fixed.head fixed.unit lag)
    (test : DT.Fast19.test = true) (cj : CJ Lean17J.UOut) (base : BaseSwitch Lean17J.UOut fixed.X)
    {y : ℝ → ℝ} (rest : Remaining fixed.U fixed.X y) : DT.Target := by
  have upper := (selected_upper fixed.ideal.sel rest test cj base).2
  exact ⟨fixed.U,fixed_bound.1,fixed_bound.2,fixed.sharp_of_checked ⟨w,lag,pairs⟩ upper⟩
#print axioms ideal_ratio
#print axioms reduce20
#check reduce20
#print DT.Target
end
end DT.Layer20
