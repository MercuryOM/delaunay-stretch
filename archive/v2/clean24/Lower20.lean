import Layout20
open Real Set Filter Topology DT DT.Lean13K DT.Lean16H DT.CoverageLedger
open scoped RealInnerProductSpace Classical
namespace DT.Layer20
noncomputable section
open DT.Lean13E DT.Path19 DT.Anchored19
open DT.Lean20M

namespace Plan
variable (p : Plan)
theorem boundary (w : p.Layout) : BoundaryData (p.config w) := by
  have mp : 0 < p.m := by linarith [w.numbers.ml]
  have ex := w.numbers.ey
  norm_num [Lean20D.QBox.mem,Lean20D.E1Box] at ex
  exact ⟨(p.head_unit mp).1.ground_compact,(p.head_unit mp).2.ground_compact,
    p.corners_in,p.arcT0,w.c0.base.2,w.c1.2,w.b1.2,w.b2.2,
    p.guards_core,(show -0.42 ≤ p.E 1 by linarith [ex.1]),
    (show p.E 1 ≤ 0.25 by linarith [ex.2]),fun z hz => (w.headBand z hz).2.2⟩

theorem head_axis (w : p.Layout) : atAxis p.head := by
  rintro p (x|x)
  · exact Plan.main_axis _ _ x
  · exact w.axial p x

theorem unit_axis (w : p.Layout) : atAxis p.unit := by
  intro z m e
  exact ((w.unitBand _ ⟨z,m,rfl⟩).2.2.1.ne' e).elim

theorem lower_bound (w : p.Layout) {lag : ℕ}
    (t : Tests (p.config w) p.L p.head p.unit lag) :
    Witnesses p.U ∧ (∀ u, Universal u → p.U ≤ u) := by
  obtain ⟨a,b⟩ := p.head_unit (by linarith [w.numbers.ml])
  exact t.lower a.c b.c (p.head_axis w) (p.unit_axis w) a.w b.w (p.boundary w)
    ((div_eq_iff p.ideal.gap.ne').mp p.ideal.ratio)

def Checked := ∃ (w : p.Layout) (lag : ℕ), Tests (p.config w) p.L p.head p.unit lag

theorem sharp_of_checked (lo : p.Checked) (hi : Universal p.U) : Sharp p.U := by
  obtain ⟨w,n,t⟩ := lo
  exact ⟨hi,fun {_} h => (p.lower_bound w t).2 _ h⟩

#print axioms lower_bound
#print axioms sharp_of_checked
end Plan
end
end DT.Layer20
