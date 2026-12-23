import Sweep
import Lean18I
import Lean18D
open DelaunayLean.Section6 DT.UpperRedTeam DT.Lean15K DT.Lean16E Real Filter Topology DT.Ladder DT.Lean17E DT.Penalty
namespace DT.Turn
noncomputable section

variable {p q : Sites} {d : DiskData p q} {xs ys : List Step} {U : ℝ}
def swing (d : DiskData p q) (i : Bool) : Hinge where
  b := center d
  a t := if i then t else -t
  a0 := by simp
  ac := by cases i;exact continuousAt_id.neg;exact continuousAt_id

def shiftPatch (g : Good d) (pos : ∀ i, 0 < d.cost.rail i) (i : Bool) :
    Patch d (swing d i) (fun t => swapArc d.cost i (d.r*t)) where
  o _ := center d
  r _ := d.r
  u _ := d.u
  v t j := d.v j + if j = i then -t else t
  c0 := rfl
  r0 := rfl
  u0 := rfl
  v0 := by funext j;simp
  co := continuousAt_const
  cr := continuousAt_const
  cu _ := continuousAt_const
  cv j := by by_cases e : j = i <;> simp [e] <;> fun_prop
  law := (ordinary_raw_dir d g pos i).mono fun _ h => ⟨h.1,h.2,rfl⟩

theorem ordinary (h : Cut xs ys d) (pos : ∀ i, 0 < d.cost.rail i)
    (hx : 0 < d.x) (hx1 : d.x < 1)
    (mn : Minimal (xs ++ d.cost::ys).length U)
    (bad : U < price (xs ++ d.cost::ys)) (i : Bool)
    (sl : advance d.cost (finish xs (flat 0)) i < finish xs (flat 0) i + d.cost.rail i) :
    CanImprove xs ys d.cost i := by
  let a := advance d.cost (finish xs (flat 0)) i
  let b := finish xs (flat 0) i + d.cost.rail i
  let j := swing d i
  have room : ∀ᶠ t in 𝓝 (0:ℝ), a + 2*|d.r*t| < b :=
    (show ContinuousAt (fun t : ℝ => a + 2*|d.r*t|) 0 by fun_prop).eventually
      (gt_mem_nhds (by simpa using (show a < b from sl)))
  have ok := sweep_fit h (shiftPatch h.good pos i) mn bad (fun t => d.r*t)
    (by fun_prop) (by ring)
  have both : ∀ᶠ t in 𝓝[>] (0:ℝ), j.D t + j.D (-t) < 2 := by
    have aux := turn_pair (center d) hx hx1
    cases i <;> simp only [j,Hinge.D,swing,Bool.false_eq_true,ite_false,ite_true,neg_neg]
    · simpa only [add_comm] using aux
    · exact aux
  have neg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using (show ContinuousAt (fun t : ℝ => -t) 0 by fun_prop).tendsto
  obtain ⟨t,lt,r,fp,fm⟩ := (both.and ((room.and (ok.and (neg.eventually ok))).filter_mono nhdsWithin_le_nhds)).exists
  refine .inl ⟨d.r*t,j.D t,j.D (-t),r.le,?_,?_,lt⟩
  · apply fp
    refine slack_edit xs ys d.cost (swapArc d.cost i _) i _ dist_nonneg rfl ?_ (by simp [swapArc]) (by cases i <;> simp [swapArc])
    change a + 2*(d.r*t) ≤ b
    linarith [le_abs_self (d.r*t)]
  · rw [← mul_neg]
    apply fm
    refine slack_edit xs ys d.cost (swapArc d.cost i _) i _ dist_nonneg rfl ?_ (by simp [swapArc]) (by cases i <;> simp [swapArc])
    change a + 2*(d.r*(-t)) ≤ b
    linarith [neg_le_abs (d.r*t)]
#print axioms ordinary

end
end DT.Turn

