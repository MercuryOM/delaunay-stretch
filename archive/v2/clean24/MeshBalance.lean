import Maximum
import Lean18O
open DelaunayLean.Section6 DT.UpperRedTeam DT.Lean15K DT.Lean16E Real Filter Topology DT.Ladder DT.Lean17E DT.Penalty
namespace DT.Turn
noncomputable section

def Worst (U : ℝ) (ss : List Step) : Prop :=
  StrictRun 0 ss 1 ∧ Minimal ss.length U ∧ U < price ss ∧ price ss = total ss ∧
    ∀ us, StrictRun 0 us 1 → us.length = ss.length → price us ≤ price ss

theorem least_witness {U : ℝ} (hu : π/2 ≤ U) (bad : ¬ Universal U) :
    ∃ xs, Worst U xs := by
  classical
  let E (n : ℕ) := ∃ L R ss, StrictRun L ss R ∧ ss.length = n ∧ U*(R-L) < price ss
  have exists_bad : ∃ n, E n := by
    obtain ⟨T,x,y,ss,cs,_,_,_,m,o,gt,_⟩ :=
      Lean18O.measured_chain_of_not_universal (by linarith [Real.two_le_pi] : 1 ≤ U) bad
    obtain ⟨L,R,ys,h,_,b⟩ := reduce_strict hu m o gt
    exact ⟨_,L,R,ys,h,rfl,b⟩
  let N := Nat.find exists_bad
  have mn : Minimal N U := by
    refine ⟨hu,?_⟩
    intro L R ys hy len
    by_contra! fail
    exact Nat.find_min exists_bad len ⟨L,R,ys,hy,rfl,fail⟩
  obtain ⟨L,R,ss,g,len,b⟩ := Nat.find_spec exists_bad
  obtain ⟨xs,h,l,p⟩ := normalized g
  have viol : U < price xs := by
    rw [p,mul_comm U] at b
    exact lt_of_mul_lt_mul_left b (sub_nonneg.mpr (endpoint_lt g).le)
  obtain ⟨zs,a,size,gt,bal,top⟩ := maximal_chain mn ⟨xs,h,l.trans len,viol⟩
  exact ⟨zs,a,by rw [size];exact mn,gt,bal,by rw [size];exact top⟩

theorem universal_of_no_worst {U : ℝ} (hu : π/2 ≤ U)
    (h : ∀ ss, ¬ Worst U ss) : Universal U := by
  by_contra bad
  obtain ⟨ss,w⟩ := least_witness hu bad
  exact h ss w

#print axioms least_witness
#print axioms universal_of_no_worst

end
end DT.Turn

