import Split26
import Protect26
open Real Set Filter Topology Metric DT
open scoped RealInnerProductSpace Classical
namespace DT.GP26
noncomputable section
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1800000

open DT.Lean13K DT.Layer20
variable {D : RealConfigJointData} {i j : Idx} {x y : P}

lemma unique_index (b : BoundaryData D)
    (h : x ∈ circle D i) (k : x ∈ circle D j) : i = j := by
  cases i <;> cases j
  · rfl
  · exact ((right_spec b k).1.ne (central_norm h).symm).elim
  · exact ((left_spec b k).1.ne (central_norm h).symm).elim
  · exact ((right_spec b h).1.ne (central_norm k).symm).elim
  · exact congrArg _ (right_unique b h k)
  · exact ((right_spec b h).2.1.not_gt (left_spec b k).2.1).elim
  · exact ((left_spec b h).1.ne (central_norm k).symm).elim
  · exact ((right_spec b k).2.1.not_gt (left_spec b h).2.1).elim
  rw [left_eq] at h k
  obtain ⟨y,l,rfl⟩ := h
  obtain ⟨z,s,e⟩ := k
  have u : z = y := by simpa only [mirrorX_involutive] using congrArg mirrorX e
  subst z
  exact congrArg _ (right_unique b l s)

lemma no_terminals (b : BoundaryData D) (h : x ∈ circle D i) :
    D.E ≠ x ∧ mirrorX D.E ≠ x := by
  cases i with
  | center =>
    have a := central_norm h
    constructor <;> intro e <;> rw [← e] at a
    · linarith [D.hEnorm]
    rw [mirrorX_norm] at a;linarith [D.hEnorm]
  | right n =>
    obtain ⟨_,q,r⟩ := right_spec b h
    refine ⟨r,fun e => ?_⟩
    rw [← e,mirrorX_apply_zero] at q;linarith [D.hEx]
  | left n =>
    obtain ⟨_,q,r⟩ := left_spec b h
    refine ⟨fun e => ?_,r⟩
    rw [← e] at q;linarith [D.hEx]

theorem separated (b : BoundaryData D) : Separated D := by
  refine ⟨subset_K b,?_,fun i => (no_terminals b (tip_mem D i)).1,
    fun i => (no_terminals b (tip_mem D i)).2⟩
  intro i j v
  have k := tip_mem D j
  have m := subset_K b j k
  exact ((D.global_empty_all i).1 (tip D j) m).lt_of_ne
    fun e => v (unique_index b ((D.global_empty_all i).2 _ m e.symm) k)

#print axioms separated

end
end DT.GP26

