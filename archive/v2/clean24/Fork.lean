import OrdinaryGate
open DelaunayLean.Section6 DT.UpperRedTeam DT.Lean15K DT.Lean16E Real Filter Topology DT.Ladder DT.Lean17E DT.Penalty
namespace DT.Turn
noncomputable section

open DT.Ladder.Lean15A DT.Lean18P DT.Lean16D DT.Lean15D

theorem Worst.unscaled {U : ℝ} {ss : List Step} (h : Worst U ss)
    {D : ℝ} {ys : List Step} (run : StrictRun 0 ys D) (len : ys.length = ss.length) :
    price ys ≤ price ss * D := by
  obtain ⟨us,hu,l,e⟩ := normalized run
  rw [e,sub_zero,mul_comm (price ss)]
  exact mul_le_mul_of_nonneg_left (h.2.2.2.2 _ hu (l.trans len)) (endpoint_lt run).le

theorem expose {U : ℝ} {ss : List Step} {bs : List BoundDisk} (hs : StrictRunSync 0 ss 1 bs)
    (w : Worst U ss) (j : ℕ) (hj : j+1 < bs.length) (lo : UnsaturatedAt hs (j+1)) :
    ∃ xs s t ys, ss = xs ++ s::t::ys ∧ Loose xs s ∧
      ((∃ i, s.rail i = 0) ∨ (∃ i, t.rail i = 0)) := by
  have le := hs.length_eq
  have a : j < ss.length := by omega
  have b : j+1 < ss.length := by omega
  have eq : ss = ss.take j ++ ss[j]::ss[j+1]::ss.drop (j+2) := by
    conv => lhs;rw [← List.take_append_drop j ss,List.drop_eq_getElem_cons a,List.drop_eq_getElem_cons b]
  have e : gateAt bs (j+1) = bs[j].outGate := by
    simp only [gateAt,dif_pos hj]
    exact (hs.geom_props.2.2.2.2.2.2.2.2.1 j hj).1.symm
  have u : ss[j].gate = toll (gateAt bs (j+1)) := by
    rw [step_eq_disk_cost hs j (by omega),e];rfl
  have l : Loose (ss.take j) ss[j] := by
    unfold UnsaturatedAt halfDiff at lo
    rw [List.take_succ_eq_append_getElem a,paste,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at lo
    unfold Loose
    rw [u]
    exact (div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).mp lo
  exact ⟨_,_,_,_,eq,l,loose_forces_contact (eq ▸ w : Worst U (ss.take j ++ ss[j]::ss[j+1]::ss.drop (j+2))) l⟩

def Saturated (ss : List Step) : Prop :=
  ∃ bs : List BoundDisk, ∃ _hs : StrictRunSync 0 ss 1 bs, ∃ σ : ℕ → Bool,
    σ 0 = σ 1 ∧ σ (bs.length - 1) = σ bs.length ∧
    (∀ j (hj : j < bs.length), diskBalanceResidual (σ j) (σ (j+1)) bs[j].d = 0)

theorem fork {U : ℝ} (hu : π/2 ≤ U) (bad : ¬ Universal U) :
    (∃ ss, Worst U ss ∧ Saturated ss) ∨
    (∃ xs s t ys, Worst U (xs ++ s::t::ys) ∧ Loose xs s ∧
      ((∃ i, s.rail i = 0) ∨ (∃ i, t.rail i = 0))) := by
  obtain ⟨ss,w⟩ := least_witness hu bad
  obtain ⟨bs,hs,_,_,a⟩ := balanced_strictRun_sat_or_unsat w.1 w.2.2.2.1
  rcases a with sat|⟨j,l,r,lo,_⟩
  · exact .inl ⟨ss,w,bs,hs,sat⟩
  · cases j with
    | zero => omega
    | succ j =>
      obtain ⟨xs,s,t,ys,rfl,h,k⟩ := expose hs w j r lo
      exact .inr ⟨xs,s,t,ys,w,h,k⟩
#print axioms Worst.unscaled
#print axioms fork

end
end DT.Turn

