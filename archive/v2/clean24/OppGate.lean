import ExtractOpp
open DelaunayLean.Section6 DT.UpperRedTeam DT.Lean15K DT.Lean16E Real Filter Topology DT.Ladder DT.Lean17E DT.Penalty
namespace DT.Turn
noncomputable section

theorem loose_scaled {xs : List Step} {s : Step} (h : Loose xs s) {c : ℝ} (hc : 0 < c) :
    Loose (xs.map (mulStep c)) (mulStep c s) := by
  let p := finish xs (flat 0)
  have a (i : Bool) : advance (mulStep c s) (finish (xs.map (mulStep c)) (flat 0)) i =
      c*advance s p i := by
    have g (j : Bool) : finish (xs.map (mulStep c)) (flat 0) j = c*p j := by
      have t := scaled_finish xs hc.le (flat 0) j
      rw [show (fun k => c*flat 0 k) = flat 0 by funext k;simp [flat]] at t
      exact t
    simp only [advance,g,mulStep,mul_min_of_nonneg _ _ hc.le,mul_add]
  unfold Loose
  rw [a,a,← mul_sub,abs_mul,abs_of_pos hc]
  exact mul_lt_mul_of_pos_left h hc

variable {xs ys : List Step} {s t : Step} {U : ℝ}
theorem opposite_false (w : Worst U (xs++s::t::ys)) (lo : Loose xs s)
    (x : s.rail true = 0) (y : t.rail false = 0) : False := by
  have v := rail_live w.1 true x
  have u := rail_live (xs:=xs++[s]) (ys:=ys) (by simpa using w.1) false y
  let c := 2/s.gate
  have sg : 0 < s.gate := lt_of_le_of_lt (abs_nonneg _) lo
  have hc : 0 < c := by unfold c; positivity
  let zs := xs++s::t::ys
  let us := zs.map (mulStep c)
  have r : StrictRun 0 us c := by simpa [us,zs] using Lean18A.scale_strictRun hc w.1
  have zz : us = xs.map (mulStep c) ++ mulStep c s::mulStep c t::ys.map (mulStep c) := by simp [us,zs]
  have sg2 : (mulStep c s).gate = 2 := div_mul_cancel₀ _ sg.ne'
  obtain ⟨S,lo'⟩ := extract_opp (zz ▸ r : StrictRun 0 (xs.map (mulStep c) ++ mulStep c s::mulStep c t::ys.map (mulStep c)) c)
    (loose_scaled lo hc) sg2 (by simp [mulStep,x]) (mul_pos hc v) (mul_pos hc u) (by simp [mulStep,y])
  have p : price us = c*price zs := by simpa [DT.Penalty.score] using scaled_score zs hc.le 0
  have bal : price us = total us := by
    have z : price zs = total zs := w.2.2.2.1
    have h := scaled_score zs hc.le 1
    simp only [DT.Penalty.score,one_mul,z,sub_self,mul_zero] at h
    exact sub_eq_zero.mp h
  refine opp_labels S (w.2.1.1.trans_lt w.2.2.1) hc (zz ▸ r) (zz ▸ bal) lo' ?_ ?_
  · rw [← zz,p,mul_comm]
  · intro D' vs hd run len
    apply w.unscaled run
    rw [← zz] at len
    exact len.trans (List.length_map _)

theorem no_opposite (w : Worst U (xs++s::t::ys)) (lo : Loose xs s) (i : Bool)
    (x : s.rail i = 0) (y : t.rail (!i) = 0) : False := by
  cases i
  · have u := flip_worst w
    rw [flipSteps_append,flipSteps_cons,flipSteps_cons] at u
    exact opposite_false u (loose_flip lo) x y
  · exact opposite_false w lo x y

theorem only_mixed (w : Worst U (xs++s::t::ys)) (lo : Loose xs s) :
    (Regular s ∧ ∃ i, t.rail i = 0) ∨ ((∃ i, s.rail i = 0) ∧ Regular t) := by
  rcases classify_gate w lo with a | b | ⟨i,x,y⟩
  · exact .inl a
  · exact .inr b
  exact (no_opposite w lo i x y).elim

theorem mesh_reduction (hu : π/2 ≤ U) (bad : ¬ Universal U) :
    (∃ ss, Worst U ss ∧ Saturated ss) ∨
    (∃ xs s t ys, Worst U (xs++s::t::ys) ∧ Loose xs s ∧
       ((Regular s ∧ ∃ i, t.rail i = 0) ∨ ((∃ i, s.rail i = 0) ∧ Regular t))) := by
  rcases fork hu bad with h|⟨a,b,c,d,w,l,_⟩
  · exact .inl h
  exact .inr ⟨a,b,c,d,w,l,only_mixed w l⟩

#print axioms no_opposite
#print axioms mesh_reduction

end
end DT.Turn

