import WideGate
open DelaunayLean.Section6 DT.UpperRedTeam DT.Lean15K DT.Lean16E Real Filter Topology DT.Ladder DT.Lean17E DT.Penalty
namespace DT.Turn
noncomputable section

open DT.Lean18P DT.Lean18R
def railSum (ss : List Step) (i : Bool) := (ss.map fun s => s.rail i).sum
def oneSwap (xs : List Step) (s : Step) (ys : List Step) (i : Bool) :=
  railSum xs (!i) + s.rail (!i) + s.gate + railSum ys i

lemma add_rail {xs : List Step} {i : Bool} {w : ℝ} (h : Travel xs (flat 0) i w) (ys : List Step) :
    Travel (xs ++ ys) (flat 0) i (w + railSum ys i) := by
  induction ys using List.reverseRecOn with
  | nil => simpa [railSum] using h
  | append_singleton ys s ih =>
    simpa [railSum,add_assoc] using Travel.stay s ih
lemma rail_travel (xs : List Step) (i : Bool) : Travel xs (flat 0) i (railSum xs i) := by
  simpa [flat] using add_rail (Travel.nil (flat 0) i) xs
theorem swap_travel (xs ys : List Step) (s : Step) (i : Bool) :
    Travel (xs ++ s::ys) (flat 0) i (oneSwap xs s ys i) := by
  simpa [oneSwap] using add_rail (Travel.swap (i:=i) s (rail_travel xs (!i))) ys

theorem both_routes {U : ℝ} {ss : List Step} (w : Worst U ss) (i : Bool) :
    railSum ss i = price ss ∧ Travel ss (flat 0) i (price ss) := by
  have a : finish ss (flat 0) i = railSum ss i :=
    balanced_finish_prefix_eq_sum_rail w.1 w.2.2.2.1 (suf:=[]) (by simp) i
  have e : railSum ss i = price ss := by
    unfold price
    rw [← a]
    cases i <;> simp [flat_end w.1]
  exact ⟨e, e ▸ rail_travel ss i⟩

theorem every_gate {U : ℝ} {xs ys : List Step} {s t : Step} (w : Worst U (xs++s::t::ys)) :
    ∃ i : Bool, oneSwap xs s (t::ys) i = price (xs++s::t::ys) ∧
      Travel (xs++s::t::ys) (flat 0) i (price (xs++s::t::ys)) := by
  let a := finish xs (flat 0)
  let b := advance s a
  have ub := (tight a s (show 0 ≤ s.gate by
    obtain ⟨p,q,d,rfl,_⟩ := Lean18B.split_unit w.1
    exact dist_nonneg)).1
  have lo : s.gate ≤ |b true - b false| := le_of_not_gt (no_loose w)
  have eq : ∃ i, b i = b (!i) + s.gate := by
    rcases le_total (b false) (b true) with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at lo
      exact ⟨true,le_antisymm (ub false) (by change b false + s.gate ≤ b true;linarith)⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at lo
      exact ⟨false,le_antisymm (ub true) (by change b true + s.gate ≤ b false;linarith)⟩
  obtain ⟨i,h⟩ := eq
  have ht (j : Bool) : b j = railSum xs j + s.rail j := by
    unfold b a
    rw [balanced_tight_at w.1 w.2.2.2.1]
    rw [balanced_finish_prefix_eq_sum_rail w.1 w.2.2.2.1 (pre:=xs) (suf:=s::t::ys) rfl]
    rfl
  rw [ht,ht] at h
  have price_eq : oneSwap xs s (t::ys) i = price (xs++s::t::ys) := by
    rw [← (both_routes w i).1]
    unfold oneSwap
    rw [← h]
    simp [railSum,add_assoc]
  exact ⟨i,price_eq,price_eq ▸ swap_travel xs (t::ys) s i⟩

#print axioms both_routes
#print axioms every_gate

end
end DT.Turn

