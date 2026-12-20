import GlobalBad
import Lean17M
import Lean17N
import Lean17O
open Real DT.Ladder DT.Ladder.Lean15A
namespace DT.Penalty

theorem crude_bound {xs : List Step} (h : StrictRun 0 xs 1) :
    price xs ≤ (xs.length : ℝ) * (π / 2 + 2) := by
  obtain ⟨bs,hs⟩ := strictRunSync_of_strictRun h
  have len := hs.length_eq
  let side (i : Fin xs.length) := decide ((bs[i.val]'(by omega)).ctr 1 < 0)
  apply Lean17O.price_le_coarse_N (choice := side) (by norm_num : (0:ℝ) ≤ 2)
  · intro i
    have hi : i.val < bs.length := by omega
    obtain ⟨l,r⟩ := Lean17N.strictRunSync_axis_interval_in_LR hs i.val hi
    have b := Lean17M.opposite_rail_le_of_interval bs[i.val].d l r
    rw [List.get_eq_getElem, hs.step_getElem i.val hi]
    by_cases neg : bs[i.val].ctr 1 < 0
    · simpa [side,neg] using b.2 neg.le
    · simpa [side,neg] using b.1 (le_of_not_gt neg)
  · intro i diff
    have hi : i.val + 1 < bs.length := by omega
    have opp : bs[i.val].ctr 1 * bs[i.val+1].ctr 1 ≤ 0 := by
      by_cases a : bs[i.val].ctr 1 < 0 <;> by_cases b : bs[i.val+1].ctr 1 < 0
      · simp [side,a,b] at diff
      · exact mul_nonpos_of_nonpos_of_nonneg a.le (le_of_not_gt b)
      · exact mul_nonpos_of_nonneg_of_nonpos (le_of_not_gt a) b.le
      · simp [side,a,b] at diff
    simpa using Lean17N.strictRunSync_switch_step_gate_le_two hs hi opp

theorem maximal_violation {N : ℕ} {U : ℝ}
    (hu : π / 2 ≤ U)
    (ih : ∀ L R ys, StrictRun L ys R → ys.length < N → price ys ≤ U * (R - L))
    (bad : ∃ xs, StrictRun 0 xs 1 ∧ xs.length = N ∧ U < price xs) :
    ∃ e xs, 0 < e ∧ e < 1 ∧ StrictRun 0 xs 1 ∧ xs.length = N ∧ U < score e xs ∧
      ∀ ys, StrictRun 0 ys 1 → ys.length = N → score e ys ≤ score e xs :=
  global_bad (C := (N:ℝ) * (π/2+2)) hu ih (fun xs h l => by rw [← l];exact crude_bound h) bad
#print axioms maximal_violation
end DT.Penalty
