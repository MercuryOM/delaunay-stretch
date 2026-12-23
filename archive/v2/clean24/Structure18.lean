import GateRoutes
open Real DT.Ladder DT.Penalty
namespace DT.Turn
/-- A counterexample in a mesh would yield a genuine normalized strict chain.
Both rails are shortest. For each interior gate a path with exactly
one swap, at that gate, is shortest. No common path through all gates is claimed. -/
theorem structure18 {U : ℝ} (hu : π/2 ≤ U) (bad : ¬ Universal U) :
    ∃ ss : List Step, StrictRun 0 ss 1 ∧ U < price ss ∧
      (∀ L R ys, StrictRun L ys R → ys.length < ss.length → price ys ≤ U * (R-L)) ∧
      (∀ L R ys, StrictRun L ys R → ys.length = ss.length → price ys ≤ price ss * (R-L)) ∧
      (∀ i, railSum ss i = price ss ∧ Travel ss (flat 0) i (price ss)) ∧
      (∀ xs s t ys, ss = xs ++ s::t::ys → ∃ i, oneSwap xs s (t::ys) i = price ss ∧
        Travel ss (flat 0) i (price ss)) ∧ Saturated ss := by
  obtain ⟨ss,w,sat⟩ := saturated_witness hu bad
  refine ⟨ss,w.1,w.2.2.1,w.2.1.2,?_,both_routes w,?_,sat⟩
  · intro L R ys h len
    obtain ⟨us,u,l,e⟩ := normalized h
    rw [e,mul_comm (price ss)]
    exact mul_le_mul_of_nonneg_left (w.2.2.2.2 us u (l.trans len)) (sub_nonneg.mpr (endpoint_lt h).le)
  · rintro xs s t ys rfl
    exact every_gate w
#print axioms structure18
#print axioms strict_witness
#print axioms piecewise_bound
#check structure18
#check piecewise_bound
end DT.Turn

