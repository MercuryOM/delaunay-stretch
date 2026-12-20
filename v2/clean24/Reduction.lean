import Fit
open DT.Ladder Real
namespace DT.Penalty

def CanImprove (xs ys : List Step) (s : Step) (i : Bool) : Prop :=
  (∃ δ dp dm : ℝ,
    advance s (finish xs (flat 0)) i + 2*|δ| ≤ finish xs (flat 0) i + s.rail i ∧
    Fits (xs ++ swapArc s i δ::ys) dp ∧ Fits (xs ++ swapArc s i (-δ)::ys) dm ∧
    dp+dm < 2) ∨
  (∃ δ d : ℝ, 0 < δ ∧
    advance s (finish xs (flat 0)) i + δ ≤ finish xs (flat 0) i + s.rail i ∧
    Fits (xs ++ trimArc s i δ::ys) d ∧ d ≤ 1)

theorem reduction {N : ℕ} {U : ℝ}
    (hu : π / 2 ≤ U)
    (ih : ∀ L R ys, StrictRun L ys R → ys.length < N → price ys ≤ U * (R - L))
    (bad : ∃ xs, StrictRun 0 xs 1 ∧ xs.length = N ∧ U < price xs) :
    (∃ zs, StrictRun 0 zs 1 ∧ zs.length = N ∧ U < price zs ∧ price zs = total zs ∧
      ∀ us, StrictRun 0 us 1 → us.length = N → price us = total us → price us ≤ price zs) ∨
    (∃ xs ys s i, StrictRun 0 (xs ++ s::ys) 1 ∧ (xs ++ s::ys).length = N ∧
      U < price (xs ++ s::ys) ∧ 0 < s.rail i ∧
      advance s (finish xs (flat 0)) i < finish xs (flat 0) i + s.rail i ∧
      ¬ CanImprove xs ys s i) := by
  obtain ⟨e,z,he,he1,hz,len,hi,mx⟩ := maximal_violation hu ih bad
  have hp := hi.trans_le (score_le he.le hz)
  by_cases bal : price z = total z
  · exact .inl ⟨z,hz,len,hp,bal,fun u h l b => balanced_compare he1 bal b (mx u h l)⟩
  obtain ⟨xs,s,ys,i,rfl,g,pos,sl⟩ := live_rail hz bal
  refine .inr ⟨xs,ys,s,i,hz,len,hp,pos,sl,?_⟩
  have q : 0 < score e (xs ++ s::ys) := by linarith [Real.pi_pos]
  rw [← len] at mx
  rintro (⟨δ,dp,dm,r,a,b,c⟩ | ⟨δ,d,hd,r,f,c⟩)
  · exact (not_lt_of_ge (no_pair mx q g r a b)) c
  · exact (not_lt_of_ge c) (no_trim mx q g he hd r f)

#print axioms reduction
end DT.Penalty
