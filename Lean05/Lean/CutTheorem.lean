import Restore
open Real
namespace DT.Ladder
noncomputable section

theorem through_of_tape {xs : List Tile} {p q : Port} (t : Tape true xs p q) :
    Through (xs.map Tile.bill) p.pt q.pt := by
  induction t with
  | single d => exact .single d.d
  | cons d ok _ ih => exact .cons d.d (d.d.stop_sign (ok rfl)) ih

theorem axis_reduction {xs : List Step} {u v U : ℝ} (hu : π/2 ≤ U)
    (geo : Geometry xs (pole u) (pole v)) (bad : U*(v-u) < price xs) :
    Through xs (pole u) (pole v) ∨
    ∃ (ys : List Step) (a b : ℝ), ys.length < xs.length ∧ Through ys (pole a) (pole b) ∧
       U*(b-a) < price ys := by
  rcases axial_alternative hu geo bad with ⟨ys,p,q,t,eq,s,f⟩|⟨a,b,w,_,lt,t,gt⟩
  · left
    have h := through_of_tape t
    rwa [eq,s,f] at h
  · exact .inr ⟨_,_,_,lt,restored t,gt⟩

theorem transfer_upper {U : ℝ} (hu : π/2 ≤ U)
    (op : ∀ ys a b, Through ys (pole a) (pole b) → price ys ≤ U*(b-a))
    {xs : List Step} {u v : ℝ} (geo : Geometry xs (pole u) (pole v)) :
    price xs ≤ U*(v-u) := by
  by_contra! bad
  rcases axis_reduction hu geo bad with ok | ⟨ys,a,b,_,ok,gt⟩
  · exact bad.not_ge (op _ _ _ ok)
  · exact gt.not_ge (op _ _ _ ok)
#print axioms axis_reduction
#print axioms transfer_upper
end
end DT.Ladder
