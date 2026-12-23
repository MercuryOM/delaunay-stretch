import Axial
open Real
namespace DT.Ladder
noncomputable section

-- Recover the potential labels from the original numerical instance.
theorem recover {xs : List Step} {p q : Sites} (g : Geometry xs p q)
    (l : Pair) (gl : Gate l (toll p)) :
    ∃ (ys : List Tile) (z : Gate (finish xs l) (toll q)),
      Tape false ys (portOf p l gl) (portOf q (finish xs l) z) ∧
      ys.map Tile.bill = xs := by
  induction g generalizing l with
  | single d =>
    have f := tight l d.cost (by exact dist_nonneg)
    let t : Tile := ⟨portOf _ _ gl,portOf _ _ f.1,d,f⟩
    exact ⟨[t],f.1,.single t,rfl⟩
  | cons d _ ih =>
    have f := tight l d.cost (by exact dist_nonneg)
    let t : Tile := ⟨portOf _ _ gl,portOf _ _ f.1,d,f⟩
    obtain ⟨ys,hz,h,eq⟩ := ih _ f.1
    exact ⟨t::ys,hz,.cons t (by simp) h,by rw [List.map_cons,eq];rfl⟩

def pole (x : ℝ) : Sites := fun _ => xy x 0

-- One branch has no internal axial contacts. The other gives an actual
-- shorter consecutive block with the first and last arcs restored.
theorem axial_alternative {xs : List Step} {u v U : ℝ} (hu : π/2 ≤ U)
    (geo : Geometry xs (pole u) (pole v)) (bad : U*(v-u) < price xs) :
    (∃ ys p q, Tape true ys p q ∧ ys.map Tile.bill=xs ∧ p.pt=pole u ∧ q.pt=pole v) ∨
    (∃ (a b : Tile) (mid : List Tile), ((a::(mid++[b])).map Tile.bill) <:+: xs ∧
      (restore a b mid).length < xs.length ∧ Tape true (a::(mid++[b])) a.src b.dst ∧
      U*(b.cell.R 0-a.cell.L 0) < price (restore a b mid)) := by
  have zero : Gate (flat 0) (toll (pole u)) := by
    intro i; simp [flat,toll,pole]
  obtain ⟨ys,hz,chain,eq⟩ := recover geo (flat 0) zero
  let p := portOf (pole u) (flat 0) zero
  let q := portOf (pole v) (finish xs (flat 0)) hz
  by_cases openOnly : Tape true ys p q
  · exact .inl ⟨ys,p,q,openOnly,eq,rfl,rfl⟩
  right
  have m : Mark p true := ⟨rfl,fun _ _ => le_rfl⟩
  have n : Mark q true := ⟨rfl,fun _ _ => le_rfl⟩
  have ex : Excess U p q true true := by
    change U*(v-u) < finish xs (flat 0) true - 0
    rw [sub_zero]
    exact bad.trans_le (min_le_left _ _)
  obtain ⟨a,b,w,sub,len,ok,fail⟩ := axial_descent hu chain m n ex openOnly
  refine ⟨a,b,w,?_,?_,ok,fail⟩
  · rw [← eq]
    exact sub.map Tile.bill
  · simpa only [← eq,List.length_map] using len
#print axioms axial_alternative
end
end DT.Ladder
