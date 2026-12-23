import Lean16A
import Lean16B
namespace DT.Radius
open DT.Ladder DT.Ladder.Lean15A DT.Lean16B

theorem all_disks {L R H M : ℝ} {ss : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync L ss R bs) (hH : 0 ≤ H)
    (gates : ∀ j (hj : j < bs.length), toll bs[j].inGate / 2 ≤ H)
    (means : ∀ j (hj : j < bs.length),
      (bs[j].d.cost.rail true + bs[j].d.cost.rail false) / 2 ≤ M) :
    ∀ j (hj : j < bs.length), 2 * bs[j].r ≤ 4 * (R-L) + 6*H + M := by
  obtain ⟨k,hk,_,_,_,_,mx,_,_,_,_,_,_,_,_,sign,_⟩ :=
    Lean16A.strictRunSync_peak_sin_mul_nonpos hs
  obtain ⟨_,_,_,_,_,_,_,_,bound,_⟩ :=
    strictRunSync_full_radius_bound_at hs k hk mx sign hH gates (means k hk)
  exact fun j hj => (bound j hj).2

theorem all_disks_sum {L R : ℝ} {ss : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync L ss R bs) :
    ∀ j (hj : j < bs.length), bs[j].r ≤ 2*(R-L) + 2*chainMeanSum bs := by
  have h := all_disks hs (div_nonneg (chainMeanSum_nonneg bs) (by norm_num : (0:ℝ) ≤ 2))
    (fun j hj => strictRunSync_toll_half_le_meanSum hs j hj)
    (fun j hj => meanCost_le_chainMeanSum bs j hj)
  intro j hj
  linarith [h j hj]
#print axioms all_disks
#print axioms all_disks_sum
end DT.Radius
