import Adjacent
import CutTheorem
namespace DT
noncomputable section

-- Interface to the existing statement of the exact optimum.
-- Neither the remaining upper theorem nor the four continuous layer tests
-- nor the independently checked interval certificates are postulated as axioms.
theorem sharp_adjacent {T : ℕ → Mesh} {h : P → ℝ} {l r : P} {U m k : ℝ} {K : Set P}
    (hu : 1 ≤ U) (up : Core U) (center : Center T K)
    (ends : ∀ n, l ∈ (T n).sites ∧ r ∈ (T n).sites) (ne : l ≠ r)
    {A : Set P} (compact : IsCompact K) (sub : ∀ n, ∀ z ∈ (T n).sites, z ∈ K)
    (dense : Sample T K) (exc : IsCompact A) (count : A.Countable) (incl : A ⊆ K)
    (cont : ContinuousOn h K) (cal : h r - h l = U * dist l r)
    (L : Window K (left K) l m k T h) (R : Window K (right K) r m k T h)
    (wallsL : L.LocalWalls) (wallsR : R.LocalWalls)
    (testsL : L.Adjacent) (testsR : R.Adjacent) (reg : Regular K A h) : Sharp U :=
  sharp_six hu up center ends ne compact sub dense exc count incl cont cal L R
    (L.complete testsL wallsL) (R.complete testsR wallsR) reg

#print axioms sharp_adjacent
#print axioms Ladder.axis_reduction
end
end DT
