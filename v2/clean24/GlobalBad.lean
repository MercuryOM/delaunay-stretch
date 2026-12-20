import Penalty
import Lean17A
open Real DT.Ladder DT.Ladder.Lean15A DT.Lean16B
namespace DT.Penalty

theorem global_bad {N : ℕ} {U C : ℝ}
    (hu : π / 2 ≤ U)
    (ih : ∀ L R ys, StrictRun L ys R → ys.length < N → price ys ≤ U * (R - L))
    (crude : ∀ xs, StrictRun 0 xs 1 → xs.length = N → price xs ≤ C)
    (bad : ∃ xs, StrictRun 0 xs 1 ∧ xs.length = N ∧ U < price xs) :
    ∃ e xs, 0 < e ∧ e < 1 ∧ StrictRun 0 xs 1 ∧ xs.length = N ∧ U < score e xs ∧
      ∀ ys, StrictRun 0 ys 1 → ys.length = N → score e ys ≤ score e xs := by
  obtain ⟨w,hw,hl,hp⟩ := bad
  have hn := total_nn hw
  let e := min (1/2 : ℝ) ((price w-U)/(total w+1))
  have he : 0 < e := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have he1 : e < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hs : U < score e w := by
    have h : e * (total w+1) ≤ price w-U :=
      (le_div_iff₀ (by linarith : 0 < total w+1)).mp (min_le_right _ _)
    unfold score
    linarith
  let B := 2 + 2*((C-U)/e)
  have hcu : 0 < C-U := by linarith [crude w hw hl]
  have hb : 0 ≤ B := by unfold B; positivity
  have cover : ∀ xs, StrictRun 0 xs 1 → xs.length = N → U < score e xs →
      xs ∈ Lean16C.BoundedStrictFamily N B := by
    intro xs h l hscore
    obtain ⟨bs,hbs⟩ := strictRunSync_of_strictRun h
    apply Lean17A.mem_boundedStrictFamily_of_chainMeanSum hbs l
    rw [← total_eq hbs]
    have b : total xs ≤ (C-U)/e := by
      apply (le_div_iff₀ he).mpr
      unfold score at hscore
      nlinarith [crude xs h l]
    unfold B
    linarith
  obtain ⟨x,hx,lx,high,mx⟩ := attain_score hu hb he ih crude cover ⟨w,cover w hw hl hs,hs⟩
  exact ⟨e,x,he,he1,hx,lx,high,mx⟩

theorem balanced_compare {e : ℝ} {xs ys : List Step} (he : e < 1)
    (hx : price xs = total xs) (hy : price ys = total ys)
    (h : score e ys ≤ score e xs) : price ys ≤ price xs := by
  unfold score at h
  rw [← hx,← hy] at h
  exact le_of_mul_le_mul_left (by linarith : (1-e)*price ys ≤ (1-e)*price xs) (by linarith)

#print axioms global_bad
#print axioms balanced_compare
end DT.Penalty
