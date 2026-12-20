import Attain
import Radius
open Real Filter Topology DT.Ladder DT.Lean15E DT.Lean16C DT.Ladder.Lean15A DT.Lean16B
namespace DT.Penalty
noncomputable section
def total (xs : List Step) := (xs.map fun s => (s.rail true + s.rail false)/2).sum
def score (e : ℝ) (xs : List Step) := price xs - e * total xs

theorem total_eq {xs : List Step} {bs : List BoundDisk} (h : StrictRunSync 0 xs 1 bs) :
    total xs = chainMeanSum bs := by
  rw [← h.steps_eq]
  unfold total chainMeanSum
  rw [List.map_map]
  rfl

theorem total_nn {xs : List Step} (h : StrictRun 0 xs 1) : 0 ≤ total xs := by
  obtain ⟨bs,hs⟩ := strictRunSync_of_strictRun h
  rw [total_eq hs]
  exact chainMeanSum_nonneg _

theorem score_le {e : ℝ} {xs : List Step} (he : 0 ≤ e) (h : StrictRun 0 xs 1) :
    score e xs ≤ price xs := sub_le_self _ (mul_nonneg he (total_nn h))

theorem total_limit {ss : ℕ → List Step} {zs : List Step} (h : Tracks ss zs) :
    Tendsto (fun n => total (ss n)) atTop (𝓝 (total zs)) := by
  induction h with
  | nil => exact tendsto_const_nhds
  | cons h _ ih =>
    exact (((h.2 true).add (h.2 false)).div_const 2).add ih

theorem attain_score {N : ℕ} {U B C e : ℝ}
    (hu : π / 2 ≤ U) (hB : 0 ≤ B) (he : 0 < e)
    (ih : ∀ L R ys, StrictRun L ys R → ys.length < N → price ys ≤ U * (R - L))
    (crude : ∀ xs, StrictRun 0 xs 1 → xs.length = N → price xs ≤ C)
    (cover : ∀ xs, StrictRun 0 xs 1 → xs.length = N → U < score e xs → xs ∈ BoundedStrictFamily N B)
    (bad : ∃ xs ∈ BoundedStrictFamily N B, U < score e xs) :
    ∃ xs, StrictRun 0 xs 1 ∧ xs.length = N ∧ U < score e xs ∧
      ∀ ys, StrictRun 0 ys 1 → ys.length = N → score e ys ≤ score e xs := by
  let F := BoundedStrictFamily N B
  let S := 2*π*B
  have box : ∀ xs ∈ F, ∀ s ∈ xs, Boxed S s := by
    intro xs hx s hs
    obtain ⟨ds,_,rfl,_,_,bd⟩ := hx.2.2
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hs
    exact disk_box d (bd d hd)
  have fixed : ∀ xs ∈ F, xs.length = N := fun _ h => h.1
  obtain ⟨w,hw,gt⟩ := bad
  have bound : BddAbove (score e '' F) := by
    refine ⟨C,?_⟩
    rintro _ ⟨s,hs,rfl⟩
    exact (score_le he.le hs.2.1).trans (crude s hs.2.1 hs.1)
  have member : score e w ∈ score e '' F := ⟨w,hw,rfl⟩
  obtain ⟨u,_,conv,mem⟩ := exists_seq_tendsto_sSup ⟨_,member⟩ bound
  choose seq hf hval using mem
  obtain ⟨xs,_,bx,j,hj,t⟩ := compact_tracks seq (fun i => fixed _ (hf i)) (fun i => box _ (hf i))
  have eq : score e xs = sSup (score e '' F) := tendsto_nhds_unique ((price_limit t).sub (tendsto_const_nhds.mul (total_limit t)))
    ((conv.comp hj.tendsto_atTop).congr' (Eventually.of_forall fun n => (hval (j n)).symm))
  have high := gt.trans_le (le_csSup bound member)
  rw [← eq] at high
  have hmem : ∀ n, (seq ∘ j) n ∈ BoundedStrictFamily N B := fun n => hf (j n)

  have hrun : ∀ n, StrictRun 0 ((seq ∘ j) n) 1 := fun n => (hmem n).2.1
  have hlen : ∀ n, ((seq ∘ j) n).length = N := fun n => (hmem n).1
  have hbd : ∀ n, ∃ ds : List DiskRec,
      ChainRec ds (pole 0) (pole 1) ∧
      ds.map DiskRec.step = (seq ∘ j) n ∧
      (ds.map DiskRec.x).Pairwise (· < ·) ∧
      (∀ d ∈ ds, 0 < d.x ∧ d.x < 1) ∧
      (∀ d ∈ ds, d.r ≤ B) := fun n => (hmem n).2.2
  obtain ⟨ds, j, hlen₀, hj, hc₀, _, hord₀, hint₀, hrad₀, htr_j, _, hz_branch⟩ :=
    normalized_strictRun_limit_zero_radius_strictOrSingle hrun hlen hB hbd
  have hxs : ds.map DiskRec.step = xs := (tracks_limit_eq_of_subseq hj t htr_j).symm
  have gm := hc₀.toMeasured
  rw [hxs] at gm
  have len : xs.length = N := by rw [← hxs,List.length_map,hlen₀]
  have hp : U < price xs := by
    have nn : 0 ≤ total xs := by
      apply ge_of_tendsto (total_limit t)
      exact Eventually.of_forall fun n => total_nn (hmem n).2.1
    unfold score at high
    linarith [mul_nonneg he.le nn]
  have strict := minimal_bad_strict hu gm hord₀ (by simpa using hp) (by rwa [len])
  refine ⟨xs,strict,len,high,fun ys hy hlen => ?_⟩
  by_cases hy' : U < score e ys
  · rw [eq]
    exact le_csSup bound ⟨ys,cover ys hy hlen hy',rfl⟩
  exact (le_of_not_gt hy').trans high.le
#print axioms attain_score
end
end DT.Penalty
