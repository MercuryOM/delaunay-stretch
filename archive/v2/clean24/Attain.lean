import CleanLimit
open Real Filter Topology DT.Ladder DT.Lean15E DT.Lean16C
namespace DT.Ladder
theorem disk_box {B : ℝ} (d : DiskRec) (h : d.r ≤ B) : Boxed (2*π*B) d.step := by
  have hb := d.hr.trans h
  constructor
  · refine ⟨dist_nonneg, ?_⟩
    change dist (d.dst true) (d.dst false) ≤ _
    apply (dist_triangle_left _ _ d.toDiskData.ctr).trans
    rw [d.toDiskData.center_stop, d.toDiskData.center_stop]
    change d.r + d.r ≤ _
    nlinarith [mul_le_mul_of_nonneg_right Real.two_le_pi hb]
  · intro i
    have a : radian d.a i ≤ π := by cases i <;> simp [radian,d.ha,d.bound]
    change d.r * (d.v i - d.u i) ∈ Set.Icc _ _
    refine ⟨mul_nonneg d.hr (sub_nonneg.mpr (d.order i)), ?_⟩
    rw [mul_comm (2*π)]
    exact mul_le_mul h (by linarith [d.lo i,d.hi i]) (sub_nonneg.mpr (d.order i)) hb

theorem attain_bad {N : ℕ} {U B : ℝ}
    (hu : π / 2 ≤ U)
    (hB : 0 ≤ B)
    (ih : ∀ L R ys, StrictRun L ys R → ys.length < N → price ys ≤ U * (R - L))
    (bad : ∃ xs ∈ BoundedStrictFamily N B, U < price xs) :
    ∃ xs, StrictRun 0 xs 1 ∧ xs.length = N ∧ U < price xs ∧
      ∀ ys ∈ BoundedStrictFamily N B, price ys ≤ price xs := by
  let F := BoundedStrictFamily N B
  let S := 2*π*B
  have box : ∀ xs ∈ F, ∀ s ∈ xs, Boxed S s := by
    intro xs hx s hs
    obtain ⟨ds,_,rfl,_,_,bd⟩ := hx.2.2
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hs
    exact disk_box d (bd d hd)
  have fixed : ∀ xs ∈ F, xs.length = N := fun _ h => h.1
  obtain ⟨w,hw,gt⟩ := bad
  have bound : BddAbove (price '' F) := by
    refine ⟨0+(N:ℝ)*S,?_⟩
    rintro _ ⟨s,hs,rfl⟩
    rw [← fixed s hs]
    exact (min_le_left _ _).trans (bounded_finish S s (box s hs) (flat 0) 0 (fun _ => le_rfl) true)
  have member : price w ∈ price '' F := ⟨w,hw,rfl⟩
  obtain ⟨u,_,conv,mem⟩ := exists_seq_tendsto_sSup ⟨_,member⟩ bound
  choose seq hf he using mem
  obtain ⟨xs,_,bx,j,hj,t⟩ := compact_tracks seq (fun i => fixed _ (hf i)) (fun i => box _ (hf i))
  have eq : price xs = sSup (price '' F) := tendsto_nhds_unique (price_limit t)
    ((conv.comp hj.tendsto_atTop).congr' (Eventually.of_forall fun n => (he (j n)).symm))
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
  have strict := minimal_bad_strict hu gm hord₀ (by simpa using high) (by rwa [len])
  refine ⟨xs,strict,len,high,fun ys hy => ?_⟩
  rw [eq]
  exact le_csSup bound ⟨ys,hy,rfl⟩
#print axioms attain_bad
end DT.Ladder
