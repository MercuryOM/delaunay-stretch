import PathBase

open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper

namespace DT.Path19
noncomputable section

private theorem continuous_chebT (k : ℕ) : Continuous (chebT k) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    change Continuous (fun _ : ℝ => (1 : ℝ))
    exact continuous_const
  | one =>
    change Continuous (fun t : ℝ => t)
    exact continuous_id
  | more k ih0 ih1 =>
    change Continuous (fun t : ℝ => 2 * t * chebT (k + 1) t - chebT k t)
    exact ((continuous_const.mul continuous_id).mul ih1).sub ih0

private theorem continuous_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private theorem continuous_P_prof :
    Continuous (fun p : ℝ × ℝ × ℝ => P_prof p.1 p.2.1 p.2.2) := by
  unfold P_prof
  apply continuous_finset_sum'
  intro i _
  apply continuous_finset_sum'
  intro j _
  apply continuous_finset_sum'
  intro k _
  have h1 : Continuous (fun p : ℝ × ℝ × ℝ => chebT i (1 - p.1 / (π / 2))) :=
    (continuous_chebT i).comp (continuous_const.sub (continuous_fst.div_const (π / 2)))
  have h2 : Continuous (fun p : ℝ × ℝ × ℝ => chebT j (p.2.1 / (π / 2))) :=
    (continuous_chebT j).comp ((continuous_fst.comp continuous_snd).div_const (π / 2))
  have h3 : Continuous (fun p : ℝ × ℝ × ℝ => chebT k p.2.2) :=
    (continuous_chebT k).comp (continuous_snd.comp continuous_snd)
  exact ((continuous_const.mul h1).mul h2).mul h3

private theorem continuous_B_prof (U : ℝ) :
    Continuous (fun p : ℝ × ℝ × ℝ => B_prof U p.1 p.2.1 p.2.2) := by
  unfold B_prof
  have ha : Continuous (fun p : ℝ × ℝ × ℝ => p.2.2) := continuous_snd.comp continuous_snd
  have hg : Continuous (fun p : ℝ × ℝ × ℝ => p.2.1) := continuous_fst.comp continuous_snd
  have hterm1 : Continuous (fun p : ℝ × ℝ × ℝ => p.2.2 * (1 + U * sin p.2.1)) :=
    ha.mul (continuous_const.add (continuous_const.mul (Real.continuous_sin.comp hg)))
  have hterm2 : Continuous (fun p : ℝ × ℝ × ℝ => (1 - p.2.2 ^ 2) * P_prof p.1 p.2.1 p.2.2) :=
    (continuous_const.sub (ha.pow 2)).mul continuous_P_prof
  exact hterm1.add hterm2

private theorem exists_bound_B_prof (U : ℝ) :
    ∃ MB : ℝ, 0 ≤ MB ∧
      ∀ a ∈ Icc (0 : ℝ) π, ∀ g ∈ Icc (-(π / 2)) (π / 2), ∀ y ∈ Icc (-1 : ℝ) 1,
        |B_prof U a g y| ≤ MB := by
  let S : Set (ℝ × ℝ × ℝ) := Icc (0 : ℝ) π ×ˢ (Icc (-(π / 2)) (π / 2) ×ˢ Icc (-1 : ℝ) 1)
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn (continuous_B_prof U).continuousOn
  refine ⟨max 0 C, le_max_left 0 C, ?_⟩
  intro a ha g hg y hy
  have hmem : (a, g, y) ∈ S := ⟨ha, hg, hy⟩
  have hle : |B_prof U a g y| ≤ C := by
    simpa [Real.norm_eq_abs] using hC (a, g, y) hmem
  exact hle.trans (le_max_right 0 C)

private theorem continuousOn_K0_union {K0 : ℝ → ℝ} (cts : Cts K0) :
    ContinuousOn K0 (Icc (gLo - qMax) (gHi + qMax)) := by
  have hq_pos : 0 < qMax := by unfold qMax; norm_num
  have hg_le : gLo ≤ gHi := by unfold gLo gHi; norm_num
  intro z hz
  by_cases hlt : z < gLo
  · have hmem : z ∈ Icc (gLo - qMax) (gLo + qMax) := ⟨hz.1, by linarith⟩
    have hcw : ContinuousWithinAt K0 (Icc (gLo - qMax) (gLo + qMax)) z :=
      cts gLo ⟨le_rfl, hg_le⟩ z hmem
    have hnhds : Icc (gLo - qMax) (gLo + qMax) ∈ 𝓝[Icc (gLo - qMax) (gHi + qMax)] z := by
      have hio : Iio gLo ∈ 𝓝 z := Iio_mem_nhds hlt
      filter_upwards [nhdsWithin_le_nhds hio, self_mem_nhdsWithin] with w hw1 hw2
      exact ⟨hw2.1, by linarith [mem_Iio.mp hw1]⟩
    exact hcw.mono_of_mem_nhdsWithin hnhds
  · by_cases hgt : gHi < z
    · have hmem : z ∈ Icc (gHi - qMax) (gHi + qMax) := ⟨by linarith, hz.2⟩
      have hcw : ContinuousWithinAt K0 (Icc (gHi - qMax) (gHi + qMax)) z :=
        cts gHi ⟨hg_le, le_rfl⟩ z hmem
      have hnhds : Icc (gHi - qMax) (gHi + qMax) ∈ 𝓝[Icc (gLo - qMax) (gHi + qMax)] z := by
        have hio : Ioi gHi ∈ 𝓝 z := Ioi_mem_nhds hgt
        filter_upwards [nhdsWithin_le_nhds hio, self_mem_nhdsWithin] with w hw1 hw2
        exact ⟨by linarith [mem_Ioi.mp hw1], hw2.2⟩
      exact hcw.mono_of_mem_nhdsWithin hnhds
    · have hzg : z ∈ GDom := ⟨not_lt.mp hlt, not_lt.mp hgt⟩
      have hmem : z ∈ Icc (z - qMax) (z + qMax) := ⟨by linarith, by linarith⟩
      have hcw : ContinuousWithinAt K0 (Icc (z - qMax) (z + qMax)) z := cts z hzg z hmem
      have hnhds : Icc (z - qMax) (z + qMax) ∈ 𝓝 z :=
        Icc_mem_nhds (by linarith) (by linarith)
      exact (hcw.continuousAt hnhds).continuousWithinAt

private theorem exists_bound_K0 {K0 : ℝ → ℝ} (cts : Cts K0) :
    ∃ MK : ℝ, 0 ≤ MK ∧ ∀ z ∈ Icc (gLo - qMax) (gHi + qMax), |K0 z| ≤ MK := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_K0_union cts)
  refine ⟨max 0 C, le_max_left 0 C, ?_⟩
  intro z hz
  have hle : |K0 z| ≤ C := by
    simpa [Real.norm_eq_abs] using hC z hz
  exact hle.trans (le_max_right 0 C)

private theorem exists_bound_Dmin {U : ℝ} {K0 : ℝ → ℝ} (cts : Cts K0) :
    ∃ MD : ℝ, 0 ≤ MD ∧ ∀ g ∈ GDom, ∀ y ∈ Icc (-1 : ℝ) 1, |Dmin U K0 g y| ≤ MD := by
  obtain ⟨MK, hMK0, hMK⟩ := exists_bound_K0 cts
  refine ⟨MK + (38 / 10 : ℝ) * 2 + |U| + 2, by positivity, ?_⟩
  intro g hg y hy
  obtain ⟨q, hq, hq_eq⟩ := Dmin_attained (U := U) (g := g) (y := y) (cts g hg)
  rw [← hq_eq]
  have hz : g - q ∈ Icc (gLo - qMax) (gHi + qMax) := by
    unfold GDom at hg
    unfold QDom at hq
    exact ⟨by linarith [hg.1, hq.2], by linarith [hg.2, hq.1]⟩
  have hK0_bd : |K0 (g - q)| ≤ MK := hMK (g - q) hz
  have hkink_bd : |(38 / 10 : ℝ) * max 0 (-763 / 1000 - (g - q))| ≤ (38 / 10 : ℝ) * 2 := by
    have hnn : 0 ≤ max (0 : ℝ) (-763 / 1000 - (g - q)) := le_max_left _ _
    have hle : max (0 : ℝ) (-763 / 1000 - (g - q)) ≤ 2 := by
      unfold gLo gHi qMax at hz
      apply max_le <;> linarith [hz.1, hz.2]
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hlin_bd : |U * cos g * y * sin q| ≤ |U| := by
    have hcos : |cos g| ≤ 1 := Real.abs_cos_le_one g
    have hyabs : |y| ≤ 1 := abs_le.mpr hy
    have hsin : |sin q| ≤ 1 := Real.abs_sin_le_one q
    calc |U * cos g * y * sin q|
        = |U| * |cos g| * |y| * |sin q| := by simp [abs_mul]
      _ ≤ |U| * 1 * 1 * 1 := by
          have h1 : |U| * |cos g| ≤ |U| * 1 :=
            mul_le_mul_of_nonneg_left hcos (abs_nonneg U)
          have h2 : |U| * |cos g| * |y| ≤ |U| * 1 * 1 :=
            mul_le_mul h1 hyabs (abs_nonneg y) (by positivity)
          exact mul_le_mul h2 hsin (abs_nonneg (sin q)) (by positivity)
      _ = |U| := by ring
  have hcosq_bd : |1 - cos q| ≤ 2 := by
    have h1 := Real.neg_one_le_cos q
    have h2 := Real.cos_le_one q
    rw [abs_le]
    constructor <;> linarith
  unfold D_q Kbar
  calc |K0 (g - q) + (38 / 10 : ℝ) * max 0 (-763 / 1000 - (g - q)) +
          U * cos g * y * sin q + (1 - cos q)|
      ≤ |K0 (g - q) + (38 / 10 : ℝ) * max 0 (-763 / 1000 - (g - q)) +
          U * cos g * y * sin q| + |1 - cos q| := abs_add_le _ _
    _ ≤ (|K0 (g - q) + (38 / 10 : ℝ) * max 0 (-763 / 1000 - (g - q))| +
          |U * cos g * y * sin q|) + |1 - cos q| := by
        gcongr; exact abs_add_le _ _
    _ ≤ ((|K0 (g - q)| + |(38 / 10 : ℝ) * max 0 (-763 / 1000 - (g - q))|) +
          |U * cos g * y * sin q|) + |1 - cos q| := by
        gcongr; exact abs_add_le _ _
    _ ≤ MK + (38 / 10 : ℝ) * 2 + |U| + 2 := by linarith

private theorem abs_min_le_of_abs_le {x y M : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |min x y| ≤ M := by
  rcases min_choice x y with h | h <;> rwa [h]

theorem bounded_pw {U : ℝ} {K0 : ℝ → ℝ} (cts : Cts K0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a ∈ Set.Icc (0 : ℝ) π, ∀ g ∈ Set.Icc (-(π / 2)) (π / 2),
      ∀ y ∈ Set.Icc (-1 : ℝ) 1, |K_pw U K0 a g y| ≤ M := by
  obtain ⟨MB, hMB0, hMB⟩ := exists_bound_B_prof U
  obtain ⟨MD, _, hMD⟩ := exists_bound_Dmin (U := U) cts
  refine ⟨max MB MD, hMB0.trans (le_max_left MB MD), ?_⟩
  intro a ha g hg y hy
  unfold K_pw
  by_cases hacute : a ≤ π / 2
  · simp only [hacute, ↓reduceIte]
    by_cases hen : enableRegion a g y
    · simp only [hen, ↓reduceIte]
      have hgdom : g ∈ GDom := ⟨hen.1, hen.2.1⟩
      exact abs_min_le_of_abs_le
        ((hMB a ha g hg y hy).trans (le_max_left MB MD))
        ((hMD g hgdom y hy).trans (le_max_right MB MD))
    · simp only [hen, ↓reduceIte]
      exact (hMB a ha g hg y hy).trans (le_max_left MB MD)
  · simp only [hacute, ↓reduceIte, abs_neg]
    have ha' : π - a ∈ Icc (0 : ℝ) π := ⟨by linarith [ha.2], by linarith [ha.1]⟩
    have hy' : -y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    by_cases hen : enableRegion (π - a) g (-y)
    · simp only [hen, ↓reduceIte]
      have hgdom : g ∈ GDom := ⟨hen.1, hen.2.1⟩
      exact abs_min_le_of_abs_le
        ((hMB (π - a) ha' g hg (-y) hy').trans (le_max_left MB MD))
        ((hMD g hgdom (-y) hy').trans (le_max_right MB MD))
    · simp only [hen, ↓reduceIte]
      exact (hMB (π - a) ha' g hg (-y) hy').trans (le_max_left MB MD)

#print axioms bounded_pw

end
end DT.Path19
