import PathBase
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
namespace DT.Path19
noncomputable section

/-- 相位在 `t ↦ π - t` 下保持不变。 -/
private lemma phase_pi_sub (θ t : ℝ) : phase θ (π - t) = phase θ t := by
  simp [phase, Real.sin_pi_sub]

/-- 高度坐标在 `(Z, t) ↦ (-Z, π - t)` 下反号（分母为零时双方均为 `0`，同样成立）。 -/
private lemma ht_reflect (θ Z t : ℝ) : ht θ (-Z) (π - t) = -ht θ Z t := by
  unfold ht
  rw [phase_pi_sub, Real.cos_pi_sub, Real.sin_pi_sub]
  ring

/-- 内部点条件在 `(Z, t) ↦ (-Z, π - t)` 下等价。 -/
private lemma interiorPt_reflect {θ Z t : ℝ} (h : interiorPt θ Z t) :
    interiorPt θ (-Z) (π - t) := by
  unfold interiorPt at h ⊢
  rw [phase_pi_sub, ht_reflect, abs_neg]
  exact h

/-- 好弧在 `(Z, a, b) ↦ (-Z, π - b, π - a)` 下反射仍为好弧。 -/
private lemma goodArc_reflect {θ Z a b : ℝ} (h : goodArc θ Z a b) :
    goodArc θ (-Z) (π - b) (π - a) := by
  rcases h with ⟨ha0, hab, hbpi, hint⟩
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  intro u hu
  have hu' : π - u ∈ Ioo a b := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  simpa [sub_sub_cancel] using interiorPt_reflect (hint (π - u) hu')

/-- 好弧闭区间上任意一点（含端点及分母为零的情形）均有 `ht θ Z t ∈ Icc (-1) 1`。 -/
private lemma ht_mem_Icc_of_goodArc {θ Z a b t : ℝ} (h : goodArc θ Z a b) (htmem : t ∈ Icc a b) :
    ht θ Z t ∈ Icc (-1 : ℝ) 1 := by
  rcases h with ⟨ha0, hab, hbpi, hint⟩
  let num : ℝ → ℝ := fun u => Z - cos u * sin (phase θ u)
  let den : ℝ → ℝ := fun u => sin u * cos (phase θ u)
  have hnum_cont : Continuous num :=
    continuous_const.sub (Real.continuous_cos.mul (Real.continuous_sin.comp (continuous_const.sub Real.continuous_sin)))
  have hden_cont : Continuous den :=
    Real.continuous_sin.mul (Real.continuous_cos.comp (continuous_const.sub Real.continuous_sin))
  have hclosed : IsClosed {u : ℝ | |num u| ≤ den u} :=
    isClosed_le hnum_cont.abs hden_cont
  have hsub : Ioo a b ⊆ {u : ℝ | |num u| ≤ den u} := by
    intro u hu
    have hi := hint u hu
    have hsin_pos : 0 < sin u :=
      Real.sin_pos_of_pos_of_lt_pi (ha0.trans_lt hu.1) (hu.2.trans_le hbpi)
    have hcos_pos : 0 < cos (phase θ u) :=
      Real.cos_pos_of_mem_Ioo ⟨hi.1, hi.2.1⟩
    have hden_pos : 0 < den u := mul_pos hsin_pos hcos_pos
    have hlt : |num u / den u| < 1 := hi.2.2
    rw [abs_div, abs_of_pos hden_pos, div_lt_one hden_pos] at hlt
    exact hlt.le
  have hle : |num t| ≤ den t := by
    have hcl : closure (Ioo a b) ⊆ {u : ℝ | |num u| ≤ den u} := closure_minimal hsub hclosed
    rw [closure_Ioo hab.ne] at hcl
    exact hcl htmem
  have habs : |ht θ Z t| ≤ 1 := by
    change |num t / den t| ≤ 1
    by_cases hd : den t = 0
    · simp [hd]
    · have hden_pos : 0 < den t := lt_of_le_of_ne (le_trans (abs_nonneg _) hle) (Ne.symm hd)
      rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos]
      exact hle
  exact abs_le.mp habs

/-- `pathF` 在反射变换 `(Z, t) ↦ (-Z, π - t)` 下的反对称恒等式。 -/
private lemma pathF_reflect {U : ℝ} {K0 : ℝ → ℝ} (hs : Seam U K0)
    {θ Z t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ π) (hy : ht θ Z t ∈ Icc (-1 : ℝ) 1) :
    pathF U (K_pw U K0) θ (-Z) (π - t) = -π - pathF U (K_pw U K0) θ Z t := by
  unfold pathF
  rw [phase_pi_sub, ht_reflect]
  exact F_K_reflect (DT.Turn.reflect_full ht0 ht1 hy hs)

/-- 钝角段（`π/2 ≤ a`）由急角假设经反射导出。 -/
private lemma same_of_obtuse {U : ℝ} {K0 : ℝ → ℝ} (hs : Seam U K0)
    (ac : ∀ θ Z a b : ℝ, goodArc θ Z a b → b ≤ π / 2 →
      pathF U (K_pw U K0) θ Z a ≤ pathF U (K_pw U K0) θ Z b)
    {θ Z a b : ℝ} (hgood : goodArc θ Z a b) (ha : π / 2 ≤ a) :
    pathF U (K_pw U K0) θ Z a ≤ pathF U (K_pw U K0) θ Z b := by
  have hgood_r := goodArc_reflect hgood
  have hstep := ac θ (-Z) (π - b) (π - a) hgood_r (by linarith)
  have hya : ht θ Z a ∈ Icc (-1 : ℝ) 1 := ht_mem_Icc_of_goodArc hgood ⟨le_rfl, hgood.2.1.le⟩
  have hyb : ht θ Z b ∈ Icc (-1 : ℝ) 1 := ht_mem_Icc_of_goodArc hgood ⟨hgood.2.1.le, le_rfl⟩
  rw [pathF_reflect hs (hgood.1.trans hgood.2.1.le) hgood.2.2.1 hyb,
      pathF_reflect hs hgood.1 (hgood.2.1.le.trans hgood.2.2.1) hya] at hstep
  linarith

/-- 同号急角单调性延伸到全区间 `[0, π]`（含直角拼接、端点除零与跨直角内部点）。 -/
theorem same_of_acute {U : ℝ} {K0 : ℝ → ℝ} (hs : Seam U K0)
    (ac : ∀ θ Z a b : ℝ, goodArc θ Z a b → b ≤ π / 2 →
      pathF U (K_pw U K0) θ Z a ≤ pathF U (K_pw U K0) θ Z b) :
    Same U (K_pw U K0) := by
  intro θ Z a b hgood
  by_cases hb : b ≤ π / 2
  · exact ac θ Z a b hgood hb
  · by_cases ha : π / 2 ≤ a
    · exact same_of_obtuse hs ac hgood ha
    · have hleft : goodArc θ Z a (π / 2) :=
        ⟨hgood.1, lt_of_not_ge ha, by linarith [Real.pi_pos], fun t ht =>
          hgood.2.2.2 t ⟨ht.1, ht.2.trans (lt_of_not_ge hb)⟩⟩
      have hright : goodArc θ Z (π / 2) b :=
        ⟨by linarith [Real.pi_pos], lt_of_not_ge hb, hgood.2.2.1, fun t ht =>
          hgood.2.2.2 t ⟨(lt_of_not_ge ha).trans ht.1, ht.2⟩⟩
      exact (ac θ Z a (π / 2) hleft le_rfl).trans (same_of_obtuse hs ac hright le_rfl)

#print axioms DT.Path19.same_of_acute

end
end DT.Path19
