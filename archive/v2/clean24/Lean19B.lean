import PathBase

/-!
# Lean19B：同号曲线分支单调性（`enabled_mono`）

本文件对应《精确上界证明.md》第 4 节（式 (3)、(4)、(6)）与 `Round19.md` 的 B 组任务：
- 在 `0 ≤ U ≤ 1.6`、`Cts K0`、以及论文性质一的二点比较（`z ∈ [-0.891, 0.592]`）假设下，
- 对 `0 ≤ a ≤ b ≤ π/2`、`g = phase θ a`、`h = phase θ b`、`Z_inv a g y = Z_inv b h v`，
  以及两侧均位于启用区 `enableRegion a g y`、`enableRegion b h v` 的情形，
- 利用 `Dmin_attained`、`F_Dq_eq` 与 `same_sign_drift_mono`（**不假设** `F_Dq` 单调，
  而是先直接证明固定 `q ∈ QDom` 时的 `F_Dq_mono`），
- 证毕 `enabled_mono`：
  `F_K U (fun _ g' y' => Dmin U K0 g' y') a g y ≤ F_K U (fun _ g' y' => Dmin U K0 g' y') b h v`。
- 并附带一个推论 `K_pw_enabled_mono`：若外层 `B_prof` 在同一对端点上也满足 `F_K` 非减，
  则分段势函数 `K_pw U K0` 在启用急角分支上满足 `F_K` 非减。

说明：本文件零 `sorry`、零 `admit`、零 `native_decide`、零自定义公理。
-/

open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper

namespace DT.Path19

noncomputable section

/-- `ZDom = [-0.879, 0.592]` 包含于论文性质一使用的 `[-0.891, 0.592]`。 -/
theorem ZDom_subset_prop1Dom : ZDom ⊆ Icc (-891 / 1000 : ℝ) (592 / 1000) := by
  intro z hz
  unfold ZDom at hz
  exact ⟨by linarith [hz.1], hz.2⟩

/-- `g ∈ GDom` 且 `q ∈ QDom` 时，`g - q ∈ [-0.891, 0.592]`。 -/
theorem sub_mem_prop1Dom {g q : ℝ} (hg : g ∈ GDom) (hq : q ∈ QDom) :
    g - q ∈ Icc (-891 / 1000 : ℝ) (592 / 1000) :=
  ZDom_subset_prop1Dom (sub_mem_ZDom hg hq)

/-- `g ∈ GDom` 蕴含 `-(π / 2) ≤ g ≤ 0.55`。 -/
theorem GDom_bounds {g : ℝ} (hg : g ∈ GDom) : -(π / 2) ≤ g ∧ g ≤ 55 / 100 := by
  unfold GDom gLo gHi at hg
  exact ⟨by linarith [hg.1, Real.pi_gt_three], hg.2⟩

/-- 在急角区间 `[0, π/2]` 上，`phase θ t = θ - sin t` 随 `t` 非增。 -/
theorem phase_le_of_le_acute {θ a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π / 2) :
    phase θ b ≤ phase θ a := by
  unfold phase
  have hsin : sin a ≤ sin b :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hb hab
  linarith

/-- 式 (6) 最后一项 `3.8 * sin a * (-0.763 - (g - q))_+` 在同号急角滑动下非减。 -/
theorem kink_term_mono {a b g h q : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π / 2) (hgh : h ≤ g) :
    (38 / 10 : ℝ) * sin a * max 0 (-763 / 1000 - (g - q)) ≤
      (38 / 10 : ℝ) * sin b * max 0 (-763 / 1000 - (h - q)) := by
  have hsin_a_nn : 0 ≤ sin a :=
    sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith [Real.pi_pos])
  have hsin_ab : sin a ≤ sin b :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hb hab
  have hmax_nn : 0 ≤ max (0 : ℝ) (-763 / 1000 - (g - q)) := le_max_left _ _
  have hmax_le : max (0 : ℝ) (-763 / 1000 - (g - q)) ≤ max 0 (-763 / 1000 - (h - q)) :=
    max_le_max_left 0 (by linarith)
  have h1 : (38 / 10 : ℝ) * sin a * max 0 (-763 / 1000 - (g - q)) ≤
      (38 / 10 : ℝ) * sin b * max 0 (-763 / 1000 - (g - q)) := by
    have : (38 / 10 : ℝ) * sin a ≤ (38 / 10 : ℝ) * sin b := by linarith
    exact mul_le_mul_of_nonneg_right this hmax_nn
  have h2 : (38 / 10 : ℝ) * sin b * max 0 (-763 / 1000 - (g - q)) ≤
      (38 / 10 : ℝ) * sin b * max 0 (-763 / 1000 - (h - q)) := by
    have hsb_nn : 0 ≤ (38 / 10 : ℝ) * sin b := by linarith
    exact mul_le_mul_of_nonneg_left hmax_le hsb_nn
  exact h1.trans h2

/-- 固定 `q ∈ QDom` 时，`F_{D_q}` 在急角同号移动下非减（由 `F_Dq_eq`、性质一与漂移单调直接证得）。 -/
theorem F_Dq_mono {U : ℝ} {K0 : ℝ → ℝ} {θ a b g h y v q : ℝ}
    (hU0 : 0 ≤ U) (hU1 : U ≤ 16 / 10)
    (hprop1 : ∀ t₁ t₂ z₁ z₂ : ℝ,
      0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ π / 2 →
      z₁ ∈ Icc (-891 / 1000 : ℝ) (592 / 1000) →
      z₂ ∈ Icc (-891 / 1000 : ℝ) (592 / 1000) →
      z₁ + sin t₁ = z₂ + sin t₂ →
      F_0 U K0 t₁ z₁ ≤ F_0 U K0 t₂ z₂)
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π / 2)
    (hg : g = phase θ a) (hh : h = phase θ b)
    (hZ : Z_inv a g y = Z_inv b h v)
    (hg_dom : g ∈ GDom) (hh_dom : h ∈ GDom) (hq : q ∈ QDom) :
    F_K U (fun _ g' y' => D_q U K0 q g' y') a g y ≤
      F_K U (fun _ g' y' => D_q U K0 q g' y') b h v := by
  rw [F_Dq_eq, F_Dq_eq]
  have hz1 : g - q ∈ Icc (-891 / 1000 : ℝ) (592 / 1000) := sub_mem_prop1Dom hg_dom hq
  have hz2 : h - q ∈ Icc (-891 / 1000 : ℝ) (592 / 1000) := sub_mem_prop1Dom hh_dom hq
  have hconst : (g - q) + sin a = (h - q) + sin b := by
    rw [hg, hh]; unfold phase; ring
  have hterm1 : F_0 U K0 a (g - q) ≤ F_0 U K0 b (h - q) :=
    hprop1 a b (g - q) (h - q) ha0 hab hb hz1 hz2 hconst
  have hterm2 : U * Z_inv a g y * sin q = U * Z_inv b h v * sin q := by rw [hZ]
  have hθ_lo : -(π / 2) ≤ θ - sin b := by
    have := (GDom_bounds hh_dom).1
    rw [hh] at this; exact this
  have hθ_hi : θ - sin a ≤ 55 / 100 := by
    have := (GDom_bounds hg_dom).2
    rw [hg] at this; exact this
  have hterm3 : (sin a - U * cos a * cos g) * (1 - cos q) ≤
      (sin b - U * cos b * cos h) * (1 - cos q) := by
    have hdrift := same_sign_drift_mono (U := U) (θ := θ) (q := q)
      ha0 hab hb hθ_lo hθ_hi hU0 hU1
    simpa [hg, hh, phase] using hdrift
  have hgh : h ≤ g := by
    rw [hg, hh]
    exact phase_le_of_le_acute ha0 hab hb
  have hterm4 : (38 / 10 : ℝ) * sin a * max 0 (-763 / 1000 - (g - q)) ≤
      (38 / 10 : ℝ) * sin b * max 0 (-763 / 1000 - (h - q)) :=
    kink_term_mono ha0 hab hb hgh
  linarith

/-- 同号曲线分支主定理：`Dmin` 对应的 `F_K` 在启用急角同号移动下非减。 -/
theorem enabled_mono {U : ℝ} {K0 : ℝ → ℝ} {θ a b g h y v : ℝ}
    (hU0 : 0 ≤ U) (hU1 : U ≤ 16 / 10)
    (cts : Cts K0)
    (hprop1 : ∀ t₁ t₂ z₁ z₂ : ℝ,
      0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ π / 2 →
      z₁ ∈ Icc (-891 / 1000 : ℝ) (592 / 1000) →
      z₂ ∈ Icc (-891 / 1000 : ℝ) (592 / 1000) →
      z₁ + sin t₁ = z₂ + sin t₂ →
      F_0 U K0 t₁ z₁ ≤ F_0 U K0 t₂ z₂)
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π / 2)
    (hg : g = phase θ a) (hh : h = phase θ b)
    (hZ : Z_inv a g y = Z_inv b h v)
    (he_a : enableRegion a g y) (he_b : enableRegion b h v) :
    F_K U (fun _ g' y' => Dmin U K0 g' y') a g y ≤
      F_K U (fun _ g' y' => Dmin U K0 g' y') b h v := by
  have hg_dom : g ∈ GDom := ⟨he_a.1, he_a.2.1⟩
  have hh_dom : h ∈ GDom := ⟨he_b.1, he_b.2.1⟩
  obtain ⟨q, hq, hq_eq⟩ := Dmin_attained (U := U) (g := h) (y := v) (cts h hh_dom)
  have hleft : F_K U (fun _ g' y' => Dmin U K0 g' y') a g y ≤
      F_K U (fun _ g' y' => D_q U K0 q g' y') a g y := by
    unfold F_K
    have hDmin_le : Dmin U K0 g y ≤ D_q U K0 q g y :=
      Dmin_le_Dq (cts g hg_dom) hq
    have hsin_nn : 0 ≤ sin a :=
      sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith [Real.pi_pos])
    have := mul_le_mul_of_nonneg_left hDmin_le hsin_nn
    linarith
  have hmid : F_K U (fun _ g' y' => D_q U K0 q g' y') a g y ≤
      F_K U (fun _ g' y' => D_q U K0 q g' y') b h v :=
    F_Dq_mono hU0 hU1 hprop1 ha0 hab hb hg hh hZ hg_dom hh_dom hq
  have hright : F_K U (fun _ g' y' => D_q U K0 q g' y') b h v =
      F_K U (fun _ g' y' => Dmin U K0 g' y') b h v := by
    unfold F_K
    dsimp only
    rw [hq_eq]
  exact (hleft.trans hmid).trans_eq hright

/-- 推论：若外层 `B_prof` 也在该对端点上满足 `F_K` 非减，则 `K_pw` 在启用急角区满足 `F_K` 非减。 -/
theorem K_pw_enabled_mono {U : ℝ} {K0 : ℝ → ℝ} {θ a b g h y v : ℝ}
    (hU0 : 0 ≤ U) (hU1 : U ≤ 16 / 10)
    (cts : Cts K0)
    (hprop1 : ∀ t₁ t₂ z₁ z₂ : ℝ,
      0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ π / 2 →
      z₁ ∈ Icc (-891 / 1000 : ℝ) (592 / 1000) →
      z₂ ∈ Icc (-891 / 1000 : ℝ) (592 / 1000) →
      z₁ + sin t₁ = z₂ + sin t₂ →
      F_0 U K0 t₁ z₁ ≤ F_0 U K0 t₂ z₂)
    (hB : F_K U (B_prof U) a g y ≤ F_K U (B_prof U) b h v)
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π / 2)
    (hg : g = phase θ a) (hh : h = phase θ b)
    (hZ : Z_inv a g y = Z_inv b h v)
    (he_a : enableRegion a g y) (he_b : enableRegion b h v) :
    F_K U (K_pw U K0) a g y ≤ F_K U (K_pw U K0) b h v := by
  have hD := enabled_mono hU0 hU1 cts hprop1 ha0 hab hb hg hh hZ he_a he_b
  have ha_le : a ≤ π / 2 := hab.trans hb
  have hsin_a : 0 ≤ sin a :=
    sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith [Real.pi_pos])
  have hsin_b : 0 ≤ sin b :=
    sin_nonneg_of_nonneg_of_le_pi (ha0.trans hab) (by linarith [Real.pi_pos])
  have hKa : K_pw U K0 a g y = min (B_prof U a g y) (Dmin U K0 g y) := by
    unfold K_pw; simp [ha_le, he_a]
  have hKb : K_pw U K0 b h v = min (B_prof U b h v) (Dmin U K0 h v) := by
    unfold K_pw; simp [hb, he_b]
  have hFa : F_K U (K_pw U K0) a g y =
      min (F_K U (B_prof U) a g y) (F_K U (fun _ g' y' => Dmin U K0 g' y') a g y) := by
    unfold F_K; rw [hKa, mul_min_of_nonneg _ _ hsin_a, add_min]
  have hFb : F_K U (K_pw U K0) b h v =
      min (F_K U (B_prof U) b h v) (F_K U (fun _ g' y' => Dmin U K0 g' y') b h v) := by
    unfold F_K; rw [hKb, mul_min_of_nonneg _ _ hsin_b, add_min]
  rw [hFa, hFb]
  exact min_le_min hB hD

#print axioms F_Dq_mono
#print axioms enabled_mono
#print axioms K_pw_enabled_mono

end
end DT.Path19
