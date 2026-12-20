import Mixed22

open Real Set Filter Topology DT DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Layer20 DT.Radial21 DT.Lean15G
open scoped RealInnerProductSpace Classical

namespace DT.Lean24K
noncomputable section

/-! ## 第一节：基本三角泰勒不等式（无外部依赖） -/

private lemma sin_le_self_nn {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have hmono : MonotoneOn (fun t => t - Real.sin t) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_id.sub Real.continuous_sin).continuousOn
    · exact (differentiable_id.sub Real.differentiable_sin).differentiableOn
    · intro t _
      have hd : HasDerivAt (fun u => u - Real.sin u) (1 - Real.cos t) t :=
        (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
      rw [hd.deriv]; linarith [Real.cos_le_one t]
  have h := hmono (le_refl (0 : ℝ)) hx hx
  simp at h; linarith

private lemma one_sub_sq_div_two_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hmono : MonotoneOn (fun t => Real.cos t - (1 - t ^ 2 / 2)) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_cos.sub (continuous_const.sub ((continuous_pow 2).div_const 2))).continuousOn
    · exact (Real.differentiable_cos.sub
        ((differentiable_const _).sub ((differentiable_pow 2).div_const 2))).differentiableOn
    · intro t ht
      have ht' : 0 ≤ t := by rw [interior_Ici] at ht; exact ht.le
      have hd : HasDerivAt (fun u => Real.cos u - (1 - u ^ 2 / 2)) (t - Real.sin t) t := by
        have h1 : HasDerivAt (fun u : ℝ => Real.cos u) (-Real.sin t) t := Real.hasDerivAt_cos t
        have h2 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2) (-t) t := by
          have := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)
          exact this.congr_deriv (by ring)
        exact (h1.sub h2).congr_deriv (by ring)
      rw [hd.deriv]; linarith [sin_le_self_nn ht']
  have h := hmono (le_refl (0 : ℝ)) hx hx
  simp at h; linarith

private lemma sub_cube_div_six_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  have hmono : MonotoneOn (fun t => Real.sin t - (t - t ^ 3 / 6)) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_sin.sub (continuous_id.sub ((continuous_pow 3).div_const 6))).continuousOn
    · exact (Real.differentiable_sin.sub
        (differentiable_id.sub ((differentiable_pow 3).div_const 6))).differentiableOn
    · intro t ht
      have ht' : 0 ≤ t := by rw [interior_Ici] at ht; exact ht.le
      have hd : HasDerivAt (fun u => Real.sin u - (u - u ^ 3 / 6))
          (Real.cos t - (1 - t ^ 2 / 2)) t := by
        have h1 : HasDerivAt (fun u : ℝ => Real.sin u) (Real.cos t) t := Real.hasDerivAt_sin t
        have h2 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6) (1 - t ^ 2 / 2) t := by
          have := (hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)
          exact this.congr_deriv (by ring)
        exact h1.sub h2
      rw [hd.deriv]; linarith [one_sub_sq_div_two_le_cos ht']
  have h := hmono (le_refl (0 : ℝ)) hx hx
  simp at h; linarith

private lemma cos_le_one_sub_sq_div_two_add_four {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hmono : MonotoneOn (fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (((continuous_const.sub ((continuous_pow 2).div_const 2)).add
        ((continuous_pow 4).div_const 24)).sub Real.continuous_cos).continuousOn
    · exact (((differentiable_const _).sub ((differentiable_pow 2).div_const 2)).add
        ((differentiable_pow 4).div_const 24) |>.sub Real.differentiable_cos).differentiableOn
    · intro t ht
      have ht' : 0 ≤ t := by rw [interior_Ici] at ht; exact ht.le
      have hd : HasDerivAt (fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u)
          (Real.sin t - (t - t ^ 3 / 6)) t := by
        have h1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24)
            (-t + t ^ 3 / 6) t := by
          have := ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
            ((hasDerivAt_pow 4 t).div_const 24)
          exact this.congr_deriv (by ring)
        have h2 : HasDerivAt (fun u : ℝ => Real.cos u) (-Real.sin t) t := Real.hasDerivAt_cos t
        exact (h1.sub h2).congr_deriv (by ring)
      rw [hd.deriv]; linarith [sub_cube_div_six_le_sin ht']
  have h := hmono (le_refl (0 : ℝ)) hx hx
  simp at h; linarith

/-! ## 第二节：单位圆弧严格内点的支撑法向与幂函数约束 -/

private lemma unitVec_norm_sq (θ : ℝ) : ‖unitVec θ‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [unitVec, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

private lemma inner_unitVec_eq_cos (θ φ : ℝ) :
    ⟪unitVec θ, unitVec φ⟫ = Real.cos (φ - θ) := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, unitVec,
    Real.cos_sub]

/-- `unitVec` 上的 `Support` 统一约束（同时涵盖 `s_p > 0` 外切圆与 `s_p = 0` 支持直线）。
    对任意严格内点 `p = unitVec θ` 与单位圆外点 `q` (`1 < ‖q‖`)，若 `Support K p q s_p v`，则：
    1. `1 ≤ ⟪p, q⟫`；
    2. 对任意 `z ∈ K`，`0 ≤ (‖z‖² - 1)(⟪p, q⟫ - 1) - (‖q‖² - 1)(⟪p, z⟫ - 1)`。 -/
theorem unit_arc_support_power_nonneg {K : Set P} {θ ε s_p : ℝ} {q v : P}
    (hε : 0 < ε)
    (harc : ∀ φ ∈ Ioo (θ - ε) (θ + ε), unitVec φ ∈ K)
    (hq : 1 < ‖q‖)
    (hsup : Support K (unitVec θ) q s_p v) :
    1 ≤ ⟪unitVec θ, q⟫ ∧
    ∀ z ∈ K,
      0 ≤ (‖z‖ ^ 2 - 1) * (⟪unitVec θ, q⟫ - 1) -
          (‖q‖ ^ 2 - 1) * (⟪unitVec θ, z⟫ - 1) := by
  obtain ⟨hs_nn, hnorm_sum, heq_q, hmin_K⟩ := hsup
  let f : ℝ → ℝ := fun φ => val s_p v (unitVec φ)
  have hf_eq (φ : ℝ) : f φ = s_p - 2 * (v 0 * Real.cos φ + v 1 * Real.sin φ) := by
    unfold f val
    rw [unitVec_norm_sq, mul_one]
    have hin : ⟪v, unitVec φ⟫ = v 0 * Real.cos φ + v 1 * Real.sin φ := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, unitVec]
      ring
    rw [hin]
  have hf_deriv : HasDerivAt f (2 * (v 0 * Real.sin θ - v 1 * Real.cos θ)) θ := by
    have hfun : f = fun φ => s_p - 2 * (v 0 * Real.cos φ + v 1 * Real.sin φ) := funext hf_eq
    rw [hfun]
    have hc := (hasDerivAt_const θ s_p).sub
      ((((Real.hasDerivAt_cos θ).const_mul (v 0)).add
        ((Real.hasDerivAt_sin θ).const_mul (v 1))).const_mul 2)
    exact hc.congr_deriv (by ring)
  have hloc : IsLocalMin f θ := by
    have hmem : Ioo (θ - ε) (θ + ε) ∈ 𝓝 θ := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [hmem] with φ hφ
    exact hmin_K (unitVec φ) (harc φ hφ)
  have hzero : 2 * (v 0 * Real.sin θ - v 1 * Real.cos θ) = 0 := hloc.hasDerivAt_eq_zero hf_deriv
  have htan : v 0 * Real.sin θ - v 1 * Real.cos θ = 0 := by linarith
  let α : ℝ := v 0 * Real.cos θ + v 1 * Real.sin θ
  have hv_eq : v = α • unitVec θ := by
    apply PiLp.ext; intro i; fin_cases i
    · change v 0 = α * Real.cos θ
      dsimp only [α]
      linear_combination -(v 0) * Real.sin_sq_add_cos_sq θ + Real.sin θ * htan
    · change v 1 = α * Real.sin θ
      dsimp only [α]
      linear_combination -(v 1) * Real.sin_sq_add_cos_sq θ - Real.cos θ * htan
  have hinner_v (z : P) : ⟪v, z⟫ = α * ⟪unitVec θ, z⟫ := by
    rw [hv_eq, real_inner_smul_left]
  have hα_nn : 0 ≤ α := by
    let δ := min (ε / 2) 1
    have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hδ_le_1 : δ ≤ 1 := min_le_right _ _
    have hmem : θ + δ ∈ Ioo (θ - ε) (θ + ε) := ⟨by linarith, by linarith⟩
    have hle := hmin_K (unitVec (θ + δ)) (harc (θ + δ) hmem)
    simp only [val, unitVec_norm_sq, mul_one, hinner_v, inner_unitVec_eq_cos,
      sub_self, Real.cos_zero, add_sub_cancel_left] at hle
    have hcos_lt : Real.cos δ < 1 := by
      have := Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩
        ⟨hδ_pos.le, by linarith [Real.pi_gt_three]⟩ hδ_pos
      simpa using this
    nlinarith
  have hnorm_v : ‖v‖ = α := by
    rw [hv_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hα_nn]
    have h1 : ‖unitVec θ‖ = 1 := by
      have := unitVec_norm_sq θ
      nlinarith [norm_nonneg (unitVec θ)]
    rw [h1, mul_one]
  have heq_alg : 2 * α * (⟪unitVec θ, q⟫ - 1) = s_p * (‖q‖ ^ 2 - 1) := by
    have h := heq_q
    simp only [val, unitVec_norm_sq, mul_one, hinner_v, inner_unitVec_eq_cos,
      sub_self, Real.cos_zero] at h
    linarith
  have hq2_pos : 0 < ‖q‖ ^ 2 - 1 := by nlinarith [norm_nonneg q]
  have hα_pos : 0 < α := by
    by_contra h
    have hα0 : α = 0 := le_antisymm (not_lt.mp h) hα_nn
    have hs1 : s_p = 1 := by linarith
    rw [hα0, hs1] at heq_alg
    linarith
  have hpq_ge : 1 ≤ ⟪unitVec θ, q⟫ := by
    have : 0 ≤ s_p * (‖q‖ ^ 2 - 1) := mul_nonneg hs_nn hq2_pos.le
    nlinarith
  refine ⟨hpq_ge, ?_⟩
  intro z hz
  have hle_z := hmin_K z hz
  simp only [val, unitVec_norm_sq, mul_one, hinner_v, inner_unitVec_eq_cos,
    sub_self, Real.cos_zero] at hle_z
  have hlin : 2 * α * (⟪unitVec θ, z⟫ - 1) ≤ s_p * (‖z‖ ^ 2 - 1) := by linarith
  have hmul : 2 * α * (⟪unitVec θ, z⟫ - 1) * (‖q‖ ^ 2 - 1) ≤
      s_p * (‖z‖ ^ 2 - 1) * (‖q‖ ^ 2 - 1) :=
    mul_le_mul_of_nonneg_right hlin hq2_pos.le
  have hmul' : 2 * α * ((‖q‖ ^ 2 - 1) * (⟪unitVec θ, z⟫ - 1)) ≤
      2 * α * ((‖z‖ ^ 2 - 1) * (⟪unitVec θ, q⟫ - 1)) := by
    have hrhs : s_p * (‖z‖ ^ 2 - 1) * (‖q‖ ^ 2 - 1) =
        (‖z‖ ^ 2 - 1) * (s_p * (‖q‖ ^ 2 - 1)) := by ring
    rw [hrhs, ← heq_alg] at hmul
    linarith
  nlinarith

/-! ## 第三节：精确常数与 `Iv` 三角界（精度 `10⁻²⁰`） -/

private def thCLoZ : ℤ := 9262606036457533571
private def thCHiZ : ℤ := 9262606036457533614
private def thCIv : Iv := ⟨thCLoZ, thCHiZ⟩

private def betaLoZ : ℤ := 11737393963542466386
private def betaHiZ : ℤ := 11737393963542466429
private def betaIv : Iv := ⟨betaLoZ, betaHiZ⟩

private def th0LoZ : ℤ := 20712606036457533571
private def th0HiZ : ℤ := 20712606036457533614
private def th0Iv : Iv := ⟨th0LoZ, th0HiZ⟩

private def iv21 : Iv := Iv.ofIntScaled (21 * 10 ^ 18)
private def iv688 : Iv := Iv.ofIntScaled (688 * 10 ^ 17)

private lemma iv_mem_bounds {I : Iv} {x : ℝ} {lo hi : ℤ}
    (hx : I.mem x) (hlo : lo ≤ I.lo) (hhi : I.hi ≤ hi) :
    (lo : ℝ) / SR ≤ x ∧ x ≤ (hi : ℝ) / SR := by
  constructor
  · exact (div_le_div_of_nonneg_right (Int.cast_le.mpr hlo) SR_pos.le).trans hx.1
  · exact hx.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hhi) SR_pos.le)

private lemma X_bounds_tight {X : ℝ} (hX : X ∈ Ioo (0 : ℝ) 1) (hcosX : Real.cos X = X) :
    (73908513321516064155 : ℝ) / SR ≤ X ∧ X ≤ (73908513321516064176 : ℝ) / SR := by
  have hXt := DT.Anchored19.dottie_X_tight hX hcosX
  exact ⟨hXt.1, hXt.2⟩

private lemma thCIv_mem {X : ℝ} (hX : X ∈ Ioo (0 : ℝ) 1) (hcosX : Real.cos X = X) :
    thCIv.mem (Real.pi / 2 - 2 * X) := by
  obtain ⟨hXlo, hXhi⟩ := X_bounds_tight hX hcosX
  have hpi_lo : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hpi_hi : Real.pi < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  constructor
  · change (thCLoZ : ℝ) / SR ≤ Real.pi / 2 - 2 * X
    have h1 : (thCLoZ : ℝ) / SR ≤ (3.14159265358979323846 : ℝ) / 2 -
        2 * ((73908513321516064176 : ℝ) / SR) := by unfold thCLoZ SR S; norm_num
    linarith
  · change Real.pi / 2 - 2 * X ≤ (thCHiZ : ℝ) / SR
    have h1 : (3.14159265358979323847 : ℝ) / 2 -
        2 * ((73908513321516064155 : ℝ) / SR) ≤ (thCHiZ : ℝ) / SR := by unfold thCHiZ SR S; norm_num
    linarith

private lemma betaIv_mem {X : ℝ} (hX : X ∈ Ioo (0 : ℝ) 1) (hcosX : Real.cos X = X) :
    betaIv.mem ((21 / 100 : ℝ) - (Real.pi / 2 - 2 * X)) := by
  obtain ⟨ht1, ht2⟩ := thCIv_mem hX hcosX
  constructor
  · change (betaLoZ : ℝ) / SR ≤ (21 / 100 : ℝ) - (Real.pi / 2 - 2 * X)
    change Real.pi / 2 - 2 * X ≤ (thCHiZ : ℝ) / SR at ht2
    have h1 : (betaLoZ : ℝ) / SR = (21 / 100 : ℝ) - (thCHiZ : ℝ) / SR := by
      unfold betaLoZ thCHiZ SR S; norm_num
    linarith
  · change (21 / 100 : ℝ) - (Real.pi / 2 - 2 * X) ≤ (betaHiZ : ℝ) / SR
    change (thCLoZ : ℝ) / SR ≤ Real.pi / 2 - 2 * X at ht1
    have h1 : (betaHiZ : ℝ) / SR = (21 / 100 : ℝ) - (thCLoZ : ℝ) / SR := by
      unfold betaHiZ thCLoZ SR S; norm_num
    linarith

private lemma th0Iv_mem {X : ℝ} (hX : X ∈ Ioo (0 : ℝ) 1) (hcosX : Real.cos X = X) :
    th0Iv.mem ((Real.pi / 2 - 2 * X) + 1145 / 10000) := by
  obtain ⟨ht1, ht2⟩ := thCIv_mem hX hcosX
  constructor
  · change (th0LoZ : ℝ) / SR ≤ (Real.pi / 2 - 2 * X) + 1145 / 10000
    change (thCLoZ : ℝ) / SR ≤ Real.pi / 2 - 2 * X at ht1
    have h1 : (th0LoZ : ℝ) / SR = (thCLoZ : ℝ) / SR + 1145 / 10000 := by
      unfold th0LoZ thCLoZ SR S; norm_num
    linarith
  · change (Real.pi / 2 - 2 * X) + 1145 / 10000 ≤ (th0HiZ : ℝ) / SR
    change Real.pi / 2 - 2 * X ≤ (thCHiZ : ℝ) / SR at ht2
    have h1 : (th0HiZ : ℝ) / SR = (thCHiZ : ℝ) / SR + 1145 / 10000 := by
      unfold th0HiZ thCHiZ SR S; norm_num
    linarith

private lemma iv21_mem : iv21.mem (21 / 100 : ℝ) := by
  have h := Iv.mem_ofIntScaled (21 * 10 ^ 18)
  have heq : ((21 * 10 ^ 18 : ℤ) : ℝ) / SR = (21 / 100 : ℝ) := by unfold SR S; norm_num
  rwa [heq] at h

private lemma iv688_mem : iv688.mem (688 / 1000 : ℝ) := by
  have h := Iv.mem_ofIntScaled (688 * 10 ^ 17)
  have heq : ((688 * 10 ^ 17 : ℤ) : ℝ) / SR = (688 / 1000 : ℝ) := by unfold SR S; norm_num
  rwa [heq] at h

private lemma cos_beta_bounds {X : ℝ} (hX : X ∈ Ioo (0 : ℝ) 1) (hcosX : Real.cos X = X) :
    (99311958 / 10 ^ 8 : ℝ) ≤ Real.cos ((21 / 100 : ℝ) - (Real.pi / 2 - 2 * X)) ∧
    Real.cos ((21 / 100 : ℝ) - (Real.pi / 2 - 2 * X)) ≤ (99311959 / 10 ^ 8 : ℝ) := by
  have h := iv_mem_bounds (Iv.mem_cosMac (betaIv_mem hX hcosX))
    (show (99311958 * 10 ^ 12 : ℤ) ≤ (Iv.cosMac betaIv).lo by decide)
    (show (Iv.cosMac betaIv).hi ≤ (99311959 * 10 ^ 12 : ℤ) by decide)
  exact ⟨by have e : (99311958 / 10 ^ 8 : ℝ) = ((99311958 * 10 ^ 12 : ℤ) : ℝ) / SR := by unfold SR S; norm_num
            linarith [h.1],
         by have e : ((99311959 * 10 ^ 12 : ℤ) : ℝ) / SR = (99311959 / 10 ^ 8 : ℝ) := by unfold SR S; norm_num
            linarith [h.2]⟩

private lemma sin_beta_bounds {X : ℝ} (hX : X ∈ Ioo (0 : ℝ) 1) (hcosX : Real.cos X = X) :
    (11710462 / 10 ^ 8 : ℝ) ≤ Real.sin ((21 / 100 : ℝ) - (Real.pi / 2 - 2 * X)) ∧
    Real.sin ((21 / 100 : ℝ) - (Real.pi / 2 - 2 * X)) ≤ (11710463 / 10 ^ 8 : ℝ) := by
  have hb := betaIv_mem hX hcosX
  have hnn : 0 ≤ (21 / 100 : ℝ) - (Real.pi / 2 - 2 * X) := by
    have h1 : (thCHiZ : ℝ) / SR < (21 / 100 : ℝ) := by unfold thCHiZ SR S; norm_num
    have h2 : Real.pi / 2 - 2 * X ≤ (thCHiZ : ℝ) / SR := (thCIv_mem hX hcosX).2
    linarith
  have h := iv_mem_bounds (Iv.mem_sinMacPos hnn hb)
    (show (11710462 * 10 ^ 12 : ℤ) ≤ (Iv.sinMacPos betaIv).lo by decide)
    (show (Iv.sinMacPos betaIv).hi ≤ (11710463 * 10 ^ 12 : ℤ) by decide)
  exact ⟨by have e : (11710462 / 10 ^ 8 : ℝ) = ((11710462 * 10 ^ 12 : ℤ) : ℝ) / SR := by unfold SR S; norm_num
            linarith [h.1],
         by have e : ((11710463 * 10 ^ 12 : ℤ) : ℝ) / SR = (11710463 / 10 ^ 8 : ℝ) := by unfold SR S; norm_num
            linarith [h.2]⟩

private lemma cos_thC_bounds {X : ℝ} (hX : X ∈ Ioo (0 : ℝ) 1) (hcosX : Real.cos X = X) :
    (9957132726 / 10 ^ 10 : ℝ) ≤ Real.cos (Real.pi / 2 - 2 * X) ∧
    Real.cos (Real.pi / 2 - 2 * X) ≤ (9957132727 / 10 ^ 10 : ℝ) := by
  have h := iv_mem_bounds (Iv.mem_cosMac (thCIv_mem hX hcosX))
    (show (9957132726 * 10 ^ 10 : ℤ) ≤ (Iv.cosMac thCIv).lo by decide)
    (show (Iv.cosMac thCIv).hi ≤ (9957132727 * 10 ^ 10 : ℤ) by decide)
  exact ⟨by have e : (9957132726 / 10 ^ 10 : ℝ) = ((9957132726 * 10 ^ 10 : ℤ) : ℝ) / SR := by unfold SR S; norm_num
            linarith [h.1],
         by have e : ((9957132727 * 10 ^ 10 : ℤ) : ℝ) / SR = (9957132727 / 10 ^ 10 : ℝ) := by unfold SR S; norm_num
            linarith [h.2]⟩

private lemma sin_thC_bounds {X : ℝ} (hX : X ∈ Ioo (0 : ℝ) 1) (hcosX : Real.cos X = X) :
    (924936682 / 10 ^ 10 : ℝ) ≤ Real.sin (Real.pi / 2 - 2 * X) ∧
    Real.sin (Real.pi / 2 - 2 * X) ≤ (924936683 / 10 ^ 10 : ℝ) := by
  have ht := thCIv_mem hX hcosX
  have hnn : 0 ≤ Real.pi / 2 - 2 * X := by
    have h1 : (0 : ℝ) ≤ (thCLoZ : ℝ) / SR := by unfold thCLoZ SR S; norm_num
    have h2 : (thCLoZ : ℝ) / SR ≤ Real.pi / 2 - 2 * X := ht.1
    linarith
  have h := iv_mem_bounds (Iv.mem_sinMacPos hnn ht)
    (show (924936682 * 10 ^ 10 : ℤ) ≤ (Iv.sinMacPos thCIv).lo by decide)
    (show (Iv.sinMacPos thCIv).hi ≤ (924936683 * 10 ^ 10 : ℤ) by decide)
  exact ⟨by have e : (924936682 / 10 ^ 10 : ℝ) = ((924936682 * 10 ^ 10 : ℤ) : ℝ) / SR := by unfold SR S; norm_num
            linarith [h.1],
         by have e : ((924936683 * 10 ^ 10 : ℤ) : ℝ) / SR = (924936683 / 10 ^ 10 : ℝ) := by unfold SR S; norm_num
            linarith [h.2]⟩

private lemma cos_th0_bounds {X : ℝ} (hX : X ∈ Ioo (0 : ℝ) 1) (hcosX : Real.cos X = X) :
    (9786259760 / 10 ^ 10 : ℝ) ≤ Real.cos ((Real.pi / 2 - 2 * X) + 1145 / 10000) ∧
    Real.cos ((Real.pi / 2 - 2 * X) + 1145 / 10000) ≤ (9786259761 / 10 ^ 10 : ℝ) := by
  have h := iv_mem_bounds (Iv.mem_cosMac (th0Iv_mem hX hcosX))
    (show (9786259760 * 10 ^ 10 : ℤ) ≤ (Iv.cosMac th0Iv).lo by decide)
    (show (Iv.cosMac th0Iv).hi ≤ (9786259761 * 10 ^ 10 : ℤ) by decide)
  exact ⟨by have e : (9786259760 / 10 ^ 10 : ℝ) = ((9786259760 * 10 ^ 10 : ℤ) : ℝ) / SR := by unfold SR S; norm_num
            linarith [h.1],
         by have e : ((9786259761 * 10 ^ 10 : ℤ) : ℝ) / SR = (9786259761 / 10 ^ 10 : ℝ) := by unfold SR S; norm_num
            linarith [h.2]⟩

private lemma sin_th0_bounds {X : ℝ} (hX : X ∈ Ioo (0 : ℝ) 1) (hcosX : Real.cos X = X) :
    (2056482410 / 10 ^ 10 : ℝ) ≤ Real.sin ((Real.pi / 2 - 2 * X) + 1145 / 10000) ∧
    Real.sin ((Real.pi / 2 - 2 * X) + 1145 / 10000) ≤ (2056482411 / 10 ^ 10 : ℝ) := by
  have ht := th0Iv_mem hX hcosX
  have hnn : 0 ≤ (Real.pi / 2 - 2 * X) + 1145 / 10000 := by
    have h1 : (0 : ℝ) ≤ (th0LoZ : ℝ) / SR := by unfold th0LoZ SR S; norm_num
    have h2 : (th0LoZ : ℝ) / SR ≤ (Real.pi / 2 - 2 * X) + 1145 / 10000 := ht.1
    linarith
  have h := iv_mem_bounds (Iv.mem_sinMacPos hnn ht)
    (show (2056482410 * 10 ^ 10 : ℤ) ≤ (Iv.sinMacPos th0Iv).lo by decide)
    (show (Iv.sinMacPos th0Iv).hi ≤ (2056482411 * 10 ^ 10 : ℤ) by decide)
  exact ⟨by have e : (2056482410 / 10 ^ 10 : ℝ) = ((2056482410 * 10 ^ 10 : ℤ) : ℝ) / SR := by unfold SR S; norm_num
            linarith [h.1],
         by have e : ((2056482411 * 10 ^ 10 : ℤ) : ℝ) / SR = (2056482411 / 10 ^ 10 : ℝ) := by unfold SR S; norm_num
            linarith [h.2]⟩

private lemma cos_21_bounds :
    (9780309147 / 10 ^ 10 : ℝ) ≤ Real.cos (21 / 100 : ℝ) ∧
    Real.cos (21 / 100 : ℝ) ≤ (9780309148 / 10 ^ 10 : ℝ) := by
  have h := iv_mem_bounds (Iv.mem_cosMac iv21_mem)
    (show (9780309147 * 10 ^ 10 : ℤ) ≤ (Iv.cosMac iv21).lo by decide)
    (show (Iv.cosMac iv21).hi ≤ (9780309148 * 10 ^ 10 : ℤ) by decide)
  exact ⟨by have e : (9780309147 / 10 ^ 10 : ℝ) = ((9780309147 * 10 ^ 10 : ℤ) : ℝ) / SR := by unfold SR S; norm_num
            linarith [h.1],
         by have e : ((9780309148 * 10 ^ 10 : ℤ) : ℝ) / SR = (9780309148 / 10 ^ 10 : ℝ) := by unfold SR S; norm_num
            linarith [h.2]⟩

private lemma sin_21_bounds :
    (2084598998 / 10 ^ 10 : ℝ) ≤ Real.sin (21 / 100 : ℝ) ∧
    Real.sin (21 / 100 : ℝ) ≤ (2084598999 / 10 ^ 10 : ℝ) := by
  have h := iv_mem_bounds (Iv.mem_sinMacPos (by norm_num) iv21_mem)
    (show (2084598998 * 10 ^ 10 : ℤ) ≤ (Iv.sinMacPos iv21).lo by decide)
    (show (Iv.sinMacPos iv21).hi ≤ (2084598999 * 10 ^ 10 : ℤ) by decide)
  exact ⟨by have e : (2084598998 / 10 ^ 10 : ℝ) = ((2084598998 * 10 ^ 10 : ℤ) : ℝ) / SR := by unfold SR S; norm_num
            linarith [h.1],
         by have e : ((2084598999 * 10 ^ 10 : ℤ) : ℝ) / SR = (2084598999 / 10 ^ 10 : ℝ) := by unfold SR S; norm_num
            linarith [h.2]⟩

private lemma cos_688_bounds :
    (7725175460 / 10 ^ 10 : ℝ) ≤ Real.cos (688 / 1000 : ℝ) ∧
    Real.cos (688 / 1000 : ℝ) ≤ (7725175461 / 10 ^ 10 : ℝ) := by
  have h := iv_mem_bounds (Iv.mem_cosMac iv688_mem)
    (show (7725175460 * 10 ^ 10 : ℤ) ≤ (Iv.cosMac iv688).lo by decide)
    (show (Iv.cosMac iv688).hi ≤ (7725175461 * 10 ^ 10 : ℤ) by decide)
  exact ⟨by have e : (7725175460 / 10 ^ 10 : ℝ) = ((7725175460 * 10 ^ 10 : ℤ) : ℝ) / SR := by unfold SR S; norm_num
            linarith [h.1],
         by have e : ((7725175461 * 10 ^ 10 : ℤ) : ℝ) / SR = (7725175461 / 10 ^ 10 : ℝ) := by unfold SR S; norm_num
            linarith [h.2]⟩

private lemma sin_688_bounds :
    (6349934181 / 10 ^ 10 : ℝ) ≤ Real.sin (688 / 1000 : ℝ) ∧
    Real.sin (688 / 1000 : ℝ) ≤ (6349934182 / 10 ^ 10 : ℝ) := by
  have h := iv_mem_bounds (Iv.mem_sinMacPos (by norm_num) iv688_mem)
    (show (6349934181 * 10 ^ 10 : ℤ) ≤ (Iv.sinMacPos iv688).lo by decide)
    (show (Iv.sinMacPos iv688).hi ≤ (6349934182 * 10 ^ 10 : ℤ) by decide)
  exact ⟨by have e : (6349934181 / 10 ^ 10 : ℝ) = ((6349934181 * 10 ^ 10 : ℤ) : ℝ) / SR := by unfold SR S; norm_num
            linarith [h.1],
         by have e : ((6349934182 * 10 ^ 10 : ℤ) : ℝ) / SR = (6349934182 / 10 ^ 10 : ℝ) := by unfold SR S; norm_num
            linarith [h.2]⟩

/-! ## 第四节：`coeffC` 的精确有理上界与非负性 -/

private def coeffCUbList : List ℤ := [
  11014096, 30989764, 31722876, 31476925, 31267389, 31089021, 30937287, 30808285,
  30698663, 30605548, 30526483, 30459367, 30402409, 30354082, 30313086, 30278314,
  30248824, 30223818, 30202615, 30184639, 30169399, 30156479, 30145528, 30136244,
  30128376, 30121707, 30116054, 30111263, 30107202, 30103761, 30100844, 30098372,
  30096277, 30094502, 30092997, 30091722, 30090641, 17513826, 30088949, 28814955
]

private def coeffCUb (i : ℕ) : ℤ := coeffCUbList.getD (min i 39) 28814955

private lemma coeffC_nonneg (i : ℕ) : 0 ≤ coeffC i := by
  unfold coeffC
  have h : min i 45 < 46 := Nat.lt_succ_of_le (min_le_right _ _)
  interval_cases hm : min i 45 <;> norm_num

private lemma coeffC_le_ub (i : ℕ) : coeffC i ≤ (coeffCUb i : ℝ) / 10 ^ 8 := by
  unfold coeffC coeffCUb coeffCUbList
  by_cases hi : i < 39
  · have h1 : min i 45 = i := min_eq_left (by omega)
    have h2 : min i 39 = i := min_eq_left (by omega)
    rw [h1, h2]
    interval_cases i <;> norm_num
  · have h2 : min i 39 = 39 := min_eq_right (by omega)
    rw [h2]
    have h1 : 39 ≤ min i 45 ∧ min i 45 ≤ 45 := ⟨by omega, min_le_right _ _⟩
    have hm_cases : min i 45 = 39 ∨ min i 45 = 40 ∨ min i 45 = 41 ∨
        min i 45 = 42 ∨ min i 45 = 43 ∨ min i 45 = 44 ∨ min i 45 = 45 := by omega
    rcases hm_cases with h | h | h | h | h | h | h <;> rw [h] <;> norm_num

private lemma coeffC_le_one (i : ℕ) : coeffC i ≤ 1 := by
  refine (coeffC_le_ub i).trans ?_
  have h : coeffCUb i ≤ 10 ^ 8 := by
    unfold coeffCUb
    have : ∀ j : Fin 40, coeffCUbList.getD j.val 28814955 ≤ 10 ^ 8 := by decide
    exact this ⟨min i 39, Nat.lt_succ_of_le (min_le_right _ _)⟩
  exact (div_le_one (by norm_num : (0 : ℝ) < 10 ^ 8)).mpr (by exact_mod_cast h)

/-! ## 第五节：递归整数包围与 `i = 1..38` / `i ≥ 39` 统一判定 -/

private def csList : List ℤ := [
  106863, 107130, 107357, 107550, 107714, 107853, 107971, 108072,
  108157, 108229, 108290, 108342, 108386, 108423, 108455, 108481,
  108504, 108523, 108540, 108553, 108565, 108575, 108584, 108591,
  108597, 108602, 108606, 108610, 108613, 108616, 108618, 108620,
  108621, 108623, 108624, 108625, 108626, 108626
]

/-- `wLoNat i / 10^10 ≤ 0.04 * (50/59)^i ≤ wHiNat i / 10^10`（纯整数递推，天生可靠）。 -/
private def wLoNat : ℕ → ℤ
  | 0 => 400000000
  | k + 1 => (wLoNat k * 50) / 59

private def wHiNat : ℕ → ℤ
  | 0 => 400000000
  | k + 1 => (wHiNat k * 50 + 58) / 59

private lemma wNat_bounds (i : ℕ) :
    (wLoNat i : ℝ) / 10 ^ 10 ≤ (4 / 100 : ℝ) * ((118 / 100 : ℝ) ^ i)⁻¹ ∧
    (4 / 100 : ℝ) * ((118 / 100 : ℝ) ^ i)⁻¹ ≤ (wHiNat i : ℝ) / 10 ^ 10 := by
  induction i with
  | zero => simp [wLoNat, wHiNat]; norm_num
  | succ i ih =>
    have hpow : (4 / 100 : ℝ) * ((118 / 100 : ℝ) ^ (i + 1))⁻¹ =
        ((4 / 100 : ℝ) * ((118 / 100 : ℝ) ^ i)⁻¹) * (50 / 59) := by
      rw [pow_succ]; ring
    rw [hpow]
    have hlo_int : wLoNat (i + 1) * 59 ≤ wLoNat i * 50 := by
      change (wLoNat i * 50) / 59 * 59 ≤ wLoNat i * 50
      exact Int.ediv_mul_le _ (by decide)
    have hhi_int : wHiNat i * 50 ≤ wHiNat (i + 1) * 59 := by
      change wHiNat i * 50 ≤ (wHiNat i * 50 + 58) / 59 * 59
      have hmod := Int.emod_lt_of_pos (wHiNat i * 50 + 58) (by decide : (0 : ℤ) < 59)
      have hmod_nn := Int.emod_nonneg (wHiNat i * 50 + 58) (by decide : (59 : ℤ) ≠ 0)
      have hdiv : 59 * ((wHiNat i * 50 + 58) / 59) + (wHiNat i * 50 + 58) % 59 =
          wHiNat i * 50 + 58 := Int.mul_ediv_add_emod _ 59
      omega
    constructor
    · have h1 : (wLoNat (i + 1) : ℝ) * 59 ≤ (wLoNat i : ℝ) * 50 := by exact_mod_cast hlo_int
      linarith [ih.1]
    · have h2 : (wHiNat i : ℝ) * 50 ≤ (wHiNat (i + 1) : ℝ) * 59 := by exact_mod_cast hhi_int
      linarith [ih.2]

private lemma wHiNat_step_mono {a b : ℤ} (hab : a ≤ b) :
    (a * 50 + 58) / 59 ≤ (b * 50 + 58) / 59 :=
  Int.ediv_le_ediv (by decide) (by omega)

private lemma wHiNat_add_le (m n : ℕ) (b : ℤ) (hm : wHiNat m ≤ b) :
    wHiNat (m + n) ≤ (fun x => (x * 50 + 58) / 59)^[n] b := by
  induction n with
  | zero => simpa using hm
  | succ n ih =>
    have heq : wHiNat (m + (n + 1)) = (wHiNat (m + n) * 50 + 58) / 59 := by
      rw [show m + (n + 1) = (m + n) + 1 by omega]; rfl
    rw [heq, Function.iterate_succ_apply']
    exact wHiNat_step_mono ih

private lemma wHiNat_39_le : wHiNat 39 ≤ 630000 := by
  have h1 : wHiNat 10 ≤ 76425789 := by decide
  have h2 : wHiNat 20 ≤ 14602255 :=
    (wHiNat_add_le 10 10 76425789 h1).trans (by decide)
  have h3 : wHiNat 30 ≤ 2789975 :=
    (wHiNat_add_le 20 10 14602255 h2).trans (by decide)
  exact (wHiNat_add_le 30 9 2789975 h3).trans (by decide)

private lemma w_le_tail {i : ℕ} (hi : 39 ≤ i) :
    (4 / 100 : ℝ) * ((118 / 100 : ℝ) ^ i)⁻¹ ≤ 63 / 10 ^ 6 := by
  have h39 := (wNat_bounds 39).2
  have hw39 : wHiNat 39 ≤ 630000 := wHiNat_39_le
  have hw39_r : (wHiNat 39 : ℝ) / 10 ^ 10 ≤ 63 / 10 ^ 6 := by
    have : (wHiNat 39 : ℝ) ≤ 630000 := by exact_mod_cast hw39
    linarith
  have hpow39 : (118 / 100 : ℝ) ^ 39 ≤ (118 / 100 : ℝ) ^ i :=
    pow_le_pow_right₀ (by norm_num) hi
  have hinv39 : ((118 / 100 : ℝ) ^ i)⁻¹ ≤ ((118 / 100 : ℝ) ^ 39)⁻¹ :=
    inv_anti₀ (by positivity) hpow39
  exact (mul_le_mul_of_nonneg_left hinv39 (by norm_num)).trans (h39.trans hw39_r)

private def cbLoZ : ℤ := 99311958
private def cbHiZ : ℤ := 99311959
private def sbHiZ : ℤ := 11710463

/-- 纯整数检验条件 (A)：
    `(59/50) * (cbHi*(1 - sLo²/2 + sHi⁴/24) + sbHi*sHi) < (c²/2 - c⁴*wHi²/24) * (2*cbLo + (109/50)*wLo)` -/
private def checkEntryA (cZ wLo wHi : ℤ) : Bool :=
  let SC : ℤ := 10 ^ 5
  let SW : ℤ := 10 ^ 10
  let SB : ℤ := 10 ^ 8
  let omcNum : ℤ := 12 * cZ ^ 2 * SC ^ 2 * SW ^ 2 - cZ ^ 4 * wHi ^ 2
  let gNum : ℤ := 200 * cbLoZ * SW + 218 * SB * wLo
  let cosNum : ℤ :=
    cbHiZ * (24 * SC ^ 4 * SW ^ 4 - 12 * cZ ^ 2 * wLo ^ 2 * SC ^ 2 * SW ^ 2 + cZ ^ 4 * wHi ^ 4) +
    24 * sbHiZ * cZ * wHi * SC ^ 3 * SW ^ 3
  -- Clear denom 2400 * SB * SC^4 * SW^4:
  -- lhs = omcNum * gNum * SW
  -- rhs = 59 * 2 * cosNum
  decide (118 * cosNum < omcNum * gNum * SW)

/-- 纯整数检验条件 (B)：
    `(c + u)² ≤ (c² - c⁴*wHi²/12)*(1 + wLo*cbLo) - 2*sbHi*c + 1` -/
private def checkEntryB (cZ wLo wHi uZ : ℤ) : Bool :=
  let SC : ℤ := 10 ^ 5
  let SW : ℤ := 10 ^ 10
  let SB : ℤ := 10 ^ 8
  let lhsNum : ℤ :=
    (12 * cZ ^ 2 * SC ^ 2 * SW ^ 2 - cZ ^ 4 * wHi ^ 2) * (SB * SW + wLo * cbLoZ) * SB -
    24 * sbHiZ * cZ * SB * SC ^ 3 * SW ^ 3 +
    12 * SB ^ 2 * SC ^ 4 * SW ^ 3
  let rhsNum : ℤ := 12 * (cZ * SB + uZ * SC) ^ 2 * SC ^ 2 * SW ^ 3
  decide (rhsNum ≤ lhsNum)

private def checkEntry (k : ℕ) : Bool :=
  let cZ := csList.getD k 0
  let wLo := wLoNat (k + 1)
  let wHi := wHiNat (k + 1)
  let uZ := coeffCUb (k + 1)
  decide (0 < cZ) && decide (cZ ≤ 109000) &&
  decide (0 < wLo) && decide (wHi ≤ 350000000) &&
  checkEntryA cZ wLo wHi && checkEntryB cZ wLo wHi uZ

private lemma checkEntry_all : ∀ k : Fin 38, checkEntry k.val = true := by decide

/-! ## 第六节：核心精确代数恒等式与单调性 -/

/-- `Q_s(q, z) := (‖z‖² - 1)(⟪p(s), q⟫ - 1) - (‖q‖² - 1)(⟪p(s), z⟫ - 1)` 在同一射线两点处的精确因式分解。 -/
private lemma Q_ray_identity (θC β s w r : ℝ) :
    let p := unitVec (θC + s)
    let C := unitVec θC
    let d := unitVec (θC + β)
    let q := C + w • d
    let z := C + (r * w) • d
    (‖z‖ ^ 2 - 1) * (⟪p, q⟫ - 1) - (‖q‖ ^ 2 - 1) * (⟪p, z⟫ - 1) =
    (r - 1) * w * (r * w ^ 2 * Real.cos (β - s) -
      (1 - Real.cos s) * (2 * Real.cos β + (r + 1) * w)) := by
  dsimp only
  have hnorm_C : ‖unitVec θC‖ ^ 2 = 1 := unitVec_norm_sq θC
  have hnorm_d : ‖unitVec (θC + β)‖ ^ 2 = 1 := unitVec_norm_sq (θC + β)
  have hCd : ⟪unitVec θC, unitVec (θC + β)⟫ = Real.cos β := by
    rw [inner_unitVec_eq_cos]; congr 1; ring
  have hpC : ⟪unitVec (θC + s), unitVec θC⟫ = Real.cos s := by
    rw [inner_unitVec_eq_cos]; rw [show θC - (θC + s) = -s by ring, Real.cos_neg]
  have hpd : ⟪unitVec (θC + s), unitVec (θC + β)⟫ = Real.cos (β - s) := by
    rw [inner_unitVec_eq_cos]; congr 1; ring
  have hq_sq (t : ℝ) : ‖unitVec θC + t • unitVec (θC + β)‖ ^ 2 =
      1 + 2 * t * Real.cos β + t ^ 2 := by
    rw [norm_add_sq_real, norm_smul, hnorm_C, mul_pow, hnorm_d, mul_one,
      real_inner_smul_right, hCd, Real.norm_eq_abs, sq_abs]
    ring
  have hp_q (t : ℝ) : ⟪unitVec (θC + s), unitVec θC + t • unitVec (θC + β)⟫ =
      Real.cos s + t * Real.cos (β - s) := by
    rw [inner_add_right, real_inner_smul_right, hpC, hpd]
  rw [hq_sq (r * w), hq_sq w, hp_q w, hp_q (r * w)]
  ring

/-- 射线点到圆弧点的距离平方展开式。 -/
private lemma dist_arc_ray_sq (θC β s w : ℝ) :
    dist (unitVec (θC + s)) (unitVec θC + w • unitVec (θC + β)) ^ 2 =
    2 * (1 - Real.cos s) * (1 + w * Real.cos β) - 2 * w * Real.sin β * Real.sin s + w ^ 2 := by
  have hnorm_p : ‖unitVec (θC + s)‖ ^ 2 = 1 := unitVec_norm_sq (θC + s)
  have hnorm_C : ‖unitVec θC‖ ^ 2 = 1 := unitVec_norm_sq θC
  have hnorm_d : ‖unitVec (θC + β)‖ ^ 2 = 1 := unitVec_norm_sq (θC + β)
  have hCd : ⟪unitVec θC, unitVec (θC + β)⟫ = Real.cos β := by
    rw [inner_unitVec_eq_cos]; congr 1; ring
  have hpC : ⟪unitVec (θC + s), unitVec θC⟫ = Real.cos s := by
    rw [inner_unitVec_eq_cos]; rw [show θC - (θC + s) = -s by ring, Real.cos_neg]
  have hpd : ⟪unitVec (θC + s), unitVec (θC + β)⟫ = Real.cos (β - s) := by
    rw [inner_unitVec_eq_cos]; congr 1; ring
  have hq_sq : ‖unitVec θC + w • unitVec (θC + β)‖ ^ 2 = 1 + 2 * w * Real.cos β + w ^ 2 := by
    rw [norm_add_sq_real, norm_smul, hnorm_C, mul_pow, hnorm_d, mul_one,
      real_inner_smul_right, hCd, Real.norm_eq_abs, sq_abs]
    ring
  have hp_q : ⟪unitVec (θC + s), unitVec θC + w • unitVec (θC + β)⟫ =
      Real.cos s + w * Real.cos (β - s) := by
    rw [inner_add_right, real_inner_smul_right, hpC, hpd]
  rw [dist_eq_norm, norm_sub_sq_real, hnorm_p, hq_sq, hp_q, Real.cos_sub]
  ring

/-- 单位圆上两点的弦长不超过弧长。 -/
private lemma dist_unitVec_le_sub {a b : ℝ} (hab : a ≤ b) :
    dist (unitVec a) (unitVec b) ≤ b - a := by
  have hsq : dist (unitVec a) (unitVec b) ^ 2 = 2 * (1 - Real.cos (b - a)) := by
    rw [dist_eq_norm, norm_sub_sq_real, unitVec_norm_sq, unitVec_norm_sq, inner_unitVec_eq_cos]
    ring
  have hcos : 1 - (b - a) ^ 2 / 2 ≤ Real.cos (b - a) := one_sub_sq_div_two_le_cos (by linarith)
  have hle : dist (unitVec a) (unitVec b) ^ 2 ≤ (b - a) ^ 2 := by linarith
  nlinarith [dist_nonneg (x := unitVec a) (y := unitVec b)]

/-- 三角不等式推论：`dist(p(s), q) - s` 关于 `s` 单调非增。 -/
private lemma dist_sub_s_antitone (θC : ℝ) (q : P) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    dist (unitVec (θC + s₂)) q - s₂ ≤ dist (unitVec (θC + s₁)) q - s₁ := by
  have htri : dist (unitVec (θC + s₂)) q ≤
      dist (unitVec (θC + s₂)) (unitVec (θC + s₁)) + dist (unitVec (θC + s₁)) q :=
    dist_triangle _ _ _
  have hchord : dist (unitVec (θC + s₂)) (unitVec (θC + s₁)) ≤ s₂ - s₁ := by
    rw [dist_comm]
    simpa using dist_unitVec_le_sub (a := θC + s₁) (b := θC + s₂) (by linarith)
  linarith

/-- `(1 - cos s) / cos(β - s)` 在 `[0, 2X]` 上严格递增（导数分子 `sin β - sin(β - s) > 0`）。 -/
private lemma ratio_strictMonoOn {β Smax : ℝ}
    (_hβ0 : 0 < β) (hβ_hi : β < Real.pi / 2)
    (hSmax : Smax < β + Real.pi / 2) :
    StrictMonoOn (fun s => (1 - Real.cos s) / Real.cos (β - s)) (Icc 0 Smax) := by
  have hcos_pos : ∀ s ∈ Icc 0 Smax, 0 < Real.cos (β - s) := by
    intro s hs
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.2], by linarith [hs.1]⟩
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 Smax)
  · intro s hs
    exact ((continuous_const.sub Real.continuous_cos).continuousAt.div
      (Real.continuous_cos.comp (continuous_const.sub continuous_id)).continuousAt
      (hcos_pos s hs).ne').continuousWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    have hs_icc : s ∈ Icc 0 Smax := ⟨hs.1.le, hs.2.le⟩
    have hcpos := hcos_pos s hs_icc
    have hd1 : HasDerivAt (fun t : ℝ => 1 - Real.cos t) (Real.sin s) s :=
      ((hasDerivAt_const s (1 : ℝ)).sub (Real.hasDerivAt_cos s)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun t : ℝ => Real.cos (β - t)) (Real.sin (β - s)) s := by
      have hsub : HasDerivAt (fun t : ℝ => β - t) (-1) s :=
        ((hasDerivAt_const s β).sub (hasDerivAt_id s)).congr_deriv (by ring)
      exact (Real.hasDerivAt_cos (β - s)).comp s hsub |>.congr_deriv (by ring)
    have hdiv : HasDerivAt (fun t : ℝ => (1 - Real.cos t) / Real.cos (β - t))
        ((Real.sin s * Real.cos (β - s) - (1 - Real.cos s) * Real.sin (β - s)) /
          Real.cos (β - s) ^ 2) s :=
      hd1.div hd2 hcpos.ne'
    have hnum_eq : Real.sin s * Real.cos (β - s) - (1 - Real.cos s) * Real.sin (β - s) =
        Real.sin β - Real.sin (β - s) := by
      have hsum : Real.sin (s + (β - s)) = Real.sin s * Real.cos (β - s) +
          Real.cos s * Real.sin (β - s) := Real.sin_add s (β - s)
      have hsβ : s + (β - s) = β := by ring
      rw [hsβ] at hsum; linarith
    rw [hdiv.deriv, hnum_eq]
    have hsin_lt : Real.sin (β - s) < Real.sin β :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (by linarith [hs.2]) hβ_hi.le (by linarith [hs.1])
    exact div_pos (by linarith) (sq_pos_of_pos hcpos)

/-- 由 `Q_s(q_i, q_{i-1}) ≥ 0` 推出 `s < c * w` 与 `dist(p(s), q_i) ≥ s + w * coeffC i`。 -/
private lemma guard_ray_exclude_of_AB {X s w c : ℝ} {i : ℕ}
    (hX : X ∈ Ioo (0 : ℝ) 1) (hcosX : Real.cos X = X)
    (hs_pos : 0 < s) (hs_hi : s ≤ 2 * X)
    (hw_pos : 0 < w)
    (hc_pos : 0 < c)
    (hcw_le : c * w ≤ 2 * X)
    (hA : let β := (21 / 100 : ℝ) - (Real.pi / 2 - 2 * X)
          (59 / 50 : ℝ) * w ^ 2 * Real.cos (β - c * w) <
          (1 - Real.cos (c * w)) * (2 * Real.cos β + (109 / 50 : ℝ) * w))
    (hB : let β := (21 / 100 : ℝ) - (Real.pi / 2 - 2 * X)
          (c * w + w * coeffC i) ^ 2 ≤
          2 * (1 - Real.cos (c * w)) * (1 + w * Real.cos β) -
            2 * w * Real.sin β * Real.sin (c * w) + w ^ 2)
    (hQ : let θC := Real.pi / 2 - 2 * X
          let β := (21 / 100 : ℝ) - θC
          0 ≤ (‖unitVec θC + ((118 / 100 : ℝ) * w) • unitVec (θC + β)‖ ^ 2 - 1) *
                (⟪unitVec (θC + s), unitVec θC + w • unitVec (θC + β)⟫ - 1) -
              (‖unitVec θC + w • unitVec (θC + β)‖ ^ 2 - 1) *
                (⟪unitVec (θC + s), unitVec θC + ((118 / 100 : ℝ) * w) • unitVec (θC + β)⟫ - 1)) :
    s + w * coeffC i ≤ dist (unitVec ((Real.pi / 2 - 2 * X) + s))
      (unitVec (Real.pi / 2 - 2 * X) + w • unitVec (21 / 100 : ℝ)) := by
  set θC := Real.pi / 2 - 2 * X
  set β := (21 / 100 : ℝ) - θC
  have hθC_add : θC + β = (21 / 100 : ℝ) := by dsimp [θC, β]; ring
  obtain ⟨hb1, hb2⟩ := betaIv_mem hX hcosX
  change (betaLoZ : ℝ) / SR ≤ β at hb1
  change β ≤ (betaHiZ : ℝ) / SR at hb2
  have hβ0 : 0 < β := lt_of_lt_of_le (by unfold betaLoZ SR S; norm_num) hb1
  have hβ_hi : β < Real.pi / 2 :=
    lt_of_le_of_lt hb2 (by unfold betaHiZ SR S; linarith [Real.pi_gt_d20])
  obtain ⟨_, hXhi⟩ := X_bounds_tight hX hcosX
  have h2X_lt : 2 * X < β + Real.pi / 2 := by
    have : X ≤ (74 / 100 : ℝ) := le_trans hXhi (by unfold SR S; norm_num)
    linarith [Real.pi_gt_d20, hβ0]
  have hcos_pos_s : 0 < Real.cos (β - s) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hs_hi, h2X_lt], by linarith [hs_pos, hβ_hi]⟩
  have hcos_pos_cw : 0 < Real.cos (β - c * w) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hcw_le, h2X_lt],
      by linarith [mul_pos hc_pos hw_pos, hβ_hi]⟩
  have hcb_pos : 0 < Real.cos β :=
    lt_of_lt_of_le (by norm_num) (cos_beta_bounds hX hcosX).1
  have hden_pos : 0 < 2 * Real.cos β + (109 / 50 : ℝ) * w := by linarith only [hcb_pos, hw_pos]
  have hid := Q_ray_identity θC β s w (118 / 100)
  dsimp only at hid hQ hA hB
  rw [hid] at hQ
  have hQ' : 0 ≤ (118 / 100 : ℝ) * w ^ 2 * Real.cos (β - s) -
      (1 - Real.cos s) * (2 * Real.cos β + (109 / 50 : ℝ) * w) := by
    have hfact : 0 < ((118 / 100 : ℝ) - 1) * w := by linarith only [hw_pos]
    have heq1 : ((118 / 100 : ℝ) + 1) = (109 / 50 : ℝ) := by norm_num
    rw [heq1] at hQ
    exact nonneg_of_mul_nonneg_right hQ hfact
  have hrat_s : (1 - Real.cos s) / Real.cos (β - s) ≤
      (59 / 50 : ℝ) * w ^ 2 / (2 * Real.cos β + (109 / 50 : ℝ) * w) := by
    rw [div_le_div_iff₀ hcos_pos_s hden_pos]
    have heq2 : (59 / 50 : ℝ) = (118 / 100 : ℝ) := by norm_num
    rw [heq2]; linarith only [hQ']
  have hrat_cw : (59 / 50 : ℝ) * w ^ 2 / (2 * Real.cos β + (109 / 50 : ℝ) * w) <
      (1 - Real.cos (c * w)) / Real.cos (β - c * w) := by
    rw [div_lt_div_iff₀ hden_pos hcos_pos_cw]
    linarith only [hA]
  have hrat_lt : (1 - Real.cos s) / Real.cos (β - s) <
      (1 - Real.cos (c * w)) / Real.cos (β - c * w) := lt_of_le_of_lt hrat_s hrat_cw
  have hmono := ratio_strictMonoOn hβ0 hβ_hi h2X_lt
  have hs_le_cw : s ≤ c * w := by
    by_contra h
    have hlt : c * w < s := not_le.mp h
    have := hmono ⟨(mul_pos hc_pos hw_pos).le, hcw_le⟩ ⟨hs_pos.le, hs_hi⟩ hlt
    linarith only [this, hrat_lt]
  rw [← hθC_add]
  have hdist_cw : c * w + w * coeffC i ≤
      dist (unitVec (θC + c * w)) (unitVec θC + w • unitVec (θC + β)) := by
    have hd_sq := dist_arc_ray_sq θC β (c * w) w
    have hlhs_nn : 0 ≤ c * w + w * coeffC i :=
      add_nonneg (mul_pos hc_pos hw_pos).le (mul_nonneg hw_pos.le (coeffC_nonneg i))
    have hsq_le : (c * w + w * coeffC i) ^ 2 ≤
        dist (unitVec (θC + c * w)) (unitVec θC + w • unitVec (θC + β)) ^ 2 := by
      rw [hd_sq]; exact hB
    exact (sq_le_sq₀ hlhs_nn dist_nonneg).mp hsq_le
  have hanti := dist_sub_s_antitone θC (unitVec θC + w • unitVec (θC + β)) hs_le_cw
  linarith only [hdist_cw, hanti]

/-! ## 第七节：从 `p.built.K` 提取真实隶属关系 -/

private lemma central_mem_K (p : Plan) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    centralArcPt p.X u ∈ p.built.K := by
  have h1 : centralArcPt p.X u ∈ p.Core := by
    refine ⟨(centralArcPt p.X u, centralArcLabel p.X u), ?_, rfl⟩
    exact Or.inl (Or.inl (Or.inl ⟨u, hu, rfl⟩))
  exact Or.inl (Or.inl (Or.inl h1))

private lemma mirror_central_mem_K (p : Plan) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    mirrorX (centralArcPt p.X u) ∈ p.built.K := by
  have h1 : centralArcPt p.X u ∈ p.Core := by
    refine ⟨(centralArcPt p.X u, centralArcLabel p.X u), ?_, rfl⟩
    exact Or.inl (Or.inl (Or.inl ⟨u, hu, rfl⟩))
  exact Or.inr ⟨centralArcPt p.X u, Or.inl (Or.inl h1), rfl⟩

private lemma full_central_arc_mem_K (p : Plan) {φ : ℝ}
    (hφ : φ ∈ Icc (Real.pi / 2 - 2 * p.X) (Real.pi / 2 + 2 * p.X)) :
    unitVec φ ∈ p.built.K := by
  have heq := centralArcFull_eq_chart_image p.pars.hX_pos
  have hmem : unitVec φ ∈ centralArcFull p.X := by
    rw [heq]; exact ⟨φ, hφ, rfl⟩
  rcases hmem with ⟨u, hu, hzu⟩ | ⟨_, ⟨u, hu, rfl⟩, hzu⟩
  · rw [← hzu]; exact central_mem_K p hu
  · rw [← hzu]; exact mirror_central_mem_K p hu

private lemma rc_guard_mem_K (p : Plan) (i : ℕ) :
    (Layer20.guard (centralC p.X, 2 * p.X) 0.21 0.04 coeffC i).1 ∈ p.built.K := by
  have h1 : (Layer20.guard (centralC p.X, 2 * p.X) 0.21 0.04 coeffC i).1 ∈ p.Core := by
    refine ⟨Layer20.guard (centralC p.X, 2 * p.X) 0.21 0.04 coeffC i, ?_, rfl⟩
    exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr ⟨i, rfl⟩)))))
  exact Or.inl (Or.inl (Or.inl h1))

private lemma rt_guard_mem_K (p : Plan) (i : ℕ) :
    (Layer20.guard p.topSite 0.688 0.18 coeffT i).1 ∈ p.built.K := by
  have h1 : (Layer20.guard p.topSite 0.688 0.18 coeffT i).1 ∈ p.Core := by
    refine ⟨Layer20.guard p.topSite 0.688 0.18 coeffT i, ?_, rfl⟩
    exact Or.inr (Or.inl (Or.inr (Or.inr ⟨i, rfl⟩)))
  exact Or.inl (Or.inl (Or.inl h1))

/-! ## 第八节：保护点 `i = 0`、`i ∈ [1, 38]`、`i ≥ 39` 的完整排除 -/

private lemma guard_norm_gt_one {X w : ℝ}
    (hX : X ∈ Ioo (0 : ℝ) 1) (hcosX : Real.cos X = X) (hw : 0 < w) :
    1 < ‖unitVec (Real.pi / 2 - 2 * X) + w • unitVec (21 / 100 : ℝ)‖ := by
  set θC := Real.pi / 2 - 2 * X
  set β := (21 / 100 : ℝ) - θC
  have hθC_add : θC + β = (21 / 100 : ℝ) := by dsimp [θC, β]; ring
  have hcb_pos : 0 < Real.cos β :=
    lt_of_lt_of_le (by norm_num) (cos_beta_bounds hX hcosX).1
  have hsq : ‖unitVec θC + w • unitVec (21 / 100 : ℝ)‖ ^ 2 =
      1 + 2 * w * Real.cos β + w ^ 2 := by
    rw [← hθC_add, norm_add_sq_real, norm_smul, unitVec_norm_sq, mul_pow, unitVec_norm_sq,
      mul_one, real_inner_smul_right, inner_unitVec_eq_cos, Real.norm_eq_abs, sq_abs]
    have : θC + β - θC = β := by ring
    rw [this]; ring
  have hgt : 1 < ‖unitVec θC + w • unitVec (21 / 100 : ℝ)‖ ^ 2 := by nlinarith
  nlinarith [norm_nonneg (unitVec θC + w • unitVec (21 / 100 : ℝ))]

/-- 保护点 `i = 0`：由 `rt[0]` 挡住 `s ∈ [0.1145, 2X]`，由距离-标签比较挡住 `s ∈ [0, 0.1145]`。 -/
private lemma rc_guard_zero_exclude (p : Plan) {s : ℝ}
    (hs_pos : 0 < s) (hs_hi : s ≤ 2 * p.X)
    (hQ : let θC := Real.pi / 2 - 2 * p.X
          let q0 := unitVec θC + (4 / 100 : ℝ) • unitVec (21 / 100 : ℝ)
          let z0 := p.T + (18 / 100 : ℝ) • unitVec (688 / 1000 : ℝ)
          0 ≤ (‖z0‖ ^ 2 - 1) * (⟪unitVec (θC + s), q0⟫ - 1) -
              (‖q0‖ ^ 2 - 1) * (⟪unitVec (θC + s), z0⟫ - 1)) :
    s + (4 / 100 : ℝ) * coeffC 0 ≤
      dist (unitVec ((Real.pi / 2 - 2 * p.X) + s))
        (unitVec (Real.pi / 2 - 2 * p.X) + (4 / 100 : ℝ) • unitVec (21 / 100 : ℝ)) := by
  have _ := hs_pos
  have hX := p.ideal.sel.a.hx
  have hcosX := p.ideal.sel.a.eq
  set θC := Real.pi / 2 - 2 * p.X
  set s0 : ℝ := 1145 / 10000
  set q0 : P := unitVec θC + (4 / 100 : ℝ) • unitVec (21 / 100 : ℝ)
  set z0 : P := p.T + (18 / 100 : ℝ) • unitVec (688 / 1000 : ℝ)
  obtain ⟨hcC_lo, hcC_hi⟩ := cos_thC_bounds hX hcosX
  obtain ⟨hsC_lo, hsC_hi⟩ := sin_thC_bounds hX hcosX
  obtain ⟨hc21_lo, hc21_hi⟩ := cos_21_bounds
  obtain ⟨hs21_lo, hs21_hi⟩ := sin_21_bounds
  have hq0_x : q0 0 = Real.cos θC + (4 / 100 : ℝ) * Real.cos (21 / 100 : ℝ) := by
    simp [q0, unitVec]
  have hq0_y : q0 1 = Real.sin θC + (4 / 100 : ℝ) * Real.sin (21 / 100 : ℝ) := by
    simp [q0, unitVec]
  have hq0_x_lo : (1034834509 / 10 ^ 9 : ℝ) ≤ q0 0 := by linarith only [hq0_x, hcC_lo, hc21_lo]
  have hq0_x_hi : q0 0 ≤ (1034834510 / 10 ^ 9 : ℝ) := by linarith only [hq0_x, hcC_hi, hc21_hi]
  have hq0_y_lo : (100832064 / 10 ^ 9 : ℝ) ≤ q0 1 := by linarith only [hq0_y, hsC_lo, hs21_lo]
  have hq0_y_hi : q0 1 ≤ (100832065 / 10 ^ 9 : ℝ) := by linarith only [hq0_y, hsC_hi, hs21_hi]
  have hB : p.Bounds := p.bounds (realized p)
  have hTx := hB.tx
  have hTy := hB.ty
  change (DT.Lean20D.T0Box.lo : ℝ) ≤ p.T 0 ∧ p.T 0 ≤ (DT.Lean20D.T0Box.hi : ℝ) at hTx
  change (DT.Lean20D.T1Box.lo : ℝ) ≤ p.T 1 ∧ p.T 1 ≤ (DT.Lean20D.T1Box.hi : ℝ) at hTy
  unfold DT.Lean20D.T0Box at hTx
  unfold DT.Lean20D.T1Box at hTy
  push_cast at hTx hTy
  obtain ⟨hc688_lo, hc688_hi⟩ := cos_688_bounds
  obtain ⟨hs688_lo, hs688_hi⟩ := sin_688_bounds
  have hz0_x : z0 0 = p.T 0 + (18 / 100 : ℝ) * Real.cos (688 / 1000 : ℝ) := by
    simp [z0, unitVec]
  have hz0_y : z0 1 = p.T 1 + (18 / 100 : ℝ) * Real.sin (688 / 1000 : ℝ) := by
    simp [z0, unitVec]
  have hz0_x_lo : (11859935 / 10 ^ 7 : ℝ) ≤ z0 0 := by linarith only [hz0_x, hTx.1, hc688_lo]
  have hz0_x_hi : z0 0 ≤ (11859940 / 10 ^ 7 : ℝ) := by linarith only [hz0_x, hTx.2, hc688_hi]
  have hz0_y_lo : (384571 / 10 ^ 7 : ℝ) ≤ z0 1 := by linarith only [hz0_y, hTy.1, hs688_lo]
  have hz0_y_hi : z0 1 ≤ (384575 / 10 ^ 7 : ℝ) := by linarith only [hz0_y, hTy.2, hs688_hi]
  by_cases hs_ge : s0 ≤ s
  · exfalso
    have hq0_sq : ‖q0‖ ^ 2 = q0 0 ^ 2 + q0 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
    have hz0_sq : ‖z0‖ ^ 2 = z0 0 ^ 2 + z0 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
    set Q2 : ℝ := ‖q0‖ ^ 2 - 1
    set Z2 : ℝ := ‖z0‖ ^ 2 - 1
    set Vx : ℝ := Z2 * q0 0 - Q2 * z0 0
    set Vy : ℝ := Z2 * q0 1 - Q2 * z0 1
    set K0 : ℝ := Z2 - Q2
    have hq0x_sq_lo := pow_le_pow_left₀ (by norm_num) hq0_x_lo 2
    have hq0x_sq_hi := pow_le_pow_left₀ (by linarith only [hq0_x_lo]) hq0_x_hi 2
    have hq0y_sq_lo := pow_le_pow_left₀ (by norm_num) hq0_y_lo 2
    have hq0y_sq_hi := pow_le_pow_left₀ (by linarith only [hq0_y_lo]) hq0_y_hi 2
    have hz0x_sq_lo := pow_le_pow_left₀ (by norm_num) hz0_x_lo 2
    have hz0x_sq_hi := pow_le_pow_left₀ (by linarith only [hz0_x_lo]) hz0_x_hi 2
    have hz0y_sq_lo := pow_le_pow_left₀ (by norm_num) hz0_y_lo 2
    have hz0y_sq_hi := pow_le_pow_left₀ (by linarith only [hz0_y_lo]) hz0_y_hi 2
    have hQ2_lo : (8104956 / 10 ^ 8 : ℝ) ≤ Q2 := by
      rw [show Q2 = q0 0 ^ 2 + q0 1 ^ 2 - 1 by rw [← hq0_sq]]
      linarith only [hq0x_sq_lo, hq0y_sq_lo]
    have hQ2_hi : Q2 ≤ (8104960 / 10 ^ 8 : ℝ) := by
      rw [show Q2 = q0 0 ^ 2 + q0 1 ^ 2 - 1 by rw [← hq0_sq]]
      linarith only [hq0x_sq_hi, hq0y_sq_hi]
    have hZ2_lo : (4080595 / 10 ^ 7 : ℝ) ≤ Z2 := by
      rw [show Z2 = z0 0 ^ 2 + z0 1 ^ 2 - 1 by rw [← hz0_sq]]
      linarith only [hz0x_sq_lo, hz0y_sq_lo]
    have hZ2_hi : Z2 ≤ (4080608 / 10 ^ 7 : ℝ) := by
      rw [show Z2 = z0 0 ^ 2 + z0 1 ^ 2 - 1 by rw [← hz0_sq]]
      linarith only [hz0x_sq_hi, hz0y_sq_hi]
    have hVx_lo : (3261497 / 10 ^ 7 : ℝ) ≤ Vx := by
      have h1 : (4080595 / 10 ^ 7 : ℝ) * (1034834509 / 10 ^ 9) ≤ Z2 * q0 0 :=
        mul_le_mul hZ2_lo hq0_x_lo (by norm_num) (by linarith only [hZ2_lo])
      have h2 : Q2 * z0 0 ≤ (8104960 / 10 ^ 8 : ℝ) * (11859940 / 10 ^ 7) :=
        mul_le_mul hQ2_hi hz0_x_hi (by linarith only [hz0_x_lo]) (by norm_num)
      change (3261497 / 10 ^ 7 : ℝ) ≤ Z2 * q0 0 - Q2 * z0 0
      linarith only [h1, h2]
    have hVx_hi : Vx ≤ (3261513 / 10 ^ 7 : ℝ) := by
      have h1 : Z2 * q0 0 ≤ (4080608 / 10 ^ 7 : ℝ) * (1034834510 / 10 ^ 9) :=
        mul_le_mul hZ2_hi hq0_x_hi (by linarith only [hq0_x_lo]) (by norm_num)
      have h2 : (8104956 / 10 ^ 8 : ℝ) * (11859935 / 10 ^ 7) ≤ Q2 * z0 0 :=
        mul_le_mul hQ2_lo hz0_x_lo (by norm_num) (by linarith only [hQ2_lo])
      change Z2 * q0 0 - Q2 * z0 0 ≤ (3261513 / 10 ^ 7 : ℝ)
      linarith only [h1, h2]
    have hVy_lo : (380280 / 10 ^ 7 : ℝ) ≤ Vy := by
      have h1 : (4080595 / 10 ^ 7 : ℝ) * (100832064 / 10 ^ 9) ≤ Z2 * q0 1 :=
        mul_le_mul hZ2_lo hq0_y_lo (by norm_num) (by linarith only [hZ2_lo])
      have h2 : Q2 * z0 1 ≤ (8104960 / 10 ^ 8 : ℝ) * (384575 / 10 ^ 7) :=
        mul_le_mul hQ2_hi hz0_y_hi (by linarith only [hz0_y_lo]) (by norm_num)
      change (380280 / 10 ^ 7 : ℝ) ≤ Z2 * q0 1 - Q2 * z0 1
      linarith only [h1, h2]
    have hVy_hi : Vy ≤ (380290 / 10 ^ 7 : ℝ) := by
      have h1 : Z2 * q0 1 ≤ (4080608 / 10 ^ 7 : ℝ) * (100832065 / 10 ^ 9) :=
        mul_le_mul hZ2_hi hq0_y_hi (by linarith only [hq0_y_lo]) (by norm_num)
      have h2 : (8104956 / 10 ^ 8 : ℝ) * (384571 / 10 ^ 7) ≤ Q2 * z0 1 :=
        mul_le_mul hQ2_lo hz0_y_lo (by norm_num) (by linarith only [hQ2_lo])
      change Z2 * q0 1 - Q2 * z0 1 ≤ (380290 / 10 ^ 7 : ℝ)
      linarith only [h1, h2]
    have hK0_lo : (3270099 / 10 ^ 7 : ℝ) ≤ K0 := by
      change (3270099 / 10 ^ 7 : ℝ) ≤ Z2 - Q2; linarith only [hZ2_lo, hQ2_hi]
    have hlin_Q : (‖z0‖ ^ 2 - 1) * (⟪unitVec (θC + s), q0⟫ - 1) -
        (‖q0‖ ^ 2 - 1) * (⟪unitVec (θC + s), z0⟫ - 1) =
        Vx * Real.cos (θC + s) + Vy * Real.sin (θC + s) - K0 := by
      have hinq : ⟪unitVec (θC + s), q0⟫ = Real.cos (θC + s) * q0 0 + Real.sin (θC + s) * q0 1 := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, unitVec]; ring
      have hinz : ⟪unitVec (θC + s), z0⟫ = Real.cos (θC + s) * z0 0 + Real.sin (θC + s) * z0 1 := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, unitVec]; ring
      rw [hinq, hinz]; change Z2 * _ - Q2 * _ = _; dsimp [Vx, Vy, K0]; ring
    dsimp only at hQ
    rw [hlin_Q] at hQ
    set θ0 : ℝ := θC + s0
    set δ : ℝ := s - s0
    have hδ_nn : 0 ≤ δ := by linarith only [hs_ge]
    have hδ_le : δ ≤ Real.pi / 2 := by
      have hθ0_lo : (th0LoZ : ℝ) / SR ≤ θ0 := (th0Iv_mem hX hcosX).1
      have hθ0_nn : 0 ≤ θ0 := le_trans (by unfold th0LoZ SR S; norm_num) hθ0_lo
      have hsum_le : θC + s ≤ Real.pi / 2 := by dsimp [θC]; linarith only [hs_hi]
      linarith only [hθ0_nn, hsum_le]
    have hcos_add : Real.cos (θC + s) =
        Real.cos θ0 * Real.cos δ - Real.sin θ0 * Real.sin δ := by
      have : θC + s = θ0 + δ := by dsimp [θ0, δ]; ring
      rw [this, Real.cos_add]
    have hsin_add : Real.sin (θC + s) =
        Real.sin θ0 * Real.cos δ + Real.cos θ0 * Real.sin δ := by
      have : θC + s = θ0 + δ := by dsimp [θ0, δ]; ring
      rw [this, Real.sin_add]
    obtain ⟨hc0_lo, hc0_hi⟩ := cos_th0_bounds hX hcosX
    obtain ⟨hs0_lo, hs0_hi⟩ := sin_th0_bounds hX hcosX
    change (9786259760 / 10 ^ 10 : ℝ) ≤ Real.cos θ0 at hc0_lo
    change Real.cos θ0 ≤ (9786259761 / 10 ^ 10 : ℝ) at hc0_hi
    change (2056482410 / 10 ^ 10 : ℝ) ≤ Real.sin θ0 at hs0_lo
    change Real.sin θ0 ≤ (2056482411 / 10 ^ 10 : ℝ) at hs0_hi
    have heV_pos : 0 < Vx * Real.cos θ0 + Vy * Real.sin θ0 := by
      have h1 : (3261497 / 10 ^ 7 : ℝ) * (9786259760 / 10 ^ 10) ≤ Vx * Real.cos θ0 :=
        mul_le_mul hVx_lo hc0_lo (by norm_num) (by linarith only [hVx_lo])
      have h2 : (380280 / 10 ^ 7 : ℝ) * (2056482410 / 10 ^ 10) ≤ Vy * Real.sin θ0 :=
        mul_le_mul hVy_lo hs0_lo (by norm_num) (by linarith only [hVy_lo])
      linarith only [h1, h2]
    have hepV_neg : -Vx * Real.sin θ0 + Vy * Real.cos θ0 < 0 := by
      have h1 : (3261497 / 10 ^ 7 : ℝ) * (2056482410 / 10 ^ 10) ≤ Vx * Real.sin θ0 :=
        mul_le_mul hVx_lo hs0_lo (by norm_num) (by linarith only [hVx_lo])
      have h2 : Vy * Real.cos θ0 ≤ (380290 / 10 ^ 7 : ℝ) * (9786259761 / 10 ^ 10) :=
        mul_le_mul hVy_hi hc0_hi (by linarith only [hc0_lo]) (by norm_num)
      linarith only [h1, h2]
    have hsinδ_nn : 0 ≤ Real.sin δ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hδ_nn (by linarith only [hδ_le, Real.pi_pos])
    have hcosδ_le : Real.cos δ ≤ 1 := Real.cos_le_one δ
    have hupper : Vx * Real.cos (θC + s) + Vy * Real.sin (θC + s) ≤
        Vx * Real.cos θ0 + Vy * Real.sin θ0 := by
      rw [hcos_add, hsin_add]
      have heq : Vx * (Real.cos θ0 * Real.cos δ - Real.sin θ0 * Real.sin δ) +
          Vy * (Real.sin θ0 * Real.cos δ + Real.cos θ0 * Real.sin δ) =
          (Vx * Real.cos θ0 + Vy * Real.sin θ0) * Real.cos δ +
          (-Vx * Real.sin θ0 + Vy * Real.cos θ0) * Real.sin δ := by ring
      rw [heq]
      have ht1 : (Vx * Real.cos θ0 + Vy * Real.sin θ0) * Real.cos δ ≤
          (Vx * Real.cos θ0 + Vy * Real.sin θ0) * 1 :=
        mul_le_mul_of_nonneg_left hcosδ_le heV_pos.le
      have ht2 : (-Vx * Real.sin θ0 + Vy * Real.cos θ0) * Real.sin δ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hepV_neg.le hsinδ_nn
      linarith only [ht1, ht2]
    have hlt_K0 : Vx * Real.cos θ0 + Vy * Real.sin θ0 < K0 := by
      have h1 : Vx * Real.cos θ0 ≤ (3261513 / 10 ^ 7 : ℝ) * (9786259761 / 10 ^ 10) :=
        mul_le_mul hVx_hi hc0_hi (by linarith only [hc0_lo]) (by norm_num)
      have h2 : Vy * Real.sin θ0 ≤ (380290 / 10 ^ 7 : ℝ) * (2056482411 / 10 ^ 10) :=
        mul_le_mul hVy_hi hs0_hi (by linarith only [hs0_lo]) (by norm_num)
      linarith only [h1, h2, hK0_lo]
    linarith only [hQ, hupper, hlt_K0]
  · have hs_le : s ≤ s0 := (not_le.mp hs_ge).le
    have hdist_s0 : s0 + (4 / 100 : ℝ) * coeffC 0 ≤ dist (unitVec (θC + s0)) q0 := by
      have hc0_ub : coeffC 0 ≤ (11014096 / 10 ^ 8 : ℝ) := by
        have := coeffC_le_ub 0
        have heq : coeffCUb 0 = 11014096 := by decide
        rwa [heq] at this
      have hlhs_hi : s0 + (4 / 100 : ℝ) * coeffC 0 ≤ (11890564 / 10 ^ 8 : ℝ) := by
        dsimp [s0]; linarith only [hc0_ub]
      obtain ⟨hc0_lo, hc0_hi⟩ := cos_th0_bounds hX hcosX
      obtain ⟨hs0_lo, hs0_hi⟩ := sin_th0_bounds hX hcosX
      have hd_sq : dist (unitVec (θC + s0)) q0 ^ 2 =
          (q0 0 - Real.cos (θC + s0)) ^ 2 + (q0 1 - Real.sin (θC + s0)) ^ 2 := by
        rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, unitVec]; ring
      have hdx : (562085 / 10 ^ 7 : ℝ) ≤ q0 0 - Real.cos (θC + s0) := by linarith only [hq0_x_lo, hc0_hi]
      have hdy : (1048161 / 10 ^ 7 : ℝ) ≤ Real.sin (θC + s0) - q0 1 := by linarith only [hs0_lo, hq0_y_hi]
      have hdx_sq := pow_le_pow_left₀ (by norm_num) hdx 2
      have hdy_sq := pow_le_pow_left₀ (by norm_num) hdy 2
      have hsq_ge : (11890564 / 10 ^ 8 : ℝ) ^ 2 ≤ dist (unitVec (θC + s0)) q0 ^ 2 := by
        rw [hd_sq]
        have heq_y : (q0 1 - Real.sin (θC + s0)) ^ 2 = (Real.sin (θC + s0) - q0 1) ^ 2 := by ring
        rw [heq_y]; linarith only [hdx_sq, hdy_sq]
      have hge := (sq_le_sq₀ (by norm_num) dist_nonneg).mp hsq_ge
      linarith only [hlhs_hi, hge]
    have hanti := dist_sub_s_antitone θC q0 hs_le
    calc s + (4 / 100 : ℝ) * coeffC 0
        = s + ((s0 + (4 / 100 : ℝ) * coeffC 0) - s0) := by ring
      _ ≤ s + (dist (unitVec (θC + s0)) q0 - s0) := by linarith only [hdist_s0]
      _ ≤ s + (dist (unitVec (θC + s)) q0 - s) := by linarith only [hanti]
      _ = dist (unitVec (θC + s)) q0 := by ring

/-- 保护点 `1 ≤ i ≤ 38`：利用 `checkEntry_all` 核验证书一次性闭合。 -/
private lemma rc_guard_mid_exclude (p : Plan) (k : ℕ) (hk : k < 38) {s : ℝ}
    (hs_pos : 0 < s) (hs_hi : s ≤ 2 * p.X)
    (hQ : let θC := Real.pi / 2 - 2 * p.X
          let w : ℝ := (4 / 100 : ℝ) * ((118 / 100 : ℝ) ^ (k + 1))⁻¹
          let β := (21 / 100 : ℝ) - θC
          0 ≤ (‖unitVec θC + ((118 / 100 : ℝ) * w) • unitVec (θC + β)‖ ^ 2 - 1) *
                (⟪unitVec (θC + s), unitVec θC + w • unitVec (θC + β)⟫ - 1) -
              (‖unitVec θC + w • unitVec (θC + β)‖ ^ 2 - 1) *
                (⟪unitVec (θC + s), unitVec θC + ((118 / 100 : ℝ) * w) • unitVec (θC + β)⟫ - 1)) :
    s + (4 / 100 : ℝ) * ((118 / 100 : ℝ) ^ (k + 1))⁻¹ * coeffC (k + 1) ≤
      dist (unitVec ((Real.pi / 2 - 2 * p.X) + s))
        (unitVec (Real.pi / 2 - 2 * p.X) +
          ((4 / 100 : ℝ) * ((118 / 100 : ℝ) ^ (k + 1))⁻¹) • unitVec (21 / 100 : ℝ)) := by
  have hX := p.ideal.sel.a.hx
  have hcosX := p.ideal.sel.a.eq
  set w : ℝ := (4 / 100 : ℝ) * ((118 / 100 : ℝ) ^ (k + 1))⁻¹
  set cZ : ℤ := csList.getD k 0
  set wLoZ : ℤ := wLoNat (k + 1)
  set wHiZ : ℤ := wHiNat (k + 1)
  set uZ : ℤ := coeffCUb (k + 1)
  set c : ℝ := (cZ : ℝ) / 10 ^ 5
  set wLo : ℝ := (wLoZ : ℝ) / 10 ^ 10
  set wHi : ℝ := (wHiZ : ℝ) / 10 ^ 10
  set u : ℝ := (uZ : ℝ) / 10 ^ 8
  set cbL : ℝ := (cbLoZ : ℝ) / 10 ^ 8
  set cbH : ℝ := (cbHiZ : ℝ) / 10 ^ 8
  set sbH : ℝ := (sbHiZ : ℝ) / 10 ^ 8
  set β : ℝ := (21 / 100 : ℝ) - (Real.pi / 2 - 2 * p.X)
  have hchk := checkEntry_all ⟨k, hk⟩
  unfold checkEntry checkEntryA checkEntryB at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hcZ_pos, hcZ_hi⟩, hwLo_pos⟩, hwHi_hi⟩, hAI⟩, hBI⟩ := hchk
  have hc_pos : 0 < c := div_pos (by exact_mod_cast hcZ_pos) (by norm_num)
  have hc_hi : c ≤ 109 / 100 := by
    have : (cZ : ℝ) ≤ 109000 := by exact_mod_cast hcZ_hi
    dsimp [c]; linarith
  have hw_pos : 0 < w := by positivity
  obtain ⟨hw_lo, hw_hi⟩ := wNat_bounds (k + 1)
  have hwLo_pos_r : 0 < wLo := div_pos (by exact_mod_cast hwLo_pos) (by norm_num)
  have hwHi_hi_r : wHi ≤ 35 / 1000 := by
    have : (wHiZ : ℝ) ≤ 350000000 := by exact_mod_cast hwHi_hi
    dsimp [wHi]; linarith
  have hcw_pos : 0 < c * w := mul_pos hc_pos hw_pos
  have hwHi_nn : 0 ≤ wHi := le_trans hwLo_pos_r.le (le_trans hw_lo hw_hi)
  have hcw_hi_r : c * wHi ≤ 4 / 100 := by
    have := mul_le_mul hc_hi hwHi_hi_r hwHi_nn (by norm_num)
    linarith only [this]
  have hcw_le_r : c * w ≤ c * wHi := mul_le_mul_of_nonneg_left hw_hi hc_pos.le
  have hcw_lo_r : c * wLo ≤ c * w := mul_le_mul_of_nonneg_left hw_lo hc_pos.le
  have hcw_le : c * w ≤ 2 * p.X := by
    obtain ⟨hXlo, _⟩ := X_bounds_tight hX hcosX
    have : (73 / 100 : ℝ) ≤ p.X := le_trans (by unfold SR S; norm_num) hXlo
    linarith
  obtain ⟨hcb_lo, hcb_hi⟩ := cos_beta_bounds hX hcosX
  obtain ⟨_, hsb_hi⟩ := sin_beta_bounds hX hcosX
  have hcbL_le : cbL ≤ Real.cos β := by
    have : cbL = 99311958 / 10 ^ 8 := by unfold cbL cbLoZ; norm_num
    linarith
  have hcbH_ge : Real.cos β ≤ cbH := by
    have : cbH = 99311959 / 10 ^ 8 := by unfold cbH cbHiZ; norm_num
    linarith
  have hsbH_ge : Real.sin β ≤ sbH := by
    have : sbH = 11710463 / 10 ^ 8 := by unfold sbH sbHiZ; norm_num
    linarith
  have hcbL_pos : 0 < cbL := by unfold cbL cbLoZ; norm_num
  have hcbH_pos : 0 < cbH := by unfold cbH cbHiZ; norm_num
  have hsbH_pos : 0 < sbH := by unfold sbH sbHiZ; norm_num
  have hcu_le : coeffC (k + 1) ≤ u := coeffC_le_ub (k + 1)
  have hcos_lb : 1 - (c * w) ^ 2 / 2 ≤ Real.cos (c * w) := one_sub_sq_div_two_le_cos hcw_pos.le
  have hcos_ub : Real.cos (c * w) ≤ 1 - (c * w) ^ 2 / 2 + (c * w) ^ 4 / 24 :=
    cos_le_one_sub_sq_div_two_add_four hcw_pos.le
  have hsin_ub : Real.sin (c * w) ≤ c * w := sin_le_self_nn hcw_pos.le
  have hsin_nn : 0 ≤ Real.sin (c * w) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hcw_pos.le (by linarith [Real.pi_gt_three])
  -- Cleanly cast hAI and hBI to ℝ using exact algebraic identities (no slow field_simp!)
  have hA_raw : (59 / 50 : ℝ) * (cbH * (1 - (c * wLo) ^ 2 / 2 + (c * wHi) ^ 4 / 24) + sbH * (c * wHi)) <
      (c ^ 2 / 2 - c ^ 4 * wHi ^ 2 / 24) * (2 * cbL + (109 / 50 : ℝ) * wLo) := by
    have hAIr : (118 * (cbHiZ * (24 * (10 ^ 5 : ℤ) ^ 4 * (10 ^ 10 : ℤ) ^ 4 -
        12 * cZ ^ 2 * wLoZ ^ 2 * (10 ^ 5 : ℤ) ^ 2 * (10 ^ 10 : ℤ) ^ 2 + cZ ^ 4 * wHiZ ^ 4) +
        24 * sbHiZ * cZ * wHiZ * (10 ^ 5 : ℤ) ^ 3 * (10 ^ 10 : ℤ) ^ 3) : ℝ) <
      ((12 * cZ ^ 2 * (10 ^ 5 : ℤ) ^ 2 * (10 ^ 10 : ℤ) ^ 2 - cZ ^ 4 * wHiZ ^ 2) *
        (200 * cbLoZ * (10 ^ 10 : ℤ) + 218 * (10 ^ 8 : ℤ) * wLoZ) * (10 ^ 10 : ℤ) : ℝ) := by
      exact_mod_cast hAI
    set D : ℝ := 2400 * (10 ^ 8 : ℝ) * (10 ^ 5 : ℝ) ^ 4 * (10 ^ 10 : ℝ) ^ 4
    have hD_pos : 0 < D := by positivity
    have hLHS_eq : (59 / 50 : ℝ) * (cbH * (1 - (c * wLo) ^ 2 / 2 + (c * wHi) ^ 4 / 24) + sbH * (c * wHi)) =
        (118 * (cbHiZ * (24 * (10 ^ 5 : ℤ) ^ 4 * (10 ^ 10 : ℤ) ^ 4 -
          12 * cZ ^ 2 * wLoZ ^ 2 * (10 ^ 5 : ℤ) ^ 2 * (10 ^ 10 : ℤ) ^ 2 + cZ ^ 4 * wHiZ ^ 4) +
          24 * sbHiZ * cZ * wHiZ * (10 ^ 5 : ℤ) ^ 3 * (10 ^ 10 : ℤ) ^ 3) : ℝ) / D := by
      dsimp only [c, wLo, wHi, cbH, sbH, D]; push_cast; ring
    have hRHS_eq : (c ^ 2 / 2 - c ^ 4 * wHi ^ 2 / 24) * (2 * cbL + (109 / 50 : ℝ) * wLo) =
        ((12 * cZ ^ 2 * (10 ^ 5 : ℤ) ^ 2 * (10 ^ 10 : ℤ) ^ 2 - cZ ^ 4 * wHiZ ^ 2) *
          (200 * cbLoZ * (10 ^ 10 : ℤ) + 218 * (10 ^ 8 : ℤ) * wLoZ) * (10 ^ 10 : ℤ) : ℝ) / D := by
      dsimp only [c, wLo, wHi, cbL, D]; push_cast; ring
    rw [hLHS_eq, hRHS_eq]
    exact div_lt_div_of_pos_right hAIr hD_pos
  have hB_raw : (c + u) ^ 2 ≤
      (c ^ 2 - c ^ 4 * wHi ^ 2 / 12) * (1 + wLo * cbL) - 2 * sbH * c + 1 := by
    have hBIr : (12 * (cZ * (10 ^ 8 : ℤ) + uZ * (10 ^ 5 : ℤ)) ^ 2 *
        (10 ^ 5 : ℤ) ^ 2 * (10 ^ 10 : ℤ) ^ 3 : ℝ) ≤
      ((12 * cZ ^ 2 * (10 ^ 5 : ℤ) ^ 2 * (10 ^ 10 : ℤ) ^ 2 - cZ ^ 4 * wHiZ ^ 2) *
        ((10 ^ 8 : ℤ) * (10 ^ 10 : ℤ) + wLoZ * cbLoZ) * (10 ^ 8 : ℤ) -
        24 * sbHiZ * cZ * (10 ^ 8 : ℤ) * (10 ^ 5 : ℤ) ^ 3 * (10 ^ 10 : ℤ) ^ 3 +
        12 * (10 ^ 8 : ℤ) ^ 2 * (10 ^ 5 : ℤ) ^ 4 * (10 ^ 10 : ℤ) ^ 3 : ℝ) := by
      exact_mod_cast hBI
    set D : ℝ := 12 * (10 ^ 8 : ℝ) ^ 2 * (10 ^ 5 : ℝ) ^ 4 * (10 ^ 10 : ℝ) ^ 3
    have hD_pos : 0 < D := by positivity
    have hLHS_eq : (c + u) ^ 2 =
        (12 * (cZ * (10 ^ 8 : ℤ) + uZ * (10 ^ 5 : ℤ)) ^ 2 *
          (10 ^ 5 : ℤ) ^ 2 * (10 ^ 10 : ℤ) ^ 3 : ℝ) / D := by
      dsimp only [c, u, D]; push_cast; ring
    have hRHS_eq : (c ^ 2 - c ^ 4 * wHi ^ 2 / 12) * (1 + wLo * cbL) - 2 * sbH * c + 1 =
        ((12 * cZ ^ 2 * (10 ^ 5 : ℤ) ^ 2 * (10 ^ 10 : ℤ) ^ 2 - cZ ^ 4 * wHiZ ^ 2) *
          ((10 ^ 8 : ℤ) * (10 ^ 10 : ℤ) + wLoZ * cbLoZ) * (10 ^ 8 : ℤ) -
          24 * sbHiZ * cZ * (10 ^ 8 : ℤ) * (10 ^ 5 : ℤ) ^ 3 * (10 ^ 10 : ℤ) ^ 3 +
          12 * (10 ^ 8 : ℤ) ^ 2 * (10 ^ 5 : ℤ) ^ 4 * (10 ^ 10 : ℤ) ^ 3 : ℝ) / D := by
      dsimp only [c, wLo, wHi, cbL, sbH, D]; push_cast; ring
    rw [hLHS_eq, hRHS_eq]
    exact div_le_div_of_nonneg_right hBIr hD_pos.le
  -- Elementary monotonicity steps (no big nlinarith!)
  have hcw_lo_sq : (c * wLo) ^ 2 ≤ (c * w) ^ 2 :=
    pow_le_pow_left₀ (mul_pos hc_pos hwLo_pos_r).le hcw_lo_r 2
  have hcw_hi_sq : (c * w) ^ 2 ≤ (c * wHi) ^ 2 :=
    pow_le_pow_left₀ hcw_pos.le hcw_le_r 2
  have hcw_hi_4 : (c * w) ^ 4 ≤ (c * wHi) ^ 4 :=
    pow_le_pow_left₀ hcw_pos.le hcw_le_r 4
  have hcw_4_le : (c * w) ^ 4 ≤ w ^ 2 * (c ^ 4 * wHi ^ 2) := by
    have hw_sq_le : w ^ 2 ≤ wHi ^ 2 := pow_le_pow_left₀ hw_pos.le hw_hi 2
    have hmul := mul_le_mul_of_nonneg_left hw_sq_le (by positivity : 0 ≤ c ^ 4 * w ^ 2)
    linarith
  have homc_lb : w ^ 2 * (c ^ 2 / 2 - c ^ 4 * wHi ^ 2 / 24) ≤ 1 - Real.cos (c * w) := by
    have h1 : (c * w) ^ 2 / 2 - (c * w) ^ 4 / 24 ≤ 1 - Real.cos (c * w) := by linarith
    have h2 : w ^ 2 * (c ^ 2 / 2 - c ^ 4 * wHi ^ 2 / 24) = (c * w) ^ 2 / 2 - w ^ 2 * (c ^ 4 * wHi ^ 2) / 24 := by ring
    linarith
  have hcosbs_ub : Real.cos (β - c * w) ≤
      cbH * (1 - (c * wLo) ^ 2 / 2 + (c * wHi) ^ 4 / 24) + sbH * (c * wHi) := by
    rw [Real.cos_sub]
    have h1 : Real.cos (c * w) ≤ 1 - (c * wLo) ^ 2 / 2 + (c * wHi) ^ 4 / 24 := by
      linarith only [hcos_ub, hcw_lo_sq, hcw_hi_4]
    have hcos_cw_nn : 0 ≤ Real.cos (c * w) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith only [Real.pi_gt_three, hcw_pos],
        by linarith only [Real.pi_gt_three, hcw_le_r, hcw_hi_r]⟩
    have hcbs : Real.cos β * Real.cos (c * w) ≤
        cbH * (1 - (c * wLo) ^ 2 / 2 + (c * wHi) ^ 4 / 24) :=
      mul_le_mul hcbH_ge h1 hcos_cw_nn hcbH_pos.le
    have hsbs : Real.sin β * Real.sin (c * w) ≤ sbH * (c * wHi) :=
      mul_le_mul hsbH_ge (le_trans hsin_ub hcw_le_r) hsin_nn hsbH_pos.le
    linarith only [hcbs, hsbs]
  have hA : (59 / 50 : ℝ) * w ^ 2 * Real.cos (β - c * w) <
      (1 - Real.cos (c * w)) * (2 * Real.cos β + (109 / 50 : ℝ) * w) := by
    have hgn : 2 * cbL + (109 / 50 : ℝ) * wLo ≤ 2 * Real.cos β + (109 / 50 : ℝ) * w := by
      have hwlw : wLo ≤ w := hw_lo
      linarith only [hcbL_le, hwlw]
    have hg_nn : 0 ≤ 2 * cbL + (109 / 50 : ℝ) * wLo := by linarith only [hcbL_pos, hwLo_pos_r]
    have homc_nn : 0 ≤ w ^ 2 * (c ^ 2 / 2 - c ^ 4 * wHi ^ 2 / 24) := by
      have hcw_hi_sq' : (c * wHi) ^ 2 ≤ (4 / 100 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hc_pos.le hwHi_nn) hcw_hi_r 2
      have hinner : 0 ≤ c ^ 2 / 2 - c ^ 4 * wHi ^ 2 / 24 := by
        have heq : c ^ 4 * wHi ^ 2 = c ^ 2 * (c * wHi) ^ 2 := by ring
        have hmul : c ^ 2 * (c * wHi) ^ 2 ≤ c ^ 2 * (4 / 100 : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hcw_hi_sq' (sq_nonneg c)
        rw [heq]; linarith only [hmul, sq_nonneg c]
      exact mul_nonneg (sq_nonneg w) hinner
    have hstep1 : w ^ 2 * ((c ^ 2 / 2 - c ^ 4 * wHi ^ 2 / 24) * (2 * cbL + (109 / 50 : ℝ) * wLo)) ≤
        (1 - Real.cos (c * w)) * (2 * Real.cos β + (109 / 50 : ℝ) * w) := by
      have := mul_le_mul homc_lb hgn hg_nn (le_trans homc_nn homc_lb)
      linarith only [this]
    have hstep2 : (59 / 50 : ℝ) * w ^ 2 * Real.cos (β - c * w) <
        w ^ 2 * ((c ^ 2 / 2 - c ^ 4 * wHi ^ 2 / 24) * (2 * cbL + (109 / 50 : ℝ) * wLo)) := by
      have hlt1 : (59 / 50 : ℝ) * Real.cos (β - c * w) ≤
          (59 / 50 : ℝ) * (cbH * (1 - (c * wLo) ^ 2 / 2 + (c * wHi) ^ 4 / 24) + sbH * (c * wHi)) :=
        mul_le_mul_of_nonneg_left hcosbs_ub (by norm_num)
      have hlt2 := mul_lt_mul_of_pos_left (lt_of_le_of_lt hlt1 hA_raw) (sq_pos_of_pos hw_pos)
      linarith only [hlt2]
    linarith only [hstep1, hstep2]
  have hB : (c * w + w * coeffC (k + 1)) ^ 2 ≤
      2 * (1 - Real.cos (c * w)) * (1 + w * Real.cos β) -
        2 * w * Real.sin β * Real.sin (c * w) + w ^ 2 := by
    have h1 : w ^ 2 * (c ^ 2 - c ^ 4 * wHi ^ 2 / 12) ≤ 2 * (1 - Real.cos (c * w)) := by
      linarith only [homc_lb]
    have h1_nn : 0 ≤ w ^ 2 * (c ^ 2 - c ^ 4 * wHi ^ 2 / 12) := by
      have hcw_hi_sq' : (c * wHi) ^ 2 ≤ (4 / 100 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hc_pos.le hwHi_nn) hcw_hi_r 2
      have hinner : 0 ≤ c ^ 2 - c ^ 4 * wHi ^ 2 / 12 := by
        have heq : c ^ 4 * wHi ^ 2 = c ^ 2 * (c * wHi) ^ 2 := by ring
        have hmul : c ^ 2 * (c * wHi) ^ 2 ≤ c ^ 2 * (4 / 100 : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hcw_hi_sq' (sq_nonneg c)
        rw [heq]; linarith only [hmul, sq_nonneg c]
      exact mul_nonneg (sq_nonneg w) hinner
    have hfac : 1 + wLo * cbL ≤ 1 + w * Real.cos β := by
      have hmul : wLo * cbL ≤ w * Real.cos β := mul_le_mul hw_lo hcbL_le hcbL_pos.le hw_pos.le
      linarith only [hmul]
    have hfac_nn : 0 ≤ 1 + wLo * cbL := by positivity
    have hterm1 : w ^ 2 * ((c ^ 2 - c ^ 4 * wHi ^ 2 / 12) * (1 + wLo * cbL)) ≤
        2 * (1 - Real.cos (c * w)) * (1 + w * Real.cos β) := by
      have := mul_le_mul h1 hfac hfac_nn (le_trans h1_nn h1)
      linarith only [this]
    have hterm2 : 2 * w * Real.sin β * Real.sin (c * w) ≤ w ^ 2 * (2 * sbH * c) := by
      have := mul_le_mul hsbH_ge hsin_ub hsin_nn hsbH_pos.le
      have := mul_le_mul_of_nonneg_left this (by linarith only [hw_pos] : 0 ≤ 2 * w)
      linarith only [this]
    have hlhs : (c * w + w * coeffC (k + 1)) ^ 2 ≤ w ^ 2 * (c + u) ^ 2 := by
      have hc0 := coeffC_nonneg (k + 1)
      have hlin : c + coeffC (k + 1) ≤ c + u := by linarith only [hcu_le]
      have hsq := pow_le_pow_left₀ (by linarith only [hc_pos, hc0]) hlin 2
      have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg w)
      have heq : (c * w + w * coeffC (k + 1)) ^ 2 = w ^ 2 * (c + coeffC (k + 1)) ^ 2 := by ring
      rwa [heq]
    have hB_mul := mul_le_mul_of_nonneg_left hB_raw (sq_nonneg w)
    linarith only [hlhs, hB_mul, hterm1, hterm2]
  exact guard_ray_exclude_of_AB hX hcosX hs_pos hs_hi hw_pos hc_pos hcw_le hA hB hQ

/-- 保护点尾部 `i ≥ 39`：单一常数 `c = 109 / 100` 一次性闭合无穷多点。 -/
private lemma rc_guard_tail_exclude (p : Plan) (i : ℕ) (hi : 39 ≤ i) {s : ℝ}
    (hs_pos : 0 < s) (hs_hi : s ≤ 2 * p.X)
    (hQ : let θC := Real.pi / 2 - 2 * p.X
          let w : ℝ := (4 / 100 : ℝ) * ((118 / 100 : ℝ) ^ i)⁻¹
          let β := (21 / 100 : ℝ) - θC
          0 ≤ (‖unitVec θC + ((118 / 100 : ℝ) * w) • unitVec (θC + β)‖ ^ 2 - 1) *
                (⟪unitVec (θC + s), unitVec θC + w • unitVec (θC + β)⟫ - 1) -
              (‖unitVec θC + w • unitVec (θC + β)‖ ^ 2 - 1) *
                (⟪unitVec (θC + s), unitVec θC + ((118 / 100 : ℝ) * w) • unitVec (θC + β)⟫ - 1)) :
    s + (4 / 100 : ℝ) * ((118 / 100 : ℝ) ^ i)⁻¹ * coeffC i ≤
      dist (unitVec ((Real.pi / 2 - 2 * p.X) + s))
        (unitVec (Real.pi / 2 - 2 * p.X) +
          ((4 / 100 : ℝ) * ((118 / 100 : ℝ) ^ i)⁻¹) • unitVec (21 / 100 : ℝ)) := by
  have hX := p.ideal.sel.a.hx
  have hcosX := p.ideal.sel.a.eq
  set w : ℝ := (4 / 100 : ℝ) * ((118 / 100 : ℝ) ^ i)⁻¹
  set c : ℝ := 109 / 100
  set β : ℝ := (21 / 100 : ℝ) - (Real.pi / 2 - 2 * p.X)
  have hw_pos : 0 < w := by positivity
  have hw_le : w ≤ 63 / 10 ^ 6 := w_le_tail hi
  have hc_pos : 0 < c := by norm_num
  have hcw_pos : 0 < c * w := mul_pos hc_pos hw_pos
  have hcw_hi : c * w ≤ 1 / 10000 := by dsimp [c]; linarith
  have hcw_le : c * w ≤ 2 * p.X := by
    obtain ⟨hXlo, _⟩ := X_bounds_tight hX hcosX
    have h73 : (73 / 100 : ℝ) ≤ p.X := le_trans (by unfold SR S; norm_num) hXlo
    exact hcw_hi.trans (by linarith only [h73])
  obtain ⟨hcb_lo, hcb_hi⟩ := cos_beta_bounds hX hcosX
  obtain ⟨_, hsb_hi⟩ := sin_beta_bounds hX hcosX
  change (99311958 / 10 ^ 8 : ℝ) ≤ Real.cos β at hcb_lo
  change Real.cos β ≤ (99311959 / 10 ^ 8 : ℝ) at hcb_hi
  change Real.sin β ≤ (11710463 / 10 ^ 8 : ℝ) at hsb_hi
  have hcu_le : coeffC i ≤ (28814955 / 10 ^ 8 : ℝ) := by
    have h := coeffC_le_ub i
    have heq : coeffCUb i = 28814955 := by
      unfold coeffCUb
      rw [min_eq_right (by omega : 39 ≤ i)]
      decide
    rwa [heq] at h
  have hcos_ub : Real.cos (c * w) ≤ 1 - (c * w) ^ 2 / 2 + (c * w) ^ 4 / 24 :=
    cos_le_one_sub_sq_div_two_add_four hcw_pos.le
  have hsin_ub : Real.sin (c * w) ≤ c * w := sin_le_self_nn hcw_pos.le
  have hsin_nn : 0 ≤ Real.sin (c * w) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hcw_pos.le
      (hcw_hi.trans (by linarith only [Real.pi_gt_three]))
  have h1mc : (59404 / 10 ^ 5 : ℝ) * w ^ 2 ≤ 1 - Real.cos (c * w) := by
    have h1 : (c * w) ^ 2 / 2 - (c * w) ^ 4 / 24 ≤ 1 - Real.cos (c * w) := by
      linarith only [hcos_ub]
    have hsq : (c * w) ^ 2 ≤ (1 / 10000 : ℝ) ^ 2 := pow_le_pow_left₀ hcw_pos.le hcw_hi 2
    have h4 : (c * w) ^ 4 ≤ (c * w) ^ 2 * (1 / 10000 : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg (c * w))
      have heq : (c * w) ^ 4 = (c * w) ^ 2 * (c * w) ^ 2 := by ring
      rwa [heq]
    have hc2 : (c * w) ^ 2 = (109 / 100 : ℝ) ^ 2 * w ^ 2 := by dsimp [c]; ring
    have hcoeff : (59404 / 10 ^ 5 : ℝ) ≤ (109 / 100 : ℝ) ^ 2 * (1 / 2 - (1 / 10000 : ℝ) ^ 2 / 24) := by
      norm_num
    calc (59404 / 10 ^ 5 : ℝ) * w ^ 2
        ≤ (109 / 100 : ℝ) ^ 2 * (1 / 2 - (1 / 10000 : ℝ) ^ 2 / 24) * w ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff (sq_nonneg w)
      _ = (c * w) ^ 2 / 2 - (c * w) ^ 2 * (1 / 10000 : ℝ) ^ 2 / 24 := by
          rw [hc2]; ring
      _ ≤ (c * w) ^ 2 / 2 - (c * w) ^ 4 / 24 := by linarith only [h4]
      _ ≤ 1 - Real.cos (c * w) := h1
  have hA : (59 / 50 : ℝ) * w ^ 2 * Real.cos (β - c * w) <
      (1 - Real.cos (c * w)) * (2 * Real.cos β + (109 / 50 : ℝ) * w) := by
    have hcos_bs : Real.cos (β - c * w) ≤ (99314 / 10 ^ 5 : ℝ) := by
      rw [Real.cos_sub]
      have hcb_pos : 0 < Real.cos β := by linarith only [hcb_lo]
      have h1 : Real.cos β * Real.cos (c * w) ≤ Real.cos β := by
        have := mul_le_mul_of_nonneg_left (Real.cos_le_one (c * w)) hcb_pos.le
        rwa [mul_one] at this
      have h2 : Real.sin β * Real.sin (c * w) ≤ (11710463 / 10 ^ 8 : ℝ) * (1 / 10000) :=
        mul_le_mul hsb_hi (le_trans hsin_ub hcw_hi) hsin_nn (by norm_num)
      linarith only [h1, h2, hcb_hi]
    have hlhs : (59 / 50 : ℝ) * w ^ 2 * Real.cos (β - c * w) ≤
        w ^ 2 * ((59 / 50 : ℝ) * (99314 / 10 ^ 5 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hcos_bs (by positivity : 0 ≤ (59 / 50 : ℝ) * w ^ 2)
      linarith only [this]
    have hrhs : w ^ 2 * ((59404 / 10 ^ 5 : ℝ) * (2 * (99311958 / 10 ^ 8 : ℝ))) ≤
        (1 - Real.cos (c * w)) * (2 * Real.cos β + (109 / 50 : ℝ) * w) := by
      have := mul_le_mul h1mc
        (by linarith only [hcb_lo, hw_pos] : 2 * (99311958 / 10 ^ 8 : ℝ) ≤ 2 * Real.cos β + (109 / 50 : ℝ) * w)
        (by norm_num) (le_trans (by positivity) h1mc)
      linarith only [this]
    have hgap : (59 / 50 : ℝ) * (99314 / 10 ^ 5 : ℝ) <
        (59404 / 10 ^ 5 : ℝ) * (2 * (99311958 / 10 ^ 8 : ℝ)) := by norm_num
    have hgap_w := mul_lt_mul_of_pos_left hgap (sq_pos_of_pos hw_pos)
    linarith only [hlhs, hrhs, hgap_w]
  have hB : (c * w + w * coeffC i) ^ 2 ≤
      2 * (1 - Real.cos (c * w)) * (1 + w * Real.cos β) -
        2 * w * Real.sin β * Real.sin (c * w) + w ^ 2 := by
    have hlhs : (c * w + w * coeffC i) ^ 2 ≤ w ^ 2 * (138 / 100 : ℝ) ^ 2 := by
      have hc0 := coeffC_nonneg i
      have hlin : c + coeffC i ≤ 138 / 100 := by dsimp [c]; linarith only [hcu_le]
      have hsq := pow_le_pow_left₀ (by dsimp [c]; linarith only [hc0]) hlin 2
      have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg w)
      have heq : (c * w + w * coeffC i) ^ 2 = w ^ 2 * (c + coeffC i) ^ 2 := by ring
      rwa [heq]
    have ht1 : 2 * (59404 / 10 ^ 5 : ℝ) * w ^ 2 ≤ 2 * (1 - Real.cos (c * w)) * (1 + w * Real.cos β) := by
      have hfac : (1 : ℝ) ≤ 1 + w * Real.cos β := by
        have := mul_nonneg hw_pos.le (by linarith only [hcb_lo] : 0 ≤ Real.cos β)
        linarith only [this]
      have := mul_le_mul
        (by linarith only [h1mc] : 2 * (59404 / 10 ^ 5 : ℝ) * w ^ 2 ≤ 2 * (1 - Real.cos (c * w)))
        hfac (by norm_num) (by linarith only [h1mc, sq_nonneg w])
      linarith only [this]
    have ht2 : 2 * w * Real.sin β * Real.sin (c * w) ≤
        2 * w ^ 2 * ((11710463 / 10 ^ 8 : ℝ) * (109 / 100)) := by
      have h1 : Real.sin β * Real.sin (c * w) ≤ (11710463 / 10 ^ 8 : ℝ) * ((109 / 100) * w) :=
        mul_le_mul hsb_hi hsin_ub hsin_nn (by norm_num)
      have hmul := mul_le_mul_of_nonneg_left h1 (by linarith only [hw_pos] : 0 ≤ 2 * w)
      linarith only [hmul]
    have hnum : (138 / 100 : ℝ) ^ 2 ≤
        2 * (59404 / 10 ^ 5 : ℝ) - 2 * ((11710463 / 10 ^ 8 : ℝ) * (109 / 100)) + 1 := by norm_num
    calc (c * w + w * coeffC i) ^ 2
        ≤ w ^ 2 * (138 / 100 : ℝ) ^ 2 := hlhs
      _ ≤ w ^ 2 * (2 * (59404 / 10 ^ 5 : ℝ) - 2 * ((11710463 / 10 ^ 8 : ℝ) * (109 / 100)) + 1) :=
          mul_le_mul_of_nonneg_left hnum (sq_nonneg w)
      _ = 2 * (59404 / 10 ^ 5 : ℝ) * w ^ 2 -
            2 * w ^ 2 * ((11710463 / 10 ^ 8 : ℝ) * (109 / 100)) + w ^ 2 := by ring
      _ ≤ 2 * (1 - Real.cos (c * w)) * (1 + w * Real.cos β) -
            2 * w * Real.sin β * Real.sin (c * w) + w ^ 2 := by linarith only [ht1, ht2]
  exact guard_ray_exclude_of_AB hX hcosX hs_pos hs_hi hw_pos hc_pos hcw_le hA hB hQ

/-! ## 第九节：主定理 `central_tiles_rc` -/

/-- K 组主定理：对任意 `p : Plan`，`Tiles p.built p.built.K p.central p.rc` 无条件成立。 -/
theorem central_tiles_rc (p : Plan) : Tiles p.built p.built.K p.central p.rc := by
  intro x hx y hy s_p v hsup hlt
  obtain ⟨u, hu, rfl⟩ := hx
  set θC : ℝ := Real.pi / 2 - 2 * p.X
  set s : ℝ := 2 * p.X * (1 - u)
  have hXpos : 0 < p.X := p.pars.hX_pos
  have hs_nn : 0 ≤ s := by dsimp [s]; nlinarith [hu.2]
  have hs_hi : s ≤ 2 * p.X := by dsimp [s]; nlinarith [hu.1]
  have harg : θC + s = Real.pi / 2 - 2 * p.X * u := by dsimp [θC, s]; ring
  have hpt : centralArcPt p.X u = unitVec (θC + s) := by
    rw [harg]; rfl
  have hlab : centralArcLabel p.X u = 2 * p.X - s := by
    dsimp [centralArcLabel, s]; ring
  rcases hy with hy_base | ⟨i, rfl⟩
  · -- 情形 1：y 是基点 (centralC p.X, 2 * p.X)
    subst hy_base
    have hne_u : u ≠ 1 := by
      intro h1
      subst h1
      simp only [centralArcPt_one, centralArcLabel, mul_one, dist_self, sub_self, abs_zero] at hlt
      exact lt_irrefl 0 hlt
    have hu_lt : u < 1 := lt_of_le_of_ne hu.2 hne_u
    have hθa_mem : Real.pi / 2 - 2 * p.X * u ∈
        Icc (p.built.l .center) (p.built.r .center) := by
      change Real.pi / 2 - 2 * p.X * u ∈ Icc (Real.pi / 2 - 2 * p.X) (Real.pi / 2 + 2 * p.X)
      exact ⟨by nlinarith [hu.2], by nlinarith [hu.1]⟩
    have hθc_mem : Real.pi / 2 - 2 * p.X ∈
        Icc (p.built.l .center) (p.built.r .center) := by
      change Real.pi / 2 - 2 * p.X ∈ Icc (Real.pi / 2 - 2 * p.X) (Real.pi / 2 + 2 * p.X)
      exact ⟨le_rfl, by linarith⟩
    have hne_θ : Real.pi / 2 - 2 * p.X * u ≠ Real.pi / 2 - 2 * p.X := by nlinarith
    have hne_pt : centralArcPt p.X u ≠ centralC p.X := by
      intro heq
      have hsq : dist (centralArcPt p.X u) (centralC p.X) ^ 2 = 0 := by rw [heq, dist_self]; ring
      rw [hpt, show centralC p.X = unitVec θC from rfl, dist_eq_norm, norm_sub_sq_real,
        unitVec_norm_sq, unitVec_norm_sq, inner_unitVec_eq_cos] at hsq
      have hcos1 : Real.cos s = 1 := by
        rw [show θC - (θC + s) = -s by ring, Real.cos_neg] at hsq; linarith
      have hs_pos : 0 < s := by dsimp [s]; nlinarith
      have h2X_lt_pi : 2 * p.X < Real.pi := by
        obtain ⟨_, hXhi⟩ := X_bounds_tight p.ideal.sel.a.hx p.ideal.sel.a.eq
        have : p.X < 1 := lt_of_le_of_lt hXhi (by unfold SR S; norm_num)
        linarith [Real.pi_gt_d20]
      have := Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨hs_pos.le, by linarith⟩ hs_pos
      simp at this; linarith
    refine ⟨hne_pt, Or.inl ?_⟩
    exact ⟨Real.pi / 2 - 2 * p.X * u, Real.pi / 2 - 2 * p.X,
      hθa_mem, hθc_mem, hne_θ, rfl, rfl⟩
  · -- 情形 2：y 是第 i 个保护点 guard (centralC p.X, 2 * p.X) 0.21 0.04 coeffC i
    exfalso
    set w : ℝ := (4 / 100 : ℝ) * ((118 / 100 : ℝ) ^ i)⁻¹
    have hw_pos : 0 < w := by positivity
    dsimp only at hsup hlt
    have hq_eq : (Layer20.guard (centralC p.X, 2 * p.X) (0.21 : ℝ) (0.04 : ℝ) coeffC i).1 =
        unitVec θC + w • unitVec (21 / 100 : ℝ) := by
      unfold Layer20.guard guardRayPt
      have h1 : (0.21 : ℝ) = 21 / 100 := by norm_num
      have h2 : (0.04 : ℝ) = 4 / 100 := by norm_num
      have h3 : (1.18 : ℝ) = 118 / 100 := by norm_num
      simp only [h1, h2, h3]; rfl
    have hdiff_eq : |(Layer20.guard (centralC p.X, 2 * p.X) (0.21 : ℝ) (0.04 : ℝ) coeffC i).2 -
        centralArcLabel p.X u| = s + w * coeffC i := by
      have hraw : (Layer20.guard (centralC p.X, 2 * p.X) (0.21 : ℝ) (0.04 : ℝ) coeffC i).2 -
          centralArcLabel p.X u = s + w * coeffC i := by
        unfold Layer20.guard
        have h2 : (0.04 : ℝ) = 4 / 100 := by norm_num
        have h3 : (1.18 : ℝ) = 118 / 100 := by norm_num
        simp only [h2, h3, hlab]; dsimp only [w]; ring
      rw [hraw, abs_of_nonneg (add_nonneg hs_nn (mul_nonneg hw_pos.le (coeffC_nonneg i)))]
    rw [hpt, hq_eq, hdiff_eq] at hlt
    by_cases hs0 : s = 0
    · rw [hs0, add_zero, zero_add] at hlt
      have hdist_eq : dist (unitVec θC) (unitVec θC + w • unitVec (21 / 100 : ℝ)) = w := by
        rw [dist_eq_norm, show unitVec θC - (unitVec θC + w • unitVec (21 / 100 : ℝ)) =
          -(w • unitVec (21 / 100 : ℝ)) by abel, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos hw_pos]
        have h1 : ‖unitVec (21 / 100 : ℝ)‖ = 1 := by
          nlinarith [unitVec_norm_sq (21 / 100 : ℝ), norm_nonneg (unitVec (21 / 100 : ℝ))]
        rw [h1, mul_one]
      rw [hdist_eq] at hlt
      have := coeffC_le_one i
      nlinarith
    · have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
      have hε_pos : 0 < min s (2 * p.X) := lt_min hs_pos (by linarith)
      have harc : ∀ φ ∈ Ioo ((θC + s) - min s (2 * p.X)) ((θC + s) + min s (2 * p.X)),
          unitVec φ ∈ p.built.K := by
        intro φ hφ
        apply full_central_arc_mem_K p
        have hm1 : min s (2 * p.X) ≤ s := min_le_left _ _
        have hm2 : min s (2 * p.X) ≤ 2 * p.X := min_le_right _ _
        exact ⟨by dsimp [θC] at hφ ⊢; linarith [hφ.1],
               by dsimp [θC] at hφ ⊢; linarith [hφ.2, hs_hi]⟩
      have hq_norm : 1 < ‖unitVec θC + w • unitVec (21 / 100 : ℝ)‖ :=
        guard_norm_gt_one p.ideal.sel.a.hx p.ideal.sel.a.eq hw_pos
      have hsup' : Support p.built.K (unitVec (θC + s))
          (unitVec θC + w • unitVec (21 / 100 : ℝ)) s_p v := by
        rwa [← hpt, ← hq_eq]
      obtain ⟨_, hpower⟩ := unit_arc_support_power_nonneg hε_pos harc hq_norm hsup'
      cases i with
      | zero =>
        have hw0 : w = 4 / 100 := by simp [w]
        have hQ0 := hpower (Layer20.guard p.topSite 0.688 0.18 coeffT 0).1 (rt_guard_mem_K p 0)
        have hz0_eq : (Layer20.guard p.topSite 0.688 0.18 coeffT 0).1 =
            p.T + (18 / 100 : ℝ) • unitVec (688 / 1000 : ℝ) := by
          unfold Layer20.guard guardRayPt Plan.topSite
          have h1 : (0.688 : ℝ) = 688 / 1000 := by norm_num
          have h2 : (0.18 : ℝ) = 18 / 100 := by norm_num
          simp [h1, h2]
        rw [hz0_eq, hw0] at hQ0
        have hge := rc_guard_zero_exclude p hs_pos hs_hi (by dsimp only [θC] at hQ0 ⊢; exact hQ0)
        rw [hw0] at hlt
        linarith only [hge, hlt]
      | succ j =>
        have hQj := hpower (Layer20.guard (centralC p.X, 2 * p.X) 0.21 0.04 coeffC j).1
          (rc_guard_mem_K p j)
        have hzj_eq : (Layer20.guard (centralC p.X, 2 * p.X) 0.21 0.04 coeffC j).1 =
            unitVec θC + ((118 / 100 : ℝ) * w) • unitVec (θC + ((21 / 100 : ℝ) - θC)) := by
          have hw_prev : (4 / 100 : ℝ) * ((118 / 100 : ℝ) ^ j)⁻¹ = (118 / 100 : ℝ) * w := by
            dsimp [w]; rw [pow_succ]; field_simp
          have hadd : θC + ((21 / 100 : ℝ) - θC) = (21 / 100 : ℝ) := by ring
          rw [hadd]
          unfold Layer20.guard guardRayPt
          have h1 : (0.21 : ℝ) = 21 / 100 := by norm_num
          have h2 : (0.04 : ℝ) = 4 / 100 := by norm_num
          have h3 : (1.18 : ℝ) = 118 / 100 := by norm_num
          simp only [h1, h2, h3, hw_prev]; rfl
        have hq_rew : unitVec (21 / 100 : ℝ) = unitVec (θC + ((21 / 100 : ℝ) - θC)) :=
          congrArg unitVec (by ring)
        rw [hzj_eq] at hQj
        have hQj' : 0 ≤
            (‖unitVec θC + ((118 / 100 : ℝ) * w) • unitVec (θC + ((21 / 100 : ℝ) - θC))‖ ^ 2 - 1) *
              (⟪unitVec (θC + s), unitVec θC + w • unitVec (θC + ((21 / 100 : ℝ) - θC))⟫ - 1) -
            (‖unitVec θC + w • unitVec (θC + ((21 / 100 : ℝ) - θC))‖ ^ 2 - 1) *
              (⟪unitVec (θC + s), unitVec θC + ((118 / 100 : ℝ) * w) • unitVec (θC + ((21 / 100 : ℝ) - θC))⟫ - 1) := by
          simpa only [← hq_rew] using hQj
        by_cases hj : j < 38
        · have hge := rc_guard_mid_exclude p j hj hs_pos hs_hi (by dsimp only [θC, w] at hQj' ⊢; exact hQj')
          exact not_lt_of_ge hge hlt
        · have hge := rc_guard_tail_exclude p (j + 1) (by omega) hs_pos hs_hi (by dsimp only [θC, w] at hQj' ⊢; exact hQj')
          exact not_lt_of_ge hge hlt

#print axioms unit_arc_support_power_nonneg
#print axioms central_tiles_rc

end
end DT.Lean24K
