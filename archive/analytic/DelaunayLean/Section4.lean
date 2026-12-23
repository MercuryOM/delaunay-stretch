import DelaunayLean.Section6

/-!
# 结构定理修订稿第 4 节：混合接触排除的核心解析定理

本文件形式化并证明《结构定理修订稿.md》第 4 节中排除混合接触驻点的关键不等式：
1. 在 `cos u₀ ≤ 0` 时，`M'' > 0` 立即成立；
2. 在 `cos u₀ > 0` 时，驻点处的 `M''` 与核心括号 `m - q * (L + 2 * B) + q^3 * B * L`
   同号，且该括号在全部合法范围 `0 < m < u₀ < π / 2` 上严格为正。
-/

namespace DelaunayLean.Section4

open Real
open DelaunayLean.Section6

/-- 严格版 `sin m - m * cos m > 0`（对 `0 < m < π / 2`） -/
lemma sin_sub_mul_cos_pos {m : ℝ} (hm0 : 0 < m) (hm1 : m < π / 2) :
    0 < sin m - m * cos m := by
  have h1 := sin_sub_mul_cos_ge_cube hm0.le hm1.le
  have hsin : 0 < sin m := sin_pos_of_pos_of_lt_pi hm0 (by linarith [pi_pos])
  have hpos : 0 < m ^ 2 * sin m / 3 := by positivity
  linarith

/-- 严格版 `G_fn m > 0`（对 `0 < m < π / 2`） -/
lemma G_fn_pos {m : ℝ} (hm0 : 0 < m) (hm1 : m < π / 2) : 0 < G_fn m := by
  have h1 := G_fn_ge_quartic hm0.le hm1.le
  have hsin : 0 < sin m := sin_pos_of_pos_of_lt_pi hm0 (by linarith [pi_pos])
  have hpos : 0 < m ^ 3 * sin m ^ 2 / 4 := by positivity
  linarith

/-- 证明 `L > B`，即 `m^2 / sin^2 m - 1 > 1 - m * cot m` -/
lemma L_gt_B {m : ℝ} (hm0 : 0 < m) (hm1 : m < π / 2) :
    1 - m * cos m / sin m < m ^ 2 / sin m ^ 2 - 1 := by
  have hsin : 0 < sin m := sin_pos_of_pos_of_lt_pi hm0 (by linarith [pi_pos])
  -- 等价于 h(m) := m^2 + m * sin m * cos m - 2 * sin^2 m > 0
  let h : ℝ → ℝ := fun x => x ^ 2 + x * sin x * cos x - 2 * sin x ^ 2
  have hderiv : ∀ x : ℝ, HasDerivAt h (G_fn x) x := by
    intro x
    have d1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      convert hasDerivAt_pow 2 x using 1
      ring
    have d2 : HasDerivAt (fun t => t * sin t * cos t)
        (((1 * sin x + x * cos x) * cos x) + (x * sin x) * (-sin x)) x :=
      ((hasDerivAt_id x).mul (hasDerivAt_sin x)).mul (hasDerivAt_cos x)
    have d3 : HasDerivAt (fun t => 2 * sin t ^ 2) (4 * sin x * cos x) x := by
      convert ((hasDerivAt_sin x).pow 2).const_mul 2 using 1
      ring
    convert (d1.add d2).sub d3 using 1
    unfold G_fn
    have hsc := sin_sq_add_cos_sq x
    linear_combination x * hsc
  have hstrict : StrictMonoOn h (Set.Icc 0 (π / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 (π / 2))
    · exact fun x _ => (hderiv x).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x).deriv]
      exact G_fn_pos hx.1 hx.2
  have h0 : h 0 = 0 := by simp [h]
  have hpos : 0 < h m := by
    rw [← h0]
    exact hstrict ⟨le_rfl, by linarith [pi_pos]⟩ ⟨hm0.le, hm1.le⟩ hm0
  have hdiff : (m ^ 2 / sin m ^ 2 - 1) - (1 - m * cos m / sin m) = h m / sin m ^ 2 := by
    simp only [h]
    field_simp [hsin.ne']
    ring
  have hpos_div : 0 < h m / sin m ^ 2 := by positivity
  linarith

/-- 证明 `cot^2 m * L < 1` -/
lemma cot_sq_mul_L_lt_one {m : ℝ} (hm0 : 0 < m) (hm1 : m < π / 2) :
    (cos m / sin m) ^ 2 * (m ^ 2 / sin m ^ 2 - 1) < 1 := by
  have hsin : 0 < sin m := sin_pos_of_pos_of_lt_pi hm0 (by linarith [pi_pos])
  have hcos : 0 < cos m := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hm1⟩
  have hmcos : m * cos m < sin m := by linarith [sin_sub_mul_cos_pos hm0 hm1]
  have hsc : sin m ^ 2 + cos m ^ 2 = 1 := sin_sq_add_cos_sq m
  have hdiff : 1 - (cos m / sin m) ^ 2 * (m ^ 2 / sin m ^ 2 - 1) =
      (sin m ^ 2 - (m * cos m) ^ 2) / sin m ^ 4 := by
    field_simp [hsin.ne']
    nlinarith
  have hnum : 0 < sin m ^ 2 - (m * cos m) ^ 2 := by
    have hmc : 0 < m * cos m := by positivity
    nlinarith
  have hpos : 0 < (sin m ^ 2 - (m * cos m) ^ 2) / sin m ^ 4 := by positivity
  linarith

/-- 第 4 节核心定理：混合接触驻点处 `M''` 的括号严格为正 -/
theorem section4_bracket_pos {m q : ℝ} (hm0 : 0 < m) (hm1 : m < π / 2)
    (hq0 : 0 ≤ q) (hq1 : q ≤ cos m / sin m) :
    let B := 1 - m * cos m / sin m
    let L := m ^ 2 / sin m ^ 2 - 1
    0 < m - q * (L + 2 * B) + q ^ 3 * B * L := by
  intro B L
  have hsin : 0 < sin m := sin_pos_of_pos_of_lt_pi hm0 (by linarith [pi_pos])
  have hcos : 0 < cos m := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hm1⟩
  have hB_pos : 0 < B := by
    simp only [B]
    have := sin_sub_mul_cos_pos hm0 hm1
    rw [sub_pos, div_lt_one hsin]
    linarith
  have hL_gt_B : B < L := L_gt_B hm0 hm1
  have hL_pos : 0 < L := by linarith
  have hcotL : (cos m / sin m) ^ 2 * L < 1 := cot_sq_mul_L_lt_one hm0 hm1
  set cotm := cos m / sin m
  let P : ℝ → ℝ := fun t => m - t * (L + 2 * B) + t ^ 3 * B * L
  -- P 在 [0, cot m] 上单调递减
  have hP_anti : AntitoneOn P (Set.Icc 0 cotm) := by
    have hderiv : ∀ t : ℝ, HasDerivAt P (-(L + 2 * B) + 3 * t ^ 2 * B * L) t := by
      intro t
      have d1 : HasDerivAt (fun x => m - x * (L + 2 * B)) (0 - 1 * (L + 2 * B)) t :=
        (hasDerivAt_const t m).sub ((hasDerivAt_id t).mul_const (L + 2 * B))
      have d2 : HasDerivAt (fun x : ℝ => x ^ 3 * B * L) (3 * t ^ (3 - 1) * B * L) t :=
        ((hasDerivAt_pow 3 t).mul_const B).mul_const L
      convert d1.add d2 using 1
      ring
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 cotm)
    · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Icc 0 cotm := interior_subset ht
      rw [(hderiv t).deriv]
      have ht2 : t ^ 2 ≤ cotm ^ 2 := by nlinarith [ht'.1, ht'.2]
      have hBL : 0 < B * L := mul_pos hB_pos hL_pos
      have h3 : 3 * t ^ 2 * B * L ≤ 3 * (cotm ^ 2 * L) * B := by
        have := mul_le_mul_of_nonneg_right ht2 hBL.le
        linarith
      nlinarith
  have hP_ge : P cotm ≤ P q := hP_anti ⟨hq0, hq1⟩ ⟨by positivity, le_rfl⟩ hq1
  -- 计算 P(cot m) = B * [m * sin m - cos m * (1 - m^2 * cot^2 m)] / sin^3 m > 0
  have hP_cot : P cotm =
      B * (m * sin m - cos m * (1 - m ^ 2 * cotm ^ 2)) / sin m ^ 3 := by
    simp only [P, B, L, cotm]
    have hsc := sin_sq_add_cos_sq m
    field_simp [hsin.ne']
    have hcos2 : cos m ^ 2 = 1 - sin m ^ 2 := by linarith
    have hcos3 : cos m ^ 3 = cos m * (1 - sin m ^ 2) := by
      calc cos m ^ 3 = cos m * cos m ^ 2 := by ring
        _ = cos m * (1 - sin m ^ 2) := by rw [hcos2]
    have hcos4 : cos m ^ 4 = (1 - sin m ^ 2) ^ 2 := by
      calc cos m ^ 4 = (cos m ^ 2) ^ 2 := by ring
        _ = (1 - sin m ^ 2) ^ 2 := by rw [hcos2]
    ring_nf
    simp only [hcos4, hcos3, hcos2]
    ring
  have hsin_lt_m : sin m < m := sin_lt hm0
  have h1_m2cot2 : 1 - m ^ 2 * cotm ^ 2 < sin m ^ 2 := by
    have hsc := sin_sq_add_cos_sq m
    have hdiff : sin m ^ 2 - (1 - m ^ 2 * cotm ^ 2) =
        cos m ^ 2 * (m ^ 2 - sin m ^ 2) / sin m ^ 2 := by
      simp only [cotm]
      field_simp [hsin.ne']
      nlinarith
    have hpos : 0 < cos m ^ 2 * (m ^ 2 - sin m ^ 2) / sin m ^ 2 := by
      have : 0 < m ^ 2 - sin m ^ 2 := by nlinarith
      positivity
    linarith
  have hnum_pos : 0 < m * sin m - cos m * (1 - m ^ 2 * cotm ^ 2) := by
    have h1 : cos m * (1 - m ^ 2 * cotm ^ 2) < cos m * sin m ^ 2 :=
      mul_lt_mul_of_pos_left h1_m2cot2 hcos
    have hcos_lt1 : cos m ≤ 1 := cos_le_one m
    have h2 : cos m * sin m ^ 2 ≤ sin m ^ 2 := by nlinarith
    have h3 : sin m ^ 2 < m * sin m := by nlinarith
    linarith
  have hP_cot_pos : 0 < P cotm := by
    rw [hP_cot]
    positivity
  exact lt_of_lt_of_le hP_cot_pos hP_ge

/-- 第 4 节完整版：在 `cos u₀ > 0` 且驻点条件 `Δ / r = 2(cos a - f)/(1 - f^2)` 下，`M'' > 0` -/
theorem section4_Mpp_pos {a m r R Δ : ℝ} (ha : 0 < a) (hm : 0 < m)
    (hu0 : a + m < π / 2) (hr : 0 < r) (hΔ : 0 < Δ)
    (hstat : r - R = Δ * (m * cos (a + m) / sin m))
    (hgeom : r ^ 2 - R ^ 2 = Δ * (2 * r * cos a - Δ)) :
    let u0 := a + m
    let s := sin m
    let B := 1 - m * cos m / s
    0 < m * Δ ^ 2 * sin u0 ^ 2 / (r * s ^ 2) - 2 * B * Δ * cos u0 / s := by
  intro u0 s B
  have hm_lt : m < π / 2 := by linarith
  have hs : 0 < s := sin_pos_of_pos_of_lt_pi hm (by linarith [pi_pos])
  have hcm : 0 < cos m := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hm_lt⟩
  have hsu0 : 0 < sin u0 := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hcu0 : 0 < cos u0 := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hu0⟩
  set f := m * cos u0 / s
  have hf_pos : 0 < f := by positivity
  have hf_lt1 : f < 1 := by
    simp only [f]
    rw [div_lt_one hs]
    have hcu0_lt : cos u0 < cos m :=
      cos_lt_cos_of_nonneg_of_le_pi hm.le (by linarith [pi_pos]) (by linarith)
    have hmcos : m * cos m < s := by linarith [sin_sub_mul_cos_pos hm hm_lt]
    nlinarith
  have h1f2 : 0 < 1 - f ^ 2 := by nlinarith
  have hΔr : Δ / r = 2 * (cos a - f) / (1 - f ^ 2) := by
    have hR : R = r - Δ * f := by linarith
    have h1 : r ^ 2 - R ^ 2 = Δ * (2 * r * f - Δ * f ^ 2) := by rw [hR]; ring
    have h2 : 2 * r * f - Δ * f ^ 2 = 2 * r * cos a - Δ := by
      have : Δ * (2 * r * f - Δ * f ^ 2) = Δ * (2 * r * cos a - Δ) := by linarith
      exact mul_left_cancel₀ hΔ.ne' this
    have h3 : Δ * (1 - f ^ 2) = 2 * r * (cos a - f) := by linarith
    rw [div_eq_div_iff hr.ne' h1f2.ne']
    linarith
  set q := cos u0 / sin u0
  set L := m ^ 2 / s ^ 2 - 1
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ cos m / s := by
    simp only [q]
    rw [div_le_div_iff₀ hsu0 hs]
    have : sin (u0 - m) = sin u0 * cos m - cos u0 * sin m := sin_sub u0 m
    have ha_sin : 0 < sin (u0 - m) := by
      have : u0 - m = a := by simp only [u0]; ring
      rw [this]
      exact sin_pos_of_pos_of_lt_pi ha (by linarith [pi_pos])
    linarith
  have hbr : 0 < m - q * (L + 2 * B) + q ^ 3 * B * L :=
    section4_bracket_pos hm hm_lt hq0 hq1
  -- 展开验证 M'' = 2 * Δ * sin^3 u0 * bracket / (s * (1 - f^2))
  have hMpp_id : m * Δ ^ 2 * sin u0 ^ 2 / (r * s ^ 2) - 2 * B * Δ * cos u0 / s =
      2 * Δ * sin u0 ^ 3 * (m - q * (L + 2 * B) + q ^ 3 * B * L) / (s * (1 - f ^ 2)) := by
    have hcos_a : cos a = cos u0 * cos m + sin u0 * sin m := by
      have : a = u0 - m := by simp only [u0]; ring
      rw [this, cos_sub]
    have hΔ_eq : Δ = r * (2 * (cos a - f) / (1 - f ^ 2)) := by
      rw [← hΔr]; field_simp [hr.ne']
    have h1 : m * Δ ^ 2 * sin u0 ^ 2 / (r * s ^ 2) =
        Δ * (Δ / r) * m * sin u0 ^ 2 / s ^ 2 := by ring
    rw [h1, hΔr, hcos_a]
    simp only [f, q, B, L]
    have hsc_u0 : sin u0 ^ 2 + cos u0 ^ 2 = 1 := sin_sq_add_cos_sq u0
    have hsc_m : s ^ 2 + cos m ^ 2 = 1 := sin_sq_add_cos_sq m
    have hs2_ne : s ^ 2 - (m * cos u0) ^ 2 ≠ 0 := by
      have : 0 < s ^ 2 * (1 - f ^ 2) := mul_pos (sq_pos_of_pos hs) h1f2
      have hsf : s ^ 2 * (1 - f ^ 2) = s ^ 2 - (m * cos u0) ^ 2 := by
        simp only [f]; field_simp [hs.ne']
      linarith
    have hs2_ne' : s ^ 2 - cos u0 ^ 2 * m ^ 2 ≠ 0 := by
      convert hs2_ne using 1; ring
    field_simp [hs.ne', hsu0.ne', h1f2.ne', hs2_ne, hs2_ne']
    have hs_eq : sin m = s := rfl
    rw [hs_eq]
    linear_combination (s ^ 3 * cos u0 - m * s ^ 2 * cos u0 * cos m) * hsc_u0
  rw [hMpp_id]
  positivity

end DelaunayLean.Section4
