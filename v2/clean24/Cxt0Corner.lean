import AvgTangent

open scoped RealInnerProductSpace
open Set

namespace DT
noncomputable section

/-! ## 1. Symmetry of `Four` (justifying `swap_orient = True` for `c × t0`) -/

/-- `Four K` is symmetric in `p` and `q`: swapping `(p, q)` and swapping witnesses `(a, b)`
    negates both `turn` signs and preserves `inc` (an even permutation of the 4 points). -/
theorem four_symm {K : Set P} {p q : P} (h : Four K q p) : Four K p q := by
  rcases h with ⟨a, ha, b, hb, h1, h2, h3⟩
  refine ⟨b, hb, a, ha, ?_, ?_, ?_⟩
  · have : turn p q b = -turn q p b := by unfold turn; ring
    linarith
  · have : turn p q a = -turn q p a := by unfold turn; ring
    linarith
  · have hinc : inc p q b a = inc q p a b := by
      unfold inc turn
      rw [norm2, norm2, norm2, norm2]
      ring
    linarith

/-! ## 2. New geometric lemma `wide_c_wedge` (relaxing `angle ≤ 0.2` to `≤ 0.35` for `c × t0`) -/

/-- Extended wide-wedge lemma for corners whose initial tangent determinant exceeds `0.2`
    (for `c × t0`, `det(V₀, U₀) ≈ 0.2353 ∈ (0.2, 0.35)` while `det(V, e_C) > 0.99`,
    `det(e_C, U) > 0.99`, `‖U‖² > 0.99`, `‖V‖² > 0.99`).
    Reuses the exact `0.22 * max s t ≤ r ≤ 0.30 * max s t` band of `Wide.pick_wide`. -/
theorem wide_c_wedge {K : Set P} {p q o w : P} {s t r : ℝ}
    (ho : o ∈ K) (hw : w ∈ K) (hs : 0 < s) (ht : 0 < t)
    (lo : 0.22 * max s t ≤ r) (hi : r ≤ 0.30 * max s t)
    (pq : 0 < turn o p q) (angle : turn o p q ≤ 0.35 * s * t)
    (pw : 0.9 * s * r ≤ turn o p w) (wq : 0.9 * t * r ≤ turn o w q)
    (np : 0.9 * s ^ 2 ≤ ‖p - o‖ ^ 2) (nq : 0.9 * t ^ 2 ≤ ‖q - o‖ ^ 2)
    (nw : ‖w - o‖ ^ 2 = r ^ 2) : Four K p q := by
  have rs := (mul_le_mul_of_nonneg_left (le_max_left s t) (by norm_num : (0 : ℝ) ≤ 0.22)).trans lo
  have rt := (mul_le_mul_of_nonneg_left (le_max_right s t) (by norm_num : (0 : ℝ) ≤ 0.22)).trans lo
  have hr : 0 < r := by linarith
  have sum := hi.trans (mul_le_mul_of_nonneg_left
    (max_le (by linarith : s ≤ s + t) (by linarith : t ≤ s + t)) (by norm_num))
  have tri : turn p q w = turn o p q - turn o p w - turn o w q := by unfold turn; ring
  refine ⟨o, ho, w, hw, by rwa [show turn p q o = turn o p q by unfold turn; ring], ?_, ?_⟩
  · linarith only [tri, angle, pw, wq, mul_le_mul_of_nonneg_left rs ht.le,
      mul_le_mul_of_nonneg_left rt hs.le, mul_pos hs ht]
  · have cyc : inc p q o w = inc o p q w := by unfold inc turn; ring
    rw [cyc, translated_inc, nw, show turn o q w = -turn o w q by unfold turn; ring]
    have A := mul_le_mul pw nq (by positivity) (by linarith [show 0 < 0.9 * s * r by positivity])
    have B := mul_le_mul wq np (by positivity) (by linarith [show 0 < 0.9 * t * r by positivity])
    have h := mul_le_mul_of_nonneg_right sum (show 0 ≤ s * t * r by positivity)
    linarith only [A, B, h, mul_le_mul_of_nonneg_right angle (sq_nonneg r),
      show 0 < s * t * r * (s + t) by positivity]

/-- Normalized-chord expansion feeding `wide_c_wedge` and `Wide.pick_wide`. -/
theorem wide_c_expand {K : Set P} {o U V e : P} {s t w0_rad : ℝ}
    (ho : o ∈ K)
    (hray : ∀ i : ℕ, o + (w0_rad * (1 / 1.18 : ℝ) ^ i) • e ∈ K)
    (hs : 0 < s) (ht : 0 < t)
    (hfirst : 0.22 * max s t ≤ w0_rad)
    (he : ‖e‖ = 1)
    (hdet_pos : 0 < det2 U V)
    (hdet_hi : det2 U V ≤ 0.35)
    (hUe : 0.9 ≤ det2 U e)
    (heV : 0.9 ≤ det2 e V)
    (hU2 : 0.9 ≤ ‖U‖ ^ 2)
    (hV2 : 0.9 ≤ ‖V‖ ^ 2) :
    Four K (o + s • U) (o + t • V) := by
  have hm : 0 < max s t := lt_of_lt_of_le hs (le_max_left s t)
  obtain ⟨i, hr_lo, hr_hi⟩ := pick_wide hm hfirst
  set r := w0_rad * (1 / 1.18 : ℝ) ^ i
  have hr_pos : 0 < r := by
    have : 0 < 0.22 * max s t := by positivity
    linarith
  refine wide_c_wedge ho (hray i) hs ht hr_lo hr_hi ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [turn_smul_add]; exact mul_pos (mul_pos hs ht) hdet_pos
  · rw [turn_smul_add]
    have := mul_le_mul_of_nonneg_left hdet_hi (mul_pos hs ht).le
    linarith
  · rw [turn_smul_add]
    have hmul := mul_le_mul_of_nonneg_left hUe (mul_pos hs hr_pos).le
    have hreq : s * (w0_rad * (1 / 1.18 : ℝ) ^ i) * det2 U e = s * r * det2 U e := rfl
    linarith
  · rw [turn_smul_add]
    have hmul := mul_le_mul_of_nonneg_left heV (mul_pos hr_pos ht).le
    have hreq : (w0_rad * (1 / 1.18 : ℝ) ^ i) * t * det2 e V = r * t * det2 e V := rfl
    linarith
  · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have := mul_le_mul_of_nonneg_left hU2 (sq_nonneg s); linarith
  · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have := mul_le_mul_of_nonneg_left hV2 (sq_nonneg t); linarith
  · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he, one_pow, mul_one]

/-- Swapped-orientation version directly producing `Four K (o + s • U) (o + t • V)`
    when `det2 V U ∈ (0, 0.35]` and `e` lies from `V` to `U` (the exact orientation of `c × t0`). -/
theorem wide_c_expand_swapped {K : Set P} {o U V e : P} {s t w0_rad : ℝ}
    (ho : o ∈ K)
    (hray : ∀ i : ℕ, o + (w0_rad * (1 / 1.18 : ℝ) ^ i) • e ∈ K)
    (hs : 0 < s) (ht : 0 < t)
    (hfirst : 0.22 * max s t ≤ w0_rad)
    (he : ‖e‖ = 1)
    (hdet_pos : 0 < det2 V U)
    (hdet_hi : det2 V U ≤ 0.35)
    (hVe : 0.9 ≤ det2 V e)
    (heU : 0.9 ≤ det2 e U)
    (hU2 : 0.9 ≤ ‖U‖ ^ 2)
    (hV2 : 0.9 ≤ ‖V‖ ^ 2) :
    Four K (o + s • U) (o + t • V) := by
  have hfirst' : 0.22 * max t s ≤ w0_rad := by rwa [max_comm]
  exact four_symm (wide_c_expand ho hray ht hs hfirst' he hdet_pos hdet_hi hVe heU hV2 hU2)

/-! ## 3. New geometric lemma `unit_circle_four` & `unit_circle_chord_four`
    (eliminating the `v → 0+` singularity on `[0, 113/128] × (0, 1]`) -/

/-- Core algebraic identity: when `p, a, b` all lie on the unit circle `‖·‖² = 1`,
    `inc p q a b` collapses to `turn p a b * (‖q‖² - 1)`. -/
theorem inc_unit_circle {p q a b : P}
    (hp : ‖p‖ ^ 2 = 1) (ha : ‖a‖ ^ 2 = 1) (hb : ‖b‖ ^ 2 = 1) :
    inc p q a b = turn p a b * (‖q‖ ^ 2 - 1) := by
  unfold inc
  rw [hp, ha, hb]
  ring

/-- Unit-circle `Four` criterion: if `p, a, b` lie on the unit circle (`a, b ∈ K`),
    `q` lies strictly outside the unit circle (`1 < ‖q‖²`), `a` is strictly left of `p → q`,
    `b` is strictly right of `p → q`, and `turn p a b < 0`, then `Four K p q`. -/
theorem unit_circle_four {K : Set P} {p q a b : P}
    (haK : a ∈ K) (hbK : b ∈ K)
    (hp : ‖p‖ ^ 2 = 1) (ha : ‖a‖ ^ 2 = 1) (hb : ‖b‖ ^ 2 = 1)
    (hq : 1 < ‖q‖ ^ 2)
    (hleft : 0 < turn p q a)
    (hright : turn p q b < 0)
    (horient : turn p a b < 0) :
    Four K p q := by
  refine ⟨a, haK, b, hbK, hleft, hright, ?_⟩
  rw [inc_unit_circle hp ha hb]
  exact mul_neg_of_neg_of_pos horient (by linarith)

/-- Outward normalized chord from a unit-circle corner `o` (`‖o‖² = 1`) stays strictly
    outside the unit circle for ALL `t > 0`, no matter how small `t` is! -/
theorem norm_sq_gt_one_of_inner_pos {o V : P} {t : ℝ}
    (ho : ‖o‖ ^ 2 = 1) (ht : 0 < t) (hdot : 0 < ⟪o, V⟫) :
    1 < ‖o + t • V‖ ^ 2 := by
  have hexp : ‖o + t • V‖ ^ 2 = ‖o‖ ^ 2 + 2 * t * ⟪o, V⟫ + t ^ 2 * ‖V‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht.le, mul_pow,
      real_inner_smul_right]
    ring
  rw [hexp, ho]
  have h1 : 0 < 2 * t * ⟪o, V⟫ := by positivity
  have h2 : 0 ≤ t ^ 2 * ‖V‖ ^ 2 := by positivity
  linarith

/-- Average-tangent inner-product positivity (justifying `avg_0_to_b` for `⟪C, V⟫ > 0`):
    if `γ` starts at `o`, has derivative `τ` on `[0, t]` (`t > 0`), and `⟪o, τ u⟫ > 0`
    throughout `[0, t]`, then `⟪o, t⁻¹ • (γ t - o)⟫ > 0` and hence `1 < ‖γ t‖²`. -/
theorem avg_tangent_inner_pos {γ τ : ℝ → P} {o : P} {t : ℝ}
    (ht : 0 < t) (hγ0 : γ 0 = o)
    (hγ : ∀ u ∈ Icc 0 t, HasDerivAt γ (τ u) u)
    (hpos : ∀ u ∈ Icc 0 t, 0 < ⟪o, τ u⟫) :
    0 < ⟪o, t⁻¹ • (γ t - o)⟫ := by
  let φ : ℝ → ℝ := fun u => ⟪o, γ u - o⟫
  have hφ : ∀ u ∈ Icc 0 t, HasDerivAt φ ⟪o, τ u⟫ u := by
    intro u hu
    have h1 : HasDerivAt (fun x => γ x - o) (τ u) u := (hγ u hu).sub_const o
    simpa [φ] using (hasDerivAt_const u o).inner ℝ h1
  have hcont : ContinuousOn φ (Icc 0 t) :=
    fun u hu => (hφ u hu).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun u => ⟪o, τ u⟫) ht hcont
    (fun u hu => hφ u (Ioo_subset_Icc_self hu))
  have hφ0 : φ 0 = 0 := by simp [φ, hγ0]
  rw [hφ0, sub_zero, sub_zero] at hslope
  have heq : ⟪o, t⁻¹ • (γ t - o)⟫ = φ t / t := by
    simp only [φ, real_inner_smul_right, div_eq_inv_mul]
  rw [heq, ← hslope]
  exact hpos c (Ioo_subset_Icc_self hc)

/-- Combined chord-form unit-circle `Four` lemma: holds uniformly for ALL `t > 0`
    without needing `‖q_box‖² > 1` on a box touching `t = 0`. -/
theorem unit_circle_chord_four {K : Set P} {p o V a b : P} {t : ℝ}
    (haK : a ∈ K) (hbK : b ∈ K)
    (hp : ‖p‖ ^ 2 = 1) (ho : ‖o‖ ^ 2 = 1) (ha : ‖a‖ ^ 2 = 1) (hb : ‖b‖ ^ 2 = 1)
    (ht : 0 < t) (hdot : 0 < ⟪o, V⟫)
    (hleft : 0 < turn p (o + t • V) a)
    (hright : turn p (o + t • V) b < 0)
    (horient : turn p a b < 0) :
    Four K p (o + t • V) :=
  unit_circle_four haK hbK hp ha hb (norm_sq_gt_one_of_inner_pos ho ht hdot) hleft hright horient

/-! ## 4. Concrete `c × t0` parameterization and applicability conditions -/

/-- Exact parameterization of arc `c` in `fans.py`: `c(u) = rot(π/2 - 2*X*u)` for `u ∈ [0, 1]`. -/
def cArc (X u : ℝ) : P :=
  !₂[Real.cos (Real.pi / 2 - 2 * X * u), Real.sin (Real.pi / 2 - 2 * X * u)]

/-- Corner `C = c(1) = rot(π/2 - 2*X)`. -/
def cCorner (X : ℝ) : P := cArc X 1

/-- Lower central corner `Z = -i = (0, -1)`. -/
def zCorner : P := !₂[0, -1]

/-- Guard ray `C` direction `e_C = rot(0.21)` from `fans.py`. -/
def cRayDir : P := !₂[Real.cos 0.21, Real.sin 0.21]

/-- Actual first radius of guard ray `C` from `fans.py`: `w_C = 0.04`. -/
def cRayFirstRad : ℝ := 0.04

theorem norm_cArc_sq (X u : ℝ) : ‖cArc X u‖ ^ 2 = 1 := by
  rw [norm2]
  simp only [cArc, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h := Real.sin_sq_add_cos_sq (Real.pi / 2 - 2 * X * u)
  linarith

theorem norm_cCorner_sq (X : ℝ) : ‖cCorner X‖ ^ 2 = 1 :=
  norm_cArc_sq X 1

theorem norm_zCorner_sq : ‖zCorner‖ ^ 2 = 1 := by
  rw [norm2]
  simp only [zCorner, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

theorem norm_cRayDir : ‖cRayDir‖ = 1 := by
  have hsq : ‖cRayDir‖ ^ 2 = 1 := by
    rw [norm2]
    simp only [cRayDir, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h := Real.sin_sq_add_cos_sq 0.21
    linarith
  nlinarith [norm_nonneg cRayDir]

/-- Arc `c` traversed backwards from `C = c(1)` by arclength `s = 2*X*(1 - u)` is identically
    `AvgTangent.circleArc 0 1 (π/2 - 2*X) s`. -/
theorem cArc_eq_circleArc {X s : ℝ} (hX : X ≠ 0) :
    cArc X (1 - s / (2 * X)) = circleArc 0 1 (Real.pi / 2 - 2 * X) s := by
  have hang : Real.pi / 2 - 2 * X * (1 - s / (2 * X)) = Real.pi / 2 - 2 * X + s / 1 := by
    field_simp [hX]; ring
  ext k
  fin_cases k
  · simp only [cArc, circleArc, PiLp.smul_apply,
      smul_eq_mul, zero_add, one_mul, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, hang]
  · simp only [cArc, circleArc, PiLp.smul_apply,
      smul_eq_mul, zero_add, one_mul, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_zero, hang]

/-- Exact normalized chord identity for `c` backwards from `C = c(1)` by arclength `s > 0`. -/
theorem cArc_chord_eq_sinc {X s : ℝ} (hX : X ≠ 0) (hs : s ≠ 0) :
    s⁻¹ • (cArc X (1 - s / (2 * X)) - cCorner X) =
      (Real.sin (s / 2) / (s / 2)) • unitTan (Real.pi / 2 - 2 * X + s / 2) := by
  have h0 : cCorner X = circleArc 0 1 (Real.pi / 2 - 2 * X) 0 := by
    have := cArc_eq_circleArc (X := X) (s := 0) hX
    simpa [cCorner] using this
  rw [cArc_eq_circleArc hX, h0]
  have hc := circle_chord_eq_sinc_mid_tangent (0 : P) (r := 1) (θ₀ := Real.pi / 2 - 2 * X) (s := s)
    one_ne_zero hs
  simpa [mul_one] using hc

/-- For any `s ∈ (0, 0.1818]` (covering the entire `u ∈ [113/128, 1)` corner strip since
    `2 * X * (15/128) < 0.174`), `sin(s/2)/(s/2) ∈ [0.998, 1]` and hence
    the normalized chord of `c` satisfies `0.9 ≤ ‖U‖²`. -/
theorem cArc_chord_norm_sq_ge_9 {X s : ℝ} (hX : X ≠ 0) (hs : 0 < s) (hs_hi : s ≤ 0.1818) :
    0.9 ≤ ‖s⁻¹ • (cArc X (1 - s / (2 * X)) - cCorner X)‖ ^ 2 := by
  rw [cArc_chord_eq_sinc hX hs.ne']
  have hx : 0 < s / 2 := by linarith
  obtain ⟨hlo, _⟩ := sin_div_bounds hx
  have hsinc_ge : 0.998 ≤ Real.sin (s / 2) / (s / 2) := by nlinarith
  rw [norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ Real.sin (s / 2) / (s / 2)),
    norm_unitTan, mul_one]
  nlinarith

/-- Concrete arithmetic check for the `c × t0` corner strip `[113/128, 1) × (0, 1]`:
    for `0 < X ≤ 0.74` (Dottie number `X ≈ 0.739085`) and `u ∈ [113/128, 1)`,
    the backward arclength `s = 2 * X * (1 - u)` satisfies `0 < s ≤ 0.1818` and `0.22 * s ≤ 0.04`. -/
theorem cxt0_corner_s_bounds {X u : ℝ} (hX_pos : 0 < X) (hX_hi : X ≤ 0.74)
    (hu_lo : (113 : ℝ) / 128 ≤ u) (hu_lt : u < 1) :
    0 < 2 * X * (1 - u) ∧ 2 * X * (1 - u) ≤ 0.1818 ∧
      0.22 * (2 * X * (1 - u)) ≤ cRayFirstRad := by
  have h1 : 0 < 1 - u := by linarith
  have h2 : 1 - u ≤ (15 : ℝ) / 128 := by linarith
  refine ⟨by positivity, ?_, ?_⟩
  · nlinarith
  · unfold cRayFirstRad; nlinarith

/-- End-to-end concrete theorem for the `c × t0` `WideC` corner `[113/128, 1) × (0, 1]`:
    connects the actual arc `cArc X u`, corner `cCorner X`, guard ray `cRayDir = rot(0.21)`
    with actual first radius `cRayFirstRad = 0.04`, and `t0` point `cCorner X + t • V`
    (`0 < t ≤ 0.1818`, actual total length `L_t0 ≈ 0.175976`) directly to `Four K (cArc X u) (cCorner X + t • V)`. -/
theorem cxt0_wide_c_corner {K : Set P} {V : P} {X u t : ℝ}
    (hC : cCorner X ∈ K)
    (hray : ∀ i : ℕ, cCorner X + (cRayFirstRad * (1 / 1.18 : ℝ) ^ i) • cRayDir ∈ K)
    (hX_pos : 0 < X) (hX_hi : X ≤ 0.74)
    (hu_lo : (113 : ℝ) / 128 ≤ u) (hu_lt : u < 1)
    (ht_pos : 0 < t) (ht_hi : t ≤ 0.1818)
    (hdet_pos : 0 < det2 V ((Real.sin (X * (1 - u)) / (X * (1 - u))) •
      unitTan (Real.pi / 2 - 2 * X + X * (1 - u))))
    (hdet_hi : det2 V ((Real.sin (X * (1 - u)) / (X * (1 - u))) •
      unitTan (Real.pi / 2 - 2 * X + X * (1 - u))) ≤ 0.35)
    (hVe : 0.9 ≤ det2 V cRayDir)
    (heU : 0.9 ≤ det2 cRayDir ((Real.sin (X * (1 - u)) / (X * (1 - u))) •
      unitTan (Real.pi / 2 - 2 * X + X * (1 - u))))
    (hV2 : 0.9 ≤ ‖V‖ ^ 2) :
    Four K (cArc X u) (cCorner X + t • V) := by
  set s : ℝ := 2 * X * (1 - u)
  obtain ⟨hs_pos, hs_hi, hs_first⟩ := cxt0_corner_s_bounds hX_pos hX_hi hu_lo hu_lt
  change 0 < s at hs_pos
  change s ≤ 0.1818 at hs_hi
  change 0.22 * s ≤ cRayFirstRad at hs_first
  have hfirst : 0.22 * max s t ≤ cRayFirstRad := by
    have ht_first : 0.22 * t ≤ cRayFirstRad := by unfold cRayFirstRad; linarith
    rcases max_cases s t with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
  set U : P := s⁻¹ • (cArc X u - cCorner X)
  have hu_eq : 1 - s / (2 * X) = u := by
    simp only [s]; field_simp [hX_pos.ne']; ring
  have hs2 : s / 2 = X * (1 - u) := by simp only [s]; ring
  have hU_sinc : U = (Real.sin (X * (1 - u)) / (X * (1 - u))) •
      unitTan (Real.pi / 2 - 2 * X + X * (1 - u)) := by
    have hc := cArc_chord_eq_sinc hX_pos.ne' hs_pos.ne'
    rw [hu_eq, hs2] at hc
    exact hc
  have hU2 : 0.9 ≤ ‖U‖ ^ 2 := by
    have h9 := cArc_chord_norm_sq_ge_9 hX_pos.ne' hs_pos hs_hi
    rwa [hu_eq] at h9
  have hp_eq : cCorner X + s • U = cArc X u := by
    simp only [U, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul, add_sub_cancel]
  rw [← hp_eq]
  rw [← hU_sinc] at hdet_pos hdet_hi heU
  exact wide_c_expand_swapped hC hray hs_pos ht_pos hfirst norm_cRayDir
    hdet_pos hdet_hi hVe heU hU2 hV2

/-- End-to-end concrete theorem for the `c × t0` unit-circle region `[0, 113/128] × (0, 1]`:
    connects `p = cArc X u`, witness `a = cArc X u_wit`, witness `b = zCorner`, and
    `q = cCorner X + t • V` (`t > 0`, `⟪cCorner X, V⟫ > 0`) directly to `Four K (cArc X u) q`. -/
theorem cxt0_unit_circle_four {K : Set P} {V : P} {X u u_wit t : ℝ}
    (haK : cArc X u_wit ∈ K) (hzK : zCorner ∈ K)
    (ht : 0 < t) (hdot : 0 < ⟪cCorner X, V⟫)
    (hleft : 0 < turn (cArc X u) (cCorner X + t • V) (cArc X u_wit))
    (hright : turn (cArc X u) (cCorner X + t • V) zCorner < 0)
    (horient : turn (cArc X u) (cArc X u_wit) zCorner < 0) :
    Four K (cArc X u) (cCorner X + t • V) :=
  unit_circle_chord_four haK hzK (norm_cArc_sq X u) (norm_cCorner_sq X)
    (norm_cArc_sq X u_wit) norm_zCorner_sq ht hdot hleft hright horient

/-- Curve-level version of `cxt0_unit_circle_four` for `q = γ t` (e.g. `t0` parameterized
    by arclength from `C = cCorner X`) when `avg_0_to_b` verifies `⟪cCorner X, τ r⟫ > 0`
    on `[0, t]`. -/
theorem cxt0_unit_circle_four_from_curve {K : Set P} {γ τ : ℝ → P} {X u u_wit t : ℝ}
    (haK : cArc X u_wit ∈ K) (hzK : zCorner ∈ K)
    (ht : 0 < t) (hγ0 : γ 0 = cCorner X)
    (hγ : ∀ r ∈ Icc 0 t, HasDerivAt γ (τ r) r)
    (hdot : ∀ r ∈ Icc 0 t, 0 < ⟪cCorner X, τ r⟫)
    (hleft : 0 < turn (cArc X u) (γ t) (cArc X u_wit))
    (hright : turn (cArc X u) (γ t) zCorner < 0)
    (horient : turn (cArc X u) (cArc X u_wit) zCorner < 0) :
    Four K (cArc X u) (γ t) := by
  set V : P := t⁻¹ • (γ t - cCorner X)
  have hV_dot : 0 < ⟪cCorner X, V⟫ := avg_tangent_inner_pos ht hγ0 hγ hdot
  have hq_eq : cCorner X + t • V = γ t := by
    simp only [V, smul_smul, mul_inv_cancel₀ ht.ne', one_smul, add_sub_cancel]
  rw [← hq_eq] at hleft hright ⊢
  exact cxt0_unit_circle_four haK hzK ht hV_dot hleft hright horient

/-- Applicability of the original R6 `WedgeExpand.wedge_expand` to `c × t0` on the tiny corner
    `[511/512, 1) × (0, 1/1024]` (with swapped orientation via `four_symm`), using the actual
    `cRayDir`, `cRayFirstRad = 0.04`, and `0.55 * max s t ≤ 0.04` for `s, t ≤ 0.072`. -/
theorem cxt0_wedge_expand_swapped {K : Set P} {o U U0 V V0 : P} {s t : ℝ}
    (ho : o ∈ K)
    (hray : ∀ i : ℕ, o + (cRayFirstRad * (1 / 1.18 : ℝ) ^ i) • cRayDir ∈ K)
    (hs : 0 < s) (ht : 0 < t)
    (hs_hi : s ≤ 0.072) (ht_hi : t ≤ 0.072)
    (hU0 : ‖U0‖ = 1) (hV0 : ‖V0‖ = 1)
    (hU : ‖U - U0‖ ≤ 0.0005) (hV : ‖V - V0‖ ≤ 0.0005)
    (hnorm_U : 0.999 ≤ ‖U‖ ^ 2) (hnorm_V : 0.999 ≤ ‖V‖ ^ 2)
    (hdet_lo : 0.002 < det2 V0 U0) (hdet_hi : det2 V0 U0 < 0.748)
    (hVe : 0.782 < det2 V0 cRayDir) (heU : 0.782 < det2 cRayDir U0) :
    Four K (o + s • U) (o + t • V) := by
  have hfirst : 0.55 * max t s ≤ cRayFirstRad := by
    unfold cRayFirstRad
    rcases max_cases t s with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
  exact four_symm (wedge_expand ho hray ht hs hfirst hV0 hU0 norm_cRayDir
    hV hU hnorm_V hnorm_U hdet_lo hdet_hi hVe heU)

#print axioms four_symm
#print axioms wide_c_wedge
#print axioms wide_c_expand
#print axioms wide_c_expand_swapped
#print axioms inc_unit_circle
#print axioms unit_circle_four
#print axioms norm_sq_gt_one_of_inner_pos
#print axioms avg_tangent_inner_pos
#print axioms unit_circle_chord_four
#print axioms norm_cArc_sq
#print axioms norm_cCorner_sq
#print axioms norm_zCorner_sq
#print axioms norm_cRayDir
#print axioms cArc_eq_circleArc
#print axioms cArc_chord_eq_sinc
#print axioms cArc_chord_norm_sq_ge_9
#print axioms cxt0_corner_s_bounds
#print axioms cxt0_wide_c_corner
#print axioms cxt0_unit_circle_four
#print axioms cxt0_unit_circle_four_from_curve
#print axioms cxt0_wedge_expand_swapped

end
end DT
