import WideExpand
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open scoped RealInnerProductSpace
open Set

namespace DT
noncomputable section

/-! ## 1. General C¹ curve average-tangent bounds -/

/-- If `γ : ℝ → P` has derivative `τ` on `[0, s]` (`s > 0`) and `‖τ t - v₀‖ ≤ δ`
    throughout `[0, s]`, then the normalized chord `s⁻¹ • (γ s - γ 0)` lies within `δ` of `v₀`. -/
theorem avg_tangent_dist_le {γ τ : ℝ → P} {v₀ : P} {s δ : ℝ}
    (hs : 0 < s)
    (hderiv : ∀ t ∈ Icc 0 s, HasDerivAt γ (τ t) t)
    (hbound : ∀ t ∈ Icc 0 s, ‖τ t - v₀‖ ≤ δ) :
    ‖s⁻¹ • (γ s - γ 0) - v₀‖ ≤ δ := by
  let g : ℝ → P := fun t => γ t - γ 0 - t • v₀
  have hg : ∀ t ∈ Icc 0 s, HasDerivWithinAt g (τ t - v₀) (Icc 0 s) t := by
    intro t ht
    have h1 : HasDerivAt (fun x => γ x - γ 0) (τ t) t := (hderiv t ht).sub_const (γ 0)
    have h2 : HasDerivAt (fun x : ℝ => x • v₀) v₀ t := by
      simpa using (hasDerivAt_id t).smul_const v₀
    exact (h1.sub h2).hasDerivWithinAt
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hg hbound (convex_Icc 0 s) (left_mem_Icc.mpr hs.le) (right_mem_Icc.mpr hs.le)
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, sub_zero, Real.norm_of_nonneg hs.le] at hmvt
  have hrewrite : s⁻¹ • (γ s - γ 0) - v₀ = s⁻¹ • g s := by
    simp only [g, smul_sub, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  rw [hrewrite, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
  have hmul := mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr hs.le)
  have hcancel : s⁻¹ * (δ * s) = δ := by field_simp [hs.ne']
  linarith

/-- Sharp curvature-to-average-tangent bound (with factor `1/2`):
    If `γ` has derivative `τ` and `τ` has derivative `τ'` with `‖τ' t‖ ≤ κ` on `[0, s]`,
    then `‖s⁻¹ • (γ s - γ 0) - τ 0‖ ≤ (κ * s) / 2`.
    Directly derives the `κ * s ≤ 0.001 → ‖U - u₀‖ ≤ 0.0005` hypothesis of `WedgeExpand`. -/
theorem avg_tangent_dist_le_half_curv {γ τ τ' : ℝ → P} {s κ : ℝ}
    (hs : 0 < s) (hκ : 0 ≤ κ)
    (hγ : ∀ t ∈ Icc 0 s, HasDerivAt γ (τ t) t)
    (hτ : ∀ t ∈ Icc 0 s, HasDerivAt τ (τ' t) t)
    (hcurv : ∀ t ∈ Icc 0 s, ‖τ' t‖ ≤ κ) :
    ‖s⁻¹ • (γ s - γ 0) - τ 0‖ ≤ (κ * s) / 2 := by
  have hτ_diff : ∀ t ∈ Icc 0 s, ‖τ t - τ 0‖ ≤ κ * t := by
    intro t ht
    have hτw : ∀ x ∈ Icc 0 t, HasDerivWithinAt τ (τ' x) (Icc 0 t) x :=
      fun x hx => (hτ x ⟨hx.1, hx.2.trans ht.2⟩).hasDerivWithinAt
    have hcb : ∀ x ∈ Icc 0 t, ‖τ' x‖ ≤ κ :=
      fun x hx => hcurv x ⟨hx.1, hx.2.trans ht.2⟩
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hτw hcb (convex_Icc 0 t) (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
    simpa [sub_zero, Real.norm_of_nonneg ht.1] using hm
  set v : P := γ s - γ 0 - s • τ 0
  have hv_bound : ‖v‖ ≤ (κ / 2) * s ^ 2 := by
    by_cases hv0 : v = 0
    · rw [hv0, norm_zero]; positivity
    · set u : P := (‖v‖)⁻¹ • v
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
      let φ : ℝ → ℝ := fun t => ⟪γ t - γ 0 - t • τ 0, u⟫ - (κ / 2) * t ^ 2
      have hφ_deriv : ∀ t ∈ Icc 0 s,
          HasDerivAt φ (⟪τ t - τ 0, u⟫ - κ * t) t := by
        intro t ht
        have h1 : HasDerivAt (fun x => γ x - γ 0 - x • τ 0) (τ t - τ 0) t := by
          have ha : HasDerivAt (fun x => γ x - γ 0) (τ t) t := (hγ t ht).sub_const (γ 0)
          have hb : HasDerivAt (fun x : ℝ => x • τ 0) (τ 0) t := by
            simpa using (hasDerivAt_id t).smul_const (τ 0)
          exact ha.sub hb
        have h2 : HasDerivAt (fun x => ⟪γ x - γ 0 - x • τ 0, u⟫) (⟪τ t - τ 0, u⟫) t := by
          simpa using h1.inner ℝ (hasDerivAt_const t u)
        have h3 : HasDerivAt (fun x : ℝ => (κ / 2) * x ^ 2) (κ * t) t := by
          have hp := (hasDerivAt_pow 2 t).const_mul (κ / 2)
          convert hp using 1; ring
        exact h2.sub h3
      have hφ_cont : ContinuousOn φ (Icc 0 s) :=
        fun t ht => (hφ_deriv t ht).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ
        (fun t => ⟪τ t - τ 0, u⟫ - κ * t) hs hφ_cont
        (fun t ht => hφ_deriv t (Ioo_subset_Icc_self ht))
      have hφ_nonpos : ⟪τ c - τ 0, u⟫ - κ * c ≤ 0 := by
        have hcs : ⟪τ c - τ 0, u⟫ ≤ ‖τ c - τ 0‖ * ‖u‖ := real_inner_le_norm _ _
        rw [hu_norm, mul_one] at hcs
        linarith [hτ_diff c (Ioo_subset_Icc_self hc)]
      have hφ0 : φ 0 = 0 := by simp [φ]
      rw [hφ0, sub_zero, sub_zero] at hslope
      have hφs : φ s ≤ 0 := by
        have := mul_nonpos_of_nonpos_of_nonneg (hslope ▸ hφ_nonpos) hs.le
        rwa [div_mul_cancel₀ _ hs.ne'] at this
      have hinner_v : ⟪v, u⟫ = ‖v‖ := by
        simp only [u, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [norm_ne_zero_iff.mpr hv0]
      have hφs_eq : φ s = ‖v‖ - (κ / 2) * s ^ 2 := by simp only [φ, v, hinner_v]
      linarith
  have hrewrite : s⁻¹ • (γ s - γ 0) - τ 0 = s⁻¹ • v := by
    simp only [v, smul_sub, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  rw [hrewrite, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
  have hmul := mul_le_mul_of_nonneg_left hv_bound (inv_nonneg.mpr hs.le)
  have hcancel : s⁻¹ * ((κ / 2) * s ^ 2) = (κ * s) / 2 := by field_simp [hs.ne']
  linarith

/-- Lower bound on `‖U‖^2` from `‖U - u₀‖ ≤ δ` and `‖u₀‖ = 1`. -/
theorem norm_sq_ge_of_dist_le {U u₀ : P} {δ : ℝ}
    (hu₀ : ‖u₀‖ = 1) (hδ : ‖U - u₀‖ ≤ δ) :
    1 - 2 * δ ≤ ‖U‖ ^ 2 := by
  have htri : 1 - δ ≤ ‖U‖ := by
    have h1 := norm_sub_norm_le u₀ U
    rw [norm_sub_rev, hu₀] at h1
    linarith
  by_cases h : 1 - δ ≤ 0
  · nlinarith [sq_nonneg ‖U‖]
  · nlinarith [sq_nonneg (‖U‖ - (1 - δ)), sq_nonneg δ]

/-! ## 2. Average-tangent determinant & coordinate-box bounds (justifying cone.py hull(0, b)) -/

/-- Helper: coordinate projection preserves `HasDerivAt`. -/
private theorem hasDerivAt_coord {γ τ : ℝ → P} {t : ℝ} (k : Fin 2)
    (hγ : HasDerivAt γ (τ t) t) :
    HasDerivAt (fun x => γ x k) (τ t k) t := by
  simpa [Function.comp_def] using
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t hγ

/-- Helper: `t ↦ det2 (γ t) w` has derivative `det2 (τ t) w`. -/
private theorem hasDerivAt_det2_left {γ τ : ℝ → P} {w : P} {t : ℝ}
    (hγ : HasDerivAt γ (τ t) t) :
    HasDerivAt (fun x => det2 (γ x) w) (det2 (τ t) w) t := by
  have h0 : HasDerivAt (fun x => γ x 0 * w 1) (τ t 0 * w 1) t :=
    (hasDerivAt_coord 0 hγ).mul_const (w 1)
  have h1 : HasDerivAt (fun x => γ x 1 * w 0) (τ t 1 * w 0) t :=
    (hasDerivAt_coord 1 hγ).mul_const (w 0)
  exact h0.sub h1

/-- Exact 1D MVT for `det2`: there exists `c ∈ (0, s)` with
    `det2 (s⁻¹ • (γ s - γ 0)) w = det2 (τ c) w`.
    Directly justifies `cone.py`'s `hull(0, b)` average-tangent check! -/
theorem avg_tangent_det2_left_exists {γ τ : ℝ → P} {w : P} {s : ℝ}
    (hs : 0 < s)
    (hγ : ∀ t ∈ Icc 0 s, HasDerivAt γ (τ t) t) :
    ∃ c ∈ Ioo 0 s, det2 (s⁻¹ • (γ s - γ 0)) w = det2 (τ c) w := by
  let φ : ℝ → ℝ := fun t => det2 (γ t) w
  have hφ : ∀ t ∈ Icc 0 s, HasDerivAt φ (det2 (τ t) w) t :=
    fun t ht => hasDerivAt_det2_left (hγ t ht)
  have hcont : ContinuousOn φ (Icc 0 s) :=
    fun t ht => (hφ t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun t => det2 (τ t) w) hs hcont
    (fun t ht => hφ t (Ioo_subset_Icc_self ht))
  refine ⟨c, hc, ?_⟩
  have hdet_eq : det2 (s⁻¹ • (γ s - γ 0)) w = (φ s - φ 0) / (s - 0) := by
    simp only [φ, det2, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, sub_zero]
    field_simp [hs.ne']; ring
  rw [hdet_eq, ← hslope]

/-- Two-sided closed interval bound for `det2 (s⁻¹ • (γ s - γ 0)) w`. -/
theorem avg_tangent_det2_left_bounds {γ τ : ℝ → P} {w : P} {s a b : ℝ}
    (hs : 0 < s)
    (hγ : ∀ t ∈ Icc 0 s, HasDerivAt γ (τ t) t)
    (hlo : ∀ t ∈ Icc 0 s, a ≤ det2 (τ t) w)
    (hhi : ∀ t ∈ Icc 0 s, det2 (τ t) w ≤ b) :
    a ≤ det2 (s⁻¹ • (γ s - γ 0)) w ∧ det2 (s⁻¹ • (γ s - γ 0)) w ≤ b := by
  obtain ⟨c, hc, heq⟩ := avg_tangent_det2_left_exists (w := w) hs hγ
  rw [heq]
  exact ⟨hlo c (Ioo_subset_Icc_self hc), hhi c (Ioo_subset_Icc_self hc)⟩

/-- Symmetric right-argument version: if `a ≤ det2 w (τ t) ≤ b` on `[0, s]`,
    then `a ≤ det2 w (s⁻¹ • (γ s - γ 0)) ≤ b`. -/
theorem avg_tangent_det2_right_bounds {γ τ : ℝ → P} {w : P} {s a b : ℝ}
    (hs : 0 < s)
    (hγ : ∀ t ∈ Icc 0 s, HasDerivAt γ (τ t) t)
    (hlo : ∀ t ∈ Icc 0 s, a ≤ det2 w (τ t))
    (hhi : ∀ t ∈ Icc 0 s, det2 w (τ t) ≤ b) :
    a ≤ det2 w (s⁻¹ • (γ s - γ 0)) ∧ det2 w (s⁻¹ • (γ s - γ 0)) ≤ b := by
  obtain ⟨c, hc, heq⟩ := avg_tangent_det2_left_exists (w := w) hs hγ
  have hanti : ∀ x : P, det2 w x = -det2 x w := fun x => by unfold det2; ring
  rw [hanti, heq, ← hanti]
  exact ⟨hlo c (Ioo_subset_Icc_self hc), hhi c (Ioo_subset_Icc_self hc)⟩

/-- Coordinate-box enclosure: if `τ t` lies in the axis-aligned Arb box
    `[x_lo, x_hi] × [y_lo, y_hi]` for all `t ∈ [0, s]` (`s > 0`),
    then the normalized chord `U = s⁻¹ • (γ s - γ 0)` ALSO lies in `[x_lo, x_hi] × [y_lo, y_hi]`. -/
theorem avg_tangent_coord_box {γ τ : ℝ → P} {s x_lo x_hi y_lo y_hi : ℝ}
    (hs : 0 < s)
    (hγ : ∀ t ∈ Icc 0 s, HasDerivAt γ (τ t) t)
    (hx : ∀ t ∈ Icc 0 s, x_lo ≤ τ t 0 ∧ τ t 0 ≤ x_hi)
    (hy : ∀ t ∈ Icc 0 s, y_lo ≤ τ t 1 ∧ τ t 1 ≤ y_hi) :
    (x_lo ≤ (s⁻¹ • (γ s - γ 0)) 0 ∧ (s⁻¹ • (γ s - γ 0)) 0 ≤ x_hi) ∧
    (y_lo ≤ (s⁻¹ • (γ s - γ 0)) 1 ∧ (s⁻¹ • (γ s - γ 0)) 1 ≤ y_hi) := by
  have hcoord : ∀ (k : Fin 2) (lo hi : ℝ),
      (∀ t ∈ Icc 0 s, lo ≤ τ t k ∧ τ t k ≤ hi) →
      lo ≤ (s⁻¹ • (γ s - γ 0)) k ∧ (s⁻¹ • (γ s - γ 0)) k ≤ hi := by
    intro k lo hi hk
    have hd : ∀ t ∈ Icc 0 s, HasDerivAt (fun x => γ x k) (τ t k) t :=
      fun t ht => hasDerivAt_coord k (hγ t ht)
    have hc : ContinuousOn (fun x => γ x k) (Icc 0 s) :=
      fun t ht => (hd t ht).continuousAt.continuousWithinAt
    obtain ⟨c, hcmem, hslope⟩ := exists_hasDerivAt_eq_slope (fun x => γ x k) (fun t => τ t k)
      hs hc (fun t ht => hd t (Ioo_subset_Icc_self ht))
    have heq : (s⁻¹ • (γ s - γ 0)) k = (γ s k - γ 0 k) / (s - 0) := by
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, sub_zero]
      ring
    rw [heq, ← hslope]
    exact hk c (Ioo_subset_Icc_self hcmem)
  exact ⟨hcoord 0 x_lo x_hi hx, hcoord 1 y_lo y_hi hy⟩

/-! ## 3. Concrete circular arc chord-midpoint identity & sinc bounds (justifying cone.py V) -/

/-- Arclength-parameterized circular arc of radius `r > 0` starting at angle `θ₀`. -/
def circleArc (c : P) (r θ₀ s : ℝ) : P :=
  c + r • !₂[Real.cos (θ₀ + s / r), Real.sin (θ₀ + s / r)]

/-- Unit midpoint tangent vector `i * rot(θ₀ + x)` at midpoint angle `θ₀ + x`. -/
def unitTan (θ : ℝ) : P :=
  !₂[-Real.sin θ, Real.cos θ]

theorem norm_unitTan (θ : ℝ) : ‖unitTan θ‖ = 1 := by
  have hsq : ‖unitTan θ‖ ^ 2 = 1 := by
    rw [norm2]
    simp only [unitTan, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h := Real.sin_sq_add_cos_sq θ
    nlinarith
  nlinarith [norm_nonneg (unitTan θ)]

/-- Exact circular-arc normalized chord identity:
    `s⁻¹ • (circleArc c r θ₀ s - circleArc c r θ₀ 0) = (sin x / x) • unitTan (θ₀ + x)`,
    where `x = s / (2 * r)`. Directly formalizes `cone.py`'s formula for `V`! -/
theorem circle_chord_eq_sinc_mid_tangent (c : P) {r θ₀ s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) :
    s⁻¹ • (circleArc c r θ₀ s - circleArc c r θ₀ 0) =
      (Real.sin (s / (2 * r)) / (s / (2 * r))) • unitTan (θ₀ + s / (2 * r)) := by
  set x : ℝ := s / (2 * r)
  have hθs : θ₀ + s / r = (θ₀ + x) + x := by simp only [x]; field_simp [hr]; ring
  have hθ0 : θ₀ + 0 / r = (θ₀ + x) - x := by simp only [x]; ring
  ext k
  fin_cases k
  · simp only [circleArc, unitTan, PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply,
      smul_eq_mul, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [hθs, hθ0, Real.cos_add, Real.cos_sub]
    have hcoeff : s⁻¹ * r * (-2 * Real.sin (θ₀ + x) * Real.sin x) =
        (Real.sin x / x) * (-Real.sin (θ₀ + x)) := by
      simp only [x]; field_simp [hr, hs]
    linarith
  · simp only [circleArc, unitTan, PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply,
      smul_eq_mul, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hθs, hθ0, Real.sin_add, Real.sin_sub]
    have hcoeff : s⁻¹ * r * (2 * Real.cos (θ₀ + x) * Real.sin x) =
        (Real.sin x / x) * Real.cos (θ₀ + x) := by
      simp only [x]; field_simp [hr, hs]
    linarith

/-- Elementary Taylor-calculus proof of `1 - x^2 / 6 ≤ sin x / x ≤ 1` for all `x > 0`.
    Directly justifies `cone.py`'s `1 - x^2 / 6 ≤ sinc x ≤ 1` from Mathlib calculus alone! -/
theorem sin_div_bounds {x : ℝ} (hx : 0 < x) :
    1 - x ^ 2 / 6 ≤ Real.sin x / x ∧ Real.sin x / x ≤ 1 := by
  constructor
  · have hg_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.cos t - 1 + t ^ 2 / 2 := by
      intro t ht
      let g : ℝ → ℝ := fun u => Real.cos u - 1 + u ^ 2 / 2
      have hg_deriv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt g (u - Real.sin u) u := by
        intro u _
        have h1 := (Real.hasDerivAt_cos u).sub_const 1
        have h2 : HasDerivAt (fun z : ℝ => z ^ 2 / 2) u u := by
          convert (hasDerivAt_pow 2 u).div_const 2 using 1; ring
        convert h1.add h2 using 1; ring
      have hg_mono : MonotoneOn g (Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact fun u hu => (hg_deriv u hu).continuousAt.continuousWithinAt
        · exact fun u hu => (hg_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
        · intro u hu
          have hu0 : 0 ≤ u := interior_subset hu
          rw [(hg_deriv u hu0).deriv]
          linarith [Real.sin_le hu0]
      have h0 : g 0 ≤ g t := hg_mono (Set.mem_Ici.mpr le_rfl) ht ht
      simpa [g] using h0
    let f : ℝ → ℝ := fun u => Real.sin u - u + u ^ 3 / 6
    have hf_deriv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt f (Real.cos u - 1 + u ^ 2 / 2) u := by
      intro u _
      have h1 := (Real.hasDerivAt_sin u).sub (hasDerivAt_id u)
      have h2 : HasDerivAt (fun z : ℝ => z ^ 3 / 6) (u ^ 2 / 2) u := by
        convert (hasDerivAt_pow 3 u).div_const 6 using 1; ring
      exact h1.add h2
    have hf_mono : MonotoneOn f (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun u hu => (hf_deriv u hu).continuousAt.continuousWithinAt
      · exact fun u hu => (hf_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu0 : 0 ≤ u := interior_subset hu
        rw [(hf_deriv u hu0).deriv]
        exact hg_nonneg u hu0
    have hfx : f 0 ≤ f x := hf_mono (Set.mem_Ici.mpr le_rfl) hx.le hx.le
    simp only [f, Real.sin_zero, sub_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, add_zero] at hfx
    rw [le_div_iff₀ hx]
    nlinarith
  · rw [div_le_one hx]
    exact Real.sin_le hx.le

/-- Corollary: for `0 < x ≤ 0.07`, `0.999 ≤ sin x / x ≤ 1`. -/
theorem sinc_ge_999 {x : ℝ} (hx : 0 < x) (hx_hi : x ≤ 0.07) :
    0.999 ≤ Real.sin x / x ∧ Real.sin x / x ≤ 1 := by
  obtain ⟨hlo, hhi⟩ := sin_div_bounds hx
  exact ⟨by nlinarith, hhi⟩

/-! ## 4. End-to-end bridges from concrete curves into WedgeExpand & WideExpand -/

/-- Direct bridge from two concrete C² unit-speed curves (with curvature bounds `κ₁*s ≤ 0.001`,
    `κ₂*t ≤ 0.001`) meeting at `o ∈ K` into `WedgeExpand.wedge_expand`, yielding `Four K (γ₁ s) (γ₂ t)`. -/
theorem wedge_expand_of_curves {K : Set P} {γ₁ τ₁ τ₁' γ₂ τ₂ τ₂' : ℝ → P} {o v : P}
    {s t κ₁ κ₂ w0_rad : ℝ}
    (ho : o ∈ K)
    (hγ₁0 : γ₁ 0 = o) (hγ₂0 : γ₂ 0 = o)
    (hray : ∀ i : ℕ, o + (w0_rad * (1 / 1.18 : ℝ) ^ i) • v ∈ K)
    (hs : 0 < s) (ht : 0 < t)
    (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂)
    (hkl₁ : κ₁ * s ≤ 0.001) (hkl₂ : κ₂ * t ≤ 0.001)
    (hγ₁ : ∀ x ∈ Icc 0 s, HasDerivAt γ₁ (τ₁ x) x)
    (hτ₁ : ∀ x ∈ Icc 0 s, HasDerivAt τ₁ (τ₁' x) x)
    (hc₁ : ∀ x ∈ Icc 0 s, ‖τ₁' x‖ ≤ κ₁)
    (hγ₂ : ∀ x ∈ Icc 0 t, HasDerivAt γ₂ (τ₂ x) x)
    (hτ₂ : ∀ x ∈ Icc 0 t, HasDerivAt τ₂ (τ₂' x) x)
    (hc₂ : ∀ x ∈ Icc 0 t, ‖τ₂' x‖ ≤ κ₂)
    (hfirst : 0.55 * max s t ≤ w0_rad)
    (hu0 : ‖τ₁ 0‖ = 1) (hw0 : ‖τ₂ 0‖ = 1) (hv : ‖v‖ = 1)
    (hdet_lo : 0.002 < det2 (τ₁ 0) (τ₂ 0)) (hdet_hi : det2 (τ₁ 0) (τ₂ 0) < 0.748)
    (huv : 0.782 < det2 (τ₁ 0) v) (hvw : 0.782 < det2 v (τ₂ 0)) :
    Four K (γ₁ s) (γ₂ t) := by
  set U : P := s⁻¹ • (γ₁ s - o)
  set W : P := t⁻¹ • (γ₂ t - o)
  have hU_dist : ‖U - τ₁ 0‖ ≤ 0.0005 := by
    have h1 := avg_tangent_dist_le_half_curv hs hκ₁ hγ₁ hτ₁ hc₁
    rw [hγ₁0] at h1
    linarith
  have hW_dist : ‖W - τ₂ 0‖ ≤ 0.0005 := by
    have h2 := avg_tangent_dist_le_half_curv ht hκ₂ hγ₂ hτ₂ hc₂
    rw [hγ₂0] at h2
    linarith
  have hU_sq : 0.999 ≤ ‖U‖ ^ 2 := by
    have := norm_sq_ge_of_dist_le hu0 hU_dist; linarith
  have hW_sq : 0.999 ≤ ‖W‖ ^ 2 := by
    have := norm_sq_ge_of_dist_le hw0 hW_dist; linarith
  have hp_eq : o + s • U = γ₁ s := by
    simp only [U, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, add_sub_cancel]
  have hq_eq : o + t • W = γ₂ t := by
    simp only [W, smul_smul, mul_inv_cancel₀ ht.ne', one_smul, add_sub_cancel]
  rw [← hp_eq, ← hq_eq]
  exact wedge_expand ho hray hs ht hfirst hu0 hw0 hv hU_dist hW_dist hU_sq hW_sq
    hdet_lo hdet_hi huv hvw

/-- Direct bridge from a C¹ curve `γ` (using average-tangent determinant bounds on `[0, s]`)
    and a circular arc `circleArc c r θ₀` (using exact sinc midpoint formula on `[0, t]`)
    into `WideExpand.wide_expand`, yielding `Four K (γ s) (circleArc c r θ₀ t)`. -/
theorem wide_expand_of_avg_tangent_and_circle {K : Set P} {γ τ : ℝ → P} {c o e : P}
    {r θ₀ s t w0_rad : ℝ}
    (ho : o ∈ K)
    (hγ0 : γ 0 = o) (hcirc0 : circleArc c r θ₀ 0 = o)
    (hray : ∀ i : ℕ, o + (w0_rad * (1 / 1.18 : ℝ) ^ i) • e ∈ K)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hx_hi : t / (2 * r) ≤ 0.07)
    (hfirst : 0.22 * max s t ≤ w0_rad)
    (he : ‖e‖ = 1)
    (hγ : ∀ u ∈ Icc 0 s, HasDerivAt γ (τ u) u)
    (hdet_pos : ∀ u ∈ Icc 0 s, 0 < det2 (τ u) (unitTan (θ₀ + t / (2 * r))))
    (hdet_hi : ∀ u ∈ Icc 0 s, det2 (τ u) (unitTan (θ₀ + t / (2 * r))) ≤ 0.2)
    (hUe : ∀ u ∈ Icc 0 s, 0.9 ≤ det2 (τ u) e)
    (heV : 0.9 / 0.999 ≤ det2 e (unitTan (θ₀ + t / (2 * r))))
    (hU2 : 0.9 ≤ ‖s⁻¹ • (γ s - o)‖ ^ 2) :
    Four K (γ s) (circleArc c r θ₀ t) := by
  set x : ℝ := t / (2 * r)
  have hx_pos : 0 < x := by positivity
  obtain ⟨hsinc_lo, hsinc_hi⟩ := sinc_ge_999 hx_pos hx_hi
  set U : P := s⁻¹ • (γ s - o)
  set V : P := t⁻¹ • (circleArc c r θ₀ t - o)
  set v_mid : P := unitTan (θ₀ + x)
  have hV_eq : V = (Real.sin x / x) • v_mid := by
    have hc := circle_chord_eq_sinc_mid_tangent c (r := r) (θ₀ := θ₀) (s := t) hr.ne' ht.ne'
    simpa only [V, v_mid, x, hcirc0] using hc
  have hU_eq : s⁻¹ • (γ s - γ 0) = U := by rw [hγ0]
  have hdet_Ue : 0.9 ≤ det2 U e := by
    obtain ⟨u_c, hu_c, heq⟩ := avg_tangent_det2_left_exists (w := e) hs hγ
    rw [← hU_eq, heq]
    exact hUe u_c (Ioo_subset_Icc_self hu_c)
  have hdet_UV_mid : 0 < det2 U v_mid ∧ det2 U v_mid ≤ 0.2 := by
    obtain ⟨u_c, hu_c, heq⟩ := avg_tangent_det2_left_exists (w := v_mid) hs hγ
    rw [← hU_eq, heq]
    exact ⟨hdet_pos u_c (Ioo_subset_Icc_self hu_c), hdet_hi u_c (Ioo_subset_Icc_self hu_c)⟩
  have hdet_scale : ∀ (a : P) (c_s : ℝ) (b : P), det2 a (c_s • b) = c_s * det2 a b := by
    intro a c_s b; unfold det2; simp only [PiLp.smul_apply, smul_eq_mul]; ring
  have hUV_pos : 0 < det2 U V := by
    rw [hV_eq, hdet_scale]; exact mul_pos (by linarith) hdet_UV_mid.1
  have hUV_hi : det2 U V ≤ 0.2 := by
    rw [hV_eq, hdet_scale]; nlinarith [hdet_UV_mid.1, hdet_UV_mid.2]
  have heV' : 0.9 ≤ det2 e V := by
    rw [hV_eq, hdet_scale]; nlinarith
  have hV2 : 0.9 ≤ ‖V‖ ^ 2 := by
    rw [hV_eq, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ Real.sin x / x),
      norm_unitTan, mul_one]
    nlinarith
  have hp_eq : o + s • U = γ s := by
    simp only [U, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, add_sub_cancel]
  have hq_eq : o + t • V = circleArc c r θ₀ t := by
    simp only [V, smul_smul, mul_inv_cancel₀ ht.ne', one_smul, add_sub_cancel]
  rw [← hp_eq, ← hq_eq]
  exact wide_expand ho hray hs ht hfirst he hUV_pos hUV_hi hdet_Ue heV' hU2 hV2

#print axioms avg_tangent_dist_le
#print axioms avg_tangent_dist_le_half_curv
#print axioms avg_tangent_det2_left_exists
#print axioms avg_tangent_det2_left_bounds
#print axioms avg_tangent_coord_box
#print axioms circle_chord_eq_sinc_mid_tangent
#print axioms sin_div_bounds
#print axioms wedge_expand_of_curves
#print axioms wide_expand_of_avg_tangent_and_circle

end
end DT
