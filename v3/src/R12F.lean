import Verify
import Guards
import GateGlue
import CoverageLedger
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set Real Filter Topology
open scoped RealInnerProductSpace

namespace DT
namespace NonLocalRayCert
noncomputable section

/-!
# Lean12F: Reusable Kernel Theorems for Block `01` Non-Local Curve × Ray Exclusion

Strictly kernel-verified Lean 4 theorems (NO `sorry`, NO `admit`, NO custom axioms,
NO `native_decide`), bridging our external Arb certificates (`lean12f_cert.json`)
directly into `DT.Passed` (`Verify.lean`):

1. **Translated `Four` criteria** (`four_of_translated_pos`, `four_of_translated_neg`)
   and exact determinant invariance `turn_eq_det_sub_end` justifying Arb interval intersection.
2. **Analytic Circle-Exterior `Four` theorems** (`inc_on_circle_pair`, `four_of_circle_exterior`,
   `four_of_circle_exterior_rev`, `ray_outside_circle_pos`, `curve_outside_circle_right`,
   `curve_outside_circle_left`, `passed_circle_ray_tail`) closing `r ∈ (0, r_46]` analytically
   while isolating `r = 0` to same-circle `tag`.
3. **Generalized Gate-Equality Curve-Ray inequality** (`gate_curve_ray_abs`,
   `chord_inner_le_of_deriv`, `gate_ray_s0_abs`) extending `Guards.gate_abs` to curved arcs
   touching an exact gate endpoint (`380, 395, 487, 502` and closed gate ends of `352, 381, 488, 504`).
4. **Osculating-Circle / Strip-Sweep `Bracket` theorems** (`bracket_of_tangent_circle_ext`,
   `strip_circle_ext_of_second_deriv_right`, `strip_circle_ext_of_second_deriv_left`)
   closing `324, 326` (circle `a0` inner bracket) and `381, 488` (strip 2 tail sweep bracket).
5. **Exhaustive Ray Split (`0..45` + tail `[0, r_46]` incl. base) and Finite Partition Cover**
   (`ray_point_in_tail`, `passed_ray_full_of_split46`, `mem_of_chain_cover`,
   `passed_of_chain_cover`).
-/

/-! ## Section 1: Translated `Four` Criteria and Determinant Invariance -/

/-- Algebraically `turn p q a = (q-p) × (a-p) = (q-p) × (a-q)`, justifying intersecting
    both Arb enclosures without losing soundness. -/
theorem turn_eq_det_from_q (p q a : P) :
    turn p q a = (q 0 - p 0) * (a 1 - q 1) - (q 1 - p 1) * (a 0 - q 0) := by
  unfold turn
  ring

/-- Translated `inc` formula in terms of `⟪b - p, b - q⟫` and `⟪a - p, a - q⟫`
    matching the exact Arb predicate `X * dot(b-p, b-q) < Y * dot(a-p, a-q)`. -/
theorem inc_eq_translated_dot (p q a b : P) :
    inc p q a b =
      turn p q a * ⟪b - p, b - q⟫ - turn p q b * ⟪a - p, a - q⟫ := by
  simp only [inc, turn, dot2, norm2, PiLp.sub_apply]
  ring

/-- Direct `Four K p q` from translated dot-product inequality (positive orientation). -/
theorem four_of_translated_pos {K : Set P} {p q a b : P}
    (ha : a ∈ K) (hb : b ∈ K)
    (hX : 0 < turn p q a) (hY : turn p q b < 0)
    (hinc : turn p q a * ⟪b - p, b - q⟫ < turn p q b * ⟪a - p, a - q⟫) :
    Four K p q := by
  refine ⟨a, ha, b, hb, hX, hY, ?_⟩
  rw [inc_eq_translated_dot]
  linarith

/-- Direct `Four K p q` from translated dot-product inequality (swapped orientation `a ↔ b`). -/
theorem four_of_translated_neg {K : Set P} {p q a b : P}
    (ha : a ∈ K) (hb : b ∈ K)
    (hX : turn p q a < 0) (hY : 0 < turn p q b)
    (hinc : turn p q b * ⟪a - p, a - q⟫ < turn p q a * ⟪b - p, b - q⟫) :
    Four K p q :=
  four_of_translated_pos hb ha hY hX hinc

/-- `Four K p q` immediately discharges `Passed K tag h p q`. -/
theorem passed_of_four {K : Set P} {tag : P → P → Prop} {h : P → ℝ} {p q : P}
    (hf : Four K p q) : Passed K tag h p q :=
  Or.inr (Or.inr (Or.inl hf))

/-! ## Section 2: Analytic Circle-Exterior `Four` Theorems -/

/-- Exact circle-power identity for `inc p q a b` when witnesses `a, b` lie on circle `(O, R)`:
    `inc p q a b = turn p a b * (‖q - O‖² - R²) - turn q a b * (‖p - O‖² - R²)`. -/
theorem inc_on_circle_pair {O p q a b : P} {R : ℝ}
    (ha : ‖a - O‖ ^ 2 = R ^ 2) (hb : ‖b - O‖ ^ 2 = R ^ 2) :
    inc p q a b =
      turn p a b * (‖q - O‖ ^ 2 - R ^ 2) - turn q a b * (‖p - O‖ ^ 2 - R ^ 2) := by
  have h1 : ‖a - O‖ ^ 2 - R ^ 2 = 0 := by linarith
  have h2 : ‖b - O‖ ^ 2 - R ^ 2 = 0 := by linarith
  have hid :
      inc p q a b -
        (turn p a b * (‖q - O‖ ^ 2 - R ^ 2) - turn q a b * (‖p - O‖ ^ 2 - R ^ 2)) =
      turn p q a * (‖b - O‖ ^ 2 - R ^ 2) - turn p q b * (‖a - O‖ ^ 2 - R ^ 2) := by
    simp only [inc, turn, norm2, PiLp.sub_apply]
    ring
  rw [h1, h2] at hid
  linarith

/-- Analytic Circle-Exterior `Four` (orientation 1): if `a, b ∈ K` lie on circle `(O, R)`,
    `p, q` both lie on or outside `(O, R)` with at least one strictly outside, and
    `turn p q a > 0`, `turn p q b < 0`, `turn p a b < 0`, `turn q a b > 0`,
    then `Four K p q` holds unconditionally (no lower bound on distance outside the circle!). -/
theorem four_of_circle_exterior {K : Set P} {O p q a b : P} {R : ℝ}
    (haK : a ∈ K) (hbK : b ∈ K)
    (haC : ‖a - O‖ ^ 2 = R ^ 2) (hbC : ‖b - O‖ ^ 2 = R ^ 2)
    (htpqa : 0 < turn p q a) (htpqb : turn p q b < 0)
    (htpab : turn p a b < 0) (htqab : 0 < turn q a b)
    (hp_ge : R ^ 2 ≤ ‖p - O‖ ^ 2) (hq_ge : R ^ 2 ≤ ‖q - O‖ ^ 2)
    (hstrict : R ^ 2 < ‖p - O‖ ^ 2 ∨ R ^ 2 < ‖q - O‖ ^ 2) :
    Four K p q := by
  refine ⟨a, haK, b, hbK, htpqa, htpqb, ?_⟩
  rw [inc_on_circle_pair haC hbC]
  rcases hstrict with hp_gt | hq_gt
  · have h1 : turn p a b * (‖q - O‖ ^ 2 - R ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg htpab.le (sub_nonneg.mpr hq_ge)
    have h2 : 0 < turn q a b * (‖p - O‖ ^ 2 - R ^ 2) :=
      mul_pos htqab (sub_pos.mpr hp_gt)
    linarith
  · have h1 : turn p a b * (‖q - O‖ ^ 2 - R ^ 2) < 0 :=
      mul_neg_of_neg_of_pos htpab (sub_pos.mpr hq_gt)
    have h2 : 0 ≤ turn q a b * (‖p - O‖ ^ 2 - R ^ 2) :=
      mul_nonneg htqab.le (sub_nonneg.mpr hp_ge)
    linarith

/-- Swapped orientation (`a ↔ b`) version of `four_of_circle_exterior`. -/
theorem four_of_circle_exterior_rev {K : Set P} {O p q a b : P} {R : ℝ}
    (haK : a ∈ K) (hbK : b ∈ K)
    (haC : ‖a - O‖ ^ 2 = R ^ 2) (hbC : ‖b - O‖ ^ 2 = R ^ 2)
    (htpqa : turn p q a < 0) (htpqb : 0 < turn p q b)
    (htpab : 0 < turn p a b) (htqab : turn q a b < 0)
    (hp_ge : R ^ 2 ≤ ‖p - O‖ ^ 2) (hq_ge : R ^ 2 ≤ ‖q - O‖ ^ 2)
    (hstrict : R ^ 2 < ‖p - O‖ ^ 2 ∨ R ^ 2 < ‖q - O‖ ^ 2) :
    Four K p q := by
  have flip_p : turn p b a = -turn p a b := by unfold turn; ring
  have flip_q : turn q b a = -turn q a b := by unfold turn; ring
  exact four_of_circle_exterior hbK haK hbC haC htpqb htpqa
    (by linarith) (by linarith) hp_ge hq_ge hstrict

/-- Any ray starting on circle `(O, R)` in an outward direction `⟪u, q0 - O⟫ ≥ 0` with `u ≠ 0`
    lies strictly outside the circle for EVERY positive radius `r > 0`. -/
theorem ray_outside_circle_pos {O q0 u : P} {R r : ℝ}
    (hq0 : ‖q0 - O‖ ^ 2 = R ^ 2)
    (hout : 0 ≤ ⟪u, q0 - O⟫)
    (hu : u ≠ 0)
    (hr : 0 < r) :
    R ^ 2 < ‖(q0 + r • u) - O‖ ^ 2 := by
  have hsub : (q0 + r • u) - O = (q0 - O) + r • u := by module
  rw [hsub, norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow,
    real_inner_smul_right, real_inner_comm u (q0 - O), hq0]
  have h1 : 0 ≤ 2 * (r * ⟪u, q0 - O⟫) := by positivity
  have h2 : 0 < r ^ 2 * ‖u‖ ^ 2 := mul_pos (pow_pos hr 2) (pow_pos (norm_pos_iff.mpr hu) 2)
  linarith

/-- If a curve `γ` starts on circle `(O, R)` at `t = t0` and satisfies `⟪γ t - O, γ' t⟫ > 0`
    on `[t0, t1]`, then `‖γ t - O‖² > R²` for every `t ∈ (t0, t1]`. -/
theorem curve_outside_circle_right {γ γ' : ℝ → P} {O : P} {R t0 t1 : ℝ}
    (h0 : ‖γ t0 - O‖ ^ 2 = R ^ 2)
    (hderiv : ∀ t ∈ Icc t0 t1, HasDerivAt γ (γ' t) t)
    (hpos : ∀ t ∈ Icc t0 t1, 0 < ⟪γ t - O, γ' t⟫) :
    ∀ t ∈ Ioc t0 t1, R ^ 2 < ‖γ t - O‖ ^ 2 := by
  let f : ℝ → ℝ := fun t => ‖γ t - O‖ ^ 2
  have hf_deriv : ∀ t ∈ Icc t0 t1, HasDerivAt f (2 * ⟪γ t - O, γ' t⟫) t := by
    intro t ht
    have h := (hderiv t ht).sub_const O
    have hn := h.norm_sq
    simpa [f, real_inner_comm] using hn
  have hcont : ContinuousOn f (Icc t0 t1) :=
    fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Icc t0 t1)) := by
    rw [interior_Icc]
    exact fun t ht => (hf_deriv t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
  have hstrict : StrictMonoOn f (Icc t0 t1) :=
    strictMonoOn_of_deriv_pos (convex_Icc t0 t1) hcont (by
      rw [interior_Icc]
      intro t ht
      rw [(hf_deriv t (Ioo_subset_Icc_self ht)).deriv]
      linarith [hpos t (Ioo_subset_Icc_self ht)])
  intro t ht
  have ht0_mem : t0 ∈ Icc t0 t1 := ⟨le_rfl, ht.1.le.trans ht.2⟩
  have ht_mem : t ∈ Icc t0 t1 := ⟨ht.1.le, ht.2⟩
  have hlt := hstrict ht0_mem ht_mem ht.1
  dsimp [f] at hlt
  linarith

/-- Symmetric version from right endpoint `t = t1`: if `‖γ t1 - O‖² = R²` and
    `⟪γ t - O, γ' t⟫ < 0` on `[t0, t1]` (i.e. inward tangent `-γ'` has positive radial dot),
    then `‖γ t - O‖² > R²` for every `t ∈ [t0, t1)`. -/
theorem curve_outside_circle_left {γ γ' : ℝ → P} {O : P} {R t0 t1 : ℝ}
    (h1 : ‖γ t1 - O‖ ^ 2 = R ^ 2)
    (hderiv : ∀ t ∈ Icc t0 t1, HasDerivAt γ (γ' t) t)
    (hneg : ∀ t ∈ Icc t0 t1, ⟪γ t - O, γ' t⟫ < 0) :
    ∀ t ∈ Ico t0 t1, R ^ 2 < ‖γ t - O‖ ^ 2 := by
  let f : ℝ → ℝ := fun t => ‖γ t - O‖ ^ 2
  have hf_deriv : ∀ t ∈ Icc t0 t1, HasDerivAt f (2 * ⟪γ t - O, γ' t⟫) t := by
    intro t ht
    have h := (hderiv t ht).sub_const O
    simpa [f, real_inner_comm] using h.norm_sq
  have hcont : ContinuousOn f (Icc t0 t1) :=
    fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn f (Icc t0 t1) :=
    strictAntiOn_of_deriv_neg (convex_Icc t0 t1) hcont (by
      rw [interior_Icc]
      intro t ht
      rw [(hf_deriv t (Ioo_subset_Icc_self ht)).deriv]
      linarith [hneg t (Ioo_subset_Icc_self ht)])
  intro t ht
  have ht_mem : t ∈ Icc t0 t1 := ⟨ht.1, ht.2.le⟩
  have ht1_mem : t1 ∈ Icc t0 t1 := ⟨ht.1.trans ht.2.le, le_rfl⟩
  have hlt := hanti ht_mem ht1_mem ht.2
  dsimp [f] at hlt
  linarith

/-- Combined tail certificate on `r ∈ [0, rmax]` for circle-base rays (`366, 459, 503, 338, 460`):
    every `r ∈ (0, rmax]` is closed unconditionally by `Four`, and `r = 0` is closed by `tag`
    (or `Four` whenever `p` itself is strictly outside the circle). -/
theorem passed_circle_ray_tail {K : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {O p q0 u a b : P} {R rmax : ℝ}
    (haK : a ∈ K) (hbK : b ∈ K)
    (haC : ‖a - O‖ ^ 2 = R ^ 2) (hbC : ‖b - O‖ ^ 2 = R ^ 2)
    (hq0C : ‖q0 - O‖ ^ 2 = R ^ 2)
    (hout : 0 ≤ ⟪u, q0 - O⟫) (hu : u ≠ 0)
    (hp_ge : R ^ 2 ≤ ‖p - O‖ ^ 2)
    (hsigns : ∀ r ∈ Icc 0 rmax,
      (0 < turn p (q0 + r • u) a ∧ turn p (q0 + r • u) b < 0 ∧
       turn p a b < 0 ∧ 0 < turn (q0 + r • u) a b) ∨
      (turn p (q0 + r • u) a < 0 ∧ 0 < turn p (q0 + r • u) b ∧
       0 < turn p a b ∧ turn (q0 + r • u) a b < 0))
    (hbase : R ^ 2 < ‖p - O‖ ^ 2 ∨ tag p q0) :
    ∀ r ∈ Icc 0 rmax, Passed K tag h p (q0 + r • u) := by
  intro r hr
  rcases hr.1.eq_or_lt with rfl | hr_pos
  · simp only [zero_smul, add_zero]
    rcases hbase with hp_gt | htag
    · apply passed_of_four
      rcases hsigns 0 hr with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · exact four_of_circle_exterior haK hbK haC hbC (by simpa using h1) (by simpa using h2)
          h3 (by simpa using h4) hp_ge (le_of_eq hq0C.symm) (Or.inl hp_gt)
      · exact four_of_circle_exterior_rev haK hbK haC hbC (by simpa using h1) (by simpa using h2)
          h3 (by simpa using h4) hp_ge (le_of_eq hq0C.symm) (Or.inl hp_gt)
    · exact Or.inr (Or.inl htag)
  · apply passed_of_four
    have hq_gt : R ^ 2 < ‖(q0 + r • u) - O‖ ^ 2 := ray_outside_circle_pos hq0C hout hu hr_pos
    rcases hsigns r hr with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact four_of_circle_exterior haK hbK haC hbC h1 h2 h3 h4 hp_ge hq_gt.le (Or.inr hq_gt)
    · exact four_of_circle_exterior_rev haK hbK haC hbC h1 h2 h3 h4 hp_ge hq_gt.le (Or.inr hq_gt)

/-! ## Section 3: Generalized Gate-Equality Curve-Ray Inequality (`380, 395, 487, 502` & closed gate ends) -/

/-- Exact sign-free Cauchy-Schwarz gate inequality for an arbitrary curve point `p`
    (with label `hp`) and ray point `q0 + r • u` (with label `hq0 + r * σ`) near an exact gate
    `(p0, q0)` satisfying `|hq0 - hp0| = ‖q0 - p0‖ > 0`.
    Generalizes `DT.gate_abs` from straight rays to curved arcs with NO curvature remainder! -/
theorem gate_curve_ray_abs {p0 q0 p u : P} {hp0 hq0 hp σ r : ℝ}
    (base : |hq0 - hp0| = ‖q0 - p0‖)
    (nz : 0 < ‖q0 - p0‖)
    (hcurve : ⟪q0 - p0, p - p0⟫ ≤ (hq0 - hp0) * (hp - hp0))
    (hray : (hq0 - hp0) * σ ≤ ⟪q0 - p0, u⟫)
    (hr : 0 ≤ r)
    (hsmall : |r * σ - (hp - hp0)| ≤ ‖q0 - p0‖) :
    |(hq0 + r * σ) - hp| ≤ dist p (q0 + r • u) := by
  have hcs := real_inner_le_norm (q0 - p0) ((q0 + r • u) - p)
  have hvec : (q0 + r • u) - p = (q0 - p0) + r • u - (p - p0) := by module
  rw [hvec, inner_sub_right, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hcs
  rw [dist_comm, dist_eq_norm, hvec]
  rcases le_total hp0 hq0 with hle | hge
  · have hnn : 0 ≤ hq0 - hp0 := sub_nonneg.mpr hle
    have heq : hq0 - hp0 = ‖q0 - p0‖ := by rwa [abs_of_nonneg hnn] at base
    have hdiff_nn : 0 ≤ (hq0 + r * σ) - hp := by
      linarith [(abs_le.mp hsmall).1, heq]
    rw [abs_of_nonneg hdiff_nn]
    apply le_of_mul_le_mul_left _ nz
    have hr_mul : r * (‖q0 - p0‖ * σ) ≤ r * ⟪q0 - p0, u⟫ :=
      mul_le_mul_of_nonneg_left (by rwa [heq] at hray) hr
    have hc_mul : ⟪q0 - p0, p - p0⟫ ≤ ‖q0 - p0‖ * (hp - hp0) := by
      rwa [heq] at hcurve
    nlinarith [hcs, hr_mul, hc_mul, heq]
  · have hnp : hq0 - hp0 ≤ 0 := sub_nonpos.mpr hge
    have heq : -(hq0 - hp0) = ‖q0 - p0‖ := by rwa [abs_of_nonpos hnp] at base
    have hq_eq : hq0 - hp0 = -‖q0 - p0‖ := by linarith
    have hdiff_np : (hq0 + r * σ) - hp ≤ 0 := by
      linarith [(abs_le.mp hsmall).2, heq]
    rw [abs_of_nonpos hdiff_np]
    apply le_of_mul_le_mul_left _ nz
    have hray' : (-‖q0 - p0‖) * σ ≤ ⟪q0 - p0, u⟫ := by rwa [hq_eq] at hray
    have hr_mul : r * ((-‖q0 - p0‖) * σ) ≤ r * ⟪q0 - p0, u⟫ :=
      mul_le_mul_of_nonneg_left hray' hr
    have hc_mul : ⟪q0 - p0, p - p0⟫ ≤ (-‖q0 - p0‖) * (hp - hp0) := by
      rwa [hq_eq] at hcurve
    nlinarith [hcs, hr_mul, hc_mul, heq]

/-- Derives the curve chord inner-product hypothesis `⟪d, γ t - γ t0⟫ ≤ C * (hγ t - hγ t0)`
    from the uniform first-order tangent derivative inequality on `[t0, t1]`. -/
theorem chord_inner_le_of_deriv {γ γ' : ℝ → P} {hγ hγ' : ℝ → ℝ} {d : P} {C t0 t1 : ℝ}
    (hγd : ∀ t ∈ Icc t0 t1, HasDerivAt γ (γ' t) t)
    (hhd : ∀ t ∈ Icc t0 t1, HasDerivAt hγ (hγ' t) t)
    (hle : ∀ t ∈ Icc t0 t1, ⟪d, γ' t⟫ ≤ C * hγ' t) :
    ∀ t ∈ Icc t0 t1, ⟪d, γ t - γ t0⟫ ≤ C * (hγ t - hγ t0) := by
  let f : ℝ → ℝ := fun t => C * (hγ t - hγ t0) - ⟪d, γ t - γ t0⟫
  have hf_deriv : ∀ t ∈ Icc t0 t1, HasDerivAt f (C * hγ' t - ⟪d, γ' t⟫) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => C * (hγ s - hγ t0)) (C * hγ' t) t :=
      ((hhd t ht).sub_const (hγ t0)).const_mul C
    have h2 : HasDerivAt (fun s => ⟪d, γ s - γ t0⟫) ⟪d, γ' t⟫ t := by
      have hd := (hasDerivAt_const t d).inner ℝ ((hγd t ht).sub_const (γ t0))
      simpa using hd
    exact h1.sub h2
  have hcont : ContinuousOn f (Icc t0 t1) :=
    fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Icc t0 t1)) := by
    rw [interior_Icc]
    exact fun t ht => (hf_deriv t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn f (Icc t0 t1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc t0 t1) hcont hdiff (by
      rw [interior_Icc]
      intro t ht
      rw [(hf_deriv t (Ioo_subset_Icc_self ht)).deriv]
      linarith [hle t (Ioo_subset_Icc_self ht)])
  intro t ht
  have hf0 : f t0 = 0 := by simp [f]
  have hft : f t0 ≤ f t := hmono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  dsimp [f] at hft hf0
  linarith

/-- Symmetric version from right endpoint `t1`: if `C * hγ' t ≤ ⟪d, γ' t⟫` on `[t0, t1]`
    (equivalently `⟪d, -γ' t⟫ ≤ C * (-hγ' t)` moving inward from `t1`), then
    `⟪d, γ t - γ t1⟫ ≤ C * (hγ t - hγ t1)` for all `t ∈ [t0, t1]`. -/
theorem chord_inner_le_of_deriv_right {γ γ' : ℝ → P} {hγ hγ' : ℝ → ℝ} {d : P} {C t0 t1 : ℝ}
    (hγd : ∀ t ∈ Icc t0 t1, HasDerivAt γ (γ' t) t)
    (hhd : ∀ t ∈ Icc t0 t1, HasDerivAt hγ (hγ' t) t)
    (hge : ∀ t ∈ Icc t0 t1, C * hγ' t ≤ ⟪d, γ' t⟫) :
    ∀ t ∈ Icc t0 t1, ⟪d, γ t - γ t1⟫ ≤ C * (hγ t - hγ t1) := by
  let f : ℝ → ℝ := fun t => C * (hγ t - hγ t1) - ⟪d, γ t - γ t1⟫
  have hf_deriv : ∀ t ∈ Icc t0 t1, HasDerivAt f (C * hγ' t - ⟪d, γ' t⟫) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => C * (hγ s - hγ t1)) (C * hγ' t) t :=
      ((hhd t ht).sub_const (hγ t1)).const_mul C
    have h2 : HasDerivAt (fun s => ⟪d, γ s - γ t1⟫) ⟪d, γ' t⟫ t := by
      have hd := (hasDerivAt_const t d).inner ℝ ((hγd t ht).sub_const (γ t1))
      simpa using hd
    exact h1.sub h2
  have hcont : ContinuousOn f (Icc t0 t1) :=
    fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Icc t0 t1)) := by
    rw [interior_Icc]
    exact fun t ht => (hf_deriv t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
  have hanti : AntitoneOn f (Icc t0 t1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc t0 t1) hcont hdiff (by
      rw [interior_Icc]
      intro t ht
      rw [(hf_deriv t (Ioo_subset_Icc_self ht)).deriv]
      linarith [hge t (Ioo_subset_Icc_self ht)])
  intro t ht
  have hf1 : f t1 = 0 := by simp [f]
  have hft : f t1 ≤ f t := hanti ht ⟨ht.1.trans ht.2, le_rfl⟩ ht.2
  dsimp [f] at hft hf1
  linarith

/-- Special case `p = p0` (`s = 0`) closing an exact gate endpoint against the entire
    ray tail `r ∈ [0, rmax]` (used for closed gate ends of `352, 381, 488, 504`). -/
theorem gate_ray_s0_abs {p0 q0 u : P} {hp0 hq0 σ r rmax : ℝ}
    (base : |hq0 - hp0| = ‖q0 - p0‖)
    (nz : 0 < ‖q0 - p0‖)
    (hray : (hq0 - hp0) * σ ≤ ⟪q0 - p0, u⟫)
    (hr : r ∈ Icc 0 rmax)
    (hsmall : rmax * |σ| ≤ ‖q0 - p0‖) :
    |(hq0 + r * σ) - hp0| ≤ dist p0 (q0 + r • u) := by
  have hsm : |r * σ - (hp0 - hp0)| ≤ ‖q0 - p0‖ := by
    rw [sub_self, sub_zero, abs_mul, abs_of_nonneg hr.1]
    exact (mul_le_mul_of_nonneg_right hr.2 (abs_nonneg σ)).trans hsmall
  exact gate_curve_ray_abs base nz (by simp) hray hr.1 hsm

/-! ## Section 4: Tangent-Circle & Second-Order Strip-Sweep `Bracket` Theorems -/

/-- If `p` has unit outer normal `n` (`NormalAt K p n`), `O = p - R • n` (`R > 0`) is the
    inward tangent circle center, `a ∈ K` is any other point on `(O, R)`, and `q` satisfies
    `⟪n, q - p⟫ < 0` and `R² < ‖q - O‖²`, then `Bracket K p q` holds. -/
theorem bracket_of_tangent_circle_ext {K : Set P} {p q n O a : P} {R : ℝ}
    (hreg : NormalAt K p n)
    (hn : ‖n‖ = 1)
    (hR : 0 < R)
    (hO : O = p - R • n)
    (haK : a ∈ K) (hane : a ≠ p)
    (haC : ‖a - O‖ ^ 2 = R ^ 2)
    (hnq : ⟪n, q - p⟫ < 0)
    (hq_ext : R ^ 2 < ‖q - O‖ ^ 2) :
    Bracket K p q := by
  refine ⟨n, hreg, Or.inl hnq, Or.inr ⟨a, haK, ?_⟩⟩
  have id_circle : ∀ z : P, ‖z - O‖ ^ 2 - R ^ 2 = ‖z - p‖ ^ 2 + 2 * R * ⟪n, z - p⟫ := by
    intro z
    rw [hO, show z - (p - R • n) = (z - p) + R • n by module,
      norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hR, hn, mul_one,
      real_inner_smul_right, real_inner_comm (z - p) n]
    ring
  have ha_eq : ‖a - p‖ ^ 2 + 2 * R * ⟪n, a - p⟫ = 0 := by
    linarith [id_circle a, haC]
  have hq_pos : 0 < ‖q - p‖ ^ 2 + 2 * R * ⟪n, q - p⟫ := by
    linarith [id_circle q, hq_ext]
  have ha_norm_pos : 0 < ‖a - p‖ ^ 2 := pow_pos (norm_sub_pos_iff.mpr hane) 2
  have h2R : 0 < 2 * R := by positivity
  nlinarith [mul_pos hq_pos ha_norm_pos, congrArg (fun x => x * ‖q - p‖ ^ 2) ha_eq]

/-- Two-sided tangent-circle `Bracket` allowing `⟪n, q - p⟫` to straddle `0` (`366: a1_L0 × W1`
    near `W1:8..11`): an outer witness `a_out ∈ K` satisfies the outer `Bracket` inequality,
    while any circle point `a_in ∈ K` on `(O, R)` satisfies the inner `Bracket` inequality
    whenever `R² < ‖q - O‖²` (no sign requirement on `⟪n, q - p⟫`!). -/
theorem bracket_two_sided_circle_ext {K : Set P} {p q n O a_in a_out : P} {R : ℝ}
    (hreg : NormalAt K p n)
    (hn : ‖n‖ = 1)
    (hR : 0 < R)
    (hO : O = p - R • n)
    (ha_inK : a_in ∈ K) (hane : a_in ≠ p)
    (ha_inC : ‖a_in - O‖ ^ 2 = R ^ 2)
    (hq_ext : R ^ 2 < ‖q - O‖ ^ 2)
    (ha_outK : a_out ∈ K)
    (hout : ⟪n, q - p⟫ * ‖a_out - p‖ ^ 2 < ⟪n, a_out - p⟫ * ‖q - p‖ ^ 2) :
    Bracket K p q := by
  refine ⟨n, hreg, Or.inr ⟨a_out, ha_outK, hout⟩, Or.inr ⟨a_in, ha_inK, ?_⟩⟩
  have id_circle : ∀ z : P, ‖z - O‖ ^ 2 - R ^ 2 = ‖z - p‖ ^ 2 + 2 * R * ⟪n, z - p⟫ := by
    intro z
    rw [hO, show z - (p - R • n) = (z - p) + R • n by module,
      norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hR, hn, mul_one,
      real_inner_smul_right, real_inner_comm (z - p) n]
    ring
  have ha_eq : ‖a_in - p‖ ^ 2 + 2 * R * ⟪n, a_in - p⟫ = 0 := by
    linarith [id_circle a_in, ha_inC]
  have hq_pos : 0 < ‖q - p‖ ^ 2 + 2 * R * ⟪n, q - p⟫ := by
    linarith [id_circle q, hq_ext]
  have ha_norm_pos : 0 < ‖a_in - p‖ ^ 2 := pow_pos (norm_sub_pos_iff.mpr hane) 2
  have h2R : 0 < 2 * R := by positivity
  nlinarith [mul_pos hq_pos ha_norm_pos, congrArg (fun x => x * ‖q - p‖ ^ 2) ha_eq]

/-- Second-order strip-sweep positivity from right gate endpoint `g = G` (`381: b2 × P1`):
    if `f(G) = 0`, `f'(g) = 2 α(g) φ(g)` with `α(g) > 0`, `φ(G) = 0`, and `φ'(g) > 0` on `[H, G]`,
    then `f(g) > 0` for all `g ∈ [H, G)`. -/
theorem strip_power_pos_from_right {f α φ φ' : ℝ → ℝ} {H G : ℝ}
    (hfG : f G = 0)
    (hφG : φ G = 0)
    (hfd : ∀ g ∈ Icc H G, HasDerivAt f (2 * α g * φ g) g)
    (hα : ∀ g ∈ Icc H G, 0 < α g)
    (hφd : ∀ g ∈ Icc H G, HasDerivAt φ (φ' g) g)
    (hφ' : ∀ g ∈ Icc H G, 0 < φ' g) :
    ∀ g ∈ Ico H G, 0 < f g := by
  have hφ_cont : ContinuousOn φ (Icc H G) :=
    fun g hg => (hφd g hg).continuousAt.continuousWithinAt
  have hφ_mono : StrictMonoOn φ (Icc H G) :=
    strictMonoOn_of_deriv_pos (convex_Icc H G) hφ_cont (by
      rw [interior_Icc]
      intro g hg
      rw [(hφd g (Ioo_subset_Icc_self hg)).deriv]
      exact hφ' g (Ioo_subset_Icc_self hg))
  have hf_cont : ContinuousOn f (Icc H G) :=
    fun g hg => (hfd g hg).continuousAt.continuousWithinAt
  have hf_anti : StrictAntiOn f (Icc H G) :=
    strictAntiOn_of_deriv_neg (convex_Icc H G) hf_cont (by
      rw [interior_Icc]
      intro g hg
      rw [(hfd g (Ioo_subset_Icc_self hg)).deriv]
      have hφ_neg : φ g < 0 := by
        have hlt := hφ_mono (Ioo_subset_Icc_self hg) ⟨hg.1.le.trans hg.2.le, le_rfl⟩ hg.2
        linarith
      exact mul_neg_of_pos_of_neg (by linarith [hα g (Ioo_subset_Icc_self hg)]) hφ_neg)
  intro g hg
  have hlt := hf_anti ⟨hg.1, hg.2.le⟩ ⟨hg.1.trans hg.2.le, le_rfl⟩ hg.2
  linarith

/-- Symmetric second-order strip-sweep positivity from left gate endpoint `g = H` (`488: P0 × t2`):
    if `f(H) = 0`, `f'(g) = 2 α(g) φ(g)` with `α(g) > 0`, `φ(H) = 0`, and `φ'(g) > 0` on `[H, G]`,
    then `f(g) > 0` for all `g ∈ (H, G]`. -/
theorem strip_power_pos_from_left {f α φ φ' : ℝ → ℝ} {H G : ℝ}
    (hfH : f H = 0)
    (hφH : φ H = 0)
    (hfd : ∀ g ∈ Icc H G, HasDerivAt f (2 * α g * φ g) g)
    (hα : ∀ g ∈ Icc H G, 0 < α g)
    (hφd : ∀ g ∈ Icc H G, HasDerivAt φ (φ' g) g)
    (hφ' : ∀ g ∈ Icc H G, 0 < φ' g) :
    ∀ g ∈ Ioc H G, 0 < f g := by
  have hφ_cont : ContinuousOn φ (Icc H G) :=
    fun g hg => (hφd g hg).continuousAt.continuousWithinAt
  have hφ_mono : StrictMonoOn φ (Icc H G) :=
    strictMonoOn_of_deriv_pos (convex_Icc H G) hφ_cont (by
      rw [interior_Icc]
      intro g hg
      rw [(hφd g (Ioo_subset_Icc_self hg)).deriv]
      exact hφ' g (Ioo_subset_Icc_self hg))
  have hf_cont : ContinuousOn f (Icc H G) :=
    fun g hg => (hfd g hg).continuousAt.continuousWithinAt
  have hf_mono : StrictMonoOn f (Icc H G) :=
    strictMonoOn_of_deriv_pos (convex_Icc H G) hf_cont (by
      rw [interior_Icc]
      intro g hg
      rw [(hfd g (Ioo_subset_Icc_self hg)).deriv]
      have hφ_pos : 0 < φ g := by
        have hlt := hφ_mono ⟨le_rfl, hg.1.le.trans hg.2.le⟩ (Ioo_subset_Icc_self hg) hg.1
        linarith
      exact mul_pos (by linarith [hα g (Ioo_subset_Icc_self hg)]) hφ_pos)
  intro g hg
  have hlt := hf_mono ⟨le_rfl, hg.1.le.trans hg.2⟩ ⟨hg.1.le, hg.2⟩ hg.1
  linarith

/-- Adding any ray shift `r • u` (`r ≥ 0`) with `0 ≤ ⟪u, q0 - O⟫` preserves strict
    circle exteriority `R² < ‖(q0 + r • u) - O‖²` from `R² < ‖q0 - O‖²`. -/
theorem circle_ext_add_ray {O q0 u : P} {R r : ℝ}
    (hbase : R ^ 2 < ‖q0 - O‖ ^ 2)
    (hout : 0 ≤ ⟪u, q0 - O⟫)
    (hr : 0 ≤ r) :
    R ^ 2 < ‖(q0 + r • u) - O‖ ^ 2 := by
  have hsub : (q0 + r • u) - O = (q0 - O) + r • u := by module
  rw [hsub, norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, mul_pow,
    real_inner_smul_right, real_inner_comm u (q0 - O)]
  have h1 : 0 ≤ 2 * (r * ⟪u, q0 - O⟫) := by positivity
  have h2 : 0 ≤ r ^ 2 * ‖u‖ ^ 2 := by positivity
  linarith

/-! ## Section 5: Exhaustive Ray Split (`0..45` + tail `[0, r_46]`) & Finite Partition Cover -/

/-- Radius of the `l`-th discrete point on a ray with first radius `w > 0` and decay `ρ > 1`. -/
def rayRad (w ρ : ℝ) (l : ℕ) : ℝ := w * ρ⁻¹ ^ l

/-- Point set of a geometric protection ray including ALL discrete sites `l ∈ ℕ` AND its
    base limit `q0` (`l = ∞`). -/
def RaySet (q0 u : P) (w ρ : ℝ) : Set P :=
  { q | q = q0 ∨ ∃ l : ℕ, q = q0 + rayRad w ρ l • u }

/-- Every discrete ray index `l ≥ N` has radius strictly in `(0, rayRad w ρ N]`. -/
theorem rayRad_mem_tail {w ρ : ℝ} (hw : 0 < w) (hρ : 1 < ρ) {N l : ℕ} (hl : N ≤ l) :
    rayRad w ρ l ∈ Ioc 0 (rayRad w ρ N) := by
  unfold rayRad
  have hρ_pos : 0 < ρ := by linarith
  have hinv_pos : 0 < ρ⁻¹ := inv_pos.mpr hρ_pos
  have hinv_le1 : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ.le
  constructor
  · exact mul_pos hw (pow_pos hinv_pos l)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hinv_pos.le hinv_le1 hl) hw.le

/-- Exhaustive ray reduction (`N = 46` for Lean12F):
    verifying the first `N` discrete sites `l = 0..N-1` individually PLUS the continuous
    tail radius interval `r ∈ [0, rayRad w ρ N]` (containing base `r = 0`) proves `Passed`
    for EVERY point in `RaySet q0 u w ρ` (all `l ∈ ℕ` and limit base `q0`). -/
theorem passed_ray_full_of_split {K : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {p q0 u : P} {w ρ : ℝ} {N : ℕ}
    (hw : 0 < w) (hρ : 1 < ρ)
    (hhead : ∀ l < N, Passed K tag h p (q0 + rayRad w ρ l • u))
    (htail : ∀ r ∈ Icc 0 (rayRad w ρ N), Passed K tag h p (q0 + r • u)) :
    ∀ q ∈ RaySet q0 u w ρ, Passed K tag h p q := by
  intro q hq
  rcases hq with rfl | ⟨l, rfl⟩
  · have h0 := htail 0 ⟨le_rfl, mul_nonneg hw.le (pow_nonneg (inv_nonneg.mpr (by linarith)) N)⟩
    simpa using h0
  · by_cases hl : l < N
    · exact hhead l hl
    · have hmem := rayRad_mem_tail hw hρ (Nat.le_of_not_lt hl)
      exact htail (rayRad w ρ l) ⟨hmem.1.le, hmem.2⟩

/-- Symmetric version with ray point as the first argument (`q ∈ RaySet`, `p` on curve). -/
theorem passed_ray_full_of_split_left {K : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {q0 u p : P} {w ρ : ℝ} {N : ℕ}
    (hw : 0 < w) (hρ : 1 < ρ)
    (hhead : ∀ l < N, Passed K tag h (q0 + rayRad w ρ l • u) p)
    (htail : ∀ r ∈ Icc 0 (rayRad w ρ N), Passed K tag h (q0 + r • u) p) :
    ∀ q ∈ RaySet q0 u w ρ, Passed K tag h q p := by
  intro q hq
  rcases hq with rfl | ⟨l, rfl⟩
  · have h0 := htail 0 ⟨le_rfl, mul_nonneg hw.le (pow_nonneg (inv_nonneg.mpr (by linarith)) N)⟩
    simpa using h0
  · by_cases hl : l < N
    · exact hhead l hl
    · have hmem := rayRad_mem_tail hw hρ (Nat.le_of_not_lt hl)
      exact htail (rayRad w ρ l) ⟨hmem.1.le, hmem.2⟩

/-- Contiguous finite interval chain `[a, b]` covers every point `t ∈ [a, b]` with zero gaps. -/
def IsChainCover (a b : ℝ) : List (ℝ × ℝ) → Prop
  | [] => False
  | [(u, v)] => u = a ∧ v = b ∧ u ≤ v
  | (u, v) :: (u', v') :: rest => u = a ∧ u ≤ v ∧ v = u' ∧ IsChainCover u' b ((u', v') :: rest)

theorem mem_of_chain_cover {a b t : ℝ} {L : List (ℝ × ℝ)}
    (hcov : IsChainCover a b L) (ht : t ∈ Icc a b) :
    ∃ seg ∈ L, t ∈ Icc seg.1 seg.2 := by
  induction L generalizing a with
  | nil => exact hcov.elim
  | cons seg rest ih =>
    cases rest with
    | nil =>
      rcases hcov with ⟨rfl, rfl, _⟩
      exact ⟨seg, List.mem_cons_self, ht⟩
    | cons seg2 rest2 =>
      rcases hcov with ⟨rfl, huv, hlink, hrest⟩
      by_cases hle : t ≤ seg.2
      · exact ⟨seg, List.mem_cons_self, ht.1, hle⟩
      · have ht' : t ∈ Icc seg2.1 b := ⟨by linarith, ht.2⟩
        obtain ⟨s, hs_mem, hs_t⟩ := ih hrest ht'
        exact ⟨s, List.mem_cons_of_mem seg hs_mem, hs_t⟩

/-- Finite chain partition soundness: if a predicate holds on every segment of a valid
    contiguous chain cover of `[a, b]`, it holds on the entire closed interval `[a, b]`. -/
theorem forall_of_chain_cover {P : ℝ → Prop} {a b : ℝ} {L : List (ℝ × ℝ)}
    (hcov : IsChainCover a b L)
    (hseg : ∀ seg ∈ L, ∀ t ∈ Icc seg.1 seg.2, P t) :
    ∀ t ∈ Icc a b, P t := by
  intro t ht
  obtain ⟨seg, hmem, htin⟩ := mem_of_chain_cover hcov ht
  exact hseg seg hmem t htin

/-- Outer rational shell-crossing soundness: if `[a_lo, b_hi]` contains the true shell
    slice `[a_true, b_true]`, proving `P` on `[a_lo, b_hi]` proves `P` on `[a_true, b_true]`. -/
theorem forall_of_outer_enclosure {P : ℝ → Prop} {a_lo a_true b_true b_hi : ℝ}
    (hla : a_lo ≤ a_true) (hbh : b_true ≤ b_hi)
    (houter : ∀ t ∈ Icc a_lo b_hi, P t) :
    ∀ t ∈ Icc a_true b_true, P t :=
  fun t ht => houter t ⟨hla.trans ht.1, ht.2.trans hbh⟩

/-! ## Section 6: Verification Axiom Prints -/

#print axioms turn_eq_det_from_q
#print axioms inc_eq_translated_dot
#print axioms four_of_translated_pos
#print axioms four_of_translated_neg
#print axioms inc_on_circle_pair
#print axioms four_of_circle_exterior
#print axioms four_of_circle_exterior_rev
#print axioms ray_outside_circle_pos
#print axioms curve_outside_circle_right
#print axioms curve_outside_circle_left
#print axioms passed_circle_ray_tail
#print axioms gate_curve_ray_abs
#print axioms chord_inner_le_of_deriv
#print axioms chord_inner_le_of_deriv_right
#print axioms gate_ray_s0_abs
#print axioms bracket_of_tangent_circle_ext
#print axioms bracket_two_sided_circle_ext
#print axioms strip_power_pos_from_right
#print axioms strip_power_pos_from_left
#print axioms circle_ext_add_ray
#print axioms rayRad_mem_tail
#print axioms passed_ray_full_of_split
#print axioms passed_ray_full_of_split_left
#print axioms mem_of_chain_cover
#print axioms forall_of_chain_cover
#print axioms forall_of_outer_enclosure

end
end NonLocalRayCert
end DT
