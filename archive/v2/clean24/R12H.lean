import RowExpand
import Mathlib.Analysis.Calculus.MeanValue

open Set Filter Topology
open scoped RealInnerProductSpace

namespace DT
noncomputable section

/-!
# Lean12H: Unified Infinite-Tail Reduction, Same-Ray Bracket, Closed Endpoints & Similarity Invariance

This module proves the pure Lean 4 kernel theorems underlying the 21 local ray seams
(Group H). External Arb interval certificates are strictly separate from this kernel module.
-/

-- ============================================================================
-- Section 1: Seam Base Endpoint & 1-Lipschitz Arclength Endpoint Label Rule
-- ============================================================================

/-- At the closed seam endpoint `o` (ray base), every ray point `o + r • v` (for all `r ≥ 0`,
    `‖v‖ = 1`) with label slope `|σ| ≤ 1` satisfies `|h q - h o| ≤ dist o q`.
    Requires no `NormalAt` at the closed endpoint `o`. -/
theorem seam_base_ray_label_le {o v : P} {h : P → ℝ} {r σ : ℝ}
    (hv : ‖v‖ = 1) (hr : 0 ≤ r) (hσ : |σ| ≤ 1)
    (hlab : h (o + r • v) = h o + r * σ) :
    |h (o + r • v) - h o| ≤ dist o (o + r • v) := by
  rw [hlab, add_sub_cancel_left, dist_eq_norm,
    show o - (o + r • v) = -(r • v) by module,
    norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, hv, mul_one,
    abs_mul, abs_of_nonneg hr]
  nlinarith

/-- Strict version for `r > 0` and `|σ| < 1` (all finite ray indices `l ∈ ℕ`). -/
theorem seam_base_ray_label_lt {o v : P} {h : P → ℝ} {r σ : ℝ}
    (hv : ‖v‖ = 1) (hr : 0 < r) (hσ : |σ| < 1)
    (hlab : h (o + r • v) = h o + r * σ) :
    |h (o + r • v) - h o| < dist o (o + r • v) := by
  rw [hlab, add_sub_cancel_left, dist_eq_norm,
    show o - (o + r • v) = -(r • v) by module,
    norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hv, mul_one,
    abs_mul, abs_of_pos hr]
  nlinarith

/-- Seam base endpoint passes `Verify.Passed` for all ray points `r ≥ 0` (including `r = 0`). -/
theorem seam_base_ray_passed {K : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {o v : P} {r σ : ℝ}
    (hv : ‖v‖ = 1) (hr : 0 ≤ r) (hσ : |σ| ≤ 1)
    (hlab : h (o + r • v) = h o + r * σ) :
    Passed K tag h o (o + r • v) :=
  Or.inl (seam_base_ray_label_le hv hr hσ hlab)

/-- 1-Lipschitz arclength endpoint label rule: if chord length is bounded by monotonic
    arclength label `h` from both endpoints of `[a, b]`, then checking only the two endpoints
    certifies `|h q - h (γ t)| ≤ dist (γ t) q` across the entire closed interval `[a, b]`. -/
theorem label_interval_of_endpoints {γ : ℝ → P} {h : P → ℝ} {q : P} {a b : ℝ}
    (hleft : ∀ t ∈ Icc a b, dist (γ a) (γ t) ≤ h (γ t) - h (γ a))
    (hright : ∀ t ∈ Icc a b, dist (γ t) (γ b) ≤ h (γ b) - h (γ t))
    (ha : h q - h (γ a) ≤ dist (γ a) q)
    (hb : h (γ b) - h q ≤ dist (γ b) q) :
    ∀ t ∈ Icc a b, |h q - h (γ t)| ≤ dist (γ t) q := by
  intro t ht
  have h1 : h q - h (γ t) ≤ dist (γ t) q := by
    have htri : dist (γ a) q ≤ dist (γ a) (γ t) + dist (γ t) q := dist_triangle _ _ _
    linarith [hleft t ht]
  have h2 : -(dist (γ t) q) ≤ h q - h (γ t) := by
    have htri : dist (γ b) q ≤ dist (γ b) (γ t) + dist (γ t) q := dist_triangle _ _ _
    rw [dist_comm (γ b) (γ t)] at htri
    linarith [hright t ht]
  exact abs_le.mpr ⟨h2, h1⟩

/-- Helper: scalar MVT bound `⟪u, γ t - γ s⟫ ≤ H t - H s` for unit vector `u` and
    unit-speed parameterization `γ'(r) = speed r • τ r` with `‖τ r‖ ≤ 1`, `H'(r) = speed r ≥ 0`. -/
theorem inner_chord_le_arclength {γ τ : ℝ → P} {H speed : ℝ → ℝ} {a b : ℝ}
    (hγ : ∀ r ∈ Icc a b, HasDerivAt γ (speed r • τ r) r)
    (hH : ∀ r ∈ Icc a b, HasDerivAt H (speed r) r)
    (hτ : ∀ r ∈ Icc a b, ‖τ r‖ ≤ 1)
    (hsp : ∀ r ∈ Icc a b, 0 ≤ speed r)
    {u : P} (hu : ‖u‖ ≤ 1) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    ⟪u, γ t - γ s⟫ ≤ H t - H s := by
  let f : ℝ → ℝ := fun r => H r - ⟪u, γ r⟫
  have hf_deriv : ∀ r ∈ Icc a b, HasDerivAt f (speed r - ⟪u, speed r • τ r⟫) r := by
    intro r hr
    have h1 := hH r hr
    have h2 : HasDerivAt (fun x => ⟪u, γ x⟫) ⟪u, speed r • τ r⟫ r := by
      simpa using (hasDerivAt_const r u).inner ℝ (hγ r hr)
    exact h1.sub h2
  have hf_cont : ContinuousOn f (Icc a b) := fun r hr =>
    (hf_deriv r hr).continuousAt.continuousWithinAt
  have hf_mono : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hf_cont
    · exact fun r hr => (hf_deriv r (interior_subset hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      have hr' : r ∈ Icc a b := interior_subset hr
      rw [(hf_deriv r hr').deriv, real_inner_smul_right]
      have hcs : ⟪u, τ r⟫ ≤ 1 := by
        calc ⟪u, τ r⟫ ≤ ‖u‖ * ‖τ r‖ := real_inner_le_norm u (τ r)
        _ ≤ 1 * 1 := mul_le_mul hu (hτ r hr') (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
      nlinarith [hsp r hr']
  have hle := hf_mono hs ht hst
  dsimp [f] at hle
  rw [inner_sub_right]
  linarith

/-- Chord length is bounded by arclength difference along any unit-speed curve `γ`. -/
theorem chord_le_arclength_of_unit_speed {γ τ : ℝ → P} {H speed : ℝ → ℝ} {a b : ℝ}
    (hγ : ∀ r ∈ Icc a b, HasDerivAt γ (speed r • τ r) r)
    (hH : ∀ r ∈ Icc a b, HasDerivAt H (speed r) r)
    (hτ : ∀ r ∈ Icc a b, ‖τ r‖ ≤ 1)
    (hsp : ∀ r ∈ Icc a b, 0 ≤ speed r)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    dist (γ s) (γ t) ≤ H t - H s := by
  rw [dist_comm, dist_eq_norm]
  by_cases hz : γ t - γ s = 0
  · rw [hz, norm_zero]
    have h0 := inner_chord_le_arclength hγ hH hτ hsp (u := 0) (by simp) hs ht hst
    simpa [hz] using h0
  · have hpos : 0 < ‖γ t - γ s‖ := norm_pos_iff.mpr hz
    let u : P := (‖γ t - γ s‖⁻¹) • (γ t - γ s)
    have hu : ‖u‖ ≤ 1 := by
      dsimp [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    have hin := inner_chord_le_arclength hγ hH hτ hsp hu hs ht hst
    have heq : ⟪u, γ t - γ s⟫ = ‖γ t - γ s‖ := by
      dsimp [u]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [hpos.ne']
    linarith

/-- Combined 1-Lipschitz endpoint rule into `Verify.Passed`. -/
theorem label_interval_passed_of_unit_speed {K : Set P} {tag : P → P → Prop}
    {γ τ : ℝ → P} {h : P → ℝ} {speed : ℝ → ℝ} {q : P} {a b : ℝ} (hab : a ≤ b)
    (hγ : ∀ r ∈ Icc a b, HasDerivAt γ (speed r • τ r) r)
    (hH : ∀ r ∈ Icc a b, HasDerivAt (fun r => h (γ r)) (speed r) r)
    (hτ : ∀ r ∈ Icc a b, ‖τ r‖ ≤ 1)
    (hsp : ∀ r ∈ Icc a b, 0 ≤ speed r)
    (ha : h q - h (γ a) ≤ dist (γ a) q)
    (hb : h (γ b) - h q ≤ dist (γ b) q) :
    ∀ t ∈ Icc a b, Passed K tag h (γ t) q := by
  intro t ht
  left
  refine label_interval_of_endpoints ?_ ?_ ha hb t ht
  · intro r hr
    exact chord_le_arclength_of_unit_speed hγ hH hτ hsp (left_mem_Icc.mpr hab) hr hr.1
  · intro r hr
    exact chord_le_arclength_of_unit_speed hγ hH hτ hsp hr (right_mem_Icc.mpr hab) hr.2

-- ============================================================================
-- Section 2: Zero-Cancellation Same-Ray Bracket Identity
-- ============================================================================

/-- Exact algebraic factor for comparing two points `o + r₁ • v` and `o + r₂ • v`
    along the same ray relative to a curve point `p` with normal `n`. -/
def sameRayFactor (p n o v : P) (r₁ r₂ : ℝ) : ℝ :=
  ⟪n, o - p⟫ * (2 * ⟪o - p, v⟫ + (r₁ + r₂) * ‖v‖ ^ 2) +
  ⟪n, v⟫ * (r₁ * r₂ * ‖v‖ ^ 2 - ‖o - p‖ ^ 2)

/-- Exact zero-cancellation factorization for two points on the same ray. -/
theorem same_ray_bracket_identity (p n o v : P) (r₁ r₂ : ℝ) :
    ⟪n, (o + r₁ • v) - p⟫ * ‖(o + r₂ • v) - p‖ ^ 2 -
    ⟪n, (o + r₂ • v) - p⟫ * ‖(o + r₁ • v) - p‖ ^ 2 =
    (r₂ - r₁) * sameRayFactor p n o v r₁ r₂ := by
  have hsub (r : ℝ) : (o + r • v) - p = (o - p) + r • v := by module
  have hinner (r : ℝ) : ⟪n, (o + r • v) - p⟫ = ⟪n, o - p⟫ + r * ⟪n, v⟫ := by
    rw [hsub, inner_add_right, real_inner_smul_right]
  have hnorm (r : ℝ) : ‖(o + r • v) - p‖ ^ 2 =
      ‖o - p‖ ^ 2 + 2 * r * ⟪o - p, v⟫ + r ^ 2 * ‖v‖ ^ 2 := by
    rw [hsub, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right]
    ring
  rw [hinner r₁, hinner r₂, hnorm r₁, hnorm r₂]
  unfold sameRayFactor
  ring

/-- Upper bracket comparison when `r₁ < r₂` (e.g. `q = R(l)` vs `a = R(l-1)`, or tail `r ∈ (0, r_cut]` vs `R(l_cut-1)`). -/
theorem same_ray_upper_lt_of_gt {p n o v : P} {r₁ r₂ : ℝ}
    (hlt : r₁ < r₂) (hfac : sameRayFactor p n o v r₁ r₂ < 0) :
    ⟪n, (o + r₁ • v) - p⟫ * ‖(o + r₂ • v) - p‖ ^ 2 <
    ⟪n, (o + r₂ • v) - p⟫ * ‖(o + r₁ • v) - p‖ ^ 2 := by
  have h := same_ray_bracket_identity p n o v r₁ r₂
  have hneg : (r₂ - r₁) * sameRayFactor p n o v r₁ r₂ < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr hlt) hfac
  linarith

/-- Upper bracket comparison when `r₂ < r₁` (e.g. `q = R(l)` vs `a = R(l+1)`). -/
theorem same_ray_upper_lt_of_lt {p n o v : P} {r₁ r₂ : ℝ}
    (hlt : r₂ < r₁) (hfac : 0 < sameRayFactor p n o v r₁ r₂) :
    ⟪n, (o + r₁ • v) - p⟫ * ‖(o + r₂ • v) - p‖ ^ 2 <
    ⟪n, (o + r₂ • v) - p⟫ * ‖(o + r₁ • v) - p‖ ^ 2 := by
  have h := same_ray_bracket_identity p n o v r₁ r₂
  have hneg : (r₂ - r₁) * sameRayFactor p n o v r₁ r₂ < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hfac
  linarith

/-- Lower bracket comparison with ray base `o` (`r₁ = 0 < r₂ = r`):
    valid uniformly for ALL `r > 0` without degenerating as `r → 0+`! -/
theorem same_ray_base_lower_lt {p n o v : P} {r : ℝ}
    (hr : 0 < r) (hfac : sameRayFactor p n o v 0 r < 0) :
    ⟪n, o - p⟫ * ‖(o + r • v) - p‖ ^ 2 < ⟪n, (o + r • v) - p⟫ * ‖o - p‖ ^ 2 := by
  have h := same_ray_upper_lt_of_gt hr hfac
  simpa using h

/-- Direct `Bracket` theorem for an entire ray tail `r ∈ (0, r_cut]` using upper witness
    `o + r_up • v ∈ K` (`r_cut < r_up`) and lower witness `o ∈ K` (or `0 < ⟪n, q - p⟫`). -/
theorem bracket_of_same_ray_tail {K : Set P} {p n o v : P} {r r_up : ℝ}
    (reg : NormalAt K p n) (ho : o ∈ K) (hup : o + r_up • v ∈ K)
    (hr : 0 < r) (hlt : r < r_up)
    (hU : ⟪n, (o + r • v) - p⟫ < 0 ∨ sameRayFactor p n o v r r_up < 0)
    (hL : 0 < ⟪n, (o + r • v) - p⟫ ∨ sameRayFactor p n o v 0 r < 0) :
    Bracket K p (o + r • v) := by
  refine ⟨n, reg, ?_, ?_⟩
  · rcases hU with hneg | hfac
    · exact Or.inl hneg
    · exact Or.inr ⟨o + r_up • v, hup, same_ray_upper_lt_of_gt hlt hfac⟩
  · rcases hL with hpos | hfac
    · exact Or.inl hpos
    · exact Or.inr ⟨o, ho, same_ray_base_lower_lt hr hfac⟩

-- ============================================================================
-- Section 3: Circle-Arc Closed Far Endpoint Infinite-Tail `Four` & Impossibility
-- ============================================================================

/-- Exact algebraic factorization of `inc p q a b` when `p, a, b` lie on a circle `S(O, R)`. -/
theorem inc_eq_turn_mul_circle_power {O p q a b : P} {R : ℝ}
    (hp : ‖p - O‖ ^ 2 = R ^ 2) (ha : ‖a - O‖ ^ 2 = R ^ 2) (hb : ‖b - O‖ ^ 2 = R ^ 2) :
    inc p q a b = turn p a b * (‖q - O‖ ^ 2 - R ^ 2) := by
  have hdiff (x : P) : ‖x‖ ^ 2 - ‖p‖ ^ 2 = (‖x - O‖ ^ 2 - R ^ 2) + 2 * ⟪O, x - p⟫ := by
    have h1 : ‖x - O‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪O, x⟫ + ‖O‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm]
    have h2 : ‖p - O‖ ^ 2 = ‖p‖ ^ 2 - 2 * ⟪O, p⟫ + ‖O‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm]
    rw [inner_sub_right]
    linarith
  have hlin : turn p q a * ⟪O, b - p⟫ - turn p q b * ⟪O, a - p⟫ + turn p a b * ⟪O, q - p⟫ = 0 := by
    simp only [turn, dot2, PiLp.sub_apply]
    ring
  unfold inc
  rw [hdiff b, hdiff a, hdiff q, hb, ha, sub_self, zero_add, zero_add]
  linarith

/-- Any ray starting on `S(O, R)` with strictly outward direction `⟪o - O, v⟫ > 0`
    stays strictly outside `S(O, R)` for ALL `r > 0`. -/
theorem circle_outward_ray_power_pos {O o v : P} {R r : ℝ}
    (ho : ‖o - O‖ ^ 2 = R ^ 2) (hout : 0 < ⟪o - O, v⟫) (hr : 0 < r) :
    0 < ‖(o + r • v) - O‖ ^ 2 - R ^ 2 := by
  have hsub : (o + r • v) - O = (o - O) + r • v := by module
  rw [hsub, norm_add_sq_real, ho, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  have h1 : 0 < 2 * r * ⟪o - O, v⟫ := mul_pos (mul_pos zero_lt_two hr) hout
  have h2 : 0 ≤ r ^ 2 * ‖v‖ ^ 2 := by positivity
  linarith

/-- Linearity of `r ↦ turn p (o + r • v) a` on `[0, r_max]`. -/
theorem turn_ray_linear (p o v a : P) (r : ℝ) :
    turn p (o + r • v) a = turn p o a + r * ((v 0) * (a 1 - p 1) - (v 1) * (a 0 - p 0)) := by
  unfold turn
  simp [PiLp.add_apply, PiLp.smul_apply]
  ring

theorem turn_ray_pos_on_Icc {p o v a : P} {rmax r : ℝ} (hrmax : 0 < rmax)
    (hr0 : 0 ≤ r) (hr1 : r ≤ rmax)
    (h0 : 0 < turn p o a) (h1 : 0 < turn p (o + rmax • v) a) :
    0 < turn p (o + r • v) a := by
  have hlin0 := turn_ray_linear p o v a r
  have hlin1 := turn_ray_linear p o v a rmax
  let c := v 0 * (a 1 - p 1) - v 1 * (a 0 - p 0)
  have heq : turn p (o + r • v) a = ((rmax - r) / rmax) * turn p o a + (r / rmax) * turn p (o + rmax • v) a := by
    rw [hlin0, hlin1]
    field_simp [hrmax.ne']
    ring
  rw [heq]
  have hα : 0 ≤ (rmax - r) / rmax := div_nonneg (sub_nonneg.mpr hr1) hrmax.le
  have hβ : 0 ≤ r / rmax := div_nonneg hr0 hrmax.le
  rcases hr0.eq_or_lt with rfl | hpos
  · simp [hrmax.ne', h0]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hα h0.le) (mul_pos (div_pos hpos hrmax) h1)

theorem turn_ray_neg_on_Icc {p o v b : P} {rmax r : ℝ} (hrmax : 0 < rmax)
    (hr0 : 0 ≤ r) (hr1 : r ≤ rmax)
    (h0 : turn p o b < 0) (h1 : turn p (o + rmax • v) b < 0) :
    turn p (o + r • v) b < 0 := by
  have hlin0 := turn_ray_linear p o v b r
  have hlin1 := turn_ray_linear p o v b rmax
  have heq : turn p (o + r • v) b = ((rmax - r) / rmax) * turn p o b + (r / rmax) * turn p (o + rmax • v) b := by
    rw [hlin0, hlin1]
    field_simp [hrmax.ne']
    ring
  rw [heq]
  have hα : 0 ≤ (rmax - r) / rmax := div_nonneg (sub_nonneg.mpr hr1) hrmax.le
  rcases hr0.eq_or_lt with rfl | hpos
  · simp [hrmax.ne', h0]
  · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hα h0.le)
      (mul_neg_of_pos_of_neg (div_pos hpos hrmax) h1)

/-- Circle-arc closed far endpoint infinite-tail `Four` theorem:
    if `p, a, b, o` lie on `S(O, R)`, `a, b ∈ K`, `0 < ⟪o - O, v⟫`, `turn p a b < 0`,
    and the sign conditions hold at `r = 0` and `r = rmax`, then `Four K p (o + r • v)`
    holds for EVERY `r ∈ (0, rmax]` (covering all `l ≥ l_cut` with zero gap as `r → 0+`!). -/
theorem circle_four_ray_tail {K : Set P} {O p o v a b : P} {R rmax r : ℝ}
    (haK : a ∈ K) (hbK : b ∈ K)
    (hp : ‖p - O‖ ^ 2 = R ^ 2) (ho : ‖o - O‖ ^ 2 = R ^ 2)
    (ha : ‖a - O‖ ^ 2 = R ^ 2) (hb : ‖b - O‖ ^ 2 = R ^ 2)
    (hout : 0 < ⟪o - O, v⟫) (hrmax : 0 < rmax) (hr0 : 0 < r) (hr1 : r ≤ rmax)
    (htab : turn p a b < 0)
    (ha0 : 0 < turn p o a) (ha1 : 0 < turn p (o + rmax • v) a)
    (hb0 : turn p o b < 0) (hb1 : turn p (o + rmax • v) b < 0) :
    Four K p (o + r • v) := by
  refine ⟨a, haK, b, hbK,
    turn_ray_pos_on_Icc hrmax hr0.le hr1 ha0 ha1,
    turn_ray_neg_on_Icc hrmax hr0.le hr1 hb0 hb1, ?_⟩
  rw [inc_eq_turn_mul_circle_power hp ha hb]
  exact mul_neg_of_neg_of_pos htab (circle_outward_ray_power_pos ho hout hr0)

/-- Impossibility theorem for `l = ∞` on circle-arc seams:
    two distinct points `p ≠ q` on an empty circle `S(O, R)` of `K` can NEVER satisfy `Bracket K p q`.
    (Together with `not_four_on_empty_circle`, proves `l = ∞` on circle arcs must use `sameCircleArc` Spoke/tag.) -/
theorem not_bracket_on_empty_circle {K : Set P} {O p q : P} {R : ℝ}
    (hp : ‖p - O‖ ^ 2 = R ^ 2) (hq : ‖q - O‖ ^ 2 = R ^ 2)
    (hempty : ∀ z ∈ K, R ^ 2 ≤ ‖z - O‖ ^ 2) (hne : p ≠ q) :
    ¬ Bracket K p q := by
  intro hbrk
  have hnn : 0 < (1 : ℝ) + ‖O‖ := add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg O)
  have hval (x : P) : val 1 O x = ‖x - O‖ ^ 2 - ‖O‖ ^ 2 := by
    rw [norm_sub_sq_real]
    unfold val
    rw [real_inner_comm x O]
    ring
  have hsupp : ∃ s v, Support K p q s v := by
    refine normalize_contact zero_le_one hnn ?_ ?_
    · rw [hval p, hval q, hp, hq]
    · intro z hz
      rw [hval p, hval z, hp]
      linarith [hempty z hz]
  obtain ⟨s, v, supp⟩ := hsupp
  exact bracket_stop supp hne hbrk

-- ============================================================================
-- Section 4: C^2 Frenet Curve-to-TailCone Bridge & Unified Infinite-Tail Reduction
-- ============================================================================

/-- Unit-speed C^2 arclength curve segment starting at `o = γ 0` with Frenet frame `(τ, n)`
    and curvature bound `|κ s| ≤ Kmax` on `[0, Lwin]`. -/
structure CurveFrenet (o : P) (Lwin Kmax : ℝ) where
  γ : ℝ → P
  τ : ℝ → P
  n : ℝ → P
  κ : ℝ → ℝ
  h0 : γ 0 = o
  hLwin : 0 < Lwin
  hKmax : 0 ≤ Kmax
  hγ : ∀ s ∈ Icc 0 Lwin, HasDerivAt γ (τ s) s
  hτ : ∀ s ∈ Icc 0 Lwin, HasDerivAt τ (κ s • n s) s
  hn : ∀ s ∈ Icc 0 Lwin, HasDerivAt n (-(κ s) • τ s) s
  hτ_norm : ∀ s ∈ Icc 0 Lwin, ‖τ s‖ = 1
  hn_norm : ∀ s ∈ Icc 0 Lwin, ‖n s‖ = 1
  horth : ∀ s ∈ Icc 0 Lwin, ⟪τ s, n s⟫ = 0
  hκ_le : ∀ s ∈ Icc 0 Lwin, |κ s| ≤ Kmax

/-- Scalar helper: if `f 0 = 0` and `f' s ≤ g' s` on `[0, L]` with `g 0 = 0`, then `f L ≤ g L`. -/
theorem le_of_deriv_le_Icc {f g : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (h0 : f 0 ≤ g 0)
    (hd : ∀ s ∈ Icc 0 L, ∃ df dg, HasDerivAt f df s ∧ HasDerivAt g dg s ∧ df ≤ dg) :
    f L ≤ g L := by
  let h : ℝ → ℝ := fun s => g s - f s
  have hcont : ContinuousOn h (Icc 0 L) := fun s hs => by
    obtain ⟨df, dg, hdf, hdg, _⟩ := hd s hs
    exact (hdg.sub hdf).continuousAt.continuousWithinAt
  have hmono : MonotoneOn h (Icc 0 L) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 L) hcont
    · intro s hs
      obtain ⟨df, dg, hdf, hdg, _⟩ := hd s (interior_subset hs)
      exact (hdg.sub hdf).differentiableAt.differentiableWithinAt
    · intro s hs
      obtain ⟨df, dg, hdf, hdg, hle⟩ := hd s (interior_subset hs)
      have hdh : HasDerivAt h (dg - df) s := hdg.sub hdf
      rw [hdh.deriv]
      linarith
  have := hmono (left_mem_Icc.mpr hL) (right_mem_Icc.mpr hL) hL
  dsimp [h] at this
  linarith

/-- Vector norm difference bound from derivative norm bound on `[0, L]`. -/
theorem norm_sub_le_of_deriv_norm_le {F : ℝ → P} {M : ℝ} {L : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hd : ∀ s ∈ Icc 0 L, ∃ d, HasDerivAt F d s ∧ ‖d‖ ≤ M) :
    ‖F L - F 0‖ ≤ M * L := by
  by_cases hz : F L - F 0 = 0
  · rw [hz, norm_zero]; exact mul_nonneg hM hL
  · have hpos : 0 < ‖F L - F 0‖ := norm_pos_iff.mpr hz
    let u : P := (‖F L - F 0‖⁻¹) • (F L - F 0)
    have hu : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    have hle := le_of_deriv_le_Icc (f := fun s => ⟪u, F s - F 0⟫) (g := fun s => M * s) hL
      (by simp) (by
        intro s hs
        obtain ⟨d, hFd, hnd⟩ := hd s hs
        refine ⟨⟪u, d⟫, M, ?_, ?_, ?_⟩
        · simpa using (hasDerivAt_const s u).inner ℝ (hFd.sub_const (F 0))
        · simpa using (hasDerivAt_id' s).const_mul M
        · calc ⟪u, d⟫ ≤ ‖u‖ * ‖d‖ := real_inner_le_norm u d
          _ = ‖d‖ := by rw [hu, one_mul]
          _ ≤ M := hnd)
    have heq : ⟪u, F L - F 0⟫ = ‖F L - F 0‖ := by
      dsimp [u]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [hpos.ne']
    linarith

/-- Frenet bound 1: `‖τ s - τ 0‖ ≤ Kmax * s`. -/
theorem CurveFrenet.norm_τ_sub_le {o : P} {Lwin Kmax : ℝ} (C : CurveFrenet o Lwin Kmax)
    {s : ℝ} (hs : s ∈ Icc 0 Lwin) :
    ‖C.τ s - C.τ 0‖ ≤ Kmax * s := by
  refine norm_sub_le_of_deriv_norm_le hs.1 C.hKmax ?_
  intro r hr
  have hr' : r ∈ Icc 0 Lwin := ⟨hr.1, hr.2.trans hs.2⟩
  refine ⟨C.κ r • C.n r, C.hτ r hr', ?_⟩
  rw [norm_smul, Real.norm_eq_abs, C.hn_norm r hr', mul_one]
  exact C.hκ_le r hr'

/-- Frenet bound 2: `‖n L - n 0‖ ≤ Kmax * L`. -/
theorem CurveFrenet.norm_n_sub_le {o : P} {Lwin Kmax : ℝ} (C : CurveFrenet o Lwin Kmax)
    {L : ℝ} (hL : L ∈ Icc 0 Lwin) :
    ‖C.n L - C.n 0‖ ≤ Kmax * L := by
  refine norm_sub_le_of_deriv_norm_le hL.1 C.hKmax ?_
  intro r hr
  have hr' : r ∈ Icc 0 Lwin := ⟨hr.1, hr.2.trans hL.2⟩
  refine ⟨-(C.κ r) • C.τ r, C.hn r hr', ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_neg, C.hτ_norm r hr', mul_one]
  exact C.hκ_le r hr'

/-- Frenet bound 3: `‖γ L - o‖ ≤ L` (chord ≤ arclength). -/
theorem CurveFrenet.norm_chord_le {o : P} {Lwin Kmax : ℝ} (C : CurveFrenet o Lwin Kmax)
    {L : ℝ} (hL : L ∈ Icc 0 Lwin) :
    ‖C.γ L - o‖ ≤ L := by
  have h := norm_sub_le_of_deriv_norm_le (F := C.γ) (M := 1) hL.1 zero_le_one (by
    intro r hr
    have hr' : r ∈ Icc 0 Lwin := ⟨hr.1, hr.2.trans hL.2⟩
    exact ⟨C.τ r, C.hγ r hr', (C.hτ_norm r hr').le⟩)
  rw [C.h0] at h
  linarith

/-- Frenet bound 4: `‖(γ L - o) - L • τ 0‖ ≤ (Kmax / 2) * L^2`. -/
theorem CurveFrenet.norm_chord_sub_tangent_le {o : P} {Lwin Kmax : ℝ} (C : CurveFrenet o Lwin Kmax)
    {L : ℝ} (hL : L ∈ Icc 0 Lwin) :
    ‖(C.γ L - o) - L • C.τ 0‖ ≤ (Kmax / 2) * L ^ 2 := by
  let E : ℝ → P := fun s => (C.γ s - o) - s • C.τ 0
  have hE0 : E 0 = 0 := by dsimp [E]; rw [C.h0]; simp
  change ‖E L‖ ≤ (Kmax / 2) * L ^ 2
  by_cases hz : E L = 0
  · rw [hz, norm_zero]; exact mul_nonneg (div_nonneg C.hKmax zero_le_two) (sq_nonneg L)
  · have hpos : 0 < ‖E L‖ := norm_pos_iff.mpr hz
    let u : P := (‖E L‖⁻¹) • E L
    have hu : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    have hle := le_of_deriv_le_Icc (f := fun s => ⟪u, E s⟫) (g := fun s => (Kmax / 2) * s ^ 2) hL.1
      (by simp [hE0]) (by
        intro s hs
        have hs' : s ∈ Icc 0 Lwin := ⟨hs.1, hs.2.trans hL.2⟩
        have h1 : HasDerivAt (fun x => C.γ x - o) (C.τ s) s := (C.hγ s hs').sub_const o
        have h2 : HasDerivAt (fun x : ℝ => x • C.τ 0) (C.τ 0) s := by
          simpa using (hasDerivAt_id' s).smul_const (C.τ 0)
        have hEs : HasDerivAt E (C.τ s - C.τ 0) s := h1.sub h2
        refine ⟨⟪u, C.τ s - C.τ 0⟫, Kmax * s, ?_, ?_, ?_⟩
        · simpa using (hasDerivAt_const s u).inner ℝ hEs
        · have hdg := ((hasDerivAt_id' s).pow 2).const_mul (Kmax / 2)
          convert hdg using 1; ring
        · calc ⟪u, C.τ s - C.τ 0⟫ ≤ ‖u‖ * ‖C.τ s - C.τ 0‖ := real_inner_le_norm u _
          _ = ‖C.τ s - C.τ 0‖ := by rw [hu, one_mul]
          _ ≤ Kmax * s := C.norm_τ_sub_le hs')
    have heq : ⟪u, E L⟫ = ‖E L‖ := by
      dsimp [u]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [hpos.ne']
    linarith

/-- Frenet bound 5: `|⟪n L, γ L - o⟫| ≤ (Kmax / 2) * L^2`. -/
theorem CurveFrenet.abs_inner_n_chord_le {o : P} {Lwin Kmax : ℝ} (C : CurveFrenet o Lwin Kmax)
    {L : ℝ} (hL : L ∈ Icc 0 Lwin) :
    |⟪C.n L, C.γ L - o⟫| ≤ (Kmax / 2) * L ^ 2 := by
  have hsub_d : ∀ r : ℝ, HasDerivAt (fun x : ℝ => L - x) (-1) r := by
    intro r
    have h1 := (hasDerivAt_const r L).sub (hasDerivAt_id' r)
    convert h1 using 1
    ring
  have hτ_inner : ∀ s ∈ Icc 0 L, |⟪C.n L, C.τ s⟫| ≤ Kmax * (L - s) := by
    intro s hs
    have hupper : ⟪C.n L, C.τ s⟫ ≤ Kmax * (L - s) := by
      let f : ℝ → ℝ := fun r => ⟪C.n L, C.τ (L - r)⟫
      have hf0 : f 0 = 0 := by
        dsimp [f]; rw [sub_zero, real_inner_comm]; exact C.horth L hL
      have hle := le_of_deriv_le_Icc (f := f) (g := fun r => Kmax * r) (sub_nonneg.mpr hs.2)
        (by rw [hf0]; simp) (by
          intro r hr
          have hLr : L - r ∈ Icc 0 Lwin := ⟨by linarith [hr.2, hs.1], by linarith [hr.1, hL.2]⟩
          have hcomp : HasDerivAt (fun x => C.τ (L - x)) (-(C.κ (L - r) • C.n (L - r))) r := by
            have h2 := HasDerivAt.scomp r (C.hτ (L - r) hLr) (hsub_d r)
            convert h2 using 1
            · rfl
            · simp
          refine ⟨⟪C.n L, -(C.κ (L - r) • C.n (L - r))⟫, Kmax, ?_, ?_, ?_⟩
          · simpa [f] using (hasDerivAt_const r (C.n L)).inner ℝ hcomp
          · simpa using (hasDerivAt_id' r).const_mul Kmax
          · calc ⟪C.n L, -(C.κ (L - r) • C.n (L - r))⟫
                ≤ ‖C.n L‖ * ‖-(C.κ (L - r) • C.n (L - r))‖ := real_inner_le_norm _ _
            _ = |C.κ (L - r)| := by
                rw [C.hn_norm L hL, one_mul, norm_neg, norm_smul, Real.norm_eq_abs,
                  C.hn_norm (L - r) hLr, mul_one]
            _ ≤ Kmax := C.hκ_le (L - r) hLr)
      simpa [f, sub_sub_cancel] using hle
    have hlower : -(Kmax * (L - s)) ≤ ⟪C.n L, C.τ s⟫ := by
      let f : ℝ → ℝ := fun r => ⟪-(C.n L), C.τ (L - r)⟫
      have hf0 : f 0 = 0 := by
        dsimp [f]; rw [sub_zero, inner_neg_left, real_inner_comm, C.horth L hL, neg_zero]
      have hle := le_of_deriv_le_Icc (f := f) (g := fun r => Kmax * r) (sub_nonneg.mpr hs.2)
        (by rw [hf0]; simp) (by
          intro r hr
          have hLr : L - r ∈ Icc 0 Lwin := ⟨by linarith [hr.2, hs.1], by linarith [hr.1, hL.2]⟩
          have hcomp : HasDerivAt (fun x => C.τ (L - x)) (-(C.κ (L - r) • C.n (L - r))) r := by
            have h2 := HasDerivAt.scomp r (C.hτ (L - r) hLr) (hsub_d r)
            convert h2 using 1
            · rfl
            · simp
          refine ⟨⟪-(C.n L), -(C.κ (L - r) • C.n (L - r))⟫, Kmax, ?_, ?_, ?_⟩
          · simpa [f] using (hasDerivAt_const r (-(C.n L))).inner ℝ hcomp
          · simpa using (hasDerivAt_id' r).const_mul Kmax
          · rw [inner_neg_left, inner_neg_right, neg_neg]
            calc ⟪C.n L, C.κ (L - r) • C.n (L - r)⟫
                ≤ ‖C.n L‖ * ‖C.κ (L - r) • C.n (L - r)‖ := real_inner_le_norm _ _
            _ = |C.κ (L - r)| := by
                rw [C.hn_norm L hL, one_mul, norm_smul, Real.norm_eq_abs,
                  C.hn_norm (L - r) hLr, mul_one]
            _ ≤ Kmax := C.hκ_le (L - r) hLr)
      dsimp [f] at hle
      rw [sub_sub_cancel, inner_neg_left] at hle
      linarith
    exact abs_le.mpr ⟨hlower, hupper⟩
  have hpos_bd : ⟪C.n L, C.γ L - o⟫ ≤ (Kmax / 2) * L ^ 2 := by
    let F : ℝ → ℝ := fun r => ⟪C.n L, C.γ L - C.γ (L - r)⟫
    have hle := le_of_deriv_le_Icc (f := F) (g := fun r => (Kmax / 2) * r ^ 2) hL.1
      (by simp [F]) (by
        intro r hr
        have hLr : L - r ∈ Icc 0 Lwin := ⟨by linarith [hr.2], by linarith [hr.1, hL.2]⟩
        have hLrL : L - r ∈ Icc 0 L := ⟨by linarith [hr.2], by linarith [hr.1]⟩
        have hcomp : HasDerivAt (fun x => C.γ L - C.γ (L - x)) (C.τ (L - r)) r := by
          have h2 : HasDerivAt (fun x => C.γ (L - x)) (-(C.τ (L - r))) r := by
            have h2' := HasDerivAt.scomp r (C.hγ (L - r) hLr) (hsub_d r)
            convert h2' using 1
            · rfl
            · simp
          have h3 := h2.const_sub (C.γ L)
          convert h3 using 1
          simp
        refine ⟨⟪C.n L, C.τ (L - r)⟫, Kmax * r, ?_, ?_, ?_⟩
        · simpa [F] using (hasDerivAt_const r (C.n L)).inner ℝ hcomp
        · have hdg := ((hasDerivAt_id' r).pow 2).const_mul (Kmax / 2)
          convert hdg using 1; ring
        · have hti := (abs_le.mp (hτ_inner (L - r) hLrL)).2
          linarith)
    dsimp [F] at hle
    rw [sub_self, C.h0] at hle
    exact hle
  have hneg_bd : -((Kmax / 2) * L ^ 2) ≤ ⟪C.n L, C.γ L - o⟫ := by
    let F : ℝ → ℝ := fun r => ⟪-(C.n L), C.γ L - C.γ (L - r)⟫
    have hle := le_of_deriv_le_Icc (f := F) (g := fun r => (Kmax / 2) * r ^ 2) hL.1
      (by simp [F]) (by
        intro r hr
        have hLr : L - r ∈ Icc 0 Lwin := ⟨by linarith [hr.2], by linarith [hr.1, hL.2]⟩
        have hLrL : L - r ∈ Icc 0 L := ⟨by linarith [hr.2], by linarith [hr.1]⟩
        have hcomp : HasDerivAt (fun x => C.γ L - C.γ (L - x)) (C.τ (L - r)) r := by
          have h2 : HasDerivAt (fun x => C.γ (L - x)) (-(C.τ (L - r))) r := by
            have h2' := HasDerivAt.scomp r (C.hγ (L - r) hLr) (hsub_d r)
            convert h2' using 1
            · rfl
            · simp
          have h3 := h2.const_sub (C.γ L)
          convert h3 using 1
          simp
        refine ⟨⟪-(C.n L), C.τ (L - r)⟫, Kmax * r, ?_, ?_, ?_⟩
        · simpa [F] using (hasDerivAt_const r (-(C.n L))).inner ℝ hcomp
        · have hdg := ((hasDerivAt_id' r).pow 2).const_mul (Kmax / 2)
          convert hdg using 1; ring
        · rw [inner_neg_left]
          have hti := (abs_le.mp (hτ_inner (L - r) hLrL)).1
          linarith)
    dsimp [F] at hle
    rw [sub_self, C.h0, inner_neg_left] at hle
    linarith
  exact abs_le.mpr ⟨hneg_bd, hpos_bd⟩

/-- UNIFIED INFINITE-TAIL REDUCTION THEOREM (`TailCone` + `Corner` + `RowExpand` end-to-end!):
    On the tip window `L ∈ (0, Lwin]` where `Kmax * Lwin ≤ 0.001`, for EVERY tail ray index
    `l ≥ l_tail` (with `l_tail ≥ 1` so `R(l-1) ∈ K` exists and tail slope `σ_tail` is constant),
    either `|h (R l) - h (γ L)| < dist (γ L) (R l)` (when `L ≤ 1.1 * r_l`, via `near_label`)
    or `Bracket K (γ L) (R l)` (when `1.1 * r_l ≤ L`, via `row_expand_far_bracket` using
    witnesses `o ∈ K` and `R(l-1) ∈ K`). Hence `Passed K tag h (γ L) (R l)` holds for ALL
    `L ∈ (0, Lwin]` and ALL `l ≥ l_tail` with zero gaps! -/
theorem tail_cone_unified_passed {K : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {o v : P} {Lwin Kmax w b σ_tail : ℝ} {l_tail : ℕ}
    (C : CurveFrenet o Lwin Kmax)
    (hv : ‖v‖ = 1) (hw : 0 < w) (hb2 : b ^ 2 = 1) (hltail : 1 ≤ l_tail)
    (hoK : o ∈ K)
    (hRmem : ∀ l : ℕ, l_tail ≤ l → o + (w * (1.18 : ℝ) ^ (-((l - 1 : ℕ) : ℤ))) • v ∈ K)
    (hreg : ∀ L ∈ Ioc 0 Lwin, NormalAt K (C.γ L) (C.n L))
    (hlabC : ∀ L ∈ Ioc 0 Lwin, h (C.γ L) = h o + b * L)
    (hlabR : ∀ l : ℕ, l_tail ≤ l →
      h (o + (w * (1.18 : ℝ) ^ (-(l : ℤ))) • v) = h o + (w * (1.18 : ℝ) ^ (-(l : ℤ))) * σ_tail)
    (he : Kmax * Lwin ≤ 0.001)
    (hsi : 0.701 ≤ ⟪C.n 0, v⟫)
    (hm1 : 0.004 ≤ 1 - (b * σ_tail) ^ 2)
    (hm2 : 0.004 ≤ 1 - (b * σ_tail) ^ 2 - 2 * 1.1 * (⟪C.τ 0, v⟫ - b * σ_tail)) :
    ∀ L ∈ Ioc 0 Lwin, ∀ l : ℕ, l_tail ≤ l →
      Passed K tag h (C.γ L) (o + (w * (1.18 : ℝ) ^ (-(l : ℤ))) • v) := by
  intro L hL l hl
  have hLpos : 0 < L := hL.1
  have hLIcc : L ∈ Icc 0 Lwin := ⟨hLpos.le, hL.2⟩
  let rl : ℝ := w * (1.18 : ℝ) ^ (-(l : ℤ))
  have h118pos : (0 : ℝ) < (1.18 : ℝ) := by norm_num
  have hrlpos : 0 < rl := mul_pos hw (zpow_pos h118pos _)
  let P0 : P := L⁻¹ • (C.γ L - o)
  have hγL : C.γ L = o + L • P0 := by
    dsimp [P0]
    rw [smul_smul, mul_inv_cancel₀ hLpos.ne', one_smul]
    module
  have hKL : Kmax * L ≤ 0.001 := by
    have := mul_le_mul_of_nonneg_left hL.2 C.hKmax
    linarith
  -- 1. Normal alignment: 0.7 ≤ ⟪n L, v⟫
  have ha : 0.7 ≤ ⟪C.n L, v⟫ := by
    have hdiff : |⟪C.n L - C.n 0, v⟫| ≤ Kmax * L := by
      calc |⟪C.n L - C.n 0, v⟫| ≤ ‖C.n L - C.n 0‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ = ‖C.n L - C.n 0‖ := by rw [hv, mul_one]
      _ ≤ Kmax * L := C.norm_n_sub_le hLIcc
    rw [inner_sub_left] at hdiff
    linarith [(abs_le.mp hdiff).1]
  -- 2. Chord-normal sag: |⟪n L, P0⟫| ≤ 0.0005
  have hb_bd : |⟪C.n L, P0⟫| ≤ 0.0005 := by
    dsimp [P0]
    rw [real_inner_smul_right, abs_mul, abs_of_pos (inv_pos.mpr hLpos)]
    have h1 := C.abs_inner_n_chord_le hLIcc
    have h2 : L⁻¹ * ((Kmax / 2) * L ^ 2) = (Kmax * L) / 2 := by
      field_simp [hLpos.ne']
    have h3 : L⁻¹ * |⟪C.n L, C.γ L - o⟫| ≤ L⁻¹ * ((Kmax / 2) * L ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hLpos).le
    linarith
  -- 3. Tangent deviation: ‖P0 - τ 0‖ ≤ 0.0005
  have hP0_dev : ‖P0 - C.τ 0‖ ≤ 0.0005 := by
    have hsub : P0 - C.τ 0 = L⁻¹ • ((C.γ L - o) - L • C.τ 0) := by
      dsimp [P0]
      symm
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hLpos.ne', one_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hLpos)]
    have h1 := C.norm_chord_sub_tangent_le hLIcc
    have h2 : L⁻¹ * ((Kmax / 2) * L ^ 2) = (Kmax * L) / 2 := by
      field_simp [hLpos.ne']
    have h3 : L⁻¹ * ‖(C.γ L - o) - L • C.τ 0‖ ≤ L⁻¹ * ((Kmax / 2) * L ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hLpos).le
    linarith
  -- 4. Unit chord lower bound: 0.999 ≤ ‖P0‖^2
  have hc : 0.999 ≤ ‖P0‖ ^ 2 := by
    have htri : ‖C.τ 0‖ - ‖P0 - C.τ 0‖ ≤ ‖P0‖ := by
      have h1 := norm_sub_norm_le (C.τ 0) P0
      rw [norm_sub_rev] at h1
      linarith
    rw [C.hτ_norm 0 (left_mem_Icc.mpr C.hLwin.le)] at htri
    nlinarith
  -- 5. Upper bound |⟪P0, v⟫| ≤ 1 and ⟪P0, v⟫ ≤ ⟪τ 0, v⟫ + 0.0005
  have hP0_le1 : ‖P0‖ ≤ 1 := by
    dsimp [P0]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hLpos)]
    have h1 := C.norm_chord_le hLIcc
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hLpos).le
    rwa [inv_mul_cancel₀ hLpos.ne'] at h2
  have hd : |⟪P0, v⟫| ≤ 1 := by
    calc |⟪P0, v⟫| ≤ ‖P0‖ * ‖v‖ := abs_real_inner_le_norm P0 v
    _ = ‖P0‖ := by rw [hv, mul_one]
    _ ≤ 1 := hP0_le1
  have hP0v_le : ⟪P0, v⟫ ≤ ⟪C.τ 0, v⟫ + 0.0005 := by
    have hdiff : ⟪P0 - C.τ 0, v⟫ ≤ 0.0005 := by
      calc ⟪P0 - C.τ 0, v⟫ ≤ ‖P0 - C.τ 0‖ * ‖v‖ := real_inner_le_norm _ _
      _ = ‖P0 - C.τ 0‖ := by rw [hv, mul_one]
      _ ≤ 0.0005 := hP0_dev
    rw [inner_sub_left] at hdiff
    linarith
  -- Dichotomy at r_l / L ≤ 10/11  vs  L / r_l ≤ 1.1 (exact exhaustive partition!)
  by_cases hfar : rl / L ≤ 10 / 11
  · -- Far regime: Bracket K (γ L) (R l) via RowExpand.row_expand_far_bracket!
    right; right; right; right; right; right; left
    have hq_eq : o + rl • v = o + (L * (rl / L)) • v := by
      rw [mul_div_cancel₀ _ hLpos.ne']
    have hnext_eq : o + (L * (1.18 * (rl / L))) • v =
        o + (w * (1.18 : ℝ) ^ (-((l - 1 : ℕ) : ℤ))) • v := by
      congr 1; congr 1
      have hl1 : 1 ≤ l := le_trans hltail hl
      have hpow : (1.18 : ℝ) * (1.18 : ℝ) ^ (-(l : ℤ)) = (1.18 : ℝ) ^ (-((l - 1 : ℕ) : ℤ)) := by
        have : -((l - 1 : ℕ) : ℤ) = 1 + -(l : ℤ) := by omega
        rw [this, zpow_add₀ h118pos.ne', zpow_one]
      dsimp [rl]
      field_simp [hLpos.ne']
      linarith [congrArg (fun x => w * x) hpow]
    have hwK : o + (L * (1.18 * (rl / L))) • v ∈ K := by
      rw [hnext_eq]
      exact hRmem l hl
    rw [hγL, hq_eq]
    exact row_expand_far_bracket hv (hγL ▸ hreg L hL) hoK hwK hLpos
      ha hb_bd hc hd (div_pos hrlpos hLpos) hfar
  · -- Near regime: |h (R l) - h (γ L)| < dist (γ L) (R l) via Corner.near_label!
    left
    have hgt : 10 / 11 < rl / L := not_le.mp hfar
    let z : ℝ := L / rl
    have hz_lo : 0 ≤ z := (div_pos hLpos hrlpos).le
    have hz_hi : z ≤ 1.1 := by
      dsimp [z]
      rw [div_le_iff₀ hrlpos]
      have h1 := (lt_div_iff₀ hLpos).mp hgt
      linarith
    have hlab_sq : (h (o + rl • v) - h (C.γ L)) ^ 2 = rl ^ 2 * (z - b * σ_tail) ^ 2 := by
      rw [hlabR l hl, hlabC L hL]
      have h1 : (h o + rl * σ_tail) - (h o + b * L) = -(b * rl * (z - b * σ_tail)) := by
        dsimp [z]
        field_simp [hrlpos.ne']
        linear_combination -(rl * σ_tail) * hb2
      rw [h1]
      calc (-(b * rl * (z - b * σ_tail))) ^ 2
          = b ^ 2 * (rl ^ 2 * (z - b * σ_tail) ^ 2) := by ring
      _ = rl ^ 2 * (z - b * σ_tail) ^ 2 := by rw [hb2, one_mul]
    let c_n : ℝ := z ^ 2 * ‖P0‖ ^ 2
    let d_n : ℝ := z * ⟪P0, v⟫
    have hdist_sq : dist (C.γ L) (o + rl • v) ^ 2 = rl ^ 2 * (c_n + 1 - 2 * d_n) := by
      have hvec : C.γ L - (o + rl • v) = rl • (z • P0 - v) := by
        have h1 : rl • (z • P0) = L • P0 := by
          dsimp [z]
          rw [smul_smul, mul_div_cancel₀ _ hrlpos.ne']
        rw [hγL, smul_sub, h1]
        module
      rw [dist_eq_norm, hvec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow |z| ‖P0‖ 2, sq_abs, hv, one_pow,
        real_inner_smul_left]
      dsimp [c_n, d_n]
      ring
    have hc0 : 0.999 * z ^ 2 ≤ c_n := by
      dsimp [c_n]
      linarith [mul_le_mul_of_nonneg_right hc (sq_nonneg z)]
    have hd0 : d_n ≤ z * (⟪C.τ 0, v⟫ + 0.0005) := by
      dsimp [d_n]
      exact mul_le_mul_of_nonneg_left hP0v_le hz_lo
    exact (near_label hrlpos hlab_sq hdist_sq hz_lo hz_hi hc0 hd0 hm1 hm2).le

/-- Explicit counterexample showing `TailCone.far_ray` does NOT hold beyond `r ≤ 10/11`
    (e.g. at `r = 2`, the second inequality reverses), justifying why `TailCone` only applies
    in its verified validity domain. -/
theorem tail_cone_far_ray_fails_outside_domain :
    ¬ (numR 1 0 2 * denR 1 0 (1.18 * 2) < numR 1 0 (1.18 * 2) * denR 1 0 2) := by
  unfold numR denR
  norm_num

-- ============================================================================
-- Section 5: Similarity Invariance (`S^j` Even/Odd Copies & Left-Arm `yAxisMirror`)
-- ============================================================================

/-- `flip a b` preserves inner products when `a^2 = 1` and `b^2 = 1`. -/
theorem flip_inner_both {a b : ℝ} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (x y : P) :
    ⟪flip a b x, flip a b y⟫ = ⟪x, y⟫ := by
  simp only [dot2, flip, ↓reduceIte, Fin.isValue, one_ne_zero]
  linear_combination (x 0 * y 0) * ha + (x 1 * y 1) * hb

/-- `flip a b` is linear. -/
theorem flip_sub (a b : ℝ) (x y : P) : flip a b (x - y) = flip a b x - flip a b y := by
  apply PiLp.ext; intro i; fin_cases i <;> simp [flip, mul_sub]

theorem flip_add (a b : ℝ) (x y : P) : flip a b (x + y) = flip a b x + flip a b y := by
  apply PiLp.ext; intro i; fin_cases i <;> simp [flip, mul_add]

theorem flip_smul (a b c : ℝ) (x : P) : flip a b (c • x) = c • flip a b x := by
  apply PiLp.ext; intro i; fin_cases i <;> (simp [flip]; ring)

/-- `Similar` maps any `Tangent` vector to a `Tangent` vector (scaled by `g.k`). -/
theorem Similar.copy_tangent (g : Similar) {A B : Set P} {p u : P}
    (sub : ∀ z ∈ A, g.f z ∈ B) (ht : Tangent A p u) :
    Tangent B (g.f p) (g.k • flip g.a g.b u) := by
  obtain ⟨γ, x, rfl, hder, hmem⟩ := ht
  let L : P →L[ℝ] P := ContinuousLinearMap.mk
    { toFun := fun v => g.k • flip g.a g.b v
      map_add' := fun v w => by rw [flip_add, smul_add]
      map_smul' := fun c v => by rw [RingHom.id_apply, flip_smul, smul_comm] }
    (LinearMap.continuous_of_finiteDimensional _)
  have hgf : (fun t => g.f (γ t)) = (fun t => g.c + L (γ t)) := by
    funext t; rfl
  refine ⟨fun t => g.f (γ t), x, rfl, ?_, hmem.mono fun t ht => sub _ ht⟩
  rw [hgf]
  have h1 : HasDerivAt (fun t => L (γ t)) (L u) x := L.hasFDerivAt.comp_hasDerivAt x hder
  have h2 := h1.const_add g.c
  convert h2 using 1

/-- Negating a tangent vector still gives a valid `Tangent` (via `t ↦ γ (2x - t)`). -/
theorem Tangent.neg {K : Set P} {p u : P} (ht : Tangent K p u) : Tangent K p (-u) := by
  obtain ⟨γ, x, rfl, hder, hmem⟩ := ht
  let σ : ℝ → ℝ := fun t => 2 * x - t
  have hσx : σ x = x := by dsimp [σ]; ring
  have hσd : HasDerivAt σ (-1) x := by
    have h1 := (hasDerivAt_const x (2 * x)).sub (hasDerivAt_id' x)
    convert h1 using 1
    ring
  have hcomp : HasDerivAt (fun t => γ (σ t)) (-u) x := by
    have hder' : HasDerivAt γ u (σ x) := by rwa [hσx]
    have h2 := HasDerivAt.scomp x hder' hσd
    convert h2 using 1
    · rfl
    · simp
  have hcont : ContinuousAt σ x := hσd.continuousAt
  refine ⟨fun t => γ (σ t), x, by dsimp; rw [hσx], hcomp, ?_⟩
  exact hcont.eventually (hσx ▸ hmem)

/-- `Similar` preserves `NormalAt` for BOTH positive (`g.a * g.b = 1`) and reflection
    (`g.a * g.b = -1`) parities — covering both `S^j` and left-arm `yAxisMirror`! -/
theorem Similar.copy_normalAt (g : Similar) {A B : Set P} {p n : P}
    (sub : ∀ z ∈ A, g.f z ∈ B) (hreg : NormalAt A p n) :
    NormalAt B (g.f p) (flip g.a g.b n) := by
  obtain ⟨hnz, t, ht, ht0, ht1⟩ := hreg
  have hnz' : flip g.a g.b n ≠ 0 := by
    intro h0
    apply hnz
    have hnorm : ‖n‖ = 0 := by
      rw [← flip_norm g.ax g.byy n, h0, norm_zero]
    exact norm_eq_zero.mp hnorm
  have ht_img := g.copy_tangent sub ht
  have scale_tan : ∀ {q w : P} {c : ℝ}, c ≠ 0 → Tangent B q w → Tangent B q (c • w) := by
    intro q w c _ ⟨γ, x, hγx, hder, hmem⟩
    let ρ : ℝ → ℝ := fun s => x + c * (s - x)
    have hρx : ρ x = x := by dsimp [ρ]; ring
    have hρd : HasDerivAt ρ c x := by
      have h1 := ((hasDerivAt_id' x).sub_const x).const_mul c
      have h2 := (hasDerivAt_const x x).add h1
      convert h2 using 1
      ring
    have hder' : HasDerivAt γ w (ρ x) := by rwa [hρx]
    refine ⟨fun s => γ (ρ s), x, by dsimp; rw [hρx, hγx], ?_, hρd.continuousAt.eventually (hρx ▸ hmem)⟩
    have h2 := HasDerivAt.scomp x hder' hρd
    convert h2 using 1
    rfl
  have ht_unit : Tangent B (g.f p) (flip g.a g.b t) := by
    have h := scale_tan (inv_ne_zero g.pos.ne') ht_img
    rwa [smul_smul, inv_mul_cancel₀ g.pos.ne', one_smul] at h
  have hab : g.a * g.b = 1 ∨ g.a * g.b = -1 := by
    have hsq : (g.a * g.b) ^ 2 = 1 := by
      calc (g.a * g.b) ^ 2 = g.a ^ 2 * g.b ^ 2 := by ring
      _ = 1 * 1 := by rw [g.ax, g.byy]
      _ = 1 := one_mul 1
    exact sq_eq_one_iff.mp hsq
  refine ⟨hnz', ?_⟩
  rcases hab with hpos | hneg
  · have hEq : g.a = g.b := by linear_combination g.b * hpos - g.a * g.byy
    refine ⟨flip g.a g.b t, ht_unit, ?_, ?_⟩
    · simp only [flip, ↓reduceIte, Fin.isValue, one_ne_zero, ht0, hEq]; ring
    · simp only [flip, ↓reduceIte, Fin.isValue, one_ne_zero, ht1, hEq]
  · have hEq : g.a = -g.b := by linear_combination -(g.a * g.byy) + g.b * hneg
    refine ⟨-(flip g.a g.b t), ht_unit.neg, ?_, ?_⟩
    · simp only [PiLp.neg_apply, flip, ↓reduceIte, Fin.isValue, one_ne_zero, ht0, hEq]; ring
    · simp only [PiLp.neg_apply, flip, ↓reduceIte, Fin.isValue, one_ne_zero, ht1, hEq]; ring

/-- `Similar` preserves `Bracket` for BOTH even and odd parities! -/
theorem Similar.copy_bracket (g : Similar) {A B : Set P} {p q : P}
    (sub : ∀ z ∈ A, g.f z ∈ B) (hbrk : Bracket A p q) :
    Bracket B (g.f p) (g.f q) := by
  obtain ⟨n, hreg, hU, hL⟩ := hbrk
  have hdiff (x : P) : g.f x - g.f p = g.k • flip g.a g.b (x - p) := by
    simp only [Similar.f]
    rw [add_sub_add_left_eq_sub, ← smul_sub, flip_sub]
  have hinner (x : P) : ⟪flip g.a g.b n, g.f x - g.f p⟫ = g.k * ⟪n, x - p⟫ := by
    rw [hdiff, real_inner_smul_right, flip_inner_both g.ax g.byy]
  have hnorm (x : P) : ‖g.f x - g.f p‖ ^ 2 = g.k ^ 2 * ‖x - p‖ ^ 2 := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos g.pos, mul_pow, flip_norm g.ax g.byy]
  have hk3 : 0 < g.k ^ 3 := pow_pos g.pos 3
  refine ⟨flip g.a g.b n, g.copy_normalAt sub hreg, ?_, ?_⟩
  · rcases hU with hneg | ⟨a, ha, hlt⟩
    · left; rw [hinner]; exact mul_neg_of_pos_of_neg g.pos hneg
    · right; refine ⟨g.f a, sub a ha, ?_⟩
      rw [hinner q, hnorm a, hinner a, hnorm q]
      have := mul_lt_mul_of_pos_left hlt hk3
      linarith
  · rcases hL with hpos | ⟨b, hb, hlt⟩
    · left; rw [hinner]; exact mul_pos g.pos hpos
    · right; refine ⟨g.f b, sub b hb, ?_⟩
      rw [hinner b, hnorm q, hinner q, hnorm b]
      have := mul_lt_mul_of_pos_left hlt hk3
      linarith

/-- Unified `Similar` transport of all geometric `Passed` branches (`label`, `Four`, `Bracket`)
    — directly transfers Block `00` `pool`-witnessed certificates to Block `11` (all 6 pairs!)
    and right-arm certificates to left-arm `yAxisMirror`! -/
theorem Similar.copy_passed_geom (g : Similar) {A B : Set P}
    {tagB : P → P → Prop} {hA hB : P → ℝ} {p q : P}
    (sub : ∀ z ∈ A, g.f z ∈ B)
    (hscale : |hB (g.f q) - hB (g.f p)| = g.k * |hA q - hA p|)
    (hgeom : |hA q - hA p| ≤ dist p q ∨ Four A p q ∨ Four A q p ∨ Bracket A p q ∨ Bracket A q p) :
    Passed B tagB hB (g.f p) (g.f q) := by
  rcases hgeom with hlab | hf1 | hf2 | hb1 | hb2
  · left
    rw [hscale, g.scale]
    exact mul_le_mul_of_nonneg_left hlab g.pos.le
  · right; right; left
    exact g.copy_four sub hf1
  · right; right; right; left
    exact g.copy_four sub hf2
  · right; right; right; right; right; right; left
    exact g.copy_bracket sub hb1
  · right; right; right; right; right; right; right
    exact g.copy_bracket sub hb2

/-- Vertical-axis mirror `(x, y) ↦ (-x, y)` as a `Similar` instance (`k = 1, a = -1, b = 1`). -/
def yMirrorSim : Similar where
  c := 0
  k := 1
  a := -1
  b := 1
  pos := zero_lt_one
  ax := by norm_num
  byy := by norm_num

/-- Vertical-axis mirror preserves all geometric `Passed` certificates (`label`, `Four`, `Bracket`). -/
theorem yMirror_copy_passed_geom {A B : Set P} {tagB : P → P → Prop} {hA hB : P → ℝ} {p q : P}
    (sub : ∀ z ∈ A, yMirrorSim.f z ∈ B)
    (habs : |hB (yMirrorSim.f q) - hB (yMirrorSim.f p)| = |hA q - hA p|)
    (hgeom : |hA q - hA p| ≤ dist p q ∨ Four A p q ∨ Four A q p ∨ Bracket A p q ∨ Bracket A q p) :
    Passed B tagB hB (yMirrorSim.f p) (yMirrorSim.f q) :=
  yMirrorSim.copy_passed_geom sub (by simpa [yMirrorSim] using habs) hgeom

-- ============================================================================
-- Section 6: Gap-Free 1D Partition Soundness (Mirrors Replayer Leaf Chain Check)
-- ============================================================================

/-- Inductive adjacency predicate verifying a nonempty list of closed 1D intervals `[a_k, b_k]`
    forms an exact gap-free chain covering `[lo, hi]`. -/
def ValidChain1D : ℝ → ℝ → List (ℝ × ℝ) → Prop
  | _, _, [] => False
  | lo, hi, [(a, b)] => a = lo ∧ a ≤ b ∧ b = hi
  | lo, hi, (a, b) :: seg :: rest => a = lo ∧ a ≤ b ∧ ValidChain1D b hi (seg :: rest)

/-- Soundness of exact 1D interval partition: if a property `Q` holds on every leaf `[a, b]`
    of a `ValidChain1D lo hi L`, then `Q` holds at every point `t ∈ [lo, hi]`. -/
theorem validChain1D_sound {Q : ℝ → Prop} :
    ∀ {lo hi : ℝ} {L : List (ℝ × ℝ)},
      ValidChain1D lo hi L →
      (∀ seg ∈ L, ∀ t ∈ Icc seg.1 seg.2, Q t) →
      ∀ t ∈ Icc lo hi, Q t
  | _, _, [], hvalid, _, _, _ => False.elim hvalid
  | lo, hi, [(a, b)], ⟨ha, _, hb⟩, hQ, t, ht => by
      subst ha; subst hb
      exact hQ (a, b) (by simp) t ht
  | lo, hi, (a, b) :: seg :: rest, ⟨ha, hab, hrest⟩, hQ, t, ht => by
      subst ha
      rcases le_total t b with htb | hbt
      · exact hQ (a, b) (by simp) t ⟨ht.1, htb⟩
      · exact validChain1D_sound hrest (fun s hs => hQ s (List.mem_cons_of_mem _ hs)) t ⟨hbt, ht.2⟩

/-- End-to-end seam assembly theorem: combines
    1. closed seam endpoint `t = 0` (`|σ_l| ≤ 1`),
    2. tip window `t ∈ (0, u_win]` vs infinite tail `l ≥ l_tail` (via `TailCone`),
    3. outer window `t ∈ [u_win, t_hi]` vs `l ≥ l_tail` (via 1D chain partition),
    4. finite ray indices `l < l_tail` over entire `[0, t_hi]` (via 1D chain partition),
    into `∀ t ∈ [0, t_hi], ∀ l : ℕ, Passed K tag h (γ t) (R l)`! -/
theorem seam_full_nat_passed {K : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {γ : ℝ → P} {R : ℕ → P} {u_win t_hi : ℝ} {l_tail : ℕ}
    (hseam : ∀ l : ℕ, Passed K tag h (γ 0) (R l))
    (hfin : ∀ l : ℕ, l < l_tail → ∀ t ∈ Icc 0 t_hi, Passed K tag h (γ t) (R l))
    (htip : ∀ l : ℕ, l_tail ≤ l → ∀ t ∈ Ioc 0 u_win, Passed K tag h (γ t) (R l))
    (houter : ∀ l : ℕ, l_tail ≤ l → ∀ t ∈ Icc u_win t_hi, Passed K tag h (γ t) (R l)) :
    ∀ t ∈ Icc 0 t_hi, ∀ l : ℕ, Passed K tag h (γ t) (R l) := by
  intro t ht l
  by_cases hlt : l < l_tail
  · exact hfin l hlt t ht
  · have hge : l_tail ≤ l := Nat.le_of_not_lt hlt
    rcases ht.1.eq_or_lt with rfl | htpos
    · exact hseam l
    · rcases le_total t u_win with hle | hge_u
      · exact htip l hge t ⟨htpos, hle⟩
      · exact houter l hge t ⟨hge_u, ht.2⟩

-- ============================================================================
-- Axiom Audits (ALL must be subset of [propext, Classical.choice, Quot.sound])
-- ============================================================================

#print axioms seam_base_ray_label_le
#print axioms seam_base_ray_label_lt
#print axioms seam_base_ray_passed
#print axioms label_interval_of_endpoints
#print axioms inner_chord_le_arclength
#print axioms chord_le_arclength_of_unit_speed
#print axioms label_interval_passed_of_unit_speed
#print axioms same_ray_bracket_identity
#print axioms same_ray_upper_lt_of_gt
#print axioms same_ray_upper_lt_of_lt
#print axioms same_ray_base_lower_lt
#print axioms bracket_of_same_ray_tail
#print axioms inc_eq_turn_mul_circle_power
#print axioms circle_outward_ray_power_pos
#print axioms turn_ray_linear
#print axioms turn_ray_pos_on_Icc
#print axioms turn_ray_neg_on_Icc
#print axioms circle_four_ray_tail
#print axioms not_bracket_on_empty_circle
#print axioms CurveFrenet.norm_τ_sub_le
#print axioms CurveFrenet.norm_n_sub_le
#print axioms CurveFrenet.norm_chord_le
#print axioms CurveFrenet.norm_chord_sub_tangent_le
#print axioms CurveFrenet.abs_inner_n_chord_le
#print axioms tail_cone_unified_passed
#print axioms tail_cone_far_ray_fails_outside_domain
#print axioms Similar.copy_tangent
#print axioms Similar.copy_normalAt
#print axioms Similar.copy_bracket
#print axioms Similar.copy_passed_geom
#print axioms yMirror_copy_passed_geom
#print axioms validChain1D_sound
#print axioms seam_full_nat_passed

end
end DT
