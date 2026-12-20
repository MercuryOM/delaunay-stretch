import Verify
import CoverageLedger
import Spoke
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lean12A: Reusable Kernel Theorems for Block `00` Non-Adjacent Arc Pairs

This module provides reusable, fully kernel-checked Lean 4 theorems supporting all
five elimination mechanisms used to close the 27 `00` non-adjacent arc pairs
(`A.csv`) without assuming unverified `Cross` edges or target conclusions:

1. **Shifted-Form `Four` Equivalence (R8 Item 4)**:
   Proves `inc p q a b = turn p q a * ⟪b - p, b - q⟫ - turn p q b * ⟪a - p, a - q⟫`
   and `turn p q a = det2 (q - p) (a - p) = det2 (q - p) (a - q)`, directly justifying
   wrapping-free Arb `Four` verification (`four_of_shifted_cross`).

2. **Circle-Crossing ⇒ Unconditional Pure `Four` (No Empty-Circle or `Spokes` Needed!)**:
   Proves the exact circle-power identity for `inc p q a b`, yielding:
   - `four_of_circle_cuts`: if `a, b ∈ K` lie on/inside ANY circle `C`, `p, q` lie
     on/outside `C` with at least one strictly outside, and `Crosses p q a b`,
     then `DT.Four K p q` holds unconditionally (zero `Spokes`/`Mesh` dependency!).
   - `four_of_circle_three_points`: if `p, a, b ∈ ∂C` and `q` is strictly outside `C`,
     then signed `turn` conditions yield `DT.Four K p q` directly.

3. **Gate One-Sided Derivative Label Safety**:
   Proves that at an exact gate equality `|h q0 - h p0| = dist p0 q0 > 0`,
   uniform one-sided directional derivative margins along two `C¹` curves imply
   `|h2 v - h1 u| ≤ dist (γ1 u) (γ2 v)` on the entire closed corner box `[0, δ1] × [0, δ2]`.

4. **Gate Protection-Ray `Four` Theorem**:
   Proves that for any geometric ray `p0 + (w * ρ^(-l)) • eR ∈ K` (`ρ > 1`),
   every scale `s1 > 0` with `λ * ρ * s1 ≤ w` hits a ray point in `[λ s1, λ ρ s1]`,
   and the scale-invariant `s1`-factored inequalities yield `DT.Four K p q`.

5. **Complete Corner Bridges to `DT.Passed` & Exact 27-Pair Alignment with `CoverageLedger`**.
-/

open Set
open scoped RealInnerProductSpace

namespace DT
namespace Lean12A
noncomputable section

/-! ## 1. Shifted-Form `Four` Equivalence (R8 Item 4) -/

/-- 2D determinant `det2 u v = u₀ v₁ - u₁ v₀`. -/
def det2 (u v : P) : ℝ := u 0 * v 1 - u 1 * v 0

theorem turn_eq_det2_left (p q a : P) :
    turn p q a = det2 (q - p) (a - p) := by
  simp [turn, det2, PiLp.sub_apply]

theorem turn_eq_det2_right (p q a : P) :
    turn p q a = det2 (q - p) (a - q) := by
  simp [turn, det2, PiLp.sub_apply]
  ring

theorem turn_endpoint_shift_q (p q q0 : P) :
    turn p q q0 = det2 (q - q0) (q0 - p) := by
  simp [turn, det2, PiLp.sub_apply]
  ring

theorem turn_endpoint_shift_p (p q p0 : P) :
    turn p q p0 = det2 (q - p0) (p0 - p) := by
  simp [turn, det2, PiLp.sub_apply]
  ring

/-- Exact algebraic equivalence between `DT.inc` and R8 Item 4's shifted inner-product form. -/
theorem inc_eq_shifted_cross (p q a b : P) :
    inc p q a b =
      turn p q a * ⟪b - p, b - q⟫ - turn p q b * ⟪a - p, a - q⟫ := by
  simp only [inc, turn, dot2, norm2, PiLp.sub_apply]
  ring

/-- R8 Item 4 positive-orientation shifted criterion implies `DT.Four K p q`. -/
theorem four_of_shifted_cross {K : Set P} {p q a b : P}
    (ha : a ∈ K) (hb : b ∈ K)
    (hX : 0 < turn p q a) (hY : turn p q b < 0)
    (hinc : turn p q a * ⟪b - p, b - q⟫ < turn p q b * ⟪a - p, a - q⟫) :
    Four K p q := by
  refine ⟨a, ha, b, hb, hX, hY, ?_⟩
  rw [inc_eq_shifted_cross]
  linarith

/-- Swapped-orientation shifted criterion (`X < 0`, `Y > 0`) also implies `DT.Four K p q`
    (by swapping witness roles `(b, a)`). -/
theorem four_of_shifted_cross_swap {K : Set P} {p q a b : P}
    (ha : a ∈ K) (hb : b ∈ K)
    (hX : turn p q a < 0) (hY : 0 < turn p q b)
    (hinc : turn p q b * ⟪a - p, a - q⟫ < turn p q a * ⟪b - p, b - q⟫) :
    Four K p q :=
  four_of_shifted_cross hb ha hY hX hinc

/-- Direct bridge from shifted-form `Four` to `DT.Passed`. -/
theorem passed_of_shifted_cross {K : Set P} {tag : P → P → Prop} {h : P → ℝ} {p q a b : P}
    (ha : a ∈ K) (hb : b ∈ K)
    (hcond : (0 < turn p q a ∧ turn p q b < 0 ∧
                turn p q a * ⟪b - p, b - q⟫ < turn p q b * ⟪a - p, a - q⟫) ∨
             (turn p q a < 0 ∧ 0 < turn p q b ∧
                turn p q b * ⟪a - p, a - q⟫ < turn p q a * ⟪b - p, b - q⟫)) :
    Passed K tag h p q := by
  rcases hcond with ⟨hX, hY, hinc⟩ | ⟨hX, hY, hinc⟩
  · exact .inr (.inr (.inl (four_of_shifted_cross ha hb hX hY hinc)))
  · exact .inr (.inr (.inl (four_of_shifted_cross_swap ha hb hX hY hinc)))

/-! ## 2. Circle-Crossing ⇒ Unconditional Pure `Four` -/

/-- Power of a point `z` relative to the circle centered at `O` with radius `r`. -/
def circlePow (O : P) (r : ℝ) (z : P) : ℝ := ‖z - O‖ ^ 2 - r ^ 2

/-- Exact circle-power decomposition of `DT.inc`:
    valid for ANY circle `(O, r)` in the plane (no empty-circle assumption needed!). -/
theorem inc_eq_circlePow (O : P) (r : ℝ) (p q a b : P) :
    inc p q a b =
      turn p q a * circlePow O r b - turn p q b * circlePow O r a
      - turn a b q * circlePow O r p + turn a b p * circlePow O r q := by
  have hsq : ∀ z : P, ‖z - O‖ ^ 2 = (z 0 - O 0) ^ 2 + (z 1 - O 1) ^ 2 := by
    intro z
    rw [norm2]
    simp [PiLp.sub_apply]
    ring
  simp only [inc, circlePow, turn, norm2, hsq]
  ring

/-- **Circle-Crossing ⇒ Unconditional `Four` (oriented `Cuts` version)**:
    If `a, b ∈ K` lie inside or on ANY circle `C(O, r)`, `p, q` lie outside or on `C(O, r)`
    with at least one strictly outside, and `Cuts p q a b`, then `Four K p q` holds
    unconditionally — no `Mesh`, no `Spokes`, and no empty-circle assumption required! -/
theorem four_of_circle_cuts {K : Set P} {O p q a b : P} {r : ℝ}
    (ha : a ∈ K) (hb : b ∈ K)
    (hpa : circlePow O r a ≤ 0) (hpb : circlePow O r b ≤ 0)
    (hpp : 0 ≤ circlePow O r p) (hpq : 0 ≤ circlePow O r q)
    (hstrict : 0 < circlePow O r p ∨ 0 < circlePow O r q)
    (hcut : Cuts p q a b) :
    Four K p q := by
  obtain ⟨h1, h2, h3, h4⟩ := hcut
  refine ⟨a, ha, b, hb, h1, h2, ?_⟩
  rw [inc_eq_circlePow O r p q a b]
  have t1 : turn p q a * circlePow O r b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1.le hpb
  have t2 : -(turn p q b * circlePow O r a) ≤ 0 := by
    have : 0 ≤ turn p q b * circlePow O r a := mul_nonneg_of_nonpos_of_nonpos h2.le hpa
    linarith
  have t3 : -(turn a b q * circlePow O r p) ≤ 0 := by
    have : 0 ≤ turn a b q * circlePow O r p := mul_nonneg h4.le hpp
    linarith
  have t4 : turn a b p * circlePow O r q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h3.le hpq
  rcases hstrict with hp_pos | hq_pos
  · have t3' : -(turn a b q * circlePow O r p) < 0 := by
      have : 0 < turn a b q * circlePow O r p := mul_pos h4 hp_pos
      linarith
    linarith
  · have t4' : turn a b p * circlePow O r q < 0 := mul_neg_of_neg_of_pos h3 hq_pos
    linarith

/-- **Unoriented `Crosses` version**: handles both even and odd reflections automatically. -/
theorem four_of_circle_crosses {K : Set P} {O p q a b : P} {r : ℝ}
    (ha : a ∈ K) (hb : b ∈ K)
    (hpa : circlePow O r a ≤ 0) (hpb : circlePow O r b ≤ 0)
    (hpp : 0 ≤ circlePow O r p) (hpq : 0 ≤ circlePow O r q)
    (hstrict : 0 < circlePow O r p ∨ 0 < circlePow O r q)
    (hcross : Crosses p q a b) :
    Four K p q := by
  rcases proper_cut hcross.1 hcross.2 with hcut | hcut
  · exact four_of_circle_cuts ha hb hpa hpb hpp hpq hstrict hcut
  · exact four_of_circle_cuts hb ha hpb hpa hpp hpq hstrict hcut

/-- **Three-Points-on-Circle `Four` (even orientation)**:
    If `p, a, b` lie on the circle `∂C(O, r)`, `q` is strictly outside `C(O, r)`,
    and `turn p q a > 0`, `turn p q b < 0`, `turn p a b < 0`, then `Four K p q`. -/
theorem four_of_circle_three_points {K : Set P} {O p q a b : P} {r : ℝ}
    (ha : a ∈ K) (hb : b ∈ K)
    (hpow_p : circlePow O r p = 0)
    (hpow_a : circlePow O r a = 0)
    (hpow_b : circlePow O r b = 0)
    (hpow_q : 0 < circlePow O r q)
    (h1 : 0 < turn p q a) (h2 : turn p q b < 0) (h3 : turn p a b < 0) :
    Four K p q := by
  refine ⟨a, ha, b, hb, h1, h2, ?_⟩
  rw [inc_eq_circlePow O r p q a b, hpow_p, hpow_a, hpow_b]
  have hcyc : turn a b p = turn p a b := by unfold turn; ring
  rw [hcyc]
  have hneg : turn p a b * circlePow O r q < 0 := mul_neg_of_neg_of_pos h3 hpow_q
  linarith

/-- **Three-Points-on-Circle `Four` (odd reflection orientation)**:
    Swaps `a` and `b` when reflection flips all `turn` signs. -/
theorem four_of_circle_three_points_neg {K : Set P} {O p q a b : P} {r : ℝ}
    (ha : a ∈ K) (hb : b ∈ K)
    (hpow_p : circlePow O r p = 0)
    (hpow_a : circlePow O r a = 0)
    (hpow_b : circlePow O r b = 0)
    (hpow_q : 0 < circlePow O r q)
    (h1 : turn p q a < 0) (h2 : 0 < turn p q b) (h3 : 0 < turn p a b) :
    Four K p q := by
  have hswap : turn p b a < 0 := by
    have : turn p b a = -turn p a b := by unfold turn; ring
    linarith
  exact four_of_circle_three_points hb ha hpow_p hpow_b hpow_a hpow_q h2 h1 hswap

/-! ## 3. Curve Outward Derivative & Gate One-Sided Derivative Label Safety -/

/-- Self-contained helper: if `γ` starts on/outside `∂C(O, r)` at `t = 0` and has strictly
    positive outward radial derivative `⟪γ t - O, v t⟫ > 0` on `[0, δ]`, then `γ t` is
    strictly outside `C(O, r)` for all `t ∈ (0, δ]`. -/
theorem curve_strict_outside_of_deriv {γ v : ℝ → P} {O : P} {r δ : ℝ}
    (h0 : 0 ≤ circlePow O r (γ 0))
    (hderiv : ∀ t ∈ Icc 0 δ, HasDerivAt γ (v t) t)
    (hout : ∀ t ∈ Icc 0 δ, 0 < ⟪γ t - O, v t⟫) :
    ∀ t ∈ Ioc 0 δ, 0 < circlePow O r (γ t) := by
  let f : ℝ → ℝ := fun t => circlePow O r (γ t)
  have hf_deriv : ∀ t ∈ Icc 0 δ, HasDerivAt f (2 * ⟪γ t - O, v t⟫) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => γ s - O) (v t) t := (hderiv t ht).sub_const O
    have h2 : HasDerivAt (fun s => ‖γ s - O‖ ^ 2) (2 * ⟪γ t - O, v t⟫) t := by
      simpa [real_inner_comm] using h1.norm_sq
    simpa [f, circlePow] using h2.sub_const (r ^ 2)
  intro t ht
  have hsub : Icc 0 t ⊆ Icc 0 δ := Icc_subset_Icc_right ht.2
  have hcont : ContinuousOn f (Icc 0 t) :=
    fun s hs => (hf_deriv s (hsub hs)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (Ioo 0 t) :=
    fun s hs => (hf_deriv s (hsub (Ioo_subset_Icc_self hs))).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope f ht.1 hcont hdiff
  have hc_in : c ∈ Icc 0 δ := hsub (Ioo_subset_Icc_self hc)
  have hdc : deriv f c = 2 * ⟪γ c - O, v c⟫ := (hf_deriv c hc_in).deriv
  have hpos_dc : 0 < deriv f c := by rw [hdc]; linarith [hout c hc_in]
  have hslope_pos : 0 < (f t - f 0) / (t - 0) := by linarith
  have hdiff_pos : 0 < f t - f 0 := by
    have ht0 : 0 < t - 0 := by linarith [ht.1]
    exact (div_pos_iff_of_pos_right ht0).mp hslope_pos
  change 0 < f t
  linarith [show 0 ≤ f 0 from h0]

/-- **Algebraic Gate Projection Lemma** (oriented so `h q0 - h p0 = ‖q0 - p0‖ > 0`):
    If `p, q` satisfy directional projection bounds relative to `e0 = (1/D) • (q0 - p0)`
    that dominate their label changes, and total label change does not flip sign,
    then `|h q - h p| ≤ dist p q`. -/
theorem gate_label_safe_of_proj {p0 q0 p q : P} {h0p h0q hp hq : ℝ}
    (hD : 0 < ‖q0 - p0‖)
    (hgate : h0q - h0p = ‖q0 - p0‖)
    (hp_proj : ⟪q0 - p0, p - p0⟫ ≤ ‖q0 - p0‖ * (hp - h0p))
    (hq_proj : ‖q0 - p0‖ * (hq - h0q) ≤ ⟪q0 - p0, q - q0⟫)
    (hnosign : 0 ≤ hq - hp) :
    |hq - hp| ≤ dist p q := by
  have hcs := real_inner_le_norm (q0 - p0) (q - p)
  have hsplit : q - p = (q0 - p0) + (q - q0) - (p - p0) := by module
  rw [hsplit, inner_sub_right, inner_add_right, real_inner_self_eq_norm_sq, ← hsplit] at hcs
  rw [abs_of_nonneg hnosign, dist_comm, dist_eq_norm]
  apply le_of_mul_le_mul_left _ hD
  have h1 : ‖q0 - p0‖ * (hq - hp) =
      ‖q0 - p0‖ * (h0q - h0p) + ‖q0 - p0‖ * (hq - h0q) - ‖q0 - p0‖ * (hp - h0p) := by ring
  have h2 : ‖q0 - p0‖ * (h0q - h0p) = ‖q0 - p0‖ ^ 2 := by rw [hgate]; ring
  linarith

/-- Sign-agnostic wrapper: handles both `h0q - h0p = ‖q0 - p0‖` and `h0p - h0q = ‖q0 - p0‖`. -/
theorem gate_label_safe_of_proj_abs {p0 q0 p q : P} {h0p h0q hp hq : ℝ}
    (hD : 0 < ‖q0 - p0‖)
    (hdir : (h0q - h0p = ‖q0 - p0‖ ∧
             ⟪q0 - p0, p - p0⟫ ≤ ‖q0 - p0‖ * (hp - h0p) ∧
             ‖q0 - p0‖ * (hq - h0q) ≤ ⟪q0 - p0, q - q0⟫ ∧
             |(hq - h0q) - (hp - h0p)| ≤ ‖q0 - p0‖) ∨
            (h0p - h0q = ‖q0 - p0‖ ∧
             ⟪q0 - p0, p - p0⟫ ≤ ‖q0 - p0‖ * (h0p - hp) ∧
             ‖q0 - p0‖ * (h0q - hq) ≤ ⟪q0 - p0, q - q0⟫ ∧
             |(hq - h0q) - (hp - h0p)| ≤ ‖q0 - p0‖)) :
    |hq - hp| ≤ dist p q := by
  rcases hdir with ⟨heq, h1, h2, hsmall⟩ | ⟨heq, h1, h2, hsmall⟩
  · have hnn : 0 ≤ hq - hp := by
      have := (abs_le.mp hsmall).1
      linarith
    exact gate_label_safe_of_proj hD heq h1 h2 hnn
  · have hnn : 0 ≤ (-hq) - (-hp) := by
      have := (abs_le.mp hsmall).2
      linarith
    have hres := gate_label_safe_of_proj (h0p := -h0p) (h0q := -h0q) (hp := -hp) (hq := -hq)
      hD (by linarith) (by linarith) (by linarith) hnn
    rw [show (-hq) - (-hp) = hp - hq by ring, abs_sub_comm] at hres
    exact hres

/-- **C¹ Curve Gate One-Sided Derivative Theorem (`gate_label_safe_one_sided`)**:
    Given two `C¹` arcs `γ1 : [0, δ1] → P`, `γ2 : [0, δ2] → P` with label functions `h1, h2`
    starting at an exact gate `(γ1 0, γ2 0)` where `h2 0 - h1 0 = ‖γ2 0 - γ1 0‖ > 0`.
    If on `[0, δ1]` and `[0, δ2]` the directional derivatives satisfy
      `⟪e0, γ1' u⟫ ≤ h1' u`  and  `h2' v ≤ ⟪e0, γ2' v⟫`
    (where `e0 = (γ2 0 - γ1 0) / ‖γ2 0 - γ1 0‖`), and `0 ≤ h2 v - h1 u`,
    then `|h2 v - h1 u| ≤ dist (γ1 u) (γ2 v)` on the ENTIRE closed rectangle `[0, δ1] × [0, δ2]`. -/
theorem gate_label_safe_one_sided
    {γ1 γ2 v1 v2 : ℝ → P} {h1 h2 dh1 dh2 : ℝ → ℝ} {δ1 δ2 : ℝ}
    (hD : 0 < ‖γ2 0 - γ1 0‖)
    (hgate : h2 0 - h1 0 = ‖γ2 0 - γ1 0‖)
    (hγ1 : ∀ u ∈ Icc 0 δ1, HasDerivAt γ1 (v1 u) u)
    (hh1 : ∀ u ∈ Icc 0 δ1, HasDerivAt h1 (dh1 u) u)
    (hm1 : ∀ u ∈ Icc 0 δ1, ⟪γ2 0 - γ1 0, v1 u⟫ ≤ ‖γ2 0 - γ1 0‖ * dh1 u)
    (hγ2 : ∀ v ∈ Icc 0 δ2, HasDerivAt γ2 (v2 v) v)
    (hh2 : ∀ v ∈ Icc 0 δ2, HasDerivAt h2 (dh2 v) v)
    (hm2 : ∀ v ∈ Icc 0 δ2, ‖γ2 0 - γ1 0‖ * dh2 v ≤ ⟪γ2 0 - γ1 0, v2 v⟫)
    (hnosign : ∀ u ∈ Icc 0 δ1, ∀ v ∈ Icc 0 δ2, 0 ≤ h2 v - h1 u) :
    ∀ u ∈ Icc 0 δ1, ∀ v ∈ Icc 0 δ2, |h2 v - h1 u| ≤ dist (γ1 u) (γ2 v) := by
  let d0 : P := γ2 0 - γ1 0
  let D : ℝ := ‖d0‖
  -- Auxiliary monotone function on [0, δ1]: g1 u = D * (h1 u - h1 0) - ⟪d0, γ1 u - γ1 0⟫
  let g1 : ℝ → ℝ := fun u => D * (h1 u - h1 0) - ⟪d0, γ1 u - γ1 0⟫
  have hg1_deriv : ∀ u ∈ Icc 0 δ1, HasDerivAt g1 (D * dh1 u - ⟪d0, v1 u⟫) u := by
    intro u hu
    have a1 : HasDerivAt (fun s => D * (h1 s - h1 0)) (D * dh1 u) u :=
      ((hh1 u hu).sub_const (h1 0)).const_mul D
    have a2 : HasDerivAt (fun s => ⟪d0, γ1 s - γ1 0⟫) ⟪d0, v1 u⟫ u := by
      have hc : HasDerivAt (fun _ : ℝ => d0) (0 : P) u := hasDerivAt_const u d0
      have hd := HasDerivAt.inner ℝ hc ((hγ1 u hu).sub_const (γ1 0))
      simpa using hd
    exact a1.sub a2
  have hg1_mono : MonotoneOn g1 (Icc 0 δ1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 δ1)
      (fun u hu => (hg1_deriv u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hg1_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt) ?_
    intro u hu
    rw [(hg1_deriv u (interior_subset hu)).deriv]
    linarith [hm1 u (interior_subset hu)]
  -- Auxiliary monotone function on [0, δ2]: g2 v = ⟪d0, γ2 v - γ2 0⟫ - D * (h2 v - h2 0)
  let g2 : ℝ → ℝ := fun v => ⟪d0, γ2 v - γ2 0⟫ - D * (h2 v - h2 0)
  have hg2_deriv : ∀ v ∈ Icc 0 δ2, HasDerivAt g2 (⟪d0, v2 v⟫ - D * dh2 v) v := by
    intro v hv
    have a1 : HasDerivAt (fun s => ⟪d0, γ2 s - γ2 0⟫) ⟪d0, v2 v⟫ v := by
      have hc : HasDerivAt (fun _ : ℝ => d0) (0 : P) v := hasDerivAt_const v d0
      have hd := HasDerivAt.inner ℝ hc ((hγ2 v hv).sub_const (γ2 0))
      simpa using hd
    have a2 : HasDerivAt (fun s => D * (h2 s - h2 0)) (D * dh2 v) v :=
      ((hh2 v hv).sub_const (h2 0)).const_mul D
    exact a1.sub a2
  have hg2_mono : MonotoneOn g2 (Icc 0 δ2) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 δ2)
      (fun v hv => (hg2_deriv v hv).continuousAt.continuousWithinAt)
      (fun v hv => (hg2_deriv v (interior_subset hv)).differentiableAt.differentiableWithinAt) ?_
    intro v hv
    rw [(hg2_deriv v (interior_subset hv)).deriv]
    linarith [hm2 v (interior_subset hv)]
  intro u hu v hv
  have h1_nn : 0 ≤ g1 u := by
    have h0 : g1 0 = 0 := by simp [g1]
    have h0in : (0 : ℝ) ∈ Icc 0 δ1 := ⟨le_rfl, hu.1.trans hu.2⟩
    simpa [h0] using hg1_mono h0in hu hu.1
  have h2_nn : 0 ≤ g2 v := by
    have h0 : g2 0 = 0 := by simp [g2]
    have h0in : (0 : ℝ) ∈ Icc 0 δ2 := ⟨le_rfl, hv.1.trans hv.2⟩
    simpa [h0] using hg2_mono h0in hv hv.1
  exact gate_label_safe_of_proj hD hgate
    (by dsimp [g1, D, d0] at h1_nn; linarith)
    (by dsimp [g2, D, d0] at h2_nn; linarith)
    (hnosign u hu v hv)

/-! ## 4. Gate Protection-Ray `Four` Theorem (`gate_ray_four`) -/

/-- For any geometric sequence `w * ρ^(-l)` with `ρ > 1`, every positive scale `s1`
    satisfying `lam * ρ * s1 ≤ w` hits an index `l : ℕ` with `w * ρ^(-l) ∈ [lam * s1, lam * ρ * s1]`. -/
theorem exists_geo_ray_in_band {w ρ lam s1 : ℝ}
    (hρ : 1 < ρ) (hlam : 0 < lam) (hs1 : 0 < s1)
    (hfit : lam * ρ * s1 ≤ w) :
    ∃ l : ℕ, lam * s1 ≤ w / ρ ^ l ∧ w / ρ ^ l ≤ lam * ρ * s1 := by
  have hρ0 : 0 < ρ := by linarith
  have htarget : 0 < lam * s1 := mul_pos hlam hs1
  -- Since ρ > 1, Bernoulli gives ρ^N = (1 + (ρ - 1))^N ≥ 1 + N * (ρ - 1) > w / (lam * s1)
  have hρ_sub : 0 < ρ - 1 := by linarith
  obtain ⟨N, hN_nat⟩ := exists_nat_gt ((w / (lam * s1)) / (ρ - 1))
  have hN : w / (lam * s1) < ρ ^ N := by
    have hbern : 1 + (N : ℝ) * (ρ - 1) ≤ (1 + (ρ - 1)) ^ N :=
      one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ ρ - 1) N
    have hmul : w / (lam * s1) < (N : ℝ) * (ρ - 1) := (div_lt_iff₀ hρ_sub).mp hN_nat
    have heq : 1 + (ρ - 1) = ρ := by ring
    rw [heq] at hbern
    linarith
  -- Take the smallest n such that w / ρ^n ≤ lam * ρ * s1
  have hex : ∃ n : ℕ, w / ρ ^ n ≤ lam * ρ * s1 := by
    refine ⟨N, ?_⟩
    have hρN : 0 < ρ ^ N := pow_pos hρ0 N
    rw [div_le_iff₀ hρN]
    have h1 : w < (lam * s1) * ρ ^ N := by
      have := (div_lt_iff₀ htarget).mp hN
      linarith
    have h2 : (lam * s1) * ρ ^ N ≤ (lam * ρ * s1) * ρ ^ N := by
      have : lam * s1 ≤ lam * ρ * s1 := by nlinarith
      exact mul_le_mul_of_nonneg_right this hρN.le
    linarith
  classical
  let l := Nat.find hex
  have hl_hi : w / ρ ^ l ≤ lam * ρ * s1 := Nat.find_spec hex
  refine ⟨l, ?_, hl_hi⟩
  cases hl_eq : l with
  | zero =>
    simp only [pow_zero, div_one]
    have : lam * s1 ≤ lam * ρ * s1 := by nlinarith
    linarith
  | succ m =>
    have hm_lt : m < l := by omega
    have hm_not : lam * ρ * s1 < w / ρ ^ m := lt_of_not_ge (Nat.find_min hex hm_lt)
    have hρsucc : ρ ^ (m + 1) = ρ ^ m * ρ := pow_succ ρ m
    rw [hρsucc, ← div_div]
    exact (le_div_iff₀ hρ0).mpr (by linarith [hm_not])

/-- **Gate Protection-Ray `Four` Theorem (`gate_ray_four`)**:
    Suppose `p = p0 + s1 • U1` (`s1 > 0`), `p0 ∈ K`, and the geometric ray
    `∀ l : ℕ, p0 + (w / ρ^l) • eR ∈ K` lies in `K`.
    If for every `λ̃ ∈ [lam, lam * ρ]`, the `s1`-factored shifted-`Four` inequalities hold,
    then there exists `l : ℕ` proving `DT.Four K p q` (zero `Cross`, zero `Spokes`!). -/
theorem gate_ray_four {K : Set P} {p0 q U1 eR : P} {w ρ lam s1 : ℝ}
    (hp0 : p0 ∈ K)
    (hray : ∀ l : ℕ, p0 + (w / ρ ^ l) • eR ∈ K)
    (hρ : 1 < ρ) (hlam : 0 < lam) (hs1 : 0 < s1)
    (hfit : lam * ρ * s1 ≤ w)
    (hcond : ∀ μ ∈ Icc lam (lam * ρ),
      let qp0 := q - p0
      let Ys := -det2 qp0 U1
      let Xs := det2 (qp0 - s1 • U1) (μ • eR - U1)
      let dys := ⟪U1, qp0⟫
      let dxs := ⟪μ • eR - U1, (s1 * μ) • eR - qp0⟫
      (0 < Xs ∧ Ys < 0 ∧ Xs * dys < Ys * dxs) ∨
      (Xs < 0 ∧ 0 < Ys ∧ Ys * dxs < Xs * dys)) :
    Four K (p0 + s1 • U1) q := by
  obtain ⟨l, hlo, hhi⟩ := exists_geo_ray_in_band hρ hlam hs1 hfit
  let r_l := w / ρ ^ l
  let μ := r_l / s1
  have hμ_mem : μ ∈ Icc lam (lam * ρ) :=
    ⟨(le_div_iff₀ hs1).mpr hlo, (div_le_iff₀ hs1).mpr hhi⟩
  have hr_eq : r_l = s1 * μ := by
    dsimp [μ]
    field_simp [hs1.ne']
  let p := p0 + s1 • U1
  let a := p0 + r_l • eR
  have ha : a ∈ K := hray l
  -- Exact scaling identities factoring out s1 > 0!
  have hY_eq : turn p q p0 = s1 * (-det2 (q - p0) U1) := by
    simp only [turn, det2, p, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hX_eq : turn p q a = s1 * det2 ((q - p0) - s1 • U1) (μ • eR - U1) := by
    simp only [turn, det2, p, a, hr_eq, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hdy_eq : ⟪p0 - p, p0 - q⟫ = s1 * ⟪U1, q - p0⟫ := by
    simp only [dot2, p, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hdx_eq : ⟪a - p, a - q⟫ = s1 * ⟪μ • eR - U1, (s1 * μ) • eR - (q - p0)⟫ := by
    simp only [dot2, p, a, hr_eq, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hs1_sq : 0 < s1 * s1 := mul_pos hs1 hs1
  rcases hcond μ hμ_mem with ⟨hXs, hYs, hinc⟩ | ⟨hXs, hYs, hinc⟩
  · apply four_of_shifted_cross ha hp0
    · rw [hX_eq]; exact mul_pos hs1 hXs
    · rw [hY_eq]; exact mul_neg_of_pos_of_neg hs1 hYs
    · rw [hX_eq, hY_eq, hdy_eq, hdx_eq]
      have := mul_lt_mul_of_pos_left hinc hs1_sq
      linarith
  · apply four_of_shifted_cross_swap ha hp0
    · rw [hX_eq]; exact mul_neg_of_pos_of_neg hs1 hXs
    · rw [hY_eq]; exact mul_pos hs1 hYs
    · rw [hX_eq, hY_eq, hdy_eq, hdx_eq]
      have := mul_lt_mul_of_pos_left hinc hs1_sq
      linarith

/-! ## 5. Complete Corner Bridges to `DT.Passed` -/

/-- **Bridge Type B (`#68 @(0,0)=(B,T)`, `#125 @(0,0)=(U,P)`)**:
    Combines 1D gate one-sided label safety on `v = 0` with fixed-witness `four_of_circle_three_points`
    on `v > 0` to prove `DT.Passed` on the ENTIRE closed corner box `[0, δ1] × [0, δ2]`. -/
theorem passed_gate_circle_corner {K : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {γ1 γ2 : ℝ → P} {O b_wit : P} {r δ1 δ2 : ℝ}
    (hq0 : γ2 0 ∈ K) (hb : b_wit ∈ K)
    (h_edge_v0 : ∀ u ∈ Icc 0 δ1, |h (γ2 0) - h (γ1 u)| ≤ dist (γ1 u) (γ2 0))
    (h_on_p : ∀ u ∈ Icc 0 δ1, circlePow O r (γ1 u) = 0)
    (h_on_a : circlePow O r (γ2 0) = 0)
    (h_on_b : circlePow O r b_wit = 0)
    (h_out_q : ∀ v ∈ Ioc 0 δ2, 0 < circlePow O r (γ2 v))
    (h_orient : ∀ u ∈ Icc 0 δ1, ∀ v ∈ Ioc 0 δ2,
      (0 < turn (γ1 u) (γ2 v) (γ2 0) ∧ turn (γ1 u) (γ2 v) b_wit < 0 ∧ turn (γ1 u) (γ2 0) b_wit < 0) ∨
      (turn (γ1 u) (γ2 v) (γ2 0) < 0 ∧ 0 < turn (γ1 u) (γ2 v) b_wit ∧ 0 < turn (γ1 u) (γ2 0) b_wit)) :
    ∀ u ∈ Icc 0 δ1, ∀ v ∈ Icc 0 δ2, Passed K tag h (γ1 u) (γ2 v) := by
  intro u hu v hv
  rcases hv.1.eq_or_lt with rfl | hv_pos
  · exact .inl (h_edge_v0 u hu)
  · have hv_ioc : v ∈ Ioc 0 δ2 := ⟨hv_pos, hv.2⟩
    rcases h_orient u hu v hv_ioc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact .inr (.inr (.inl (four_of_circle_three_points hq0 hb (h_on_p u hu) h_on_a h_on_b
        (h_out_q v hv_ioc) h1 h2 h3)))
    · exact .inr (.inr (.inl (four_of_circle_three_points_neg hq0 hb (h_on_p u hu) h_on_a h_on_b
        (h_out_q v hv_ioc) h1 h2 h3)))

/-- **Bridge Type C (`#47 @(1,1)=(T,W)` & `#49 @(1,0)=(T,W)`)**:
    Covers the ENTIRE closed corner box `[u0, 1] × [v0, v1]`:
    - `u = 1`: discharged by `h_edge_u1` (1D gate one-sided label safety for `#47`,
      or exact gate equality at `v = 0` + same-strip 1 `Rail` for `#49`);
    - `u < 1`: discharged by `gate_ray_four` using ONLY `p0` and the geometric ray `R_l`. -/
theorem passed_gate_ray_corner {K : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {γ1 γ2 : ℝ → P} {s1_fn : ℝ → ℝ} {U1_fn : ℝ → P} {eR : P} {w ρ lam u0 v0 v1 : ℝ}
    (hp0 : γ1 1 ∈ K)
    (hray : ∀ l : ℕ, γ1 1 + (w / ρ ^ l) • eR ∈ K)
    (hρ : 1 < ρ) (hlam : 0 < lam)
    (h_edge_u1 : ∀ v ∈ Icc v0 v1, Passed K tag h (γ1 1) (γ2 v))
    (h_chord : ∀ u ∈ Ico u0 1, γ1 u = γ1 1 + s1_fn u • U1_fn u ∧ 0 < s1_fn u ∧ lam * ρ * s1_fn u ≤ w)
    (h_cond : ∀ u ∈ Ico u0 1, ∀ v ∈ Icc v0 v1, ∀ μ ∈ Icc lam (lam * ρ),
      let qp0 := γ2 v - γ1 1
      let Ys := -det2 qp0 (U1_fn u)
      let Xs := det2 (qp0 - s1_fn u • U1_fn u) (μ • eR - U1_fn u)
      let dys := ⟪U1_fn u, qp0⟫
      let dxs := ⟪μ • eR - U1_fn u, (s1_fn u * μ) • eR - qp0⟫
      (0 < Xs ∧ Ys < 0 ∧ Xs * dys < Ys * dxs) ∨
      (Xs < 0 ∧ 0 < Ys ∧ Ys * dxs < Xs * dys)) :
    ∀ u ∈ Icc u0 1, ∀ v ∈ Icc v0 v1, Passed K tag h (γ1 u) (γ2 v) := by
  intro u hu v hv
  rcases hu.2.lt_or_eq with hu_lt | rfl
  · obtain ⟨h_eq, hs1_pos, hfit⟩ := h_chord u ⟨hu.1, hu_lt⟩
    rw [h_eq]
    exact .inr (.inr (.inl (gate_ray_four hp0 hray hρ hlam hs1_pos hfit (h_cond u ⟨hu.1, hu_lt⟩ v hv))))
  · exact h_edge_u1 v hv

/-- **Bridge Type D (`#27 @(1,0)=(B,T)`, `#90 @(1,0)=(U,P)`)**:
    Covers the ENTIRE closed corner box `[u0, 1] × [0, δ2]`:
    - `(1, 0)`: exact gate equality (`|h q0 - h p0| = dist p0 q0`);
    - `u < 1 ∧ v > 0`: unconditional pure `Four` via `four_of_circle_crosses` with fixed `(q0, p0)`;
    - `u = 1 ∧ v > 0`: unconditional pure `Four` via `four_of_circle_three_points` with `(q0, b_wit)`;
    - `u < 1 ∧ v = 0`: explicitly reduced to the same-strip opposite-rail hypothesis `h_strip_edge`. -/
theorem passed_gate_double_outside_corner {K : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {γ1 γ2 : ℝ → P} {O b_wit : P} {r u0 δ2 : ℝ}
    (hp0 : γ1 1 ∈ K) (hq0 : γ2 0 ∈ K) (hb : b_wit ∈ K)
    (h_gate_pt : |h (γ2 0) - h (γ1 1)| ≤ dist (γ1 1) (γ2 0))
    (h_on_p0 : circlePow O r (γ1 1) = 0)
    (h_on_q0 : circlePow O r (γ2 0) = 0)
    (h_on_b : circlePow O r b_wit = 0)
    (h_out_p : ∀ u ∈ Ico u0 1, 0 < circlePow O r (γ1 u))
    (h_out_q : ∀ v ∈ Ioc 0 δ2, 0 < circlePow O r (γ2 v))
    (h_cross_int : ∀ u ∈ Ico u0 1, ∀ v ∈ Ioc 0 δ2, Crosses (γ1 u) (γ2 v) (γ2 0) (γ1 1))
    (h_orient_u1 : ∀ v ∈ Ioc 0 δ2,
      (0 < turn (γ1 1) (γ2 v) (γ2 0) ∧ turn (γ1 1) (γ2 v) b_wit < 0 ∧ turn (γ1 1) (γ2 0) b_wit < 0) ∨
      (turn (γ1 1) (γ2 v) (γ2 0) < 0 ∧ 0 < turn (γ1 1) (γ2 v) b_wit ∧ 0 < turn (γ1 1) (γ2 0) b_wit))
    (h_strip_edge : ∀ u ∈ Ico u0 1, Passed K tag h (γ1 u) (γ2 0)) :
    ∀ u ∈ Icc u0 1, ∀ v ∈ Icc 0 δ2, Passed K tag h (γ1 u) (γ2 v) := by
  intro u hu v hv
  rcases hu.2.lt_or_eq with hu_lt | rfl
  · rcases hv.1.eq_or_lt with rfl | hv_pos
    · exact h_strip_edge u ⟨hu.1, hu_lt⟩
    · have hp_pos := h_out_p u ⟨hu.1, hu_lt⟩
      have hq_pos := h_out_q v ⟨hv_pos, hv.2⟩
      exact .inr (.inr (.inl (four_of_circle_crosses hq0 hp0 h_on_q0.le h_on_p0.le
        hp_pos.le hq_pos.le (.inl hp_pos) (h_cross_int u ⟨hu.1, hu_lt⟩ v ⟨hv_pos, hv.2⟩))))
  · rcases hv.1.eq_or_lt with rfl | hv_pos
    · exact .inl h_gate_pt
    · have hv_ioc : v ∈ Ioc 0 δ2 := ⟨hv_pos, hv.2⟩
      rcases h_orient_u1 v hv_ioc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact .inr (.inr (.inl (four_of_circle_three_points hq0 hb h_on_p0 h_on_q0 h_on_b
          (h_out_q v hv_ioc) h1 h2 h3)))
      · exact .inr (.inr (.inl (four_of_circle_three_points_neg hq0 hb h_on_p0 h_on_q0 h_on_b
          (h_out_q v hv_ioc) h1 h2 h3)))

/-- **Bridge Type E (`#28 b0 × t1 @(1,0)=(B,W)`)**:
    Proves that on the corner box `[u0, 1] × [0, δ2]` around the cocircular chord `(B, W)`:
    - Every `(u, v) ≠ (1, 0)` is proved UNCONDITIONAL pure `Four` (zero `Spokes` needed!)
      via `four_of_circle_crosses` with the single chord `(a_wit, b_wit) = (T, a0(1/2))`;
    - ONLY the exact single point `(1, 0) = (B, W)` uses `tag (γ1 1) (γ2 0)` (supplied by `C_{a0}` `Spokes`). -/
theorem passed_cocircular_corner {K : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {γ1 γ2 : ℝ → P} {O a_wit b_wit : P} {r u0 δ2 : ℝ}
    (ha : a_wit ∈ K) (hb : b_wit ∈ K)
    (h_on_a : circlePow O r a_wit ≤ 0) (h_on_b : circlePow O r b_wit ≤ 0)
    (h_on_p0 : 0 ≤ circlePow O r (γ1 1)) (h_on_q0 : 0 ≤ circlePow O r (γ2 0))
    (h_out_p : ∀ u ∈ Ico u0 1, 0 < circlePow O r (γ1 u))
    (h_out_q : ∀ v ∈ Ioc 0 δ2, 0 < circlePow O r (γ2 v))
    (h_cross : ∀ u ∈ Icc u0 1, ∀ v ∈ Icc 0 δ2, Crosses (γ1 u) (γ2 v) a_wit b_wit)
    (h_single_pt : tag (γ1 1) (γ2 0)) :
    ∀ u ∈ Icc u0 1, ∀ v ∈ Icc 0 δ2, Passed K tag h (γ1 u) (γ2 v) := by
  intro u hu v hv
  rcases hu.2.lt_or_eq with hu_lt | rfl
  · have hp_pos := h_out_p u ⟨hu.1, hu_lt⟩
    have hq_nn : 0 ≤ circlePow O r (γ2 v) := by
      rcases hv.1.eq_or_lt with rfl | hv_pos
      · exact h_on_q0
      · exact (h_out_q v ⟨hv_pos, hv.2⟩).le
    exact .inr (.inr (.inl (four_of_circle_crosses ha hb h_on_a h_on_b
      hp_pos.le hq_nn (.inl hp_pos) (h_cross u hu v hv))))
  · rcases hv.1.eq_or_lt with rfl | hv_pos
    · exact .inr (.inl h_single_pt)
    · have hq_pos := h_out_q v ⟨hv_pos, hv.2⟩
      exact .inr (.inr (.inl (four_of_circle_crosses ha hb h_on_a h_on_b
        h_on_p0 hq_pos.le (.inr hq_pos) (h_cross 1 hu v hv))))

/-! ## 6. Exact Alignment of Group A (27 Pairs) with `CoverageLedger` -/

open CoverageLedger

/-- The exact list of 27 block-`00` `NON_ADJ_ARC_PAIR` cells from `CoverageLedger.pairs00`. -/
def groupA_pairs : List (SiteL0 × SiteL0) :=
  pairs00.filter fun x => classify00 x.1 x.2 == .nonAdjArcPair

/-- Explicit enumerated list of all 27 pairs in `A.csv`. -/
def groupA_explicit : List (SiteL0 × SiteL0) :=
  [ (.c, .b0), (.c, .a0), (.c, .b1), (.c, .t1), (.c, .a1_L0), (.c, .b2), (.c, .a2_L0),
    (.b0, .b1), (.b0, .t1), (.b0, .a1_L0), (.b0, .b2), (.b0, .a2_L0),
    (.t0, .a0), (.t0, .t1), (.t0, .a1_L0), (.t0, .b2), (.t0, .a2_L0),
    (.a0, .b1), (.a0, .a1_L0), (.a0, .b2), (.a0, .a2_L0),
    (.b1, .b2), (.b1, .a2_L0),
    (.t1, .a1_L0), (.t1, .a2_L0),
    (.a1_L0, .b2), (.a1_L0, .a2_L0) ]

theorem groupA_pairs_eq_explicit : groupA_pairs = groupA_explicit := by decide

theorem groupA_pairs_count : groupA_pairs.length = 27 := by decide

/-- Any symmetric realization discharging `Passed` on the 27 explicit Group A pairs
    automatically discharges EVERY `PairClass.nonAdjArcPair` cell in block `00` of `CoverageLedger`. -/
theorem block00_nonAdj_all_passed {K : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {setL0 : SiteL0 → Set P}
    (hpassed : ∀ pair ∈ groupA_explicit,
      ∀ p ∈ setL0 pair.1, ∀ q ∈ setL0 pair.2, Passed K tag h p q) :
    ∀ pair ∈ pairs00, classify00 pair.1 pair.2 = .nonAdjArcPair →
      ∀ p ∈ setL0 pair.1, ∀ q ∈ setL0 pair.2, Passed K tag h p q := by
  intro pair hmem hcls
  have hin : pair ∈ groupA_pairs := by
    unfold groupA_pairs
    exact List.mem_filter.mpr ⟨hmem, by simp [hcls]⟩
  rw [groupA_pairs_eq_explicit] at hin
  exact hpassed pair hin

/-! ## 7. Dependency Audit (`#print axioms`) -/

#print axioms turn_eq_det2_left
#print axioms turn_eq_det2_right
#print axioms turn_endpoint_shift_q
#print axioms turn_endpoint_shift_p
#print axioms inc_eq_shifted_cross
#print axioms four_of_shifted_cross
#print axioms four_of_shifted_cross_swap
#print axioms passed_of_shifted_cross
#print axioms inc_eq_circlePow
#print axioms four_of_circle_cuts
#print axioms four_of_circle_crosses
#print axioms four_of_circle_three_points
#print axioms four_of_circle_three_points_neg
#print axioms curve_strict_outside_of_deriv
#print axioms gate_label_safe_of_proj
#print axioms gate_label_safe_of_proj_abs
#print axioms gate_label_safe_one_sided
#print axioms exists_geo_ray_in_band
#print axioms gate_ray_four
#print axioms passed_gate_circle_corner
#print axioms passed_gate_ray_corner
#print axioms passed_gate_double_outside_corner
#print axioms passed_cocircular_corner
#print axioms groupA_pairs_eq_explicit
#print axioms groupA_pairs_count
#print axioms block00_nonAdj_all_passed

end
end Lean12A
end DT
