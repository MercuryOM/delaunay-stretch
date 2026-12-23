import CoverageLedger
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Lean12C: Reusable Kernel Theorems for Blocks 11 & 12 Non-Adjacent Arc Pairs

This module formalizes the exact geometric and analytic theorems underpinning the
independent verification of all 23 pairs in `C.csv` (and the full 27-cell `11/12`
`NON_ADJ_ARC_PAIR` sub-ledger of `CoverageLedger`):

1. **R8 Item 4 Translated `Four` Identity & Strict Label-Square Criterion**:
   - Exact algebraic equivalence between `DT.inc p q a b` and the translation-invariant
     form `turn p q a * ⟪b - p, b - q⟫ - turn p q b * ⟪a - p, a - q⟫`.
   - Exact equivalence `turn p q a = det2 (q - p) (a - p) = det2 (q - p) (a - q)`
     (justifying the Arb interval intersection optimization without wrapping bloat).
   - Direct sufficient criteria for `DT.Four D p q` (both sign orientations) and
     `DT.Passed D tag h p q` from `(h q - h p)^2 ≤ ‖q - p‖^2`.

2. **One-Sided Derivative Gate-Equality Exclusion Theorems (1D & 2D)**:
   - Exact derivative of `t ↦ ‖q - γ t‖` and `t ↦ ‖γ t - p‖` for `C¹` curves `γ`.
   - 1D gate-edge theorems (`gate_edge_label_safe_inc`, `gate_edge_label_safe_dec`)
     proving `|h q - h p| ≤ dist p q` throughout a closed interval anchored at a gate
     equality point whenever the inward directional derivative of `dist - |dh|` is `≥ 0`.
   - 2D gate-corner theorem (`gate_corner_label_safe_2d`) proving `Passed D tag h`
     across an entire closed corner rectangle (directly supporting `#746 b3 × a2_L2`
     and `#761 a3_L1 × t3`).

3. **Cauchy-MVT Average-Tangent Divided-by-`s` Fixed-Witness `Four` Theorems**:
   - Arbitrary positive-speed `C¹` curve average-chord coordinate-box enclosure via
     Cauchy's Mean Value Theorem (`exists_ratio_hasDerivAt_eq_ratio_slope`), requiring
     NO unit-speed reparameterization (`avg_chord_coord_box_from_left`,
     `avg_chord_coord_box_from_right`).
   - Divided-by-`s` translated `Four` theorems (`divided_four_from_p_endpoint`,
     `divided_four_from_q_endpoint`) certifying `Four D p q` uniformly across an entire
     half-open gate corner or boundary strip using a fixed witness pair `(w_far, w_near)`
     with `w_near` equal to the curve endpoint.
   - Complete closed gate-corner assembly (`gate_corner_four_and_label_edge_u`,
     `gate_corner_four_and_label_edge_v`) directly supporting `#718 t2 × a2_L2` and
     `#763 a3_L1 × b4` with zero undecided points.

4. **Exact 1D Same-Strip Edge Reduction & Band Assembly (`#719 t2 × t3`, `#749 b3 × b4`)**:
   - Pointwise coincidence reduction of the `u = 1` edge of `#719` (`t2(1) = b3(0)`)
     and the `v = 0` edge of `#749` (`b4(0) = t3(1)`) to `CellOK` on `b3 × t3` (`#747`),
     plus complete `[0, 1] × [0, 1]` assembly combining body, divided band, 1D `Four`
     edge, gate equality point, and 1D strip tail.

5. **Exact Kernel Ledger Audit for Group C (23 cells) & Full `11/12` Non-Adjacent Arcs (27 cells)**:
   - Exact list membership, cardinality (`4 + 19 = 23` in `C.csv`, `3 + 1 = 4` `ARB_LABEL_SAFE`,
     total `7 + 20 = 27`), `pool`/`bodySet` eligibility (`SiteP.inPool = true`), and
     vertical-axis mirror transport via `CoverageLedger.mirror_preserves_label_and_four`.

Strictly separated from external Arb numerical certificates: NO `sorry`, NO `admit`,
NO custom axioms, NO `native_decide`, NO assumed global conclusions.
-/

open scoped RealInnerProductSpace
open Set

namespace DT
namespace Lean12C
noncomputable section

/-! ## 1. R8 Item 4 Translated `Four` Identity & Label-Square Criterion -/

/-- 2D determinant helper matching `DT.turn`. -/
def det2 (u v : P) : ℝ := u 0 * v 1 - u 1 * v 0

theorem turn_eq_det2_left (p q a : P) :
    turn p q a = det2 (q - p) (a - p) := by
  simp [turn, det2]

/-- Algebraic invariance `det(q - p, a - p) = det(q - p, a - q)`, justifying
    the Arb interval intersection `det(d, a-p).intersection(det(d, a-q))`. -/
theorem turn_eq_det2_right (p q a : P) :
    turn p q a = det2 (q - p) (a - q) := by
  simp only [turn, det2, PiLp.sub_apply]
  ring

/-- Exact translation-invariant `Four` determinant identity (R8 Item 4):
    `inc p q a b = turn p q a * ⟪b - p, b - q⟫ - turn p q b * ⟪a - p, a - q⟫`. -/
theorem inc_eq_translated_dot (p q a b : P) :
    inc p q a b = turn p q a * ⟪b - p, b - q⟫ - turn p q b * ⟪a - p, a - q⟫ := by
  simp only [inc, turn, dot2, norm2, PiLp.sub_apply]
  ring

/-- Direct sufficient condition for `Four D p q` from the translated identity. -/
theorem four_of_translated {D : Set P} {p q a b : P}
    (ha : a ∈ D) (hb : b ∈ D)
    (hXa : 0 < turn p q a) (hYb : turn p q b < 0)
    (hinc : turn p q a * ⟪b - p, b - q⟫ < turn p q b * ⟪a - p, a - q⟫) :
    Four D p q := by
  refine ⟨a, ha, b, hb, hXa, hYb, ?_⟩
  rw [inc_eq_translated_dot]
  linarith

/-- Symmetric swapped-sign version of `four_of_translated` (swapping `a` and `b`). -/
theorem four_of_translated_swap {D : Set P} {p q a b : P}
    (ha : a ∈ D) (hb : b ∈ D)
    (hXa : turn p q a < 0) (hYb : 0 < turn p q b)
    (hinc : turn p q b * ⟪a - p, a - q⟫ < turn p q a * ⟪b - p, b - q⟫) :
    Four D p q :=
  four_of_translated hb ha hYb hXa hinc

/-- Squared label-safety check: `(h q - h p)^2 ≤ ‖q - p‖^2 → |h q - h p| ≤ dist p q`. -/
theorem abs_label_le_dist_of_sq {h : P → ℝ} {p q : P}
    (hsq : (h q - h p) ^ 2 ≤ ‖q - p‖ ^ 2) :
    |h q - h p| ≤ dist p q := by
  rw [dist_eq_norm, norm_sub_rev]
  have h1 : |h q - h p| ^ 2 ≤ ‖q - p‖ ^ 2 := by simpa [sq_abs] using hsq
  nlinarith [abs_nonneg (h q - h p), norm_nonneg (q - p)]

theorem passed_of_label_sq {D : Set P} {tag : P → P → Prop} {h : P → ℝ} {p q : P}
    (hsq : (h q - h p) ^ 2 ≤ ‖q - p‖ ^ 2) :
    Passed D tag h p q :=
  Or.inl (abs_label_le_dist_of_sq hsq)

theorem passed_of_four {D : Set P} {tag : P → P → Prop} {h : P → ℝ} {p q : P}
    (hf : Four D p q) : Passed D tag h p q :=
  Or.inr (Or.inr (Or.inl hf))

/-- Exact gate equality point satisfies `Passed` unconditionally (zero `Four` needed). -/
theorem passed_of_gate_eq {D : Set P} {tag : P → P → Prop} {h : P → ℝ} {p q : P}
    (heq : |h q - h p| = dist p q) : Passed D tag h p q :=
  Or.inl heq.le

/-! ## 2. One-Sided Derivative Gate-Equality Exclusion Theorems (1D & 2D) -/

/-- Exact derivative of `t ↦ ‖γ t - c‖` when `γ t ≠ c`. -/
theorem hasDerivAt_norm_sub_const {γ : ℝ → P} {v c : P} {t : ℝ}
    (hγ : HasDerivAt γ v t) (hne : γ t ≠ c) :
    HasDerivAt (fun x => ‖γ x - c‖) (⟪γ t - c, v⟫ / ‖γ t - c‖) t := by
  have hdiff : γ t - c ≠ 0 := sub_ne_zero.mpr hne
  have hpos : 0 < ‖γ t - c‖ ^ 2 := pow_pos (norm_pos_iff.mpr hdiff) 2
  have hsq : HasDerivAt (fun x => ‖γ x - c‖ ^ 2) (2 * ⟪γ t - c, v⟫) t := by
    simpa [real_inner_comm] using (hγ.sub_const c).norm_sq
  have hsqrt := hsq.sqrt hpos.ne'
  have hfun : (fun x => Real.sqrt (‖γ x - c‖ ^ 2)) = (fun x => ‖γ x - c‖) := by
    funext x; exact Real.sqrt_sq (norm_nonneg _)
  rw [hfun, Real.sqrt_sq (norm_nonneg _)] at hsqrt
  convert hsqrt using 1
  field_simp [(norm_pos_iff.mpr hdiff).ne']

/-- Exact derivative of `t ↦ ‖c - γ t‖` when `γ t ≠ c`. -/
theorem hasDerivAt_const_sub_norm {γ : ℝ → P} {v c : P} {t : ℝ}
    (hγ : HasDerivAt γ v t) (hne : γ t ≠ c) :
    HasDerivAt (fun x => ‖c - γ x‖) (-⟪c - γ t, v⟫ / ‖c - γ t‖) t := by
  have h1 := hasDerivAt_norm_sub_const hγ hne
  have hfun : (fun x => ‖γ x - c‖) = (fun x => ‖c - γ x‖) := by
    funext x; exact norm_sub_rev _ _
  rw [hfun] at h1
  convert h1 using 1
  rw [show γ t - c = -(c - γ t) by abel, inner_neg_left, norm_neg]

/-- 1D Gate-Edge Theorem (increasing parameter `t ∈ [a, b]` from left gate endpoint `a`):
    If `p` is fixed, `q = γ t` satisfies `h (γ a) - h p = ‖γ a - p‖` (gate equality at `a`),
    `h (γ t) ≥ h p` throughout `[a, b]`, and `d/dt (‖γ t - p‖ - (h (γ t) - h p)) ≥ 0` on `[a, b]`,
    then `|h (γ t) - h p| ≤ dist p (γ t)` for ALL `t ∈ [a, b]`. -/
theorem gate_edge_label_safe_inc_right
    {γ τ : ℝ → P} {spd : ℝ → ℝ} {h : P → ℝ} {p : P} {a b : ℝ}
    (hab : a ≤ b)
    (hgate : h (γ a) - h p = ‖γ a - p‖)
    (hγ : ∀ t ∈ Icc a b, HasDerivAt γ (spd t • τ t) t)
    (hh : ∀ t ∈ Icc a b, HasDerivAt (fun x => h (γ x)) (spd t) t)
    (hspd : ∀ t ∈ Icc a b, 0 ≤ spd t)
    (hne : ∀ t ∈ Icc a b, γ t ≠ p)
    (hpos : ∀ t ∈ Icc a b, 0 ≤ h (γ t) - h p)
    (hderiv_ge : ∀ t ∈ Icc a b, 0 ≤ ⟪γ t - p, τ t⟫ / ‖γ t - p‖ - 1) :
    ∀ t ∈ Icc a b, |h (γ t) - h p| ≤ dist p (γ t) := by
  let f : ℝ → ℝ := fun t => ‖γ t - p‖ - (h (γ t) - h p)
  have hf_deriv : ∀ t ∈ Icc a b,
      HasDerivAt f (spd t * (⟪γ t - p, τ t⟫ / ‖γ t - p‖ - 1)) t := by
    intro t ht
    have hd1 := hasDerivAt_norm_sub_const (hγ t ht) (hne t ht)
    have hd2 := (hh t ht).sub_const (h p)
    convert hd1.sub hd2 using 1
    rw [real_inner_smul_right]
    ring
  have hf_mono : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have htm : t ∈ Icc a b := interior_subset ht
      rw [(hf_deriv t htm).deriv]
      exact mul_nonneg (hspd t htm) (hderiv_ge t htm)
  intro t ht
  have hf0 : f a = 0 := by simp [f, hgate]
  have hft : 0 ≤ f t := by
    have := hf_mono (left_mem_Icc.mpr hab) ht ht.1
    linarith
  rw [abs_of_nonneg (hpos t ht), dist_eq_norm, norm_sub_rev]
  linarith [show f t = ‖γ t - p‖ - (h (γ t) - h p) from rfl]

/-- 1D Gate-Edge Theorem (decreasing parameter `t ∈ [a, b]` from right gate endpoint `b`,
    used for `a2_L2` at `v = 1` in `#718` & `#746`, and `t3` at `v = 1` in `#761`). -/
theorem gate_edge_label_safe_dec_right
    {γ τ : ℝ → P} {spd : ℝ → ℝ} {h : P → ℝ} {p : P} {a b : ℝ}
    (hab : a ≤ b)
    (hgate : h (γ b) - h p = ‖γ b - p‖)
    (hγ : ∀ t ∈ Icc a b, HasDerivAt γ (spd t • τ t) t)
    (hh : ∀ t ∈ Icc a b, HasDerivAt (fun x => h (γ x)) (spd t) t)
    (hspd : ∀ t ∈ Icc a b, 0 ≤ spd t)
    (hne : ∀ t ∈ Icc a b, γ t ≠ p)
    (hpos : ∀ t ∈ Icc a b, 0 ≤ h (γ t) - h p)
    (hderiv_in : ∀ t ∈ Icc a b, 0 ≤ 1 - ⟪γ t - p, τ t⟫ / ‖γ t - p‖) :
    ∀ t ∈ Icc a b, |h (γ t) - h p| ≤ dist p (γ t) := by
  let f : ℝ → ℝ := fun t => ‖γ t - p‖ - (h (γ t) - h p)
  have hf_deriv : ∀ t ∈ Icc a b,
      HasDerivAt f (-(spd t * (1 - ⟪γ t - p, τ t⟫ / ‖γ t - p‖))) t := by
    intro t ht
    have hd1 := hasDerivAt_norm_sub_const (hγ t ht) (hne t ht)
    have hd2 := (hh t ht).sub_const (h p)
    convert hd1.sub hd2 using 1
    rw [real_inner_smul_right]
    ring
  have hf_anti : AntitoneOn f (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · exact fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have htm : t ∈ Icc a b := interior_subset ht
      rw [(hf_deriv t htm).deriv]
      exact neg_nonpos.mpr (mul_nonneg (hspd t htm) (hderiv_in t htm))
  intro t ht
  have hfb : f b = 0 := by simp [f, hgate]
  have hft : 0 ≤ f t := by
    have := hf_anti ht (right_mem_Icc.mpr hab) ht.2
    linarith
  rw [abs_of_nonneg (hpos t ht), dist_eq_norm, norm_sub_rev]
  linarith [show f t = ‖γ t - p‖ - (h (γ t) - h p) from rfl]

/-- 1D Gate-Edge Theorem on the FIRST curve (increasing `u ∈ [a, b]` from left gate endpoint `a`,
    with `q` fixed; used for `a3_L1` at `u = 0` in `#763` and `#761`, and `b3` at `u = 0` in `#746`). -/
theorem gate_edge_label_safe_inc_left
    {γ τ : ℝ → P} {spd : ℝ → ℝ} {h : P → ℝ} {q : P} {a b : ℝ}
    (hab : a ≤ b)
    (hgate : h q - h (γ a) = ‖q - γ a‖)
    (hγ : ∀ u ∈ Icc a b, HasDerivAt γ (spd u • τ u) u)
    (hh : ∀ u ∈ Icc a b, HasDerivAt (fun x => h (γ x)) (spd u) u)
    (hspd : ∀ u ∈ Icc a b, 0 ≤ spd u)
    (hne : ∀ u ∈ Icc a b, γ u ≠ q)
    (hpos : ∀ u ∈ Icc a b, 0 ≤ h q - h (γ u))
    (hderiv_in : ∀ u ∈ Icc a b, 0 ≤ 1 - ⟪q - γ u, τ u⟫ / ‖q - γ u‖) :
    ∀ u ∈ Icc a b, |h q - h (γ u)| ≤ dist (γ u) q := by
  let f : ℝ → ℝ := fun u => ‖q - γ u‖ - (h q - h (γ u))
  have hf_deriv : ∀ u ∈ Icc a b,
      HasDerivAt f (spd u * (1 - ⟪q - γ u, τ u⟫ / ‖q - γ u‖)) u := by
    intro u hu
    have hd1 := hasDerivAt_const_sub_norm (hγ u hu) (hne u hu)
    have hd2 : HasDerivAt (fun x => h q - h (γ x)) (-spd u) u :=
      (hasDerivAt_const u (h q)).sub (hh u hu) |>.congr_deriv (by ring)
    convert hd1.sub hd2 using 1
    rw [real_inner_smul_right]
    ring
  have hf_mono : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun u hu => (hf_deriv u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hf_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hum : u ∈ Icc a b := interior_subset hu
      rw [(hf_deriv u hum).deriv]
      exact mul_nonneg (hspd u hum) (hderiv_in u hum)
  intro u hu
  have hfa : f a = 0 := by simp [f, hgate]
  have hfu : 0 ≤ f u := by
    have := hf_mono (left_mem_Icc.mpr hab) hu hu.1
    linarith
  rw [abs_of_nonneg (hpos u hu), dist_eq_norm, norm_sub_rev]
  linarith [show f u = ‖q - γ u‖ - (h q - h (γ u)) from rfl]

/-- 2D Gate-Corner One-Sided Derivative Theorem (corner at `(u_lo, v_hi)`, moving inward
    along increasing `u` and decreasing `v` — exact geometry of `#746 b3 × a2_L2` at `(0, 1)`
    and `#761 a3_L1 × t3` at `(0, 1)`!).
    Proves `|h (γ₂ v) - h (γ₁ u)| ≤ dist (γ₁ u) (γ₂ v)` across the ENTIRE closed rectangle! -/
theorem gate_corner_label_safe_2d
    {γ₁ τ₁ γ₂ τ₂ : ℝ → P} {spd₁ spd₂ : ℝ → ℝ} {h : P → ℝ}
    {u_lo u_hi v_lo v_hi : ℝ}
    (hu_le : u_lo ≤ u_hi) (hv_le : v_lo ≤ v_hi)
    (hgate : h (γ₂ v_hi) - h (γ₁ u_lo) = ‖γ₂ v_hi - γ₁ u_lo‖)
    (hγ₁ : ∀ u ∈ Icc u_lo u_hi, HasDerivAt γ₁ (spd₁ u • τ₁ u) u)
    (hh₁ : ∀ u ∈ Icc u_lo u_hi, HasDerivAt (fun x => h (γ₁ x)) (spd₁ u) u)
    (hspd₁ : ∀ u ∈ Icc u_lo u_hi, 0 ≤ spd₁ u)
    (hγ₂ : ∀ v ∈ Icc v_lo v_hi, HasDerivAt γ₂ (spd₂ v • τ₂ v) v)
    (hh₂ : ∀ v ∈ Icc v_lo v_hi, HasDerivAt (fun x => h (γ₂ x)) (spd₂ v) v)
    (hspd₂ : ∀ v ∈ Icc v_lo v_hi, 0 ≤ spd₂ v)
    (hne : ∀ u ∈ Icc u_lo u_hi, ∀ v ∈ Icc v_lo v_hi, γ₁ u ≠ γ₂ v)
    (hpos : ∀ u ∈ Icc u_lo u_hi, ∀ v ∈ Icc v_lo v_hi, 0 ≤ h (γ₂ v) - h (γ₁ u))
    (hD1 : ∀ u ∈ Icc u_lo u_hi, ∀ v ∈ Icc v_lo v_hi,
      0 ≤ 1 - ⟪γ₂ v - γ₁ u, τ₁ u⟫ / ‖γ₂ v - γ₁ u‖)
    (hD2 : ∀ u ∈ Icc u_lo u_hi, ∀ v ∈ Icc v_lo v_hi,
      0 ≤ 1 - ⟪γ₂ v - γ₁ u, τ₂ v⟫ / ‖γ₂ v - γ₁ u‖) :
    ∀ u ∈ Icc u_lo u_hi, ∀ v ∈ Icc v_lo v_hi,
      |h (γ₂ v) - h (γ₁ u)| ≤ dist (γ₁ u) (γ₂ v) := by
  -- Step 1: Move along the top edge v = v_hi from u_lo to u (using 1D inc_left)
  have htop : ∀ u ∈ Icc u_lo u_hi, h (γ₂ v_hi) - h (γ₁ u) ≤ ‖γ₂ v_hi - γ₁ u‖ := by
    intro u hu
    have h1 := gate_edge_label_safe_inc_left hu_le hgate hγ₁ hh₁ hspd₁
      (fun x hx => hne x hx v_hi (right_mem_Icc.mpr hv_le))
      (fun x hx => hpos x hx v_hi (right_mem_Icc.mpr hv_le))
      (fun x hx => hD1 x hx v_hi (right_mem_Icc.mpr hv_le)) u hu
    rw [abs_of_nonneg (hpos u hu v_hi (right_mem_Icc.mpr hv_le)), dist_eq_norm, norm_sub_rev] at h1
    exact h1
  -- Step 2: For any fixed u ∈ [u_lo, u_hi], move downward from v_hi to v
  intro u hu v hv
  let f : ℝ → ℝ := fun y => ‖γ₂ y - γ₁ u‖ - (h (γ₂ y) - h (γ₁ u))
  have hf_deriv : ∀ y ∈ Icc v_lo v_hi,
      HasDerivAt f (-(spd₂ y * (1 - ⟪γ₂ y - γ₁ u, τ₂ y⟫ / ‖γ₂ y - γ₁ u‖))) y := by
    intro y hy
    have hd1 := hasDerivAt_norm_sub_const (hγ₂ y hy) (hne u hu y hy).symm
    have hd2 := (hh₂ y hy).sub_const (h (γ₁ u))
    convert hd1.sub hd2 using 1
    rw [real_inner_smul_right]
    ring
  have hf_anti : AntitoneOn f (Icc v_lo v_hi) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc v_lo v_hi)
    · exact fun y hy => (hf_deriv y hy).continuousAt.continuousWithinAt
    · exact fun y hy => (hf_deriv y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      have hym : y ∈ Icc v_lo v_hi := interior_subset hy
      rw [(hf_deriv y hym).deriv]
      exact neg_nonpos.mpr (mul_nonneg (hspd₂ y hym) (hD2 u hu y hym))
  have hf_top : 0 ≤ f v_hi := sub_nonneg.mpr (htop u hu)
  have hf_v : 0 ≤ f v := hf_top.trans (hf_anti hv (right_mem_Icc.mpr hv_le) hv.2)
  rw [abs_of_nonneg (hpos u hu v hv), dist_eq_norm, norm_sub_rev]
  linarith [show f v = ‖γ₂ v - γ₁ u‖ - (h (γ₂ v) - h (γ₁ u)) from rfl]

/-! ## 3. Cauchy-MVT Average-Tangent Divided-by-`s` Fixed-Witness `Four` Theorems -/

private theorem hasDerivAt_coord {γ : ℝ → P} {v : P} {t : ℝ} (k : Fin 2)
    (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun x => γ x k) (v k) t := by
  simpa [Function.comp_def] using
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t hγ

/-- Arbitrary positive-speed Cauchy-MVT coordinate-box enclosure (from right endpoint `b`):
    If `γ` has derivative `spd t • τ t` with `spd t > 0` and `h ∘ γ` has derivative `spd t`
    on `[a, b]`, and `τ t` lies in `[x_lo, x_hi] × [y_lo, y_hi]` on `[a, b]`, then for EVERY
    `u ∈ [a, b)` there exist `s > 0` and `w ∈ [x_lo, x_hi] × [y_lo, y_hi]` such that
    `γ b - γ u = s • w`. -/
theorem avg_chord_coord_box_from_right
    {γ τ : ℝ → P} {spd : ℝ → ℝ} {h : P → ℝ} {a b u x_lo x_hi y_lo y_hi : ℝ}
    (hu_lo : a ≤ u) (hu_lt : u < b)
    (hγ : ∀ t ∈ Icc a b, HasDerivAt γ (spd t • τ t) t)
    (hh : ∀ t ∈ Icc a b, HasDerivAt (fun x => h (γ x)) (spd t) t)
    (hspd : ∀ t ∈ Icc a b, 0 < spd t)
    (hx : ∀ t ∈ Icc a b, x_lo ≤ τ t 0 ∧ τ t 0 ≤ x_hi)
    (hy : ∀ t ∈ Icc a b, y_lo ≤ τ t 1 ∧ τ t 1 ≤ y_hi) :
    ∃ (s : ℝ) (w : P), 0 < s ∧ γ b - γ u = s • w ∧
      (x_lo ≤ w 0 ∧ w 0 ≤ x_hi) ∧ (y_lo ≤ w 1 ∧ w 1 ≤ y_hi) := by
  let g : ℝ → ℝ := fun t => h (γ t)
  have hg_strict : StrictMonoOn g (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b)
    · exact fun t ht => (hh t ht).continuousAt.continuousWithinAt
    · intro t ht
      have htm : t ∈ Icc a b := interior_subset ht
      rw [(hh t htm).deriv]
      exact hspd t htm
  have hs_pos : 0 < g b - g u :=
    sub_pos.mpr (hg_strict ⟨hu_lo, hu_lt.le⟩ (right_mem_Icc.mpr (hu_lo.trans hu_lt.le)) hu_lt)
  set s : ℝ := g b - g u
  set w : P := s⁻¹ • (γ b - γ u)
  have hw_eq : γ b - γ u = s • w := by
    simp only [w, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
  have hcoord : ∀ (k : Fin 2) (lo hi : ℝ),
      (∀ t ∈ Icc a b, lo ≤ τ t k ∧ τ t k ≤ hi) → lo ≤ w k ∧ w k ≤ hi := by
    intro k lo hi hk
    have hfk : ∀ t ∈ Icc u b, HasDerivAt (fun x => γ x k) (spd t * τ t k) t := by
      intro t ht
      have htm : t ∈ Icc a b := ⟨hu_lo.trans ht.1, ht.2⟩
      simpa [PiLp.smul_apply, smul_eq_mul] using hasDerivAt_coord k (hγ t htm)
    have hfk_cont : ContinuousOn (fun x => γ x k) (Icc u b) :=
      fun t ht => (hfk t ht).continuousAt.continuousWithinAt
    have hg_cont : ContinuousOn g (Icc u b) :=
      fun t ht => (hh t ⟨hu_lo.trans ht.1, ht.2⟩).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
      (fun x => γ x k) (fun t => spd t * τ t k) hu_lt hfk_cont
      (fun t ht => hfk t (Ioo_subset_Icc_self ht))
      g spd hg_cont
      (fun t ht => hh t ⟨hu_lo.trans ht.1.le, ht.2.le⟩)
    have hcm : c ∈ Icc a b := ⟨hu_lo.trans hc.1.le, hc.2.le⟩
    have hsc : spd c ≠ 0 := (hspd c hcm).ne'
    have hwk : w k = τ c k := by
      have h1 : (g b - g u) * (spd c * τ c k) = (γ b k - γ u k) * spd c := by
        simpa [g] using hratio
      have h2 : s * τ c k = γ b k - γ u k := by
        apply mul_right_cancel₀ hsc
        linarith
      simp only [w, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [hs_pos.ne']
      linarith
    rw [hwk]
    exact hk c hcm
  exact ⟨s, w, hs_pos, hw_eq, hcoord 0 x_lo x_hi hx, hcoord 1 y_lo y_hi hy⟩

/-- Arbitrary positive-speed Cauchy-MVT coordinate-box enclosure (from left endpoint `a`):
    For EVERY `u ∈ (a, b]` there exist `s > 0` and `w ∈ [x_lo, x_hi] × [y_lo, y_hi]`
    such that `γ u - γ a = s • w`. -/
theorem avg_chord_coord_box_from_left
    {γ τ : ℝ → P} {spd : ℝ → ℝ} {h : P → ℝ} {a b u x_lo x_hi y_lo y_hi : ℝ}
    (hu_gt : a < u) (hu_hi : u ≤ b)
    (hγ : ∀ t ∈ Icc a b, HasDerivAt γ (spd t • τ t) t)
    (hh : ∀ t ∈ Icc a b, HasDerivAt (fun x => h (γ x)) (spd t) t)
    (hspd : ∀ t ∈ Icc a b, 0 < spd t)
    (hx : ∀ t ∈ Icc a b, x_lo ≤ τ t 0 ∧ τ t 0 ≤ x_hi)
    (hy : ∀ t ∈ Icc a b, y_lo ≤ τ t 1 ∧ τ t 1 ≤ y_hi) :
    ∃ (s : ℝ) (w : P), 0 < s ∧ γ u - γ a = s • w ∧
      (x_lo ≤ w 0 ∧ w 0 ≤ x_hi) ∧ (y_lo ≤ w 1 ∧ w 1 ≤ y_hi) := by
  let g : ℝ → ℝ := fun t => h (γ t)
  have hg_strict : StrictMonoOn g (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b)
    · exact fun t ht => (hh t ht).continuousAt.continuousWithinAt
    · intro t ht
      have htm : t ∈ Icc a b := interior_subset ht
      rw [(hh t htm).deriv]
      exact hspd t htm
  have hs_pos : 0 < g u - g a :=
    sub_pos.mpr (hg_strict (left_mem_Icc.mpr (hu_gt.le.trans hu_hi)) ⟨hu_gt.le, hu_hi⟩ hu_gt)
  set s : ℝ := g u - g a
  set w : P := s⁻¹ • (γ u - γ a)
  have hw_eq : γ u - γ a = s • w := by
    simp only [w, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
  have hcoord : ∀ (k : Fin 2) (lo hi : ℝ),
      (∀ t ∈ Icc a b, lo ≤ τ t k ∧ τ t k ≤ hi) → lo ≤ w k ∧ w k ≤ hi := by
    intro k lo hi hk
    have hfk : ∀ t ∈ Icc a u, HasDerivAt (fun x => γ x k) (spd t * τ t k) t := by
      intro t ht
      have htm : t ∈ Icc a b := ⟨ht.1, ht.2.trans hu_hi⟩
      simpa [PiLp.smul_apply, smul_eq_mul] using hasDerivAt_coord k (hγ t htm)
    have hfk_cont : ContinuousOn (fun x => γ x k) (Icc a u) :=
      fun t ht => (hfk t ht).continuousAt.continuousWithinAt
    have hg_cont : ContinuousOn g (Icc a u) :=
      fun t ht => (hh t ⟨ht.1, ht.2.trans hu_hi⟩).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
      (fun x => γ x k) (fun t => spd t * τ t k) hu_gt hfk_cont
      (fun t ht => hfk t (Ioo_subset_Icc_self ht))
      g spd hg_cont
      (fun t ht => hh t ⟨ht.1.le, ht.2.le.trans hu_hi⟩)
    have hcm : c ∈ Icc a b := ⟨hc.1.le, hc.2.le.trans hu_hi⟩
    have hsc : spd c ≠ 0 := (hspd c hcm).ne'
    have hwk : w k = τ c k := by
      have h1 : (g u - g a) * (spd c * τ c k) = (γ u k - γ a k) * spd c := by
        simpa [g] using hratio
      have h2 : s * τ c k = γ u k - γ a k := by
        apply mul_right_cancel₀ hsc
        linarith
      simp only [w, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [hs_pos.ne']
      linarith
    rw [hwk]
    exact hk c hcm
  exact ⟨s, w, hs_pos, hw_eq, hcoord 0 x_lo x_hi hx, hcoord 1 y_lo y_hi hy⟩

/-- Divided-by-`s` Fixed-Witness `Four` Theorem (near witness `w_near` anchored at `p`'s endpoint,
    so `w_near - p = s • w_dir` with `s > 0`; used for `#718` and `#719` with `w_near = P1`). -/
theorem divided_four_from_p_endpoint {D : Set P} {p q w_far w_near w_dir : P} {s : ℝ}
    (hfar : w_far ∈ D) (hnear : w_near ∈ D)
    (hs : 0 < s) (hvec : w_near - p = s • w_dir)
    (hcond :
      (0 < turn p q w_far ∧ det2 (q - p) w_dir < 0 ∧
        turn p q w_far * ⟪w_dir, w_near - q⟫ < det2 (q - p) w_dir * ⟪w_far - p, w_far - q⟫) ∨
      (turn p q w_far < 0 ∧ 0 < det2 (q - p) w_dir ∧
        det2 (q - p) w_dir * ⟪w_far - p, w_far - q⟫ < turn p q w_far * ⟪w_dir, w_near - q⟫)) :
    Four D p q := by
  have hY : turn p q w_near = s * det2 (q - p) w_dir := by
    rw [turn_eq_det2_left, hvec]
    simp only [det2, PiLp.smul_apply, smul_eq_mul]
    ring
  have hdy : ⟪w_near - p, w_near - q⟫ = s * ⟪w_dir, w_near - q⟫ := by
    rw [hvec, real_inner_smul_left]
  rcases hcond with ⟨hX, hYd, hinc⟩ | ⟨hX, hYd, hinc⟩
  · apply four_of_translated hfar hnear hX
    · rw [hY]; exact mul_neg_of_pos_of_neg hs hYd
    · rw [hY, hdy]
      have := mul_lt_mul_of_pos_left hinc hs
      linarith
  · apply four_of_translated_swap hfar hnear hX
    · rw [hY]; exact mul_pos hs hYd
    · rw [hY, hdy]
      have := mul_lt_mul_of_pos_left hinc hs
      linarith

/-- Divided-by-`s` Fixed-Witness `Four` Theorem (near witness `w_near` anchored at `q`'s endpoint,
    so `w_near - q = s • w_dir` with `s > 0`; used for `#763` and `#749` with `w_near = P2`). -/
theorem divided_four_from_q_endpoint {D : Set P} {p q w_far w_near w_dir : P} {s : ℝ}
    (hfar : w_far ∈ D) (hnear : w_near ∈ D)
    (hs : 0 < s) (hvec : w_near - q = s • w_dir)
    (hcond :
      (0 < turn p q w_far ∧ det2 (q - p) w_dir < 0 ∧
        turn p q w_far * ⟪w_near - p, w_dir⟫ < det2 (q - p) w_dir * ⟪w_far - p, w_far - q⟫) ∨
      (turn p q w_far < 0 ∧ 0 < det2 (q - p) w_dir ∧
        det2 (q - p) w_dir * ⟪w_far - p, w_far - q⟫ < turn p q w_far * ⟪w_near - p, w_dir⟫)) :
    Four D p q := by
  have hY : turn p q w_near = s * det2 (q - p) w_dir := by
    rw [turn_eq_det2_right, hvec]
    simp only [det2, PiLp.smul_apply, smul_eq_mul]
    ring
  have hdy : ⟪w_near - p, w_near - q⟫ = s * ⟪w_near - p, w_dir⟫ := by
    rw [hvec, real_inner_smul_right]
  rcases hcond with ⟨hX, hYd, hinc⟩ | ⟨hX, hYd, hinc⟩
  · apply four_of_translated hfar hnear hX
    · rw [hY]; exact mul_neg_of_pos_of_neg hs hYd
    · rw [hY, hdy]
      have := mul_lt_mul_of_pos_left hinc hs
      linarith
  · apply four_of_translated_swap hfar hnear hX
    · rw [hY]; exact mul_pos hs hYd
    · rw [hY, hdy]
      have := mul_lt_mul_of_pos_left hinc hs
      linarith

/-- Complete closed gate-corner assembly (`#718` & `#763` pattern):
    If `u = u_hi` is label-safe and every `u < u_hi` satisfies `Four D (γ₁ u) (γ₂ v)`,
    then EVERY `(u, v) ∈ [u_lo, u_hi] × [v_lo, v_hi]` satisfies `Passed D tag h`! -/
theorem gate_corner_complete_right_u {D : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {γ₁ γ₂ : ℝ → P} {u_lo u_hi v_lo v_hi : ℝ}
    (hedge : ∀ v ∈ Icc v_lo v_hi, |h (γ₂ v) - h (γ₁ u_hi)| ≤ dist (γ₁ u_hi) (γ₂ v))
    (hopen : ∀ u ∈ Ico u_lo u_hi, ∀ v ∈ Icc v_lo v_hi, Four D (γ₁ u) (γ₂ v)) :
    ∀ u ∈ Icc u_lo u_hi, ∀ v ∈ Icc v_lo v_hi, Passed D tag h (γ₁ u) (γ₂ v) := by
  intro u hu v hv
  rcases hu.2.eq_or_lt with rfl | hlt
  · exact Or.inl (hedge v hv)
  · exact passed_of_four (hopen u ⟨hu.1, hlt⟩ v hv)

/-- Symmetric closed gate-corner assembly (`#763` pattern: `v = v_lo` is label-safe,
    every `v > v_lo` satisfies `Four D (γ₁ u) (γ₂ v)`). -/
theorem gate_corner_complete_left_v {D : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {γ₁ γ₂ : ℝ → P} {u_lo u_hi v_lo v_hi : ℝ}
    (hedge : ∀ u ∈ Icc u_lo u_hi, |h (γ₂ v_lo) - h (γ₁ u)| ≤ dist (γ₁ u) (γ₂ v_lo))
    (hopen : ∀ u ∈ Icc u_lo u_hi, ∀ v ∈ Ioc v_lo v_hi, Four D (γ₁ u) (γ₂ v)) :
    ∀ u ∈ Icc u_lo u_hi, ∀ v ∈ Icc v_lo v_hi, Passed D tag h (γ₁ u) (γ₂ v) := by
  intro u hu v hv
  rcases hv.1.eq_or_lt with rfl | hgt
  · exact Or.inl (hedge u hu)
  · exact passed_of_four (hopen u hu v ⟨hgt, hv.2⟩)

/-! ## 4. Exact 1D Same-Strip Edge Reduction & Complete Assembly (`#719`, `#749`) -/

/-- Exact assembly for `#719 (t2 × t3)` on `[0, 1] × [0, 1]`:
    Combines:
      1) Body `[0, u_cut] × [0, 1]` via `Passed` (Arb `Four`),
      2) Right band `[u_cut, 1) × [0, 1]` via divided-by-`s` `Four`,
      3) Gate point `(1, 0)` via exact gate equality,
      4) 1D right edge `{1} × [v_tail, 1]` via 1D Arb `Four`,
      5) Tiny 1D strip tail `{1} × (0, v_tail]` via exact coincidence `t2 1 = b3 0`
         reducing to `CellOK` on `b3 × t3` (`#747`, `Verify.Tests` `rail` branch). -/
theorem pair719_complete_assembly
    {D : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {t2 t3 b3 : ℝ → P} {u_cut v_tail : ℝ}
    (hcoinc : t2 1 = b3 0)
    (hgate : |h (t3 0) - h (t2 1)| = dist (t2 1) (t3 0))
    (hbody : ∀ u ∈ Icc 0 u_cut, ∀ v ∈ Icc 0 1, Passed D tag h (t2 u) (t3 v))
    (hband : ∀ u ∈ Ico u_cut 1, ∀ v ∈ Icc 0 1, Four D (t2 u) (t3 v))
    (hedge_1d : ∀ v ∈ Icc v_tail 1, Four D (t2 1) (t3 v))
    (hstrip_tail : ∀ v ∈ Ioc 0 v_tail,
      ∀ s w, Support D (b3 0) (t3 v) s w → dist (b3 0) (t3 v) < |h (t3 v) - h (b3 0)| →
        tag (b3 0) (t3 v)) :
    ∀ u ∈ Icc 0 1, ∀ v ∈ Icc 0 1,
      ∀ s w, Support D (t2 u) (t3 v) s w → dist (t2 u) (t3 v) < |h (t3 v) - h (t2 u)| →
        tag (t2 u) (t3 v) := by
  intro u hu v hv s w supp gap
  by_cases h1 : u ≤ u_cut
  · exact passed_sound (hbody u ⟨hu.1, h1⟩ v hv) supp gap
  · have h1' : u_cut < u := not_le.mp h1
    rcases hu.2.eq_or_lt with rfl | hlt
    · rcases hv.1.eq_or_lt with rfl | hv_pos
      · exact passed_sound (passed_of_gate_eq hgate) supp gap
      · by_cases hvt : v_tail ≤ v
        · exact passed_sound (passed_of_four (hedge_1d v ⟨hvt, hv.2⟩)) supp gap
        · have hvt' : v < v_tail := not_le.mp hvt
          rw [hcoinc] at supp gap ⊢
          exact hstrip_tail v ⟨hv_pos, hvt'.le⟩ s w supp gap
    · exact passed_sound (passed_of_four (hband u ⟨h1'.le, hlt⟩ v hv)) supp gap

/-- Exact assembly for `#749 (b3 × b4)` on `[0, 1] × [0, 1]`:
    Combines body `[0, 1] × [v_cut, 1]`, bottom band `[0, 1] × (0, v_cut]`,
    gate point `(1, 0)`, 1D bottom edge `[0, u_tail] × {0}`, and tiny 1D strip tail
    `(u_tail, 1) × {0}` via exact coincidence `b4 0 = t3 1` reducing to `b3 × t3`. -/
theorem pair749_complete_assembly
    {D : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {b3 b4 t3 : ℝ → P} {v_cut u_tail : ℝ}
    (hcoinc : b4 0 = t3 1)
    (hgate : |h (b4 0) - h (b3 1)| = dist (b3 1) (b4 0))
    (hbody : ∀ u ∈ Icc 0 1, ∀ v ∈ Icc v_cut 1, Passed D tag h (b3 u) (b4 v))
    (hband : ∀ u ∈ Icc 0 1, ∀ v ∈ Ioc 0 v_cut, Four D (b3 u) (b4 v))
    (hedge_1d : ∀ u ∈ Icc 0 u_tail, Four D (b3 u) (b4 0))
    (hstrip_tail : ∀ u ∈ Ioo u_tail 1,
      ∀ s w, Support D (b3 u) (t3 1) s w → dist (b3 u) (t3 1) < |h (t3 1) - h (b3 u)| →
        tag (b3 u) (t3 1)) :
    ∀ u ∈ Icc 0 1, ∀ v ∈ Icc 0 1,
      ∀ s w, Support D (b3 u) (b4 v) s w → dist (b3 u) (b4 v) < |h (b4 v) - h (b3 u)| →
        tag (b3 u) (b4 v) := by
  intro u hu v hv s w supp gap
  by_cases h1 : v_cut ≤ v
  · exact passed_sound (hbody u hu v ⟨h1, hv.2⟩) supp gap
  · have h1' : v < v_cut := not_le.mp h1
    rcases hv.1.eq_or_lt with rfl | hv_pos
    · rcases hu.2.eq_or_lt with rfl | hu_lt
      · exact passed_sound (passed_of_gate_eq hgate) supp gap
      · by_cases hut : u ≤ u_tail
        · exact passed_sound (passed_of_four (hedge_1d u ⟨hu.1, hut⟩)) supp gap
        · have hut' : u_tail < u := not_le.mp hut
          rw [hcoinc] at supp gap ⊢
          exact hstrip_tail u ⟨hut', hu_lt⟩ s w supp gap
    · exact passed_sound (passed_of_four (hband u hu v ⟨hv_pos, h1'.le⟩)) supp gap

/-! ## 5. Exact Kernel Ledger Audit for Group C (23 cells) & Full `11/12` Non-Adj (27 cells) -/

open CoverageLedger

/-- The 4 Block-11 non-adjacent arc pairs assigned to Group C (`C.csv`: #601, #602, #603, #616). -/
def groupC_11 : List (SiteP × SiteP) :=
  [(.a_tail, .a_mid), (.a_tail, .b_next2), (.a_tail, .a_head), (.t_next, .a_head)]

/-- The 3 Block-11 non-adjacent arc pairs already certified `ARB_LABEL_SAFE` (#614, #627, #628). -/
def labelSafe_11 : List (SiteP × SiteP) :=
  [(.t_next, .a_mid), (.a_mid, .b_next2), (.a_mid, .a_head)]

/-- The 19 Block-12 non-adjacent arc pairs assigned to Group C (`C.csv`: #704..#764). -/
def groupC_12 : List (SiteP × SiteP) :=
  [ (.a_tail, .a_tail), (.a_tail, .t_next), (.a_tail, .a_mid), (.a_tail, .b_next2), (.a_tail, .a_head),
    (.t_next, .a_tail), (.t_next, .t_next), (.t_next, .a_mid), (.t_next, .b_next2), (.t_next, .a_head),
    (.a_mid,  .a_mid),  (.a_mid,  .b_next2), (.a_mid,  .a_head),
    (.b_next2, .a_tail), (.b_next2, .b_next2), (.b_next2, .a_head),
    (.a_head, .t_next), (.a_head, .b_next2), (.a_head, .a_head) ]

/-- The 1 Block-12 non-adjacent arc pair already certified `ARB_LABEL_SAFE` (#760: a3_L1 × a2_L2). -/
def labelSafe_12 : List (SiteP × SiteP) :=
  [(.a_head, .a_tail)]

theorem card_groupC_11 : groupC_11.length = 4 := rfl
theorem card_groupC_12 : groupC_12.length = 19 := rfl
theorem card_groupC_total : groupC_11.length + groupC_12.length = 23 := rfl
theorem nodup_groupC_11 : groupC_11.Nodup := by decide
theorem nodup_groupC_12 : groupC_12.Nodup := by decide

private theorem mem_pairs11_iff (a b : SiteP) : (a, b) ∈ pairs11 ↔ a.idx ≤ b.idx := by
  simp only [pairs11, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨x, _, y, ⟨_, hxy⟩, heq⟩
    cases heq
    exact hxy
  · intro h
    exact ⟨a, mem_allP a, b, ⟨mem_allP b, h⟩, rfl⟩

/-- Exact kernel verification: `groupC_11 ∪ labelSafe_11` exhausts ALL 7 Block-11
    `NON_ADJ_ARC_PAIR` cells in `CoverageLedger.pairs11` with zero omissions and zero extras. -/
theorem block11_nonAdj_exhaustive :
    (pairs11.filter fun p => classify11 p.1 p.2 == .nonAdjArcPair).length = 7 ∧
    (∀ a b : SiteP, (a, b) ∈ pairs11 →
      (classify11 a b = .nonAdjArcPair ↔
        (a, b) ∈ groupC_11 ∨ (a, b) ∈ labelSafe_11)) := by
  constructor
  · decide
  · intro a b hp
    rw [mem_pairs11_iff] at hp
    revert hp
    cases a <;> cases b <;> decide

/-- Exact kernel verification: `groupC_12 ∪ labelSafe_12` exhausts ALL 20 Block-12
    `NON_ADJ_ARC_PAIR` cells in `CoverageLedger.pairs12` with zero omissions and zero extras. -/
theorem block12_nonAdj_exhaustive :
    (pairs12.filter fun p => classify12 p.1 p.2 == .nonAdjArcPair).length = 20 ∧
    (∀ a b : SiteP,
      classify12 a b = .nonAdjArcPair ↔
        (a, b) ∈ groupC_12 ∨ (a, b) ∈ labelSafe_12) := by
  constructor
  · decide
  · intro a b
    cases a <;> cases b <;> decide

/-- Every Group-C cell lies 100% in `pool` (`bodySet`), so all witnesses must come from `bodySet`. -/
theorem groupC_all_in_pool :
    (∀ p ∈ groupC_11, p.1.inPool = true ∧ p.2.inPool = true) ∧
    (∀ p ∈ groupC_12, p.1.inPool = true ∧ p.2.inPool = true) :=
  ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩

/-- Right-arm to left-arm mirror transport for any Group-C pair certified by label safety
    or `Four bodySet` (directly connecting `Lean12C` certificates to left-arm `bodySet'`). -/
theorem groupC_mirror_transport {D D' : Set P} {tag' : P → P → Prop} {h : P → ℝ} {p q : P}
    (hD : ∀ z ∈ D, yAxisMirror.f z ∈ D')
    (hodd : ∀ z, h (yAxisMirror.f z) = -h z)
    (hc : |h q - h p| ≤ dist p q ∨ Four D p q ∨ Four D q p) :
    Passed D' tag' h (yAxisMirror.f p) (yAxisMirror.f q) := by
  rcases mirror_preserves_label_and_four hD hodd hc with hlab | hf1 | hf2
  · exact Or.inl hlab
  · exact Or.inr (Or.inr (Or.inl hf1))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hf2)))

/-- `Four` monotonicity in the witness set: any certificate using a strictly smaller
    pool-only witness set `D₀ ⊆ W.bodySet` automatically yields `Four W.bodySet p q`. -/
theorem four_mono_witness {D₀ D : Set P} {p q : P} (hsub : D₀ ⊆ D) (hf : Four D₀ p q) :
    Four D p q := by
  obtain ⟨a, ha, b, hb, h1, h2, h3⟩ := hf
  exact ⟨a, hsub ha, b, hsub hb, h1, h2, h3⟩

end
end Lean12C
end DT

#print axioms DT.Lean12C.turn_eq_det2_left
#print axioms DT.Lean12C.turn_eq_det2_right
#print axioms DT.Lean12C.inc_eq_translated_dot
#print axioms DT.Lean12C.four_of_translated
#print axioms DT.Lean12C.four_of_translated_swap
#print axioms DT.Lean12C.abs_label_le_dist_of_sq
#print axioms DT.Lean12C.passed_of_label_sq
#print axioms DT.Lean12C.passed_of_four
#print axioms DT.Lean12C.passed_of_gate_eq
#print axioms DT.Lean12C.hasDerivAt_norm_sub_const
#print axioms DT.Lean12C.hasDerivAt_const_sub_norm
#print axioms DT.Lean12C.gate_edge_label_safe_inc_right
#print axioms DT.Lean12C.gate_edge_label_safe_dec_right
#print axioms DT.Lean12C.gate_edge_label_safe_inc_left
#print axioms DT.Lean12C.gate_corner_label_safe_2d
#print axioms DT.Lean12C.avg_chord_coord_box_from_right
#print axioms DT.Lean12C.avg_chord_coord_box_from_left
#print axioms DT.Lean12C.divided_four_from_p_endpoint
#print axioms DT.Lean12C.divided_four_from_q_endpoint
#print axioms DT.Lean12C.gate_corner_complete_right_u
#print axioms DT.Lean12C.gate_corner_complete_left_v
#print axioms DT.Lean12C.pair719_complete_assembly
#print axioms DT.Lean12C.pair749_complete_assembly
#print axioms DT.Lean12C.card_groupC_11
#print axioms DT.Lean12C.card_groupC_12
#print axioms DT.Lean12C.card_groupC_total
#print axioms DT.Lean12C.nodup_groupC_11
#print axioms DT.Lean12C.nodup_groupC_12
#print axioms DT.Lean12C.block11_nonAdj_exhaustive
#print axioms DT.Lean12C.block12_nonAdj_exhaustive
#print axioms DT.Lean12C.groupC_all_in_pool
#print axioms DT.Lean12C.groupC_mirror_transport
#print axioms DT.Lean12C.four_mono_witness
