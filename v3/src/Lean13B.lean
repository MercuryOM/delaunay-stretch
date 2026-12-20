import Main
import Power
import Crossing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open scoped RealInnerProductSpace
open DT

namespace Lean13B
noncomputable section

/-!
# Lean13B: Crossing of Non-Empty-Disk Clear Chords by Uncrossable Empty-Disk Face Boundaries

This module resolves Task B of Lean13 without presupposing any `DT.Mesh`:

1. **Inversion & Supporting Line (`exists_supporting_line`)**:
   Given a finite point set `S : Finset P` and `x, y ∈ S` (`x ≠ y`) with `Clear S x y` and
   `¬ EmptyDisk S x y`, inverting `S \ {x}` about `x` via `z ↦ (z - x) / ‖z - x‖^2` and
   minimizing the ray-intercept affine maximum produces a supporting line `⟪·, w⟫ = 1`
   intersecting the `y'`-ray strictly beyond `y'` (`λ > 1`), with inverted sites on both
   sides of the ray.

2. **Collinear-Face Adjacent Bracketing (`non_emptyDisk_clear_crossed_by_faceBoundary`)**:
   Among all inverted sites on the supporting line `⟪·, w⟫ = 1` (corresponding to all
   cocircular sites of `S \ {x}` on the empty circle through `x`), taking the two adjacent
   sites `a, b` strictly bracketing the `y'`-ray direction yields:
   - `EmptyDisk S a b` with an empty circle `C` passing through `x, a, b`,
   - `FaceBoundary S a b`: every site `z ∈ S` on `∂C` satisfies `turn a b z ≤ 0`,
   - `Cuts x y a b` and `∃ z, Inside x z y ∧ Inside a z b`.

3. **Uncrossability & Forced Inclusion (`faceBoundary_uncrossable`,
   `faceBoundary_mem_of_maxEmpty`, `non_emptyDisk_clear_crossed_by_maxEmpty`,
   `maximal_of_maxEmpty`)**:
   Any two intersecting `EmptyDisk S` segments must share both empty circles; consequently,
   no `EmptyDisk S` edge can properly cross a `FaceBoundary S` edge. Therefore every
   `FaceBoundary S` edge must belong to any maximal non-crossing `EmptyDisk S` subfamily `E`,
   so every non-empty-disk `Clear` chord `xy` is crossed by a selected edge in `E`,
   closing the geometric core of `Mesh.maximal`.

4. **Cocircular Degeneration Counterexample (`counterexample_extreme_crossed`)**:
   An explicit 5-point configuration proving that when ≥ 3 inverted points are collinear on
   the supporting line, taking the extreme convex-hull endpoints yields a cocircular diagonal
   crossed by another `EmptyDisk` edge, whereas the adjacent bracketing pair is an uncrossable
   `FaceBoundary` edge.
-/

/-! ## Section 1: Planar Coordinate, Turn, and Collinearity Lemmas -/

def mkP (a b : ℝ) : P := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then a else b)

@[simp] theorem mkP_zero (a b : ℝ) : mkP a b 0 = a := rfl
@[simp] theorem mkP_one (a b : ℝ) : mkP a b 1 = b := rfl

def perp (v : P) : P := mkP (-v 1) (v 0)

@[simp] theorem perp_zero (v : P) : perp v 0 = -v 1 := rfl
@[simp] theorem perp_one (v : P) : perp v 1 = v 0 := rfl

theorem inner_eq (u v : P) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem norm_sq_eq (v : P) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]
  ring

theorem dist_sq_eq (u v : P) : dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_eq]
  simp [PiLp.sub_apply]

theorem turn_eq_inner_perp (y p : P) : turn 0 y p = ⟪perp y, p⟫ := by
  simp only [turn, inner_eq, perp_zero, perp_one, PiLp.zero_apply]
  ring

theorem turn_swap (a b c : P) : turn b a c = -turn a b c := by
  unfold turn; ring

theorem turn_cyclic (a b c : P) : turn a b c = turn c a b := by
  unfold turn; ring

theorem turn_along (a b u v : P) (t : ℝ) :
    turn a b (along u v t) = (1 - t) * turn a b u + t * turn a b v := by
  simp only [turn, along, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem turn_self_along (a b : P) (t : ℝ) : turn a b (along a b t) = 0 := by
  simp only [turn, along, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem collinear_eq_along {a b u : P} (hab : a ≠ b) (hcol : turn a b u = 0) :
    ∃ t : ℝ, u = along a b t := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hnorm : ‖b - a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hba)
  let t : ℝ := ⟪u - a, b - a⟫ / ‖b - a‖ ^ 2
  refine ⟨t, ?_⟩
  apply PiLp.ext
  intro i
  have hnorm' : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 ≠ 0 := by
    simpa [norm_sq_eq, PiLp.sub_apply] using hnorm
  have ht : t =
      ((u 0 - a 0) * (b 0 - a 0) + (u 1 - a 1) * (b 1 - a 1)) /
        ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) := by
    simp [t, inner_eq, norm_sq_eq, PiLp.sub_apply]
  unfold turn at hcol
  fin_cases i
  · change u 0 = (1 - t) * a 0 + t * b 0
    rw [ht]
    field_simp [hnorm']
    linear_combination (a 1 - b 1) * hcol
  · change u 1 = (1 - t) * a 1 + t * b 1
    rw [ht]
    field_simp [hnorm']
    linear_combination (b 0 - a 0) * hcol

theorem on_circle_and_line_eq {c a b u : P} (hab : a ≠ b)
    (hca : dist c a = dist c b) (hcu : dist c u = dist c a) (hcol : turn a b u = 0) :
    u = a ∨ u = b := by
  obtain ⟨t, rfl⟩ := collinear_eq_along hab hcol
  have hv := variance a b c t
  rw [hcu, ← hca] at hv
  have hdist : dist a b ^ 2 > 0 := pow_pos (dist_pos.mpr hab) 2
  have hmul : t * (1 - t) * dist a b ^ 2 = 0 := by linarith
  have ht : t * (1 - t) = 0 := (mul_eq_zero.mp hmul).resolve_right hdist.ne'
  rcases mul_eq_zero.mp ht with rfl | h1
  · left; simp [along]
  · right
    have ht1 : t = 1 := by linarith
    simp [along, ht1]

theorem emptyDisk_clear {S : Finset P} {a b : P} (hab : a ≠ b) (hd : EmptyDisk S a b) :
    Clear S a b := by
  obtain ⟨c, hcab, hempty⟩ := hd
  intro z hz hinside
  obtain ⟨t, ht0, ht1, rfl⟩ := param hinside
  have hv := variance a b c t
  have hle : dist c a ^ 2 ≤ dist c (along a b t) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (hempty _ hz) 2
  have hpos : 0 < t * (1 - t) * dist a b ^ 2 :=
    mul_pos (mul_pos ht0 (sub_pos.mpr ht1)) (pow_pos (dist_pos.mpr hab) 2)
  rw [← hcab] at hv
  nlinarith

/-! ## Section 2: Cocircularity of Crossing Empty-Disk Edges and Uncrossability of Face Boundaries -/

/-- Oriented empty-disk face boundary condition: all sites on the empty circle lie in one
closed half-plane determined by the chord `a b`. -/
def FaceBoundarySide (S : Finset P) (c a b : P) : Prop :=
  dist c a = dist c b ∧
  (∀ z ∈ S, dist c a ≤ dist c z) ∧
  (∀ z ∈ S, dist c z = dist c a → turn a b z ≤ 0)

/-- Unoriented empty-disk face boundary predicate (symmetric in `a` and `b`). -/
def FaceBoundary (S : Finset P) (a b : P) : Prop :=
  ∃ c : P, dist c a = dist c b ∧
    (∀ z ∈ S, dist c a ≤ dist c z) ∧
    ((∀ z ∈ S, dist c z = dist c a → turn a b z ≤ 0) ∨
     (∀ z ∈ S, dist c z = dist c a → 0 ≤ turn a b z))

theorem faceBoundary_of_side {S : Finset P} {c a b : P} (h : FaceBoundarySide S c a b) :
    FaceBoundary S a b :=
  ⟨c, h.1, h.2.1, Or.inl h.2.2⟩

theorem faceBoundary_emptyDisk {S : Finset P} {a b : P} (h : FaceBoundary S a b) :
    EmptyDisk S a b := by
  obtain ⟨c, hcab, hempty, _⟩ := h
  exact ⟨c, hcab, hempty⟩

theorem faceBoundary_symm {S : Finset P} {a b : P} (h : FaceBoundary S a b) :
    FaceBoundary S b a := by
  obtain ⟨c, hcab, hempty, hside⟩ := h
  refine ⟨c, hcab.symm, fun z hz => hcab ▸ hempty z hz, ?_⟩
  rcases hside with hle | hge
  · right
    intro z hz heq
    have := hle z hz (heq.trans hcab.symm)
    rw [turn_swap]; linarith
  · left
    intro z hz heq
    have := hge z hz (heq.trans hcab.symm)
    rw [turn_swap]; linarith

/-- Two intersecting `EmptyDisk` chords share both empty circles (all four endpoints are
cocircular on each disk). No `Mesh` is presupposed. -/
theorem emptyDisk_cross_cocircular {S : Finset P} {a b u v z ca cu : P}
    (ha : a ∈ S) (hb : b ∈ S) (hu : u ∈ S) (hv : v ∈ S)
    (hca : dist ca a = dist ca b) (hea : ∀ p ∈ S, dist ca a ≤ dist ca p)
    (hcu : dist cu u = dist cu v) (heu : ∀ p ∈ S, dist cu u ≤ dist cu p)
    (hzab : Inside a z b) (hzuv : Inside u z v) :
    dist ca u = dist ca a ∧ dist ca v = dist ca a ∧
    dist cu a = dist cu u ∧ dist cu b = dist cu u := by
  obtain ⟨t, ht0, ht1, hzt⟩ := param hzab
  obtain ⟨s, hs0, hs1, hzs⟩ := param hzuv
  have pow_diff_ab :
      (dist ca z ^ 2 - dist ca a ^ 2) - (dist cu z ^ 2 - dist cu u ^ 2) =
      -((1 - t) * (dist cu a ^ 2 - dist cu u ^ 2) + t * (dist cu b ^ 2 - dist cu u ^ 2)) := by
    rw [hzt, variance a b ca t, variance a b cu t, ← hca]
    ring
  have pow_diff_uv :
      (dist cu z ^ 2 - dist cu u ^ 2) - (dist ca z ^ 2 - dist ca a ^ 2) =
      -((1 - s) * (dist ca u ^ 2 - dist ca a ^ 2) + s * (dist ca v ^ 2 - dist ca a ^ 2)) := by
    rw [hzs, variance u v cu s, variance u v ca s, ← hcu]
    ring
  have hda : 0 ≤ dist cu a ^ 2 - dist cu u ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg (heu a ha) 2)
  have hdb : 0 ≤ dist cu b ^ 2 - dist cu u ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg (heu b hb) 2)
  have hdu : 0 ≤ dist ca u ^ 2 - dist ca a ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg (hea u hu) 2)
  have hdv : 0 ≤ dist ca v ^ 2 - dist ca a ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg (hea v hv) 2)
  have hsum :
      (1 - t) * (dist cu a ^ 2 - dist cu u ^ 2) + t * (dist cu b ^ 2 - dist cu u ^ 2) +
      (1 - s) * (dist ca u ^ 2 - dist ca a ^ 2) + s * (dist ca v ^ 2 - dist ca a ^ 2) = 0 := by
    linarith
  have h1 : 0 ≤ (1 - t) * (dist cu a ^ 2 - dist cu u ^ 2) := mul_nonneg (by linarith) hda
  have h2 : 0 ≤ t * (dist cu b ^ 2 - dist cu u ^ 2) := mul_nonneg ht0.le hdb
  have h3 : 0 ≤ (1 - s) * (dist ca u ^ 2 - dist ca a ^ 2) := mul_nonneg (by linarith) hdu
  have h4 : 0 ≤ s * (dist ca v ^ 2 - dist ca a ^ 2) := mul_nonneg hs0.le hdv
  have eq1 : (1 - t) * (dist cu a ^ 2 - dist cu u ^ 2) = 0 := by linarith
  have eq2 : t * (dist cu b ^ 2 - dist cu u ^ 2) = 0 := by linarith
  have eq3 : (1 - s) * (dist ca u ^ 2 - dist ca a ^ 2) = 0 := by linarith
  have eq4 : s * (dist ca v ^ 2 - dist ca a ^ 2) = 0 := by linarith
  have sq_eq : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x ^ 2 - y ^ 2 = 0 → x = y := by
    intro x y hx hy h
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact sq_eq dist_nonneg dist_nonneg ((mul_eq_zero.mp eq3).resolve_left (by linarith))
  · exact sq_eq dist_nonneg dist_nonneg ((mul_eq_zero.mp eq4).resolve_left hs0.ne')
  · exact sq_eq dist_nonneg dist_nonneg ((mul_eq_zero.mp eq1).resolve_left (by linarith))
  · exact sq_eq dist_nonneg dist_nonneg ((mul_eq_zero.mp eq2).resolve_left ht0.ne')

/-- No `EmptyDisk` edge can properly cross a `FaceBoundary` edge. No `Mesh` is presupposed. -/
theorem faceBoundary_uncrossable {S : Finset P} {a b u v z : P}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v)
    (hfb : FaceBoundary S a b) (hed : EmptyDisk S u v)
    (hzab : Inside a z b) (hzuv : Inside u z v) :
    (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  obtain ⟨ca, hca, hea, hside⟩ := hfb
  obtain ⟨cu, hcu, heu⟩ := hed
  obtain ⟨hcau, hcav, _, _⟩ :=
    emptyDisk_cross_cocircular ha hb hu hv hca hea hcu heu hzab hzuv
  obtain ⟨t, _, _, hzt⟩ := param hzab
  obtain ⟨s, hs0, hs1, hzs⟩ := param hzuv
  have htz : turn a b z = 0 := by rw [hzt]; exact turn_self_along a b t
  have hlin : (1 - s) * turn a b u + s * turn a b v = 0 := by
    rw [← turn_along a b u v s, ← hzs, htz]
  have hcol_uv : turn a b u = 0 ∧ turn a b v = 0 := by
    rcases hside with hle | hge
    · have htu : turn a b u ≤ 0 := hle u hu hcau
      have htv : turn a b v ≤ 0 := hle v hv hcav
      constructor <;> nlinarith
    · have htu : 0 ≤ turn a b u := hge u hu hcau
      have htv : 0 ≤ turn a b v := hge v hv hcav
      constructor <;> nlinarith
  have hu_ab := on_circle_and_line_eq hab hca hcau hcol_uv.1
  have hv_ab := on_circle_and_line_eq hab hca hcav hcol_uv.2
  rcases hu_ab with rfl | rfl <;> rcases hv_ab with rfl | rfl
  · exact (huv rfl).elim
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact (huv rfl).elim

/-! ## Section 3: Inversion Centered at `x` -/

/-- Circle inversion centered at `x`: `z ↦ (z - x) / ‖z - x‖^2`. -/
def inv (x z : P) : P := (‖z - x‖ ^ 2)⁻¹ • (z - x)

theorem norm_sq_inv {x z : P} (h : z ≠ x) : ‖inv x z‖ ^ 2 = (‖z - x‖ ^ 2)⁻¹ := by
  have hpos : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hpos2 : 0 < ‖z - x‖ ^ 2 := pow_pos hpos 2
  unfold inv
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos2), mul_pow, inv_pow]
  field_simp [hpos2.ne']

theorem inv_ne_zero {x z : P} (h : z ≠ x) : inv x z ≠ 0 := by
  have hpos2 : 0 < ‖z - x‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) 2
  have hsq : 0 < ‖inv x z‖ ^ 2 := by rw [norm_sq_inv h]; exact inv_pos.mpr hpos2
  intro h0
  rw [h0, norm_zero] at hsq
  linarith

theorem inv_sub_eq {x z : P} (h : z ≠ x) : z - x = (‖inv x z‖ ^ 2)⁻¹ • inv x z := by
  have hpos2 : 0 < ‖z - x‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) 2
  rw [norm_sq_inv h, inv_inv]
  unfold inv
  rw [smul_smul, mul_inv_cancel₀ hpos2.ne', one_smul]

theorem inv_injective {x z₁ z₂ : P} (h₁ : z₁ ≠ x) (h₂ : z₂ ≠ x)
    (heq : inv x z₁ = inv x z₂) : z₁ = z₂ := by
  have hsub : z₁ - x = z₂ - x := by
    rw [inv_sub_eq h₁, inv_sub_eq h₂, heq]
  exact sub_left_inj.mp hsub

/-- Exact power-of-point identity under inversion: a disk through `x` with center
`x + (1/2) • w` corresponds to the half-space `⟪inv x z, w⟫ ≤ 1`. -/
theorem inv_disk_power (x w z : P) (h : z ≠ x) :
    dist (x + (1 / 2 : ℝ) • w) z ^ 2 - dist (x + (1 / 2 : ℝ) • w) x ^ 2 =
      ‖z - x‖ ^ 2 * (1 - ⟪inv x z, w⟫) := by
  have hpos2 : ‖z - x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
  unfold inv
  rw [real_inner_smul_left]
  simp only [dist_sq_eq, inner_eq, norm_sq_eq, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]
  have hpos2' : (z 0 - x 0) ^ 2 + (z 1 - x 1) ^ 2 ≠ 0 := by
    simpa [norm_sq_eq, PiLp.sub_apply] using hpos2
  field_simp [hpos2']
  ring

theorem emptyDisk_of_halfspace {S : Finset P} {x y w : P} (hy : y ≠ x)
    (hwy : ⟪inv x y, w⟫ = 1) (hw : ∀ z ∈ S, z ≠ x → ⟪inv x z, w⟫ ≤ 1) :
    EmptyDisk S x y := by
  let c := x + (1 / 2 : ℝ) • w
  refine ⟨c, ?_, ?_⟩
  · have hp := inv_disk_power x w y hy
    rw [hwy, sub_self, mul_zero] at hp
    have hsq : dist c y ^ 2 = dist c x ^ 2 := sub_eq_zero.mp hp
    nlinarith [dist_nonneg (x := c) (y := x), dist_nonneg (x := c) (y := y)]
  · intro z hz
    by_cases hzx : z = x
    · subst hzx; exact le_rfl
    · have hp := inv_disk_power x w z hzx
      have h1 : 0 ≤ 1 - ⟪inv x z, w⟫ := sub_nonneg.mpr (hw z hz hzx)
      have h2 : 0 ≤ ‖z - x‖ ^ 2 * (1 - ⟪inv x z, w⟫) := mul_nonneg (sq_nonneg _) h1
      have hsq : dist c x ^ 2 ≤ dist c z ^ 2 := by linarith
      nlinarith [dist_nonneg (x := c) (y := x), dist_nonneg (x := c) (y := z)]

theorem turn_inv_orig {x a b : P} (ha : a ≠ x) (hb : b ≠ x) :
    turn x a b = (‖inv x a‖ ^ 2 * ‖inv x b‖ ^ 2)⁻¹ * turn 0 (inv x a) (inv x b) := by
  have ha' := inv_sub_eq ha
  have hb' := inv_sub_eq hb
  have ha0 : a 0 - x 0 = (‖inv x a‖ ^ 2)⁻¹ * inv x a 0 := by
    simpa [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using congrArg (fun p : P => p 0) ha'
  have ha1 : a 1 - x 1 = (‖inv x a‖ ^ 2)⁻¹ * inv x a 1 := by
    simpa [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using congrArg (fun p : P => p 1) ha'
  have hb0 : b 0 - x 0 = (‖inv x b‖ ^ 2)⁻¹ * inv x b 0 := by
    simpa [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using congrArg (fun p : P => p 0) hb'
  have hb1 : b 1 - x 1 = (‖inv x b‖ ^ 2)⁻¹ * inv x b 1 := by
    simpa [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using congrArg (fun p : P => p 1) hb'
  simp only [turn, PiLp.zero_apply, sub_zero]
  rw [ha0, ha1, hb0, hb1]
  ring

theorem turn_add_decompose (x a b z : P) :
    turn a b z = turn x a b + turn x b z + turn x z a := by
  unfold turn; ring

theorem turn_inv_three {x a b z : P} (ha : a ≠ x) (hb : b ≠ x) (hz : z ≠ x) :
    ‖inv x a‖ ^ 2 * ‖inv x b‖ ^ 2 * ‖inv x z‖ ^ 2 * turn a b z =
      ‖inv x z‖ ^ 2 * turn 0 (inv x a) (inv x b) +
      ‖inv x a‖ ^ 2 * turn 0 (inv x b) (inv x z) +
      ‖inv x b‖ ^ 2 * turn 0 (inv x z) (inv x a) := by
  have hna : ‖inv x a‖ ≠ 0 := norm_ne_zero_iff.mpr (inv_ne_zero ha)
  have hnb : ‖inv x b‖ ≠ 0 := norm_ne_zero_iff.mpr (inv_ne_zero hb)
  have hnz : ‖inv x z‖ ≠ 0 := norm_ne_zero_iff.mpr (inv_ne_zero hz)
  rw [turn_add_decompose x a b z, turn_inv_orig ha hb, turn_inv_orig hb hz, turn_inv_orig hz ha]
  field_simp [hna, hnb, hnz]

/-! ## Section 4: Orthogonal Coordinates Relative to `y'` and the Supporting Line -/

def coordU (y' p : P) : ℝ := ⟪p, y'⟫ / ‖y'‖ ^ 2
def coordV (y' p : P) : ℝ := turn 0 y' p

theorem coordU_self {y' : P} (hy' : y' ≠ 0) : coordU y' y' = 1 := by
  unfold coordU
  rw [real_inner_self_eq_norm_sq]
  exact div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy'))

theorem coordV_self (y' : P) : coordV y' y' = 0 := by
  unfold coordV turn; ring

theorem inner_lin_uv (y' : P) (sig : ℝ) (p : P) :
    ⟪p, (‖y'‖ ^ 2)⁻¹ • y' + sig • perp y'⟫ = coordU y' p + sig * coordV y' p := by
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  unfold coordU coordV
  rw [turn_eq_inner_perp, real_inner_comm (perp y') p]
  ring

theorem decomp_uv {y' : P} (hy' : y' ≠ 0) (p : P) :
    p = coordU y' p • y' + (coordV y' p / ‖y'‖ ^ 2) • perp y' := by
  have hny : ‖y'‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy')
  have hny' : y' 0 ^ 2 + y' 1 ^ 2 ≠ 0 := by simpa [norm_sq_eq] using hny
  apply PiLp.ext
  intro i
  fin_cases i
  · change p 0 = coordU y' p * y' 0 + (coordV y' p / ‖y'‖ ^ 2) * perp y' 0
    simp only [coordU, coordV, inner_eq, norm_sq_eq, turn, perp_zero, PiLp.zero_apply, sub_zero]
    field_simp [hny']
    ring
  · change p 1 = coordU y' p * y' 1 + (coordV y' p / ‖y'‖ ^ 2) * perp y' 1
    simp only [coordU, coordV, inner_eq, norm_sq_eq, turn, perp_one, PiLp.zero_apply, sub_zero]
    field_simp [hny']
    ring

theorem norm_sq_uv {y' : P} (hy' : y' ≠ 0) (p : P) :
    ‖p‖ ^ 2 = coordU y' p ^ 2 * ‖y'‖ ^ 2 + coordV y' p ^ 2 / ‖y'‖ ^ 2 := by
  have hny : ‖y'‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy')
  have hny' : y' 0 ^ 2 + y' 1 ^ 2 ≠ 0 := by simpa [norm_sq_eq] using hny
  simp only [norm_sq_eq, coordU, coordV, inner_eq, turn, PiLp.zero_apply, sub_zero]
  field_simp [hny']
  ring

theorem turn_uv {y' : P} (hy' : y' ≠ 0) (p q : P) :
    turn 0 p q = coordU y' p * coordV y' q - coordU y' q * coordV y' p := by
  have hny : ‖y'‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy')
  have hny' : y' 0 ^ 2 + y' 1 ^ 2 ≠ 0 := by simpa [norm_sq_eq] using hny
  simp only [coordU, coordV, inner_eq, norm_sq_eq, turn, PiLp.zero_apply, sub_zero]
  field_simp [hny']
  ring

/-- `Clear S x y` says no site lies on the open segment `xy`, which under inversion says no
site collinear with `0` and `y'` has `u > 1`. -/
theorem clear_coordU_le_one {S : Finset P} {x y z : P}
    (hne : x ≠ y) (hclear : Clear S x y) (hz : z ∈ S) (hzx : z ≠ x)
    (hv0 : coordV (inv x y) (inv x z) = 0) :
    coordU (inv x y) (inv x z) ≤ 1 := by
  set y' := inv x y
  have hy' : y' ≠ 0 := inv_ne_zero hne.symm
  by_contra hgt
  push Not at hgt
  set l := coordU y' (inv x z)
  have hlpos : 0 < l := by linarith
  have hinv_eq : inv x z = l • y' := by
    have hd := decomp_uv hy' (inv x z)
    rw [hv0, zero_div, zero_smul, add_zero] at hd
    exact hd
  have hnorm_z : ‖inv x z‖ ^ 2 = l ^ 2 * ‖y'‖ ^ 2 := by
    rw [hinv_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hlpos, mul_pow]
  have hsub : z - x = l⁻¹ • (y - x) := by
    rw [inv_sub_eq hzx, inv_sub_eq hne.symm, hnorm_z, hinv_eq]
    rw [smul_smul, smul_smul]
    congr 1
    have hny : ‖y'‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy')
    change (l ^ 2 * ‖y'‖ ^ 2)⁻¹ * l = l⁻¹ * (‖y'‖ ^ 2)⁻¹
    field_simp [hlpos.ne', hny]
  have hz_along : z = along x y l⁻¹ := by
    apply PiLp.ext
    intro i
    have hi := congrArg (fun p : P => p i) hsub
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi
    simp only [along, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  have hinside : Inside x z y := by
    rw [hz_along]
    exact inside_at hne (inv_pos.mpr hlpos) (inv_lt_one_of_one_lt₀ hgt)
  exact hclear z hz hinside

/-- Existence of the optimal supporting line in the inverted plane strictly beyond `y'`
(`lam > 1`) with inverted sites on both sides of the `y'`-ray (`v > 0` and `v < 0`). -/
theorem exists_supporting_line {S : Finset P} {x y : P}
    (hne : x ≠ y) (hclear : Clear S x y) (hno : ¬ EmptyDisk S x y) :
    ∃ lam sig : ℝ, 1 < lam ∧
      (∀ z ∈ S, z ≠ x → coordU (inv x y) (inv x z) + sig * coordV (inv x y) (inv x z) ≤ lam) ∧
      (∃ z ∈ S, z ≠ x ∧ 0 < coordV (inv x y) (inv x z) ∧
        coordU (inv x y) (inv x z) + sig * coordV (inv x y) (inv x z) = lam) ∧
      (∃ z ∈ S, z ≠ x ∧ coordV (inv x y) (inv x z) < 0 ∧
        coordU (inv x y) (inv x z) + sig * coordV (inv x y) (inv x z) = lam) := by
  classical
  set y' := inv x y
  have hy' : y' ≠ 0 := inv_ne_zero hne.symm
  let u : P → ℝ := fun z => coordU y' (inv x z)
  let v : P → ℝ := fun z => coordV y' (inv x z)
  let S' : Finset P := S.erase x
  have hno_sig : ∀ sig : ℝ, ¬ (∀ z ∈ S', u z + sig * v z ≤ 1) := by
    intro sig hle
    let w : P := (‖y'‖ ^ 2)⁻¹ • y' + sig • perp y'
    apply hno
    apply emptyDisk_of_halfspace hne.symm
    · rw [inner_lin_uv y' sig y', coordU_self hy', coordV_self y', mul_zero, add_zero]
    · intro z hz hzx
      rw [inner_lin_uv y' sig (inv x z)]
      exact hle z (Finset.mem_erase.mpr ⟨hzx, hz⟩)
  let Spos : Finset P := S'.filter (fun z => 0 < v z)
  let Sneg : Finset P := S'.filter (fun z => v z < 0)
  have hpos_ne : Spos.Nonempty := by
    by_contra hemp
    have hle0 : ∀ z ∈ S', v z ≤ 0 := by
      intro z hz
      by_contra hgt
      push Not at hgt
      exact hemp ⟨z, Finset.mem_filter.mpr ⟨hz, hgt⟩⟩
    obtain ⟨sig, hsig⟩ : ∃ sig : ℝ, ∀ z ∈ Sneg, (1 - u z) / v z ≤ sig := by
      by_cases hn : Sneg.Nonempty
      · obtain ⟨z₀, _, hmax⟩ := Finset.exists_max_image Sneg (fun z => (1 - u z) / v z) hn
        exact ⟨(1 - u z₀) / v z₀, hmax⟩
      · refine ⟨0, fun z hz => (hn ⟨z, hz⟩).elim⟩
    apply hno_sig sig
    intro z hz
    rcases (hle0 z hz).lt_or_eq with hlt | heq
    · have hzm : z ∈ Sneg := Finset.mem_filter.mpr ⟨hz, hlt⟩
      have hb := hsig z hzm
      have hmul := mul_le_mul_of_nonpos_right hb hlt.le
      rw [div_mul_cancel₀ _ hlt.ne] at hmul
      linarith
    · have hzx : z ≠ x := (Finset.mem_erase.mp hz).1
      have hzs : z ∈ S := (Finset.mem_erase.mp hz).2
      have hu1 := clear_coordU_le_one hne hclear hzs hzx heq
      rw [heq, mul_zero, add_zero]
      exact hu1
  have hneg_ne : Sneg.Nonempty := by
    by_contra hemp
    have hge0 : ∀ z ∈ S', 0 ≤ v z := by
      intro z hz
      by_contra hlt
      push Not at hlt
      exact hemp ⟨z, Finset.mem_filter.mpr ⟨hz, hlt⟩⟩
    obtain ⟨sig, hsig⟩ : ∃ sig : ℝ, ∀ z ∈ Spos, sig ≤ (1 - u z) / v z := by
      obtain ⟨z₀, _, hmin⟩ := Finset.exists_min_image Spos (fun z => (1 - u z) / v z) hpos_ne
      exact ⟨(1 - u z₀) / v z₀, hmin⟩
    apply hno_sig sig
    intro z hz
    rcases (hge0 z hz).lt_or_eq with hgt | heq
    · have hzm : z ∈ Spos := Finset.mem_filter.mpr ⟨hz, hgt⟩
      have hb := hsig z hzm
      have hmul := mul_le_mul_of_nonneg_right hb hgt.le
      rw [div_mul_cancel₀ _ hgt.ne'] at hmul
      linarith
    · have hzx : z ≠ x := (Finset.mem_erase.mp hz).1
      have hzs : z ∈ S := (Finset.mem_erase.mp hz).2
      have hu1 := clear_coordU_le_one hne hclear hzs hzx heq.symm
      rw [← heq, mul_zero, add_zero]
      exact hu1
  let lamPair : P × P → ℝ := fun p => (v p.1 * u p.2 - v p.2 * u p.1) / (v p.1 - v p.2)
  have hprod_ne : (Spos ×ˢ Sneg).Nonempty := Finset.Nonempty.product hpos_ne hneg_ne
  obtain ⟨⟨zp, zn⟩, hmem, hmax⟩ := Finset.exists_max_image (Spos ×ˢ Sneg) lamPair hprod_ne
  have hzp_pos : zp ∈ Spos := (Finset.mem_product.mp hmem).1
  have hzn_neg : zn ∈ Sneg := (Finset.mem_product.mp hmem).2
  have hzp_S' : zp ∈ S' := (Finset.mem_filter.mp hzp_pos).1
  have hzp_v : 0 < v zp := (Finset.mem_filter.mp hzp_pos).2
  have hzn_S' : zn ∈ S' := (Finset.mem_filter.mp hzn_neg).1
  have hzn_v : v zn < 0 := (Finset.mem_filter.mp hzn_neg).2
  have hden : 0 < v zp - v zn := by linarith
  let lam : ℝ := lamPair (zp, zn)
  let sig : ℝ := (u zn - u zp) / (v zp - v zn)
  have hline_p : u zp + sig * v zp = lam := by
    dsimp [lam, lamPair, sig]
    field_simp [hden.ne']
    ring
  have hline_n : u zn + sig * v zn = lam := by
    dsimp [lam, lamPair, sig]
    field_simp [hden.ne']
    ring
  have hlam_gt : 1 < lam := by
    by_contra hle1
    push Not at hle1
    obtain ⟨z₀, hz₀_neg, hz₀_max⟩ := Finset.exists_max_image Sneg (fun z => (1 - u z) / v z) hneg_ne
    have hz₀_v : v z₀ < 0 := (Finset.mem_filter.mp hz₀_neg).2
    let sig₀ : ℝ := (1 - u z₀) / v z₀
    have hsig₀_eq : sig₀ * v z₀ = 1 - u z₀ := div_mul_cancel₀ _ hz₀_v.ne
    apply hno_sig sig₀
    intro z hz
    rcases lt_trichotomy (v z) 0 with hlt | heq | hgt
    · have hzm : z ∈ Sneg := Finset.mem_filter.mpr ⟨hz, hlt⟩
      have hb := hz₀_max z hzm
      have hmul := mul_le_mul_of_nonpos_right hb hlt.le
      rw [div_mul_cancel₀ _ hlt.ne] at hmul
      linarith
    · have hzx : z ≠ x := (Finset.mem_erase.mp hz).1
      have hzs : z ∈ S := (Finset.mem_erase.mp hz).2
      have hu1 := clear_coordU_le_one hne hclear hzs hzx heq
      rw [heq, mul_zero, add_zero]
      exact hu1
    · have hzm : z ∈ Spos := Finset.mem_filter.mpr ⟨hz, hgt⟩
      have hlp : lamPair (z, z₀) ≤ lam :=
        hmax (z, z₀) (Finset.mem_product.mpr ⟨hzm, hz₀_neg⟩)
      have hlp1 : lamPair (z, z₀) ≤ 1 := hlp.trans hle1
      have hd : 0 < v z - v z₀ := by linarith
      have hmul := mul_le_mul_of_nonneg_right hlp1 hd.le
      dsimp [lamPair] at hmul
      rw [div_mul_cancel₀ _ hd.ne'] at hmul
      have hkey : v z₀ * (1 - u z) ≤ v z * (sig₀ * v z₀) := by rw [hsig₀_eq]; linarith
      have hkey2 : 0 ≤ (-v z₀) * (1 - u z - sig₀ * v z) := by nlinarith
      have hkey3 : 0 ≤ 1 - u z - sig₀ * v z :=
        nonneg_of_mul_nonneg_right hkey2 (by linarith)
      linarith
  refine ⟨lam, sig, hlam_gt, ?_, ?_, ?_⟩
  · intro z hz hzx
    have hz' : z ∈ S' := Finset.mem_erase.mpr ⟨hzx, hz⟩
    rcases lt_trichotomy (v z) 0 with hlt | heq | hgt
    · have hzm : z ∈ Sneg := Finset.mem_filter.mpr ⟨hz', hlt⟩
      have hlp : lamPair (zp, z) ≤ lam :=
        hmax (zp, z) (Finset.mem_product.mpr ⟨hzp_pos, hzm⟩)
      have hd : 0 < v zp - v z := by linarith
      have hid : (v zp - v z) * (lamPair (zp, z) - lam) = v zp * (u z + sig * v z - lam) := by
        rw [← hline_p]
        dsimp [lamPair]
        field_simp [hd.ne']
        ring
      have hnonpos : (v zp - v z) * (lamPair (zp, z) - lam) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hd.le (sub_nonpos.mpr hlp)
      rw [hid] at hnonpos
      have : u z + sig * v z - lam ≤ 0 := nonpos_of_mul_nonpos_right hnonpos hzp_v
      linarith
    · have hu1 : u z ≤ 1 := clear_coordU_le_one hne hclear hz hzx heq
      change u z + sig * v z ≤ lam
      rw [heq, mul_zero, add_zero]
      linarith
    · have hzm : z ∈ Spos := Finset.mem_filter.mpr ⟨hz', hgt⟩
      have hlp : lamPair (z, zn) ≤ lam :=
        hmax (z, zn) (Finset.mem_product.mpr ⟨hzm, hzn_neg⟩)
      have hd : 0 < v z - v zn := by linarith
      have hid : (v z - v zn) * (lamPair (z, zn) - lam) = (-v zn) * (u z + sig * v z - lam) := by
        rw [← hline_n]
        dsimp [lamPair]
        field_simp [hd.ne']
        ring
      have hnonpos : (v z - v zn) * (lamPair (z, zn) - lam) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hd.le (sub_nonpos.mpr hlp)
      rw [hid] at hnonpos
      have : u z + sig * v z - lam ≤ 0 := nonpos_of_mul_nonpos_right hnonpos (by linarith)
      linarith
  · exact ⟨zp, (Finset.mem_erase.mp hzp_S').2, (Finset.mem_erase.mp hzp_S').1, hzp_v, hline_p⟩
  · exact ⟨zn, (Finset.mem_erase.mp hzn_S').2, (Finset.mem_erase.mp hzn_S').1, hzn_v, hline_n⟩

/-! ## Section 5: Main Geometric Theorem — Adjacent Bracketing Face Boundary Crossing `xy` -/

/-- Exact Vandermonde identity on a supporting line in the inverted plane:
determines the sign of `turn a b z` for all cocircular points on the empty circle through `x`. -/
theorem turn_cocircular_formula {x y a b z : P} {lam sig : ℝ}
    (hne : x ≠ y) (ha : a ≠ x) (hb : b ≠ x) (hz : z ≠ x)
    (hla : coordU (inv x y) (inv x a) + sig * coordV (inv x y) (inv x a) = lam)
    (hlb : coordU (inv x y) (inv x b) + sig * coordV (inv x y) (inv x b) = lam)
    (hlz : coordU (inv x y) (inv x z) + sig * coordV (inv x y) (inv x z) = lam) :
    ‖inv x a‖ ^ 2 * ‖inv x b‖ ^ 2 * ‖inv x z‖ ^ 2 * turn a b z =
      -lam * (sig ^ 2 * ‖inv x y‖ ^ 2 + (‖inv x y‖ ^ 2)⁻¹) *
        (coordV (inv x y) (inv x a) - coordV (inv x y) (inv x b)) *
        (coordV (inv x y) (inv x z) - coordV (inv x y) (inv x a)) *
        (coordV (inv x y) (inv x z) - coordV (inv x y) (inv x b)) := by
  set y' := inv x y
  have hy' : y' ≠ 0 := inv_ne_zero hne.symm
  have hny : ‖y'‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy')
  rw [turn_inv_three ha hb hz]
  rw [norm_sq_uv hy' (inv x a), norm_sq_uv hy' (inv x b), norm_sq_uv hy' (inv x z)]
  rw [turn_uv hy' (inv x a) (inv x b), turn_uv hy' (inv x b) (inv x z),
      turn_uv hy' (inv x z) (inv x a)]
  have hua : coordU y' (inv x a) = lam - sig * coordV y' (inv x a) := by linarith
  have hub : coordU y' (inv x b) = lam - sig * coordV y' (inv x b) := by linarith
  have huz : coordU y' (inv x z) = lam - sig * coordV y' (inv x z) := by linarith
  rw [hua, hub, huz]
  field_simp [hny]
  ring

/-- Exact algebraic formula for `turn a b y` when `a, b` lie on the supporting line `u + σ v = λ`. -/
theorem turn_query_formula {x y a b : P} {lam sig : ℝ}
    (hne : x ≠ y) (ha : a ≠ x) (hb : b ≠ x)
    (hla : coordU (inv x y) (inv x a) + sig * coordV (inv x y) (inv x a) = lam)
    (hlb : coordU (inv x y) (inv x b) + sig * coordV (inv x y) (inv x b) = lam) :
    ‖inv x a‖ ^ 2 * ‖inv x b‖ ^ 2 * ‖inv x y‖ ^ 2 * turn a b y =
      (coordV (inv x y) (inv x a) - coordV (inv x y) (inv x b)) *
        (lam * (lam - 1) * ‖inv x y‖ ^ 2 +
          (-coordV (inv x y) (inv x a) * coordV (inv x y) (inv x b)) *
            (sig ^ 2 * ‖inv x y‖ ^ 2 + (‖inv x y‖ ^ 2)⁻¹)) := by
  set y' := inv x y
  have hy' : y' ≠ 0 := inv_ne_zero hne.symm
  have hny : ‖y'‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy')
  rw [turn_inv_three ha hb hne.symm]
  rw [norm_sq_uv hy' (inv x a), norm_sq_uv hy' (inv x b)]
  rw [turn_uv hy' (inv x a) (inv x b), turn_uv hy' (inv x b) y', turn_uv hy' y' (inv x a)]
  rw [coordU_self hy', coordV_self y']
  have hua : coordU y' (inv x a) = lam - sig * coordV y' (inv x a) := by linarith
  have hub : coordU y' (inv x b) = lam - sig * coordV y' (inv x b) := by linarith
  rw [hua, hub]
  field_simp [hny]
  ring

/-- **Main Geometric Theorem (Task B)**:
For any finite planar site set `S` and any clear non-empty-disk chord `xy` (`x, y ∈ S`, `x ≠ y`),
there exist sites `a, b ∈ S` (`a ≠ b`) and an empty circle centered at `c` passing through
`x, a, b` such that:
1. `a b` is an oriented empty-disk face boundary (`FaceBoundarySide S c a b`, hence `FaceBoundary S a b`),
2. `a b` properly cuts `x y` (`Cuts x y a b`, hence `∃ z, Inside x z y ∧ Inside a z b`).
No `Mesh` is presupposed. -/
theorem non_emptyDisk_clear_crossed_by_faceBoundary_strong {S : Finset P} {x y : P}
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y)
    (hclear : Clear S x y) (hno : ¬ EmptyDisk S x y) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c : P,
      a ≠ b ∧ a ≠ x ∧ b ≠ x ∧ a ≠ y ∧ b ≠ y ∧
      dist c a = dist c x ∧
      FaceBoundarySide S c a b ∧
      Cuts x y a b ∧
      (∃ z, Inside x z y ∧ Inside a z b) := by
  classical
  set y' := inv x y
  have hy' : y' ≠ 0 := inv_ne_zero hne.symm
  have hny_pos : 0 < ‖y'‖ ^ 2 := pow_pos (norm_pos_iff.mpr hy') 2
  obtain ⟨lam, sig, hlam, hle, ⟨zp, hzpS, hzpx, hzpv, hzpl⟩, ⟨zn, hznS, hznx, hznv, hznl⟩⟩ :=
    exists_supporting_line hne hclear hno
  have hlam_pos : 0 < lam := by linarith
  let u : P → ℝ := fun z => coordU y' (inv x z)
  let v : P → ℝ := fun z => coordV y' (inv x z)
  let Fpos : Finset P := (S.erase x).filter (fun z => u z + sig * v z = lam ∧ 0 < v z)
  let Fneg : Finset P := (S.erase x).filter (fun z => u z + sig * v z = lam ∧ v z < 0)
  have hFpos_ne : Fpos.Nonempty :=
    ⟨zp, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hzpx, hzpS⟩, hzpl, hzpv⟩⟩
  have hFneg_ne : Fneg.Nonempty :=
    ⟨zn, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hznx, hznS⟩, hznl, hznv⟩⟩
  -- Pick the adjacent pair bracketing the y'-ray direction (v = 0) on the supporting line.
  obtain ⟨a, haF, ha_min⟩ := Finset.exists_min_image Fpos v hFpos_ne
  obtain ⟨b, hbF, hb_max⟩ := Finset.exists_max_image Fneg v hFneg_ne
  have ha_er : a ∈ S.erase x := (Finset.mem_filter.mp haF).1
  have haS : a ∈ S := (Finset.mem_erase.mp ha_er).2
  have hax : a ≠ x := (Finset.mem_erase.mp ha_er).1
  have hal : u a + sig * v a = lam := (Finset.mem_filter.mp haF).2.1
  have hav : 0 < v a := (Finset.mem_filter.mp haF).2.2
  have hb_er : b ∈ S.erase x := (Finset.mem_filter.mp hbF).1
  have hbS : b ∈ S := (Finset.mem_erase.mp hb_er).2
  have hbx : b ≠ x := (Finset.mem_erase.mp hb_er).1
  have hbl : u b + sig * v b = lam := (Finset.mem_filter.mp hbF).2.1
  have hbv : v b < 0 := (Finset.mem_filter.mp hbF).2.2
  have hab : a ≠ b := by
    intro h; subst h; linarith
  have hay : a ≠ y := by
    intro h; subst h; exact hav.ne' (coordV_self y')
  have hby : b ≠ y := by
    intro h; subst h; exact hbv.ne (coordV_self y')
  -- Supporting half-space normal w and corresponding empty disk center c.
  let w : P := lam⁻¹ • ((‖y'‖ ^ 2)⁻¹ • y' + sig • perp y')
  let c : P := x + (1 / 2 : ℝ) • w
  have hw_eval : ∀ z : P, ⟪inv x z, w⟫ = (u z + sig * v z) / lam := by
    intro z
    dsimp [w]
    rw [real_inner_smul_right, inner_lin_uv y' sig (inv x z), div_eq_inv_mul]
  have hca_x : dist c a = dist c x := by
    have hp := inv_disk_power x w a hax
    rw [hw_eval a, hal, div_self hlam_pos.ne', sub_self, mul_zero] at hp
    have hsq : dist c a ^ 2 = dist c x ^ 2 := sub_eq_zero.mp hp
    nlinarith [dist_nonneg (x := c) (y := a), dist_nonneg (x := c) (y := x)]
  have hcb_x : dist c b = dist c x := by
    have hp := inv_disk_power x w b hbx
    rw [hw_eval b, hbl, div_self hlam_pos.ne', sub_self, mul_zero] at hp
    have hsq : dist c b ^ 2 = dist c x ^ 2 := sub_eq_zero.mp hp
    nlinarith [dist_nonneg (x := c) (y := b), dist_nonneg (x := c) (y := x)]
  have hcab : dist c a = dist c b := hca_x.trans hcb_x.symm
  have hempty : ∀ z ∈ S, dist c a ≤ dist c z := by
    intro z hz
    rw [hca_x]
    by_cases hzx : z = x
    · subst hzx; exact le_rfl
    · have hp := inv_disk_power x w z hzx
      have h1 : ⟪inv x z, w⟫ ≤ 1 := by
        rw [hw_eval z]
        exact (div_le_one hlam_pos).mpr (hle z hz hzx)
      have hnn : 0 ≤ ‖z - x‖ ^ 2 * (1 - ⟪inv x z, w⟫) :=
        mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h1)
      have hsq : dist c x ^ 2 ≤ dist c z ^ 2 := by linarith
      nlinarith [dist_nonneg (x := c) (y := x), dist_nonneg (x := c) (y := z)]
  -- Sign of turn a b x < 0.
  have hna_pos : 0 < ‖inv x a‖ ^ 2 := pow_pos (norm_pos_iff.mpr (inv_ne_zero hax)) 2
  have hnb_pos : 0 < ‖inv x b‖ ^ 2 := pow_pos (norm_pos_iff.mpr (inv_ne_zero hbx)) 2
  have hturn_abx : turn a b x < 0 := by
    rw [turn_cyclic a b x, turn_inv_orig hax hbx, turn_uv hy' (inv x a) (inv x b)]
    have hua : u a = lam - sig * v a := by linarith
    have hub : u b = lam - sig * v b := by linarith
    have hval : u a * v b - u b * v a = lam * (v b - v a) := by
      rw [hua, hub]; ring
    change (‖inv x a‖ ^ 2 * ‖inv x b‖ ^ 2)⁻¹ * (u a * v b - u b * v a) < 0
    rw [hval]
    have hinv_pos : 0 < (‖inv x a‖ ^ 2 * ‖inv x b‖ ^ 2)⁻¹ :=
      inv_pos.mpr (mul_pos hna_pos hnb_pos)
    exact mul_neg_of_pos_of_neg hinv_pos (mul_neg_of_pos_of_neg hlam_pos (by linarith))
  -- Face boundary property: every site z ∈ S on ∂C has turn a b z ≤ 0.
  have hface_side : ∀ z ∈ S, dist c z = dist c a → turn a b z ≤ 0 := by
    intro z hz hcz
    by_cases hzx : z = x
    · subst hzx; exact hturn_abx.le
    · have hczx : dist c z = dist c x := hcz.trans hca_x
      have hp := inv_disk_power x w z hzx
      rw [hczx, sub_self] at hp
      have hnormz_pos : 0 < ‖z - x‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzx)) 2
      have h1 : 1 - ⟪inv x z, w⟫ = 0 :=
        (mul_eq_zero.mp hp.symm).resolve_left hnormz_pos.ne'
      have hlz : u z + sig * v z = lam := by
        have hw1 : (u z + sig * v z) / lam = 1 := by
          rw [← hw_eval z]; linarith
        exact (div_eq_one_iff_eq hlam_pos.ne').mp hw1
      have hv_brack : (v z - v a) * (v z - v b) ≥ 0 := by
        rcases lt_trichotomy (v z) 0 with hlt | heq | hgt
        · have hzm : z ∈ Fneg := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hzx, hz⟩, hlz, hlt⟩
          have hle_b : v z ≤ v b := hb_max z hzm
          nlinarith
        · have hu1 := clear_coordU_le_one hne hclear hz hzx heq
          rw [heq, mul_zero, add_zero] at hlz
          linarith
        · have hzm : z ∈ Fpos := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hzx, hz⟩, hlz, hgt⟩
          have hge_a : v a ≤ v z := ha_min z hzm
          nlinarith
      have hform := turn_cocircular_formula hne hax hbx hzx hal hbl hlz
      have hnz_pos : 0 < ‖inv x z‖ ^ 2 := pow_pos (norm_pos_iff.mpr (inv_ne_zero hzx)) 2
      have hC_pos : 0 < sig ^ 2 * ‖y'‖ ^ 2 + (‖y'‖ ^ 2)⁻¹ := by positivity
      have hmul_nonpos : ‖inv x a‖ ^ 2 * ‖inv x b‖ ^ 2 * ‖inv x z‖ ^ 2 * turn a b z ≤ 0 := by
        rw [hform]
        have h1 : 0 < lam * (sig ^ 2 * ‖y'‖ ^ 2 + (‖y'‖ ^ 2)⁻¹) * (v a - v b) :=
          mul_pos (mul_pos hlam_pos hC_pos) (by linarith)
        nlinarith
      have hden_pos : 0 < ‖inv x a‖ ^ 2 * ‖inv x b‖ ^ 2 * ‖inv x z‖ ^ 2 :=
        mul_pos (mul_pos hna_pos hnb_pos) hnz_pos
      exact nonpos_of_mul_nonpos_right hmul_nonpos hden_pos
  -- Remaining three inequalities of Cuts x y a b.
  have hturn_xya : 0 < turn x y a := by
    rw [turn_inv_orig hne.symm hax]
    have hinv_pos : 0 < (‖y'‖ ^ 2 * ‖inv x a‖ ^ 2)⁻¹ :=
      inv_pos.mpr (mul_pos hny_pos hna_pos)
    exact mul_pos hinv_pos hav
  have hturn_xyb : turn x y b < 0 := by
    rw [turn_inv_orig hne.symm hbx]
    have hinv_pos : 0 < (‖y'‖ ^ 2 * ‖inv x b‖ ^ 2)⁻¹ :=
      inv_pos.mpr (mul_pos hny_pos hnb_pos)
    exact mul_neg_of_pos_of_neg hinv_pos hbv
  have hturn_aby : 0 < turn a b y := by
    have hform := turn_query_formula hne hax hbx hal hbl
    have hC_pos : 0 < sig ^ 2 * ‖y'‖ ^ 2 + (‖y'‖ ^ 2)⁻¹ := by positivity
    have hterm1 : 0 < lam * (lam - 1) * ‖y'‖ ^ 2 :=
      mul_pos (mul_pos hlam_pos (by linarith)) hny_pos
    have hterm2 : 0 < (-v a * v b) * (sig ^ 2 * ‖y'‖ ^ 2 + (‖y'‖ ^ 2)⁻¹) :=
      mul_pos (by nlinarith) hC_pos
    have hpos_prod : 0 < ‖inv x a‖ ^ 2 * ‖inv x b‖ ^ 2 * ‖y'‖ ^ 2 * turn a b y := by
      rw [hform]
      exact mul_pos (by linarith) (add_pos hterm1 hterm2)
    have hden_pos : 0 < ‖inv x a‖ ^ 2 * ‖inv x b‖ ^ 2 * ‖y'‖ ^ 2 :=
      mul_pos (mul_pos hna_pos hnb_pos) hny_pos
    exact pos_of_mul_pos_right hpos_prod hden_pos.le
  have hcuts : Cuts x y a b := ⟨hturn_xya, hturn_xyb, hturn_abx, hturn_aby⟩
  exact ⟨a, haS, b, hbS, c, hab, hax, hbx, hay, hby, hca_x,
    ⟨hcab, hempty, hface_side⟩, hcuts, cuts_intersect hcuts⟩

/-- Clean unoriented wrapper of the main geometric theorem. -/
theorem non_emptyDisk_clear_crossed_by_faceBoundary {S : Finset P} {x y : P}
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y)
    (hclear : Clear S x y) (hno : ¬ EmptyDisk S x y) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ FaceBoundary S a b ∧ Cuts x y a b ∧
      (∃ z, Inside x z y ∧ Inside a z b) := by
  obtain ⟨a, haS, b, hbS, c, hab, _, _, _, _, _, hside, hcuts, hint⟩ :=
    non_emptyDisk_clear_crossed_by_faceBoundary_strong hx hy hne hclear hno
  exact ⟨a, haS, b, hbS, hab, faceBoundary_of_side hside, hcuts, hint⟩

/-! ## Section 6: Forced Inclusion and `Mesh.maximal` Bridge for Any Maximal Empty-Disk Family -/

/-- A symmetric subfamily of `EmptyDisk S` edges that is relatively maximal with respect to
compatibility among `EmptyDisk S` edges. Does NOT presuppose `Mesh`. -/
structure MaxEmptySubfamily (S : Finset P) (E : P → P → Prop) : Prop where
  ends_empty : ∀ {u v}, E u v → u ∈ S ∧ v ∈ S ∧ u ≠ v ∧ EmptyDisk S u v
  symm : ∀ {u v}, E u v → E v u
  max_empty : ∀ {u v}, u ∈ S → v ∈ S → u ≠ v → EmptyDisk S u v → Compatible E u v → E u v

/-- Every empty-disk face boundary edge MUST belong to every maximal non-crossing
`EmptyDisk S` subfamily `E`. -/
theorem faceBoundary_mem_of_maxEmpty {S : Finset P} {E : P → P → Prop}
    (hE : MaxEmptySubfamily S E) {a b : P}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (hfb : FaceBoundary S a b) :
    E a b := by
  by_contra hnot
  have hnot_ba : ¬ E b a := fun hba => hnot (hE.symm hba)
  have hcomp : Compatible E a b := by
    intro u v huv z hzab hzuv
    obtain ⟨hu, hv, huv_ne, hed⟩ := hE.ends_empty huv
    rcases faceBoundary_uncrossable ha hb hab hu hv huv_ne hfb hed hzab hzuv with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnot huv
    · exact hnot_ba huv
  exact hnot (hE.max_empty ha hb hab (faceBoundary_emptyDisk hfb) hcomp)

/-- **Core Crossing Theorem**: Every clear non-empty-disk chord `xy` is properly crossed
by an edge in ANY maximal non-crossing `EmptyDisk S` subfamily `E`. -/
theorem non_emptyDisk_clear_crossed_by_maxEmpty {S : Finset P} {E : P → P → Prop}
    (hE : MaxEmptySubfamily S E) {x y : P}
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y)
    (hclear : Clear S x y) (hno : ¬ EmptyDisk S x y) :
    ∃ a b, E a b ∧ Cuts x y a b ∧ (∃ z, Inside x z y ∧ Inside a z b) := by
  obtain ⟨a, haS, b, hbS, hab, hfb, hcuts, hint⟩ :=
    non_emptyDisk_clear_crossed_by_faceBoundary hx hy hne hclear hno
  exact ⟨a, b, faceBoundary_mem_of_maxEmpty hE haS hbS hab hfb, hcuts, hint⟩

/-- **Full `Mesh.maximal` Reduction**: Any relatively maximal subfamily of `EmptyDisk S` edges
automatically satisfies the full `DT.Mesh.maximal` condition (for all `Clear` chords). -/
theorem maximal_of_maxEmpty {S : Finset P} {E : P → P → Prop}
    (hE : MaxEmptySubfamily S E) {x y : P}
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y)
    (hclear : Clear S x y) (hcomp : Compatible E x y) :
    E x y := by
  have hed : EmptyDisk S x y := by
    by_contra hno
    obtain ⟨a, b, hab, _, z, hxz, haz⟩ :=
      non_emptyDisk_clear_crossed_by_maxEmpty hE hx hy hne hclear hno
    exact hcomp a b hab z hxz haz
  exact hE.max_empty hx hy hne hed hcomp

/-! ## Section 7: Cocircular Degeneration Counterexample (Why Adjacent Bracketing Is Necessary) -/

namespace Counterexample

def x₀ : P := mkP 0 0
def a₁ : P := mkP 1 1
def a₂ : P := mkP 0 2
def b₀ : P := mkP (-1) 1
def y₀ : P := mkP (1 / 2) 3
def c₀ : P := mkP 0 1

def S_ex : Finset P := {x₀, a₁, a₂, b₀, y₀}

theorem dist_c0_x0 : dist c₀ x₀ = 1 := by
  have h : dist c₀ x₀ ^ 2 = 1 ^ 2 := by
    rw [dist_sq_eq]; simp [c₀, x₀]
  nlinarith [dist_nonneg (x := c₀) (y := x₀)]

theorem dist_c0_a1 : dist c₀ a₁ = 1 := by
  have h : dist c₀ a₁ ^ 2 = 1 ^ 2 := by
    rw [dist_sq_eq]; simp [c₀, a₁]
  nlinarith [dist_nonneg (x := c₀) (y := a₁)]

theorem dist_c0_a2 : dist c₀ a₂ = 1 := by
  have h : dist c₀ a₂ ^ 2 = 1 ^ 2 := by
    rw [dist_sq_eq]; simp [c₀, a₂]; norm_num
  nlinarith [dist_nonneg (x := c₀) (y := a₂)]

theorem dist_c0_b0 : dist c₀ b₀ = 1 := by
  have h : dist c₀ b₀ ^ 2 = 1 ^ 2 := by
    rw [dist_sq_eq]; simp [c₀, b₀]
  nlinarith [dist_nonneg (x := c₀) (y := b₀)]

theorem dist_c0_y0_gt : 1 < dist c₀ y₀ := by
  have h : dist c₀ y₀ ^ 2 = 17 / 4 := by
    rw [dist_sq_eq]; simp [c₀, y₀]; ring
  nlinarith [dist_nonneg (x := c₀) (y := y₀)]

theorem emptyDisk_c0_all : ∀ z ∈ S_ex, 1 ≤ dist c₀ z := by
  intro z hz
  simp only [S_ex, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact dist_c0_x0.ge
  · exact dist_c0_a1.ge
  · exact dist_c0_a2.ge
  · exact dist_c0_b0.ge
  · exact dist_c0_y0_gt.le

theorem emptyDisk_x0_a2 : EmptyDisk S_ex x₀ a₂ :=
  ⟨c₀, by rw [dist_c0_x0, dist_c0_a2], fun z hz => by rw [dist_c0_x0]; exact emptyDisk_c0_all z hz⟩

theorem emptyDisk_b0_a1 : EmptyDisk S_ex b₀ a₁ :=
  ⟨c₀, by rw [dist_c0_b0, dist_c0_a1], fun z hz => by rw [dist_c0_b0]; exact emptyDisk_c0_all z hz⟩

/-- Under inversion at `x₀`, the three points `b₀, a₂, a₁` are collinear on the supporting
line `y_coord = 1/2`. -/
theorem inverted_collinear :
    inv x₀ b₀ 1 = 1 / 2 ∧ inv x₀ a₂ 1 = 1 / 2 ∧ inv x₀ a₁ 1 = 1 / 2 ∧
    inv x₀ b₀ 0 = -1 / 2 ∧ inv x₀ a₂ 0 = 0 ∧ inv x₀ a₁ 0 = 1 / 2 := by
  have hn_b : ‖b₀ - x₀‖ ^ 2 = 2 := by rw [norm_sq_eq]; simp [b₀, x₀]; ring
  have hn_a2 : ‖a₂ - x₀‖ ^ 2 = 4 := by rw [norm_sq_eq]; simp [a₂, x₀]; ring
  have hn_a1 : ‖a₁ - x₀‖ ^ 2 = 2 := by rw [norm_sq_eq]; simp [a₁, x₀]; ring
  simp only [inv, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hn_b, hn_a2, hn_a1]
  simp only [x₀, a₁, a₂, b₀, mkP_zero, mkP_one]
  norm_num

/-- The extreme convex-hull endpoints `b₀, a₁` DO cut `x₀ y₀`, YET `b₀ a₁` is crossed by
the other `EmptyDisk` diagonal `x₀ a₂` (so `b₀ a₁` is NOT uncrossable and NOT a `FaceBoundary`). -/
theorem counterexample_extreme_crossed :
    Cuts x₀ y₀ b₀ a₁ ∧
    EmptyDisk S_ex b₀ a₁ ∧
    EmptyDisk S_ex x₀ a₂ ∧
    (∃ z, Inside b₀ z a₁ ∧ Inside x₀ z a₂) ∧
    ¬ FaceBoundary S_ex b₀ a₁ := by
  have hcuts_xy : Cuts x₀ y₀ b₀ a₁ := by
    unfold Cuts turn
    simp only [x₀, y₀, b₀, a₁, mkP_zero, mkP_one]
    norm_num
  have hcuts_diag : Cuts x₀ a₂ b₀ a₁ := by
    unfold Cuts turn
    simp only [x₀, a₂, b₀, a₁, mkP_zero, mkP_one]
    norm_num
  have hint_diag : ∃ z, Inside b₀ z a₁ ∧ Inside x₀ z a₂ := by
    obtain ⟨z, hzx, hzb⟩ := cuts_intersect hcuts_diag
    exact ⟨z, hzb, hzx⟩
  have hnot_fb : ¬ FaceBoundary S_ex b₀ a₁ := by
    intro hfb
    obtain ⟨z, hzb, hzx⟩ := hint_diag
    have hb_ne : b₀ ≠ a₁ := by
      intro h; have := congrArg (fun p : P => p 0) h; simp [b₀, a₁] at this; norm_num at this
    have hx_ne : x₀ ≠ a₂ := by
      intro h; have := congrArg (fun p : P => p 1) h; simp [x₀, a₂] at this
    have hmem_b : b₀ ∈ S_ex := by simp [S_ex]
    have hmem_a1 : a₁ ∈ S_ex := by simp [S_ex]
    have hmem_x : x₀ ∈ S_ex := by simp [S_ex]
    have hmem_a2 : a₂ ∈ S_ex := by simp [S_ex]
    rcases faceBoundary_uncrossable hmem_b hmem_a1 hb_ne hmem_x hmem_a2 hx_ne
        hfb emptyDisk_x0_a2 hzb hzx with ⟨h1, _⟩ | ⟨h1, _⟩
    · have := congrArg (fun p : P => p 0) h1; simp [b₀, x₀] at this
    · have := congrArg (fun p : P => p 0) h1; simp [b₀, a₂] at this
  exact ⟨hcuts_xy, emptyDisk_b0_a1, emptyDisk_x0_a2, hint_diag, hnot_fb⟩

/-- By contrast, the adjacent bracketing pair `(a₂, a₁)` IS a `FaceBoundary` edge and cuts `x₀ y₀`. -/
theorem adjacent_pair_is_faceBoundary :
    FaceBoundary S_ex a₂ a₁ ∧ Cuts x₀ y₀ a₂ a₁ := by
  refine ⟨⟨c₀, by rw [dist_c0_a2, dist_c0_a1],
    fun z hz => by rw [dist_c0_a2]; exact emptyDisk_c0_all z hz, Or.inl ?_⟩, ?_⟩
  · intro z hz hdz
    rw [dist_c0_a2] at hdz
    simp only [S_ex, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · unfold turn; simp [a₂, a₁, x₀]
    · unfold turn; simp [a₂, a₁]
    · unfold turn; simp [a₂, a₁]
    · unfold turn; simp [a₂, a₁, b₀]; norm_num
    · linarith [dist_c0_y0_gt]
  · unfold Cuts turn
    simp only [x₀, y₀, a₂, a₁, mkP_zero, mkP_one]
    norm_num

/-- Also verify that `x₀ y₀` in `S_ex` satisfies the full Task B hypotheses:
`Clear S_ex x₀ y₀` and `¬ EmptyDisk S_ex x₀ y₀`. -/
theorem clear_and_not_emptyDisk_x0_y0 :
    Clear S_ex x₀ y₀ ∧ ¬ EmptyDisk S_ex x₀ y₀ := by
  constructor
  · intro z hz hinside
    have hzx : z ≠ x₀ := hinside.1
    have hzy : z ≠ y₀ := hinside.2.1
    obtain ⟨t, _, _, rfl⟩ := param hinside
    have ht0 : turn x₀ y₀ (along x₀ y₀ t) = 0 := turn_self_along x₀ y₀ t
    simp only [S_ex, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with heq | heq | heq | heq | heq
    · exact hzx heq
    · rw [heq] at ht0; unfold turn at ht0; simp [x₀, y₀, a₁] at ht0; norm_num at ht0
    · rw [heq] at ht0; unfold turn at ht0; simp [x₀, y₀, a₂] at ht0
    · rw [heq] at ht0; unfold turn at ht0; simp [x₀, y₀, b₀] at ht0; norm_num at ht0
    · exact hzy heq
  · intro hed
    obtain ⟨hfb, hcuts⟩ := adjacent_pair_is_faceBoundary
    obtain ⟨z, hzxy, hza⟩ := cuts_intersect hcuts
    have ha_ne : a₂ ≠ a₁ := by
      intro h; have := congrArg (fun p : P => p 0) h; simp [a₂, a₁] at this
    have hx_ne : x₀ ≠ y₀ := by
      intro h; have := congrArg (fun p : P => p 1) h; simp [x₀, y₀] at this
    have hmem_a2 : a₂ ∈ S_ex := by simp [S_ex]
    have hmem_a1 : a₁ ∈ S_ex := by simp [S_ex]
    have hmem_x : x₀ ∈ S_ex := by simp [S_ex]
    have hmem_y : y₀ ∈ S_ex := by simp [S_ex]
    rcases faceBoundary_uncrossable hmem_a2 hmem_a1 ha_ne hmem_x hmem_y hx_ne
        hfb hed hza hzxy with ⟨h1, _⟩ | ⟨h1, _⟩
    · have := congrArg (fun p : P => p 1) h1; simp [a₂, x₀] at this
    · have := congrArg (fun p : P => p 0) h1; simp [a₂, y₀] at this

end Counterexample

end
end Lean13B

#print axioms Lean13B.emptyDisk_cross_cocircular
#print axioms Lean13B.faceBoundary_uncrossable
#print axioms Lean13B.exists_supporting_line
#print axioms Lean13B.non_emptyDisk_clear_crossed_by_faceBoundary_strong
#print axioms Lean13B.non_emptyDisk_clear_crossed_by_faceBoundary
#print axioms Lean13B.faceBoundary_mem_of_maxEmpty
#print axioms Lean13B.non_emptyDisk_clear_crossed_by_maxEmpty
#print axioms Lean13B.maximal_of_maxEmpty
#print axioms Lean13B.Counterexample.counterexample_extreme_crossed
#print axioms Lean13B.Counterexample.adjacent_pair_is_faceBoundary
#print axioms Lean13B.Counterexample.clear_and_not_emptyDisk_x0_y0
