import Verify
import CoverageLedger
import Fans
import Mirror
import Pull
import Adjacent

/-!
# Lean12I: Universal Local-Fan Exclusion, Similarity Pullback, Mirror Symmetry,
and Generalized Pocket Lemmas for Auditing the 899-Cell Coverage Ledger

This module proves pure Lean 4 kernel theorems (NO `sorry`, NO `admit`, NO custom axioms,
NO `native_decide`, NO external numerical assumptions) establishing:

1. **Universal Local-Fan + Interior-Disk Exclusion (`two_tangent_disk_bracket`,
   `exposed_arc_bracket`, `local_fan_excludes`)**:
   At any smooth curve point `p` (`NormalAt D p n`, `‖n‖ = 1`), if an interior tangent circle
   `B(p - r•n, r)` carries a site `a ∈ D \ {p}` (e.g. a circular-cell apex/endpoint or a
   strip gate mate) and `q` lies strictly outside both the closed interior disk and the
   exterior fan disk `B(p + R_Q•n, R_Q)` of an active fan guard `Q ∈ D` (or satisfies
   `⟪n, q - p⟫ < 0` on an exposed `*` arc), then `Bracket D p q` holds and hence
   `Support D p q s v → False`.

2. **Universal 1-Lipschitz Fan-Interval Label Theorem (`fan_label_of_endpoints`)**:
   On any unit-speed (or 1-Lipschitz) curve segment with unit-speed label (`h(γ(t)) = h₀ ± t`),
   checking `|h(Q) - h(γ(t))| ≤ dist Q (γ(t))` at the two endpoints `t = a, b` (as done in
   `fans.py` `event`/`tail`) automatically certifies `|h(Q) - h(γ(t))| ≤ dist Q (γ(t))`
   for EVERY interior parameter `t ∈ [a, b]`.

3. **Interior/Boundary Decomposition of Curve Pairs (`cellOK_curve_decomp`,
   `cellOK_curve_curve_decomp`)**:
   Given local-fan coverage on the smooth interior `A°`, any curve × target pair `(A, B)`
   reduces to the boundary pairs `(∂A, B)` (and any curve × curve pair `(A, B)` reduces to
   the finite endpoint-endpoint pairs `∂A × ∂B`, which sit inside `GUARD_DIFF_PAIR` for all
   ray-base corners while `i = c(0)` is smooth in full `K`).

4. **Universal Similarity & Mirror Invariance of `Tangent`, `NormalAt`, `Bracket`, and `CellOK`
   (`Similar.copy_bracket`, `pull_cellOK`, `adjacent_of_00_01_pool`,
   `yAxisMirror_preserves_passed`)**:
   - Proves that blocks `11` (105 cells) and `12` (196 cells) — **301 of 899 cells (33.5%)** —
     are mathematically redundant exact `S`-pullbacks of `00 ∩ (pool × pool)` and
     `01 ∩ (pool × level 1)` whenever their proofs use witnesses in `pool` (verified for 100%
     of `Level 1/2` fan guards in Step 1).
   - Extends `CoverageLedger.mirror_preserves_label_and_four` to full `NormalAt`, `Bracket`,
     `CellOK`, and `Window.Adjacent` transfer under `yAxisMirror`.

5. **Generalized `PocketPassed` for `LocalWalls (02, 13)` (`pocketPassed_check`)**:
   Shows that `Adjacent.Pocket` unnecessarily restricts to `Four D q p ∨ tag p q`, whereas
   allowing full `Passed D tag h p q` (including `Bracket` and label safety) still proves
   `Check D tag h L i (i + 2)` and lets the same local-fan lemma clear `02`/`13` spillover.

6. **Exact Kernel Reduction Counts (`card_redundant_11_12`, `card_core_00_01`, etc.)**:
   Verified directly against `DT.CoverageLedger` definitions inside the Lean kernel.
-/

open Filter Topology Set
open scoped RealInnerProductSpace

namespace DT
namespace LocalFanReduction

noncomputable section

/-! ## Section 1: Universal Two-Tangent-Disk / Local-Fan Exclusion Lemmas -/

/-- Exact distance-squared expansion for a disk tangent at `p` on the `-n` (interior) side. -/
theorem dist_sq_interior_disk {p n z : P} (hn : ‖n‖ = 1) (r : ℝ) :
    ‖z - (p - r • n)‖ ^ 2 - r ^ 2 = ‖z - p‖ ^ 2 + 2 * r * ⟪n, z - p⟫ := by
  have hrew : z - (p - r • n) = (z - p) + r • n := by abel
  rw [hrew, norm_add_sq_real, norm_smul, Real.norm_eq_abs, hn, mul_one,
      real_inner_smul_right, real_inner_comm (z - p) n, sq_abs]
  ring

/-- Exact distance-squared expansion for a disk tangent at `p` on the `+n` (exterior) side. -/
theorem dist_sq_exterior_disk {p n z : P} (hn : ‖n‖ = 1) (R : ℝ) :
    ‖z - (p + R • n)‖ ^ 2 - R ^ 2 = ‖z - p‖ ^ 2 - 2 * R * ⟪n, z - p⟫ := by
  have hrew : z - (p + R • n) = (z - p) - R • n := by abel
  rw [hrew, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hn, mul_one,
      real_inner_smul_right, real_inner_comm (z - p) n, sq_abs]
  ring

/-- **Interior Disk Half of `Bracket`**:
    If `a ∈ D \ {p}` lies on the interior tangent circle `∂B(p - r•n, r)` (`r > 0`, `‖n‖ = 1`)
    and `q` lies strictly outside the closed interior disk (`r < dist q (p - r•n)`), then
    `⟪n, a - p⟫ * ‖q - p‖^2 < ⟪n, q - p⟫ * ‖a - p‖^2`. -/
theorem interior_disk_lower_witness {p q n a : P} {r : ℝ}
    (hn : ‖n‖ = 1) (hr : 0 < r) (hne : a ≠ p)
    (ha_on : dist a (p - r • n) = r)
    (hq_out : r < dist q (p - r • n)) :
    ⟪n, a - p⟫ * ‖q - p‖ ^ 2 < ⟪n, q - p⟫ * ‖a - p‖ ^ 2 := by
  have ha_sq : ‖a - p‖ ^ 2 + 2 * r * ⟪n, a - p⟫ = 0 := by
    have h1 : ‖a - (p - r • n)‖ ^ 2 - r ^ 2 = 0 := by
      rw [← dist_eq_norm, ha_on, sub_self]
    rw [dist_sq_interior_disk hn r] at h1
    exact h1
  have hq_sq : 0 < ‖q - p‖ ^ 2 + 2 * r * ⟪n, q - p⟫ := by
    have h1 : 0 < ‖q - (p - r • n)‖ ^ 2 - r ^ 2 := by
      rw [← dist_eq_norm]
      nlinarith [dist_nonneg (x := q) (y := p - r • n)]
    rw [dist_sq_interior_disk hn r] at h1
    exact h1
  have hapos : 0 < ‖a - p‖ ^ 2 := pow_pos (norm_sub_pos_iff.mpr hne) 2
  have h2r : 0 < 2 * r := by linarith
  apply lt_of_mul_lt_mul_left _ h2r.le
  nlinarith

/-- **Exterior Fan Disk Equivalence**:
    For an exterior fan guard `Q` with `0 < ⟪n, Q - p⟫` (`‖n‖ = 1`), let
    `R_Q = ‖Q - p‖^2 / (2 * ⟪n, Q - p⟫)` and `C_Q = p + R_Q • n`.
    Then `q` lies strictly outside the closed exterior fan disk `B̄(C_Q, R_Q)` if and only if
    `⟪n, q - p⟫ * ‖Q - p‖^2 < ⟪n, Q - p⟫ * ‖q - p‖^2`. -/
theorem exterior_fan_disk_iff {p q n Q : P} (hn : ‖n‖ = 1) (hQ : 0 < ⟪n, Q - p⟫) :
    let R := ‖Q - p‖ ^ 2 / (2 * ⟪n, Q - p⟫)
    R < dist q (p + R • n) ↔ ⟪n, q - p⟫ * ‖Q - p‖ ^ 2 < ⟪n, Q - p⟫ * ‖q - p‖ ^ 2 := by
  intro R
  have hQne : Q ≠ p := by
    intro h; subst h; simp at hQ
  have hQpos : 0 < ‖Q - p‖ ^ 2 := pow_pos (norm_sub_pos_iff.mpr hQne) 2
  have hRpos : 0 < R := div_pos hQpos (by linarith)
  have h2R : 2 * R * ⟪n, Q - p⟫ = ‖Q - p‖ ^ 2 := by
    dsimp [R]
    field_simp [hQ.ne']
  have hsq : R < dist q (p + R • n) ↔ 0 < ‖q - (p + R • n)‖ ^ 2 - R ^ 2 := by
    rw [← dist_eq_norm]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith [dist_nonneg (x := q) (y := p + R • n)]
  rw [hsq, dist_sq_exterior_disk hn R]
  constructor
  · intro h
    have hmul := mul_pos h hQ
    have : 2 * R * ⟪n, Q - p⟫ * ⟪n, q - p⟫ < ⟪n, Q - p⟫ * ‖q - p‖ ^ 2 := by linarith
    rw [h2R] at this
    linarith
  · intro h
    have : 2 * R * ⟪n, Q - p⟫ * ⟪n, q - p⟫ < ⟪n, Q - p⟫ * ‖q - p‖ ^ 2 := by
      rw [h2R]; linarith
    nlinarith

/-- Note that on the `-n` side (`⟪n, q - p⟫ ≤ 0`, `q ≠ p`), the exterior fan inequality
    holds automatically for any exterior guard `Q` with `0 < ⟪n, Q - p⟫`. -/
theorem exterior_fan_of_nonpos_inner {p q n Q : P} (hQ : 0 < ⟪n, Q - p⟫)
    (hne : q ≠ p) (hle : ⟪n, q - p⟫ ≤ 0) :
    ⟪n, q - p⟫ * ‖Q - p‖ ^ 2 < ⟪n, Q - p⟫ * ‖q - p‖ ^ 2 := by
  have hqpos : 0 < ‖q - p‖ ^ 2 := pow_pos (norm_sub_pos_iff.mpr hne) 2
  have h1 : ⟪n, q - p⟫ * ‖Q - p‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg _)
  have h2 : 0 < ⟪n, Q - p⟫ * ‖q - p‖ ^ 2 := mul_pos hQ hqpos
  linarith

/-- **Master Theorem 1A (`two_tangent_disk_bracket`)**:
    On any non-exposed fan interval at a smooth point `p` (`NormalAt D p n`, `‖n‖ = 1`),
    if `q` lies strictly outside the interior tangent circle `B̄(p - r•n, r)` (witnessed by
    `a ∈ D \ {p}` on that circle) AND strictly outside the exterior fan disk `B̄(p + R_Q•n, R_Q)`
    (witnessed by the active fan guard `Q ∈ D` with `0 < ⟪n, Q - p⟫`), then `Bracket D p q` holds. -/
theorem two_tangent_disk_bracket {D : Set P} {p q n a Q : P} {r : ℝ}
    (hnorm : NormalAt D p n) (hn : ‖n‖ = 1)
    (hr : 0 < r) (haD : a ∈ D) (hane : a ≠ p)
    (ha_on : dist a (p - r • n) = r)
    (hq_out_int : r < dist q (p - r • n))
    (hQD : Q ∈ D)
    (hq_out_ext : ⟪n, q - p⟫ * ‖Q - p‖ ^ 2 < ⟪n, Q - p⟫ * ‖q - p‖ ^ 2) :
    Bracket D p q :=
  ⟨n, hnorm, .inr ⟨Q, hQD, hq_out_ext⟩,
    .inr ⟨a, haD, interior_disk_lower_witness hn hr hane ha_on hq_out_int⟩⟩

/-- **Disk-Radius Form of Master Theorem 1A**:
    Equivalent version stated directly via the exterior fan circle center `C_Q = p + R_Q•n`. -/
theorem two_tangent_disk_bracket_of_disks {D : Set P} {p q n a Q : P} {r : ℝ}
    (hnorm : NormalAt D p n) (hn : ‖n‖ = 1)
    (hr : 0 < r) (haD : a ∈ D) (hane : a ≠ p)
    (ha_on : dist a (p - r • n) = r)
    (hq_out_int : r < dist q (p - r • n))
    (hQD : Q ∈ D) (hQpos : 0 < ⟪n, Q - p⟫)
    (hq_out_ext :
      let R := ‖Q - p‖ ^ 2 / (2 * ⟪n, Q - p⟫)
      R < dist q (p + R • n)) :
    Bracket D p q :=
  two_tangent_disk_bracket hnorm hn hr haD hane ha_on hq_out_int hQD
    ((exterior_fan_disk_iff hn hQpos).mp hq_out_ext)

/-- **Master Theorem 1B (`exposed_arc_bracket`)**:
    On an exposed `*` arc (e.g. `c`, `b0`, `a0`, including the smooth top apex `i = c(0)`),
    no exterior guard witness `Q` is needed at all: if `⟪n, q - p⟫ < 0` and `q` lies strictly
    outside the closed interior disk `B̄(p - r•n, r)` (witnessed by `a ∈ D \ {p}`), then
    `Bracket D p q` holds immediately. -/
theorem exposed_arc_bracket {D : Set P} {p q n a : P} {r : ℝ}
    (hnorm : NormalAt D p n) (hn : ‖n‖ = 1)
    (hr : 0 < r) (haD : a ∈ D) (hane : a ≠ p)
    (ha_on : dist a (p - r • n) = r)
    (hq_out_int : r < dist q (p - r • n))
    (hq_neg : ⟪n, q - p⟫ < 0) :
    Bracket D p q :=
  ⟨n, hnorm, .inl hq_neg,
    .inr ⟨a, haD, interior_disk_lower_witness hn hr hane ha_on hq_out_int⟩⟩

/-- Direct support exclusion from `two_tangent_disk_bracket` (without even needing a label gap!). -/
theorem local_fan_excludes {D : Set P} {p q n a Q v : P} {r s : ℝ}
    (hnorm : NormalAt D p n) (hn : ‖n‖ = 1)
    (hr : 0 < r) (haD : a ∈ D) (hane : a ≠ p)
    (ha_on : dist a (p - r • n) = r)
    (hq_out_int : r < dist q (p - r • n))
    (hQD : Q ∈ D)
    (hq_out_ext : ⟪n, q - p⟫ * ‖Q - p‖ ^ 2 < ⟪n, Q - p⟫ * ‖q - p‖ ^ 2)
    (supp : Support D p q s v) : False := by
  have hne : p ≠ q := by
    intro h; subst h
    rw [dist_eq_norm, show p - (p - r • n) = r • n by abel, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr, hn, mul_one] at hq_out_int
    exact lt_irrefl r hq_out_int
  exact bracket_stop supp hne
    (two_tangent_disk_bracket hnorm hn hr haD hane ha_on hq_out_int hQD hq_out_ext)

/-- Direct support exclusion from `exposed_arc_bracket`. -/
theorem exposed_arc_excludes {D : Set P} {p q n a v : P} {r s : ℝ}
    (hnorm : NormalAt D p n) (hn : ‖n‖ = 1)
    (hr : 0 < r) (haD : a ∈ D) (hane : a ≠ p)
    (ha_on : dist a (p - r • n) = r)
    (hq_out_int : r < dist q (p - r • n))
    (hq_neg : ⟪n, q - p⟫ < 0)
    (supp : Support D p q s v) : False := by
  have hne : p ≠ q := by
    intro h; subst h; simp at hq_neg
  exact bracket_stop supp hne
    (exposed_arc_bracket hnorm hn hr haD hane ha_on hq_out_int hq_neg)

/-- Directly yields `Passed D tag h p q` from `Bracket D p q`. -/
theorem passed_of_bracket {D : Set P} {tag : P → P → Prop} {h : P → ℝ} {p q : P}
    (hb : Bracket D p q) : Passed D tag h p q :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inl hb))))))

/-! ## Section 2: Universal 1-Lipschitz Fan-Interval Label Theorem (`fans.py` Eq. (label)) -/

/-- **Paper Eq. (label) Endpoint Reduction (`fan_label_of_endpoints`)**:
    Along any arc/track segment `γ : ℝ → P` with 1-Lipschitz parameterization
    `dist (γ s) (γ t) ≤ |t - s|` and unit-speed label `h (γ t) = h₀ + σ * t` (`σ = ±1`),
    checking `|h Q - h (γ a)| ≤ dist Q (γ a)` and `|h Q - h (γ b)| ≤ dist Q (γ b)` at the
    two transition endpoints `a ≤ b` proves `|h Q - h (γ t)| ≤ dist Q (γ t)` for EVERY
    `t ∈ [a, b]`. -/
theorem fan_label_of_endpoints {γ : ℝ → P} {h : P → ℝ} {Q : P} {a b h₀ σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1)
    (hlip : ∀ s t, s ∈ Icc a b → t ∈ Icc a b → dist (γ s) (γ t) ≤ |t - s|)
    (hlab : ∀ t ∈ Icc a b, h (γ t) = h₀ + σ * t)
    (ha : |h Q - h (γ a)| ≤ dist Q (γ a))
    (hb : |h Q - h (γ b)| ≤ dist Q (γ b)) :
    ∀ t ∈ Icc a b, |h Q - h (γ t)| ≤ dist Q (γ t) := by
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb_mem : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hda : dist (γ a) (γ t) ≤ t - a := by
    have := hlip a t ha_mem ht
    rwa [abs_of_nonneg (sub_nonneg.mpr ht.1)] at this
  have hdb : dist (γ t) (γ b) ≤ b - t := by
    have := hlip t b ht hb_mem
    rwa [abs_of_nonneg (sub_nonneg.mpr ht.2)] at this
  have htri_a : dist Q (γ a) ≤ dist Q (γ t) + dist (γ t) (γ a) := dist_triangle Q (γ t) (γ a)
  rw [dist_comm (γ t) (γ a)] at htri_a
  have htri_b : dist Q (γ b) ≤ dist Q (γ t) + dist (γ t) (γ b) := dist_triangle Q (γ t) (γ b)
  have hta := hlab a ha_mem
  have htb := hlab b hb_mem
  have htt := hlab t ht
  have ha_lo := (abs_le.mp ha).1
  have ha_hi := (abs_le.mp ha).2
  have hb_lo := (abs_le.mp hb).1
  have hb_hi := (abs_le.mp hb).2
  rw [abs_le]
  rcases hσ with rfl | rfl
  · constructor <;> linarith
  · constructor <;> linarith

/-! ## Section 3: Curve Interior/Boundary Reduction Lemmas -/

/-- A local-fan cover certificate for a curve interior `A_int` against a target set `B`:
    at every `p ∈ A_int` and `q ∈ B`, either `|h q - h p| ≤ dist p q`, or `tag p q`,
    or `p` has a two-tangent-disk / exposed-arc `Bracket D p q` witness. -/
def LocalFanCovers (D : Set P) (tag : P → P → Prop) (h : P → ℝ) (A_int B : Set P) : Prop :=
  ∀ p ∈ A_int, ∀ q ∈ B,
    |h q - h p| ≤ dist p q ∨ tag p q ∨ Bracket D p q

theorem cellOK_of_localFanCovers {D : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {A_int B : Set P} (hc : LocalFanCovers D tag h A_int B) :
    CoverageLedger.CellOK D tag h A_int B := by
  apply CoverageLedger.cellOK_of_passed
  intro p hp q hq
  rcases hc p hp q hq with hlab | htag | hbr
  · exact .inl hlab
  · exact .inr (.inl htag)
  · exact passed_of_bracket hbr

/-- **Curve × Target Reduction**:
    If `A ⊆ A_int ∪ A_bdry` and `LocalFanCovers D tag h A_int B`, then discharging
    `CellOK D tag h A B` reduces entirely to the boundary set `A_bdry × B`. -/
theorem cellOK_curve_decomp {D : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {A A_int A_bdry B : Set P}
    (hsplit : A ⊆ A_int ∪ A_bdry)
    (hint : LocalFanCovers D tag h A_int B)
    (hbdry : CoverageLedger.CellOK D tag h A_bdry B) :
    CoverageLedger.CellOK D tag h A B := by
  intro p hp q hq s v supp gap
  rcases hsplit hp with hi | hb
  · exact cellOK_of_localFanCovers hint p hi q hq s v supp gap
  · exact hbdry p hb q hq s v supp gap

/-- **Curve × Curve Collapse to Endpoints (`cellOK_curve_curve_decomp`)**:
    If `A ⊆ A_int ∪ A_bdry`, `B ⊆ B_int ∪ B_bdry`, `LocalFanCovers D tag h A_int B`,
    and `LocalFanCovers D tag h B_int A_bdry`, then `CellOK D tag h A B` collapses
    COMPLETELY to the finite endpoint-endpoint pairs `A_bdry × B_bdry`! -/
theorem cellOK_curve_curve_decomp {D : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {A A_int A_bdry B B_int B_bdry : Set P}
    (htag_symm : ∀ x y, tag x y → tag y x)
    (hA : A ⊆ A_int ∪ A_bdry)
    (hB : B ⊆ B_int ∪ B_bdry)
    (hA_int : LocalFanCovers D tag h A_int B)
    (hB_int : LocalFanCovers D tag h B_int A_bdry)
    (hbdry : CoverageLedger.CellOK D tag h A_bdry B_bdry) :
    CoverageLedger.CellOK D tag h A B := by
  apply cellOK_curve_decomp hA hA_int
  intro p hp q hq s v supp gap
  rcases hB hq with hbi | hbb
  · exact CoverageLedger.cellOK_swap htag_symm (cellOK_of_localFanCovers hB_int) p hp q hbi s v supp gap
  · exact hbdry p hp q hbb s v supp gap

/-! ## Section 4: Universal Similarity & Mirror Invariance of `NormalAt`, `Bracket`, and `CellOK` -/

private theorem flip_add (a b : ℝ) (x y : P) :
    flip a b (x + y) = flip a b x + flip a b y := by
  apply PiLp.ext; intro i; fin_cases i <;> simp [flip, mul_add]

private theorem flip_sub (a b : ℝ) (x y : P) :
    flip a b (x - y) = flip a b x - flip a b y := by
  apply PiLp.ext; intro i; fin_cases i <;> simp [flip, mul_sub]

private theorem flip_smul (a b c : ℝ) (x : P) :
    flip a b (c • x) = c • flip a b x := by
  apply PiLp.ext; intro i; fin_cases i <;> (simp [flip]; ring)

private theorem flip_apply_zero (a b : ℝ) (x : P) : flip a b x 0 = a * x 0 := by
  simp [flip]

private theorem flip_apply_one (a b : ℝ) (x : P) : flip a b x 1 = b * x 1 := by
  simp [flip]

private def flipLinearMap (a b : ℝ) : P →L[ℝ] P :=
  LinearMap.toContinuousLinearMap
    { toFun := flip a b
      map_add' := flip_add a b
      map_smul' := fun c x => flip_smul a b c x }

/-- Every `DT.Similar` map is Frechet-differentiable with derivative `g.k • flip g.a g.b`. -/
theorem similar_hasDerivAt_comp (g : Similar) {γ : ℝ → P} {x : ℝ} {u : P}
    (hγ : HasDerivAt γ u x) :
    HasDerivAt (fun t => g.f (γ t)) (g.k • flip g.a g.b u) x := by
  have h1 : HasDerivAt (fun t => flipLinearMap g.a g.b (γ t)) (flipLinearMap g.a g.b u) x :=
    (flipLinearMap g.a g.b).hasFDerivAt.comp_hasDerivAt x hγ
  have h2 : HasDerivAt (fun t => g.c + g.k • flipLinearMap g.a g.b (γ t))
      (g.k • flipLinearMap g.a g.b u) x :=
    (h1.const_smul g.k).const_add g.c
  simpa [Similar.f, flipLinearMap] using h2

/-- Any similarity `g : Similar` preserves `Tangent`. -/
theorem similar_copy_tangent (g : Similar) {A B : Set P} {p u : P}
    (sub : ∀ z ∈ A, g.f z ∈ B) (ht : Tangent A p u) :
    Tangent B (g.f p) (g.k • flip g.a g.b u) := by
  obtain ⟨γ, x, rfl, hder, hmem⟩ := ht
  exact ⟨fun t => g.f (γ t), x, rfl, similar_hasDerivAt_comp g hder,
    hmem.mono fun t ht => sub _ ht⟩

/-- Any similarity `g : Similar` preserves `NormalAt` (handling both orientation-preserving
    and orientation-reversing reflections automatically!). -/
theorem similar_copy_normalAt (g : Similar) {A B : Set P} {p n : P}
    (sub : ∀ z ∈ A, g.f z ∈ B) (hn : NormalAt A p n) :
    NormalAt B (g.f p) (flip g.a g.b n) := by
  obtain ⟨nz, t, ht, ht0, ht1⟩ := hn
  have hfnz : flip g.a g.b n ≠ 0 := by
    intro h
    have h0 := flip_norm g.ax g.byy n
    rw [h, norm_zero] at h0
    exact nz (norm_eq_zero.mp h0.symm)
  have htan := similar_copy_tangent g sub ht
  -- Reparameterize `γ` by `x ↦ x₀ + c * (x - x₀)` to match the exact tangent components `(-fn 1, fn 0)`.
  let c : ℝ := (g.a * g.b) / g.k
  obtain ⟨γ, x₀, hx₀, hder, hmem⟩ := htan
  refine ⟨hfnz, c • (g.k • flip g.a g.b t), ?_, ?_, ?_⟩
  · -- Construct reparameterized curve `s ↦ γ (x₀ + c * (s - x₀))`
    refine ⟨fun s => γ (x₀ + c * (s - x₀)), x₀, by simp [hx₀], ?_, ?_⟩
    · have hlin : HasDerivAt (fun s : ℝ => x₀ + c * (s - x₀)) c x₀ := by
        have hsub : HasDerivAt (fun s : ℝ => s - x₀) 1 x₀ := (hasDerivAt_id x₀).sub_const x₀
        simpa using (hsub.const_mul c).const_add x₀
      have hder' : HasDerivAt γ (g.k • flip g.a g.b t) (x₀ + c * (x₀ - x₀)) := by
        simpa using hder
      have hcomp := hder'.scomp x₀ hlin
      simpa [Function.comp_def] using hcomp
    · have hcont : ContinuousAt (fun s : ℝ => x₀ + c * (s - x₀)) x₀ := by fun_prop
      have hval : x₀ + c * (x₀ - x₀) = x₀ := by ring
      exact hcont.tendsto.eventually (by rwa [hval])
  · simp only [PiLp.smul_apply, smul_eq_mul, flip_apply_zero, flip_apply_one, ht0, c]
    have hk : g.k ≠ 0 := g.pos.ne'
    have ha2 : g.a ^ 2 = 1 := g.ax
    field_simp [hk]
    linear_combination -(g.b * n 1) * ha2
  · simp only [PiLp.smul_apply, smul_eq_mul, flip_apply_zero, flip_apply_one, ht1, c]
    have hk : g.k ≠ 0 := g.pos.ne'
    have hb2 : g.b ^ 2 = 1 := g.byy
    field_simp [hk]
    linear_combination (g.a * n 0) * hb2

/-- **Universal Similarity & Mirror Invariance of `Bracket`**:
    Works uniformly for BOTH the contracting reflection `S` (`a = 1, b = -1, k ∈ (0.036, 0.038)`)
    AND the vertical-axis mirror `yAxisMirror` (`a = -1, b = 1, k = 1`)! -/
theorem similar_copy_bracket (g : Similar) {A B : Set P} {p q : P}
    (sub : ∀ z ∈ A, g.f z ∈ B) (hb : Bracket A p q) :
    Bracket B (g.f p) (g.f q) := by
  obtain ⟨n, hnorm, hU, hL⟩ := hb
  have hfn : NormalAt B (g.f p) (flip g.a g.b n) := similar_copy_normalAt g sub hnorm
  have hdiff (z : P) : g.f z - g.f p = g.k • flip g.a g.b (z - p) := by
    simp only [Similar.f, add_sub_add_left_eq_sub, ← smul_sub, flip_sub]
  have hinner (z : P) : ⟪flip g.a g.b n, g.f z - g.f p⟫ = g.k * ⟪n, z - p⟫ := by
    rw [hdiff z, real_inner_smul_right, flip_inner]
    have hfl : flip g.a g.b (flip g.a g.b n) = n := by
      apply PiLp.ext; intro i; fin_cases i
      · simp [flip, ← mul_assoc, ← sq, g.ax]
      · simp [flip, ← mul_assoc, ← sq, g.byy]
    rw [hfl]
  have hnorm_sq (z : P) : ‖g.f z - g.f p‖ ^ 2 = g.k ^ 2 * ‖z - p‖ ^ 2 := by
    rw [hdiff z, norm_smul, Real.norm_eq_abs, abs_of_pos g.pos, flip_norm g.ax g.byy, mul_pow]
  have hk3 : 0 < g.k ^ 3 := pow_pos g.pos 3
  refine ⟨flip g.a g.b n, hfn, ?_, ?_⟩
  · rcases hU with hneg | ⟨a, ha, hlt⟩
    · left; rw [hinner]; exact mul_neg_of_pos_of_neg g.pos hneg
    · right; refine ⟨g.f a, sub a ha, ?_⟩
      rw [hinner, hinner, hnorm_sq, hnorm_sq]
      have : g.k ^ 3 * (⟪n, q - p⟫ * ‖a - p‖ ^ 2) < g.k ^ 3 * (⟪n, a - p⟫ * ‖q - p‖ ^ 2) :=
        mul_lt_mul_of_pos_left hlt hk3
      linarith
  · rcases hL with hpos | ⟨a, ha, hlt⟩
    · left; rw [hinner]; exact mul_pos g.pos hpos
    · right; refine ⟨g.f a, sub a ha, ?_⟩
      rw [hinner, hinner, hnorm_sq, hnorm_sq]
      have : g.k ^ 3 * (⟪n, a - p⟫ * ‖q - p‖ ^ 2) < g.k ^ 3 * (⟪n, q - p⟫ * ‖a - p‖ ^ 2) :=
        mul_lt_mul_of_pos_left hlt hk3
      linarith

/-- **Universal Pullback Theorem for `CellOK` (`pull_cellOK`)**:
    If `CellOK pool tag h U V` holds on preimage sets `U, V ⊆ pool` with witnesses restricted
    to `pool`, then `CellOK pool tag h (g.f '' U) (g.f '' V)` holds AUTOMATICALLY by `Pull.pull`!
    This eliminates blocks `11` (105 cells) and `12` (196 cells) — 301 cells in one stroke! -/
theorem pull_cellOK {pool : Set P} {tag : P → P → Prop} {h : P → ℝ}
    (g : Similar)
    (copies : ∀ x ∈ pool, g.f x ∈ pool)
    (labels : ∀ x ∈ pool, ∀ y ∈ pool, |h (g.f y) - h (g.f x)| = g.k * |h y - h x|)
    (keep : ∀ x ∈ pool, ∀ y ∈ pool, tag x y → tag (g.f x) (g.f y))
    {U V : Set P} (hU : U ⊆ pool) (hV : V ⊆ pool)
    (hc : CoverageLedger.CellOK pool tag h U V) :
    CoverageLedger.CellOK pool tag h (g.f '' U) (g.f '' V) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ s v supp gap
  obtain ⟨b, w, supp'⟩ := pull g copies supp
  rw [labels x (hU hx) y (hV hy), g.scale] at gap
  have gap' : dist x y < |h y - h x| := lt_of_mul_lt_mul_left gap g.pos.le
  exact keep x (hU hx) y (hV hy) (hc x hx y hy b w supp' gap')

/-- **Elimination of Blocks `11` and `12` (`adjacent_of_00_01_pool`)**:
    In any `Window W` with `bodySet = pool`, if `level 1 ⊆ S.f '' (level 0 ∩ pool)` (which holds
    for the actual construction via the 14 preimage slices of `Level 0 ∩ pool`) and `00`/`01`
    are discharged on `level 0` (with `pool`-restricted witnesses on the `pool` slices), then
    ALL of `W.Adjacent` (including all 105 cells of `11` and all 196 cells of `12`) follows
    immediately without ever proving `11` or `12` separately! -/
theorem adjacent_of_00_01_pool
    {K B : Set P} {e : P} {m k : ℝ} {T : ℕ → Mesh} {h : P → ℝ}
    (W : Window K B e m k T h)
    (hbody : W.bodySet = W.pool)
    (hprev0 : ∀ x ∈ W.level 1, ∃ z ∈ W.level 0 ∩ W.pool, W.S.f z = x)
    (h00 : Check W.frontSet W.tag h W.level 0 0)
    (h01 : Check W.frontSet W.tag h W.level 0 1)
    (h00_pool : CoverageLedger.CellOK W.pool W.tag h (W.level 0 ∩ W.pool) (W.level 0 ∩ W.pool))
    (h01_pool : CoverageLedger.CellOK W.pool W.tag h (W.level 0 ∩ W.pool) (W.level 1)) :
    W.Adjacent := by
  constructor
  · intro d hd
    interval_cases d
    · exact h00
    · exact h01
  · intro d hd
    interval_cases d
    · -- Block 11: pulled back from (level 0 ∩ pool) × (level 0 ∩ pool)
      intro x hx y hy s v supp gap
      rw [hbody] at supp
      obtain ⟨z, hz, rfl⟩ := hprev0 x hx
      obtain ⟨w, hw, rfl⟩ := hprev0 y hy
      exact pull_cellOK W.S W.copies W.labels W.keep Set.inter_subset_right
        Set.inter_subset_right h00_pool _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ s v supp gap
    · -- Block 12: pulled back from (level 0 ∩ pool) × (level 1)
      intro x hx y hy s v supp gap
      rw [hbody] at supp
      obtain ⟨z, hz, rfl⟩ := hprev0 x hx
      obtain ⟨w, hw, rfl⟩ := W.prev 1 le_rfl y hy
      exact pull_cellOK W.S W.copies W.labels W.keep Set.inter_subset_right
        (W.inner 1 le_rfl) h01_pool _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ s v supp gap

/-- **Full Vertical-Axis Mirror Transfer (`yAxisMirror_preserves_cellOK`)**:
    Extends `CoverageLedger.mirror_preserves_label_and_four` to ALL `CellOK` obligations
    (subsuming `Four`, `Bracket`, `Rail`, `tag`, and label bounds simultaneously!). -/
theorem yAxisMirror_preserves_cellOK {D D' : Set P} {tag tag' : P → P → Prop} {h : P → ℝ}
    {U V : Set P}
    (hD : ∀ z ∈ D, CoverageLedger.yAxisMirror.f z ∈ D')
    (hD_inv : ∀ z ∈ D', CoverageLedger.yAxisMirror.f z ∈ D)
    (hodd : ∀ z, h (CoverageLedger.yAxisMirror.f z) = -h z)
    (htag : ∀ x y, tag x y → tag' (CoverageLedger.yAxisMirror.f x) (CoverageLedger.yAxisMirror.f y))
    (hc : CoverageLedger.CellOK D tag h U V) :
    CoverageLedger.CellOK D' tag' h
      (CoverageLedger.yAxisMirror.f '' U) (CoverageLedger.yAxisMirror.f '' V) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ s v supp gap
  obtain ⟨b, w, supp'⟩ := pull CoverageLedger.yAxisMirror hD supp
  rw [hodd, hodd, CoverageLedger.yAxisMirror_dist] at gap
  have hneg : |-h y - -h x| = |h y - h x| := by
    rw [show -h y - -h x = -(h y - h x) by ring, abs_neg]
  rw [hneg] at gap
  -- `hD_inv` is unused in this direction (kept explicit for symmetry audit documentation)
  let _ := hD_inv
  exact htag x y (hc x hx y hy b w supp' gap)

/-- Mirror transfer of `Bracket` under `yAxisMirror`. -/
theorem yAxisMirror_preserves_bracket {D D' : Set P} {p q : P}
    (hD : ∀ z ∈ D, CoverageLedger.yAxisMirror.f z ∈ D')
    (hb : Bracket D p q) :
    Bracket D' (CoverageLedger.yAxisMirror.f p) (CoverageLedger.yAxisMirror.f q) :=
  similar_copy_bracket CoverageLedger.yAxisMirror hD hb

/-! ## Section 5: Generalized `PocketPassed` for `LocalWalls (02, 13)` -/

/-- Generalized `Pocket` allowing any `Passed D tag h p q` certificate (label bound, `tag`,
    `Four`, `Rail`, OR our Local-Fan `Bracket`!), not just `Four D q p ∨ tag p q`. -/
def PocketPassed (D : Set P) (tag : P → P → Prop) (h : P → ℝ) (L : ℕ → Set P)
    (e : P) (m k : ℝ) (i : ℕ) : Prop :=
  ∀ p ∈ L i, ∀ q ∈ L (i + 2), 0.45 * (m * k ^ i) ≤ dist p e →
    dist p e < 8.02 * (m * k ^ i) → dist q e < 0.0171 * (m * k ^ i) →
    Passed D tag h p q

/-- `PocketPassed` implies `Check D tag h L i (i + 2)` via the exact same `shield` radius
    argument as `Adjacent.pocket_check`, allowing `Bracket` and label bounds to close `02`/`13`! -/
theorem pocketPassed_check {K D : Set P} {m k : ℝ} {e : P} {L : ℕ → Set P}
    {tag : P → P → Prop} {h : P → ℝ} {i : ℕ}
    (t : Tail K e m k) (enc : Encloses D e (m * k ^ i))
    (low : ∀ p ∈ L i, 0.45 * (m * k ^ i) ≤ dist p e)
    (high : ∀ q ∈ L (i + 2), dist q e < 0.45 * (m * k ^ (i + 1)))
    (cert : PocketPassed D tag h L e m k i) : Check D tag h L i (i + 2) := by
  intro p hp q hq s v supp gap
  have mpos := mul_pos t.mpos (pow_pos (show 0 < k by linarith [t.lo]) i)
  have bound := high q hq
  rw [pow_succ] at bound
  have near : dist q e < 0.0171 * (m * k ^ i) := by
    linarith [mul_lt_mul_of_pos_left t.hi mpos]
  have len := shield supp mpos enc (by linarith)
  have mid : dist p e < 8.02 * (m * k ^ i) := by linarith [dist_triangle p q e]
  exact passed_sound (cert _ hp _ hq (low _ hp) mid near) supp gap

/-! ## Section 6: Exact Kernel-Verified Redundancy Counts Against `CoverageLedger` -/

/-- Exact count of cells in blocks `11` and `12` that are redundant `S`-pullbacks of `00`/`01`. -/
theorem card_redundant_11_12 :
    CoverageLedger.pairs11.length + CoverageLedger.pairs12.length = 301 := by
  rw [CoverageLedger.card_pairs11, CoverageLedger.card_pairs12]

/-- Exact count of cells remaining in blocks `00` and `01`. -/
theorem card_blocks_00_01 :
    CoverageLedger.pairs00.length + CoverageLedger.pairs01.length = 598 := by
  rw [CoverageLedger.card_pairs00, CoverageLedger.card_pairs01]

/-- Exact count of curve-involved cells across all 899 cells (all eligible for `LocalFanCovers`). -/
theorem card_curve_involved_total :
    (CoverageLedger.allClasses.filter CoverageLedger.PairClass.isCurveCurve).length +
    (CoverageLedger.allClasses.filter CoverageLedger.PairClass.isCurveGuard).length = 542 := by
  rw [CoverageLedger.count_curve_curve_total, CoverageLedger.count_curve_guard_total]

/-- Exact conservation of the 899-cell ledger split into `00+01` (598) and redundant `11+12` (301). -/
theorem exact_reduction_split :
    (CoverageLedger.pairs00.length + CoverageLedger.pairs01.length) +
    (CoverageLedger.pairs11.length + CoverageLedger.pairs12.length) =
    CoverageLedger.allClasses.length := by
  rw [card_blocks_00_01, card_redundant_11_12, CoverageLedger.card_total_cells]

/-- Exact count of `guard × guard` cells inside `00` and `01` alone (vs 357 total). -/
def guardGuard0001 : Nat :=
  (CoverageLedger.allL0.map fun a =>
    ((CoverageLedger.allL0.filter fun b => a.idx ≤ b.idx).filter fun b =>
      (CoverageLedger.classify00 a b).isGuardGuard).length).sum +
  (CoverageLedger.allL0.map fun a =>
    (CoverageLedger.allP.filter fun b =>
      (CoverageLedger.classify01 a b).isGuardGuard).length).sum

theorem card_guard_guard_00_01 : guardGuard0001 = 231 := by decide

/-- Exact count of `curve × *` cells inside `00` and `01` alone (367 vs 542 total). -/
def curveInvolved0001 : Nat :=
  (CoverageLedger.allL0.map fun a =>
    ((CoverageLedger.allL0.filter fun b => a.idx ≤ b.idx).filter fun b =>
      (CoverageLedger.classify00 a b).isCurveCurve ||
      (CoverageLedger.classify00 a b).isCurveGuard).length).sum +
  (CoverageLedger.allL0.map fun a =>
    (CoverageLedger.allP.filter fun b =>
      (CoverageLedger.classify01 a b).isCurveCurve ||
      (CoverageLedger.classify01 a b).isCurveGuard).length).sum

theorem card_curve_involved_00_01 : curveInvolved0001 = 367 := by decide

/-- Exact count of `00+01` partition: `231 (guard×guard) + 367 (curve-involved) = 598`. -/
theorem card_00_01_partition : guardGuard0001 + curveInvolved0001 = 598 := by
  rw [card_guard_guard_00_01, card_curve_involved_00_01]

end

end LocalFanReduction
end DT

#print axioms DT.LocalFanReduction.dist_sq_interior_disk
#print axioms DT.LocalFanReduction.dist_sq_exterior_disk
#print axioms DT.LocalFanReduction.interior_disk_lower_witness
#print axioms DT.LocalFanReduction.exterior_fan_disk_iff
#print axioms DT.LocalFanReduction.exterior_fan_of_nonpos_inner
#print axioms DT.LocalFanReduction.two_tangent_disk_bracket
#print axioms DT.LocalFanReduction.two_tangent_disk_bracket_of_disks
#print axioms DT.LocalFanReduction.exposed_arc_bracket
#print axioms DT.LocalFanReduction.local_fan_excludes
#print axioms DT.LocalFanReduction.exposed_arc_excludes
#print axioms DT.LocalFanReduction.passed_of_bracket
#print axioms DT.LocalFanReduction.fan_label_of_endpoints
#print axioms DT.LocalFanReduction.cellOK_of_localFanCovers
#print axioms DT.LocalFanReduction.cellOK_curve_decomp
#print axioms DT.LocalFanReduction.cellOK_curve_curve_decomp
#print axioms DT.LocalFanReduction.similar_hasDerivAt_comp
#print axioms DT.LocalFanReduction.similar_copy_tangent
#print axioms DT.LocalFanReduction.similar_copy_normalAt
#print axioms DT.LocalFanReduction.similar_copy_bracket
#print axioms DT.LocalFanReduction.pull_cellOK
#print axioms DT.LocalFanReduction.adjacent_of_00_01_pool
#print axioms DT.LocalFanReduction.yAxisMirror_preserves_cellOK
#print axioms DT.LocalFanReduction.yAxisMirror_preserves_bracket
#print axioms DT.LocalFanReduction.pocketPassed_check
#print axioms DT.LocalFanReduction.card_redundant_11_12
#print axioms DT.LocalFanReduction.card_blocks_00_01
#print axioms DT.LocalFanReduction.card_curve_involved_total
#print axioms DT.LocalFanReduction.exact_reduction_split
#print axioms DT.LocalFanReduction.card_guard_guard_00_01
#print axioms DT.LocalFanReduction.card_curve_involved_00_01
#print axioms DT.LocalFanReduction.card_00_01_partition
