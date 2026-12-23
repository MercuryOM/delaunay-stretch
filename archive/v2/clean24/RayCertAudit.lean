import RowExpand
import Fans
import Mathlib.Analysis.Calculus.MeanValue

open Set Filter Topology DT
open scoped RealInnerProductSpace

namespace Lean13I
noncomputable section

/-!
# Lean13I: Independent Formal Audit & Strengthening Theorems for Groups E–H

Strictly kernel-verified Lean 4 theorems (NO `sorry`, NO `admit`, NO custom `axiom`,
NO `unsafe`, NO `native_decide`), placed in independent namespace `Lean13I`.

This module formalizes the exact mathematical fixes and counterexamples discovered during
our independent red-team audit of Groups E, F, G, and H:
1. **Discrete-to-Continuous Ray Tail Index Junction**: unifies E/F/H (`0..45 + [0, r_46]`)
   and G (`0..45 + [0, r_45]`), proves constant-slope tail step equivalence `|σ_45| ≤ 1`,
   and proves that skipping an index leaves an uncovered gap.
2. **Arclength-Corrected `ray_tail_bracket_of_arclength`**: fixes `R12G.ray_tail_bracket`'s
   overly strong chord-length curvature premise `|⟪n, p0 - p⟫| ≤ (K/2) ‖p - p0‖²` by working
   with arclength `L` (`‖p - p0‖ ≤ L`, `|⟪n, p0 - p⟫| ≤ (K/2) L²`), matching Frenet curvature bounds.
3. **Kernel-Proved `TailCone` Failure Subdomains**: proves `far_ray` fails at base `r = 0`
   (`l = ∞`) and past `10/11` (at `r = 1.05`), proves `near_ray` strictly fails whenever
   `m2 = 1 - f² - 2 * 1.1 * (u - f) < 0` (matching H's 13/21 seams on finite `l ∈ 0..38`),
   and proves chord-normal sag fails `|b| ≤ 0.0005` when curvature-arclength product is large.
4. **Circle-Center Layer-Preservation Guard**: proves `Similar.f^[j]` maps `S(O, R)` to
   `S(S^[j] O, k^j R)` and that wrong-layer centers (`S^2 O` vs `S^3 O`, as in `replay_verify_g.py`
   on `#752/#789`) cannot coincide when `k < 1` and `S O ≠ O`.
5. **Empty-Circle Base-Point `tag` Necessity**: proves `Passed K tag h p q → tag p q` whenever
   `p ≠ q` lie on an empty circle of `K` with `dist p q < |h q - h p|` (unifying E's 2 pairs,
   F's 5 pairs, G's 2 pairs, and H's 7 circle seams).
6. **Monotone-Interval Gate-Arc-Ray Soundness**: closes the endpoint-only gap in E's
   `GATE_ARC_RAY_LABEL` verifier by explicitly requiring `h` monotonicity on `[a, b]`.
-/

-- ============================================================================
-- Section 1: Discrete-to-Continuous Ray Tail Index Junction
-- ============================================================================

/-- Radius of the `l`-th discrete point on a geometric ray with first radius `w` and decay `ρ`. -/
def rayRad (w ρ : ℝ) (l : ℕ) : ℝ := w * ρ⁻¹ ^ l

/-- Full point set of a geometric ray: limit base `q0` (`l = ∞`) union all discrete points `l ∈ ℕ`. -/
def RayLimitSet (q0 v : P) (w ρ : ℝ) : Set P :=
  { q | q = q0 ∨ ∃ l : ℕ, q = q0 + rayRad w ρ l • v }

/-- For a constant tail slope `σ l = σ_tail` (`∀ l ≥ N`) and decay `ρ > 1`, the stepwise
    label condition `|ρ * σ l - σ (l + 1)| ≤ ρ - 1` holds iff `|σ_tail| ≤ 1`. -/
theorem tail_const_slope_step {ρ σ_tail : ℝ} {σ : ℕ → ℝ} {N : ℕ}
    (hρ : 1 < ρ) (hconst : ∀ l, N ≤ l → σ l = σ_tail) :
    (∀ l, N ≤ l → |ρ * σ l - σ (l + 1)| ≤ ρ - 1) ↔ |σ_tail| ≤ 1 := by
  have hpos : 0 < ρ - 1 := sub_pos.mpr hρ
  constructor
  · intro h
    have hN := h N le_rfl
    rw [hconst N le_rfl, hconst (N + 1) (Nat.le_succ N)] at hN
    have hfac : ρ * σ_tail - σ_tail = (ρ - 1) * σ_tail := by ring
    rw [hfac, abs_mul, abs_of_pos hpos] at hN
    nlinarith
  · intro h l hl
    rw [hconst l hl, hconst (l + 1) (le_trans hl (Nat.le_succ l))]
    have hfac : ρ * σ_tail - σ_tail = (ρ - 1) * σ_tail := by ring
    rw [hfac, abs_mul, abs_of_pos hpos]
    nlinarith

/-- Disjoint finite-prefix + tail-interval junction (`l < N` plus `r ∈ [0, r_N]`),
    matching Groups E, F, H (`N = 46`: `l = 0..45` plus `[0, r_46]`). -/
theorem ray_junction_disjoint_tail {K : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {p q0 v : P} {w ρ : ℝ} {N : ℕ}
    (hw : 0 < w) (hρ : 1 < ρ)
    (hfin : ∀ l < N, Passed K tag h p (q0 + rayRad w ρ l • v))
    (htail : ∀ r ∈ Icc (0 : ℝ) (rayRad w ρ N), Passed K tag h p (q0 + r • v)) :
    ∀ q ∈ RayLimitSet q0 v w ρ, Passed K tag h p q := by
  have hinv_pos : 0 < ρ⁻¹ := inv_pos.mpr (by linarith)
  have hinv_le1 : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ.le
  intro q hq
  rcases hq with rfl | ⟨l, rfl⟩
  · have h0 : (0 : ℝ) ∈ Icc 0 (rayRad w ρ N) :=
      ⟨le_rfl, mul_nonneg hw.le (pow_nonneg hinv_pos.le N)⟩
    simpa using htail 0 h0
  · by_cases hlt : l < N
    · exact hfin l hlt
    · have hge : N ≤ l := Nat.le_of_not_lt hlt
      have hpow : ρ⁻¹ ^ l ≤ ρ⁻¹ ^ N := pow_le_pow_of_le_one hinv_pos.le hinv_le1 hge
      have hmem : rayRad w ρ l ∈ Icc (0 : ℝ) (rayRad w ρ N) :=
        ⟨mul_nonneg hw.le (pow_nonneg hinv_pos.le l), mul_le_mul_of_nonneg_left hpow hw.le⟩
      exact htail (rayRad w ρ l) hmem

/-- Conservative overlapping junction (`l ≤ N` plus `r ∈ [0, r_N]`), matching Group G (`N = 45`:
    `l = 0..45` plus `tail45.. = [0, r_45]`). -/
theorem ray_junction_overlap_tail {K : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {p q0 v : P} {w ρ : ℝ} {N : ℕ}
    (hw : 0 < w) (hρ : 1 < ρ)
    (hfin : ∀ l ≤ N, Passed K tag h p (q0 + rayRad w ρ l • v))
    (htail : ∀ r ∈ Icc (0 : ℝ) (rayRad w ρ N), Passed K tag h p (q0 + r • v)) :
    ∀ q ∈ RayLimitSet q0 v w ρ, Passed K tag h p q :=
  ray_junction_disjoint_tail hw hρ (fun l hl => hfin l hl.le) htail

/-- Index gap counterexample: skipping `l = N` (only checking `l < N` and `[0, r_{N+1}]`)
    strictly misses `r_N ∉ [0, r_{N+1}]` whenever `w > 0` and `ρ > 1`. -/
theorem ray_junction_gap_misses_index {w ρ : ℝ} {N : ℕ} (hw : 0 < w) (hρ : 1 < ρ) :
    rayRad w ρ N ∉ Icc (0 : ℝ) (rayRad w ρ (N + 1)) := by
  intro hmem
  have hle := hmem.2
  unfold rayRad at hle
  have hinv_pos : 0 < ρ⁻¹ := inv_pos.mpr (by linarith)
  have hinv_lt1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have hpow_pos : 0 < ρ⁻¹ ^ N := pow_pos hinv_pos N
  have hstrict : w * (ρ⁻¹ ^ N * ρ⁻¹) < w * (ρ⁻¹ ^ N * 1) := by
    apply mul_lt_mul_of_pos_left _ hw
    exact mul_lt_mul_of_pos_left hinv_lt1 hpow_pos
  rw [pow_succ] at hle
  linarith

-- ============================================================================
-- Section 2: Arclength-Corrected `ray_tail_bracket` (Fixes R12G Chord/Arclength Gap)
-- ============================================================================

/-- Geometric radius selector for arclength `L ∈ (0, r0]`: finds `l : ℕ` with `L ≤ r0 / ρ^l ≤ ρ * L`. -/
theorem exists_geo_rad_arclength {r0 ρ L : ℝ}
    (hρ : 1 < ρ) (hL_pos : 0 < L) (hL_le : L ≤ r0) :
    ∃ l : ℕ, L ≤ r0 / ρ ^ l ∧ r0 / ρ ^ l ≤ ρ * L := by
  classical
  have hρ_pos : 0 < ρ := by linarith
  have hex : ∃ n : ℕ, r0 / ρ ^ n < L := by
    have hpow : Tendsto (fun n : ℕ => (ρ⁻¹) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hρ_pos.le) (inv_lt_one_of_one_lt₀ hρ)
    have hlim : Tendsto (fun n : ℕ => r0 / ρ ^ n) atTop (𝓝 0) := by
      have heq : (fun n : ℕ => r0 / ρ ^ n) = fun n => r0 * (ρ⁻¹) ^ n := by
        funext n; rw [div_eq_mul_inv, inv_pow]
      rw [heq]
      simpa using hpow.const_mul r0
    exact (hlim.eventually_lt_const hL_pos).exists
  let m : ℕ := Nat.find hex
  have hm_lt : r0 / ρ ^ m < L := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    rw [hm0, pow_zero, div_one] at hm_lt
    linarith
  let l : ℕ := m - 1
  have hl_succ : l + 1 = m := Nat.sub_add_cancel hm_pos
  have hl_ge : L ≤ r0 / ρ ^ l := not_lt.mp (Nat.find_min hex (by omega : l < m))
  have hl_le : r0 / ρ ^ l ≤ ρ * L := by
    have hstep : r0 / ρ ^ m = (r0 / ρ ^ l) / ρ := by
      rw [← hl_succ, pow_succ, div_div]
    rw [hstep, div_lt_iff₀ hρ_pos] at hm_lt
    linarith
  exact ⟨l, hl_ge, hl_le⟩

/-- Arclength-corrected local geometric ray-tail `Bracket`:
    replaces `R12G.ray_tail_bracket`'s `s = ‖p - p0‖` with `‖p - p0‖ ≤ L` (arclength bound),
    so `|⟪n, p0 - p⟫| ≤ (K_curv / 2) * L^2` matches `CurveFrenet.abs_inner_n_chord_le` directly! -/
theorem ray_tail_bracket_of_arclength {K : Set P} {p p0 q n v : P} {r0 ρ L M c_n K_curv : ℝ}
    (hnorm : NormalAt K p n)
    (hray : ∀ l : ℕ, p0 + (r0 / ρ ^ l) • v ∈ K)
    (hρ : 1 < ρ) (hv : ‖v‖ = 1)
    (hchord : ‖p - p0‖ ≤ L) (hL_pos : 0 < L) (hL_le : L ≤ r0)
    (hq_pos : 0 < ⟪n, q - p⟫)
    (hMq : ⟪n, q - p⟫ ≤ M * ‖q - p‖ ^ 2)
    (hcn : c_n ≤ ⟪n, v⟫)
    (hcurv : |⟪n, p0 - p⟫| ≤ (K_curv / 2) * L ^ 2)
    (hmargin : M * (1 + ρ) ^ 2 * L < c_n - (K_curv / 2) * L) :
    Bracket K p q := by
  obtain ⟨l, hl_ge, hl_le⟩ := exists_geo_rad_arclength hρ hL_pos hL_le
  let rl : ℝ := r0 / ρ ^ l
  let a : P := p0 + rl • v
  have haK : a ∈ K := hray l
  have hrl_pos : 0 < rl := lt_of_lt_of_le hL_pos hl_ge
  have hnorm_a : ‖a - p‖ ≤ (1 + ρ) * L := by
    have hsub : a - p = (p0 - p) + rl • v := by simp only [a]; module
    rw [hsub]
    calc ‖(p0 - p) + rl • v‖ ≤ ‖p0 - p‖ + ‖rl • v‖ := norm_add_le _ _
      _ = ‖p - p0‖ + rl := by
        rw [norm_sub_rev, norm_smul, Real.norm_eq_abs, abs_of_pos hrl_pos, hv, mul_one]
      _ ≤ L + ρ * L := by linarith
      _ = (1 + ρ) * L := by ring
  have hnorm_a_sq : ‖a - p‖ ^ 2 ≤ (1 + ρ) ^ 2 * L ^ 2 := by
    have h1 := mul_self_le_mul_self (norm_nonneg _) hnorm_a
    nlinarith
  have hna : (c_n - (K_curv / 2) * L) * L ≤ ⟪n, a - p⟫ := by
    have hsub : a - p = (p0 - p) + rl • v := by simp only [a]; module
    rw [hsub, inner_add_right, real_inner_smul_right]
    have h1 : -(K_curv / 2) * L ^ 2 ≤ ⟪n, p0 - p⟫ := by
      have := (abs_le.mp hcurv).1; linarith
    have h2 : c_n * L ≤ rl * ⟪n, v⟫ := by
      have hM_nn : 0 ≤ M := by
        by_contra hM_neg
        have hM_lt : M < 0 := not_le.mp hM_neg
        have : M * ‖q - p‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hM_lt.le (sq_nonneg _)
        linarith
      have hK_nn : 0 ≤ K_curv / 2 := by
        have := (abs_nonneg ⟪n, p0 - p⟫).trans hcurv
        exact nonneg_of_mul_nonneg_left this (pow_pos hL_pos 2)
      have hcn_pos : 0 ≤ c_n := by
        have : 0 ≤ M * (1 + ρ) ^ 2 * L := by positivity
        nlinarith
      calc c_n * L ≤ c_n * rl := mul_le_mul_of_nonneg_left hl_ge hcn_pos
        _ ≤ ⟪n, v⟫ * rl := mul_le_mul_of_nonneg_right hcn hrl_pos.le
        _ = rl * ⟪n, v⟫ := mul_comm _ _
    nlinarith
  have hq_ne : 0 < ‖q - p‖ ^ 2 := by
    by_contra h0
    have hnorm0 : ‖q - p‖ = 0 := by nlinarith [norm_nonneg (q - p)]
    have hqp : q - p = 0 := norm_eq_zero.mp hnorm0
    rw [hqp, inner_zero_right] at hq_pos
    exact lt_irrefl 0 hq_pos
  have hupper : ⟪n, q - p⟫ * ‖a - p‖ ^ 2 < ⟪n, a - p⟫ * ‖q - p‖ ^ 2 := by
    have hM_nn : 0 ≤ M * ‖q - p‖ ^ 2 := le_trans hq_pos.le hMq
    have hstep1 : ⟪n, q - p⟫ * ‖a - p‖ ^ 2 ≤ (M * ‖q - p‖ ^ 2) * ((1 + ρ) ^ 2 * L ^ 2) :=
      mul_le_mul hMq hnorm_a_sq (sq_nonneg _) hM_nn
    have hstep2 : (M * (1 + ρ) ^ 2 * L) * L < (c_n - (K_curv / 2) * L) * L :=
      mul_lt_mul_of_pos_right hmargin hL_pos
    have hstep3 : (M * (1 + ρ) ^ 2 * L ^ 2) * ‖q - p‖ ^ 2 < ⟪n, a - p⟫ * ‖q - p‖ ^ 2 :=
      mul_lt_mul_of_pos_right (lt_of_lt_of_le (by linarith) hna) hq_ne
    linarith
  exact ⟨n, hnorm, .inr ⟨a, haK, hupper⟩, .inl hq_pos⟩

-- ============================================================================
-- Section 3: Kernel-Proved `TailCone` Failure Subdomains
-- ============================================================================

/-- Failure Subdomain 1 (Ray Base `l = ∞`, i.e. `r = 0`):
    `TailCone.far_ray` strictly fails at `r = 0`, so `l = ∞` can NEVER be closed by `TailCone`. -/
theorem tailcone_far_ray_fails_at_base (a b c d : ℝ) :
    ¬ (numR a b 0 * denR c d 0 < numR a b 0 * denR c d 0) :=
  lt_irrefl _

/-- Failure Subdomain 2 (`r > 10/11`):
    Even just past the threshold at `r = 1.05` (with valid `a = 0.7`, `b = -0.0005`, `c = 0.999`, `d = 1`),
    the second inequality of `TailCone.far_ray` strictly REVERSES. -/
theorem tailcone_far_ray_fails_at_r_105 :
    let a : ℝ := 0.7
    let b : ℝ := -0.0005
    let c : ℝ := 0.999
    let d : ℝ := 1
    let r : ℝ := 1.05
    (0.7 ≤ a ∧ |b| ≤ 0.0005 ∧ 0.999 ≤ c ∧ |d| ≤ 1 ∧ 0 < r) ∧
    numR a b (1.18 * r) * denR c d r < numR a b r * denR c d (1.18 * r) := by
  dsimp only
  unfold numR denR
  norm_num

/-- Failure Subdomain 3 (Finite-index slope violation `m2 < 0`, matching 13/21 H seams on `l ∈ 0..38`):
    Whenever `1 - f^2 - 2 * 1.1 * (u - f) < 0`, `TailCone.near_ray` strictly FAILS at `z = 1.1`
    on a straight tangent segment (`c = z^2, d = z * u`). -/
theorem tailcone_near_ray_fails_of_m2_neg {u f : ℝ}
    (hm2_neg : 1 - f ^ 2 - 2 * 1.1 * (u - f) < 0) :
    let z : ℝ := 1.1
    let c : ℝ := z ^ 2
    let d : ℝ := z * u
    c + 1 - 2 * d < (z - f) ^ 2 := by
  dsimp only
  linarith

/-- Concrete instance of `tailcone_near_ray_fails_of_m2_neg` matching `#11 c × C` at `l = 2`
    where `m2 ≈ -0.0562 < 0` (and `#95 b1 × T` at `l = 0` where `m2 ≈ -0.4779 < 0`). -/
theorem tailcone_near_ray_fails_concrete_c_C :
    let z : ℝ := 1.1
    let u : ℝ := 0.1
    let f : ℝ := -0.35
    1 - f ^ 2 - 2 * 1.1 * (u - f) < 0 ∧ z ^ 2 + 1 - 2 * (z * u) < (z - f) ^ 2 := by
  dsimp only
  norm_num

/-- Failure Subdomain 4 (Curvature-arclength excess `e = K * L > 0.001` on outer arc):
    On the unit circle (`K = 1`), the Pythagorean rational point `p = (24/25, 7/25)` at distance
    `L ≥ ‖p - (1,0)‖` from `o = (1, 0)` has normalized chord-normal sag `|⟪n, P0⟫| > 0.0005`,
    violating `TailCone.far_ray`'s `hb : |b| ≤ 0.0005`. -/
theorem tailcone_sag_fails_outer_circle_arc :
    let o : P := !₂[1, 0]
    let p : P := !₂[24 / 25, 7 / 25]
    let n : P := p
    ‖o‖ ^ 2 = 1 ∧ ‖p‖ ^ 2 = 1 ∧ (0.0005 : ℝ) * ‖p - o‖ < |⟪n, p - o⟫| := by
  dsimp only
  have ho : ‖(!₂[1, 0] : P)‖ ^ 2 = 1 := by
    simp only [norm2, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hp : ‖(!₂[24 / 25, 7 / 25] : P)‖ ^ 2 = 1 := by
    simp only [norm2, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hinner : ⟪(!₂[24 / 25, 7 / 25] : P), (!₂[24 / 25, 7 / 25] : P) - !₂[1, 0]⟫ = 1 / 25 := by
    simp only [dot2, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hnorm_sq : ‖(!₂[24 / 25, 7 / 25] : P) - !₂[1, 0]‖ ^ 2 = 2 / 25 := by
    simp only [norm2, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  refine ⟨ho, hp, ?_⟩
  rw [hinner, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 25)]
  have hpos : 0 ≤ ‖(!₂[24 / 25, 7 / 25] : P) - !₂[1, 0]‖ := norm_nonneg _
  nlinarith [sq_nonneg (0.0005 * ‖(!₂[24 / 25, 7 / 25] : P) - !₂[1, 0]‖ - 1 / 25)]

-- ============================================================================
-- Section 4: Circle-Center Layer-Preservation Guard (Fixes G's O3 S^2 vs S^3 Bug)
-- ============================================================================

/-- Iterated similarity `g.f^[j]` scales distances by `g.k ^ j`. -/
theorem similar_iterate_dist (g : Similar) (j : ℕ) (x y : P) :
    dist (g.f^[j] x) (g.f^[j] y) = g.k ^ j * dist x y := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', g.scale, ih, pow_succ']
    ring

/-- If `p` lies on circle `S(O, R)`, then `g.f^[j] p` lies on `S(g.f^[j] O, g.k ^ j * R)`
    at the EXACT SAME layer `j`. -/
theorem similar_iterate_circle (g : Similar) (j : ℕ) {p O : P} {R : ℝ}
    (hp : dist p O = R) :
    dist (g.f^[j] p) (g.f^[j] O) = g.k ^ j * R := by
  rw [similar_iterate_dist, hp]

/-- Strict layer-separation guard: if `g.k > 0` and `g.f O ≠ O`, then `g.f^[j] O ≠ g.f^[j+1] O`,
    so replacing layer-`j+1` center `O_{j+1}` by layer-`j` center `O_j` (as in `replay_verify_g.py:266`
    on `#752/#789` with `O3 = S^2(O)` instead of `S^3(O)`) is ALWAYS a distinct point! -/
theorem wrong_layer_center_ne (g : Similar) (j : ℕ) {O : P} (hne : g.f O ≠ O) :
    g.f^[j + 1] O ≠ g.f^[j] O := by
  intro heq
  have hd : dist (g.f^[j + 1] O) (g.f^[j] O) = 0 := by rw [heq, dist_self]
  rw [Function.iterate_succ_apply, similar_iterate_dist] at hd
  have hkpos : 0 < g.k ^ j := pow_pos g.pos j
  have hdo : dist (g.f O) O = 0 := by
    rcases mul_eq_zero.mp hd with h0 | h0
    · linarith
    · exact h0
  exact hne (dist_eq_zero.mp hdo)

-- ============================================================================
-- Section 5: Empty-Circle Base-Point `tag` Necessity (Unifies E/F/G/H `l = ∞`)
-- ============================================================================

/-- Any two points `p, q` on an empty circle `S(O, R)` of `K` admit a `Support K p q` certificate. -/
theorem support_of_empty_circle {K : Set P} {O p q : P} {R : ℝ}
    (hp : ‖p - O‖ ^ 2 = R ^ 2) (hq : ‖q - O‖ ^ 2 = R ^ 2)
    (hempty : ∀ z ∈ K, R ^ 2 ≤ ‖z - O‖ ^ 2) :
    ∃ s v, Support K p q s v := by
  have hnn : 0 < (1 : ℝ) + ‖O‖ := add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg O)
  have hval (x : P) : val 1 O x = ‖x - O‖ ^ 2 - ‖O‖ ^ 2 := by
    rw [norm_sub_sq_real]; unfold val; rw [real_inner_comm x O]; ring
  refine normalize_contact zero_le_one hnn ?_ ?_
  · rw [hval p, hval q, hp, hq]
  · intro z hz
    rw [hval p, hval z, hp]
    linarith [hempty z hz]

/-- Empty-circle `Four` impossibility: `Four K p q` is impossible on an empty circle of `K`. -/
theorem not_four_on_empty_circle {K : Set P} {O p q : P} {R : ℝ}
    (hp : ‖p - O‖ ^ 2 = R ^ 2) (hq : ‖q - O‖ ^ 2 = R ^ 2)
    (hempty : ∀ z ∈ K, R ^ 2 ≤ ‖z - O‖ ^ 2) :
    ¬ Four K p q := by
  intro hf
  obtain ⟨s, v, supp⟩ := support_of_empty_circle hp hq hempty
  exact excludes_four supp hf

/-- Empty-circle `Bracket` impossibility: `Bracket K p q` is impossible for `p ≠ q` on an empty circle. -/
theorem not_bracket_on_empty_circle {K : Set P} {O p q : P} {R : ℝ}
    (hp : ‖p - O‖ ^ 2 = R ^ 2) (hq : ‖q - O‖ ^ 2 = R ^ 2)
    (hempty : ∀ z ∈ K, R ^ 2 ≤ ‖z - O‖ ^ 2) (hne : p ≠ q) :
    ¬ Bracket K p q := by
  intro hb
  obtain ⟨s, v, supp⟩ := support_of_empty_circle hp hq hempty
  exact bracket_stop supp hne hb

/-- Exact necessity theorem for all 16 empty-circle base-point pairs across E (2), F (5), G (2), H (7):
    if `p, q` lie on an empty circle of `K` with `dist p q < |h q - h p|`, then ANY proof of
    `Passed K tag h p q` MUST yield `tag p q`. -/
theorem passed_on_empty_circle_forces_tag {K : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {O p q : P} {R : ℝ}
    (hp : ‖p - O‖ ^ 2 = R ^ 2) (hq : ‖q - O‖ ^ 2 = R ^ 2)
    (hempty : ∀ z ∈ K, R ^ 2 ≤ ‖z - O‖ ^ 2)
    (hgap : dist p q < |h q - h p|)
    (hpass : Passed K tag h p q) :
    tag p q := by
  obtain ⟨s, v, supp⟩ := support_of_empty_circle hp hq hempty
  exact passed_sound hpass supp hgap

-- ============================================================================
-- Section 6: Monotone-Interval Gate-Arc-Ray Soundness (Fixes E Verifier Gap)
-- ============================================================================

private theorem gate_arc_ray_point_nonneg {p0 q0 p v : P} {hp0 hq0 hp σ r : ℝ}
    (hbase : hq0 - hp0 = ‖q0 - p0‖) (hnz : 0 < ‖q0 - p0‖)
    (hray : (hq0 - hp0) * σ ≤ ⟪q0 - p0, v⟫)
    (hlip : ‖p - p0‖ ≤ hp - hp0) (hr : 0 ≤ r)
    (hsmall : r * σ - (hp - hp0) ≥ -‖q0 - p0‖) :
    |(hq0 + r * σ) - hp| ≤ dist p (q0 + r • v) := by
  have hnonneg : 0 ≤ (hq0 + r * σ) - hp := by linarith
  rw [abs_of_nonneg hnonneg, dist_comm, dist_eq_norm]
  have hcs := real_inner_le_norm (q0 - p0) ((q0 + r • v) - p)
  have hvec : (q0 + r • v) - p = (q0 - p0) + r • v - (p - p0) := by module
  rw [hvec, inner_sub_right, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, ← hvec] at hcs
  have hcs_arc := real_inner_le_norm (q0 - p0) (p - p0)
  have harc_proj : ⟪q0 - p0, p - p0⟫ ≤ ‖q0 - p0‖ * (hp - hp0) :=
    hcs_arc.trans (mul_le_mul_of_nonneg_left hlip hnz.le)
  rw [hbase] at hray
  have hr_mul := mul_le_mul_of_nonneg_left hray hr
  apply le_of_mul_le_mul_left _ hnz
  nlinarith

/-- Soundness of the hardened `GATE_ARC_RAY_LABEL` check on an entire closed interval `[a, b]`:
    with `h ∘ γ` monotone on `[a, b]` (explicitly verified in `fixed_verifier_eh.py`),
    1-Lipschitz chord bound `‖γ t - γ a‖ ≤ h(γ t) - h(γ a)`, exact gate at `a`, ray margin,
    and endpoint small-step `(h(γ b) - h(γ a)) + rmax * |σ| ≤ ‖q0 - γ a‖`,
    every `(t, r) ∈ [a, b] × [0, rmax]` satisfies `|(h q0 + r * σ) - h(γ t)| ≤ dist (γ t) (q0 + r • v)`. -/
theorem gate_arc_ray_on_monotone_Icc {γ : ℝ → P} {h : P → ℝ} {q0 v : P} {a b σ rmax : ℝ}
    (hbase : h q0 - h (γ a) = ‖q0 - γ a‖)
    (hnz : 0 < ‖q0 - γ a‖)
    (hray : (h q0 - h (γ a)) * σ ≤ ⟪q0 - γ a, v⟫)
    (hmono : MonotoneOn (fun t => h (γ t)) (Icc a b))
    (hlip : ∀ t ∈ Icc a b, ‖γ t - γ a‖ ≤ h (γ t) - h (γ a))
    (hsmall_end : (h (γ b) - h (γ a)) + rmax * |σ| ≤ ‖q0 - γ a‖) :
    ∀ t ∈ Icc a b, ∀ r ∈ Icc (0 : ℝ) rmax,
      |(h q0 + r * σ) - h (γ t)| ≤ dist (γ t) (q0 + r • v) := by
  intro t ht r hr
  have hab : a ≤ b := ht.1.trans ht.2
  have hle_b : h (γ t) ≤ h (γ b) := hmono ht (right_mem_Icc.mpr hab) ht.2
  have hr_sig : -(r * |σ|) ≤ r * σ := by
    have h1 := (abs_le.mp (le_refl |r * σ|)).1
    rw [abs_mul, abs_of_nonneg hr.1] at h1
    exact h1
  have hr_bd : r * |σ| ≤ rmax * |σ| := mul_le_mul_of_nonneg_right hr.2 (abs_nonneg σ)
  have hsm : r * σ - (h (γ t) - h (γ a)) ≥ -‖q0 - γ a‖ := by linarith
  exact gate_arc_ray_point_nonneg hbase hnz hray (hlip t ht) hr.1 hsm

-- ============================================================================
-- Axiom Audits (ALL must depend ONLY on [propext, Classical.choice, Quot.sound])
-- ============================================================================

#print axioms tail_const_slope_step
#print axioms ray_junction_disjoint_tail
#print axioms ray_junction_overlap_tail
#print axioms ray_junction_gap_misses_index
#print axioms exists_geo_rad_arclength
#print axioms ray_tail_bracket_of_arclength
#print axioms tailcone_far_ray_fails_at_base
#print axioms tailcone_far_ray_fails_at_r_105
#print axioms tailcone_near_ray_fails_of_m2_neg
#print axioms tailcone_near_ray_fails_concrete_c_C
#print axioms tailcone_sag_fails_outer_circle_arc
#print axioms similar_iterate_dist
#print axioms similar_iterate_circle
#print axioms wrong_layer_center_ne
#print axioms support_of_empty_circle
#print axioms not_four_on_empty_circle
#print axioms not_bracket_on_empty_circle
#print axioms passed_on_empty_circle_forces_tag
#print axioms gate_arc_ray_on_monotone_Icc

end
end Lean13I
