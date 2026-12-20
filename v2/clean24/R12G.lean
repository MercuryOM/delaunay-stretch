import Verify
import Fans
open Set Filter Topology
open scoped RealInnerProductSpace

namespace DT
namespace Lean12G
noncomputable section

/-- 2D determinant helper `det2 u v = u 0 * v 1 - u 1 * v 0`. -/
def det2 (u v : P) : ℝ := u 0 * v 1 - u 1 * v 0

/-! ### 1. Exact Equivalence of Translated Dot-Form `Four` (Arb Verifier Soundness) -/

/-- The interval-stable dot-product expression evaluated in the Arb verifier
    equals `DT.inc p q a b` identically. -/
theorem inc_eq_dot_form (p q a b : P) :
    inc p q a b =
      turn p q a * ⟪b - p, b - q⟫ - turn p q b * ⟪a - p, a - q⟫ := by
  simp only [inc, turn, dot2, norm2, PiLp.sub_apply]
  ring

/-- Soundness of the Arb dot-product `Four` test: produces `DT.Four K p q`. -/
theorem four_of_dot_form {K : Set P} {p q a b : P}
    (ha : a ∈ K) (hb : b ∈ K)
    (hX : 0 < turn p q a) (hY : turn p q b < 0)
    (hdot : turn p q a * ⟪b - p, b - q⟫ < turn p q b * ⟪a - p, a - q⟫) :
    Four K p q := by
  refine ⟨a, ha, b, hb, hX, hY, ?_⟩
  rw [inc_eq_dot_form]
  linarith

/-- Direct bridge to `DT.Passed` from the Arb dot-product `Four` test. -/
theorem passed_of_dot_four {K : Set P} {tag : P → P → Prop} {h : P → ℝ} {p q a b : P}
    (ha : a ∈ K) (hb : b ∈ K)
    (hX : 0 < turn p q a) (hY : turn p q b < 0)
    (hdot : turn p q a * ⟪b - p, b - q⟫ < turn p q b * ⟪a - p, a - q⟫) :
    Passed K tag h p q :=
  .inr (.inr (.inl (four_of_dot_form ha hb hX hY hdot)))

/-! ### 2. Cocircular Exterior `Four` Theorem (Class 4: `737` & `804` for ALL `r > 0`) -/

/-- Translation invariance of `DT.inc` relative to an arbitrary circle center `O`. -/
theorem inc_translate (O p q a b : P) :
    inc p q a b =
      turn p q a * (‖b - O‖ ^ 2 - ‖p - O‖ ^ 2) -
      turn p q b * (‖a - O‖ ^ 2 - ‖p - O‖ ^ 2) +
      turn p a b * (‖q - O‖ ^ 2 - ‖p - O‖ ^ 2) := by
  simp only [inc, turn, norm2, PiLp.sub_apply]
  ring

/-- When `p, a, b` lie on the same circle `(O, R)`, `inc p q a b` collapses to a single product. -/
theorem inc_on_circle {O p q a b : P} {R : ℝ}
    (hp : ‖p - O‖ = R) (ha : ‖a - O‖ = R) (hb : ‖b - O‖ = R) :
    inc p q a b = turn p a b * (‖q - O‖ ^ 2 - R ^ 2) := by
  rw [inc_translate O p q a b, hp, ha, hb]
  ring

/-- Moving strictly outward from a circle point `a` (`0 < ⟪a - O, v⟫`) stays strictly outside
    the circle for EVERY positive step `r > 0`. -/
theorem circle_exterior_norm_sq {O a v : P} {R r : ℝ}
    (ha : ‖a - O‖ = R) (hout : 0 < ⟪a - O, v⟫) (hr : 0 < r) :
    R ^ 2 < ‖(a + r • v) - O‖ ^ 2 := by
  have hsub : (a + r • v) - O = (a - O) + r • v := by module
  rw [hsub, norm_add_sq_real, ha, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos hr]
  have h1 : 0 < 2 * (r * ⟪a - O, v⟫) := by positivity
  have h2 : 0 ≤ (r * ‖v‖) ^ 2 := sq_nonneg _
  linarith

/-- Exact linear dependence of `turn p (a + r • v) a` on `r`. -/
theorem turn_ray_at_base (p a v : P) (r : ℝ) :
    turn p (a + r • v) a = r * det2 v (a - p) := by
  simp only [turn, det2, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

/-- Exact linear dependence of `turn p (a + r • v) b` on `r`. -/
theorem turn_ray_at_other (p a b v : P) (r : ℝ) :
    turn p (a + r • v) b = turn p a b + r * det2 v (b - p) := by
  simp only [turn, det2, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

/-- Analytic `DT.Four K p (a + r • v)` for ALL `r > 0` simultaneously when `p, a, b` lie on
    circle `(O, R)` and the ray from `a` points strictly outward (`0 < ⟪a - O, v⟫`).
    Handles BOTH even and odd reflection parities automatically! -/
theorem cocircular_exterior_four {K : Set P} {O p a b v : P} {R r : ℝ}
    (haK : a ∈ K) (hbK : b ∈ K)
    (hp : ‖p - O‖ = R) (ha : ‖a - O‖ = R) (hb : ‖b - O‖ = R)
    (hout : 0 < ⟪a - O, v⟫) (hr : 0 < r)
    (hsign :
      (0 < det2 v (a - p) ∧ turn p a b < 0 ∧ turn p a b + r * det2 v (b - p) < 0) ∨
      (det2 v (a - p) < 0 ∧ 0 < turn p a b ∧ 0 < turn p a b + r * det2 v (b - p))) :
    Four K p (a + r • v) := by
  have hrad : 0 < ‖(a + r • v) - O‖ ^ 2 - R ^ 2 :=
    sub_pos.mpr (circle_exterior_norm_sq ha hout hr)
  have hta : turn p (a + r • v) a = r * det2 v (a - p) := turn_ray_at_base p a v r
  have htb : turn p (a + r • v) b = turn p a b + r * det2 v (b - p) := turn_ray_at_other p a b v r
  rcases hsign with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · refine ⟨a, haK, b, hbK, ?_, ?_, ?_⟩
    · rw [hta]; exact mul_pos hr h1
    · rw [htb]; exact h3
    · rw [inc_on_circle hp ha hb]
      exact mul_neg_of_neg_of_pos h2 hrad
  · refine ⟨b, hbK, a, haK, ?_, ?_, ?_⟩
    · rw [htb]; exact h3
    · rw [hta]; exact mul_neg_of_pos_of_neg hr h1
    · have hswap : inc p (a + r • v) b a = -inc p (a + r • v) a b := by
        unfold inc turn; ring
      rw [hswap, inc_on_circle hp ha hb]
      exact neg_neg_of_pos (mul_pos h2 hrad)

/-- Direct bridge to `DT.Passed` from `cocircular_exterior_four`. -/
theorem passed_cocircular_exterior {K : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {O p a b v : P} {R r : ℝ}
    (haK : a ∈ K) (hbK : b ∈ K)
    (hp : ‖p - O‖ = R) (ha : ‖a - O‖ = R) (hb : ‖b - O‖ = R)
    (hout : 0 < ⟪a - O, v⟫) (hr : 0 < r)
    (hsign :
      (0 < det2 v (a - p) ∧ turn p a b < 0 ∧ turn p a b + r * det2 v (b - p) < 0) ∨
      (det2 v (a - p) < 0 ∧ 0 < turn p a b ∧ 0 < turn p a b + r * det2 v (b - p))) :
    Passed K tag h p (a + r • v) :=
  .inr (.inr (.inl (cocircular_exterior_four haK hbK hp ha hb hout hr hsign)))

/-! ### 3. Circle Exterior `Bracket` Theorem (for `737` `l = 0..19` with `fans.py` Outer Guards) -/

/-- Exact power-of-a-point identity for a circle `(O, R)` with unit outward normal `n = R⁻¹ • (p - O)`. -/
theorem circle_power_eq {O p z n : P} {R : ℝ}
    (hp : ‖p - O‖ = R) (hn : p - O = R • n) :
    ‖z - O‖ ^ 2 - R ^ 2 = ‖z - p‖ ^ 2 + 2 * R * ⟪n, z - p⟫ := by
  have hsub : z - O = (z - p) + R • n := by
    rw [← hn]; module
  have hnorm_n : ‖R • n‖ = R := by rw [← hn, hp]
  rw [hsub, norm_add_sq_real, hnorm_n, real_inner_smul_right, real_inner_comm (z - p) n]
  ring

/-- For any point `p` on circle `(O, R)` with outward normal `n`, any distinct point `a` on
    the SAME circle `(O, R)` automatically provides the lower `Bracket` witness against ANY
    point `q` strictly outside `(O, R)`. Combined with either `⟪n, q - p⟫ < 0` or a single
    outer guard `Q ∈ K` (from `fans.py` `arc_row`), this yields `DT.Bracket K p q`! -/
theorem circle_exterior_bracket {K : Set P} {O p a q n : P} {R : ℝ}
    (hR : 0 < R) (hp : ‖p - O‖ = R) (hn : p - O = R • n)
    (hnorm : NormalAt K p n)
    (haK : a ∈ K) (ha : ‖a - O‖ = R) (hne : a ≠ p)
    (hq : R ^ 2 < ‖q - O‖ ^ 2)
    (hupper : ⟪n, q - p⟫ < 0 ∨
      ∃ Q ∈ K, ⟪n, q - p⟫ * ‖Q - p‖ ^ 2 < ⟪n, Q - p⟫ * ‖q - p‖ ^ 2) :
    Bracket K p q := by
  have hpow_a : ‖a - p‖ ^ 2 + 2 * R * ⟪n, a - p⟫ = 0 := by
    have := circle_power_eq (z := a) hp hn
    rw [ha, sub_self] at this
    exact this.symm
  have hpow_q : 0 < ‖q - p‖ ^ 2 + 2 * R * ⟪n, q - p⟫ := by
    have := circle_power_eq (z := q) hp hn
    linarith
  have hda : 0 < ‖a - p‖ ^ 2 := pow_pos (norm_sub_pos_iff.mpr hne) 2
  have hlower : ⟪n, a - p⟫ * ‖q - p‖ ^ 2 < ⟪n, q - p⟫ * ‖a - p‖ ^ 2 := by
    apply lt_of_mul_lt_mul_left _ (show (0 : ℝ) ≤ 2 * R by positivity)
    have hmul : 0 < (‖q - p‖ ^ 2 + 2 * R * ⟪n, q - p⟫) * ‖a - p‖ ^ 2 :=
      mul_pos hpow_q hda
    linarith [hmul, congrArg (fun t => t * ‖q - p‖ ^ 2) hpow_a]
  exact ⟨n, hnorm, hupper, .inr ⟨a, haK, hlower⟩⟩

/-- Direct bridge to `DT.Passed` from `circle_exterior_bracket`. -/
theorem passed_circle_exterior_bracket {K : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {O p a q n : P} {R : ℝ}
    (hR : 0 < R) (hp : ‖p - O‖ = R) (hn : p - O = R • n)
    (hnorm : NormalAt K p n)
    (haK : a ∈ K) (ha : ‖a - O‖ = R) (hne : a ≠ p)
    (hq : R ^ 2 < ‖q - O‖ ^ 2)
    (hupper : ⟪n, q - p⟫ < 0 ∨
      ∃ Q ∈ K, ⟪n, q - p⟫ * ‖Q - p‖ ^ 2 < ⟪n, Q - p⟫ * ‖q - p‖ ^ 2) :
    Passed K tag h p q :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inl
    (circle_exterior_bracket hR hp hn hnorm haK ha hne hq hupper)))))))

/-! ### 4. Curve-vs-Ray Gate Theorems (Class 2: `751, 766, 788, 803` & Class 3 Gate Endpoints) -/

/-- Exact gate endpoint `p0` vs ray `q0 + r • w` (`r ≥ 0`): specializes `Guards.gate_abs` at `s = 0`. -/
theorem endpoint_ray_gate_abs {p0 q0 w : P} {a0 b0 y r : ℝ}
    (base : |b0 - a0| = ‖q0 - p0‖)
    (hi : (b0 - a0) * y ≤ ⟪q0 - p0, w⟫)
    (nz : 0 < ‖q0 - p0‖) (hr : 0 ≤ r)
    (small : |r * y| ≤ ‖q0 - p0‖) :
    |(b0 + r * y) - a0| ≤ dist p0 (q0 + r • w) := by
  have h := gate_abs (p := p0) (q := q0) (u := 0) (w := w) (a := a0) (b := b0)
    (x := 0) (y := y) base (by simp) hi nz le_rfl hr (by simpa using small)
  simpa using h

/-- Curvature-to-chord inner product bound: if `‖(p - p0) - s • τ0‖ ≤ (K_curv / 2) * s^2`,
    then the normalized chord `u = s⁻¹ • (p - p0)` satisfies
    `⟪d, u⟫ ≤ ⟪d, τ0⟫ + (K_curv / 2) * s * ‖d‖`. -/
theorem chord_inner_bound_of_curvature {d p p0 τ0 : P} {s K_curv : ℝ}
    (hs : 0 < s) (hdev : ‖(p - p0) - s • τ0‖ ≤ (K_curv / 2) * s ^ 2) :
    ⟪d, s⁻¹ • (p - p0)⟫ ≤ ⟪d, τ0⟫ + (K_curv / 2) * s * ‖d‖ := by
  have hcs : ⟪d, (p - p0) - s • τ0⟫ ≤ ‖d‖ * ‖(p - p0) - s • τ0‖ :=
    real_inner_le_norm d _
  have h1 : ⟪d, p - p0⟫ - s * ⟪d, τ0⟫ ≤ ‖d‖ * ((K_curv / 2) * s ^ 2) := by
    rw [inner_sub_right, real_inner_smul_right] at hcs
    have := mul_le_mul_of_nonneg_left hdev (norm_nonneg d)
    linarith
  rw [real_inner_smul_right]
  have hinv : 0 < s⁻¹ := inv_pos.mpr hs
  have hmul := mul_le_mul_of_nonneg_left h1 hinv.le
  have hsne : s ≠ 0 := hs.ne'
  have hsimp1 : s⁻¹ * (⟪d, p - p0⟫ - s * ⟪d, τ0⟫) = s⁻¹ * ⟪d, p - p0⟫ - ⟪d, τ0⟫ := by
    field_simp [hsne]
  have hsimp2 : s⁻¹ * (‖d‖ * ((K_curv / 2) * s ^ 2)) = (K_curv / 2) * s * ‖d‖ := by
    field_simp [hsne]
  linarith [hmul, hsimp1, hsimp2]

/-- General curve-vs-ray gate safety theorem (covers BOTH `s = 0` and `s > 0`, including
    the exact gate endpoint `(p0, q0)` and the entire closed corner `[0, s_max] × [0, r_max]`!):
    reduces directly to `Guards.gate_abs` via the curvature-corrected normalized chord. -/
theorem curve_ray_gate_abs {p p0 q0 τ0 w : P} {a0 b0 x y s r K_curv : ℝ}
    (base : |b0 - a0| = ‖q0 - p0‖)
    (nz : 0 < ‖q0 - p0‖)
    (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hz : s = 0 → p = p0)
    (hdev : ‖(p - p0) - s • τ0‖ ≤ (K_curv / 2) * s ^ 2)
    (hlo : ⟪q0 - p0, τ0⟫ + (K_curv / 2) * s * ‖q0 - p0‖ ≤ (b0 - a0) * x)
    (hhi : (b0 - a0) * y ≤ ⟪q0 - p0, w⟫)
    (hsmall : |r * y - s * x| ≤ ‖q0 - p0‖) :
    |(b0 + r * y) - (a0 + s * x)| ≤ dist p (q0 + r • w) := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · rw [hz rfl]
    simpa using endpoint_ray_gate_abs base hhi nz hr (by simpa using hsmall)
  · let u : P := s⁻¹ • (p - p0)
    have hp_eq : p0 + s • u = p := by
      simp only [u, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
      abel
    have hlo_u : ⟪q0 - p0, u⟫ ≤ (b0 - a0) * x :=
      (chord_inner_bound_of_curvature hs_pos hdev).trans hlo
    have h := gate_abs base hlo_u hhi nz hs_pos.le hr hsmall
    rwa [hp_eq] at h

/-- Direct bridge to `DT.Passed` from `curve_ray_gate_abs`. -/
theorem passed_curve_ray_gate {K : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {p p0 q0 τ0 w : P} {a0 b0 x y s r K_curv : ℝ}
    (hp_val : h p = a0 + s * x) (hq_val : h (q0 + r • w) = b0 + r * y)
    (base : |b0 - a0| = ‖q0 - p0‖)
    (nz : 0 < ‖q0 - p0‖)
    (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hz : s = 0 → p = p0)
    (hdev : ‖(p - p0) - s • τ0‖ ≤ (K_curv / 2) * s ^ 2)
    (hlo : ⟪q0 - p0, τ0⟫ + (K_curv / 2) * s * ‖q0 - p0‖ ≤ (b0 - a0) * x)
    (hhi : (b0 - a0) * y ≤ ⟪q0 - p0, w⟫)
    (hsmall : |r * y - s * x| ≤ ‖q0 - p0‖) :
    Passed K tag h p (q0 + r • w) := by
  left
  rw [hp_val, hq_val]
  exact curve_ray_gate_abs base nz hs hr hz hdev hlo hhi hsmall

/-! ### 5. Strip Outward-Ray `Bracket` Theorem (Class 3: `752` & `789` on ALL `(0,1) × [0,r0]`) -/

/-- Extends `Sweep.sweep_lower` from the opposite-rail gate endpoint `q0` to EVERY point
    `q0 + t • v` (`t ≥ 0`) along a ray pointing outward from the strip's gate circle `O d`
    (`0 ≤ ⟪q0 - O d, v⟫`), yielding `DT.Bracket K p (q0 + t • v)`. -/
theorem strip_outward_ray_bracket {K : Set P} {p q0 n a v : P}
    {d t : ℝ} {O : ℝ → P} {r : ℝ → ℝ}
    (hnorm : NormalAt K p n) (haK : a ∈ K)
    (hd : 0 < d)
    (hstart : ‖O 0 - q0‖ ^ 2 = (r 0) ^ 2)
    (hrd : 0 < r d) (hOd : O d = p - r d • n)
    (hpC : ‖O d - p‖ ^ 2 = (r d) ^ 2)
    (haC : ‖O d - a‖ ^ 2 = (r d) ^ 2)
    (hne : p ≠ a)
    (hmove : ∀ u ∈ Icc 0 d, ∃ w rv z,
      HasDerivAt O w u ∧ HasDerivAt r rv u ∧
      ⟪O u - z, w⟫ = r u * rv ∧ (0 < u → 0 < ⟪z - q0, w⟫))
    (ht : 0 ≤ t)
    (hout : 0 ≤ ⟪q0 - O d, v⟫)
    (hneg : ⟪n, (q0 + t • v) - p⟫ < 0) :
    Bracket K p (q0 + t • v) := by
  have hg := growth (f := fun u => ‖O u - q0‖ ^ 2 - (r u) ^ 2) hd (by
    intro u hu
    obtain ⟨w, rv, z, hW, hV, hA, hB⟩ := hmove u hu
    refine ⟨_, (hW.sub_const q0).norm_sq.sub (hV.pow 2), ?_⟩
    intro hpos _
    specialize hB hpos
    simp only [inner_sub_right, real_inner_comm w, Nat.cast_ofNat,
      show 2 - 1 = 1 from rfl, pow_one] at hA hB ⊢
    linarith)
  have hq0_out : (r d) ^ 2 < ‖O d - q0‖ ^ 2 := by linarith [hg, hstart]
  let q : P := q0 + t • v
  have hq_out : (r d) ^ 2 < ‖O d - q‖ ^ 2 := by
    have hsub : q - O d = (q0 - O d) + t • v := by simp only [q]; module
    rw [norm_sub_rev (O d) q, hsub, norm_add_sq_real, real_inner_smul_right,
      norm_sub_rev q0 (O d)]
    have h1 : 0 ≤ 2 * (t * ⟪q0 - O d, v⟫) := by positivity
    have h2 : 0 ≤ ‖t • v‖ ^ 2 := sq_nonneg _
    linarith
  have idn (x : P) : ‖O d - x‖ ^ 2 - ‖O d - p‖ ^ 2 =
      ‖x - p‖ ^ 2 + 2 * r d * ⟪n, x - p⟫ := by
    rw [hOd, show p - r d • n - x = -((x - p) + r d • n) by module,
      show p - r d • n - p = -(r d • n) by module, norm_neg, norm_neg, norm_add_sq_real,
      real_inner_smul_right, real_inner_comm (x - p) n]
    ring
  have hQ : 0 < ‖q - p‖ ^ 2 + 2 * r d * ⟪n, q - p⟫ := by linarith [idn q, hpC, hq_out]
  have hA : ‖a - p‖ ^ 2 + 2 * r d * ⟪n, a - p⟫ = 0 := by linarith [idn a, hpC, haC]
  have hlow : ⟪n, a - p⟫ * ‖q - p‖ ^ 2 < ⟪n, q - p⟫ * ‖a - p‖ ^ 2 := by
    apply lt_of_mul_lt_mul_left _ (show (0 : ℝ) ≤ 2 * r d by positivity)
    have hpos_a : 0 < ‖a - p‖ ^ 2 := pow_pos (norm_sub_pos_iff.mpr hne.symm) 2
    linarith only [mul_pos hQ hpos_a, congrArg (fun z => z * ‖q - p‖ ^ 2) hA]
  exact ⟨n, hnorm, .inl hneg, .inr ⟨a, haK, hlow⟩⟩

/-- Direct bridge to `DT.Passed` from `strip_outward_ray_bracket`. -/
theorem passed_strip_outward_ray {K : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {p q0 n a v : P} {d t : ℝ} {O : ℝ → P} {r : ℝ → ℝ}
    (hnorm : NormalAt K p n) (haK : a ∈ K)
    (hd : 0 < d) (hstart : ‖O 0 - q0‖ ^ 2 = (r 0) ^ 2)
    (hrd : 0 < r d) (hOd : O d = p - r d • n)
    (hpC : ‖O d - p‖ ^ 2 = (r d) ^ 2) (haC : ‖O d - a‖ ^ 2 = (r d) ^ 2) (hne : p ≠ a)
    (hmove : ∀ u ∈ Icc 0 d, ∃ w rv z,
      HasDerivAt O w u ∧ HasDerivAt r rv u ∧
      ⟪O u - z, w⟫ = r u * rv ∧ (0 < u → 0 < ⟪z - q0, w⟫))
    (ht : 0 ≤ t) (hout : 0 ≤ ⟪q0 - O d, v⟫) (hneg : ⟪n, (q0 + t • v) - p⟫ < 0) :
    Passed K tag h p (q0 + t • v) :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inl
    (strip_outward_ray_bracket hnorm haK hd hstart hrd hOd hpC haC hne hmove ht hout hneg)))))))

/-! ### 6. Local Geometric Ray-Tail `Bracket` Theorem (for `723, 724, 725` on `t2` near `t = 1`) -/

/-- For any `s ∈ (0, r0]` and geometric decay ratio `ρ > 1`, there exists `l : ℕ`
    such that `s ≤ r0 / ρ^l ≤ ρ * s`. -/
theorem exists_geometric_radius {r0 ρ s : ℝ}
    (hρ : 1 < ρ) (hs_pos : 0 < s) (hs_le : s ≤ r0) :
    ∃ l : ℕ, s ≤ r0 / ρ ^ l ∧ r0 / ρ ^ l ≤ ρ * s := by
  classical
  have hρ_pos : 0 < ρ := by linarith
  have hr0_pos : 0 < r0 := lt_of_lt_of_le hs_pos hs_le
  have hex : ∃ n : ℕ, r0 / ρ ^ n < s := by
    have hpow : Tendsto (fun n : ℕ => (ρ⁻¹) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hρ_pos.le) (inv_lt_one_of_one_lt₀ hρ)
    have hlim : Tendsto (fun n : ℕ => r0 / ρ ^ n) atTop (𝓝 0) := by
      have heq : (fun n : ℕ => r0 / ρ ^ n) = fun n => r0 * (ρ⁻¹) ^ n := by
        funext n; rw [div_eq_mul_inv, inv_pow]
      rw [heq]
      simpa using hpow.const_mul r0
    exact (hlim.eventually_lt_const hs_pos).exists
  let m : ℕ := Nat.find hex
  have hm_lt : r0 / ρ ^ m < s := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    rw [hm0, pow_zero, div_one] at hm_lt
    linarith
  let l : ℕ := m - 1
  have hl_succ : l + 1 = m := Nat.sub_add_cancel hm_pos
  have hl_ge : s ≤ r0 / ρ ^ l := not_lt.mp (Nat.find_min hex (by omega : l < m))
  have hl_le : r0 / ρ ^ l ≤ ρ * s := by
    have hstep : r0 / ρ ^ m = (r0 / ρ ^ l) / ρ := by
      rw [← hl_succ, pow_succ, div_div]
    rw [hstep, div_lt_iff₀ hρ_pos] at hm_lt
    linarith
  exact ⟨l, hl_ge, hl_le⟩

/-- Local geometric ray-tail `Bracket`: when `q` is on the positive outer side (`0 < ⟪n, q - p⟫`)
    with bounded ratio `⟪n, q - p⟫ ≤ M * ‖q - p‖^2`, and a local geometric ray
    `p0 + (r0 / ρ^l) • v ∈ K` converges to `p0` with `0 < s = ‖p - p0‖ ≤ r0`,
    picking `l` with `s ≤ r_l ≤ ρ * s` yields `DT.Bracket K p q`! -/
theorem ray_tail_bracket {K : Set P} {p p0 q n v : P} {r0 ρ s M c_n K_curv : ℝ}
    (hnorm : NormalAt K p n)
    (hray : ∀ l : ℕ, p0 + (r0 / ρ ^ l) • v ∈ K)
    (hρ : 1 < ρ) (hv : ‖v‖ = 1)
    (hs_eq : s = ‖p - p0‖) (hs_pos : 0 < s) (hs_le : s ≤ r0)
    (hq_pos : 0 < ⟪n, q - p⟫)
    (hMq : ⟪n, q - p⟫ ≤ M * ‖q - p‖ ^ 2)
    (hcn : c_n ≤ ⟪n, v⟫)
    (hcurv : |⟪n, p0 - p⟫| ≤ (K_curv / 2) * s ^ 2)
    (hmargin : M * (1 + ρ) ^ 2 * s < c_n - (K_curv / 2) * s) :
    Bracket K p q := by
  obtain ⟨l, hl_ge, hl_le⟩ := exists_geometric_radius hρ hs_pos hs_le
  let rl : ℝ := r0 / ρ ^ l
  let a : P := p0 + rl • v
  have haK : a ∈ K := hray l
  have hrl_pos : 0 < rl := lt_of_lt_of_le hs_pos hl_ge
  have hnorm_a : ‖a - p‖ ≤ (1 + ρ) * s := by
    have hsub : a - p = (p0 - p) + rl • v := by simp only [a]; module
    rw [hsub]
    calc ‖(p0 - p) + rl • v‖ ≤ ‖p0 - p‖ + ‖rl • v‖ := norm_add_le _ _
      _ = s + rl := by
        rw [norm_sub_rev, ← hs_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hrl_pos, hv, mul_one]
      _ ≤ s + ρ * s := by linarith
      _ = (1 + ρ) * s := by ring
  have hnorm_a_sq : ‖a - p‖ ^ 2 ≤ (1 + ρ) ^ 2 * s ^ 2 := by
    have h1 := mul_self_le_mul_self (norm_nonneg _) hnorm_a
    nlinarith
  have hna : (c_n - (K_curv / 2) * s) * s ≤ ⟪n, a - p⟫ := by
    have hsub : a - p = (p0 - p) + rl • v := by simp only [a]; module
    rw [hsub, inner_add_right, real_inner_smul_right]
    have h1 : -(K_curv / 2) * s ^ 2 ≤ ⟪n, p0 - p⟫ := by
      have := (abs_le.mp hcurv).1; linarith
    have h2 : c_n * s ≤ rl * ⟪n, v⟫ := by
      have hcn_pos : 0 ≤ c_n := by
        have hM_nn : 0 ≤ M := by
          have hq_nn : 0 ≤ ‖q - p‖ ^ 2 := sq_nonneg _
          by_contra hM_neg
          have hM_lt : M < 0 := not_le.mp hM_neg
          have : M * ‖q - p‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hM_lt.le hq_nn
          linarith
        have hK_nn : 0 ≤ K_curv / 2 := by
          have := (abs_nonneg ⟪n, p0 - p⟫).trans hcurv
          exact nonneg_of_mul_nonneg_left this (pow_pos hs_pos 2)
        have : 0 ≤ M * (1 + ρ) ^ 2 * s := by positivity
        nlinarith
      calc c_n * s ≤ c_n * rl := mul_le_mul_of_nonneg_left hl_ge hcn_pos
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
    have hstep1 : ⟪n, q - p⟫ * ‖a - p‖ ^ 2 ≤ (M * ‖q - p‖ ^ 2) * ((1 + ρ) ^ 2 * s ^ 2) := by
      have hM_nn : 0 ≤ M * ‖q - p‖ ^ 2 := le_trans hq_pos.le hMq
      exact mul_le_mul hMq hnorm_a_sq (sq_nonneg _) hM_nn
    have hstep2 : (M * (1 + ρ) ^ 2 * s) * s < (c_n - (K_curv / 2) * s) * s :=
      mul_lt_mul_of_pos_right hmargin hs_pos
    have hstep3 : (M * (1 + ρ) ^ 2 * s ^ 2) * ‖q - p‖ ^ 2 < ⟪n, a - p⟫ * ‖q - p‖ ^ 2 :=
      mul_lt_mul_of_pos_right (lt_of_lt_of_le (by linarith) hna) hq_ne
    linarith
  exact ⟨n, hnorm, .inr ⟨a, haK, hupper⟩, .inl hq_pos⟩

/-- Direct bridge to `DT.Passed` from `ray_tail_bracket`. -/
theorem passed_ray_tail_bracket {K : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {p p0 q n v : P} {r0 ρ s M c_n K_curv : ℝ}
    (hnorm : NormalAt K p n)
    (hray : ∀ l : ℕ, p0 + (r0 / ρ ^ l) • v ∈ K)
    (hρ : 1 < ρ) (hv : ‖v‖ = 1)
    (hs_eq : s = ‖p - p0‖) (hs_pos : 0 < s) (hs_le : s ≤ r0)
    (hq_pos : 0 < ⟪n, q - p⟫)
    (hMq : ⟪n, q - p⟫ ≤ M * ‖q - p‖ ^ 2)
    (hcn : c_n ≤ ⟪n, v⟫)
    (hcurv : |⟪n, p0 - p⟫| ≤ (K_curv / 2) * s ^ 2)
    (hmargin : M * (1 + ρ) ^ 2 * s < c_n - (K_curv / 2) * s) :
    Passed K tag h p q :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inl
    (ray_tail_bracket hnorm hray hρ hv hs_eq hs_pos hs_le hq_pos hMq hcn hcurv hmargin)))))))

/-! ### 7. Fixed-Witness Negative-Side `Bracket` Theorem (Class 3: `805` with `W3:inf`) -/

/-- Single fixed negative-side `Bracket` witness (used for `805` with `a = W3:inf ∈ bodySet`). -/
theorem fixed_witness_neg_bracket {K : Set P} {p q n a : P}
    (hnorm : NormalAt K p n) (haK : a ∈ K)
    (hneg : ⟪n, q - p⟫ < 0)
    (hlow : ⟪n, a - p⟫ * ‖q - p‖ ^ 2 < ⟪n, q - p⟫ * ‖a - p‖ ^ 2) :
    Bracket K p q :=
  ⟨n, hnorm, .inl hneg, .inr ⟨a, haK, hlow⟩⟩

/-- Direct bridge to `DT.Passed` from `fixed_witness_neg_bracket`. -/
theorem passed_fixed_witness_neg_bracket {K : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {p q n a : P}
    (hnorm : NormalAt K p n) (haK : a ∈ K)
    (hneg : ⟪n, q - p⟫ < 0)
    (hlow : ⟪n, a - p⟫ * ‖q - p‖ ^ 2 < ⟪n, q - p⟫ * ‖a - p‖ ^ 2) :
    Passed K tag h p q :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inl
    (fixed_witness_neg_bracket hnorm haK hneg hlow)))))))

/-! ### Axiom Audit (`#print axioms` for every exported theorem) -/

#print axioms inc_eq_dot_form
#print axioms four_of_dot_form
#print axioms passed_of_dot_four
#print axioms inc_translate
#print axioms inc_on_circle
#print axioms circle_exterior_norm_sq
#print axioms turn_ray_at_base
#print axioms turn_ray_at_other
#print axioms cocircular_exterior_four
#print axioms passed_cocircular_exterior
#print axioms circle_power_eq
#print axioms circle_exterior_bracket
#print axioms passed_circle_exterior_bracket
#print axioms endpoint_ray_gate_abs
#print axioms chord_inner_bound_of_curvature
#print axioms curve_ray_gate_abs
#print axioms passed_curve_ray_gate
#print axioms strip_outward_ray_bracket
#print axioms passed_strip_outward_ray
#print axioms exists_geometric_radius
#print axioms ray_tail_bracket
#print axioms passed_ray_tail_bracket
#print axioms fixed_witness_neg_bracket
#print axioms passed_fixed_witness_neg_bracket

end
end Lean12G
end DT
