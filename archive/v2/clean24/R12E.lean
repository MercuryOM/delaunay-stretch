import Verify
import AvgTangent
import FiniteRayApprox

open Set
open scoped RealInnerProductSpace

namespace DT
noncomputable section

/-!
# Lean12E: Reusable Lean 4 Theorems for Curve × Non-Local Ray Exclusion (`Verify.Passed`)

Strict separation of kernel-proved theorems vs. external Arb numerical certificates:
- This file contains ONLY pure Lean 4 proofs (0 `sorry`, 0 `admit`, 0 custom `axiom`,
  0 `unsafe`, 0 `native_decide`).
- All external Arb computations live in `generate_e_certs.py` and `strict_replay_e.py`.

Contents:
1. Translation-invariant anti-wrapping `Four` identity (`inc_eq_dot_det`, `four_of_dot_det_form`).
2. Exact gate 1-Lipschitz arc + ray-tail label theorem (`gate_arc_ray_label`, `gate_ray_label`).
3. Curve-endpoint factor-`s` average-tangent `Four` pull (`endpoint_four_pull_b/a`, `endpoint_four_pull_b_of_C1`).
4. Ray-base factor-`r` `Four` pull (`ray_four_pull_b/a`).
5. Same-strip swept inscribed circle + ray-tail `Bracket` (`circle_ray_bracket`, `sweep_ray_bracket_of_sweep`, `strip_gate_ray_passed`).
6. Turning-circle chord corner closure (`turning_corner_passed`, isolating `(B, W)` to `tag`).
7. Exact `GeoRay.limitSet` reduction from finite prefix `l < N` + radius tail `[0, r_N]` (`geoRay_limitSet_of_finite_and_tail`)
   and gapless closed interval partition coverage (`partition_cover_Icc`).
-/

/-! ## 1. Translation-Invariant Anti-Wrapping `Four` Identity -/

theorem turn_eq_det2_sub (p q a : P) :
    turn p q a = det2 (q - p) (a - p) := by
  simp only [turn, det2, PiLp.sub_apply]

theorem det2_sub_right_eq (p q a : P) :
    det2 (q - p) (a - p) = det2 (q - p) (a - q) := by
  simp only [det2, PiLp.sub_apply]
  ring

theorem inc_eq_dot_det (p q a b : P) :
    inc p q a b =
      turn p q a * ⟪b - p, b - q⟫ - turn p q b * ⟪a - p, a - q⟫ := by
  simp only [inc, turn, dot2, norm2, PiLp.sub_apply]
  ring

theorem four_of_dot_det_form {K : Set P} {p q a b : P}
    (ha : a ∈ K) (hb : b ∈ K)
    (hX : 0 < det2 (q - p) (a - p))
    (hY : det2 (q - p) (b - p) < 0)
    (hinc : det2 (q - p) (a - p) * ⟪b - p, b - q⟫ <
            det2 (q - p) (b - p) * ⟪a - p, a - q⟫) :
    Four K p q := by
  refine ⟨a, ha, b, hb, ?_, ?_, ?_⟩
  · rwa [turn_eq_det2_sub]
  · rwa [turn_eq_det2_sub]
  · rw [inc_eq_dot_det, turn_eq_det2_sub, turn_eq_det2_sub]
    linarith

theorem passed_of_dot_det_four {K : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {p q a b : P} (ha : a ∈ K) (hb : b ∈ K)
    (hX : 0 < det2 (q - p) (a - p))
    (hY : det2 (q - p) (b - p) < 0)
    (hinc : det2 (q - p) (a - p) * ⟪b - p, b - q⟫ <
            det2 (q - p) (b - p) * ⟪a - p, a - q⟫) :
    Passed K tag h p q :=
  Or.inr (Or.inr (Or.inl (four_of_dot_det_form ha hb hX hY hinc)))

/-! ## 2. Exact Gate 1-Lipschitz Arc + Ray-Tail Label Theorem -/

private theorem gate_arc_ray_label_nonneg {p₀ q₀ p v : P} {hp₀ hq₀ hp σ s r : ℝ}
    (hbase : hq₀ - hp₀ = ‖q₀ - p₀‖)
    (hnz : 0 < ‖q₀ - p₀‖)
    (hray : (hq₀ - hp₀) * σ ≤ ⟪q₀ - p₀, v⟫)
    (harc_lip : ‖p - p₀‖ ≤ s)
    (harc_h : hp - hp₀ = s)
    (hr : 0 ≤ r)
    (hsmall : r * σ - (hp - hp₀) ≥ -‖q₀ - p₀‖) :
    |(hq₀ + r * σ) - hp| ≤ dist p (q₀ + r • v) := by
  have hnonneg : 0 ≤ (hq₀ + r * σ) - hp := by linarith
  rw [abs_of_nonneg hnonneg, dist_comm, dist_eq_norm]
  have hcs := real_inner_le_norm (q₀ - p₀) ((q₀ + r • v) - p)
  have hvec : (q₀ + r • v) - p = (q₀ - p₀) + r • v - (p - p₀) := by module
  rw [hvec, inner_sub_right, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, ← hvec] at hcs
  have hcs_arc := real_inner_le_norm (q₀ - p₀) (p - p₀)
  have harc_proj : ⟪q₀ - p₀, p - p₀⟫ ≤ ‖q₀ - p₀‖ * s :=
    hcs_arc.trans (mul_le_mul_of_nonneg_left harc_lip hnz.le)
  rw [hbase] at hray
  have hr_mul := mul_le_mul_of_nonneg_left hray hr
  apply le_of_mul_le_mul_left _ hnz
  nlinarith

/-- General sign-free exact-gate theorem for a 1-Lipschitz arc moving toward the gate
    mate's label and a protection ray tail `q₀ + r • v` (`r ≥ 0`, including `r = 0`).
    Covers all 7 `BOUNDARY_TIGHT` gate corners (8 gates) in Lean12E, including closed endpoints. -/
theorem gate_arc_ray_label {p₀ q₀ p v : P} {hp₀ hq₀ hp σ s r : ℝ}
    (hbase : |hq₀ - hp₀| = ‖q₀ - p₀‖)
    (hnz : 0 < ‖q₀ - p₀‖)
    (hray : (hq₀ - hp₀) * σ ≤ ⟪q₀ - p₀, v⟫)
    (harc_lip : ‖p - p₀‖ ≤ s)
    (harc_dir : (hq₀ - hp₀) * (hp - hp₀) = ‖q₀ - p₀‖ * s)
    (hr : 0 ≤ r)
    (hsmall : |r * σ - (hp - hp₀)| ≤ ‖q₀ - p₀‖) :
    |(hq₀ + r * σ) - hp| ≤ dist p (q₀ + r • v) := by
  have hsm := abs_le.mp hsmall
  rcases le_total hp₀ hq₀ with hle | hle
  · have hpos : hq₀ - hp₀ = ‖q₀ - p₀‖ := by
      rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hbase
    have hh : hp - hp₀ = s := by
      rw [hpos] at harc_dir
      exact mul_left_cancel₀ hnz.ne' harc_dir
    exact gate_arc_ray_label_nonneg hpos hnz hray harc_lip hh hr (by linarith [hsm.1])
  · have hneg : -(hq₀ - hp₀) = ‖q₀ - p₀‖ := by
      have := abs_of_nonpos (sub_nonpos.mpr hle)
      linarith
    have hbase' : (-hq₀) - (-hp₀) = ‖q₀ - p₀‖ := by linarith
    have hray' : ((-hq₀) - (-hp₀)) * (-σ) ≤ ⟪q₀ - p₀, v⟫ := by linarith
    have hh' : (-hp) - (-hp₀) = s := by
      have h1 : ‖q₀ - p₀‖ * ((-hp) - (-hp₀)) = (hq₀ - hp₀) * (hp - hp₀) := by
        rw [← hneg]; ring
      exact mul_left_cancel₀ hnz.ne' (h1.trans harc_dir)
    have hres := gate_arc_ray_label_nonneg hbase' hnz hray' harc_lip hh' hr (by linarith [hsm.2])
    have heq : |(-hq₀ + r * (-σ)) - (-hp)| = |(hq₀ + r * σ) - hp| := by
      rw [show (-hq₀ + r * (-σ)) - (-hp) = -((hq₀ + r * σ) - hp) by ring, abs_neg]
    rwa [heq] at hres

/-- Special case `p = p₀` (`s = 0`): closed gate endpoint vs. entire ray tail `r ∈ [0, R]`
    (including the limit base `r = 0`). -/
theorem gate_ray_label {p₀ q₀ v : P} {hp₀ hq₀ σ r : ℝ}
    (hbase : |hq₀ - hp₀| = ‖q₀ - p₀‖)
    (hnz : 0 < ‖q₀ - p₀‖)
    (hray : (hq₀ - hp₀) * σ ≤ ⟪q₀ - p₀, v⟫)
    (hr : 0 ≤ r)
    (hsmall : |r * σ| ≤ ‖q₀ - p₀‖) :
    |(hq₀ + r * σ) - hp₀| ≤ dist p₀ (q₀ + r • v) :=
  gate_arc_ray_label (s := 0) hbase hnz hray (by simp) (by ring) hr (by simpa using hsmall)

theorem passed_of_gate_arc_ray {K : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {p₀ q₀ p v : P} {σ s r : ℝ}
    (hbase : |h q₀ - h p₀| = ‖q₀ - p₀‖)
    (hnz : 0 < ‖q₀ - p₀‖)
    (hray : (h q₀ - h p₀) * σ ≤ ⟪q₀ - p₀, v⟫)
    (hq_h : h (q₀ + r • v) = h q₀ + r * σ)
    (harc_lip : ‖p - p₀‖ ≤ s)
    (harc_dir : (h q₀ - h p₀) * (h p - h p₀) = ‖q₀ - p₀‖ * s)
    (hr : 0 ≤ r)
    (hsmall : |r * σ - (h p - h p₀)| ≤ ‖q₀ - p₀‖) :
    Passed K tag h p (q₀ + r • v) := by
  left
  rw [hq_h]
  exact gate_arc_ray_label hbase hnz hray harc_lip harc_dir hr hsmall

/-! ## 3. Curve-Endpoint Factor-`s` Average-Tangent `Four` Pull -/

/-- Exact factor-`s` identity when witness `b = p₀` and `p = p₀ + s • U` (`s > 0`). -/
theorem inc_endpoint_b_eq (p₀ U q a : P) (s : ℝ) :
    let p := p₀ + s • U
    inc p q a p₀ =
      s * (-det2 (q - p) (a - p) * ⟪U, p₀ - q⟫ +
            det2 (q - p) U * ⟪a - p, a - q⟫) := by
  intro p
  rw [inc_eq_dot_det, turn_eq_det2_sub, turn_eq_det2_sub]
  have hp : p₀ - p = (-s) • U := by simp only [p]; module
  have hdet : det2 (q - p) (p₀ - p) = -s * det2 (q - p) U := by
    rw [hp]; simp only [det2, PiLp.smul_apply, smul_eq_mul]; ring
  have hdot : ⟪p₀ - p, p₀ - q⟫ = -s * ⟪U, p₀ - q⟫ := by
    rw [hp, real_inner_smul_left]
  rw [hdet, hdot]
  ring

/-- Exact factor-`s` identity when witness `a = p₀` and `p = p₀ + s • U` (`s > 0`). -/
theorem inc_endpoint_a_eq (p₀ U q b : P) (s : ℝ) :
    let p := p₀ + s • U
    inc p q p₀ b =
      s * (-det2 (q - p) U * ⟪b - p, b - q⟫ +
            det2 (q - p) (b - p) * ⟪U, p₀ - q⟫) := by
  intro p
  rw [inc_eq_dot_det, turn_eq_det2_sub, turn_eq_det2_sub]
  have hp : p₀ - p = (-s) • U := by simp only [p]; module
  have hdet : det2 (q - p) (p₀ - p) = -s * det2 (q - p) U := by
    rw [hp]; simp only [det2, PiLp.smul_apply, smul_eq_mul]; ring
  have hdot : ⟪p₀ - p, p₀ - q⟫ = -s * ⟪U, p₀ - q⟫ := by
    rw [hp, real_inner_smul_left]
  rw [hdet, hdot]
  ring

theorem endpoint_four_pull_b {K : Set P} {p₀ U q a : P} {s : ℝ}
    (hp₀ : p₀ ∈ K) (ha : a ∈ K) (hs : 0 < s)
    (hU : 0 < det2 (q - (p₀ + s • U)) U)
    (hX : 0 < det2 (q - (p₀ + s • U)) (a - (p₀ + s • U)))
    (hval : -det2 (q - (p₀ + s • U)) (a - (p₀ + s • U)) * ⟪U, p₀ - q⟫ +
             det2 (q - (p₀ + s • U)) U * ⟪a - (p₀ + s • U), a - q⟫ < 0) :
    Four K (p₀ + s • U) q := by
  set p := p₀ + s • U
  refine ⟨a, ha, p₀, hp₀, ?_, ?_, ?_⟩
  · rwa [turn_eq_det2_sub]
  · rw [turn_eq_det2_sub]
    have hp : p₀ - p = (-s) • U := by simp only [p]; module
    have hdet : det2 (q - p) (p₀ - p) = -s * det2 (q - p) U := by
      rw [hp]; simp only [det2, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hdet]
    nlinarith
  · rw [inc_endpoint_b_eq]
    exact mul_neg_of_pos_of_neg hs hval

theorem endpoint_four_pull_a {K : Set P} {p₀ U q b : P} {s : ℝ}
    (hp₀ : p₀ ∈ K) (hb : b ∈ K) (hs : 0 < s)
    (hU : det2 (q - (p₀ + s • U)) U < 0)
    (hY : det2 (q - (p₀ + s • U)) (b - (p₀ + s • U)) < 0)
    (hval : -det2 (q - (p₀ + s • U)) U * ⟪b - (p₀ + s • U), b - q⟫ +
             det2 (q - (p₀ + s • U)) (b - (p₀ + s • U)) * ⟪U, p₀ - q⟫ < 0) :
    Four K (p₀ + s • U) q := by
  set p := p₀ + s • U
  refine ⟨p₀, hp₀, b, hb, ?_, ?_, ?_⟩
  · rw [turn_eq_det2_sub]
    have hp : p₀ - p = (-s) • U := by simp only [p]; module
    have hdet : det2 (q - p) (p₀ - p) = -s * det2 (q - p) U := by
      rw [hp]; simp only [det2, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hdet]
    nlinarith
  · rwa [turn_eq_det2_sub]
  · rw [inc_endpoint_a_eq]
    exact mul_neg_of_pos_of_neg hs hval

/-- Direct bridge from a C¹ curve `γ` with tangent `τ` in an axis-aligned Arb box
    `[ux_lo, ux_hi] × [uy_lo, uy_hi]` on `[0, S]` to `Four K (γ s) q` for all `s ∈ (0, S]`. -/
theorem endpoint_four_pull_b_of_C1 {K : Set P} {γ τ : ℝ → P} {q a : P}
    {S s ux_lo ux_hi uy_lo uy_hi : ℝ}
    (hγ0 : γ 0 ∈ K) (ha : a ∈ K)
    (hs : 0 < s) (hsS : s ≤ S)
    (hderiv : ∀ t ∈ Icc 0 S, HasDerivAt γ (τ t) t)
    (htx : ∀ t ∈ Icc 0 S, ux_lo ≤ τ t 0 ∧ τ t 0 ≤ ux_hi)
    (hty : ∀ t ∈ Icc 0 S, uy_lo ≤ τ t 1 ∧ τ t 1 ≤ uy_hi)
    (hcheck : ∀ U : P,
      ux_lo ≤ U 0 → U 0 ≤ ux_hi → uy_lo ≤ U 1 → U 1 ≤ uy_hi →
      0 < det2 (q - γ s) U ∧
      0 < det2 (q - γ s) (a - γ s) ∧
      -det2 (q - γ s) (a - γ s) * ⟪U, γ 0 - q⟫ +
        det2 (q - γ s) U * ⟪a - γ s, a - q⟫ < 0) :
    Four K (γ s) q := by
  set U : P := s⁻¹ • (γ s - γ 0)
  have hbox := avg_tangent_coord_box hs
    (fun t ht => hderiv t ⟨ht.1, ht.2.trans hsS⟩)
    (fun t ht => htx t ⟨ht.1, ht.2.trans hsS⟩)
    (fun t ht => hty t ⟨ht.1, ht.2.trans hsS⟩)
  have hrep : γ s = γ 0 + s • U := by
    simp only [U, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, add_sub_cancel]
  obtain ⟨h1, h2, h3⟩ := hcheck U hbox.1.1 hbox.1.2 hbox.2.1 hbox.2.2
  rw [hrep] at h1 h2 h3 ⊢
  exact endpoint_four_pull_b hγ0 ha hs h1 h2 h3

/-! ## 4. Ray-Base Factor-`r` `Four` Pull -/

theorem inc_ray_b_eq (p q₀ v a : P) (r : ℝ) :
    let q := q₀ + r • v
    inc p q a q₀ =
      r * (-det2 (q - p) (a - p) * ⟪q₀ - p, v⟫ +
            det2 (q₀ - p) v * ⟪a - p, a - q⟫) := by
  intro q
  rw [inc_eq_dot_det, turn_eq_det2_sub, turn_eq_det2_sub]
  have hdet : det2 (q - p) (q₀ - p) = -r * det2 (q₀ - p) v := by
    simp only [q, det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hdot : ⟪q₀ - p, q₀ - q⟫ = -r * ⟪q₀ - p, v⟫ := by
    have hqq : q₀ - q = (-r) • v := by simp only [q]; module
    rw [hqq, real_inner_smul_right]
  rw [hdet, hdot]
  ring

theorem inc_ray_a_eq (p q₀ v b : P) (r : ℝ) :
    let q := q₀ + r • v
    inc p q q₀ b =
      r * (-det2 (q₀ - p) v * ⟪b - p, b - q⟫ +
            det2 (q - p) (b - p) * ⟪q₀ - p, v⟫) := by
  intro q
  rw [inc_eq_dot_det, turn_eq_det2_sub, turn_eq_det2_sub]
  have hdet : det2 (q - p) (q₀ - p) = -r * det2 (q₀ - p) v := by
    simp only [q, det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hdot : ⟪q₀ - p, q₀ - q⟫ = -r * ⟪q₀ - p, v⟫ := by
    have hqq : q₀ - q = (-r) • v := by simp only [q]; module
    rw [hqq, real_inner_smul_right]
  rw [hdet, hdot]
  ring

theorem ray_four_pull_b {K : Set P} {p q₀ v a : P} {r : ℝ}
    (hq₀ : q₀ ∈ K) (ha : a ∈ K) (hr : 0 < r)
    (hv : 0 < det2 (q₀ - p) v)
    (hX : 0 < det2 (q₀ + r • v - p) (a - p))
    (hval : -det2 (q₀ + r • v - p) (a - p) * ⟪q₀ - p, v⟫ +
             det2 (q₀ - p) v * ⟪a - p, a - (q₀ + r • v)⟫ < 0) :
    Four K p (q₀ + r • v) := by
  set q := q₀ + r • v
  refine ⟨a, ha, q₀, hq₀, ?_, ?_, ?_⟩
  · rwa [turn_eq_det2_sub]
  · rw [turn_eq_det2_sub]
    have hdet : det2 (q - p) (q₀ - p) = -r * det2 (q₀ - p) v := by
      simp only [q, det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hdet]
    nlinarith
  · rw [inc_ray_b_eq]
    exact mul_neg_of_pos_of_neg hr hval

theorem ray_four_pull_a {K : Set P} {p q₀ v b : P} {r : ℝ}
    (hq₀ : q₀ ∈ K) (hb : b ∈ K) (hr : 0 < r)
    (hv : det2 (q₀ - p) v < 0)
    (hY : det2 (q₀ + r • v - p) (b - p) < 0)
    (hval : -det2 (q₀ - p) v * ⟪b - p, b - (q₀ + r • v)⟫ +
             det2 (q₀ + r • v - p) (b - p) * ⟪q₀ - p, v⟫ < 0) :
    Four K p (q₀ + r • v) := by
  set q := q₀ + r • v
  refine ⟨q₀, hq₀, b, hb, ?_, ?_, ?_⟩
  · rw [turn_eq_det2_sub]
    have hdet : det2 (q - p) (q₀ - p) = -r * det2 (q₀ - p) v := by
      simp only [q, det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hdet]
    nlinarith
  · rwa [turn_eq_det2_sub]
  · rw [inc_ray_a_eq]
    exact mul_neg_of_pos_of_neg hr hval

/-! ## 5. Same-Strip Swept Inscribed Circle + Ray-Tail `Bracket` Theorem -/

/-- Pure geometric theorem: if `O = p - R • n` (`R > 0`) is an inscribed tangent circle at `p`
    passing through `a ∈ K` (`a ≠ p`) with `q₀` strictly outside (`‖O - p‖² < ‖O - q₀‖²`),
    and the ray direction `v` points outward (`0 ≤ ⟪q₀ - O, v⟫`) while `q = q₀ + r • v`
    lies strictly on the inward half-plane (`⟪n, q - p⟫ < 0`), then `Bracket K p q` holds. -/
theorem circle_ray_bracket {K : Set P} {p a q₀ v n O : P} {R r : ℝ}
    (reg : NormalAt K p n) (ha : a ∈ K) (hne : p ≠ a)
    (hR : 0 < R) (hO : O = p - R • n)
    (ha_on : ‖O - a‖ ^ 2 = ‖O - p‖ ^ 2)
    (hq0_out : ‖O - p‖ ^ 2 < ‖O - q₀‖ ^ 2)
    (hr : 0 ≤ r) (hv_out : 0 ≤ ⟪q₀ - O, v⟫)
    (hneg : ⟪n, (q₀ + r • v) - p⟫ < 0) :
    Bracket K p (q₀ + r • v) := by
  set q := q₀ + r • v
  have hq_out : ‖O - p‖ ^ 2 < ‖O - q‖ ^ 2 := by
    have hdiff : O - q = (O - q₀) - r • v := by simp only [q]; module
    have hns := norm_sub_sq_real (O - q₀) (r • v)
    rw [real_inner_smul_right] at hns
    have hcomm : ⟪O - q₀, v⟫ = -⟪q₀ - O, v⟫ := by
      rw [show O - q₀ = -(q₀ - O) by module, inner_neg_left]
    rw [hcomm] at hns
    rw [hdiff, hns]
    nlinarith [sq_nonneg ‖r • v‖, mul_nonneg hr hv_out]
  have hidn (x : P) : ‖O - x‖ ^ 2 - ‖O - p‖ ^ 2 = ‖x - p‖ ^ 2 + 2 * R * ⟪n, x - p⟫ := by
    rw [hO, show p - R • n - x = -((x - p) + R • n) by module,
      show p - R • n - p = -(R • n) by module, norm_neg, norm_neg, norm_add_sq_real,
      real_inner_smul_right, real_inner_comm (x - p) n]
    ring
  have hQ : 0 < ‖q - p‖ ^ 2 + 2 * R * ⟪n, q - p⟫ := by linarith [hidn q]
  have hA : ‖a - p‖ ^ 2 + 2 * R * ⟪n, a - p⟫ = 0 := by linarith [hidn a]
  have hlow : ⟪n, a - p⟫ * ‖q - p‖ ^ 2 < ⟪n, q - p⟫ * ‖a - p‖ ^ 2 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2 * R by positivity)
    linarith only [mul_pos hQ (pow_pos (norm_sub_pos_iff.mpr hne.symm) 2),
      congrArg (fun z => z * ‖q - p‖ ^ 2) hA]
  exact ⟨n, reg, Or.inl hneg, Or.inr ⟨a, ha, hlow⟩⟩

/-- Direct bridge from `Lean06/Sweep.lean`'s `Sweep p q₀ n a` to `Bracket K p (q₀ + r • v)`.
    Covers the 4 same-strip opposite-gate ray corners (`#35, #53, #98, #113`) for all `r ≥ 0`! -/
theorem sweep_ray_bracket_of_sweep {K : Set P} {p a q₀ v n : P} {r : ℝ}
    (reg : NormalAt K p n) (ha : a ∈ K) (sw : Sweep p q₀ n a)
    (hr : 0 ≤ r)
    (hv_out : ∀ O R, 0 < R → O = p - R • n → ‖O - p‖ ^ 2 = R ^ 2 →
      ‖O - a‖ ^ 2 = R ^ 2 → ‖O - p‖ ^ 2 < ‖O - q₀‖ ^ 2 → 0 ≤ ⟪q₀ - O, v⟫)
    (hneg : ⟪n, (q₀ + r • v) - p⟫ < 0) :
    Bracket K p (q₀ + r • v) := by
  obtain ⟨d, O, rad, pos, start, hR, hO, hp, ha_on, hne, hj⟩ := sw
  have hg := growth (f := fun t => ‖O t - q₀‖ ^ 2 - (rad t) ^ 2) pos (by
    intro t ht
    obtain ⟨w, vel, z, hW, hV, hA, hB⟩ := hj t ht
    refine ⟨_, (hW.sub_const q₀).norm_sq.sub (hV.pow 2), ?_⟩
    intro lo _
    specialize hB lo
    simp only [inner_sub_right, real_inner_comm w, Nat.cast_ofNat,
      show 2 - 1 = 1 from rfl, pow_one] at hA hB ⊢
    linarith)
  have hq0_out : ‖O d - p‖ ^ 2 < ‖O d - q₀‖ ^ 2 := by linarith
  have hvo := hv_out (O d) (rad d) hR hO hp ha_on hq0_out
  exact circle_ray_bracket reg ha hne hR hO (ha_on.trans hp.symm) hq0_out hr hvo hneg

/-- Combines the closed gate endpoint `p = p₀` (`gate_ray_label`, NO `NormalAt` assumed at endpoint)
    with interior points `p ≠ p₀` (`circle_ray_bracket`) into a single closed-domain `Passed` theorem. -/
theorem strip_gate_ray_passed {K : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {p₀ q₀ p v : P} {σ r : ℝ}
    (hr : 0 ≤ r)
    (hq_h : h (q₀ + r • v) = h q₀ + r * σ)
    (hbase : |h q₀ - h p₀| = ‖q₀ - p₀‖)
    (hnz : 0 < ‖q₀ - p₀‖)
    (hray : (h q₀ - h p₀) * σ ≤ ⟪q₀ - p₀, v⟫)
    (hsmall : |r * σ| ≤ ‖q₀ - p₀‖)
    (hint : p ≠ p₀ → Bracket K p (q₀ + r • v)) :
    Passed K tag h p (q₀ + r • v) := by
  by_cases heq : p = p₀
  · subst heq
    left
    rw [hq_h]
    exact gate_ray_label hbase hnz hray hr hsmall
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hint heq)))))))

/-! ## 6. Turning-Circle Chord Corner Closure (`#37 b0×W0` and `#112 t1×B`) -/

/-- Closes an entire corner `(s, r) ∈ [0, S] × [0, R]` around a turning-circle chord `(p₀, q₀)`:
    - `s > 0, r ≥ 0`: `Four` via `endpoint_four_pull`;
    - `s = 0, r > 0`: `Four` via `ray_four_pull`;
    - `s = 0, r = 0`: isolated turning-circle endpoint pair `(p₀, q₀)` via `tag p₀ q₀` (`Fans.fan_pair`). -/
theorem turning_corner_passed {K : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {p : ℝ → P} {q₀ v : P} {s r : ℝ}
    (hs : 0 ≤ s) (hr : 0 ≤ r)
    (h_spos : 0 < s → Four K (p s) (q₀ + r • v))
    (h_rpos : 0 < r → Four K (p 0) (q₀ + r • v))
    (h_tag : tag (p 0) q₀) :
    Passed K tag h (p s) (q₀ + r • v) := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · rcases hr.eq_or_lt with rfl | hr_pos
    · simp only [zero_smul, add_zero]
      exact Or.inr (Or.inl h_tag)
    · exact Or.inr (Or.inr (Or.inl (h_rpos hr_pos)))
  · exact Or.inr (Or.inr (Or.inl (h_spos hs_pos)))

/-! ## 7. Exact `GeoRay.limitSet` Reduction & Gapless Closed-Interval Partition Coverage -/

/-- Exact reduction from `l < N` (e.g., first 46 discrete points `l = 0..45`)
    plus the closed radius interval `r ∈ [0, R.rad * R.ratio ^ N]` (including `r = 0`, i.e., `R.base`)
    to the ENTIRE closed limit set `R.limitSet = insert R.base (Set.range R.pt)`. -/
theorem geoRay_limitSet_of_finite_and_tail (R : GeoRay) (N : ℕ) (PropQ : P → Prop)
    (hfin : ∀ l : ℕ, l < N → PropQ (R.pt l))
    (htail : ∀ r ∈ Icc (0 : ℝ) (R.rad * R.ratio ^ N), PropQ (R.base + r • R.dir)) :
    ∀ q ∈ R.limitSet, PropQ q := by
  intro q hq
  rcases hq with rfl | ⟨l, rfl⟩
  · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (R.rad * R.ratio ^ N) :=
      ⟨le_rfl, mul_nonneg R.rad_nonneg (pow_nonneg R.ratio_nonneg N)⟩
    simpa using htail 0 h0
  · by_cases hlt : l < N
    · exact hfin l hlt
    · have hge : N ≤ l := Nat.le_of_not_lt hlt
      have hpow : R.ratio ^ l ≤ R.ratio ^ N :=
        pow_le_pow_of_le_one R.ratio_nonneg R.ratio_lt_one.le hge
      have hrmem : R.rad * R.ratio ^ l ∈ Icc (0 : ℝ) (R.rad * R.ratio ^ N) :=
        ⟨mul_nonneg R.rad_nonneg (pow_nonneg R.ratio_nonneg l),
         mul_le_mul_of_nonneg_left hpow R.rad_nonneg⟩
      exact htail (R.rad * R.ratio ^ l) hrmem

/-- Non-empty gapless chain of closed intervals covering `[lo, hi]`. -/
def GaplessChain : List (ℝ × ℝ) → ℝ → ℝ → Prop
  | [], _, _ => False
  | [(a, b)], lo, hi => a ≤ lo ∧ hi ≤ b
  | (a, b) :: s :: rest, lo, hi => a ≤ lo ∧ s.1 ≤ b ∧ GaplessChain (s :: rest) b hi

/-- If a finite list of closed intervals forms a `GaplessChain` covering `[lo, hi]`
    and property `Q` holds on every interval in the list, then `Q` holds on all of `Icc lo hi`. -/
theorem partition_cover_Icc {Q : ℝ → Prop} :
    ∀ (segs : List (ℝ × ℝ)) {lo hi : ℝ},
      GaplessChain segs lo hi →
      (∀ seg ∈ segs, ∀ t ∈ Icc seg.1 seg.2, Q t) →
      ∀ t ∈ Icc lo hi, Q t
  | [], _, _, hchain, _, _, _ => False.elim hchain
  | [(a, b)], lo, hi, ⟨halo, hhib⟩, hQ, t, ⟨hlot, hthi⟩ =>
      hQ (a, b) (List.mem_singleton.mpr rfl) t ⟨halo.trans hlot, hthi.trans hhib⟩
  | (a, b) :: s :: rest, lo, hi, ⟨halo, hs1b, hrest⟩, hQ, t, ⟨hlot, hthi⟩ => by
      rcases le_total t b with htb | hbt
      · exact hQ (a, b) (List.mem_cons_self ..) t ⟨halo.trans hlot, htb⟩
      · exact partition_cover_Icc (s :: rest) hrest
          (fun seg hseg => hQ seg (List.mem_cons_of_mem _ hseg)) t ⟨hbt, hthi⟩

/-- End-to-end reusable theorem combining `GeoRay` finite-prefix + tail reduction
    and gapless closed-interval curve partitions into `Verify.Passed` on `Icc lo hi × R.limitSet`. -/
theorem nonlocal_ray_pair_passed {K : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {γ : ℝ → P} {lo hi : ℝ} (R : GeoRay) (N : ℕ)
    (hfin : ∀ l : ℕ, l < N →
      ∃ segs : List (ℝ × ℝ), GaplessChain segs lo hi ∧
        ∀ seg ∈ segs, ∀ t ∈ Icc seg.1 seg.2, Passed K tag h (γ t) (R.pt l))
    (htail : ∃ segs : List (ℝ × ℝ), GaplessChain segs lo hi ∧
        ∀ seg ∈ segs, ∀ t ∈ Icc seg.1 seg.2,
          ∀ r ∈ Icc (0 : ℝ) (R.rad * R.ratio ^ N),
            Passed K tag h (γ t) (R.base + r • R.dir)) :
    ∀ t ∈ Icc lo hi, ∀ q ∈ R.limitSet, Passed K tag h (γ t) q := by
  intro t ht q hq
  refine geoRay_limitSet_of_finite_and_tail R N (fun z => Passed K tag h (γ t) z) ?_ ?_ q hq
  · intro l hl
    obtain ⟨segs, hchain, hok⟩ := hfin l hl
    exact partition_cover_Icc segs hchain hok t ht
  · intro r hr
    obtain ⟨segs, hchain, hok⟩ := htail
    exact partition_cover_Icc segs hchain (fun seg hseg u hu => hok seg hseg u hu r hr) t ht

#print axioms four_of_dot_det_form
#print axioms passed_of_dot_det_four
#print axioms gate_arc_ray_label
#print axioms gate_ray_label
#print axioms passed_of_gate_arc_ray
#print axioms endpoint_four_pull_b
#print axioms endpoint_four_pull_a
#print axioms endpoint_four_pull_b_of_C1
#print axioms ray_four_pull_b
#print axioms ray_four_pull_a
#print axioms circle_ray_bracket
#print axioms sweep_ray_bracket_of_sweep
#print axioms strip_gate_ray_passed
#print axioms turning_corner_passed
#print axioms geoRay_limitSet_of_finite_and_tail
#print axioms partition_cover_Icc
#print axioms nonlocal_ray_pair_passed
end
end DT
