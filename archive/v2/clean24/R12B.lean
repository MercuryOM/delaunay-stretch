import Verify
import Spoke
import Fans
import Wedge
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set Real Filter Topology
open scoped RealInnerProductSpace

namespace DT
namespace Lean12B
noncomputable section

/-!
# Lean12B: Reusable Kernel Theorems for Block `01` Non-Adjacent Arc Pairs (`B.csv`)

This module proves, strictly inside the Lean 4 kernel (NO `sorry`, NO `admit`,
NO custom axioms, NO `native_decide`), all analytic and geometric lemmas backing
the B-group (`01`, `NON_ADJ_ARC_PAIR`, 38 `pair_id`s) independent verification:

1. **Exact Gate Triangle-Inequality & One-Sided Derivative Theorems**
   (`curve_chord_le_arclen`, `gate_triangle_label_safe`, `gate_edge_from_q0_label_safe`,
    `gate_edge_from_p0_label_safe`, `gate_onesided_deriv_nonneg`):
   Closes `375 (b2 × a1_L1)`, `390 (a2_L0 × t2)`, and the 1D gate edges of `347` and `392`
   analytically across their entire closed domains including gate-equality corners.

2. **Exact Endpoint-Factored `Four` & Coordinate-Box Average-Tangent Theorems**
   (`factored_four_from_q_endpoint`, `factored_four_from_q_endpoint_swap`,
    `chord_avg_tangent_box`):
   Factors out `s > 0` at a curve endpoint `a = q(0)` so a single fixed witness pair `(a, b)`
   closes the entire corner `[u0, u1] × (0, v1]` (`392: a2_L0 × b3` and `378: b2 × b3`).

3. **Infinite Ray-Tail Corner `Four` Theorem via `DT.pick_guard`**
   (`corner_ray_four_far_target`):
   Closes the entire corner `[1 - du, 1) × [v0, v1]` approaching a ray base `o` against a
   far target `q` (`347: t1 × a1_L1` and `348: t1 × t2`) using `(o, ray_pt i)` for `i → ∞`.

4. **Verified Switching-Circle Spoke Crossing Bridge**
   (`spoke_barrier_of_crosses`):
   Connects `DT.Spokes` + `DT.Crosses` directly to `DT.Barrier` (`334: b1 × t2`).

5. **Same-Strip 1D Boundary Edge `Rail` Bridge**
   (`rail_passed_of_sweep_neg_dot`, `rail_passed_of_sweep_neg_dot_swap`):
   Connects `NormalAt` + `⟪n, q - p⟫ < 0` + `Sweep` directly to `DT.Passed`
   (the 1D same-strip boundary edges of `348` and `378`).
-/

/-! ## Section 1: 2D Determinant & Algebraic Identities -/

/-- 2D determinant `det2 u v = u₀ v₁ - u₁ v₀`. -/
def det2 (u v : P) : ℝ := u 0 * v 1 - u 1 * v 0

theorem turn_eq_det2 (p q z : P) : turn p q z = det2 (q - p) (z - p) := by
  simp [turn, det2, PiLp.sub_apply]

theorem det2_smul_left (c : ℝ) (u v : P) : det2 (c • u) v = c * det2 u v := by
  simp [det2]; ring

theorem det2_smul_right (c : ℝ) (u v : P) : det2 u (c • v) = c * det2 u v := by
  simp [det2]; ring

theorem det2_add_left (u₁ u₂ v : P) : det2 (u₁ + u₂) v = det2 u₁ v + det2 u₂ v := by
  simp [det2]; ring

theorem det2_sub_left (u₁ u₂ v : P) : det2 (u₁ - u₂) v = det2 u₁ v - det2 u₂ v := by
  simp [det2]; ring

theorem det2_add_right (u v₁ v₂ : P) : det2 u (v₁ + v₂) = det2 u v₁ + det2 u v₂ := by
  simp [det2]; ring

theorem det2_sub_right (u v₁ v₂ : P) : det2 u (v₁ - v₂) = det2 u v₁ - det2 u v₂ := by
  simp [det2]; ring

theorem det2_self (u : P) : det2 u u = 0 := by
  simp [det2]; ring

theorem det2_antisymm (u v : P) : det2 u v = -det2 v u := by
  simp [det2]; ring

theorem inc_swap_witness (p q a b : P) : inc p q b a = -inc p q a b := by
  simp only [inc, turn]
  ring

/-! ## Section 2: Unit-Speed Chord Bound, Gate Triangle Inequality & One-Sided Derivative -/

/-- Along any `C¹` curve `γ : ℝ → P` parameterized with speed `v t ≥ 0` and unit tangent
    `‖τ t‖ ≤ 1`, where the label satisfies `HasDerivAt h (v t) t`, the Euclidean chord
    length never exceeds the label increment: `dist (γ a) (γ b) ≤ h b - h a`. -/
theorem curve_chord_le_arclen
    {γ τ : ℝ → P} {h v : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hγ : ∀ t ∈ Icc a b, HasDerivAt γ (v t • τ t) t)
    (hh : ∀ t ∈ Icc a b, HasDerivAt h (v t) t)
    (hv : ∀ t ∈ Icc a b, 0 ≤ v t)
    (hτ : ∀ t ∈ Icc a b, ‖τ t‖ ≤ 1) :
    dist (γ a) (γ b) ≤ h b - h a := by
  by_cases hzero : γ b = γ a
  · rw [hzero, dist_self]
    have hcont : ContinuousOn h (Icc a b) :=
      fun t ht => (hh t ht).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ h (interior (Icc a b)) := by
      rw [interior_Icc]
      exact fun t ht => (hh t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    have hmono : MonotoneOn h (Icc a b) :=
      monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont hdiff (by
        rw [interior_Icc]
        intro t ht
        rw [(hh t (Ioo_subset_Icc_self ht)).deriv]
        exact hv t (Ioo_subset_Icc_self ht))
    exact sub_nonneg.mpr (hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab)
  · set w : P := ‖γ b - γ a‖⁻¹ • (γ b - γ a)
    have hpos : 0 < ‖γ b - γ a‖ := norm_sub_pos_iff.mpr hzero
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    let φ : ℝ → ℝ := fun t => h t - ⟪γ t - γ a, w⟫
    have hφ_deriv : ∀ t ∈ Icc a b, HasDerivAt φ (v t - ⟪v t • τ t, w⟫) t := by
      intro t ht
      have h1 : HasDerivAt (fun x => γ x - γ a) (v t • τ t) t := (hγ t ht).sub_const (γ a)
      have h2 : HasDerivAt (fun x => ⟪γ x - γ a, w⟫) (⟪v t • τ t, w⟫) t := by
        simpa using h1.inner ℝ (hasDerivAt_const t w)
      exact (hh t ht).sub h2
    have hφ_cont : ContinuousOn φ (Icc a b) :=
      fun t ht => (hφ_deriv t ht).continuousAt.continuousWithinAt
    have hφ_diff : DifferentiableOn ℝ φ (interior (Icc a b)) := by
      rw [interior_Icc]
      exact fun t ht => (hφ_deriv t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    have hφ_mono : MonotoneOn φ (Icc a b) :=
      monotoneOn_of_deriv_nonneg (convex_Icc a b) hφ_cont hφ_diff (by
        rw [interior_Icc]
        intro t ht
        have ht' := Ioo_subset_Icc_self ht
        rw [(hφ_deriv t ht').deriv, real_inner_smul_left]
        have hcs : ⟪τ t, w⟫ ≤ 1 := by
          calc ⟪τ t, w⟫ ≤ ‖τ t‖ * ‖w‖ := real_inner_le_norm _ _
            _ ≤ 1 * 1 := mul_le_mul (hτ t ht') hw_norm.le (norm_nonneg w) (by norm_num)
            _ = 1 := one_mul 1
        nlinarith [hv t ht'])
    have hle := hφ_mono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
    have hwa : ⟪γ a - γ a, w⟫ = 0 := by simp
    have hwb : ⟪γ b - γ a, w⟫ = ‖γ b - γ a‖ := by
      dsimp [w]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hpos.ne', one_mul]
    dsimp [φ] at hle
    rw [hwa, hwb, sub_zero] at hle
    rw [dist_comm, dist_eq_norm]
    linarith

/-- **Core Gate Triangle-Inequality Theorem**:
    At a gate `(p₀, q₀)` satisfying `h q₀ - h p₀ = dist p₀ q₀`, any pair `(p, q)` moving
    forward from `p₀` (`dist p₀ p ≤ h p - h p₀`) and backward from `q₀`
    (`dist q q₀ ≤ h q₀ - h q`) with `h p ≤ h q` automatically satisfies
    `|h q - h p| ≤ dist p q` — with NO subdivision and NO numerical tolerance!
    Directly closes `375 (b2 × a1_L1)` and `390 (a2_L0 × t2)` on their entire closed domains. -/
theorem gate_triangle_label_safe {h : P → ℝ} {p₀ q₀ p q : P}
    (hgate : h q₀ - h p₀ = dist p₀ q₀)
    (hp : dist p₀ p ≤ h p - h p₀)
    (hq : dist q q₀ ≤ h q₀ - h q)
    (hord : h p ≤ h q) :
    |h q - h p| ≤ dist p q := by
  rw [abs_of_nonneg (sub_nonneg.mpr hord)]
  have htri1 : dist p₀ q₀ ≤ dist p₀ p + dist p q₀ := dist_triangle p₀ p q₀
  have htri2 : dist p q₀ ≤ dist p q + dist q q₀ := dist_triangle p q q₀
  linarith

/-- Corollary for `DT.Passed`: the gate triangle inequality immediately discharges `Passed`. -/
theorem gate_triangle_passed {K : Set P} {tag : P → P → Prop} {h : P → ℝ} {p₀ q₀ p q : P}
    (hgate : h q₀ - h p₀ = dist p₀ q₀)
    (hp : dist p₀ p ≤ h p - h p₀)
    (hq : dist q q₀ ≤ h q₀ - h q)
    (hord : h p ≤ h q) :
    Passed K tag h p q :=
  Or.inl (gate_triangle_label_safe hgate hp hq hord)

/-- 1D Gate-Edge Corollary (fixed `p = p₀`, varying `q` moving backward from `q₀`):
    closes edge `u = 1` of `347 (t1 × a1_L1)`. -/
theorem gate_edge_from_q0_label_safe {h : P → ℝ} {p₀ q₀ q : P}
    (hgate : h q₀ - h p₀ = dist p₀ q₀)
    (hq : dist q q₀ ≤ h q₀ - h q)
    (hord : h p₀ ≤ h q) :
    |h q - h p₀| ≤ dist p₀ q :=
  gate_triangle_label_safe hgate (by simp) hq hord

/-- 1D Gate-Edge Corollary (fixed `q = q₀`, varying `p` moving forward from `p₀`):
    closes edge `v = 0` of `392 (a2_L0 × b3)`. -/
theorem gate_edge_from_p0_label_safe {h : P → ℝ} {p₀ q₀ p : P}
    (hgate : h q₀ - h p₀ = dist p₀ q₀)
    (hp : dist p₀ p ≤ h p - h p₀)
    (hord : h p ≤ h q₀) :
    |h q₀ - h p| ≤ dist p q₀ :=
  gate_triangle_label_safe hgate hp (by simp) hord

/-- **One-Sided Derivative Certificate at a Gate-Equality Point**:
    For any unit-speed curve `γ` (`HasDerivAt γ (v • τ)`, `‖τ‖ ≤ 1`, `v ≥ 0`, `HasDerivAt h v`)
    and fixed target `q ≠ γ t`, the gap `dist (γ t) q - (h q - h (γ t))` has nonnegative
    derivative `v t * (1 - ⟪(q - γ t) / ‖q - γ t‖, τ t⟫) ≥ 0` (strictly positive whenever
    `v t > 0` and `⟪q - γ t, τ t⟫ < ‖q - γ t‖`). -/
theorem gate_onesided_deriv_nonneg
    {γ τ : ℝ → P} {h v : ℝ → ℝ} {q : P} {hq t : ℝ}
    (hne : γ t ≠ q) (hv : 0 ≤ v t) (hτ : ‖τ t‖ ≤ 1)
    (hγ : HasDerivAt γ (v t • τ t) t)
    (hh : HasDerivAt h (v t) t) :
    ∃ d : ℝ, 0 ≤ d ∧
      HasDerivAt (fun x => dist (γ x) q - (hq - h x)) d t := by
  have hsub_ne : γ t - q ≠ 0 := sub_ne_zero.mpr hne
  have hnorm_pos : 0 < ‖γ t - q‖ := norm_pos_iff.mpr hsub_ne
  have hdiff_sub : HasDerivAt (fun x => γ x - q) (v t • τ t) t := hγ.sub_const q
  have hnorm_sq : HasDerivAt (fun x => ‖γ x - q‖ ^ 2) (2 * ⟪γ t - q, v t • τ t⟫) t := by
    simpa [real_inner_comm] using hdiff_sub.norm_sq
  have hsqrt : HasDerivAt (fun x => Real.sqrt (‖γ x - q‖ ^ 2))
      ((2 * ⟪γ t - q, v t • τ t⟫) / (2 * Real.sqrt (‖γ t - q‖ ^ 2))) t :=
    hnorm_sq.sqrt (pow_pos hnorm_pos 2).ne'
  have hdist_eq : (fun x => dist (γ x) q) = fun x => Real.sqrt (‖γ x - q‖ ^ 2) := by
    funext x
    rw [dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
  rw [Real.sqrt_sq hnorm_pos.le] at hsqrt
  have hdist_deriv : HasDerivAt (fun x => dist (γ x) q) (⟪γ t - q, v t • τ t⟫ / ‖γ t - q‖) t := by
    rw [hdist_eq]
    convert hsqrt using 1
    field_simp [hnorm_pos.ne']
  have hlab_deriv : HasDerivAt (fun x => hq - h x) (-v t) t :=
    (hasDerivAt_const t hq).sub hh |>.congr_deriv (by ring)
  have hgap := hdist_deriv.sub hlab_deriv
  refine ⟨⟪γ t - q, v t • τ t⟫ / ‖γ t - q‖ - (-v t), ?_, hgap⟩
  rw [sub_neg_eq_add, real_inner_smul_right]
  have hcs : -‖γ t - q‖ ≤ ⟪γ t - q, τ t⟫ := by
    have h1 := real_inner_le_norm (-(γ t - q)) (τ t)
    rw [inner_neg_left, norm_neg] at h1
    have h2 : ‖γ t - q‖ * ‖τ t‖ ≤ ‖γ t - q‖ * 1 :=
      mul_le_mul_of_nonneg_left hτ hnorm_pos.le
    linarith
  have hdiv : -1 ≤ ⟪γ t - q, τ t⟫ / ‖γ t - q‖ := by
    rw [le_div_iff₀ hnorm_pos]
    linarith
  have hterm : v t * ⟪γ t - q, τ t⟫ / ‖γ t - q‖ + v t =
      v t * (1 + ⟪γ t - q, τ t⟫ / ‖γ t - q‖) := by ring
  rw [hterm]
  exact mul_nonneg hv (by linarith)

/-! ## Section 3: Endpoint-Factored `Four` & Coordinate-Box Average-Tangent Bridge -/

/-- Exact algebraic factoring of `turn p q a` and `inc p q a b` when `q = a + s • u` (`s > 0`):
    dividing out `s > 0` eliminates the `q → a` degeneracy completely. -/
theorem factored_four_identities (p a b u : P) (s : ℝ) :
    let q := a + s • u
    turn p q a = s * det2 u (a - p) ∧
    ⟪a - p, a - q⟫ = s * (-⟪a - p, u⟫) ∧
    inc p q a b = s * (det2 u (a - p) * ⟪b - p, b - q⟫ + turn p q b * ⟪a - p, u⟫) := by
  intro q
  have h1 : turn p q a = s * det2 u (a - p) := by
    dsimp [q]
    simp only [turn, det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have h2 : ⟪a - p, a - q⟫ = s * (-⟪a - p, u⟫) := by
    have haq : a - q = -(s • u) := by dsimp [q]; abel
    rw [haq, inner_neg_right, real_inner_smul_right]
    ring
  have h3 : inc p q a b = s * (det2 u (a - p) * ⟪b - p, b - q⟫ + turn p q b * ⟪a - p, u⟫) := by
    rw [dot_inc, h1, h2]
    ring
  exact ⟨h1, h2, h3⟩

/-- **Factored Endpoint `Four` Theorem (direct orientation)**:
    If `q = a + s • u` with `s > 0`, `a ∈ K`, `b ∈ K`, and the `s`-factored signs hold:
    `det2 u (a - p) > 0`, `turn p q b < 0`, and
    `det2 u (a - p) * ⟪b - p, b - q⟫ + turn p q b * ⟪a - p, u⟫ < 0`,
    then `Four K p q` holds. Directly closes the corners of `392 (a2_L0 × b3)` and `378 (b2 × b3)`. -/
theorem factored_four_from_q_endpoint {K : Set P} {p a b u : P} {s : ℝ}
    (ha : a ∈ K) (hb : b ∈ K) (hs : 0 < s)
    (hX : 0 < det2 u (a - p))
    (hY : turn p (a + s • u) b < 0)
    (hinc : det2 u (a - p) * ⟪b - p, b - (a + s • u)⟫ +
            turn p (a + s • u) b * ⟪a - p, u⟫ < 0) :
    Four K p (a + s • u) := by
  obtain ⟨ht, _, hi⟩ := factored_four_identities p a b u s
  refine ⟨a, ha, b, hb, ?_, hY, ?_⟩
  · rw [ht]; exact mul_pos hs hX
  · rw [hi]; exact mul_neg_of_pos_of_neg hs hinc

/-- **Factored Endpoint `Four` Theorem (swapped witness orientation `(b, a)`)**. -/
theorem factored_four_from_q_endpoint_swap {K : Set P} {p a b u : P} {s : ℝ}
    (ha : a ∈ K) (hb : b ∈ K) (hs : 0 < s)
    (hX : det2 u (a - p) < 0)
    (hY : 0 < turn p (a + s • u) b)
    (hinc : 0 < det2 u (a - p) * ⟪b - p, b - (a + s • u)⟫ +
                turn p (a + s • u) b * ⟪a - p, u⟫) :
    Four K p (a + s • u) := by
  obtain ⟨ht, _, hi⟩ := factored_four_identities p a b u s
  refine ⟨b, hb, a, ha, hY, ?_, ?_⟩
  · rw [ht]; exact mul_neg_of_pos_of_neg hs hX
  · rw [inc_swap_witness, hi]
    linarith [mul_pos hs hinc]

/-- **Coordinate-Box Average-Tangent Representation Theorem**:
    Bridges Arb coordinate-box enclosures of `τ` directly to `q = γ a + (h b - h a) • u`!
    If `γ` has derivative `v t • τ t` and `h` has derivative `v t ≥ 0` on `[a, b]` with
    `0 < h b - h a`, and `τ t 0 ∈ [xlo, xhi]`, `τ t 1 ∈ [ylo, yhi]` throughout `[a, b]`,
    then there exists `u : P` with `γ b = γ a + (h b - h a) • u` and
    `u 0 ∈ [xlo, xhi]`, `u 1 ∈ [ylo, yhi]`. -/
theorem chord_avg_tangent_box
    {γ τ : ℝ → P} {h v : ℝ → ℝ} {a b xlo xhi ylo yhi : ℝ}
    (hab : a ≤ b) (hs : 0 < h b - h a)
    (hγ : ∀ t ∈ Icc a b, HasDerivAt γ (v t • τ t) t)
    (hh : ∀ t ∈ Icc a b, HasDerivAt h (v t) t)
    (hv : ∀ t ∈ Icc a b, 0 ≤ v t)
    (hx : ∀ t ∈ Icc a b, xlo ≤ τ t 0 ∧ τ t 0 ≤ xhi)
    (hy : ∀ t ∈ Icc a b, ylo ≤ τ t 1 ∧ τ t 1 ≤ yhi) :
    ∃ u : P, γ b = γ a + (h b - h a) • u ∧
      xlo ≤ u 0 ∧ u 0 ≤ xhi ∧ ylo ≤ u 1 ∧ u 1 ≤ yhi := by
  set s := h b - h a
  set u : P := s⁻¹ • (γ b - γ a)
  have hrep : γ b = γ a + s • u := by
    dsimp [u]
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    abel
  have hcoord : ∀ (i : Fin 2) (lo hi : ℝ),
      (∀ t ∈ Icc a b, lo ≤ τ t i ∧ τ t i ≤ hi) → lo ≤ u i ∧ u i ≤ hi := by
    intro i lo hi hbd
    have hγi : ∀ t ∈ Icc a b, HasDerivAt (fun t => γ t i) (v t * τ t i) t := by
      intro t ht
      let ei : P := WithLp.toLp 2 (fun j : Fin 2 => if j = i then (1 : ℝ) else 0)
      have hdot : ∀ x : P, ⟪x, ei⟫ = x i := by
        intro x
        rw [dot2]
        fin_cases i <;> simp [ei]
      have h1 : HasDerivAt (fun x => ⟪γ x, ei⟫) ⟪v t • τ t, ei⟫ t := by
        simpa using (hγ t ht).inner ℝ (hasDerivAt_const t ei)
      have hfun : (fun x => ⟪γ x, ei⟫) = fun x => γ x i := funext fun x => hdot (γ x)
      rw [hfun, hdot] at h1
      simpa [PiLp.smul_apply, smul_eq_mul] using h1
    have hlo : lo * (h b - h a) ≤ γ b i - γ a i := by
      let f : ℝ → ℝ := fun t => γ t i - lo * h t
      have hf : ∀ t ∈ Icc a b, HasDerivAt f (v t * τ t i - lo * v t) t :=
        fun t ht => (hγi t ht).sub ((hh t ht).const_mul lo)
      have hmono : MonotoneOn f (Icc a b) :=
        monotoneOn_of_deriv_nonneg (convex_Icc a b)
          (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
          (by rw [interior_Icc]
              exact fun t ht => (hf t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
          (by rw [interior_Icc]
              intro t ht
              have ht' := Ioo_subset_Icc_self ht
              rw [(hf t ht').deriv]
              nlinarith [hv t ht', (hbd t ht').1])
      have := hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
      dsimp [f] at this
      linarith
    have hhi : γ b i - γ a i ≤ hi * (h b - h a) := by
      let f : ℝ → ℝ := fun t => hi * h t - γ t i
      have hf : ∀ t ∈ Icc a b, HasDerivAt f (hi * v t - v t * τ t i) t :=
        fun t ht => ((hh t ht).const_mul hi).sub (hγi t ht)
      have hmono : MonotoneOn f (Icc a b) :=
        monotoneOn_of_deriv_nonneg (convex_Icc a b)
          (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
          (by rw [interior_Icc]
              exact fun t ht => (hf t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
          (by rw [interior_Icc]
              intro t ht
              have ht' := Ioo_subset_Icc_self ht
              rw [(hf t ht').deriv]
              nlinarith [hv t ht', (hbd t ht').2])
      have := hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
      dsimp [f] at this
      linarith
    have hui : u i = s⁻¹ * (γ b i - γ a i) := by
      simp [u]
    rw [hui]
    constructor
    · have := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hs.le)
      have hcancel : s⁻¹ * (lo * s) = lo := by field_simp [hs.ne']
      linarith
    · have := mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hs.le)
      have hcancel : s⁻¹ * (hi * s) = hi := by field_simp [hs.ne']
      linarith
  obtain ⟨hx0, hx1⟩ := hcoord 0 xlo xhi hx
  obtain ⟨hy0, hy1⟩ := hcoord 1 ylo yhi hy
  exact ⟨u, hrep, hx0, hx1, hy0, hy1⟩

/-! ## Section 4: Infinite Ray-Tail Corner `Four` Theorem (via `DT.pick_guard`) -/

/-- Exact scaled algebraic identities for a point `p = o + s • u` approaching ray base `o`,
    a far target `q = o + L • e`, and a ray guard `b = o + (ρ * s) • v`, with `ε = s / L`. -/
theorem corner_ray_scaled_identities (o u e v : P) {s L ρ : ℝ}
    (hL : L ≠ 0) :
    let p := o + s • u
    let q := o + L • e
    let b := o + (ρ * s) • v
    let ε := s / L
    let t_o := -det2 e u
    let t_b := ρ * det2 e v - det2 e u - ε * ρ * det2 u v
    let d_o := ⟪u, e⟫
    let d_b := ⟪u - ρ • v, e⟫ + ε * ⟪ρ • v - u, ρ • v⟫
    turn p q o = (s * L) * t_o ∧
    turn p q b = (s * L) * t_b ∧
    ⟪o - p, o - q⟫ = (s * L) * d_o ∧
    ⟪b - p, b - q⟫ = (s * L) * d_b ∧
    inc p q o b = (s * L) ^ 2 * (t_o * d_b - t_b * d_o) := by
  intro p q b ε t_o t_b d_o d_b
  have hto : turn p q o = (s * L) * t_o := by
    dsimp [p, q, t_o]
    simp only [turn, det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have htb : turn p q b = (s * L) * t_b := by
    dsimp [p, q, b, ε, t_b]
    simp only [turn, det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hL]
    ring
  have hdo : ⟪o - p, o - q⟫ = (s * L) * d_o := by
    dsimp [p, q, d_o]
    simp only [dot2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hdb : ⟪b - p, b - q⟫ = (s * L) * d_b := by
    dsimp [p, q, b, ε, d_b]
    simp only [dot2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hL]
    ring
  have hinc : inc p q o b = (s * L) ^ 2 * (t_o * d_b - t_b * d_o) := by
    rw [dot_inc, hto, htb, hdo, hdb]
    ring
  exact ⟨hto, htb, hdo, hdb, hinc⟩

/-- **Infinite Ray-Tail Corner `Four` Theorem (Far Target)**:
    Given ray base `o ∈ K` and geometric ray `∀ i : ℕ, o + (w_ray * (1/1.18)^i) • v ∈ K`,
    for ANY `p = o + s • u` (`0 < s`, `0.55 * s ≤ w_ray`) and `q = o + L • e` (`0 < L`),
    if the three scaled inequalities hold for all `ρ ∈ [0.55, 0.65]` (at `ε = s / L`),
    then `DT.pick_guard` selects `i : ℕ` giving `Four K p q` using `(o, ray_pt i)`.
    Directly closes the entire `[1 - du, 1) × [v0, v1]` corners of `347 (t1 × a1_L1)` and
    `348 (t1 × t2)` with ZERO truncation of the infinite ray tail! -/
theorem corner_ray_four_far_target {K : Set P} {o u e v : P} {s L w_ray : ℝ}
    (ho : o ∈ K)
    (hray : ∀ i : ℕ, o + (w_ray * (1 / 1.18 : ℝ) ^ i) • v ∈ K)
    (hs : 0 < s) (hL : 0 < L)
    (hfirst : 0.55 * s ≤ w_ray)
    (hcond : ∀ ρ ∈ Icc (0.55 : ℝ) 0.65,
      let ε := s / L
      let t_o := -det2 e u
      let t_b := ρ * det2 e v - det2 e u - ε * ρ * det2 u v
      let d_o := ⟪u, e⟫
      let d_b := ⟪u - ρ • v, e⟫ + ε * ⟪ρ • v - u, ρ • v⟫
      0 < t_o ∧ t_b < 0 ∧ t_o * d_b - t_b * d_o < 0) :
    Four K (o + s • u) (o + L • e) := by
  obtain ⟨i, hlo, hhi⟩ := pick_guard hs hfirst
  set r := w_ray * (1 / 1.18 : ℝ) ^ i
  set ρ := r / s
  have hρ_mem : ρ ∈ Icc (0.55 : ℝ) 0.65 := by
    constructor
    · rw [le_div_iff₀ hs]; linarith
    · rw [div_le_iff₀ hs]; linarith
  have hr_eq : r = ρ * s := by
    dsimp [ρ]
    field_simp [hs.ne']
  obtain ⟨hto_pos, htb_neg, hinc_neg⟩ := hcond ρ hρ_mem
  obtain ⟨hto, htb, _, _, hinc⟩ := corner_ray_scaled_identities o u e v (ρ := ρ) hL.ne'
  have hb_mem : o + (ρ * s) • v ∈ K := by
    rw [← hr_eq]
    exact hray i
  have hsL : 0 < s * L := mul_pos hs hL
  refine ⟨o, ho, o + (ρ * s) • v, hb_mem, ?_, ?_, ?_⟩
  · rw [hto]; exact mul_pos hsL hto_pos
  · rw [htb]; exact mul_neg_of_pos_of_neg hsL htb_neg
  · rw [hinc]; exact mul_neg_of_pos_of_neg (pow_pos hsL 2) hinc_neg

/-! ## Section 5: Verified Switching-Circle Spoke Crossing & Same-Strip Edge Bridges -/

/-- If `T` has verified `Spokes T F l r apex` on a switching circle `F` and a single spoke
    `(F.atAngle apex, F.atAngle t)` (`t ∈ Ioo l r`) properly crosses `(p, q)`, then
    `Barrier T p q` holds. Directly backs `334 (b1 × t2)` on `[0, 1] × [0, 1]`. -/
theorem spoke_barrier_of_crosses {T : ℕ → Mesh} {F : CircleChart} {l r apex t : ℝ} {p q : P}
    (hsp : Spokes T F l r apex) (ht : t ∈ Ioo l r)
    (hcut : Crosses p q (F.atAngle apex) (F.atAngle t)) :
    Barrier T p q := by
  let S_edge : P → P → Prop := fun a b => a = F.atAngle apex ∧ b = F.atAngle t
  have hmesh : ∀ a b, S_edge a b → ∃ w : ℕ → P,
      Tendsto w atTop (𝓝 b) ∧ ∀ᶠ n in atTop, (T n).edge a (w n) := by
    rintro a b ⟨rfl, rfl⟩
    exact hsp t ht
  exact block_barrier hmesh ⟨F.atAngle apex, F.atAngle t, ⟨rfl, rfl⟩, hcut⟩

/-- Same-strip opposite-rail 1D boundary edge discharge (`Rail K p q → Passed K tag h p q`)
    when the outward normal satisfies `⟪n, q - p⟫ < 0` and `Sweep` holds (`378` edge `v=0`). -/
theorem rail_passed_of_sweep_neg_dot {K : Set P} {tag : P → P → Prop} {h : P → ℝ} {p q n : P}
    (hnorm : NormalAt K p n) (hneg : ⟪n, q - p⟫ < 0)
    (hsweep : ∃ a ∈ K, Sweep p q n a) :
    Passed K tag h p q :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, hnorm, hsweep, Or.inl hneg⟩))))

/-- Swapped same-strip opposite-rail 1D boundary edge discharge (`Rail K q p → Passed K tag h p q`)
    (`348` edge `u=1`). -/
theorem rail_passed_of_sweep_neg_dot_swap {K : Set P} {tag : P → P → Prop} {h : P → ℝ} {p q n : P}
    (hnorm : NormalAt K q n) (hneg : ⟪n, p - q⟫ < 0)
    (hsweep : ∃ a ∈ K, Sweep q p n a) :
    Passed K tag h p q :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, hnorm, hsweep, Or.inl hneg⟩)))))

/-- Master certificate-dispatch bridge into `DT.Passed K tag h p q` for all B-group mechanisms. -/
theorem passed_of_b_group_cert {K : Set P} {tag : P → P → Prop} {h : P → ℝ} {p q : P}
    (hcert :
      |h q - h p| ≤ dist p q ∨
      Four K p q ∨
      Four K q p ∨
      tag p q ∨
      Rail K p q ∨
      Rail K q p) :
    Passed K tag h p q := by
  rcases hcert with h1 | h2 | h3 | h4 | h5 | h6
  · exact Or.inl h1
  · exact Or.inr (Or.inr (Or.inl h2))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
  · exact Or.inr (Or.inl h4)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))

/-! ## Section 6: Axiom Audit (`#print axioms`) -/

#print axioms turn_eq_det2
#print axioms inc_swap_witness
#print axioms curve_chord_le_arclen
#print axioms gate_triangle_label_safe
#print axioms gate_triangle_passed
#print axioms gate_edge_from_q0_label_safe
#print axioms gate_edge_from_p0_label_safe
#print axioms gate_onesided_deriv_nonneg
#print axioms factored_four_identities
#print axioms factored_four_from_q_endpoint
#print axioms factored_four_from_q_endpoint_swap
#print axioms chord_avg_tangent_box
#print axioms corner_ray_scaled_identities
#print axioms corner_ray_four_far_target
#print axioms spoke_barrier_of_crosses
#print axioms rail_passed_of_sweep_neg_dot
#print axioms rail_passed_of_sweep_neg_dot_swap
#print axioms passed_of_b_group_cert

end
end Lean12B
end DT
