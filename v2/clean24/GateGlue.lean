import GateIdentity
import Fans
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

open Set Real Filter Topology
open scoped RealInnerProductSpace

namespace DT
noncomputable section

/-!
# Lean9A: Switching-Gate Identities and First Similarity Copy Gluing

Eliminates the remaining switching-gate hypotheses listed in `GateIdentity.lean`
and `R7_SUMMARY.md` Item 4 by expanding directly from the actual trigonometric,
ODE, and scaling definitions in `Delaunay.tex` (§6) and `chart.py`:

1. Planar trigonometric vectors `unitVec`, `normalVec` and reflection `flip 1 (-1)`.
2. Strip tracks `stripTop`, `stripBot` and labels `labelTop`, `labelBot`.
3. Central initial gate `(Z, C)` at `g = -X` from `cos X = X`.
4. Strip-wide gate identity along `[-X, G]` from the actual strip ODE
   `r' = -r (1 + ξ') / ξ` (and the `r = exp ∘ logr` form from `chart.py`),
   `u' = r(1/c - 1)`, `v' = r(1/c + 1)`, linked to `DT.gate_identity_along_strip`.
5. Switching circle `(O_star, r_star)`, entry gate `(T, B)`, exit gate `(T, W)`,
   and exit gate identity `h_W - h_T = 2 r_star sin α = dist W T` from
   `H = -G - D + α` and `α + sin α = D - sin D`.
6. First similarity copy gluing `S(p_b(H)) = T` and `S(p_t(H)) = W` (as an
   actual `DT.Similar`), compatible label shift `V(h_b(H)) = h_T` and
   `V(h_t(H)) = h_W`, fixed points `(E, P_star)` matching `chart.py`, and
   iterated gate identities for all `m : ℕ`.
7. Existence (and uniqueness) of `X ∈ (0, 1)` with `cos X = X`, and of
   `α ∈ (0, D)` with `α + sin α = D - sin D` for `D ∈ (0, π)`.
-/

/-! ## Section 1: Planar vectors, trigonometry, and conjugation `flip 1 (-1)` -/

/-- Planar point `(x, y)` in `P = EuclideanSpace ℝ (Fin 2)`. -/
def vec2 (x y : ℝ) : P :=
  WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then x else y)

@[simp] theorem vec2_apply_zero (x y : ℝ) : vec2 x y 0 = x := rfl
@[simp] theorem vec2_apply_one (x y : ℝ) : vec2 x y 1 = y := rfl

/-- Unit radial vector `e(θ) = (cos θ, sin θ)`. -/
def unitVec (θ : ℝ) : P := vec2 (Real.cos θ) (Real.sin θ)

/-- Unit normal vector `i e(θ) = (-sin θ, cos θ)`. -/
def normalVec (θ : ℝ) : P := vec2 (-Real.sin θ) (Real.cos θ)

@[simp] theorem unitVec_zero (θ : ℝ) : unitVec θ 0 = Real.cos θ := rfl
@[simp] theorem unitVec_one (θ : ℝ) : unitVec θ 1 = Real.sin θ := rfl
@[simp] theorem normalVec_zero (θ : ℝ) : normalVec θ 0 = -Real.sin θ := rfl
@[simp] theorem normalVec_one (θ : ℝ) : normalVec θ 1 = Real.cos θ := rfl

theorem norm_unitVec (θ : ℝ) : ‖unitVec θ‖ = 1 := by
  have hsq : ‖unitVec θ‖ ^ 2 = 1 := by
    rw [norm2]
    simp only [unitVec_zero, unitVec_one]
    linarith [Real.sin_sq_add_cos_sq θ]
  nlinarith [norm_nonneg (unitVec θ)]

theorem norm_normalVec (θ : ℝ) : ‖normalVec θ‖ = 1 := by
  have hsq : ‖normalVec θ‖ ^ 2 = 1 := by
    rw [norm2]
    simp only [normalVec_zero, normalVec_one]
    linarith [Real.sin_sq_add_cos_sq θ]
  nlinarith [norm_nonneg (normalVec θ)]

theorem unitVec_add (g a : ℝ) :
    unitVec (g + a) = Real.cos a • unitVec g + Real.sin a • normalVec g := by
  apply PiLp.ext
  intro i
  fin_cases i
  · simp [unitVec, normalVec, Real.cos_add]
    ring
  · simp [unitVec, normalVec, Real.sin_add]
    ring

theorem unitVec_sub (g a : ℝ) :
    unitVec (g - a) = Real.cos a • unitVec g - Real.sin a • normalVec g := by
  apply PiLp.ext
  intro i
  fin_cases i
  · simp [unitVec, normalVec, Real.cos_sub]
    ring
  · simp [unitVec, normalVec, Real.sin_sub]
    ring

theorem unitVec_add_sub_unitVec_sub (g a : ℝ) :
    unitVec (g + a) - unitVec (g - a) = (2 * Real.sin a) • normalVec g := by
  rw [unitVec_add, unitVec_sub]
  module

theorem flip_add (a b : ℝ) (x y : P) :
    flip a b (x + y) = flip a b x + flip a b y := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [flip, mul_add]

theorem flip_sub (a b : ℝ) (x y : P) :
    flip a b (x - y) = flip a b x - flip a b y := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [flip, mul_sub]

theorem flip_smul (a b c : ℝ) (x : P) :
    flip a b (c • x) = c • flip a b x := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [flip] <;> ring

theorem flip_zero (a b : ℝ) : flip a b 0 = 0 := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [flip]

theorem flip_involutive {a b : ℝ} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (x : P) :
    flip a b (flip a b x) = x := by
  apply PiLp.ext
  intro i
  fin_cases i
  · simp only [flip, Fin.zero_eta, PiLp.toLp_apply, ↓reduceIte]
    nlinarith [congrArg (fun t : ℝ => t * x 0) ha]
  · simp only [flip, Fin.mk_one, PiLp.toLp_apply, one_ne_zero, ↓reduceIte]
    nlinarith [congrArg (fun t : ℝ => t * x 1) hb]

/-- Complex conjugation `(x, y) ↦ (x, -y)` acts on `normalVec θ = i e(θ)` as
    `-normalVec (-θ) = -i e(-θ)`. -/
theorem flip_conj_normalVec (θ : ℝ) :
    flip 1 (-1) (normalVec θ) = -normalVec (-θ) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [flip, normalVec, Real.sin_neg, Real.cos_neg]

theorem unitVec_sub_neg_angle (H α : ℝ) :
    unitVec (-H - α) - unitVec (-H + α) = (2 * Real.sin α) • (-normalVec (-H)) := by
  have h := unitVec_add_sub_unitVec_sub (-H) α
  calc
    unitVec (-H - α) - unitVec (-H + α)
        = -(unitVec (-H + α) - unitVec (-H - α)) := by abel
    _ = -((2 * Real.sin α) • normalVec (-H)) := by rw [h]
    _ = (2 * Real.sin α) • (-normalVec (-H)) := by rw [smul_neg]

/-! ## Section 2: Strip tracks and reduction to `GateIdentity` form -/

/-- Upper strip track `p_t(g) = O(g) + r(g) e(g + arcsin(ξ(g)))`. -/
def stripTop (O : ℝ → P) (r ξ : ℝ → ℝ) (g : ℝ) : P :=
  O g + r g • unitVec (g + Real.arcsin (ξ g))

/-- Lower strip track `p_b(g) = O(g) + r(g) e(g - arcsin(ξ(g)))`. -/
def stripBot (O : ℝ → P) (r ξ : ℝ → ℝ) (g : ℝ) : P :=
  O g + r g • unitVec (g - Real.arcsin (ξ g))

/-- Upper strip label `h_t(g) = 2 X + u(g)`. -/
def labelTop (X : ℝ) (u : ℝ → ℝ) (g : ℝ) : ℝ := 2 * X + u g

/-- Lower strip label `h_b(g) = v(g)`. -/
def labelBot (v : ℝ → ℝ) (g : ℝ) : ℝ := v g

theorem stripTop_gate_form {O : ℝ → P} {r ξ : ℝ → ℝ} {g : ℝ}
    (hξ : ξ g ∈ Icc (-1 : ℝ) 1) :
    stripTop O r ξ g =
      O g + r g • (Real.sqrt (1 - (ξ g) ^ 2) • unitVec g + ξ g • normalVec g) := by
  unfold stripTop
  rw [unitVec_add, Real.cos_arcsin, Real.sin_arcsin hξ.1 hξ.2]

theorem stripBot_gate_form {O : ℝ → P} {r ξ : ℝ → ℝ} {g : ℝ}
    (hξ : ξ g ∈ Icc (-1 : ℝ) 1) :
    stripBot O r ξ g =
      O g + r g • (Real.sqrt (1 - (ξ g) ^ 2) • unitVec g - ξ g • normalVec g) := by
  unfold stripBot
  rw [unitVec_sub, Real.cos_arcsin, Real.sin_arcsin hξ.1 hξ.2]

theorem stripTop_sub_stripBot {O : ℝ → P} {r ξ : ℝ → ℝ} {g : ℝ}
    (hξ : ξ g ∈ Icc (-1 : ℝ) 1) :
    stripTop O r ξ g - stripBot O r ξ g = (2 * r g * ξ g) • normalVec g := by
  unfold stripTop stripBot
  rw [add_sub_add_left_eq_sub, ← smul_sub, unitVec_add_sub_unitVec_sub,
    Real.sin_arcsin hξ.1 hξ.2, smul_smul]
  congr 1
  ring

theorem dist_stripTop_stripBot {O : ℝ → P} {r ξ : ℝ → ℝ} {g : ℝ}
    (hr : 0 ≤ r g) (hξ0 : 0 ≤ ξ g) (hξ1 : ξ g ≤ 1) :
    dist (stripTop O r ξ g) (stripBot O r ξ g) = 2 * r g * ξ g := by
  have hξ : ξ g ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hξ1⟩
  rw [stripTop_gate_form hξ, stripBot_gate_form hξ]
  exact gate_dist_eq (norm_normalVec g) hr hξ0

/-! ## Section 3: Central initial gate `(Z, C)` from `cos X = X` -/

/-- Central lower anchor `Z = -i = (0, -1)`. -/
def centralZ : P := vec2 0 (-1)

/-- Central upper anchor `C = e(π/2 - 2X)`. -/
def centralC (X : ℝ) : P := unitVec (Real.pi / 2 - 2 * X)

/-- At `g = -X` with `cos X = X`, `r(-X) = X / ξ(-X)`, and
    `O(-X) = (cos(π/2 - X) - r(-X) √(1 - ξ(-X)²)) e(-X)`,
    the upper strip track starts at `C = e(π/2 - 2X)`. -/
theorem central_init_top {O : ℝ → P} {r ξ : ℝ → ℝ} {X : ℝ}
    (hcosX : Real.cos X = X)
    (hξ : ξ (-X) ∈ Icc (-1 : ℝ) 1)
    (hξ_ne : ξ (-X) ≠ 0)
    (hr0 : r (-X) = X / ξ (-X))
    (hO0 : O (-X) =
      (Real.cos (Real.pi / 2 - X) - r (-X) * Real.sqrt (1 - (ξ (-X)) ^ 2)) • unitVec (-X)) :
    stripTop O r ξ (-X) = centralC X := by
  rw [stripTop_gate_form hξ, hO0]
  have hrξ : r (-X) * ξ (-X) = Real.cos X := by
    rw [hr0, div_mul_cancel₀ _ hξ_ne, hcosX]
  apply PiLp.ext
  intro i
  fin_cases i
  · simp [centralC, unitVec, normalVec, vec2, Real.cos_pi_div_two_sub, Real.cos_neg, Real.sin_neg]
    calc
      (Real.sin X - r (-X) * Real.sqrt (1 - ξ (-X) ^ 2)) * Real.cos X +
          (r (-X) * (Real.sqrt (1 - ξ (-X) ^ 2) * Real.cos X) + r (-X) * (ξ (-X) * Real.sin X))
          = Real.sin X * Real.cos X + (r (-X) * ξ (-X)) * Real.sin X := by ring
      _ = Real.sin X * Real.cos X + Real.cos X * Real.sin X := by rw [hrξ]
      _ = Real.sin (2 * X) := by rw [Real.sin_two_mul]; ring
  · simp [centralC, unitVec, normalVec, vec2, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
      Real.cos_neg, Real.sin_neg]
    calc
      -((Real.sin X - r (-X) * Real.sqrt (1 - ξ (-X) ^ 2)) * Real.sin X) +
          (-(r (-X) * (Real.sqrt (1 - ξ (-X) ^ 2) * Real.sin X)) + r (-X) * (ξ (-X) * Real.cos X))
          = (r (-X) * ξ (-X)) * Real.cos X - Real.sin X ^ 2 := by ring
      _ = Real.cos X * Real.cos X - Real.sin X ^ 2 := by rw [hrξ]
      _ = Real.cos (2 * X) := by rw [Real.cos_two_mul']; ring

/-- Under the same initial conditions at `g = -X`, the lower strip track starts
    at `Z = -i = (0, -1)`. -/
theorem central_init_bot {O : ℝ → P} {r ξ : ℝ → ℝ} {X : ℝ}
    (hcosX : Real.cos X = X)
    (hξ : ξ (-X) ∈ Icc (-1 : ℝ) 1)
    (hξ_ne : ξ (-X) ≠ 0)
    (hr0 : r (-X) = X / ξ (-X))
    (hO0 : O (-X) =
      (Real.cos (Real.pi / 2 - X) - r (-X) * Real.sqrt (1 - (ξ (-X)) ^ 2)) • unitVec (-X)) :
    stripBot O r ξ (-X) = centralZ := by
  rw [stripBot_gate_form hξ, hO0]
  have hrξ : r (-X) * ξ (-X) = Real.cos X := by
    rw [hr0, div_mul_cancel₀ _ hξ_ne, hcosX]
  apply PiLp.ext
  intro i
  fin_cases i
  · simp [centralZ, unitVec, normalVec, vec2, Real.cos_pi_div_two_sub, Real.cos_neg, Real.sin_neg]
    calc
      (Real.sin X - r (-X) * Real.sqrt (1 - ξ (-X) ^ 2)) * Real.cos X +
          r (-X) * (Real.sqrt (1 - ξ (-X) ^ 2) * Real.cos X - ξ (-X) * Real.sin X)
          = Real.sin X * Real.cos X - (r (-X) * ξ (-X)) * Real.sin X := by ring
      _ = Real.sin X * Real.cos X - Real.cos X * Real.sin X := by rw [hrξ]
      _ = 0 := by ring
  · simp [centralZ, unitVec, normalVec, vec2, Real.cos_pi_div_two_sub, Real.cos_neg, Real.sin_neg]
    have hsc := Real.sin_sq_add_cos_sq X
    calc
      -((Real.sin X - r (-X) * Real.sqrt (1 - ξ (-X) ^ 2)) * Real.sin X) +
          r (-X) * (-(Real.sqrt (1 - ξ (-X) ^ 2) * Real.sin X) - ξ (-X) * Real.cos X)
          = -(Real.sin X ^ 2 + (r (-X) * ξ (-X)) * Real.cos X) := by ring
      _ = -(Real.sin X ^ 2 + Real.cos X ^ 2) := by rw [hrξ]; ring
      _ = -1 := by linarith

/-- Direct distance between the central initial gate endpoints `C = e(π/2 - 2X)`
    and `Z = -i` equals `2 cos X = 2 X`. -/
theorem central_gate_dist_eq {X : ℝ} (hcosX : Real.cos X = X) (hX : 0 ≤ X) :
    dist (centralC X) centralZ = 2 * Real.cos X ∧
    dist (centralC X) centralZ = 2 * X := by
  have hsq : dist (centralC X) centralZ ^ 2 = (2 * Real.cos X) ^ 2 := by
    rw [dist_eq_norm, norm2]
    simp only [centralC, centralZ, PiLp.sub_apply, unitVec_zero, unitVec_one,
      vec2_apply_zero, vec2_apply_one, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    rw [Real.sin_two_mul X, Real.cos_two_mul' X]
    have h1 : Real.sin X ^ 2 + Real.cos X ^ 2 = 1 := Real.sin_sq_add_cos_sq X
    have hsub : Real.cos X ^ 2 - Real.sin X ^ 2 - -1 = 2 * Real.cos X ^ 2 := by linarith
    rw [hsub]
    calc
      (2 * Real.sin X * Real.cos X - 0) * (2 * Real.sin X * Real.cos X - 0) +
          2 * Real.cos X ^ 2 * (2 * Real.cos X ^ 2)
          = 4 * Real.cos X ^ 2 * (Real.sin X ^ 2 + Real.cos X ^ 2) := by ring
      _ = 4 * Real.cos X ^ 2 * 1 := by rw [h1]
      _ = (2 * Real.cos X) ^ 2 := by ring
  have hcos_nn : 0 ≤ Real.cos X := by linarith
  have hdist : dist (centralC X) centralZ = 2 * Real.cos X := by
    nlinarith [dist_nonneg (x := centralC X) (y := centralZ), hsq, hcos_nn]
  exact ⟨hdist, by rw [hdist, hcosX]⟩

/-- Eliminates Unproved Item #1 in `GateIdentity.lean` / `R7_SUMMARY` Item 4:
    exact initial gate identity `h_C - h_Z = 2 r(-X) ξ(-X) = 2 X = 2 cos X = dist C Z`. -/
theorem central_init_gate_identity {O : ℝ → P} {r ξ u v : ℝ → ℝ} {X : ℝ}
    (hcosX : Real.cos X = X) (hX : 0 ≤ X)
    (hξ0 : 0 < ξ (-X)) (hξ1 : ξ (-X) ≤ 1)
    (hr0 : r (-X) = X / ξ (-X))
    (hO0 : O (-X) =
      (Real.cos (Real.pi / 2 - X) - r (-X) * Real.sqrt (1 - (ξ (-X)) ^ 2)) • unitVec (-X))
    (hu0 : u (-X) = 0) (hv0 : v (-X) = 0) :
    stripTop O r ξ (-X) = centralC X ∧
    stripBot O r ξ (-X) = centralZ ∧
    labelTop X u (-X) - labelBot v (-X) = 2 * r (-X) * ξ (-X) ∧
    labelTop X u (-X) - labelBot v (-X) = dist (centralC X) centralZ ∧
    |labelTop X u (-X) - labelBot v (-X)| = dist (centralC X) centralZ := by
  have hξ : ξ (-X) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hξ1⟩
  have htop := central_init_top hcosX hξ hξ0.ne' hr0 hO0
  have hbot := central_init_bot hcosX hξ hξ0.ne' hr0 hO0
  have hdist := central_gate_dist_eq hcosX hX
  have hlab : labelTop X u (-X) - labelBot v (-X) = 2 * X := by
    unfold labelTop labelBot
    linarith
  have h2rx : 2 * r (-X) * ξ (-X) = 2 * X := by
    rw [hr0, mul_assoc, div_mul_cancel₀ _ hξ0.ne']
  refine ⟨htop, hbot, by linarith, by linarith [hdist.2], ?_⟩
  rw [hlab, hdist.2, abs_of_nonneg (by linarith)]

/-! ## Section 4: Strip-wide gate identity derived from the actual strip ODE -/

/-- From `r' = -r (1 + ξ') / ξ` with `ξ ≠ 0`, the gate length `2 r ξ` has
    derivative `-2 r`. -/
theorem hasDerivAt_two_r_xi_of_ode {r ξ : ℝ → ℝ} {g dξ : ℝ}
    (hξ_ne : ξ g ≠ 0)
    (hξ_deriv : HasDerivAt ξ dξ g)
    (hr_deriv : HasDerivAt r (-(r g * (1 + dξ) / ξ g)) g) :
    HasDerivAt (fun t => 2 * r t * ξ t) (-2 * r g) g := by
  have hmul : HasDerivAt (fun t => r t * ξ t)
      (-(r g * (1 + dξ) / ξ g) * ξ g + r g * dξ) g :=
    hr_deriv.mul hξ_deriv
  have h2 : HasDerivAt (fun t => 2 * (r t * ξ t))
      (2 * (-(r g * (1 + dξ) / ξ g) * ξ g + r g * dξ)) g :=
    hmul.const_mul 2
  have hval : 2 * (-(r g * (1 + dξ) / ξ g) * ξ g + r g * dξ) = -2 * r g := by
    have hcancel : r g * (1 + dξ) / ξ g * ξ g = r g * (1 + dξ) :=
      div_mul_cancel₀ _ hξ_ne
    linarith
  have hfun : (fun t => 2 * (r t * ξ t)) = (fun t => 2 * r t * ξ t) := by
    funext t
    ring
  rw [hfun, hval] at h2
  exact h2

/-- Log-radius form used in `chart.py`: if `r = exp ∘ logr` and
    `logr' = -(1 + ξ') / ξ`, then `r' = -r (1 + ξ') / ξ`. -/
theorem hasDerivAt_exp_logr_ode {logr ξ : ℝ → ℝ} {g dξ : ℝ}
    (hlogr : HasDerivAt logr (-(1 + dξ) / ξ g) g) :
    HasDerivAt (fun t => Real.exp (logr t))
      (-(Real.exp (logr g) * (1 + dξ) / ξ g)) g := by
  have h := hlogr.exp
  convert h using 1
  ring

/-- From `u' = r(1/c - 1)` and `v' = r(1/c + 1)`, the label difference
    `h_t - h_b = (2X + u) - v` has derivative `-2 r`. -/
theorem hasDerivAt_label_diff_of_ode {r u v : ℝ → ℝ} {X g c : ℝ}
    (hu : HasDerivAt u (r g * (1 / c - 1)) g)
    (hv : HasDerivAt v (r g * (1 / c + 1)) g) :
    HasDerivAt (fun t => labelTop X u t - labelBot v t) (-2 * r g) g := by
  have htop : HasDerivAt (fun t => 2 * X + u t) (r g * (1 / c - 1)) g :=
    hu.const_add (2 * X)
  have hsub : HasDerivAt (fun t => (2 * X + u t) - v t)
      (r g * (1 / c - 1) - r g * (1 / c + 1)) g :=
    htop.sub hv
  have hval : r g * (1 / c - 1) - r g * (1 / c + 1) = -2 * r g := by ring
  rw [hval] at hsub
  exact hsub

/-- Connects the actual strip ODE on `[-X, G]` directly to
    `DT.gate_identity_along_strip`, proving `h_t(g) - h_b(g) = 2 r(g) ξ(g) = dist (p_t g) (p_b g)`
    for every `g ∈ [-X, G]` without assuming any gate identity. -/
theorem strip_gate_identity_from_ode
    {O : ℝ → P} {r ξ u v : ℝ → ℝ} {X G : ℝ}
    (hXG : -X ≤ G)
    (hξ_bounds : ∀ g ∈ Icc (-X) G, 0 < ξ g ∧ ξ g ≤ 1)
    (hr_nonneg : ∀ g ∈ Icc (-X) G, 0 ≤ r g)
    (hr0 : r (-X) = X / ξ (-X))
    (hu0 : u (-X) = 0) (hv0 : v (-X) = 0)
    (hode : ∀ g ∈ Icc (-X) G, ∃ dξ : ℝ,
      HasDerivAt ξ dξ g ∧
      HasDerivAt r (-(r g * (1 + dξ) / ξ g)) g ∧
      HasDerivAt u (r g * (1 / Real.sqrt (1 - (ξ g) ^ 2) - 1)) g ∧
      HasDerivAt v (r g * (1 / Real.sqrt (1 - (ξ g) ^ 2) + 1)) g) :
    ∀ g ∈ Icc (-X) G,
      labelTop X u g - labelBot v g = 2 * r g * ξ g ∧
      labelTop X u g - labelBot v g = dist (stripTop O r ξ g) (stripBot O r ξ g) ∧
      |labelTop X u g - labelBot v g| = dist (stripTop O r ξ g) (stripBot O r ξ g) := by
  have hgeom : ∀ g ∈ Icc (-X) G,
      stripTop O r ξ g =
        O g + r g • (Real.sqrt (1 - (ξ g) ^ 2) • unitVec g + ξ g • normalVec g) ∧
      stripBot O r ξ g =
        O g + r g • (Real.sqrt (1 - (ξ g) ^ 2) • unitVec g - ξ g • normalVec g) := by
    intro g hg
    have hξg := hξ_bounds g hg
    have hIcc : ξ g ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hξg.1], hξg.2⟩
    exact ⟨stripTop_gate_form hIcc, stripBot_gate_form hIcc⟩
  have hunit : ∀ g ∈ Icc (-X) G, ‖normalVec g‖ = 1 ∧ 0 ≤ r g ∧ 0 ≤ ξ g := by
    intro g hg
    exact ⟨norm_normalVec g, hr_nonneg g hg, (hξ_bounds g hg).1.le⟩
  have hinit : labelTop X u (-X) - labelBot v (-X) = 2 * r (-X) * ξ (-X) := by
    have hξ0_ne : ξ (-X) ≠ 0 := (hξ_bounds (-X) ⟨le_rfl, hXG⟩).1.ne'
    unfold labelTop labelBot
    rw [hu0, hv0, hr0, mul_assoc, div_mul_cancel₀ _ hξ0_ne]
    ring
  have hderiv : ∀ g ∈ Icc (-X) G, ∃ d : ℝ,
      HasDerivAt (fun t => labelTop X u t - labelBot v t) d g ∧
      HasDerivAt (fun t => 2 * r t * ξ t) d g := by
    intro g hg
    obtain ⟨dξ, hξd, hrd, hud, hvd⟩ := hode g hg
    have hξ_ne : ξ g ≠ 0 := (hξ_bounds g hg).1.ne'
    exact ⟨-2 * r g,
      hasDerivAt_label_diff_of_ode hud hvd,
      hasDerivAt_two_r_xi_of_ode hξ_ne hξd hrd⟩
  have hmain := gate_identity_along_strip hXG hgeom hunit hinit hderiv
  intro g hg
  obtain ⟨h1, h2⟩ := hmain g hg
  have hξg := hξ_bounds g hg
  have hdist := dist_stripTop_stripBot (O := O) (hr_nonneg g hg) hξg.1.le hξg.2
  exact ⟨by linarith [h1, hdist], h1, h2⟩

/-- Log-radius ODE corollary (matching `chart.py`'s `r = exp ∘ logr`):
    positivity `0 < r g` is discharged automatically by `Real.exp_pos`. -/
theorem strip_gate_identity_from_log_ode
    {O : ℝ → P} {logr ξ u v : ℝ → ℝ} {X G : ℝ}
    (hXG : -X ≤ G)
    (hξ_bounds : ∀ g ∈ Icc (-X) G, 0 < ξ g ∧ ξ g ≤ 1)
    (hr0 : Real.exp (logr (-X)) = X / ξ (-X))
    (hu0 : u (-X) = 0) (hv0 : v (-X) = 0)
    (hode : ∀ g ∈ Icc (-X) G, ∃ dξ : ℝ,
      HasDerivAt ξ dξ g ∧
      HasDerivAt logr (-(1 + dξ) / ξ g) g ∧
      HasDerivAt u (Real.exp (logr g) * (1 / Real.sqrt (1 - (ξ g) ^ 2) - 1)) g ∧
      HasDerivAt v (Real.exp (logr g) * (1 / Real.sqrt (1 - (ξ g) ^ 2) + 1)) g) :
    ∀ g ∈ Icc (-X) G,
      labelTop X u g - labelBot v g = 2 * Real.exp (logr g) * ξ g ∧
      labelTop X u g - labelBot v g =
        dist (stripTop O (fun t => Real.exp (logr t)) ξ g)
             (stripBot O (fun t => Real.exp (logr t)) ξ g) ∧
      |labelTop X u g - labelBot v g| =
        dist (stripTop O (fun t => Real.exp (logr t)) ξ g)
             (stripBot O (fun t => Real.exp (logr t)) ξ g) := by
  refine strip_gate_identity_from_ode hXG hξ_bounds (fun g _ => (Real.exp_pos _).le)
    hr0 hu0 hv0 ?_
  intro g hg
  obtain ⟨dξ, hξd, hlogd, hud, hvd⟩ := hode g hg
  exact ⟨dξ, hξd, hasDerivAt_exp_logr_ode hlogd, hud, hvd⟩

/-! ## Section 5: Switching block geometry and exit gate `(T, W)` -/

/-- Switching circle radius `r_* = r(G) ξ(G) / sin D`. -/
def switchRadius (rG ξG D : ℝ) : ℝ := rG * ξG / Real.sin D

/-- Switching circle center `O_* = T - r_* e(G + D)`. -/
def switchCenter (T : P) (r_star G D : ℝ) : P :=
  T - r_star • unitVec (G + D)

/-- Switching exit point `W = O_* + r_* e(-H - α)`. -/
def switchExit (O_star : P) (r_star H α : ℝ) : P :=
  O_star + r_star • unitVec (-H - α)

/-- Switching exit label `h_W = h_B + 2 r_* (D - α)`. -/
def switchExitLabel (hB r_star D α : ℝ) : ℝ :=
  hB + 2 * r_star * (D - α)

/-- The switching circle centered at `O_* = T - r_* e(G + D)` with radius
    `r_* = r(G) ξ(G) / sin D` passes through `B = p_b(G)` at angle `G - D`. -/
theorem switch_entry_B_eq {O : ℝ → P} {r ξ : ℝ → ℝ} {G D : ℝ}
    (hsinD : Real.sin D ≠ 0) (hξG : ξ G ∈ Icc (-1 : ℝ) 1) :
    switchCenter (stripTop O r ξ G) (switchRadius (r G) (ξ G) D) G D +
      switchRadius (r G) (ξ G) D • unitVec (G - D) = stripBot O r ξ G := by
  unfold switchCenter switchRadius
  set r_star := r G * ξ G / Real.sin D
  have hdiff :
      (stripTop O r ξ G - r_star • unitVec (G + D)) + r_star • unitVec (G - D) =
        stripTop O r ξ G - r_star • (unitVec (G + D) - unitVec (G - D)) := by
    module
  rw [hdiff, unitVec_add_sub_unitVec_sub, smul_smul]
  have hcoef : r_star * (2 * Real.sin D) = 2 * r G * ξ G := by
    dsimp [r_star]
    field_simp [hsinD]
  rw [hcoef, ← stripTop_sub_stripBot hξG]
  abel

/-- Under `H = -G - D + α`, the angular length from `B` (angle `G - D`) to
    `W` (angle `-H - α`) on the switching circle is identically `2 (D - α)`. -/
theorem switch_arc_angle_len {G D α H : ℝ} (hH : H = -G - D + α) :
    (-H - α) - (G - D) = 2 * (D - α) := by
  linarith

/-- Package the switching circle as an explicit `DT.CircleChart` passing through
    `T` at `G + D`, `B` at `G - D`, and `W` at `-H - α`. -/
def switchCircleChart (T : P) (r_star G D : ℝ) (hr_pos : 0 < r_star) : CircleChart where
  atAngle := fun t => switchCenter T r_star G D + r_star • unitVec t
  center := switchCenter T r_star G D
  r := r_star
  pos := hr_pos
  x := fun t => by simp [unitVec]
  y := fun t => by simp [unitVec]

theorem switchCircleChart_at_T (T : P) (r_star G D : ℝ) (hr_pos : 0 < r_star) :
    (switchCircleChart T r_star G D hr_pos).atAngle (G + D) = T := by
  simp [switchCircleChart, switchCenter]

theorem switchCircleChart_at_W (T : P) (r_star G D H α : ℝ) (hr_pos : 0 < r_star) :
    (switchCircleChart T r_star G D hr_pos).atAngle (-H - α) =
      switchExit (switchCenter T r_star G D) r_star H α := rfl

theorem switchCircleChart_at_B {O : ℝ → P} {r ξ : ℝ → ℝ} {G D : ℝ}
    (hsinD : Real.sin D ≠ 0) (hξG : ξ G ∈ Icc (-1 : ℝ) 1)
    (hr_pos : 0 < switchRadius (r G) (ξ G) D) :
    (switchCircleChart (stripTop O r ξ G) (switchRadius (r G) (ξ G) D) G D hr_pos).atAngle (G - D) =
      stripBot O r ξ G :=
  switch_entry_B_eq hsinD hξG

/-- Exact displacement vector along the switching exit gate:
    `W - T = 2 r_* sin α • (-normalVec (-H))` (i.e., `-2 i r_* sin α e(-H)`).
    Uses ONLY the angle definition `H = -G - D + α` and trigonometry. -/
theorem switch_exit_vec {T : P} {r_star G D α H : ℝ}
    (hH : H = -G - D + α) :
    switchExit (switchCenter T r_star G D) r_star H α - T =
      (2 * r_star * Real.sin α) • (-normalVec (-H)) := by
  unfold switchExit switchCenter
  have hGD : G + D = -H + α := by linarith
  calc
    (T - r_star • unitVec (G + D) + r_star • unitVec (-H - α)) - T
        = r_star • (unitVec (-H - α) - unitVec (G + D)) := by module
    _ = r_star • (unitVec (-H - α) - unitVec (-H + α)) := by rw [hGD]
    _ = r_star • ((2 * Real.sin α) • (-normalVec (-H))) := by rw [unitVec_sub_neg_angle]
    _ = (2 * r_star * Real.sin α) • (-normalVec (-H)) := by
          rw [smul_smul]; congr 1; ring

/-- Exact Euclidean length of the switching exit gate:
    `dist W T = 2 r_* sin α`. -/
theorem switch_exit_dist {T : P} {r_star G D α H : ℝ}
    (hH : H = -G - D + α) (hr : 0 ≤ r_star) (hsinα : 0 ≤ Real.sin α) :
    dist (switchExit (switchCenter T r_star G D) r_star H α) T =
      2 * r_star * Real.sin α := by
  rw [dist_eq_norm, switch_exit_vec hH, norm_smul, norm_neg, norm_normalVec, mul_one,
    Real.norm_eq_abs, abs_of_nonneg]
  positivity

/-- Eliminates Unproved Item #2 in `GateIdentity.lean` / `R7_SUMMARY` Item 4:
    from `H = -G - D + α`, the switching contact equation `α + sin α = D - sin D`,
    `r_* = r(G) ξ(G) / sin D`, and the entry strip gate identity `h_T - h_B = 2 r(G) ξ(G)`,
    proves `h_W - h_T = 2 r_* (D - α - sin D) = 2 r_* sin α = dist W T`. -/
theorem switch_exit_gate_identity
    {T : P} {rG ξG G D α H hT hB : ℝ}
    (hH : H = -G - D + α)
    (hswitch : α + Real.sin α = D - Real.sin D)
    (hsinD : Real.sin D ≠ 0)
    (hr_star_nn : 0 ≤ switchRadius rG ξG D)
    (hsinα_nn : 0 ≤ Real.sin α)
    (hgateG : hT - hB = 2 * rG * ξG) :
    let r_star := switchRadius rG ξG D
    let W := switchExit (switchCenter T r_star G D) r_star H α
    let hW := switchExitLabel hB r_star D α
    hT - hB = 2 * r_star * Real.sin D ∧
    hW - hT = 2 * r_star * (D - α - Real.sin D) ∧
    hW - hT = 2 * r_star * Real.sin α ∧
    hW - hT = dist W T ∧
    |hW - hT| = dist W T := by
  intro r_star W hW
  have h1 : hT - hB = 2 * r_star * Real.sin D := by
    rw [hgateG]
    dsimp [r_star, switchRadius]
    field_simp [hsinD]
  have h2 : hW - hT = 2 * r_star * (D - α - Real.sin D) := by
    dsimp [hW, switchExitLabel]
    linarith [h1]
  have h3 : hW - hT = 2 * r_star * Real.sin α := by
    rw [h2]
    have htrig : D - α - Real.sin D = Real.sin α := by linarith
    rw [htrig]
  have hdist : dist W T = 2 * r_star * Real.sin α :=
    switch_exit_dist hH hr_star_nn hsinα_nn
  refine ⟨h1, h2, h3, by linarith, ?_⟩
  rw [h3, hdist, abs_of_nonneg]
  positivity

/-! ## Section 6: First similarity copy gluing `S(p_b(H)) = T`, `S(p_t(H)) = W` -/

/-- Similarity scaling factor `k = (r_* sin α) / (r(H) ξ(H))`. -/
def glueScale (r_star α rH ξH : ℝ) : ℝ :=
  (r_star * Real.sin α) / (rH * ξH)

/-- Explicit gluing similarity map `S(z) = T + k • flip 1 (-1) (z - p_b(H))`. -/
def glueMap (T pbH : P) (k : ℝ) (z : P) : P :=
  T + k • flip 1 (-1) (z - pbH)

/-- Compatible affine label shift `V(l) = h_T + k (l - v(H))`. -/
def glueLabel (hT vH k : ℝ) (l : ℝ) : ℝ :=
  hT + k * (l - vH)

/-- Positive scaling factor `0 < k` from positivity of the geometric parameters. -/
theorem glueScale_pos {r_star α rH ξH : ℝ}
    (hr_star : 0 < r_star) (hsinα : 0 < Real.sin α)
    (hrH : 0 < rH) (hξH : 0 < ξH) :
    0 < glueScale r_star α rH ξH := by
  unfold glueScale
  positivity

/-- Package `S` as an explicit `DT.Similar` structure (`a = 1`, `b = -1`,
    `c = T - k • flip 1 (-1) pbH`), connecting directly to `Pull.lean`,
    `Mirror.lean`, and `GateIdentity.lean`. -/
def glueSimilar (T pbH : P) (k : ℝ) (hk : 0 < k) : Similar where
  c := T - k • flip 1 (-1) pbH
  k := k
  a := 1
  b := -1
  pos := hk
  ax := by norm_num
  byy := by norm_num

/-- The `DT.Similar.f` action of `glueSimilar` agrees identically with `glueMap`. -/
theorem glueSimilar_f_eq (T pbH : P) (k : ℝ) (hk : 0 < k) (z : P) :
    (glueSimilar T pbH k hk).f z = glueMap T pbH k z := by
  unfold Similar.f glueSimilar glueMap
  simp only [flip_sub, smul_sub]
  abel

/-- First copy lower-endpoint gluing: `S(p_b(H)) = T` (unconditional identity). -/
theorem first_copy_glue_bot (T pbH : P) (k : ℝ) :
    glueMap T pbH k pbH = T := by
  unfold glueMap
  rw [sub_self, flip_zero, smul_zero, add_zero]

/-- `DT.Similar` version of `S(p_b(H)) = T`. -/
theorem first_copy_glueSimilar_bot (T pbH : P) (k : ℝ) (hk : 0 < k) :
    (glueSimilar T pbH k hk).f pbH = T := by
  rw [glueSimilar_f_eq]
  exact first_copy_glue_bot T pbH k

/-- CORE THEOREM (First copy upper-endpoint gluing):
    Expanding purely from the actual definitions of `stripTop`, `stripBot`,
    `switchCenter`, `switchExit`, `glueScale`, and `glueMap` (with NO gate-identity
    hypothesis, NO `cos X = X`, NO switching equation, and NO ODE):
    `S(p_t(H)) = W`.
    Minimal hypotheses: `H = -G - D + α`, `ξ(H) ∈ [-1, 1]`, `r(H) ≠ 0`, `ξ(H) ≠ 0`. -/
theorem first_copy_glue_top
    {O : ℝ → P} {r ξ : ℝ → ℝ} {T : P} {r_star G D α H : ℝ}
    (hH : H = -G - D + α)
    (hξH : ξ H ∈ Icc (-1 : ℝ) 1)
    (hrH_ne : r H ≠ 0)
    (hξH_ne : ξ H ≠ 0) :
    glueMap T (stripBot O r ξ H) (glueScale r_star α (r H) (ξ H)) (stripTop O r ξ H) =
      switchExit (switchCenter T r_star G D) r_star H α := by
  unfold glueMap glueScale
  rw [stripTop_sub_stripBot hξH, flip_smul, flip_conj_normalVec, smul_smul]
  have hcoef :
      (r_star * Real.sin α) / (r H * ξ H) * (2 * r H * ξ H) =
        2 * r_star * Real.sin α := by
    field_simp [hrH_ne, hξH_ne]
  rw [hcoef, ← switch_exit_vec (T := T) hH]
  abel

/-- `DT.Similar` version of `S(p_t(H)) = W`. -/
theorem first_copy_glueSimilar_top
    {O : ℝ → P} {r ξ : ℝ → ℝ} {T : P} {r_star G D α H : ℝ}
    (hH : H = -G - D + α)
    (hξH : ξ H ∈ Icc (-1 : ℝ) 1)
    (hrH_ne : r H ≠ 0)
    (hξH_ne : ξ H ≠ 0)
    (hk : 0 < glueScale r_star α (r H) (ξ H)) :
    (glueSimilar T (stripBot O r ξ H) (glueScale r_star α (r H) (ξ H)) hk).f (stripTop O r ξ H) =
      switchExit (switchCenter T r_star G D) r_star H α := by
  rw [glueSimilar_f_eq]
  exact first_copy_glue_top hH hξH hrH_ne hξH_ne

/-- Compatible label shift on the glued gate endpoints:
    `V(v(H)) = h_T` unconditionally, and `V(h_t(H)) = h_W` whenever
    `h_t(H) - v(H) = 2 r(H) ξ(H)` and `h_W - h_T = 2 r_* sin α`. -/
theorem first_copy_glue_labels
    {r_star α rH ξH hT hW htH vH : ℝ}
    (hrH_ne : rH ≠ 0) (hξH_ne : ξH ≠ 0)
    (hgateH : htH - vH = 2 * rH * ξH)
    (hgateW : hW - hT = 2 * r_star * Real.sin α) :
    let k := glueScale r_star α rH ξH
    glueLabel hT vH k vH = hT ∧
    glueLabel hT vH k htH = hW := by
  intro k
  constructor
  · unfold glueLabel
    ring
  · unfold glueLabel
    rw [hgateH]
    have hmul : k * (2 * rH * ξH) = 2 * r_star * Real.sin α := by
      dsimp [k, glueScale]
      field_simp [hrH_ne, hξH_ne]
    linarith

theorem glueLabel_sub (hT vH k l1 l2 : ℝ) :
    glueLabel hT vH k l2 - glueLabel hT vH k l1 = k * (l2 - l1) := by
  unfold glueLabel
  ring

theorem glueLabel_abs_sub {hT vH k : ℝ} (hk : 0 ≤ k) (l1 l2 : ℝ) :
    |glueLabel hT vH k l2 - glueLabel hT vH k l1| = k * |l2 - l1| := by
  rw [glueLabel_sub, abs_mul, abs_of_nonneg hk]

/-! ## Section 7: Fixed points `(E, P_*)` and iterated copy formulas matching `chart.py` -/

/-- Limiting geometric fixed point `E = (1 - k²)⁻¹ (a + k conj(a))` from `chart.py`. -/
def glueFixedPoint (T pbH : P) (k : ℝ) : P :=
  let a := T - k • flip 1 (-1) pbH
  (1 - k ^ 2)⁻¹ • (a + k • flip 1 (-1) a)

/-- Limiting label fixed point `P_* = (h_T - k v(H)) / (1 - k)` from `Delaunay.tex`. -/
def glueFixedLabel (hT vH k : ℝ) : ℝ :=
  (hT - k * vH) / (1 - k)

theorem glueSimilar_fixed_point {T pbH : P} {k : ℝ} (hk : 0 < k) (hk1 : k < 1) :
    (glueSimilar T pbH k hk).f (glueFixedPoint T pbH k) = glueFixedPoint T pbH k := by
  have h1k2 : 1 - k ^ 2 ≠ 0 := by nlinarith
  set a := T - k • flip 1 (-1) pbH
  change a + k • flip 1 (-1) ((1 - k ^ 2)⁻¹ • (a + k • flip 1 (-1) a)) =
    (1 - k ^ 2)⁻¹ • (a + k • flip 1 (-1) a)
  rw [flip_smul, flip_add, flip_smul,
    flip_involutive (by norm_num : (1 : ℝ) ^ 2 = 1) (by norm_num : (-1 : ℝ) ^ 2 = 1)]
  apply PiLp.ext
  intro i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [h1k2]
  ring

theorem glueSimilar_centered {T pbH : P} {k : ℝ} (hk : 0 < k) (hk1 : k < 1) (z : P) :
    (glueSimilar T pbH k hk).f z =
      glueFixedPoint T pbH k + k • flip 1 (-1) (z - glueFixedPoint T pbH k) := by
  have hfix := glueSimilar_fixed_point (T := T) (pbH := pbH) hk hk1
  set S := glueSimilar T pbH k hk
  set E := glueFixedPoint T pbH k
  have hsub : S.f z - S.f E = k • flip 1 (-1) (z - E) := by
    change (S.c + k • flip 1 (-1) z) - (S.c + k • flip 1 (-1) E) = k • flip 1 (-1) (z - E)
    rw [add_sub_add_left_eq_sub, ← smul_sub, flip_sub]
  rw [hfix] at hsub
  calc
    S.f z = E + (S.f z - E) := by abel
    _ = E + k • flip 1 (-1) (z - E) := by rw [hsub]

/-- Matches `Guide.at(z, j)` in `chart.py`:
    `S^[m](z) = E + k^m • (if m % 2 = 0 then (z - E) else flip 1 (-1) (z - E))`. -/
theorem glueSimilar_iterate {T pbH : P} {k : ℝ} (hk : 0 < k) (hk1 : k < 1) (z : P) (m : ℕ) :
    (glueSimilar T pbH k hk).f^[m] z =
      glueFixedPoint T pbH k +
        k ^ m • (if m % 2 = 0 then z - glueFixedPoint T pbH k
                 else flip 1 (-1) (z - glueFixedPoint T pbH k)) := by
  set S := glueSimilar T pbH k hk
  set E := glueFixedPoint T pbH k
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', glueSimilar_centered hk hk1, ih, add_sub_cancel_left,
      flip_smul, smul_smul, pow_succ']
    by_cases hm : m % 2 = 0
    · have hsucc : (m + 1) % 2 ≠ 0 := by omega
      simp [hm, hsucc, E]
    · have hsucc : (m + 1) % 2 = 0 := by omega
      simp [hm, hsucc, E,
        flip_involutive (by norm_num : (1 : ℝ) ^ 2 = 1) (by norm_num : (-1 : ℝ) ^ 2 = 1)]

theorem glueLabel_fixed_point {hT vH k : ℝ} (hk1 : k ≠ 1) :
    glueLabel hT vH k (glueFixedLabel hT vH k) = glueFixedLabel hT vH k := by
  unfold glueLabel glueFixedLabel
  have h1k : 1 - k ≠ 0 := sub_ne_zero.mpr hk1.symm
  field_simp [h1k]
  ring

/-- Matches `Guide.val(h, j)` in `chart.py`: `V^[m](l) = P_* + k^m (l - P_*)`. -/
theorem glueLabel_iterate {hT vH k : ℝ} (hk1 : k ≠ 1) (l : ℝ) (m : ℕ) :
    (glueLabel hT vH k)^[m] l =
      glueFixedLabel hT vH k + k ^ m * (l - glueFixedLabel hT vH k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    have hfix := glueLabel_fixed_point (hT := hT) (vH := vH) hk1
    have hstep : ∀ x, glueLabel hT vH k x =
        glueFixedLabel hT vH k + k * (x - glueFixedLabel hT vH k) := by
      intro x
      have hs := glueLabel_sub hT vH k (glueFixedLabel hT vH k) x
      linarith
    rw [hstep]
    ring

theorem glueLabel_iterate_sub (hT vH k l1 l2 : ℝ) (m : ℕ) :
    (glueLabel hT vH k)^[m] l2 - (glueLabel hT vH k)^[m] l1 = k ^ m * (l2 - l1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', glueLabel_sub, ih, pow_succ']
    ring

/-- General iterated gate preservation for `(S : DT.Similar, V = glueLabel)`
    using `DT.Similar.scale` (without requiring a single global function `h : P → ℝ`). -/
theorem glue_gate_iterate_pair
    (S : Similar) {hT vH : ℝ} {p q : P} {lp lq : ℝ}
    (hbase : |lq - lp| = dist p q) :
    ∀ m : ℕ,
      |(glueLabel hT vH S.k)^[m] lq - (glueLabel hT vH S.k)^[m] lp| =
        dist (S.f^[m] p) (S.f^[m] q) := by
  intro m
  induction m with
  | zero => simpa using hbase
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', Function.iterate_succ_apply',
      glueLabel_abs_sub S.pos.le, ih, S.scale]

/-- Exact equivalence with `chart.py` line 98 (`self.end`):
    from the upper-endpoint label glue `V(h_t(H)) = h_W`, the two-step formula
    `h_T + k * ((h_W - v(H)) + k * (h_T - h_t(H))) / (1 - k^2)` equals
    `P_* = (h_T - k * v(H)) / (1 - k)`. -/
theorem chart_end_eq_fixed_label
    {hT hW htH vH k : ℝ} (hk1 : k ≠ 1) (hk_neg1 : k ≠ -1)
    (hVtop : glueLabel hT vH k htH = hW) :
    hT + k * ((hW - vH) + k * (hT - htH)) / (1 - k ^ 2) =
      glueFixedLabel hT vH k := by
  unfold glueLabel at hVtop
  unfold glueFixedLabel
  have h1k : 1 - k ≠ 0 := sub_ne_zero.mpr hk1.symm
  have h1k2 : 1 - k ^ 2 ≠ 0 := by
    have hfac : 1 - k ^ 2 = (1 - k) * (1 + k) := by ring
    rw [hfac]
    exact mul_ne_zero h1k (by intro h; apply hk_neg1; linarith)
  have hsub : hW = hT + k * (htH - vH) := hVtop.symm
  rw [hsub]
  field_simp [h1k, h1k2]
  ring

/-- Bridge to `GateIdentity.gate_copy_iterate`: if a global label function `h : P → ℝ`
    on an `S`-invariant set `pool` transforms by `h (S.f z) = V (h z)`, then
    `DT.gate_copy_iterate` applies directly without extra scaling hypotheses. -/
theorem glue_copy_iterate_with_global_label
    (S : Similar) {pool : Set P} {h : P → ℝ} {hT vH : ℝ} {p q : P}
    (hclosed : ∀ z ∈ pool, S.f z ∈ pool)
    (hcompat : ∀ z ∈ pool, h (S.f z) = glueLabel hT vH S.k (h z))
    (hp : p ∈ pool) (hq : q ∈ pool)
    (hbase : |h q - h p| = dist p q) :
    ∀ m : ℕ, |h (S.f^[m] q) - h (S.f^[m] p)| = dist (S.f^[m] p) (S.f^[m] q) := by
  refine gate_copy_iterate S hclosed ?_ hp hq hbase
  intro x hx y hy
  rw [hcompat x hx, hcompat y hy, glueLabel_abs_sub S.pos.le]

/-! ## Section 8: End-to-end assembly eliminating all 3 switching-gate assumptions -/

/-- End-to-end theorem assembling:
    1. Central initial gate `(Z, C)` from `cos X = X`;
    2. Strip-wide gate identity on `[-X, G]` from the actual strip ODE;
    3. Switching circle `(O_*, r_*)`, entry `B`, and exit gate `(T, W)` from
       `H = -G - D + α` and `α + sin α = D - sin D`;
    4. First similarity copy gluing `S.f (p_b(H)) = T`, `S.f (p_t(H)) = W`,
       `V (h_b(H)) = h_T`, `V (h_t(H)) = h_W` with `S : DT.Similar`;
    5. Iterated copy gluing and exact gate identities for every `m : ℕ`.

    NO gate identity is assumed anywhere in the hypotheses. -/
theorem full_first_copy_glue_and_gate_chain
    {O : ℝ → P} {r ξ u v : ℝ → ℝ} {X G D α H : ℝ}
    (hcosX : Real.cos X = X) (hX : 0 ≤ X)
    (hXH : -X ≤ H) (hHG : H ≤ G)
    (hH : H = -G - D + α)
    (hswitch : α + Real.sin α = D - Real.sin D)
    (hsinD : 0 < Real.sin D) (hsinα : 0 < Real.sin α)
    (hr_pos : ∀ g ∈ Icc (-X) G, 0 < r g)
    (hξ_bounds : ∀ g ∈ Icc (-X) G, 0 < ξ g ∧ ξ g ≤ 1)
    (hr0 : r (-X) = X / ξ (-X))
    (hO0 : O (-X) =
      (Real.cos (Real.pi / 2 - X) - r (-X) * Real.sqrt (1 - (ξ (-X)) ^ 2)) • unitVec (-X))
    (hu0 : u (-X) = 0) (hv0 : v (-X) = 0)
    (hode : ∀ g ∈ Icc (-X) G, ∃ dξ : ℝ,
      HasDerivAt ξ dξ g ∧
      HasDerivAt r (-(r g * (1 + dξ) / ξ g)) g ∧
      HasDerivAt u (r g * (1 / Real.sqrt (1 - (ξ g) ^ 2) - 1)) g ∧
      HasDerivAt v (r g * (1 / Real.sqrt (1 - (ξ g) ^ 2) + 1)) g) :
    let T := stripTop O r ξ G
    let B := stripBot O r ξ G
    let r_star := switchRadius (r G) (ξ G) D
    let O_star := switchCenter T r_star G D
    let W := switchExit O_star r_star H α
    let hT := labelTop X u G
    let hB := labelBot v G
    let hW := switchExitLabel hB r_star D α
    let k := glueScale r_star α (r H) (ξ H)
    ∃ (hk : 0 < k),
      let S := glueSimilar T (stripBot O r ξ H) k hk
      let V := glueLabel hT (labelBot v H) k
      -- (1) Central initial gate (Z, C)
      (stripTop O r ξ (-X) = centralC X ∧
       stripBot O r ξ (-X) = centralZ ∧
       |labelTop X u (-X) - labelBot v (-X)| = dist (centralC X) centralZ) ∧
      -- (2) Strip-wide gate identity on [-X, G]
      (∀ g ∈ Icc (-X) G,
        labelTop X u g - labelBot v g = dist (stripTop O r ξ g) (stripBot O r ξ g) ∧
        |labelTop X u g - labelBot v g| = dist (stripTop O r ξ g) (stripBot O r ξ g)) ∧
      -- (3) Switching circle and exit gate (T, W)
      (O_star + r_star • unitVec (G - D) = B ∧
       hW - hT = 2 * r_star * Real.sin α ∧
       |hW - hT| = dist W T) ∧
      -- (4) First similarity copy gluing
      (S.f (stripBot O r ξ H) = T ∧
       S.f (stripTop O r ξ H) = W ∧
       V (labelBot v H) = hT ∧
       V (labelTop X u H) = hW) ∧
      -- (5) Iterated copy gluing and gate identities for all m : ℕ
      (∀ m : ℕ,
        S.f^[m + 1] (stripBot O r ξ H) = S.f^[m] T ∧
        S.f^[m + 1] (stripTop O r ξ H) = S.f^[m] W ∧
        V^[m + 1] (labelBot v H) = V^[m] hT ∧
        V^[m + 1] (labelTop X u H) = V^[m] hW ∧
        |V^[m] hW - V^[m] hT| = dist (S.f^[m] W) (S.f^[m] T) ∧
        ∀ g ∈ Icc (-X) G,
          |V^[m] (labelTop X u g) - V^[m] (labelBot v g)| =
            dist (S.f^[m] (stripTop O r ξ g)) (S.f^[m] (stripBot O r ξ g))) := by
  intro T B r_star O_star W hT hB hW k
  have hXG : -X ≤ G := hXH.trans hHG
  have hG_mem : G ∈ Icc (-X) G := ⟨hXG, le_rfl⟩
  have hH_mem : H ∈ Icc (-X) G := ⟨hXH, hHG⟩
  have hX_mem : -X ∈ Icc (-X) G := ⟨le_rfl, hXG⟩
  have hrG_pos : 0 < r G := hr_pos G hG_mem
  have hξG_pos : 0 < ξ G := (hξ_bounds G hG_mem).1
  have hξG_le : ξ G ≤ 1 := (hξ_bounds G hG_mem).2
  have hrH_pos : 0 < r H := hr_pos H hH_mem
  have hξH_pos : 0 < ξ H := (hξ_bounds H hH_mem).1
  have hξH_le : ξ H ≤ 1 := (hξ_bounds H hH_mem).2
  have hr_star_pos : 0 < r_star := by
    dsimp [r_star, switchRadius]
    positivity
  have hk : 0 < k := glueScale_pos hr_star_pos hsinα hrH_pos hξH_pos
  refine ⟨hk, ?_⟩
  intro S V
  -- (1) Central initial gate
  have hcentral := central_init_gate_identity (O := O) hcosX hX
    (hξ_bounds (-X) hX_mem).1 (hξ_bounds (-X) hX_mem).2 hr0 hO0 hu0 hv0
  -- (2) Strip-wide gate identity from ODE
  have hstrip := strip_gate_identity_from_ode (O := O) hXG hξ_bounds
    (fun g hg => (hr_pos g hg).le) hr0 hu0 hv0 hode
  -- (3) Switching circle and exit gate
  have hξG_Icc : ξ G ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hξG_le⟩
  have hB_eq : O_star + r_star • unitVec (G - D) = B :=
    switch_entry_B_eq hsinD.ne' hξG_Icc
  have hgateG : hT - hB = 2 * r G * ξ G := (hstrip G hG_mem).1
  have hswitch_res := switch_exit_gate_identity (T := T) hH hswitch hsinD.ne'
    hr_star_pos.le hsinα.le hgateG
  -- (4) First copy gluing
  have hξH_Icc : ξ H ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hξH_le⟩
  have hglue_bot : S.f (stripBot O r ξ H) = T :=
    first_copy_glueSimilar_bot T (stripBot O r ξ H) k hk
  have hglue_top : S.f (stripTop O r ξ H) = W :=
    first_copy_glueSimilar_top hH hξH_Icc hrH_pos.ne' hξH_pos.ne' hk
  have hgateH : labelTop X u H - labelBot v H = 2 * r H * ξ H := (hstrip H hH_mem).1
  have hglue_lab := first_copy_glue_labels hrH_pos.ne' hξH_pos.ne' hgateH hswitch_res.2.2.1
  have hVbot : V (labelBot v H) = hT := hglue_lab.1
  have hVtop : V (labelTop X u H) = hW := hglue_lab.2
  -- (5) Iterated gluing and gate identities
  have hiter_W : ∀ m : ℕ, |V^[m] hW - V^[m] hT| = dist (S.f^[m] W) (S.f^[m] T) := by
    intro m
    have hbaseW : |hW - hT| = dist T W := by
      rw [dist_comm]
      exact hswitch_res.2.2.2.2
    have h1 := glue_gate_iterate_pair S (hT := hT) (vH := labelBot v H) hbaseW m
    rw [dist_comm] at h1
    exact h1
  refine ⟨⟨hcentral.1, hcentral.2.1, hcentral.2.2.2.2⟩,
    fun g hg => ⟨(hstrip g hg).2.1, (hstrip g hg).2.2⟩,
    ⟨hB_eq, hswitch_res.2.2.1, hswitch_res.2.2.2.2⟩,
    ⟨hglue_bot, hglue_top, hVbot, hVtop⟩, ?_⟩
  intro m
  refine ⟨?_, ?_, ?_, ?_, hiter_W m, ?_⟩
  · rw [Function.iterate_succ_apply, hglue_bot]
  · rw [Function.iterate_succ_apply, hglue_top]
  · rw [Function.iterate_succ_apply, hVbot]
  · rw [Function.iterate_succ_apply, hVtop]
  · intro g hg
    have hbase : |labelTop X u g - labelBot v g| =
        dist (stripBot O r ξ g) (stripTop O r ξ g) := by
      rw [dist_comm]
      exact (hstrip g hg).2.2
    have h1 := glue_gate_iterate_pair S (hT := hT) (vH := labelBot v H) hbase m
    rw [dist_comm] at h1
    exact h1

/-! ## Section 9: Existence of the transcendental roots `X` and `α` via IVT -/

/-- Existence of the Dottie constant `X ∈ (0, 1)` solving `cos X = X`. -/
theorem exists_dottie_X : ∃ X ∈ Ioo (0 : ℝ) 1, Real.cos X = X := by
  let f : ℝ → ℝ := fun x => Real.cos x - x
  have hcont : ContinuousOn f (Icc 0 1) := by
    have : Continuous f := Real.continuous_cos.sub continuous_id
    exact this.continuousOn
  have hf0 : 0 < f 0 := by simp [f]
  have hf1 : f 1 < 0 := by
    have hcos1 : Real.cos 1 < 1 := by
      have hne : Real.cos 1 ≠ 1 := by
        intro h
        have hlt : (0 : ℝ) < 1 := zero_lt_one
        have hle : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
        have hdec := Real.strictAntiOn_cos (left_mem_Icc.mpr (by linarith [Real.pi_pos]))
          ⟨hlt.le, hle⟩ hlt
        simp at hdec
        linarith
      exact lt_of_le_of_ne (Real.cos_le_one 1) hne
    dsimp [f]
    linarith
  have hmem : (0 : ℝ) ∈ Icc (f 1) (f 0) := ⟨hf1.le, hf0.le⟩
  obtain ⟨X, hX_mem, hX_eq⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont hmem
  have hcosX : Real.cos X = X := by dsimp [f] at hX_eq; linarith
  have hX0 : 0 < X := by
    rcases hX_mem.1.eq_or_lt with rfl | hlt
    · simp at hcosX
    · exact hlt
  have hX1 : X < 1 := by
    rcases hX_mem.2.eq_or_lt with rfl | hlt
    · linarith
    · exact hlt
  exact ⟨X, ⟨hX0, hX1⟩, hcosX⟩

/-- For any `D ∈ (0, π)`, there exists `α ∈ (0, D)` solving the switching
    contact equation `α + sin α = D - sin D` (hence `0 < sin α` whenever `D ≤ π`). -/
theorem exists_switch_alpha {D : ℝ} (hD0 : 0 < D) (hDpi : D < Real.pi) :
    ∃ α ∈ Ioo (0 : ℝ) D, α + Real.sin α = D - Real.sin D := by
  let f : ℝ → ℝ := fun a => a + Real.sin a
  have hcont : ContinuousOn f (Icc 0 D) :=
    (continuous_id.add Real.continuous_sin).continuousOn
  have hsinD_pos : 0 < Real.sin D := Real.sin_pos_of_pos_of_lt_pi hD0 hDpi
  have hsinD_lt : Real.sin D < D := Real.sin_lt hD0
  have htarget_mem : D - Real.sin D ∈ Icc (f 0) (f D) := by
    constructor
    · simp only [f, Real.sin_zero, add_zero]
      linarith
    · simp only [f]
      linarith
  obtain ⟨α, hα_mem, hα_eq⟩ := intermediate_value_Icc hD0.le hcont htarget_mem
  have hα0 : 0 < α := by
    rcases hα_mem.1.eq_or_lt with rfl | hlt
    · simp only [f, Real.sin_zero, add_zero] at hα_eq
      linarith
    · exact hlt
  have hαD : α < D := by
    rcases hα_mem.2.eq_or_lt with rfl | hlt
    · simp only [f] at hα_eq
      linarith
    · exact hlt
  exact ⟨α, ⟨hα0, hαD⟩, hα_eq⟩

/-- Existence and uniqueness of the Dottie constant `X ∈ (0, 1)` solving `cos X = X`. -/
theorem existsUnique_dottie_X : ∃! X : ℝ, X ∈ Ioo (0 : ℝ) 1 ∧ Real.cos X = X := by
  obtain ⟨X, hX_mem, hcosX⟩ := exists_dottie_X
  refine ⟨X, ⟨hX_mem, hcosX⟩, ?_⟩
  rintro Y ⟨hY_mem, hcosY⟩
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  rcases lt_trichotomy Y X with hlt | rfl | hgt
  · have hdec := Real.strictAntiOn_cos ⟨hY_mem.1.le, hY_mem.2.le.trans hpi⟩
      ⟨hX_mem.1.le, hX_mem.2.le.trans hpi⟩ hlt
    linarith
  · rfl
  · have hdec := Real.strictAntiOn_cos ⟨hX_mem.1.le, hX_mem.2.le.trans hpi⟩
      ⟨hY_mem.1.le, hY_mem.2.le.trans hpi⟩ hgt
    linarith

/-- For any `D ∈ (0, π)`, there exists a unique `α ∈ (0, D)` solving
    `α + sin α = D - sin D` (hence `0 < sin α`). -/
theorem existsUnique_switch_alpha {D : ℝ} (hD0 : 0 < D) (hDpi : D < Real.pi) :
    ∃! α : ℝ, α ∈ Ioo (0 : ℝ) D ∧ α + Real.sin α = D - Real.sin D := by
  obtain ⟨α, hα_mem, hα_eq⟩ := exists_switch_alpha hD0 hDpi
  refine ⟨α, ⟨hα_mem, hα_eq⟩, ?_⟩
  rintro β ⟨hβ_mem, hβ_eq⟩
  have hstrict : StrictMonoOn (fun t : ℝ => t + Real.sin t) (Ioo 0 D) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 D) ?_ ?_
    · exact (continuous_id.add Real.continuous_sin).continuousOn
    · rw [interior_Ioo]
      intro t ht
      have hd : HasDerivAt (fun u : ℝ => u + Real.sin u) (1 + Real.cos t) t :=
        (hasDerivAt_id t).add (Real.hasDerivAt_sin t)
      rw [hd.deriv]
      have hcos_gt : -1 < Real.cos t := by
        have hlt := Real.strictAntiOn_cos ⟨ht.1.le, ht.2.le.trans hDpi.le⟩
          (right_mem_Icc.mpr Real.pi_pos.le) (ht.2.trans hDpi)
        simpa [Real.cos_pi] using hlt
      linarith
  exact hstrict.injOn hβ_mem hα_mem (by linarith)

#print axioms norm_unitVec
#print axioms norm_normalVec
#print axioms unitVec_add_sub_unitVec_sub
#print axioms flip_conj_normalVec
#print axioms stripTop_sub_stripBot
#print axioms dist_stripTop_stripBot
#print axioms central_init_top
#print axioms central_init_bot
#print axioms central_init_gate_identity
#print axioms strip_gate_identity_from_ode
#print axioms strip_gate_identity_from_log_ode
#print axioms switch_entry_B_eq
#print axioms switch_arc_angle_len
#print axioms switch_exit_vec
#print axioms switch_exit_dist
#print axioms switch_exit_gate_identity
#print axioms first_copy_glue_bot
#print axioms first_copy_glue_top
#print axioms first_copy_glueSimilar_bot
#print axioms first_copy_glueSimilar_top
#print axioms first_copy_glue_labels
#print axioms glueSimilar_fixed_point
#print axioms glueSimilar_iterate
#print axioms glueLabel_iterate
#print axioms glue_gate_iterate_pair
#print axioms chart_end_eq_fixed_label
#print axioms glue_copy_iterate_with_global_label
#print axioms full_first_copy_glue_and_gate_chain
#print axioms exists_dottie_X
#print axioms existsUnique_dottie_X
#print axioms exists_switch_alpha
#print axioms existsUnique_switch_alpha

end
end DT
