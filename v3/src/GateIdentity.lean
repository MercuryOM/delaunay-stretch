import Pull
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open Set
open scoped RealInnerProductSpace
namespace DT
noncomputable section

/-- Distance between opposing gate endpoints o + r • (c • e ± x • n) with unit normal n
    and nonnegative r, x is identically 2 * r * x. -/
theorem gate_dist_eq {o e n : P} {r c x : ℝ}
    (hn : ‖n‖ = 1) (hr : 0 ≤ r) (hx : 0 ≤ x) :
    dist (o + r • (c • e + x • n)) (o + r • (c • e - x • n)) = 2 * r * x := by
  have hsub : (o + r • (c • e + x • n)) - (o + r • (c • e - x • n)) = (2 * r * x) • n := by
    rw [add_sub_add_left_eq_sub, ← smul_sub,
      show (c • e + x • n) - (c • e - x • n) = (2 * x) • n by module,
      smul_smul]
    congr 1
    ring
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, hn, mul_one, abs_of_nonneg]
  positivity

/-- If the label difference (h_top - h_bot) and the gate-length function (2 * r * x)
    agree at the initial parameter t0 and share identical derivatives on [t0, t],
    then for every s in [t0, t], |h_top s - h_bot s| = dist (p_top s) (p_bot s).
    Does NOT assume the target identity itself. -/
theorem gate_identity_along_strip
    {p_top p_bot o e n : ℝ → P} {r c x h_top h_bot : ℝ → ℝ} {t0 t : ℝ}
    (ht : t0 ≤ t)
    (hgeom : ∀ s ∈ Icc t0 t,
      p_top s = o s + r s • (c s • e s + x s • n s) ∧
      p_bot s = o s + r s • (c s • e s - x s • n s))
    (hunit : ∀ s ∈ Icc t0 t, ‖n s‖ = 1 ∧ 0 ≤ r s ∧ 0 ≤ x s)
    (hinit : h_top t0 - h_bot t0 = 2 * r t0 * x t0)
    (hderiv : ∀ s ∈ Icc t0 t, ∃ d : ℝ,
      HasDerivAt (fun u => h_top u - h_bot u) d s ∧
      HasDerivAt (fun u => 2 * r u * x u) d s) :
    ∀ s ∈ Icc t0 t,
      h_top s - h_bot s = dist (p_top s) (p_bot s) ∧
      |h_top s - h_bot s| = dist (p_top s) (p_bot s) := by
  let f : ℝ → ℝ := fun u => (h_top u - h_bot u) - 2 * r u * x u
  have hf_deriv : ∀ u ∈ Icc t0 t, HasDerivAt f 0 u := by
    intro u hu
    obtain ⟨d, hd1, hd2⟩ := hderiv u hu
    have hsub : HasDerivAt (fun z => (h_top z - h_bot z) - 2 * r z * x z) (d - d) u :=
      hd1.sub hd2
    simpa [f] using hsub
  have hf_const : ∀ s ∈ Icc t0 t, f s = f t0 := by
    intro s hs
    have hcont : ContinuousOn f (Icc t0 t) :=
      fun u hu => (hf_deriv u hu).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ f (interior (Icc t0 t)) := by
      rw [interior_Icc]
      exact fun u hu => (hf_deriv u (Ioo_subset_Icc_self hu)).differentiableAt.differentiableWithinAt
    have hmono : MonotoneOn f (Icc t0 t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc t0 t) hcont hdiff (by
        rw [interior_Icc]
        intro u hu
        rw [(hf_deriv u (Ioo_subset_Icc_self hu)).deriv])
    have hanti : AntitoneOn f (Icc t0 t) :=
      antitoneOn_of_deriv_nonpos (convex_Icc t0 t) hcont hdiff (by
        rw [interior_Icc]
        intro u hu
        rw [(hf_deriv u (Ioo_subset_Icc_self hu)).deriv])
    exact le_antisymm (hanti ⟨le_rfl, ht⟩ hs hs.1) (hmono ⟨le_rfl, ht⟩ hs hs.1)
  intro s hs
  have hfs : f s = 0 := by
    rw [hf_const s hs]
    dsimp [f]
    linarith
  have hdiff_eq : h_top s - h_bot s = 2 * r s * x s := by
    dsimp [f] at hfs
    linarith
  obtain ⟨htop, hbot⟩ := hgeom s hs
  obtain ⟨hn, hr, hx⟩ := hunit s hs
  have hdist : dist (p_top s) (p_bot s) = 2 * r s * x s := by
    rw [htop, hbot]
    exact gate_dist_eq hn hr hx
  constructor
  · rw [hdiff_eq, hdist]
  · rw [hdiff_eq, hdist, abs_of_nonneg]
    positivity

/-- Single similarity copy preserves exact gate label-distance equality via `Similar.scale`. -/
theorem gate_copy_preserve (g : Similar) {h : P → ℝ} {p q : P}
    (hbase : |h q - h p| = dist p q)
    (hscale : |h (g.f q) - h (g.f p)| = g.k * |h q - h p|) :
    |h (g.f q) - h (g.f p)| = dist (g.f p) (g.f q) := by
  rw [hscale, hbase, g.scale]

/-- Iterated similarity copies `g.f^[m]` preserve exact gate equality for all m : ℕ
    on any `g`-invariant pool satisfying label scaling. -/
theorem gate_copy_iterate (g : Similar) {pool : Set P} {h : P → ℝ} {p q : P}
    (hclosed : ∀ z ∈ pool, g.f z ∈ pool)
    (hlabels : ∀ x ∈ pool, ∀ y ∈ pool, |h (g.f y) - h (g.f x)| = g.k * |h y - h x|)
    (hp : p ∈ pool) (hq : q ∈ pool)
    (hbase : |h q - h p| = dist p q) :
    ∀ m : ℕ, |h (g.f^[m] q) - h (g.f^[m] p)| = dist (g.f^[m] p) (g.f^[m] q) := by
  have hmem : ∀ m : ℕ, ∀ z ∈ pool, g.f^[m] z ∈ pool := by
    intro m
    induction m with
    | zero => intro z hz; exact hz
    | succ m ih =>
      intro z hz
      rw [Function.iterate_succ_apply']
      exact hclosed _ (ih z hz)
  intro m
  induction m with
  | zero => simpa using hbase
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact gate_copy_preserve g ih (hlabels _ (hmem m p hp) _ (hmem m q hq))

/-
Unproved / remaining switching-gate identities (NOT assumed above, listed separately):
1. Central initial gate (Z, C): |e(L - 2X) - (-i)| = 2 cos X = 2X = h_C - h_Z (uses cos X = X).
2. Switching exit gate (T, W): h_W - h_T = 2 r_* (D - α - sin D) = 2 r_* sin α = |W - T|
   (uses switching equation α + sin α = D - sin D and r_* = r(G) ξ(G) / sin D).
3. First copy glue S(p_b(H)) = T, S(p_t(H)) = W with compatible label shift V(h) = h_T + k*(h - v(H))
   using k = (r_* sin α) / (r(H) ξ(H)).
-/

#print axioms gate_dist_eq
#print axioms gate_identity_along_strip
#print axioms gate_copy_preserve
#print axioms gate_copy_iterate
end
end DT
