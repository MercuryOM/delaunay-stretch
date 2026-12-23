import TrigFit23

open DT.Safe23 DT.Lean17J DT.Turn DT.Path19 DT.Lean18J DelaunayLean.ExactUpper Real Set

namespace DT.Lean23A
noncomputable section

/-!
# Lean23A：`actual` 与 `outerCJ UOut` 的精确桥接与全域覆盖推论

主要结果：
1. `T_du_eq`、`T_dz_eq`、`T_dt_eq`：由 `DT.Safe23.p_val` 结合 `d_u`、`d_z`、`d_t`
   与 `DT.Path19.hasFDerivAt_P_prof`，沿三轴独立求导导出三个偏导恒等式；
2. `sin_g_eq`、`cos_g_eq`、`exactF_eq_outerCJ`：利用 `s = ±1` 的三角代换与
   `sin² + cos² = 1` 将 `exactF` 逐项化为 `outerCJ UOut`；
3. `actual_eq_outerCJ`：对任意 `sign s` 及任意实数 `u z t : ℝ`（特别包括 `Domain` 内），
   证明 `actual s u z t = outerCJ UOut a g y (P_prof a g y) (P_prof_a a g y) (P_prof_g a g y) (P_prof_y a g y)`；
4. `cj_UOut_of_actual_nonneg`：从 `(∀ s, sign s → ∀ u ∈ Domain, ∀ z ∈ Domain, ∀ t ∈ Domain, 0 ≤ actual s u z t)`
   推出 `DT.Path19.CJ UOut`。
-/

private lemma halfPi_pos : 0 < halfPi := by
  linarith [half_bounds.1]

private lemma halfPi_ne_zero : halfPi ≠ 0 := halfPi_pos.ne'

/-- 沿任意可微曲线对 `P_prof` 求导的辅助引理。 -/
private lemma hasDerivAt_P_prof_comp
    (f : ℝ → ℝ × ℝ × ℝ) (x da dg dy : ℝ)
    (hf : HasDerivAt f (da, dg, dy) x) :
    HasDerivAt (fun r => P_prof (f r).1 (f r).2.1 (f r).2.2)
      (P_prof_a (f x).1 (f x).2.1 (f x).2.2 * da +
       P_prof_g (f x).1 (f x).2.1 (f x).2.2 * dg +
       P_prof_y (f x).1 (f x).2.1 (f x).2.2 * dy) x := by
  have h := (hasFDerivAt_P_prof (f x).1 (f x).2.1 (f x).2.2).comp_hasDerivAt x hf
  simpa only [Function.comp_def, gradL_apply] using h

/-- 第一条偏导恒等式：`T (du (P s)) u z t = halfPi * P_prof_a a g y`。 -/
theorem T_du_eq (s : ℤ) (u z t : ℝ) :
    T (du (DT.Safe23.P s)) u z t =
      halfPi * P_prof_a (halfPi * u) ((s : ℝ) * halfPi * (1 - z)) (1 - 2 * t) := by
  let g : ℝ := (s : ℝ) * halfPi * (1 - z)
  let y : ℝ := 1 - 2 * t
  have hL : HasDerivAt (fun x => T (DT.Safe23.P s) x z t) (T (du (DT.Safe23.P s)) u z t) u := by
    unfold T
    exact (d_u (DT.Safe23.P s) u z t).div_const (E : ℝ)
  have hf : HasDerivAt (fun x : ℝ => (halfPi * x, g, y)) (halfPi, 0, 0) u := by
    have h1 : HasDerivAt (fun x : ℝ => halfPi * x) halfPi u := by
      simpa using (hasDerivAt_id' u).const_mul halfPi
    exact h1.prodMk ((hasDerivAt_const u g).prodMk (hasDerivAt_const u y))
  have hR : HasDerivAt (fun x => P_prof (halfPi * x) g y)
      (halfPi * P_prof_a (halfPi * u) g y) u := by
    have h := hasDerivAt_P_prof_comp (fun x => (halfPi * x, g, y)) u halfPi 0 0 hf
    exact h.congr_deriv (by ring)
  have heq : (fun x => T (DT.Safe23.P s) x z t) = fun x => P_prof (halfPi * x) g y :=
    funext fun x => p_val s x z t
  rw [heq] at hL
  exact hL.unique hR

/-- 第二条偏导恒等式：`T (dz (P s)) u z t = -s * halfPi * P_prof_g a g y`。 -/
theorem T_dz_eq (s : ℤ) (u z t : ℝ) :
    T (dz (DT.Safe23.P s)) u z t =
      -(s : ℝ) * halfPi * P_prof_g (halfPi * u) ((s : ℝ) * halfPi * (1 - z)) (1 - 2 * t) := by
  let a : ℝ := halfPi * u
  let y : ℝ := 1 - 2 * t
  have hL : HasDerivAt (fun x => T (DT.Safe23.P s) u x t) (T (dz (DT.Safe23.P s)) u z t) z := by
    unfold T
    exact (d_z (DT.Safe23.P s) u z t).div_const (E : ℝ)
  have hf : HasDerivAt (fun x : ℝ => (a, (s : ℝ) * halfPi * (1 - x), y))
      (0, -(s : ℝ) * halfPi, 0) z := by
    have h2 : HasDerivAt (fun x : ℝ => (s : ℝ) * halfPi * (1 - x))
        (-(s : ℝ) * halfPi) z := by
      exact (((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id' z)).const_mul
        ((s : ℝ) * halfPi)).congr_deriv (by ring)
    exact (hasDerivAt_const z a).prodMk (h2.prodMk (hasDerivAt_const z y))
  have hR : HasDerivAt (fun x => P_prof a ((s : ℝ) * halfPi * (1 - x)) y)
      (-(s : ℝ) * halfPi * P_prof_g a ((s : ℝ) * halfPi * (1 - z)) y) z := by
    have h := hasDerivAt_P_prof_comp
      (fun x => (a, (s : ℝ) * halfPi * (1 - x), y)) z 0 (-(s : ℝ) * halfPi) 0 hf
    exact h.congr_deriv (by ring)
  have heq : (fun x => T (DT.Safe23.P s) u x t) = fun x => P_prof a ((s : ℝ) * halfPi * (1 - x)) y :=
    funext fun x => p_val s u x t
  rw [heq] at hL
  exact hL.unique hR

/-- 第三条偏导恒等式：`-T (dt (P s)) u z t / 2 = P_prof_y a g y`。 -/
theorem T_dt_eq (s : ℤ) (u z t : ℝ) :
    -T (dt (DT.Safe23.P s)) u z t / 2 =
      P_prof_y (halfPi * u) ((s : ℝ) * halfPi * (1 - z)) (1 - 2 * t) := by
  let a : ℝ := halfPi * u
  let g : ℝ := (s : ℝ) * halfPi * (1 - z)
  have hL : HasDerivAt (fun x => T (DT.Safe23.P s) u z x) (T (dt (DT.Safe23.P s)) u z t) t := by
    unfold T
    exact (d_t (DT.Safe23.P s) u z t).div_const (E : ℝ)
  have hf : HasDerivAt (fun x : ℝ => (a, g, 1 - 2 * x)) (0, 0, -2) t := by
    have h3 : HasDerivAt (fun x : ℝ => 1 - 2 * x) (-2) t := by
      exact ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).const_mul 2)).congr_deriv
        (by ring)
    exact (hasDerivAt_const t a).prodMk ((hasDerivAt_const t g).prodMk h3)
  have hR : HasDerivAt (fun x => P_prof a g (1 - 2 * x))
      (-2 * P_prof_y a g (1 - 2 * t)) t := by
    have h := hasDerivAt_P_prof_comp (fun x => (a, g, 1 - 2 * x)) t 0 0 (-2) hf
    exact h.congr_deriv (by ring)
  have heq : (fun x => T (DT.Safe23.P s) u z x) = fun x => P_prof a g (1 - 2 * x) :=
    funext fun x => p_val s u z x
  rw [heq] at hL
  have hdt := hL.unique hR
  linarith

/-- `s = ±1` 时的正弦代换。 -/
lemma sin_g_eq {s : ℤ} (sg : DT.Safe23.sign s) (z : ℝ) :
    sin ((s : ℝ) * halfPi * (1 - z)) = (s : ℝ) * cos (halfPi * z) := by
  have heq : halfPi * (1 - z) = π / 2 - halfPi * z := by
    unfold halfPi; ring
  rcases sg with rfl | rfl
  · simp [heq, Real.sin_pi_div_two_sub]
  · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, heq]
    rw [Real.sin_neg, Real.sin_pi_div_two_sub]

/-- `s = ±1` 时的余弦代换。 -/
lemma cos_g_eq {s : ℤ} (sg : DT.Safe23.sign s) (z : ℝ) :
    cos ((s : ℝ) * halfPi * (1 - z)) = sin (halfPi * z) := by
  have heq : halfPi * (1 - z) = π / 2 - halfPi * z := by
    unfold halfPi; ring
  rcases sg with rfl | rfl
  · simp [heq, Real.cos_pi_div_two_sub]
  · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, heq]
    rw [Real.cos_neg, Real.cos_pi_div_two_sub]

/-- 任意实数参数下，`exactF` 与 `outerCJ UOut` 的逐项代数恒等式。 -/
theorem exactF_eq_outerCJ (s : ℤ) (sg : DT.Safe23.sign s) (u z t p Pa Pg Py : ℝ) :
    exactF (s : ℝ) u z t p (halfPi * Pa) (-(s : ℝ) * halfPi * Pg) Py =
      outerCJ UOut (halfPi * u) ((s : ℝ) * halfPi * (1 - z)) (1 - 2 * t) p Pa Pg Py := by
  unfold exactF form outerCJ outerB outerW
  rw [sin_g_eq sg z, cos_g_eq sg z]
  have hp : halfPi ≠ 0 := halfPi_ne_zero
  have hsc : sin (halfPi * u) ^ 2 + cos (halfPi * u) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (halfPi * u)
  rcases sg with rfl | rfl
  · simp only [Int.cast_one, one_mul, neg_one_mul]
    field_simp [hp]
    linear_combination
      sin (halfPi * z) * outerV (1 - 2 * t) p Py * hsc
  · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_neg]
    field_simp [hp]
    linear_combination
      sin (halfPi * z) * outerV (1 - 2 * t) p Py * hsc

/-- 主定理：`actual s u z t` 等于 `outerCJ UOut` 在 `(a, g, y)` 与 `P_prof` 及其三偏导处的取值。 -/
theorem actual_eq_outerCJ (s : ℤ) (sg : DT.Safe23.sign s) (u z t : ℝ) :
    actual s u z t =
      outerCJ UOut (halfPi * u) ((s : ℝ) * halfPi * (1 - z)) (1 - 2 * t)
        (P_prof (halfPi * u) ((s : ℝ) * halfPi * (1 - z)) (1 - 2 * t))
        (P_prof_a (halfPi * u) ((s : ℝ) * halfPi * (1 - z)) (1 - 2 * t))
        (P_prof_g (halfPi * u) ((s : ℝ) * halfPi * (1 - z)) (1 - 2 * t))
        (P_prof_y (halfPi * u) ((s : ℝ) * halfPi * (1 - z)) (1 - 2 * t)) := by
  unfold actual
  rw [p_val, T_du_eq, T_dz_eq, T_dt_eq]
  exact exactF_eq_outerCJ s sg u z t _ _ _ _

/-- 全域覆盖推论：若 `actual` 在 `s = ±1` 与 `Domain³` 上处处非负，则 `CJ UOut` 成立。 -/
theorem cj_UOut_of_actual_nonneg
    (h : ∀ s : ℤ, DT.Safe23.sign s →
      ∀ u ∈ Domain, ∀ z ∈ Domain, ∀ t ∈ Domain, 0 ≤ actual s u z t) :
    CJ UOut := by
  intro a ha g hg y hy
  have hp : 0 < halfPi := halfPi_pos
  have hp_eq : halfPi = π / 2 := rfl
  let u : ℝ := a / halfPi
  let t : ℝ := (1 - y) / 2
  have hu : u ∈ Domain := by
    refine ⟨div_nonneg ha.1 hp.le, ?_⟩
    rw [div_le_one hp, hp_eq]
    exact ha.2
  have ht : t ∈ Domain := by
    constructor <;> dsimp [t] <;> linarith [hy.1, hy.2]
  have hau : halfPi * u = a := mul_div_cancel₀ a hp.ne'
  have hyt : 1 - 2 * t = y := by dsimp [t]; ring
  by_cases hg0 : 0 ≤ g
  · let z : ℝ := 1 - g / halfPi
    have hz : z ∈ Domain := by
      have h0 : 0 ≤ g / halfPi := div_nonneg hg0 hp.le
      have h1 : g / halfPi ≤ 1 := by rw [div_le_one hp, hp_eq]; exact hg.2
      exact ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
    have hgz : ((1 : ℤ) : ℝ) * halfPi * (1 - z) = g := by
      dsimp [z]
      simp only [Int.cast_one, one_mul, sub_sub_cancel]
      exact mul_div_cancel₀ g hp.ne'
    have h0 := h 1 (Or.inl rfl) u hu z hz t ht
    rw [actual_eq_outerCJ 1 (Or.inl rfl) u z t, hau, hgz, hyt] at h0
    exact h0
  · let z : ℝ := 1 + g / halfPi
    have hz : z ∈ Domain := by
      have h0 : -1 ≤ g / halfPi := by
        rw [le_div_iff₀ hp, hp_eq]
        linarith [hg.1]
      have h1 : g / halfPi ≤ 0 := div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hg0) hp.le
      exact ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
    have hgz : ((-1 : ℤ) : ℝ) * halfPi * (1 - z) = g := by
      dsimp [z]
      simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      field_simp [hp.ne']
      ring
    have h0 := h (-1) (Or.inr rfl) u hu z hz t ht
    rw [actual_eq_outerCJ (-1) (Or.inr rfl) u z t, hau, hgz, hyt] at h0
    exact h0

#print axioms T_du_eq
#print axioms T_dz_eq
#print axioms T_dt_eq
#print axioms exactF_eq_outerCJ
#print axioms actual_eq_outerCJ
#print axioms cj_UOut_of_actual_nonneg

end
end DT.Lean23A
