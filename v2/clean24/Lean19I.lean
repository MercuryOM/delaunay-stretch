import PathBase

/-!
# Lean19I：外层势函数 `B_prof` 沿固定 `(θ, Z)` 的单调性归约

本模块对照 `work/Audit03/source/paste/外层数值检验.md` 第 3 节式 (1)，
将外层势函数 `B_prof U` 沿固定相位 `θ` 与高度不变量 `Z` 的单调性
（`pathF U (B_prof U) θ Z a ≤ pathF U (B_prof U) θ Z b`，内部情况 `0 < a ≤ b ≤ π/2`）
严格化归为原稿中实际导数 `J`（以及乘以 `C = cos g > 0` 后的 `C J`）的点值非负不等式。

主要内容：
1. `gradL` 与一般三元可微函数 `P : ℝ → ℝ → ℝ → ℝ` 的链式法则 `hasDerivAt_pathF_of_hasFDerivAt`；
2. 真实 `P_prof` 的三个偏导 `P_prof_a`、`P_prof_g`、`P_prof_y`（其中 `P_prof_a` 直接接回
   `DT.Turn.tensor dT`）及无条件全微分定理 `hasFDerivAt_P_prof`；
3. `outerW`、`outerV`、`outerN`、`outerB`、`outerCJ`、`outerJ` 与 `外层数值检验.md` 式 (1)
   完全逐项一致，并证毕 `hasDerivAt_ht` 与 `hasDerivAt_pathF_B_prof`；
4. 内部情形 `0 < a ≤ b ≤ π/2` 的单调性归约定理（一般 `HasFDerivAt` 版、真实 `B_prof` 的
   开区间版、闭盒版、`goodArc` 端点版与 `J` 版）。
-/

open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper

namespace DT.Path19
noncomputable section

/-! ## 1. 三元偏导线性泛函与 `外层数值检验.md` 式 (1) 的量 -/

/-- 将三个偏导数 `(Pa, Pg, Py)` 组装为 `ℝ × ℝ × ℝ →L[ℝ] ℝ`。 -/
def gradL (Pa Pg Py : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  Pa • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
  Pg • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
  Py • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

@[simp]
theorem gradL_apply (Pa Pg Py da dg dy : ℝ) :
    gradL Pa Pg Py (da, dg, dy) = Pa * da + Pg * dg + Py * dy := by
  simp [gradL]

/-- `w = 1 - y²`。 -/
def outerW (y : ℝ) : ℝ := 1 - y ^ 2

/-- `V = 2 y P - w P_y`。 -/
def outerV (y P Py : ℝ) : ℝ := 2 * y * P - outerW y * Py

/-- `N = P + (1 + y) P_y`。 -/
def outerN (y P Py : ℝ) : ℝ := P + (1 + y) * Py

/-- `B = U + sin g - sin g · V`。 -/
def outerB (U g y P Py : ℝ) : ℝ := U + sin g - sin g * outerV y P Py

/-- `外层数值检验.md` 式 (1) 右端 `C J`。 -/
def outerCJ (U a g y P Pa Pg Py : ℝ) : ℝ :=
  let x := sin a
  let c := cos a
  let C := cos g
  let w := outerW y
  let V := outerV y P Py
  let N := outerN y P Py
  let B := outerB U g y P Py
  x * (1 - c * y) * B +
    C * (-x ^ 2 + c * (1 - y) ^ 2 * N + c * (1 - c) * V + x * w * (Pa - c * Pg))

/-- 与 `identities.py` 一致的 `1 - c y = c (1 - y) + (1 - c)` 分解形式。 -/
theorem outerCJ_eq_decomp (U a g y P Pa Pg Py : ℝ) :
    outerCJ U a g y P Pa Pg Py =
      sin a * (cos a * (1 - y) + (1 - cos a)) * outerB U g y P Py +
        cos g * (-(sin a) ^ 2 + cos a * (1 - y) ^ 2 * outerN y P Py +
          cos a * (1 - cos a) * outerV y P Py +
          sin a * outerW y * (Pa - cos a * Pg)) := by
  unfold outerCJ
  ring

/-- 实际沿途导数 `J = (C J) / C`。 -/
def outerJ (U a g y P Pa Pg Py : ℝ) : ℝ :=
  outerCJ U a g y P Pa Pg Py / cos g

theorem cos_mul_outerJ (U a g y P Pa Pg Py : ℝ) (hC : cos g ≠ 0) :
    cos g * outerJ U a g y P Pa Pg Py = outerCJ U a g y P Pa Pg Py := by
  unfold outerJ
  exact mul_div_cancel₀ _ hC

theorem outerCJ_nonneg_iff_outerJ_nonneg (U a g y P Pa Pg Py : ℝ) (hC : 0 < cos g) :
    0 ≤ outerCJ U a g y P Pa Pg Py ↔ 0 ≤ outerJ U a g y P Pa Pg Py := by
  unfold outerJ
  exact ⟨fun h => div_nonneg h hC.le, fun h => (div_nonneg_iff.mp h).elim (fun h1 => h1.1) (fun h2 => by linarith)⟩

/-! ## 2. 固定 `(θ, Z)` 时 `phase` 与 `ht` 的导数公式 -/

theorem hasDerivAt_phase (θ t : ℝ) : HasDerivAt (phase θ) (-cos t) t := by
  unfold phase
  exact ((hasDerivAt_const t θ).sub (hasDerivAt_sin t)).congr_deriv (by ring)

/-- `x C dy/da = x S (1 - c y) + C c (c - y)` 的精确 `HasDerivAt` 形式。 -/
theorem hasDerivAt_ht (θ Z t : ℝ) (hden : sin t * cos (phase θ t) ≠ 0) :
    HasDerivAt (ht θ Z)
      ((sin t * sin (phase θ t) * (1 - cos t * ht θ Z t) +
          cos t * cos (phase θ t) * (cos t - ht θ Z t)) /
        (sin t * cos (phase θ t))) t := by
  have hgp : HasDerivAt (phase θ) (-cos t) t := hasDerivAt_phase θ t
  have hsing : HasDerivAt (fun s => sin (phase θ s)) (cos (phase θ t) * -cos t) t := hgp.sin
  have hcosg : HasDerivAt (fun s => cos (phase θ s)) (-sin (phase θ t) * -cos t) t := hgp.cos
  have hnum : HasDerivAt (fun s => Z - cos s * sin (phase θ s))
      (sin t * sin (phase θ t) + cos t ^ 2 * cos (phase θ t)) t := by
    have hmul := (hasDerivAt_cos t).mul hsing
    exact ((hasDerivAt_const t Z).sub hmul).congr_deriv (by ring)
  have hden' : HasDerivAt (fun s => sin s * cos (phase θ s))
      (cos t * cos (phase θ t) + sin t * cos t * sin (phase θ t)) t := by
    exact ((hasDerivAt_sin t).mul hcosg).congr_deriv (by ring)
  have hdiv : HasDerivAt (ht θ Z)
      (((sin t * sin (phase θ t) + cos t ^ 2 * cos (phase θ t)) * (sin t * cos (phase θ t)) -
          (Z - cos t * sin (phase θ t)) *
            (cos t * cos (phase θ t) + sin t * cos t * sin (phase θ t))) /
        (sin t * cos (phase θ t)) ^ 2) t := by
    unfold ht
    exact hnum.div hden' hden
  have hsin : sin t ≠ 0 := left_ne_zero_of_mul hden
  have hcos : cos (phase θ t) ≠ 0 := right_ne_zero_of_mul hden
  refine hdiv.congr_deriv ?_
  unfold ht
  field_simp [hsin, hcos]
  ring

private theorem outer_alg_id (U x c S C y p Pa Pg Py : ℝ)
    (hx : x ≠ 0) (hC : C ≠ 0) (htrig : x ^ 2 + c ^ 2 = 1) (htrigg : S ^ 2 + C ^ 2 = 1) :
    let T := x * S * (1 - c * y) + C * c * (c - y)
    (-1 - U * (-x * C + c * (-S * -c))) +
      (c * (y * (1 + U * S) + (1 - y ^ 2) * p) +
        x * ((T / (x * C)) * (1 + U * S) + y * (U * (C * -c)) +
          (-2 * y * (T / (x * C))) * p + (1 - y ^ 2) * (Pa + Pg * (-c) + Py * (T / (x * C))))) =
      (x * (1 - c * y) * (U + S - S * (2 * y * p - (1 - y ^ 2) * Py)) +
        C * (-x ^ 2 + c * (1 - y) ^ 2 * (p + (1 + y) * Py) +
          c * (1 - c) * (2 * y * p - (1 - y ^ 2) * Py) +
          x * (1 - y ^ 2) * (Pa - c * Pg))) / C := by
  intro T
  field_simp [hx, hC]
  dsimp [T]
  linear_combination U * x * (1 - c * y) * htrigg + C * htrig

/-! ## 3. 一般三元可微函数 `P` 下的 `F_K` 沿途导数公式 -/

private lemma hasDerivAt_comp_triple {f : ℝ × ℝ × ℝ → ℝ} {g y : ℝ → ℝ}
    {Pa Pg Py g' y' t : ℝ}
    (hf : HasFDerivAt f (gradL Pa Pg Py) (t, g t, y t))
    (hg : HasDerivAt g g' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s => f (s, g s, y s)) (Pa + Pg * g' + Py * y') t := by
  have hc : HasDerivAt (fun s => (s, g s, y s)) (1, g', y') t :=
    (hasDerivAt_id t).prodMk (hg.prodMk hy)
  have h := hf.comp_hasDerivAt t hc
  exact h.congr_deriv (by simp [gradL_apply])

/-- 由三元 `P` 在真实输入 `(t, phase θ t, ht θ Z t)` 处的明确 `HasFDerivAt`，
    导出 `pathF` 的精确导数 `outerJ`。 -/
theorem hasDerivAt_pathF_of_hasFDerivAt
    (U : ℝ) (P : ℝ → ℝ → ℝ → ℝ) (θ Z t Pa Pg Py : ℝ)
    (hden : sin t * cos (phase θ t) ≠ 0)
    (hP : HasFDerivAt (fun p : ℝ × ℝ × ℝ => P p.1 p.2.1 p.2.2)
      (gradL Pa Pg Py) (t, phase θ t, ht θ Z t)) :
    HasDerivAt
      (pathF U (fun a g y => y * (1 + U * sin g) + (1 - y ^ 2) * P a g y) θ Z)
      (outerJ U t (phase θ t) (ht θ Z t) (P t (phase θ t) (ht θ Z t)) Pa Pg Py) t := by
  have hC : cos (phase θ t) ≠ 0 := right_ne_zero_of_mul hden
  have hgp : HasDerivAt (phase θ) (-cos t) t := hasDerivAt_phase θ t
  have hyp : HasDerivAt (ht θ Z)
      ((sin t * sin (phase θ t) * (1 - cos t * ht θ Z t) +
          cos t * cos (phase θ t) * (cos t - ht θ Z t)) /
        (sin t * cos (phase θ t))) t := hasDerivAt_ht θ Z t hden
  have hP_comp := hasDerivAt_comp_triple hP hgp hyp
  have h1 : HasDerivAt (fun s => 1 + U * sin (phase θ s))
      (U * (cos (phase θ t) * -cos t)) t := by
    have hsin : HasDerivAt (fun s => U * sin (phase θ s)) (U * (cos (phase θ t) * -cos t)) t :=
      hgp.sin.const_mul U
    exact ((hasDerivAt_const t (1 : ℝ)).add hsin).congr_deriv (zero_add _)
  have hterm1 := hyp.mul h1
  have h2 : HasDerivAt (fun s => 1 - ht θ Z s ^ 2)
      (-2 * ht θ Z t * ((sin t * sin (phase θ t) * (1 - cos t * ht θ Z t) +
          cos t * cos (phase θ t) * (cos t - ht θ Z t)) /
        (sin t * cos (phase θ t)))) t := by
    exact ((hasDerivAt_const t (1 : ℝ)).sub (hyp.pow 2)).congr_deriv (by ring)
  have hterm2 := h2.mul hP_comp
  have hK := hterm1.add hterm2
  have hF1 : HasDerivAt (fun s => -s - U * cos s * cos (phase θ s))
      (-1 - U * (-sin t * cos (phase θ t) + cos t * (-sin (phase θ t) * -cos t))) t := by
    have hmul := ((hasDerivAt_cos t).const_mul U).mul hgp.cos
    exact ((hasDerivAt_id t).neg.sub hmul).congr_deriv (by ring)
  have hF2 := (hasDerivAt_sin t).mul hK
  have hF := hF1.add hF2
  have hF' : HasDerivAt
      (pathF U (fun a g y => y * (1 + U * sin g) + (1 - y ^ 2) * P a g y) θ Z) _ t := hF
  refine hF'.congr_deriv ?_
  have h := outer_alg_id U (sin t) (cos t) (sin (phase θ t)) (cos (phase θ t))
    (ht θ Z t) (P t (phase θ t) (ht θ Z t)) Pa Pg Py
    (left_ne_zero_of_mul hden) hC (Real.sin_sq_add_cos_sq t) (Real.sin_sq_add_cos_sq (phase θ t))
  simp only [outerJ, outerCJ, outerW, outerV, outerN, outerB, Pi.add_apply, Pi.mul_apply] at h ⊢
  rw [← h]
  ring

/-! ## 4. 真实 `P_prof` 的三个偏导与无条件 `HasFDerivAt` -/

/-- `P_prof` 对 `a` 的偏导（直接与 `DT.Turn.tensor dT` 相同，差系数 `-1/(π/2)`）。 -/
def P_prof_a (a g y : ℝ) : ℝ :=
  -(1 / (π / 2)) * tensor dT (1 - a / (π / 2)) (g / (π / 2)) y

/-- `P_prof` 对 `g` 的偏导。 -/
def P_prof_g (a g y : ℝ) : ℝ :=
  (1 / (π / 2)) *
    ∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
      ((profCoefAt i j k : ℝ) / (Data.profDen : ℝ)) *
        chebT i (1 - a / (π / 2)) * dT j (g / (π / 2)) * chebT k y

/-- `P_prof` 对 `y` 的偏导。 -/
def P_prof_y (a g y : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
    ((profCoefAt i j k : ℝ) / (Data.profDen : ℝ)) *
      chebT i (1 - a / (π / 2)) * chebT j (g / (π / 2)) * dT k y

/-- 展开形式：与 `P_prof_g`、`P_prof_y` 保持完全对称。 -/
theorem P_prof_a_eq_sum (a g y : ℝ) :
    P_prof_a a g y =
      -(1 / (π / 2)) *
        ∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
          ((profCoefAt i j k : ℝ) / (Data.profDen : ℝ)) *
            dT i (1 - a / (π / 2)) * chebT j (g / (π / 2)) * chebT k y := rfl

private lemma hasFDerivAt_proj1 (a g y : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.1) (gradL 1 0 0) (a, g, y) := by
  have hp := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt (x := (a, g, y))
  refine hp.congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨da, dg, dy⟩; simp [gradL_apply]

private lemma hasFDerivAt_proj2 (a g y : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.1) (gradL 0 1 0) (a, g, y) := by
  have hp := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt (x := (a, g, y))
  refine hp.congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨da, dg, dy⟩; simp [gradL_apply]

private lemma hasFDerivAt_proj3 (a g y : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2) (gradL 0 0 1) (a, g, y) := by
  have hp := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt (x := (a, g, y))
  refine hp.congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨da, dg, dy⟩; simp [gradL_apply]

private lemma hasFDerivAt_comp_cheb (n : ℕ) (f : ℝ × ℝ × ℝ → ℝ)
    (a g y Pa Pg Py : ℝ)
    (hf : HasFDerivAt f (gradL Pa Pg Py) (a, g, y)) :
    HasFDerivAt (fun p : ℝ × ℝ × ℝ => chebT n (f p))
      (gradL (dT n (f (a, g, y)) * Pa) (dT n (f (a, g, y)) * Pg) (dT n (f (a, g, y)) * Py))
      (a, g, y) := by
  have hc : HasFDerivAt (fun p : ℝ × ℝ × ℝ => chebT n (f p))
      (dT n (f (a, g, y)) • gradL Pa Pg Py) (a, g, y) :=
    (deriv_t n (f (a, g, y))).comp_hasFDerivAt (a, g, y) hf
  refine hc.congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨da, dg, dy⟩
  simp [gradL_apply]; ring

private lemma hasFDerivAt_cheb_term (c L a g y : ℝ) (i j k : ℕ) :
    HasFDerivAt
      (fun p : ℝ × ℝ × ℝ => c * chebT i (1 - p.1 / L) * chebT j (p.2.1 / L) * chebT k p.2.2)
      (gradL
        (c * (-(1 / L) * dT i (1 - a / L)) * chebT j (g / L) * chebT k y)
        (c * chebT i (1 - a / L) * ((1 / L) * dT j (g / L)) * chebT k y)
        (c * chebT i (1 - a / L) * chebT j (g / L) * dT k y))
      (a, g, y) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => 1 - p.1 / L) (gradL (-(1 / L)) 0 0) (a, g, y) := by
    have hp := ((hasFDerivAt_const (1 : ℝ) (a, g, y)).sub ((hasFDerivAt_proj1 a g y).mul_const L⁻¹))
    refine hp.congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨da, dg, dy⟩; simp [gradL_apply, div_eq_mul_inv]
  have h2 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.1 / L) (gradL 0 (1 / L) 0) (a, g, y) := by
    have hp := (hasFDerivAt_proj2 a g y).mul_const L⁻¹
    refine hp.congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨da, dg, dy⟩; simp [gradL_apply, div_eq_mul_inv]
  have h3 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2) (gradL 0 0 1) (a, g, y) :=
    hasFDerivAt_proj3 a g y
  have hti := hasFDerivAt_comp_cheb i (fun p => 1 - p.1 / L) a g y (-(1 / L)) 0 0 h1
  have htj := hasFDerivAt_comp_cheb j (fun p => p.2.1 / L) a g y 0 (1 / L) 0 h2
  have htk := hasFDerivAt_comp_cheb k (fun p => p.2.2) a g y 0 0 1 h3
  have hterm := ((hti.const_mul c).mul htj).mul htk
  refine hterm.congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨da, dg, dy⟩
  simp [gradL_apply]; ring

private lemma sum_gradL {α : Type*} (s : Finset α) (f g h : α → ℝ) :
    (∑ i ∈ s, gradL (f i) (g i) (h i)) =
      gradL (∑ i ∈ s, f i) (∑ i ∈ s, g i) (∑ i ∈ s, h i) := by
  classical
  induction s using Finset.induction_on with
  | empty => apply ContinuousLinearMap.ext; rintro ⟨da, dg, dy⟩; simp [gradL_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ih]
    apply ContinuousLinearMap.ext; rintro ⟨da, dg, dy⟩; simp [gradL_apply]; ring

private theorem hasFDerivAt_triple_cheb (n : ℕ) (coef : ℕ → ℕ → ℕ → ℝ) (L a g y : ℝ) :
    HasFDerivAt
      (fun p : ℝ × ℝ × ℝ =>
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
          coef i j k * chebT i (1 - p.1 / L) * chebT j (p.2.1 / L) * chebT k p.2.2)
      (gradL
        (-(1 / L) * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
          coef i j k * dT i (1 - a / L) * chebT j (g / L) * chebT k y)
        ((1 / L) * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
          coef i j k * chebT i (1 - a / L) * dT j (g / L) * chebT k y)
        (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
          coef i j k * chebT i (1 - a / L) * chebT j (g / L) * dT k y))
      (a, g, y) := by
  have hsum : HasFDerivAt
      (fun p : ℝ × ℝ × ℝ =>
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
          coef i j k * chebT i (1 - p.1 / L) * chebT j (p.2.1 / L) * chebT k p.2.2)
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
        gradL
          (coef i j k * (-(1 / L) * dT i (1 - a / L)) * chebT j (g / L) * chebT k y)
          (coef i j k * chebT i (1 - a / L) * ((1 / L) * dT j (g / L)) * chebT k y)
          (coef i j k * chebT i (1 - a / L) * chebT j (g / L) * dT k y))
      (a, g, y) := by
    apply HasFDerivAt.fun_sum; intro i _
    apply HasFDerivAt.fun_sum; intro j _
    apply HasFDerivAt.fun_sum; intro k _
    exact hasFDerivAt_cheb_term (coef i j k) L a g y i j k
  refine hsum.congr_fderiv ?_
  simp only [sum_gradL]
  congr 1
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    ring
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    ring

/-- 真实三元输入下的 `P_prof` 无条件全微分定理（由 `DT.Turn.deriv_t` 直接推导）。 -/
theorem hasFDerivAt_P_prof (a g y : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ × ℝ => P_prof p.1 p.2.1 p.2.2)
      (gradL (P_prof_a a g y) (P_prof_g a g y) (P_prof_y a g y)) (a, g, y) :=
  hasFDerivAt_triple_cheb 10 (fun i j k => (profCoefAt i j k : ℝ) / (Data.profDen : ℝ)) (π / 2) a g y

/-- 真实 `B_prof U` 沿固定 `(θ, Z)` 的精确沿途导数定理（无任何未证偏导假设）。 -/
theorem hasDerivAt_pathF_B_prof (U θ Z t : ℝ) (hden : sin t * cos (phase θ t) ≠ 0) :
    HasDerivAt (pathF U (B_prof U) θ Z)
      (outerJ U t (phase θ t) (ht θ Z t)
        (P_prof t (phase θ t) (ht θ Z t))
        (P_prof_a t (phase θ t) (ht θ Z t))
        (P_prof_g t (phase θ t) (ht θ Z t))
        (P_prof_y t (phase θ t) (ht θ Z t))) t := by
  exact hasDerivAt_pathF_of_hasFDerivAt U P_prof θ Z t
    (P_prof_a t (phase θ t) (ht θ Z t))
    (P_prof_g t (phase θ t) (ht θ Z t))
    (P_prof_y t (phase θ t) (ht θ Z t))
    hden (hasFDerivAt_P_prof t (phase θ t) (ht θ Z t))

/-! ## 5. 内部情形 `0 < a ≤ b ≤ π/2` 的单调性归约定理 -/

/-- `0 ≤ a ≤ b ≤ π/2` 时，由端点 `phase θ a < π/2` 和 `-(π/2) < phase θ b`
    自动得到整段 `Icc a b` 上 `phase θ t ∈ Ioo (-(π/2)) (π/2)`。 -/
theorem phase_mem_Ioo_of_ends {θ a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π / 2)
    (ha : phase θ a < π / 2) (hb' : -(π / 2) < phase θ b) :
    ∀ t ∈ Icc a b, phase θ t ∈ Ioo (-(π / 2)) (π / 2) := by
  intro t hm
  have h1 : sin a ≤ sin t :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (hm.2.trans hb) hm.1
  have h2 : sin t ≤ sin b :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [ha0, hm.1, pi_pos]) hb hm.2
  unfold phase at *
  exact ⟨by linarith, by linarith⟩

/-- 内部通用单调性归约：给定任意三元 `P` 及其在 `Icc a b` 上每个真实点处的明确 `HasFDerivAt`，
    `pathF` 在 `Icc a b` 上非减可完全归约为 `Ioo a b` 上的点值不等式 `0 ≤ outerCJ`。 -/
theorem pathF_mono_of_hasFDerivAt
    {U θ Z a b : ℝ} {P : ℝ → ℝ → ℝ → ℝ} {Pa Pg Py : ℝ → ℝ → ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ π / 2)
    (hphase : ∀ t ∈ Icc a b, phase θ t ∈ Ioo (-(π / 2)) (π / 2))
    (hP : ∀ t ∈ Icc a b,
      HasFDerivAt (fun p : ℝ × ℝ × ℝ => P p.1 p.2.1 p.2.2)
        (gradL (Pa t (phase θ t) (ht θ Z t)) (Pg t (phase θ t) (ht θ Z t))
          (Py t (phase θ t) (ht θ Z t)))
        (t, phase θ t, ht θ Z t))
    (hCJ : ∀ t ∈ Ioo a b,
      0 ≤ outerCJ U t (phase θ t) (ht θ Z t)
        (P t (phase θ t) (ht θ Z t))
        (Pa t (phase θ t) (ht θ Z t))
        (Pg t (phase θ t) (ht θ Z t))
        (Py t (phase θ t) (ht θ Z t))) :
    pathF U (fun s g y => y * (1 + U * sin g) + (1 - y ^ 2) * P s g y) θ Z a ≤
      pathF U (fun s g y => y * (1 + U * sin g) + (1 - y ^ 2) * P s g y) θ Z b := by
  have hcos_pos : ∀ t ∈ Icc a b, 0 < cos (phase θ t) := fun t hm =>
    Real.cos_pos_of_mem_Ioo (hphase t hm)
  have hsin_pos : ∀ t ∈ Icc a b, 0 < sin t := fun t hm =>
    Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le ha hm.1) (by linarith [hm.2, hb, pi_pos])
  have hden : ∀ t ∈ Icc a b, sin t * cos (phase θ t) ≠ 0 := fun t hm =>
    (mul_pos (hsin_pos t hm) (hcos_pos t hm)).ne'
  have hderiv : ∀ t ∈ Icc a b,
      HasDerivAt
        (pathF U (fun s g y => y * (1 + U * sin g) + (1 - y ^ 2) * P s g y) θ Z)
        (outerJ U t (phase θ t) (ht θ Z t)
          (P t (phase θ t) (ht θ Z t))
          (Pa t (phase θ t) (ht θ Z t))
          (Pg t (phase θ t) (ht θ Z t))
          (Py t (phase θ t) (ht θ Z t))) t := fun t hm =>
    hasDerivAt_pathF_of_hasFDerivAt U P θ Z t _ _ _ (hden t hm) (hP t hm)
  have hmono : MonotoneOn
      (pathF U (fun s g y => y * (1 + U * sin g) + (1 - y ^ 2) * P s g y) θ Z) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun t hm => (hderiv t hm).continuousAt.continuousWithinAt
    · exact fun t hm => (hderiv t (interior_subset hm)).differentiableAt.differentiableWithinAt
    · intro t hm
      have hm' : t ∈ Ioo a b := by simpa [interior_Icc] using hm
      have hm_cc : t ∈ Icc a b := interior_subset hm
      rw [(hderiv t hm_cc).deriv]
      exact (outerCJ_nonneg_iff_outerJ_nonneg U t (phase θ t) (ht θ Z t) _ _ _ _
        (hcos_pos t hm_cc)).mp (hCJ t hm')
  exact hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- 真实 `B_prof U` 的单调性归约（开区间点值 `C J ≥ 0` 版）。 -/
theorem pathF_B_mono_of_CJ_on_Ioo
    {U θ Z a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ π / 2)
    (hphase : ∀ t ∈ Icc a b, phase θ t ∈ Ioo (-(π / 2)) (π / 2))
    (hCJ : ∀ t ∈ Ioo a b,
      0 ≤ outerCJ U t (phase θ t) (ht θ Z t)
        (P_prof t (phase θ t) (ht θ Z t))
        (P_prof_a t (phase θ t) (ht θ Z t))
        (P_prof_g t (phase θ t) (ht θ Z t))
        (P_prof_y t (phase θ t) (ht θ Z t))) :
    pathF U (B_prof U) θ Z a ≤ pathF U (B_prof U) θ Z b :=
  pathF_mono_of_hasFDerivAt ha hab hb hphase
    (fun t _ => hasFDerivAt_P_prof t (phase θ t) (ht θ Z t)) hCJ

/-- 真实 `B_prof U` 的单调性归约（`外层数值检验.md` 第 3 节闭盒 `C J ≥ 0` 版）。 -/
theorem pathF_B_mono_of_CJ_box
    {U θ Z a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ π / 2)
    (hphase : ∀ t ∈ Icc a b, phase θ t ∈ Ioo (-(π / 2)) (π / 2))
    (hy : ∀ t ∈ Ioo a b, |ht θ Z t| ≤ 1)
    (hCJ : ∀ t ∈ Icc (0 : ℝ) (π / 2), ∀ g ∈ Icc (-(π / 2)) (π / 2), ∀ y ∈ Icc (-1 : ℝ) 1,
      0 ≤ outerCJ U t g y (P_prof t g y) (P_prof_a t g y) (P_prof_g t g y) (P_prof_y t g y)) :
    pathF U (B_prof U) θ Z a ≤ pathF U (B_prof U) θ Z b := by
  refine pathF_B_mono_of_CJ_on_Ioo ha hab hb hphase ?_
  intro t hm
  have hm_cc : t ∈ Icc a b := Ioo_subset_Icc_self hm
  have hgt := hphase t hm_cc
  have hyt := abs_le.mp (hy t hm)
  exact hCJ t ⟨(ha.trans_le hm_cc.1).le, hm_cc.2.trans hb⟩
    (phase θ t) ⟨hgt.1.le, hgt.2.le⟩ (ht θ Z t) hyt

/-- 真实 `B_prof U` 的单调性归约（实际导数 `J ≥ 0` 版，要求 `g ∈ Ioo (-(π/2)) (π/2)`）。 -/
theorem pathF_B_mono_of_J_box
    {U θ Z a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ π / 2)
    (hphase : ∀ t ∈ Icc a b, phase θ t ∈ Ioo (-(π / 2)) (π / 2))
    (hy : ∀ t ∈ Ioo a b, |ht θ Z t| ≤ 1)
    (hJ : ∀ t ∈ Icc (0 : ℝ) (π / 2), ∀ g ∈ Ioo (-(π / 2)) (π / 2), ∀ y ∈ Icc (-1 : ℝ) 1,
      0 ≤ outerJ U t g y (P_prof t g y) (P_prof_a t g y) (P_prof_g t g y) (P_prof_y t g y)) :
    pathF U (B_prof U) θ Z a ≤ pathF U (B_prof U) θ Z b := by
  refine pathF_B_mono_of_CJ_on_Ioo ha hab hb hphase ?_
  intro t hm
  have hm_cc : t ∈ Icc a b := Ioo_subset_Icc_self hm
  have hgt := hphase t hm_cc
  have hyt := abs_le.mp (hy t hm)
  have hC : 0 < cos (phase θ t) := Real.cos_pos_of_mem_Ioo hgt
  exact (outerCJ_nonneg_iff_outerJ_nonneg U t (phase θ t) (ht θ Z t) _ _ _ _ hC).mpr
    (hJ t ⟨(ha.trans_le hm_cc.1).le, hm_cc.2.trans hb⟩ (phase θ t) hgt (ht θ Z t) hyt)

/-- 直接对接 `PathBase.goodArc` 的内部情形推论：
    只需额外给出 `0 < a`、`b ≤ π/2` 以及两个端点的相位开区间条件。 -/
theorem pathF_B_mono_of_goodArc_and_CJ_box
    {U θ Z a b : ℝ}
    (harc : goodArc θ Z a b) (ha : 0 < a) (hb : b ≤ π / 2)
    (hpa : phase θ a < π / 2) (hpb : -(π / 2) < phase θ b)
    (hCJ : ∀ t ∈ Icc (0 : ℝ) (π / 2), ∀ g ∈ Icc (-(π / 2)) (π / 2), ∀ y ∈ Icc (-1 : ℝ) 1,
      0 ≤ outerCJ U t g y (P_prof t g y) (P_prof_a t g y) (P_prof_g t g y) (P_prof_y t g y)) :
    pathF U (B_prof U) θ Z a ≤ pathF U (B_prof U) θ Z b := by
  exact pathF_B_mono_of_CJ_box ha harc.2.1.le hb
    (phase_mem_Ioo_of_ends ha.le harc.2.1.le hb hpa hpb)
    (fun t ht => (harc.2.2.2 t ht).2.2.le) hCJ

#print axioms hasFDerivAt_P_prof
#print axioms hasDerivAt_pathF_of_hasFDerivAt
#print axioms hasDerivAt_pathF_B_prof
#print axioms pathF_mono_of_hasFDerivAt
#print axioms pathF_B_mono_of_CJ_on_Ioo
#print axioms pathF_B_mono_of_CJ_box
#print axioms pathF_B_mono_of_J_box
#print axioms pathF_B_mono_of_goodArc_and_CJ_box

end
end DT.Path19
