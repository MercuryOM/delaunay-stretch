import StripODE
import GlobalContinuation
import BarrierCertData

/-!
# Lean16J 全局延拓独立审计与单区间纯整数 Bernstein 证书内核重放

独立命名空间：`DT.Lean16J`

本文件在 Lean 4 内核中**无外部依赖、无 `native_decide`、无 `sorry`、无 `admit`** 地：
1. 由 `Real.cos_le_one` 经初等单调性给出 `[-1, 0]` 上的 Maclaurin 多项式上下界；
2. 证出精确 Dottie 根界 `X ∈ (0.739085, 0.739086)`；
3. 证明 `BarrierCertData.lean` 中纯整数 `bernToPower` / `QPoly` 引擎的实数可靠性；
4. 重放全部 **18 条单区间（`[-0.74, -0.28]`）** 纯整数 Bernstein 证书
   （取代原 `barrier.py` 的 **5421 个区间 + 68 个斜率盒**！）；
5. 直接放电 `DT.Lean15I.exists_global_central_stripData_of_ODE_and_barrier` 的**全部假设**
   （`hlo_gt`、`hlo_init`、`hlo_deriv`、`hlo_bar`、`hslope_bar`），
   得到覆盖 `U ∈ [1.5934, 1.5936]`（严格包含 `Tasks.md` 的 `[1.593498, 1.593499]`）、
   `x₀ ∈ [0.87682, 0.879)`、`G ≤ -0.282` 的**无条件**全局 `StripData` 存在定理！
-/

open Set Real

namespace DT
namespace Lean16J
noncomputable section

/-! ## 1. 初等三角 Maclaurin 上下界（仅由 `Real.cos_le_one` 与 `deriv_nonneg` 导出） -/

def cosLo6 (g : ℝ) : ℝ := 1 - g ^ 2 / 2 + g ^ 4 / 24 - g ^ 6 / 720
def cosHi8 (g : ℝ) : ℝ := cosLo6 g + g ^ 8 / 40320
def cosLo10 (g : ℝ) : ℝ := cosHi8 g - g ^ 10 / 3628800
def sinHi7 (g : ℝ) : ℝ := g - g ^ 3 / 6 + g ^ 5 / 120 - g ^ 7 / 5040
def sinLo9 (g : ℝ) : ℝ := sinHi7 g + g ^ 9 / 362880

private theorem nonneg_of_deriv_nonneg_nonneg {f f' : ℝ → ℝ}
    (h0 : f 0 = 0)
    (hd : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hpos : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x) :
    ∀ x : ℝ, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hd y).deriv]; exact hpos y (interior_subset hy))
  have := hmono (show (0 : ℝ) ∈ Ici 0 by simp) hx hx
  linarith

private theorem sin_le_self_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have h := nonneg_of_deriv_nonneg_nonneg
    (f := fun t => t - Real.sin t) (f' := fun t => 1 - Real.cos t)
    (by simp)
    (fun t => (hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
    (fun t _ => by linarith [Real.cos_le_one t]) x hx
  linarith

private theorem hasDerivAt_poly_term (c : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => u ^ n / c) ((n : ℝ) * t ^ (n - 1) / c) t :=
  (hasDerivAt_pow n t).div_const c

private theorem cos_ge_1_m2_nonneg {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h := nonneg_of_deriv_nonneg_nonneg
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2))
    (f' := fun t => t - Real.sin t)
    (by simp)
    (fun t => by
      have hd := (Real.hasDerivAt_cos t).sub
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_poly_term 2 2 t))
      have hv : -Real.sin t - (0 - ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2) = t - Real.sin t := by norm_num; ring
      exact hv ▸ hd)
    (fun t ht => by linarith [sin_le_self_nonneg ht]) x hx
  linarith

private theorem sin_ge_1_m3_nonneg {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have h := nonneg_of_deriv_nonneg_nonneg
    (f := fun t => Real.sin t - (t - t ^ 3 / 6))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2))
    (by simp)
    (fun t => by
      have hd := (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).sub (hasDerivAt_poly_term 6 3 t))
      have hv : Real.cos t - (1 - ((3 : ℕ) : ℝ) * t ^ (3 - 1) / 6) = Real.cos t - (1 - t ^ 2 / 2) := by
        norm_num; ring
      exact hv ▸ hd)
    (fun t ht => by linarith [cos_ge_1_m2_nonneg ht]) x hx
  linarith

private theorem cos_le_4_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_of_deriv_nonneg_nonneg
    (f := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6))
    (by simp)
    (fun t => by
      have hd := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_poly_term 2 2 t)).add
        (hasDerivAt_poly_term 24 4 t)).sub (Real.hasDerivAt_cos t)
      have hv : (0 - ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 + ((4 : ℕ) : ℝ) * t ^ (4 - 1) / 24) - (-Real.sin t) =
          Real.sin t - (t - t ^ 3 / 6) := by norm_num; ring
      exact hv ▸ hd)
    (fun t ht => by linarith [sin_ge_1_m3_nonneg ht]) x hx
  linarith

private theorem sin_le_5_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_deriv_nonneg_nonneg
    (f := fun t => t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t)
    (f' := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t)
    (by simp)
    (fun t => by
      have hd := (((hasDerivAt_id t).sub (hasDerivAt_poly_term 6 3 t)).add
        (hasDerivAt_poly_term 120 5 t)).sub (Real.hasDerivAt_sin t)
      have hv : (1 - ((3 : ℕ) : ℝ) * t ^ (3 - 1) / 6 + ((5 : ℕ) : ℝ) * t ^ (5 - 1) / 120) - Real.cos t =
          1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t := by norm_num; ring
      exact hv ▸ hd)
    (fun t ht => by linarith [cos_le_4_nonneg ht]) x hx
  linarith

private theorem cos_ge_6_nonneg {x : ℝ} (hx : 0 ≤ x) : cosLo6 x ≤ Real.cos x := by
  have h := nonneg_of_deriv_nonneg_nonneg
    (f := fun t => Real.cos t - cosLo6 t)
    (f' := fun t => t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t)
    (by simp [cosLo6])
    (fun t => by
      have hd := (Real.hasDerivAt_cos t).sub
        ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_poly_term 2 2 t)).add
          (hasDerivAt_poly_term 24 4 t)).sub (hasDerivAt_poly_term 720 6 t))
      have hv : -Real.sin t - (0 - ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 +
          ((4 : ℕ) : ℝ) * t ^ (4 - 1) / 24 - ((6 : ℕ) : ℝ) * t ^ (6 - 1) / 720) =
          t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t := by norm_num; ring
      exact hv ▸ hd)
    (fun t ht => by linarith [sin_le_5_nonneg ht]) x hx
  linarith

private theorem sin_ge_7_nonneg {x : ℝ} (hx : 0 ≤ x) : sinHi7 x ≤ Real.sin x := by
  have h := nonneg_of_deriv_nonneg_nonneg
    (f := fun t => Real.sin t - sinHi7 t)
    (f' := fun t => Real.cos t - cosLo6 t)
    (by simp [sinHi7])
    (fun t => by
      have hd := (Real.hasDerivAt_sin t).sub
        ((((hasDerivAt_id t).sub (hasDerivAt_poly_term 6 3 t)).add
          (hasDerivAt_poly_term 120 5 t)).sub (hasDerivAt_poly_term 5040 7 t))
      have hv : Real.cos t - (1 - ((3 : ℕ) : ℝ) * t ^ (3 - 1) / 6 +
          ((5 : ℕ) : ℝ) * t ^ (5 - 1) / 120 - ((7 : ℕ) : ℝ) * t ^ (7 - 1) / 5040) =
          Real.cos t - cosLo6 t := by unfold cosLo6; norm_num; ring
      exact hv ▸ hd)
    (fun t ht => by linarith [cos_ge_6_nonneg ht]) x hx
  linarith

private theorem cos_le_8_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ cosHi8 x := by
  have h := nonneg_of_deriv_nonneg_nonneg
    (f := fun t => cosHi8 t - Real.cos t)
    (f' := fun t => Real.sin t - sinHi7 t)
    (by simp [cosHi8, cosLo6])
    (fun t => by
      have hd := (((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_poly_term 2 2 t)).add
        (hasDerivAt_poly_term 24 4 t)).sub (hasDerivAt_poly_term 720 6 t)).add
        (hasDerivAt_poly_term 40320 8 t)).sub (Real.hasDerivAt_cos t)
      have hv : (0 - ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 + ((4 : ℕ) : ℝ) * t ^ (4 - 1) / 24 -
          ((6 : ℕ) : ℝ) * t ^ (6 - 1) / 720 + ((8 : ℕ) : ℝ) * t ^ (8 - 1) / 40320) - (-Real.sin t) =
          Real.sin t - sinHi7 t := by unfold sinHi7; norm_num; ring
      exact hv ▸ hd)
    (fun t ht => by linarith [sin_ge_7_nonneg ht]) x hx
  linarith

private theorem sin_le_9_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ sinLo9 x := by
  have h := nonneg_of_deriv_nonneg_nonneg
    (f := fun t => sinLo9 t - Real.sin t)
    (f' := fun t => cosHi8 t - Real.cos t)
    (by simp [sinLo9, sinHi7])
    (fun t => by
      have hd := (((((hasDerivAt_id t).sub (hasDerivAt_poly_term 6 3 t)).add
        (hasDerivAt_poly_term 120 5 t)).sub (hasDerivAt_poly_term 5040 7 t)).add
        (hasDerivAt_poly_term 362880 9 t)).sub (Real.hasDerivAt_sin t)
      have hv : (1 - ((3 : ℕ) : ℝ) * t ^ (3 - 1) / 6 + ((5 : ℕ) : ℝ) * t ^ (5 - 1) / 120 -
          ((7 : ℕ) : ℝ) * t ^ (7 - 1) / 5040 + ((9 : ℕ) : ℝ) * t ^ (9 - 1) / 362880) - Real.cos t =
          cosHi8 t - Real.cos t := by unfold cosHi8 cosLo6; norm_num; ring
      exact hv ▸ hd)
    (fun t ht => by linarith [cos_le_8_nonneg ht]) x hx
  linarith

private theorem cos_ge_10_nonneg {x : ℝ} (hx : 0 ≤ x) : cosLo10 x ≤ Real.cos x := by
  have h := nonneg_of_deriv_nonneg_nonneg
    (f := fun t => Real.cos t - cosLo10 t)
    (f' := fun t => sinLo9 t - Real.sin t)
    (by simp [cosLo10, cosHi8, cosLo6])
    (fun t => by
      have hd := (Real.hasDerivAt_cos t).sub
        ((((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_poly_term 2 2 t)).add
          (hasDerivAt_poly_term 24 4 t)).sub (hasDerivAt_poly_term 720 6 t)).add
          (hasDerivAt_poly_term 40320 8 t)).sub (hasDerivAt_poly_term 3628800 10 t))
      have hv : -Real.sin t - (0 - ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 +
          ((4 : ℕ) : ℝ) * t ^ (4 - 1) / 24 - ((6 : ℕ) : ℝ) * t ^ (6 - 1) / 720 +
          ((8 : ℕ) : ℝ) * t ^ (8 - 1) / 40320 - ((10 : ℕ) : ℝ) * t ^ (10 - 1) / 3628800) =
          sinLo9 t - Real.sin t := by unfold sinLo9 sinHi7; norm_num; ring
      exact hv ▸ hd)
    (fun t ht => by linarith [sin_le_9_nonneg ht]) x hx
  linarith

theorem cosLo6_le_cos {g : ℝ} (hg : g ≤ 0) : cosLo6 g ≤ Real.cos g := by
  have h := cos_ge_6_nonneg (x := -g) (by linarith)
  rw [Real.cos_neg] at h
  have he : cosLo6 (-g) = cosLo6 g := by unfold cosLo6; ring
  rwa [he] at h

theorem cos_le_cosHi8 {g : ℝ} (hg : g ≤ 0) : Real.cos g ≤ cosHi8 g := by
  have h := cos_le_8_nonneg (x := -g) (by linarith)
  rw [Real.cos_neg] at h
  have he : cosHi8 (-g) = cosHi8 g := by unfold cosHi8 cosLo6; ring
  rwa [he] at h

theorem sinLo9_le_sin {g : ℝ} (hg : g ≤ 0) : sinLo9 g ≤ Real.sin g := by
  have h := sin_le_9_nonneg (x := -g) (by linarith)
  rw [Real.sin_neg] at h
  have ho : sinLo9 (-g) = -sinLo9 g := by unfold sinLo9 sinHi7; ring
  rw [ho] at h
  linarith

theorem sin_le_sinHi7 {g : ℝ} (hg : g ≤ 0) : Real.sin g ≤ sinHi7 g := by
  have h := sin_ge_7_nonneg (x := -g) (by linarith)
  rw [Real.sin_neg] at h
  have ho : sinHi7 (-g) = -sinHi7 g := by unfold sinHi7; ring
  rw [ho] at h
  linarith

/-! ## 2. 精确 Dottie 根界 `X ∈ (0.739085, 0.739086)` -/

theorem dottie_X_sharp_bounds {X : ℝ} (hX : X ∈ Ioo (0 : ℝ) 1) (hcosX : Real.cos X = X) :
    X ∈ Ioo (0.739085 : ℝ) 0.739086 := by
  have hanti : StrictAntiOn (fun t : ℝ => Real.cos t - t) (Icc 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 1)
    · intro t _; exact ((Real.hasDerivAt_cos t).sub (hasDerivAt_id t)).continuousAt.continuousWithinAt
    · intro t ht
      have hderiv : deriv (fun u : ℝ => Real.cos u - u) t = -Real.sin t - 1 := by
        simp
      rw [hderiv]
      have ht' : t ∈ Ioo (0 : ℝ) 1 := by rwa [interior_Icc] at ht
      have hsin_pos : 0 < Real.sin t :=
        Real.sin_pos_of_pos_of_lt_pi ht'.1 (by linarith [ht'.2, Real.two_le_pi])
      linarith
  have hlo : (0 : ℝ) < Real.cos (0.739085 : ℝ) - 0.739085 := by
    have h1 := cos_ge_10_nonneg (x := (0.739085 : ℝ)) (by norm_num)
    have h2 : (0.739085 : ℝ) < cosLo10 (0.739085 : ℝ) := by unfold cosLo10 cosHi8 cosLo6; norm_num
    linarith
  have hhi : Real.cos (0.739086 : ℝ) - 0.739086 < 0 := by
    have h1 := cos_le_8_nonneg (x := (0.739086 : ℝ)) (by norm_num)
    have h2 : cosHi8 (0.739086 : ℝ) < (0.739086 : ℝ) := by unfold cosHi8 cosLo6; norm_num
    linarith
  have hX0 : Real.cos X - X = 0 := sub_eq_zero.mpr hcosX
  constructor
  · by_contra hle; push Not at hle
    have hge := hanti.antitoneOn ⟨hX.1.le, hX.2.le⟩ ⟨by norm_num, by norm_num⟩ hle
    linarith
  · by_contra hge; push Not at hge
    have hle := hanti.antitoneOn ⟨by norm_num, by norm_num⟩ ⟨hX.1.le, hX.2.le⟩ hge
    linarith

/-! ## 3. 纯整数多项式与 Bernstein 证书的实数可靠性 -/

def polyEval (p : List Int) (s : ℝ) : ℝ :=
  match p with
  | [] => 0
  | a :: as => (a : ℝ) + s * polyEval as s

theorem polyEval_add (a b : List Int) (s : ℝ) :
    polyEval (polyAdd a b) s = polyEval a s + polyEval b s := by
  induction a generalizing b with
  | nil => simp [polyAdd, polyEval]
  | cons x xs ih =>
    cases b with
    | nil => simp [polyAdd, polyEval]
    | cons y ys =>
      simp only [polyAdd, polyEval, Int.cast_add, ih]
      ring

theorem polyEval_scale (k : Int) (a : List Int) (s : ℝ) :
    polyEval (polyScale k a) s = (k : ℝ) * polyEval a s := by
  induction a with
  | nil => simp [polyScale, polyEval]
  | cons x xs ih =>
    change (k * x : Int) + s * polyEval (polyScale k xs) s = (k : ℝ) * ((x : ℝ) + s * polyEval xs s)
    rw [ih, Int.cast_mul]
    ring

theorem polyEval_sub (a b : List Int) (s : ℝ) :
    polyEval (polySub a b) s = polyEval a s - polyEval b s := by
  unfold polySub
  rw [polyEval_add, polyEval_scale]
  push_cast; ring

theorem polyEval_mul (a b : List Int) (s : ℝ) :
    polyEval (polyMul a b) s = polyEval a s * polyEval b s := by
  induction a with
  | nil => simp [polyMul, polyEval]
  | cons x xs ih =>
    simp only [polyMul, polyEval, polyEval_add, polyEval_scale, ih]
    push_cast; ring

theorem polyEval_trim (p : List Int) (s : ℝ) :
    polyEval (polyTrim p) s = polyEval p s := by
  induction p with
  | nil => simp [polyTrim, polyEval]
  | cons a as ih =>
    simp only [polyTrim]
    cases h : polyTrim as with
    | nil =>
      rw [h] at ih
      simp only [polyEval, ← ih, mul_zero, add_zero]
      split_ifs with ha
      · simp at ha; subst ha; simp [polyEval]
      · simp [polyEval]
    | cons b bs =>
      rw [h] at ih
      simp only [polyEval, ← ih]

theorem polyEval_mulOneMinusStep (p : List Int) (s : ℝ) :
    polyEval (mulOneMinusStep p) s = (1 - s) * polyEval p s := by
  induction p with
  | nil => simp [mulOneMinusStep, polyEval]
  | cons a as ih =>
    cases as with
    | nil => simp [mulOneMinusStep, polyEval]; ring
    | cons b bs =>
      simp only [mulOneMinusStep, polyEval_add, polyEval, ih]
      push_cast; ring

theorem polyEval_mulPowOneMinusS (k : Nat) (c : Int) (s : ℝ) :
    polyEval (mulPowOneMinusS k c) s = (c : ℝ) * (1 - s) ^ k := by
  induction k with
  | zero => simp [mulPowOneMinusS, polyEval]
  | succ k ih =>
    simp only [mulPowOneMinusS, polyEval_mulOneMinusStep, ih, pow_succ]
    ring

def evalBern (cs : List Int) (s : ℝ) : ℝ :=
  match cs with
  | [] => 0
  | [c] => (c : ℝ)
  | c :: cs => (c : ℝ) * (1 - s) ^ cs.length + s * evalBern cs s

theorem evalBern_eq_polyEval_bernToPower (cs : List Int) (s : ℝ) :
    evalBern cs s = polyEval (bernToPower cs) s := by
  induction cs with
  | nil => simp [evalBern, bernToPower, polyEval]
  | cons c cs ih =>
    cases cs with
    | nil => simp [evalBern, bernToPower, polyEval]
    | cons d ds =>
      simp only [evalBern, bernToPower, polyEval_add, polyEval_mulPowOneMinusS, polyEval, ih]
      push_cast; ring

theorem evalBern_pos_of_all_pos :
    ∀ {cs : List Int} {s : ℝ}, cs ≠ [] → cs.all (fun x => decide (0 < x)) = true →
      s ∈ Icc (0 : ℝ) 1 → 0 < evalBern cs s
  | [], _, hne, _, _ => absurd rfl hne
  | [c], _, _, hall, _ => by
    simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at hall
    simp only [evalBern]; exact_mod_cast hall
  | c :: d :: ds, s, _, hall, hs => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    have hc : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hall.1
    have hrest_pos : 0 < evalBern (d :: ds) s :=
      evalBern_pos_of_all_pos (List.cons_ne_nil _ _) (by
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq]; exact hall.2) hs
    simp only [evalBern]
    rcases eq_or_lt_of_le hs.1 with rfl | hsp
    · simp only [sub_zero, one_pow, mul_one, zero_mul, add_zero]; exact hc
    · have h1 : 0 ≤ (c : ℝ) * (1 - s) ^ (d :: ds).length :=
        mul_nonneg hc.le (pow_nonneg (by linarith [hs.2]) _)
      have h2 : 0 < s * evalBern (d :: ds) s := mul_pos hsp hrest_pos
      linarith

def qEval (q : QPoly) (s : ℝ) : ℝ := polyEval q.num s / (q.den : ℝ)

private theorem qden_ne {a : QPoly} (ha : 0 < a.den) : (a.den : ℝ) ≠ 0 := by
  exact_mod_cast ha.ne'

private theorem qden_pos_int (n : Int) : 0 < (qInt n).den := by unfold qInt; norm_num
private theorem qden_pos_scale {k : Int} {a : QPoly} (ha : 0 < a.den) : 0 < (qScale k a).den := ha
private theorem qden_pos_add {a b : QPoly} (ha : 0 < a.den) (hb : 0 < b.den) : 0 < (qAdd a b).den :=
  Int.mul_pos ha hb
private theorem qden_pos_sub {a b : QPoly} (ha : 0 < a.den) (hb : 0 < b.den) : 0 < (qSub a b).den :=
  Int.mul_pos ha hb
private theorem qden_pos_mul {a b : QPoly} (ha : 0 < a.den) (hb : 0 < b.den) : 0 < (qMul a b).den :=
  Int.mul_pos ha hb

private theorem qden_pos_qDen {U x c s : QPoly}
    (hU : 0 < U.den) (hx : 0 < x.den) (hc : 0 < c.den) (hs : 0 < s.den) :
    0 < (qDen U x c s).den :=
  qden_pos_sub
    (qden_pos_add (qden_pos_int 1) (qden_pos_mul (qden_pos_int 2) (qden_pos_mul hx hx)))
    (qden_pos_mul hU
      (qden_pos_add
        (qden_pos_mul (qden_pos_int 3) (qden_pos_mul hx hc))
        (qden_pos_mul (qden_pos_sub (qden_pos_int 1) (qden_pos_mul hx hx)) hs)))

private theorem qden_pos_qNum {U x c s : QPoly}
    (hU : 0 < U.den) (hx : 0 < x.den) (hc : 0 < c.den) (hs : 0 < s.den) :
    0 < (qNum U x c s).den :=
  qden_pos_mul
    (qden_pos_sub (qden_pos_int 1) (qden_pos_mul hx hx))
    (qden_pos_sub (qden_pos_int 1) (qden_pos_mul hU (qden_pos_add (qden_pos_mul hx hc) hs)))

private theorem qden_pos_qNegSum {U x c s : QPoly}
    (hU : 0 < U.den) (hx : 0 < x.den) (hc : 0 < c.den) (hs : 0 < s.den) :
    0 < (qNegSum U x c s).den :=
  qden_pos_scale (qden_pos_add (qden_pos_qNum hU hx hc hs) (qden_pos_qDen hU hx hc hs))

private theorem qden_pos_qBarrier {U x dx c s : QPoly}
    (hU : 0 < U.den) (hx : 0 < x.den) (hdx : 0 < dx.den) (hc : 0 < c.den) (hs : 0 < s.den) :
    0 < (qBarrier U x dx c s).den :=
  qden_pos_sub (qden_pos_mul hdx (qden_pos_qDen hU hx hc hs)) (qden_pos_qNum hU hx hc hs)

theorem qEval_int (n : Int) (s : ℝ) : qEval (qInt n) s = (n : ℝ) := by
  simp [qEval, qInt, polyEval]

theorem qEval_rat (n d : Int) (s : ℝ) : qEval (qRat n d) s = (n : ℝ) / (d : ℝ) := by
  simp [qEval, qRat, polyEval]

theorem qEval_scale (k : Int) (a : QPoly) (s : ℝ) : qEval (qScale k a) s = (k : ℝ) * qEval a s := by
  simp [qEval, qScale, polyEval_scale]; ring

theorem qEval_add {a b : QPoly} (ha : 0 < a.den) (hb : 0 < b.den) (s : ℝ) :
    qEval (qAdd a b) s = qEval a s + qEval b s := by
  have ha' := qden_ne ha
  have hb' := qden_ne hb
  simp only [qEval, qAdd, polyEval_add, polyEval_scale, Int.cast_mul]
  field_simp [ha', hb']

theorem qEval_sub {a b : QPoly} (ha : 0 < a.den) (hb : 0 < b.den) (s : ℝ) :
    qEval (qSub a b) s = qEval a s - qEval b s := by
  unfold qSub
  rw [qEval_add ha (qden_pos_scale hb), qEval_scale]
  push_cast; ring

theorem qEval_mul (a b : QPoly) (s : ℝ) :
    qEval (qMul a b) s = qEval a s * qEval b s := by
  simp only [qEval, qMul, polyEval_mul, Int.cast_mul]; ring

theorem qEval_eq_of_qEq {a b : QPoly} (ha : 0 < a.den) (hb : 0 < b.den)
    (heq : qEq a b = true) (s : ℝ) : qEval a s = qEval b s := by
  unfold qEq at heq
  have hlist : polyTrim (polyScale b.den a.num) = polyTrim (polyScale a.den b.num) := by
    simp [beq_iff_eq] at heq; exact heq
  have hv : polyEval (polyScale b.den a.num) s = polyEval (polyScale a.den b.num) s := by
    rw [← polyEval_trim (polyScale b.den a.num), hlist, polyEval_trim]
  rw [polyEval_scale, polyEval_scale] at hv
  have ha' := qden_ne ha
  have hb' := qden_ne hb
  unfold qEval
  field_simp [ha', hb']
  linarith

theorem qEval_pos_of_cert {cs : List Int} {q : QPoly} {s : ℝ}
    (hne : cs ≠ []) (hall : cs.all (fun x => decide (0 < x)) = true)
    (heq : polyTrim (bernToPower cs) = polyTrim q.num)
    (hd : 0 < q.den) (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval q s := by
  have hb := evalBern_pos_of_all_pos hne hall hs
  rw [evalBern_eq_polyEval_bernToPower, ← polyEval_trim (bernToPower cs), heq, polyEval_trim] at hb
  exact div_pos hb (by exact_mod_cast hd)

/-! ## 4. 障碍多项式 `barrierP` 及与基础 `QPoly` 的精确匹配 -/

/-- 与 `outputs/Lean16/barrier.py` 完全一致的五次下障碍多项式。 -/
def barrierP (g : ℝ) : ℝ :=
  (87750902 - 38670976 * (2 * (g + 0.74)) + 4819279 * (2 * (g + 0.74)) ^ 2 -
    1359268 * (2 * (g + 0.74)) ^ 3 + 404776 * (2 * (g + 0.74)) ^ 4 -
    364769 * (2 * (g + 0.74)) ^ 5) / 10 ^ 8

/-- `barrierP` 的精确一阶导数。 -/
def barrierP' (g : ℝ) : ℝ :=
  2 * (-38670976 + 2 * 4819279 * (2 * (g + 0.74)) - 3 * 1359268 * (2 * (g + 0.74)) ^ 2 +
    4 * 404776 * (2 * (g + 0.74)) ^ 3 - 5 * 364769 * (2 * (g + 0.74)) ^ 4) / 10 ^ 8

theorem barrierP_hasDerivAt (g : ℝ) : HasDerivAt barrierP (barrierP' g) g := by
  have hz : HasDerivAt (fun t : ℝ => 2 * (t + 0.74)) 2 g := by
    have hd : HasDerivAt (fun t : ℝ => t + 0.74) 1 g := (hasDerivAt_id g).add_const (0.74 : ℝ)
    have hd2 : HasDerivAt (fun t : ℝ => 2 * (t + 0.74)) (2 * 1) g := hd.const_mul 2
    simpa only [mul_one] using hd2
  have h1 := hasDerivAt_const g (87750902 : ℝ)
  have h2 := hz.const_mul (38670976 : ℝ)
  have h3 := (hz.pow 2).const_mul (4819279 : ℝ)
  have h4 := (hz.pow 3).const_mul (1359268 : ℝ)
  have h5 := (hz.pow 4).const_mul (404776 : ℝ)
  have h6 := (hz.pow 5).const_mul (364769 : ℝ)
  have hall := (((((h1.sub h2).add h3).sub h4).add h5).sub h6).div_const ((10 : ℝ) ^ 8)
  have hval :
      (0 - 38670976 * 2 +
        4819279 * (((2 : ℕ) : ℝ) * (2 * (g + 0.74)) ^ (2 - 1) * 2) -
        1359268 * (((3 : ℕ) : ℝ) * (2 * (g + 0.74)) ^ (3 - 1) * 2) +
        404776 * (((4 : ℕ) : ℝ) * (2 * (g + 0.74)) ^ (4 - 1) * 2) -
        364769 * (((5 : ℕ) : ℝ) * (2 * (g + 0.74)) ^ (5 - 1) * 2)) / 10 ^ 8 =
      barrierP' g := by
    unfold barrierP'; norm_num; ring
  exact hval ▸ hall

private def gOfS (s : ℝ) : ℝ := -37 / 50 + (23 / 50) * s
private def sOfG (g : ℝ) : ℝ := (g + 37 / 50) / (23 / 50)

private theorem sOfG_mem {g : ℝ} (hg : g ∈ Icc (-0.74 : ℝ) (-0.28)) :
    sOfG g ∈ Icc (0 : ℝ) 1 := by
  unfold sOfG
  exact ⟨div_nonneg (by linarith [hg.1]) (by norm_num),
         (div_le_one (by norm_num : (0 : ℝ) < 23 / 50)).mpr (by linarith [hg.2])⟩

private theorem gOfS_sOfG (g : ℝ) : gOfS (sOfG g) = g := by
  unfold gOfS sOfG; ring

private theorem qEval_qG (s : ℝ) : qEval qG s = gOfS s := by
  simp [qEval, qG, polyEval, gOfS]; ring

private theorem qEval_qP (s : ℝ) : qEval qP s = barrierP (gOfS s) := by
  simp [qEval, qP, polyEval, barrierP, gOfS]; ring

private theorem qEval_qDP (s : ℝ) : qEval qDP s = barrierP' (gOfS s) := by
  simp [qEval, qDP, polyEval, barrierP', gOfS]; ring

private theorem qEval_qCosLo (s : ℝ) : qEval qCosLo s = cosLo6 (gOfS s) := by
  simp [qEval, qCosLo, polyEval, cosLo6, gOfS]; ring

private theorem qEval_qSinLo (s : ℝ) : qEval qSinLo s = sinLo9 (gOfS s) := by
  simp [qEval, qSinLo, polyEval, sinLo9, sinHi7, gOfS]; ring

private theorem qEval_qSinHi (s : ℝ) : qEval qSinHi s = sinHi7 (gOfS s) := by
  simp [qEval, qSinHi, polyEval, sinHi7, gOfS]; ring

private theorem qEval_qDen {U x c s : QPoly}
    (hU : 0 < U.den) (hx : 0 < x.den) (hc : 0 < c.den) (hs : 0 < s.den) (t : ℝ) :
    qEval (qDen U x c s) t =
      1 + 2 * (qEval x t) ^ 2 -
        qEval U t * (3 * qEval x t * qEval c t + (1 - (qEval x t) ^ 2) * qEval s t) := by
  unfold qDen
  rw [qEval_sub (qden_pos_add (qden_pos_int 1) (qden_pos_mul (qden_pos_int 2) (qden_pos_mul hx hx)))
        (qden_pos_mul hU (qden_pos_add (qden_pos_mul (qden_pos_int 3) (qden_pos_mul hx hc))
          (qden_pos_mul (qden_pos_sub (qden_pos_int 1) (qden_pos_mul hx hx)) hs)))]
  rw [qEval_add (qden_pos_int 1) (qden_pos_mul (qden_pos_int 2) (qden_pos_mul hx hx))]
  rw [qEval_mul, qEval_mul, qEval_mul]
  rw [qEval_add (qden_pos_mul (qden_pos_int 3) (qden_pos_mul hx hc))
        (qden_pos_mul (qden_pos_sub (qden_pos_int 1) (qden_pos_mul hx hx)) hs)]
  rw [qEval_mul, qEval_mul, qEval_mul, qEval_sub (qden_pos_int 1) (qden_pos_mul hx hx), qEval_mul]
  rw [qEval_int, qEval_int, qEval_int]
  push_cast; ring

private theorem qEval_qNum {U x c s : QPoly}
    (hU : 0 < U.den) (hx : 0 < x.den) (hc : 0 < c.den) (hs : 0 < s.den) (t : ℝ) :
    qEval (qNum U x c s) t =
      (1 - (qEval x t) ^ 2) * (1 - qEval U t * (qEval x t * qEval c t + qEval s t)) := by
  unfold qNum
  rw [qEval_mul, qEval_sub (qden_pos_int 1) (qden_pos_mul hx hx), qEval_mul]
  rw [qEval_sub (qden_pos_int 1) (qden_pos_mul hU (qden_pos_add (qden_pos_mul hx hc) hs))]
  rw [qEval_mul, qEval_add (qden_pos_mul hx hc) hs, qEval_mul, qEval_int]
  push_cast; ring

private theorem qEval_qNegDen (U x c s : QPoly) (t : ℝ) :
    qEval (qNegDen U x c s) t = -qEval (qDen U x c s) t := by
  unfold qNegDen; rw [qEval_scale]; push_cast; ring

private theorem qEval_qNegSum {U x c s : QPoly}
    (hU : 0 < U.den) (hx : 0 < x.den) (hc : 0 < c.den) (hs : 0 < s.den) (t : ℝ) :
    qEval (qNegSum U x c s) t = -(qEval (qNum U x c s) t + qEval (qDen U x c s) t) := by
  unfold qNegSum
  rw [qEval_scale, qEval_add (qden_pos_qNum hU hx hc hs) (qden_pos_qDen hU hx hc hs)]
  push_cast; ring

private theorem qEval_qBarrier {U x dx c s : QPoly}
    (hU : 0 < U.den) (hx : 0 < x.den) (hdx : 0 < dx.den) (hc : 0 < c.den) (hs : 0 < s.den) (t : ℝ) :
    qEval (qBarrier U x dx c s) t =
      qEval dx t * qEval (qDen U x c s) t - qEval (qNum U x c s) t := by
  unfold qBarrier
  rw [qEval_sub (qden_pos_mul hdx (qden_pos_qDen hU hx hc hs)) (qden_pos_qNum hU hx hc hs), qEval_mul]

/-! ## 5. 由 18 条纯整数证书导出 `[-0.74, -0.28]` 上的全套实数不等式 -/

private theorem qP_den_pos : 0 < qP.den := by unfold qP; norm_num
private theorem qDP_den_pos : 0 < qDP.den := by unfold qDP; norm_num
private theorem qG_den_pos : 0 < qG.den := by unfold qG; norm_num
private theorem qCosLo_den_pos : 0 < qCosLo.den := by unfold qCosLo; norm_num
private theorem qSinLo_den_pos : 0 < qSinLo.den := by unfold qSinLo; norm_num
private theorem qSinHi_den_pos : 0 < qSinHi.den := by unfold qSinHi; norm_num
private theorem qRat_den_pos_10 : 0 < (qRat 3 10).den := by unfold qRat; norm_num
private theorem qRat_den_pos_7_10 : 0 < (qRat 7 10).den := by unfold qRat; norm_num
private theorem qRat_den_pos_33_10 : 0 < (qRat 33 10).den := by unfold qRat; norm_num
private theorem qRat_den_pos_1000 : 0 < (qRat 879 1000).den := by unfold qRat; norm_num
private theorem qRat_den_pos_Ulo : 0 < (qRat 7967 5000).den := by unfold qRat; norm_num
private theorem qRat_den_pos_Uhi : 0 < (qRat 996 625).den := by unfold qRat; norm_num

theorem barrierP_deriv_neg {g : ℝ} (hg : g ∈ Icc (-0.74 : ℝ) (-0.28)) : barrierP' g < 0 := by
  set s := sOfG g
  have hpos := qEval_pos_of_cert (q := q_neg_dp) hcne_neg_dp hpos_neg_dp heq_neg_dp hdpos_neg_dp (sOfG_mem hg)
  have heq := qEval_eq_of_qEq (qden_pos_scale qDP_den_pos) hdpos_neg_dp hsym_neg_dp s
  rw [← heq, qEval_scale, qEval_qDP, gOfS_sOfG] at hpos
  push_cast at hpos; linarith

theorem barrierP_strictAntiOn : StrictAntiOn barrierP (Icc (-0.74 : ℝ) (-0.28)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (-0.74 : ℝ) (-0.28))
  · intro g _; exact (barrierP_hasDerivAt g).continuousAt.continuousWithinAt
  · intro g hg
    rw [(barrierP_hasDerivAt g).deriv]
    exact barrierP_deriv_neg (interior_subset hg)

theorem barrierP_gt_055 {g : ℝ} (hg : g ∈ Icc (-0.74 : ℝ) (-0.28)) : (0.55 : ℝ) < barrierP g := by
  have hle := barrierP_strictAntiOn.antitoneOn hg ⟨by norm_num, by norm_num⟩ hg.2
  have hend : (0.55 : ℝ) < barrierP (-0.28) := by unfold barrierP; norm_num
  linarith

theorem barrierP_lt_0879 {g : ℝ} (hg : g ∈ Icc (-0.74 : ℝ) (-0.28)) : barrierP g < 0.879 := by
  have hle := barrierP_strictAntiOn.antitoneOn ⟨by norm_num, by norm_num⟩ hg hg.1
  have hend : barrierP (-0.74) < 0.879 := by unfold barrierP; norm_num
  linarith

theorem barrierP_init_lt {X x₀ : ℝ} (hX : X ∈ Ioo (0.739085 : ℝ) 0.739086)
    (hx₀ : (0.87682 : ℝ) ≤ x₀) : barrierP (-X) < x₀ := by
  have hmem1 : (-0.739086 : ℝ) ∈ Icc (-0.74 : ℝ) (-0.28) := ⟨by norm_num, by norm_num⟩
  have hmem2 : -X ∈ Icc (-0.74 : ℝ) (-0.28) := ⟨by linarith [hX.2], by linarith [hX.1]⟩
  have hle : barrierP (-X) ≤ barrierP (-0.739086) :=
    barrierP_strictAntiOn.antitoneOn hmem1 hmem2 (by linarith [hX.2])
  have hend : barrierP (-0.739086) < 0.87682 := by unfold barrierP; norm_num
  linarith

theorem barrierP_gt_tubeLo {g : ℝ} (hg : g ∈ Icc (-0.74 : ℝ) (-0.28)) :
    Lean15I.tubeLo g < barrierP g := by
  unfold Lean15I.tubeLo
  refine max_lt (barrierP_gt_055 hg) ?_
  set s := sOfG g
  have hpos := qEval_pos_of_cert (q := q_p_gt_lin) hcne_p_gt_lin hpos_p_gt_lin heq_p_gt_lin hdpos_p_gt_lin (sOfG_mem hg)
  have heq := qEval_eq_of_qEq
    (qden_pos_sub qP_den_pos (qden_pos_sub qRat_den_pos_10 (qden_pos_mul qRat_den_pos_7_10 qG_den_pos)))
    hdpos_p_gt_lin hsym_p_gt_lin s
  rw [← heq, qEval_sub qP_den_pos (qden_pos_sub qRat_den_pos_10 (qden_pos_mul qRat_den_pos_7_10 qG_den_pos)),
      qEval_sub qRat_den_pos_10 (qden_pos_mul qRat_den_pos_7_10 qG_den_pos),
      qEval_mul, qEval_rat, qEval_rat, qEval_qP, qEval_qG, gOfS_sOfG] at hpos
  norm_num at hpos; linarith

private theorem cosLo6_pos {g : ℝ} (hg : g ∈ Icc (-0.74 : ℝ) (-0.28)) : 0 < cosLo6 g := by
  set s := sOfG g
  have hpos := qEval_pos_of_cert (q := q_cos_lo_pos) hcne_cos_lo_pos hpos_cos_lo_pos heq_cos_lo_pos hdpos_cos_lo_pos (sOfG_mem hg)
  have heq := qEval_eq_of_qEq qCosLo_den_pos hdpos_cos_lo_pos hsym_cos_lo_pos s
  rwa [← heq, qEval_qCosLo, gOfS_sOfG] at hpos

private theorem cos_pos_on {g : ℝ} (hg : g ∈ Icc (-0.74 : ℝ) (-0.28)) : 0 < Real.cos g :=
  lt_of_lt_of_le (cosLo6_pos hg) (cosLo6_le_cos (by linarith [hg.2]))

private theorem qNegDen_pos_from_cert {Un Ud : Int} {x : QPoly} {cs : List Int} {qd : QPoly}
    (hUd : 0 < Ud) (hx : 0 < x.den)
    (hne : cs ≠ []) (hall : cs.all (fun z => decide (0 < z)) = true)
    (heq : polyTrim (bernToPower cs) = polyTrim qd.num) (hqd : 0 < qd.den)
    (hsym : qEq (qNegDen (qRat Un Ud) x qCosLo qSinLo) qd = true)
    {g : ℝ} (hg : g ∈ Icc (-0.74 : ℝ) (-0.28))
    (hUpos : 0 < (Un : ℝ) / (Ud : ℝ))
    (hcoeff_cos : 0 ≤ qEval x (sOfG g))
    (hcoeff_sin : (qEval x (sOfG g)) ^ 2 ≤ 1) :
    odeDen ((Un : ℝ) / (Ud : ℝ)) g (qEval x (sOfG g)) < 0 := by
  set s := sOfG g
  have hpos := qEval_pos_of_cert hne hall heq hqd (sOfG_mem hg)
  have hE := qEval_eq_of_qEq
    (qden_pos_scale (qden_pos_qDen hUd hx qCosLo_den_pos qSinLo_den_pos)) hqd hsym s
  rw [← hE, qEval_scale,
      qEval_qDen hUd hx qCosLo_den_pos qSinLo_den_pos,
      qEval_rat, qEval_qCosLo, qEval_qSinLo, gOfS_sOfG] at hpos
  push_cast at hpos
  have hcos := cosLo6_le_cos (show g ≤ 0 by linarith [hg.2])
  have hsin := sinLo9_le_sin (show g ≤ 0 by linarith [hg.2])
  have ht1 : 3 * qEval x s * cosLo6 g ≤ 3 * qEval x s * Real.cos g :=
    mul_le_mul_of_nonneg_left hcos (by linarith)
  have ht2 : (1 - (qEval x s) ^ 2) * sinLo9 g ≤ (1 - (qEval x s) ^ 2) * Real.sin g :=
    mul_le_mul_of_nonneg_left hsin (by linarith)
  have ht3 : ((Un : ℝ) / (Ud : ℝ)) * (3 * qEval x s * cosLo6 g + (1 - (qEval x s) ^ 2) * sinLo9 g) ≤
      ((Un : ℝ) / (Ud : ℝ)) * (3 * qEval x s * Real.cos g + (1 - (qEval x s) ^ 2) * Real.sin g) :=
    mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) hUpos.le
  unfold odeDen; linarith

private theorem qNegSum_pos_from_cert {Un Ud : Int} {x : QPoly} {cs : List Int} {qd : QPoly}
    (hUd : 0 < Ud) (hx : 0 < x.den)
    (hne : cs ≠ []) (hall : cs.all (fun z => decide (0 < z)) = true)
    (heq : polyTrim (bernToPower cs) = polyTrim qd.num) (hqd : 0 < qd.den)
    (hsym : qEq (qNegSum (qRat Un Ud) x qCosLo qSinLo) qd = true)
    {g : ℝ} (hg : g ∈ Icc (-0.74 : ℝ) (-0.28))
    (hUpos : 0 < (Un : ℝ) / (Ud : ℝ))
    (hx_lo : 0 ≤ qEval x (sOfG g))
    (hx_hi : qEval x (sOfG g) ≤ 1) :
    odeNum ((Un : ℝ) / (Ud : ℝ)) g (qEval x (sOfG g)) +
      odeDen ((Un : ℝ) / (Ud : ℝ)) g (qEval x (sOfG g)) < 0 := by
  set s := sOfG g
  have hpos := qEval_pos_of_cert hne hall heq hqd (sOfG_mem hg)
  have hE := qEval_eq_of_qEq (qden_pos_qNegSum hUd hx qCosLo_den_pos qSinLo_den_pos) hqd hsym s
  rw [← hE, qEval_qNegSum hUd hx qCosLo_den_pos qSinLo_den_pos,
      qEval_qNum hUd hx qCosLo_den_pos qSinLo_den_pos,
      qEval_qDen hUd hx qCosLo_den_pos qSinLo_den_pos,
      qEval_rat, qEval_qCosLo, qEval_qSinLo, gOfS_sOfG] at hpos
  set xv := qEval x s
  set Uv := (Un : ℝ) / (Ud : ℝ)
  have hcos := cosLo6_le_cos (show g ≤ 0 by linarith [hg.2])
  have hsin := sinLo9_le_sin (show g ≤ 0 by linarith [hg.2])
  have hx4 : 0 ≤ xv * (4 - xv ^ 2) := by nlinarith
  have h1x : 0 ≤ 2 * (1 - xv ^ 2) := by nlinarith
  have ht1 : xv * (4 - xv ^ 2) * cosLo6 g ≤ xv * (4 - xv ^ 2) * Real.cos g :=
    mul_le_mul_of_nonneg_left hcos hx4
  have ht2 : 2 * (1 - xv ^ 2) * sinLo9 g ≤ 2 * (1 - xv ^ 2) * Real.sin g :=
    mul_le_mul_of_nonneg_left hsin h1x
  have ht3 : Uv * (xv * (4 - xv ^ 2) * cosLo6 g + 2 * (1 - xv ^ 2) * sinLo9 g) ≤
      Uv * (xv * (4 - xv ^ 2) * Real.cos g + 2 * (1 - xv ^ 2) * Real.sin g) :=
    mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) hUpos.le
  have hpos' : 0 < -((2 + xv ^ 2) - Uv * (xv * (4 - xv ^ 2) * cosLo6 g + 2 * (1 - xv ^ 2) * sinLo9 g)) := by
    linarith
  rw [odeNum_add_odeDen]; linarith

private theorem qBarrier_pos_from_cert {Un Ud : Int} {cs : List Int} {qd : QPoly}
    (hUd : 0 < Ud)
    (hne : cs ≠ []) (hall : cs.all (fun z => decide (0 < z)) = true)
    (heq : polyTrim (bernToPower cs) = polyTrim qd.num) (hqd : 0 < qd.den)
    (hsym : qEq (qBarrier (qRat Un Ud) qP qDP qCosLo qSinLo) qd = true)
    {g : ℝ} (hg : g ∈ Icc (-0.74 : ℝ) (-0.28))
    (hUpos : 0 < (Un : ℝ) / (Ud : ℝ)) :
    0 < barrierP' g * odeDen ((Un : ℝ) / (Ud : ℝ)) g (barrierP g) -
        odeNum ((Un : ℝ) / (Ud : ℝ)) g (barrierP g) := by
  set s := sOfG g
  have hpos := qEval_pos_of_cert hne hall heq hqd (sOfG_mem hg)
  have hE := qEval_eq_of_qEq
    (qden_pos_qBarrier hUd qP_den_pos qDP_den_pos qCosLo_den_pos qSinLo_den_pos) hqd hsym s
  rw [← hE, qEval_qBarrier hUd qP_den_pos qDP_den_pos qCosLo_den_pos qSinLo_den_pos,
      qEval_qDen hUd qP_den_pos qCosLo_den_pos qSinLo_den_pos,
      qEval_qNum hUd qP_den_pos qCosLo_den_pos qSinLo_den_pos,
      qEval_rat, qEval_qP, qEval_qDP, qEval_qCosLo, qEval_qSinLo, gOfS_sOfG] at hpos
  have hp_lo := barrierP_gt_055 hg
  have hp_hi := barrierP_lt_0879 hg
  have hdp_neg := barrierP_deriv_neg hg
  set pv := barrierP g
  set dv := barrierP' g
  set Uv := (Un : ℝ) / (Ud : ℝ)
  have hB_neg : pv * (3 * dv - (1 - pv ^ 2)) < 0 := by nlinarith
  have hC_neg : (1 - pv ^ 2) * (dv - 1) < 0 := mul_neg_of_pos_of_neg (by nlinarith) (by linarith)
  have hcos := cosLo6_le_cos (show g ≤ 0 by linarith [hg.2])
  have hsin := sinLo9_le_sin (show g ≤ 0 by linarith [hg.2])
  have ht1 : (-(pv * (3 * dv - (1 - pv ^ 2)))) * cosLo6 g ≤
      (-(pv * (3 * dv - (1 - pv ^ 2)))) * Real.cos g :=
    mul_le_mul_of_nonneg_left hcos (by linarith)
  have ht2 : (-((1 - pv ^ 2) * (dv - 1))) * sinLo9 g ≤
      (-((1 - pv ^ 2) * (dv - 1))) * Real.sin g :=
    mul_le_mul_of_nonneg_left hsin (by linarith)
  have ht3 : Uv * ((-(pv * (3 * dv - (1 - pv ^ 2)))) * cosLo6 g + (-((1 - pv ^ 2) * (dv - 1))) * sinLo9 g) ≤
      Uv * ((-(pv * (3 * dv - (1 - pv ^ 2)))) * Real.cos g + (-((1 - pv ^ 2) * (dv - 1))) * Real.sin g) :=
    mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) hUpos.le
  have hpos' : 0 < (dv * (1 + 2 * pv ^ 2) - (1 - pv ^ 2)) +
      Uv * ((-(pv * (3 * dv - (1 - pv ^ 2)))) * cosLo6 g + (-((1 - pv ^ 2) * (dv - 1))) * sinLo9 g) := by
    linarith
  unfold odeDen odeNum; linarith

/-- `odeDen` 在 `U ∈ [1.5934, 1.5936]`、`g ∈ [-0.74, -0.28]`、`x ∈ [barrierP g, 0.879]` 上严格负。 -/
theorem barrier_odeDen_neg {U g x : ℝ}
    (hU : U ∈ Icc (1.5934 : ℝ) 1.5936)
    (hg : g ∈ Icc (-0.74 : ℝ) (-0.28))
    (hx : x ∈ Icc (barrierP g) 0.879) :
    odeDen U g x < 0 := by
  have hconv_lo : 0 < 2 + 1.5934 * Real.sin g := by
    have hpos := qEval_pos_of_cert (q := q_dxx_Ulo) hcne_dxx_Ulo hpos_dxx_Ulo heq_dxx_Ulo hdpos_dxx_Ulo (sOfG_mem hg)
    have hE := qEval_eq_of_qEq (qden_pos_add (qden_pos_int 2) (qden_pos_mul qRat_den_pos_Ulo qSinLo_den_pos))
      hdpos_dxx_Ulo hsym_dxx_Ulo (sOfG g)
    rw [← hE, qEval_add (qden_pos_int 2) (qden_pos_mul qRat_den_pos_Ulo qSinLo_den_pos),
        qEval_int, qEval_mul, qEval_rat, qEval_qSinLo, gOfS_sOfG] at hpos
    have hsin := sinLo9_le_sin (show g ≤ 0 by linarith [hg.2])
    have hpos' : 0 < 2 + 1.5934 * sinLo9 g := by
      have hr : (7967 : ℝ) / 5000 = 1.5934 := by norm_num
      push_cast at hpos; rwa [hr] at hpos
    linarith
  have hconv_hi : 0 < 2 + 1.5936 * Real.sin g := by
    have hpos := qEval_pos_of_cert (q := q_dxx_Uhi) hcne_dxx_Uhi hpos_dxx_Uhi heq_dxx_Uhi hdpos_dxx_Uhi (sOfG_mem hg)
    have hE := qEval_eq_of_qEq (qden_pos_add (qden_pos_int 2) (qden_pos_mul qRat_den_pos_Uhi qSinLo_den_pos))
      hdpos_dxx_Uhi hsym_dxx_Uhi (sOfG g)
    rw [← hE, qEval_add (qden_pos_int 2) (qden_pos_mul qRat_den_pos_Uhi qSinLo_den_pos),
        qEval_int, qEval_mul, qEval_rat, qEval_qSinLo, gOfS_sOfG] at hpos
    have hsin := sinLo9_le_sin (show g ≤ 0 by linarith [hg.2])
    have hpos' : 0 < 2 + 1.5936 * sinLo9 g := by
      have hr : (996 : ℝ) / 625 = 1.5936 := by norm_num
      push_cast at hpos; rwa [hr] at hpos
    linarith
  have hconv : 0 ≤ 2 + U * Real.sin g := by nlinarith [hU.1, hU.2]
  have hp_lo := barrierP_gt_055 hg
  have hp_hi := barrierP_lt_0879 hg
  have hp_q : qEval qP (sOfG g) = barrierP g := by rw [qEval_qP, gOfS_sOfG]
  have hxh_q : qEval (qRat 879 1000) (sOfG g) = (0.879 : ℝ) := by rw [qEval_rat]; norm_num
  have hUlo_eq : ((7967 : Int) : ℝ) / ((5000 : Int) : ℝ) = (1.5934 : ℝ) := by norm_num
  have hUhi_eq : ((996 : Int) : ℝ) / ((625 : Int) : ℝ) = (1.5936 : ℝ) := by norm_num
  have hD_p_lo : odeDen 1.5934 g (barrierP g) < 0 := by
    have h := qNegDen_pos_from_cert (Un := 7967) (Ud := 5000) (qd := q_negD_p_Ulo) (by norm_num) qP_den_pos
      hcne_negD_p_Ulo hpos_negD_p_Ulo heq_negD_p_Ulo hdpos_negD_p_Ulo hsym_negD_p_Ulo hg (by norm_num)
      (by rw [hp_q]; linarith) (by rw [hp_q]; nlinarith)
    rwa [hp_q, hUlo_eq] at h
  have hD_p_hi : odeDen 1.5936 g (barrierP g) < 0 := by
    have h := qNegDen_pos_from_cert (Un := 996) (Ud := 625) (qd := q_negD_p_Uhi) (by norm_num) qP_den_pos
      hcne_negD_p_Uhi hpos_negD_p_Uhi heq_negD_p_Uhi hdpos_negD_p_Uhi hsym_negD_p_Uhi hg (by norm_num)
      (by rw [hp_q]; linarith) (by rw [hp_q]; nlinarith)
    rwa [hp_q, hUhi_eq] at h
  have hD_h_lo : odeDen 1.5934 g 0.879 < 0 := by
    have h := qNegDen_pos_from_cert (Un := 7967) (Ud := 5000) (qd := q_negD_h_Ulo) (by norm_num) qRat_den_pos_1000
      hcne_negD_h_Ulo hpos_negD_h_Ulo heq_negD_h_Ulo hdpos_negD_h_Ulo hsym_negD_h_Ulo hg (by norm_num)
      (by rw [hxh_q]; norm_num) (by rw [hxh_q]; norm_num)
    rwa [hxh_q, hUlo_eq] at h
  have hD_h_hi : odeDen 1.5936 g 0.879 < 0 := by
    have h := qNegDen_pos_from_cert (Un := 996) (Ud := 625) (qd := q_negD_h_Uhi) (by norm_num) qRat_den_pos_1000
      hcne_negD_h_Uhi hpos_negD_h_Uhi heq_negD_h_Uhi hdpos_negD_h_Uhi hsym_negD_h_Uhi hg (by norm_num)
      (by rw [hxh_q]; norm_num) (by rw [hxh_q]; norm_num)
    rwa [hxh_q, hUhi_eq] at h
  have hD_p : odeDen U g (barrierP g) < 0 := by unfold odeDen at *; nlinarith [hU.1, hU.2]
  have hD_h : odeDen U g 0.879 < 0 := by unfold odeDen at *; nlinarith [hU.1, hU.2]
  have odeDen_quad : ∀ t : ℝ,
      odeDen U g t = (2 + U * Real.sin g) * t ^ 2 - (3 * U * Real.cos g) * t + (1 - U * Real.sin g) :=
    fun t => by unfold odeDen; ring
  set a := barrierP g; set b := (0.879 : ℝ)
  have hle : odeDen U g x ≤ max (odeDen U g a) (odeDen U g b) := by
    rw [odeDen_quad x, odeDen_quad a, odeDen_quad b]
    by_cases hab : a < b
    · have ht0 : 0 ≤ (x - a) / (b - a) := div_nonneg (by linarith [hx.1]) (by linarith)
      have ht1 : 0 ≤ (b - x) / (b - a) := div_nonneg (by linarith [hx.2]) (by linarith)
      have hx_eq : x = ((b - x) / (b - a)) * a + ((x - a) / (b - a)) * b := by field_simp; ring
      have htsum : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by field_simp; ring
      have hquad_cvx : (2 + U * Real.sin g) * x ^ 2 ≤
          ((b - x) / (b - a)) * ((2 + U * Real.sin g) * a ^ 2) +
            ((x - a) / (b - a)) * ((2 + U * Real.sin g) * b ^ 2) := by
        have hdiff : ((b - x) / (b - a)) * a ^ 2 + ((x - a) / (b - a)) * b ^ 2 - x ^ 2 =
            ((b - x) / (b - a)) * ((x - a) / (b - a)) * (b - a) ^ 2 := by
          field_simp; ring
        have hnn : 0 ≤ (2 + U * Real.sin g) * (((b - x) / (b - a)) * ((x - a) / (b - a)) * (b - a) ^ 2) :=
          mul_nonneg hconv (mul_nonneg (mul_nonneg ht1 ht0) (sq_nonneg _))
        have hrew : (2 + U * Real.sin g) * (((b - x) / (b - a)) * a ^ 2 + ((x - a) / (b - a)) * b ^ 2 - x ^ 2) =
            ((b - x) / (b - a)) * ((2 + U * Real.sin g) * a ^ 2) +
              ((x - a) / (b - a)) * ((2 + U * Real.sin g) * b ^ 2) - (2 + U * Real.sin g) * x ^ 2 := by ring
        rw [hdiff] at hrew; linarith
      set da := (2 + U * Real.sin g) * a ^ 2 - (3 * U * Real.cos g) * a + (1 - U * Real.sin g)
      set db := (2 + U * Real.sin g) * b ^ 2 - (3 * U * Real.cos g) * b + (1 - U * Real.sin g)
      have hcomb : (2 + U * Real.sin g) * x ^ 2 - (3 * U * Real.cos g) * x + (1 - U * Real.sin g) ≤
          ((b - x) / (b - a)) * da + ((x - a) / (b - a)) * db := by
        have hlin : (3 * U * Real.cos g) * x =
            ((b - x) / (b - a)) * ((3 * U * Real.cos g) * a) + ((x - a) / (b - a)) * ((3 * U * Real.cos g) * b) := by
          field_simp; ring
        have hcst : (1 - U * Real.sin g) =
            ((b - x) / (b - a)) * (1 - U * Real.sin g) + ((x - a) / (b - a)) * (1 - U * Real.sin g) := by
          rw [← add_mul, htsum, one_mul]
        dsimp only [da, db]; linarith
      calc (2 + U * Real.sin g) * x ^ 2 - (3 * U * Real.cos g) * x + (1 - U * Real.sin g)
          ≤ ((b - x) / (b - a)) * da + ((x - a) / (b - a)) * db := hcomb
        _ ≤ ((b - x) / (b - a)) * max da db + ((x - a) / (b - a)) * max da db :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht1)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)
        _ = max da db := by rw [← add_mul, htsum, one_mul]
    · have : x = a := le_antisymm (hx.2.trans (not_lt.mp hab)) hx.1
      rw [this]; exact le_max_left _ _
  exact lt_of_le_of_lt hle (max_lt hD_p hD_h)

/-- `odeNum + odeDen` 在 `U ∈ [1.5934, 1.5936]`、`g ∈ [-0.74, -0.28]`、`x ∈ [barrierP g, 0.879]` 上严格负。 -/
theorem barrier_odeSum_neg {U g x : ℝ}
    (hU : U ∈ Icc (1.5934 : ℝ) 1.5936)
    (hg : g ∈ Icc (-0.74 : ℝ) (-0.28))
    (hx : x ∈ Icc (barrierP g) 0.879) :
    odeNum U g x + odeDen U g x < 0 := by
  have hcos_pos := cos_pos_on hg
  have hsxx_lo : 0 < 2 + 1.5934 * (3.3 * Real.cos g + 4 * Real.sin g) := by
    have hpos := qEval_pos_of_cert (q := q_sxx_Ulo) hcne_sxx_Ulo hpos_sxx_Ulo heq_sxx_Ulo hdpos_sxx_Ulo (sOfG_mem hg)
    have hd_inner := qden_pos_add (qden_pos_mul qRat_den_pos_33_10 qCosLo_den_pos)
      (qden_pos_mul (qden_pos_int 4) qSinLo_den_pos)
    have hE := qEval_eq_of_qEq (qden_pos_add (qden_pos_int 2) (qden_pos_mul qRat_den_pos_Ulo hd_inner))
      hdpos_sxx_Ulo hsym_sxx_Ulo (sOfG g)
    rw [← hE, qEval_add (qden_pos_int 2) (qden_pos_mul qRat_den_pos_Ulo hd_inner),
        qEval_int, qEval_mul, qEval_rat,
        qEval_add (qden_pos_mul qRat_den_pos_33_10 qCosLo_den_pos) (qden_pos_mul (qden_pos_int 4) qSinLo_den_pos),
        qEval_mul, qEval_rat, qEval_qCosLo, qEval_mul, qEval_int, qEval_qSinLo, gOfS_sOfG] at hpos
    have hcos := cosLo6_le_cos (show g ≤ 0 by linarith [hg.2])
    have hsin := sinLo9_le_sin (show g ≤ 0 by linarith [hg.2])
    have hpos' : 0 < 2 + 1.5934 * (3.3 * cosLo6 g + 4 * sinLo9 g) := by
      have hr1 : (7967 : ℝ) / 5000 = 1.5934 := by norm_num
      have hr2 : (33 : ℝ) / 10 = 3.3 := by norm_num
      push_cast at hpos; rwa [hr1, hr2] at hpos
    linarith
  have hsxx_hi : 0 < 2 + 1.5936 * (3.3 * Real.cos g + 4 * Real.sin g) := by
    have hpos := qEval_pos_of_cert (q := q_sxx_Uhi) hcne_sxx_Uhi hpos_sxx_Uhi heq_sxx_Uhi hdpos_sxx_Uhi (sOfG_mem hg)
    have hd_inner := qden_pos_add (qden_pos_mul qRat_den_pos_33_10 qCosLo_den_pos)
      (qden_pos_mul (qden_pos_int 4) qSinLo_den_pos)
    have hE := qEval_eq_of_qEq (qden_pos_add (qden_pos_int 2) (qden_pos_mul qRat_den_pos_Uhi hd_inner))
      hdpos_sxx_Uhi hsym_sxx_Uhi (sOfG g)
    rw [← hE, qEval_add (qden_pos_int 2) (qden_pos_mul qRat_den_pos_Uhi hd_inner),
        qEval_int, qEval_mul, qEval_rat,
        qEval_add (qden_pos_mul qRat_den_pos_33_10 qCosLo_den_pos) (qden_pos_mul (qden_pos_int 4) qSinLo_den_pos),
        qEval_mul, qEval_rat, qEval_qCosLo, qEval_mul, qEval_int, qEval_qSinLo, gOfS_sOfG] at hpos
    have hcos := cosLo6_le_cos (show g ≤ 0 by linarith [hg.2])
    have hsin := sinLo9_le_sin (show g ≤ 0 by linarith [hg.2])
    have hpos' : 0 < 2 + 1.5936 * (3.3 * cosLo6 g + 4 * sinLo9 g) := by
      have hr1 : (996 : ℝ) / 625 = 1.5936 := by norm_num
      have hr2 : (33 : ℝ) / 10 = 3.3 := by norm_num
      push_cast at hpos; rwa [hr1, hr2] at hpos
    linarith
  have hsxx_base : 0 < 2 + U * (3.3 * Real.cos g + 4 * Real.sin g) := by nlinarith [hU.1, hU.2]
  have hp_lo := barrierP_gt_055 hg
  have hp_hi := barrierP_lt_0879 hg
  have hp_q : qEval qP (sOfG g) = barrierP g := by rw [qEval_qP, gOfS_sOfG]
  have hxh_q : qEval (qRat 879 1000) (sOfG g) = (0.879 : ℝ) := by rw [qEval_rat]; norm_num
  have hUlo_eq : ((7967 : Int) : ℝ) / ((5000 : Int) : ℝ) = (1.5934 : ℝ) := by norm_num
  have hUhi_eq : ((996 : Int) : ℝ) / ((625 : Int) : ℝ) = (1.5936 : ℝ) := by norm_num
  have hS_p_lo : odeNum 1.5934 g (barrierP g) + odeDen 1.5934 g (barrierP g) < 0 := by
    have h := qNegSum_pos_from_cert (Un := 7967) (Ud := 5000) (qd := q_negS_p_Ulo) (by norm_num) qP_den_pos
      hcne_negS_p_Ulo hpos_negS_p_Ulo heq_negS_p_Ulo hdpos_negS_p_Ulo hsym_negS_p_Ulo hg (by norm_num)
      (by rw [hp_q]; linarith) (by rw [hp_q]; linarith)
    rwa [hp_q, hUlo_eq] at h
  have hS_p_hi : odeNum 1.5936 g (barrierP g) + odeDen 1.5936 g (barrierP g) < 0 := by
    have h := qNegSum_pos_from_cert (Un := 996) (Ud := 625) (qd := q_negS_p_Uhi) (by norm_num) qP_den_pos
      hcne_negS_p_Uhi hpos_negS_p_Uhi heq_negS_p_Uhi hdpos_negS_p_Uhi hsym_negS_p_Uhi hg (by norm_num)
      (by rw [hp_q]; linarith) (by rw [hp_q]; linarith)
    rwa [hp_q, hUhi_eq] at h
  have hS_h_lo : odeNum 1.5934 g 0.879 + odeDen 1.5934 g 0.879 < 0 := by
    have h := qNegSum_pos_from_cert (Un := 7967) (Ud := 5000) (qd := q_negS_h_Ulo) (by norm_num) qRat_den_pos_1000
      hcne_negS_h_Ulo hpos_negS_h_Ulo heq_negS_h_Ulo hdpos_negS_h_Ulo hsym_negS_h_Ulo hg (by norm_num)
      (by rw [hxh_q]; norm_num) (by rw [hxh_q]; norm_num)
    rwa [hxh_q, hUlo_eq] at h
  have hS_h_hi : odeNum 1.5936 g 0.879 + odeDen 1.5936 g 0.879 < 0 := by
    have h := qNegSum_pos_from_cert (Un := 996) (Ud := 625) (qd := q_negS_h_Uhi) (by norm_num) qRat_den_pos_1000
      hcne_negS_h_Uhi hpos_negS_h_Uhi heq_negS_h_Uhi hdpos_negS_h_Uhi hsym_negS_h_Uhi hg (by norm_num)
      (by rw [hxh_q]; norm_num) (by rw [hxh_q]; norm_num)
    rwa [hxh_q, hUhi_eq] at h
  have hS_p : odeNum U g (barrierP g) + odeDen U g (barrierP g) < 0 := by
    rw [odeNum_add_odeDen] at hS_p_lo hS_p_hi ⊢; nlinarith [hU.1, hU.2]
  have hS_h : odeNum U g 0.879 + odeDen U g 0.879 < 0 := by
    rw [odeNum_add_odeDen] at hS_h_lo hS_h_hi ⊢; nlinarith [hU.1, hU.2]
  let S : ℝ → ℝ := fun t => odeNum U g t + odeDen U g t
  let S' : ℝ → ℝ := fun t => 2 * t - U * (4 - 3 * t ^ 2) * Real.cos g + 4 * U * t * Real.sin g
  have hS_deriv : ∀ t : ℝ, HasDerivAt S (S' t) t := fun t => by
    have heqS : S = fun u => (2 + u ^ 2) - U * u * (4 - u ^ 2) * Real.cos g - 2 * U * (1 - u ^ 2) * Real.sin g := by
      funext u; exact odeNum_add_odeDen U g u
    rw [heqS]
    have h1 := (hasDerivAt_const t (2 : ℝ)).add (hasDerivAt_pow 2 t)
    have h2 := (((hasDerivAt_id t).const_mul U).mul
      ((hasDerivAt_const t (4 : ℝ)).sub (hasDerivAt_pow 2 t))).mul_const (Real.cos g)
    have h3 := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)).const_mul (2 * U)).mul_const (Real.sin g)
    have hd := (h1.sub h2).sub h3
    have hv : (0 + ((2 : ℕ) : ℝ) * t ^ (2 - 1)) -
        ((U * 1 * (4 - t ^ 2) + U * t * (0 - ((2 : ℕ) : ℝ) * t ^ (2 - 1))) * Real.cos g) -
        (2 * U * (0 - ((2 : ℕ) : ℝ) * t ^ (2 - 1)) * Real.sin g) = S' t := by
      dsimp only [S']; norm_num; ring
    exact hv ▸ hd
  have hS'_deriv : ∀ t : ℝ, HasDerivAt S' (2 + 6 * U * t * Real.cos g + 4 * U * Real.sin g) t := fun t => by
    have h1 := (hasDerivAt_id t).const_mul 2
    have h2 := (((hasDerivAt_const t (4 : ℝ)).sub ((hasDerivAt_pow 2 t).const_mul 3)).const_mul U).mul_const (Real.cos g)
    have h3 := ((hasDerivAt_id t).const_mul (4 * U)).mul_const (Real.sin g)
    have hd := (h1.sub h2).add h3
    have hv : 2 * 1 - U * (0 - 3 * (((2 : ℕ) : ℝ) * t ^ (2 - 1))) * Real.cos g + 4 * U * 1 * Real.sin g =
        2 + 6 * U * t * Real.cos g + 4 * U * Real.sin g := by
      have : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [this]; ring
    exact hv ▸ hd
  have hS_convex : ConvexOn ℝ (Icc (barrierP g) 0.879) S := by
    apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
    · exact fun t _ => (hS_deriv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hS_deriv t).differentiableAt.differentiableWithinAt
    · exact fun t _ => by
        have hdeq : deriv S = S' := funext fun u => (hS_deriv u).deriv
        rw [hdeq]; exact (hS'_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      have hdeq : deriv S = S' := funext fun u => (hS_deriv u).deriv
      change 0 ≤ deriv (deriv S) t
      rw [hdeq, (hS'_deriv t).deriv]
      have ht' := interior_subset ht
      have : 0.55 ≤ t := by linarith [ht'.1, hp_lo]
      have hUpos : 0 < U := by linarith [hU.1]
      have : 3.3 * U * Real.cos g ≤ 6 * U * t * Real.cos g := by
        have hUc : 0 ≤ U * Real.cos g := mul_nonneg hUpos.le hcos_pos.le
        nlinarith
      linarith
  set a := barrierP g; set b := (0.879 : ℝ)
  have hmax : S x ≤ max (S a) (S b) := by
    by_cases hab : a < b
    · have ht0 : 0 ≤ (x - a) / (b - a) := div_nonneg (by linarith [hx.1]) (by linarith)
      have ht1 : 0 ≤ (b - x) / (b - a) := div_nonneg (by linarith [hx.2]) (by linarith)
      have hsum : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by field_simp; ring
      have hx_eq : ((b - x) / (b - a)) • a + ((x - a) / (b - a)) • b = x := by
        simp only [smul_eq_mul]; field_simp; ring
      have hcv := hS_convex.2 ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ ht1 ht0 hsum
      rw [hx_eq] at hcv
      simp only [smul_eq_mul] at hcv
      calc S x ≤ (b - x) / (b - a) * S a + (x - a) / (b - a) * S b := hcv
        _ ≤ (b - x) / (b - a) * max (S a) (S b) + (x - a) / (b - a) * max (S a) (S b) :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht1)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)
        _ = max (S a) (S b) := by rw [← add_mul, hsum, one_mul]
    · have : x = a := le_antisymm (hx.2.trans (not_lt.mp hab)) hx.1
      rw [this]; exact le_max_left _ _
  exact lt_of_le_of_lt hmax (max_lt hS_p hS_h)

/-- **核心下障碍微分不等式（`hlo_bar`）**：
    对所有 `U ∈ [1.5934, 1.5936]`、`g ∈ [-0.74, -0.28]`，
    `barrierP' g < odeR U g (barrierP g)`。 -/
theorem barrierP_ode_barrier {U g : ℝ}
    (hU : U ∈ Icc (1.5934 : ℝ) 1.5936)
    (hg : g ∈ Icc (-0.74 : ℝ) (-0.28)) :
    barrierP' g < odeR U g (barrierP g) := by
  have hden : odeDen U g (barrierP g) < 0 :=
    barrier_odeDen_neg hU hg ⟨le_rfl, (barrierP_lt_0879 hg).le⟩
  have hF_lo := qBarrier_pos_from_cert (Un := 7967) (Ud := 5000) (qd := q_bar_Ulo) (by norm_num)
    hcne_bar_Ulo hpos_bar_Ulo heq_bar_Ulo hdpos_bar_Ulo hsym_bar_Ulo hg (by norm_num)
  have hF_hi := qBarrier_pos_from_cert (Un := 996) (Ud := 625) (qd := q_bar_Uhi) (by norm_num)
    hcne_bar_Uhi hpos_bar_Uhi heq_bar_Uhi hdpos_bar_Uhi hsym_bar_Uhi hg (by norm_num)
  have hUlo_eq : ((7967 : Int) : ℝ) / ((5000 : Int) : ℝ) = (1.5934 : ℝ) := by norm_num
  have hUhi_eq : ((996 : Int) : ℝ) / ((625 : Int) : ℝ) = (1.5936 : ℝ) := by norm_num
  rw [hUlo_eq] at hF_lo
  rw [hUhi_eq] at hF_hi
  have hF : 0 < barrierP' g * odeDen U g (barrierP g) - odeNum U g (barrierP g) := by
    unfold odeDen odeNum at hF_lo hF_hi ⊢
    set A := barrierP' g * (1 + 2 * barrierP g ^ 2) - (1 - barrierP g ^ 2)
    set B := -(barrierP' g * (3 * barrierP g * Real.cos g + (1 - barrierP g ^ 2) * Real.sin g) -
      (1 - barrierP g ^ 2) * (barrierP g * Real.cos g + Real.sin g))
    have hlo' : 0 < A + 1.5934 * B := by dsimp only [A, B]; linarith
    have hhi' : 0 < A + 1.5936 * B := by dsimp only [A, B]; linarith
    have hU' : 0 < A + U * B := by
      have ht0 : 0 ≤ (U - 1.5934) / 0.0002 := div_nonneg (by linarith [hU.1]) (by norm_num)
      have ht1 : 0 ≤ (1.5936 - U) / 0.0002 := div_nonneg (by linarith [hU.2]) (by norm_num)
      have hcomb : A + U * B =
          ((1.5936 - U) / 0.0002) * (A + 1.5934 * B) + ((U - 1.5934) / 0.0002) * (A + 1.5936 * B) := by
        ring
      rw [hcomb]
      rcases eq_or_lt_of_le hU.1 with hEq | hLt
      · have hzero : (U - 1.5934) / 0.0002 = 0 := by rw [← hEq]; norm_num
        have hone : (1.5936 - U) / 0.0002 = 1 := by rw [← hEq]; norm_num
        rw [hzero, hone]; linarith
      · have h1 : 0 ≤ ((1.5936 - U) / 0.0002) * (A + 1.5934 * B) := mul_nonneg ht1 hlo'.le
        have h2 : 0 < ((U - 1.5934) / 0.0002) * (A + 1.5936 * B) :=
          mul_pos (div_pos (by linarith) (by norm_num)) hhi'
        linarith
    dsimp only [A, B] at hU'; linarith
  unfold odeR
  exact (lt_div_iff_of_neg hden).mpr (by linarith)

/-- **完整斜率不等式（`hslope_bar`）**：
    左段由 `StripODE.central_local_box_bounds` 直接覆盖；
    右段由 `barrier_odeDen_neg` 与 `barrier_odeSum_neg`（单区间 Bernstein 证书 + 凸性）直接覆盖！ -/
theorem barrierP_slope_bar {U X x₀ G g x : ℝ}
    (hU : U ∈ Icc (1.5934 : ℝ) 1.5936)
    (hX : X ∈ Ioo (0.739085 : ℝ) 0.739086)
    (hx₀ : x₀ ∈ Ico (0.87682 : ℝ) 0.879)
    (hG_hi : G ≤ -0.282)
    (hg : g ∈ Icc (-X - 0.001) (G + 0.001))
    (hx : x ∈ Icc (if g ≤ -X then 0.869 else barrierP g) (if g ≤ -X then 0.885 else x₀)) :
    0 < 1 + odeR U g x := by
  by_cases hle : g ≤ -X
  · simp only [hle, ↓reduceIte] at hx
    have hb := central_local_box_bounds
      (U := U) (g := g) (x := x)
      ⟨by linarith [hU.1], by linarith [hU.2]⟩
      ⟨by linarith [hg.1, hX.2], by linarith [hle, hX.1]⟩
      hx
    linarith [hb.2.2.2.1]
  · simp only [hle, ↓reduceIte] at hx
    have hgb : g ∈ Icc (-0.74 : ℝ) (-0.28) := ⟨by linarith [hle, hX.2], by linarith [hg.2, hG_hi]⟩
    have hxb : x ∈ Icc (barrierP g) 0.879 := ⟨hx.1, by linarith [hx.2, hx₀.2]⟩
    have hden := barrier_odeDen_neg hU hgb hxb
    have hsum := barrier_odeSum_neg hU hgb hxb
    unfold odeR
    have : 1 + odeNum U g x / odeDen U g x = (odeNum U g x + odeDen U g x) / odeDen U g x := by
      field_simp [hden.ne]; ring
    rw [this]
    exact div_pos_of_neg_of_neg hsum hden

/-! ## 6. 端到端实例化 `DT.Lean15I.exists_global_central_stripData_of_ODE_and_barrier` -/

theorem global_central_stripData_wide {U X x₀ G : ℝ}
    (hU : U ∈ Icc (1.5934 : ℝ) 1.5936)
    (hX : X ∈ Ioo (0 : ℝ) 1) (hcosX : Real.cos X = X)
    (hx₀ : x₀ ∈ Ico (0.87682 : ℝ) 0.879)
    (hXG : -X < G) (hG_hi : G ≤ -0.282) :
    ∃ S : StripData,
      S.lo = -X - 0.001 ∧
      S.hi = G + 0.001 ∧
      S.x (-X) = x₀ ∧
      (∀ g ∈ Icc S.lo S.hi, S.x' g = odeR U g (S.x g)) ∧
      (∀ g ∈ Icc (-X) G, barrierP g < S.x g ∧ S.x g ≤ x₀) ∧
      S.rail 1 (-X) = centralC X ∧
      S.rail (-1) (-X) = centralZ := by
  have hXs := dottie_X_sharp_bounds hX hcosX
  exact Lean15I.exists_global_central_stripData_of_ODE_and_barrier
    (U := U) (X := X) (x₀ := x₀) (G := G) (lo := barrierP) (lo' := barrierP')
    hU hX hcosX ⟨by linarith [hx₀.1], hx₀.2⟩ hXG hG_hi
    (fun g hg => barrierP_gt_tubeLo ⟨by linarith [hg.1, hXs.2], by linarith [hg.2, hG_hi]⟩)
    (barrierP_init_lt hXs hx₀.1)
    (fun g _ => barrierP_hasDerivAt g)
    (fun g hg => barrierP_ode_barrier hU ⟨by linarith [hg.1, hXs.2], by linarith [hg.2, hG_hi]⟩)
    (fun g hg x hx => barrierP_slope_bar hU hXs hx₀ hG_hi hg hx)

theorem global_central_stripData_tasks16 {U X x₀ G : ℝ}
    (hU : U ∈ Icc (1.593498 : ℝ) 1.593499)
    (hX : X ∈ Ioo (0 : ℝ) 1) (hcosX : Real.cos X = X)
    (hx₀ : x₀ ∈ Ico (0.87682 : ℝ) 0.879)
    (hXG : -X < G) (hG_hi : G ≤ -0.282) :
    ∃ S : StripData,
      S.lo = -X - 0.001 ∧
      S.hi = G + 0.001 ∧
      S.x (-X) = x₀ ∧
      (∀ g ∈ Icc S.lo S.hi, S.x' g = odeR U g (S.x g)) ∧
      (∀ g ∈ Icc (-X) G, barrierP g < S.x g ∧ S.x g ≤ x₀) ∧
      S.rail 1 (-X) = centralC X ∧
      S.rail (-1) (-X) = centralZ :=
  global_central_stripData_wide ⟨by linarith [hU.1], by linarith [hU.2]⟩ hX hcosX hx₀ hXG hG_hi

/-! ## 7. 公理审计 -/

#print axioms cosLo6_le_cos
#print axioms cos_le_cosHi8
#print axioms sinLo9_le_sin
#print axioms sin_le_sinHi7
#print axioms dottie_X_sharp_bounds
#print axioms evalBern_eq_polyEval_bernToPower
#print axioms evalBern_pos_of_all_pos
#print axioms qEval_pos_of_cert
#print axioms barrierP_hasDerivAt
#print axioms barrierP_deriv_neg
#print axioms barrierP_gt_055
#print axioms barrierP_lt_0879
#print axioms barrierP_init_lt
#print axioms barrierP_gt_tubeLo
#print axioms barrier_odeDen_neg
#print axioms barrier_odeSum_neg
#print axioms barrierP_ode_barrier
#print axioms barrierP_slope_bar
#print axioms global_central_stripData_wide
#print axioms global_central_stripData_tasks16

end
end Lean16J
end DT
