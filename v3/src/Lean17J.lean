import Lean16D
import StripODE
import Lean17JData

/-!
# Lean17J：分段势函数接缝的实际不等式、常数与区间及 `Lean16D` 对接

本模块在独立命名空间 `DT.Lean17J` 下，对照 `outputs/paste/精确上界证明.md`（§§1, 3, 4, 8）、
`outputs/paste/seam.cpp`、`outputs/paste/profile.json`、`outputs/Lean17/Lean16D.lean` 与
`outputs/Lean12/StripODE.lean`，完成以下形式化工作（零 `sorry`、零 `admit`、零 `native_decide`、
零自定义公理）：

1. **精确实际常数与区间定义**：
   `gLo = -837/1000`、`gHi = 55/100`、`yLo = 24/100`、`θLo = -46/100`、`qMax = 42/1000`、
   `kinkZ = -763/1000`、`kinkSlope = 38/10`、`ULo/UHi`、`UWideLo/UWideHi`、`UOut`，
   以及从 `Real.pi_gt_d20` / `Real.pi_lt_d20` 直接证出的 `1 / (π / 2)` 紧致有理包围。
2. **`profile.json` 精确 Chebyshev 势函数与奇偶反射**：
   - 定义 `chebT`、`P_prof`、`B_prof`、`Dmin`、`K_pw`（复用 `DelaunayLean.ExactUpper`）；
   - 由内核 `Data.profCoef_parity` 无条件证毕 `P_prof_reflect` 与 `B_prof_reflect`。
3. **`Dmin` 紧区间可达性与下确界性质**：
   在紧区间 `QDom = [-42/1000, 42/1000]` 上由 `ContinuousOn K0` 证毕 `Dmin_bddBelow`、
   `Dmin_le_Dq`、`le_Dmin_of_forall` 与 `Dmin_attained`。
4. **初等三角 Maclaurin 上下界（覆盖 `[-1, 1]`）与 Dottie 根界**：
   `cosLo10_le_cos`、`cos_le_cosHi8`、`sinLo9_le_sin`、`sin_le_sinHi7`、
   `sin_taylor7_err_bound`、`sin_taylor3_err_bound`、`cos_taylor4_err_bound` 与 `dottie_X_bounds`。
5. **纯 Lean 整数 `powToBern` 引擎的实数可靠性定理**：
   - `myFac_eq_factorial` 与 `facList_getD_eq_factorial`（`i < 65`）；
   - `evalBern1_powToBern1`（无除法精确恒等式 `evalBern1 (powToBern1 ps) s = n! * evalPow1 ps s`）；
   - `evalPow1_pos_of_checkBernPos1`、`evalPow2_pos_of_checkBernPos2`、`evalPow3_pos_of_checkBernPos3`；
   - `Lean17JData` 全部 99 个证书盒（10 ODE 段、19 `P_a` 盒、3 `job1`、3 `job2`、12 `job3`、
     42 `job0`）对应多项式在 `[0, 1]^d` 上严格正的实数推论。
6. **精确 ODE 下界比较引理、`odeK0` 单调性与初值界**：
   - `ode_subsolution_forward` / `ode_subsolution_backward`（直接复用 `DT.odeR`）；
   - `odeK0_mono_of_den_neg`（利用 `DT.odeDen` 关于 `x` 的严格凸性与 `DT.hasDerivAt_odeK0_x`）；
   - `odeK0_ge_klb_of_pos_cert` 与 `odeK0_ge_klb_of_neg_cert`（无开方纯多项式判定）；
   - `ode_init_lower_bound`：`U ∈ [UWideLo, UWideHi]`、`X ∈ (0.739085, 0.739086)` 时证毕 `0.876835 ≤ x₀`。
7. **分段势函数 `K_pw` 的接缝定理与 `Lean16D` 直接对接**：
   - `K_pw_eq_B_at_right_angle`、`K_pw_reflect_all`、`F_K_pw_reflect`；
   - `K_pw_eq_B_on_gLo_seam`、`K_pw_eq_B_on_gHi_seam`、`K_pw_eq_B_on_yLo_seam`（显式使用 `Real.sin_le`）；
   - `K_pw_theta_jump_nonpos`、`K_pw_antitone_in_a`（`hK_gate` 条件 (i)）；
   - `strictRunSync_saturated_upper_bound_pw`（直接对接 `DT.Lean16D.strictRunSync_saturated_upper_bound`）。

边界说明（诚实列出剩余依赖，绝不夸大为全证）：
- 本模块将 `Lean17JData` 中的 99 个证书盒验证为严格正并建立全部实数可靠性定理与接缝结构归约；
- 逐系数 `b.poly / b.scale ≤ exact_formula`（将 `Lean17JData` 字面整数数组回连到 `profPow3` /
  `odeSeg.pNums` / `odeSeg.klbNums`）、全三维盒 `[0, π/2] × [-0.837, 0.55] × [-1, 1]` 上的 `P_a ≤ 0`
  以及 `Lean16D` 的平衡假设 `hbal` 和盘内势条件 `(ii)/(iii)` 仍作为显式前提或后续工作记录于 `SUMMARY.md`。
-/

namespace DT.Lean17J

open Set Real
open DelaunayLean.ExactUpper
open DT.Lean17J.Data

noncomputable section

/-! ## 1. 精确实际常数与区间（《精确上界证明.md》§§1, 3, 4 & `seam.cpp`） -/

def gLo : ℝ := -837 / 1000
def gHi : ℝ := 55 / 100
def yLo : ℝ := 24 / 100
def θLo : ℝ := -46 / 100
def qMax : ℝ := 42 / 1000
def kinkZ : ℝ := -763 / 1000
def kinkSlope : ℝ := 38 / 10

def ULo : ℝ := 159349860184618149760 / 10 ^ 20
def UHi : ℝ := 159349860184618149764 / 10 ^ 20
def UWideLo : ℝ := 159349860184617 / 10 ^ 14
def UWideHi : ℝ := 159349860184619 / 10 ^ 14
def UOut : ℝ := 159349859 / 10 ^ 8

def invLLo : ℝ := 6366197723675813 / 10 ^ 16
def invLHi : ℝ := 6366197723675814 / 10 ^ 16
def invL0 : ℝ := 63661977236758135 / 10 ^ 17
def invLErr : ℝ := 1 / 10 ^ 16

theorem U_root_mem_UWide {U : ℝ} (h1 : ULo < U) (h2 : U < UHi) :
    U ∈ Icc UWideLo UWideHi := by
  unfold ULo UHi UWideLo UWideHi at *
  constructor <;> linarith

theorem UOut_lt_UWideLo : UOut < UWideLo := by
  unfold UOut UWideLo; norm_num

theorem inv_pi_div_two_mem_Icc : 1 / (π / 2) ∈ Icc invLLo invLHi := by
  have hpi_lo : (3.14159265358979323846 : ℝ) < π := Real.pi_gt_d20
  have hpi_hi : π < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  have hpi_pos : 0 < π := Real.pi_pos
  have heq : 1 / (π / 2) = 2 / π := by field_simp [hpi_pos.ne']
  rw [heq]
  unfold invLLo invLHi
  constructor
  · rw [le_div_iff₀ hpi_pos]; linarith
  · rw [div_le_iff₀ hpi_pos]; linarith

theorem abs_inv_pi_div_two_sub_invL0 : |1 / (π / 2) - invL0| ≤ invLErr := by
  have ⟨hlo, hhi⟩ := inv_pi_div_two_mem_Icc
  unfold invLLo invLHi invL0 invLErr at *
  rw [abs_le]
  constructor <;> linarith

def QDom : Set ℝ := Icc (-qMax) qMax
def GDom : Set ℝ := Icc gLo gHi
def YDom : Set ℝ := Icc yLo 1
def ZDom : Set ℝ := Icc (-879 / 1000) (592 / 1000)

/-- `g ∈ GDom` 且 `q ∈ QDom` 时，`z = g - q` 必落在 `ZDom = [-0.879, 0.592]`。 -/
theorem sub_mem_ZDom {g q : ℝ} (hg : g ∈ GDom) (hq : q ∈ QDom) : g - q ∈ ZDom := by
  unfold GDom QDom ZDom gLo gHi qMax at *
  constructor <;> linarith [hg.1, hg.2, hq.1, hq.2]

theorem QDom_nonempty : QDom.Nonempty := ⟨0, by unfold QDom qMax; norm_num⟩
theorem QDom_isCompact : IsCompact QDom := isCompact_Icc

/-- 启用区域（式 (4)）：`a ∈ [0, π/2]` 上启用 `min(B, min_{|q|≤0.042} D_q)` 的条件。 -/
def enableRegion (a g y : ℝ) : Prop :=
  gLo ≤ g ∧ g ≤ gHi ∧ yLo ≤ y ∧ θLo ≤ g + sin a

/-! ## 2. Chebyshev 多项式、`profile.json` 张量与分段势函数 `K_pw` -/

/-- 第一类 Chebyshev 多项式 `T_k(t)`。 -/
def chebT : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, t => t
  | k + 2, t => 2 * t * chebT (k + 1) t - chebT k t

@[simp] theorem chebT_zero (t : ℝ) : chebT 0 t = 1 := rfl
@[simp] theorem chebT_one (t : ℝ) : chebT 1 t = t := rfl

/-- 奇偶性：`T_k(-t) = (-1)^k * T_k(t)`。 -/
theorem chebT_neg (k : ℕ) (t : ℝ) : chebT k (-t) = (-1 : ℝ) ^ k * chebT k t := by
  induction k using Nat.twoStepInduction with
  | zero => simp [chebT]
  | one => simp [chebT]
  | more k ih0 ih1 =>
    simp only [chebT, ih0, ih1]
    ring

/-- 精确读取 `Data.profCoef[i][j][k]`。 -/
def profCoefAt (i j k : ℕ) : Int :=
  ((Data.profCoef.getD i []).getD j []).getD k 0

/-- 从内核 `by decide` 定理 `Data.profCoef_parity` 导出逐项奇偶性。 -/
theorem profCoefAt_eq_zero_of_even {i j k : ℕ}
    (hi : i < 10) (hj : j < 10) (hk : k < 10) (heven : (i + k) % 2 = 0) :
    profCoefAt i j k = 0 := by
  have hp := Data.profCoef_parity
  unfold Data.checkProfParity at hp
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at hp
  have hijk := hp i hi j hj k hk
  rcases hijk with hodd | hzero
  · omega
  · exact hzero

/-- `profile.json` 原始三元 Chebyshev 多项式 `P(a, g, y)`（坐标 `(1 - a/L, g/L, y)`，`shift = 44`）。 -/
def P_prof (a g y : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
    ((profCoefAt i j k : ℝ) / (Data.profDen : ℝ)) *
      chebT i (1 - a / (π / 2)) * chebT j (g / (π / 2)) * chebT k y

/-- 外层势函数 `B(a, g, y) = y (1 + U sin g) + (1 - y²) P(a, g, y)`。 -/
def B_prof (U a g y : ℝ) : ℝ :=
  y * (1 + U * sin g) + (1 - y ^ 2) * P_prof a g y

/-- 由 `profCoef_parity` 无条件证毕：`P_prof(π - a, g, -y) = -P_prof(a, g, y)`。 -/
theorem P_prof_reflect (a g y : ℝ) : P_prof (π - a) g (-y) = -P_prof a g y := by
  unfold P_prof
  have hta : 1 - (π - a) / (π / 2) = -(1 - a / (π / 2)) := by
    have hpi : π ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]; ring
  rw [hta, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro i hi
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro j hj
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro k hk
  rw [chebT_neg i, chebT_neg k]
  have hi' : i < 10 := Finset.mem_range.mp hi
  have hj' : j < 10 := Finset.mem_range.mp hj
  have hk' : k < 10 := Finset.mem_range.mp hk
  by_cases hev : (i + k) % 2 = 0
  · rw [profCoefAt_eq_zero_of_even hi' hj' hk' hev]; simp
  · have hodd : (i + k) % 2 = 1 := by omega
    have hpow : (-1 : ℝ) ^ i * (-1 : ℝ) ^ k = -1 := by
      rw [← pow_add]
      have hdiv : i + k = 2 * ((i + k) / 2) + 1 := by omega
      rw [hdiv, pow_add, pow_mul]; norm_num
    calc ((profCoefAt i j k : ℝ) / (Data.profDen : ℝ)) *
            ((-1 : ℝ) ^ i * chebT i (1 - a / (π / 2))) *
            chebT j (g / (π / 2)) *
            ((-1 : ℝ) ^ k * chebT k y)
        = ((-1 : ℝ) ^ i * (-1 : ℝ) ^ k) *
            (((profCoefAt i j k : ℝ) / (Data.profDen : ℝ)) *
              chebT i (1 - a / (π / 2)) * chebT j (g / (π / 2)) * chebT k y) := by ring
      _ = -(((profCoefAt i j k : ℝ) / (Data.profDen : ℝ)) *
              chebT i (1 - a / (π / 2)) * chebT j (g / (π / 2)) * chebT k y) := by
          rw [hpow]; ring

/-- 外层势函数精确反射反对称性：`B_prof(π - a, g, -y) = -B_prof(a, g, y)`。 -/
theorem B_prof_reflect (U a g y : ℝ) : B_prof U (π - a) g (-y) = -B_prof U a g y := by
  unfold B_prof
  rw [P_prof_reflect]
  ring

/-- 曲线族下确界 `Dmin(g, y) = inf_{|q| ≤ 0.042} D_q(g, y)`。 -/
def Dmin (U : ℝ) (K0 : ℝ → ℝ) (g y : ℝ) : ℝ :=
  sInf ((fun q : ℝ => D_q U K0 q g y) '' QDom)

/-- 《精确上界证明.md》§4 的分段势函数 `K_pw`（急角区启用 `min(B, Dmin)`，钝角区由反射定义）。 -/
def K_pw (U : ℝ) (K0 : ℝ → ℝ) (a g y : ℝ) : ℝ := by
  classical
  exact if a ≤ π / 2 then
    if enableRegion a g y then min (B_prof U a g y) (Dmin U K0 g y)
    else B_prof U a g y
  else
    -if enableRegion (π - a) g (-y) then min (B_prof U (π - a) g (-y)) (Dmin U K0 g (-y))
     else B_prof U (π - a) g (-y)

/-! ## 3. `Dmin` 紧区间连续性、有界性与可达性 -/

theorem D_q_continuousOn_q {U g y : ℝ} {K0 : ℝ → ℝ}
    (hK0 : ContinuousOn K0 (Icc (g - qMax) (g + qMax))) :
    ContinuousOn (fun q : ℝ => D_q U K0 q g y) QDom := by
  have hmaps : MapsTo (fun q : ℝ => g - q) QDom (Icc (g - qMax) (g + qMax)) := by
    intro q hq
    exact ⟨by linarith [hq.2], by linarith [hq.1]⟩
  have hK0_comp : ContinuousOn (fun q : ℝ => K0 (g - q)) QDom :=
    hK0.comp (continuous_const.sub continuous_id).continuousOn hmaps
  have hKbar : ContinuousOn (fun q : ℝ => Kbar K0 (g - q)) QDom := by
    unfold Kbar
    refine hK0_comp.add (continuousOn_const.mul ?_)
    have hlin : Continuous (fun q : ℝ => (-763 / 1000 : ℝ) - (g - q)) :=
      continuous_const.sub (continuous_const.sub continuous_id)
    exact Continuous.continuousOn (Continuous.max (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ))) hlin)
  unfold D_q
  have h1 : Continuous (fun q : ℝ => U * cos g * y * sin q) :=
    continuous_const.mul Real.continuous_sin
  have h2 : Continuous (fun q : ℝ => 1 - cos q) :=
    continuous_const.sub Real.continuous_cos
  exact (hKbar.add h1.continuousOn).add h2.continuousOn

theorem Dmin_bddBelow {U g y : ℝ} {K0 : ℝ → ℝ}
    (hK0 : ContinuousOn K0 (Icc (g - qMax) (g + qMax))) :
    BddBelow ((fun q : ℝ => D_q U K0 q g y) '' QDom) :=
  (QDom_isCompact.image_of_continuousOn (D_q_continuousOn_q hK0)).bddBelow

theorem Dmin_le_Dq {U g y q : ℝ} {K0 : ℝ → ℝ}
    (hK0 : ContinuousOn K0 (Icc (g - qMax) (g + qMax))) (hq : q ∈ QDom) :
    Dmin U K0 g y ≤ D_q U K0 q g y :=
  csInf_le (Dmin_bddBelow hK0) ⟨q, hq, rfl⟩

theorem le_Dmin_of_forall {U g y c : ℝ} {K0 : ℝ → ℝ}
    (h : ∀ q ∈ QDom, c ≤ D_q U K0 q g y) :
    c ≤ Dmin U K0 g y := by
  refine le_csInf (QDom_nonempty.image _) ?_
  rintro _ ⟨q, hq, rfl⟩
  exact h q hq

theorem Dmin_attained {U g y : ℝ} {K0 : ℝ → ℝ}
    (hK0 : ContinuousOn K0 (Icc (g - qMax) (g + qMax))) :
    ∃ q ∈ QDom, D_q U K0 q g y = Dmin U K0 g y := by
  obtain ⟨q, hq, hmin⟩ := QDom_isCompact.exists_isMinOn QDom_nonempty (D_q_continuousOn_q hK0)
  refine ⟨q, hq, le_antisymm ?_ (Dmin_le_Dq hK0 hq)⟩
  exact le_Dmin_of_forall (fun q' hq' => hmin hq')

/-! ## 4. 初等三角 Maclaurin 上下界（覆盖 `[-1, 1]`）与 Dottie 根界 -/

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

private theorem hasDerivAt_poly_term (c : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => u ^ n / c) ((n : ℝ) * t ^ (n - 1) / c) t :=
  (hasDerivAt_pow n t).div_const c

private theorem sin_le_self_nn {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x := by
  linarith [Real.sin_le hx]

private theorem cos_ge_2_nn {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ cos x := by
  have h := nonneg_of_deriv_nonneg_nonneg
    (f := fun t => cos t - (1 - t ^ 2 / 2)) (f' := fun t => t - sin t) (by simp)
    (fun t => by
      have hd := (hasDerivAt_cos t).sub ((hasDerivAt_const t 1).sub (hasDerivAt_poly_term 2 2 t))
      exact (show -sin t - (0 - ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2) = t - sin t by norm_num; ring) ▸ hd)
    (fun t ht => by linarith [sin_le_self_nn ht]) x hx
  linarith

private theorem sin_ge_3_nn {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ sin x := by
  have h := nonneg_of_deriv_nonneg_nonneg
    (f := fun t => sin t - (t - t ^ 3 / 6)) (f' := fun t => cos t - (1 - t ^ 2 / 2)) (by simp)
    (fun t => by
      have hd := (hasDerivAt_sin t).sub ((hasDerivAt_id t).sub (hasDerivAt_poly_term 6 3 t))
      exact (show cos t - (1 - ((3 : ℕ) : ℝ) * t ^ (3 - 1) / 6) = cos t - (1 - t ^ 2 / 2) by norm_num; ring) ▸ hd)
    (fun t ht => by linarith [cos_ge_2_nn ht]) x hx
  linarith

private theorem cos_le_4_nn {x : ℝ} (hx : 0 ≤ x) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_of_deriv_nonneg_nonneg
    (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - cos t)
    (f' := fun t => sin t - (t - t ^ 3 / 6)) (by simp)
    (fun t => by
      have hd := (((hasDerivAt_const t 1).sub (hasDerivAt_poly_term 2 2 t)).add
        (hasDerivAt_poly_term 24 4 t)).sub (hasDerivAt_cos t)
      exact (show (0 - ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 + ((4 : ℕ) : ℝ) * t ^ (4 - 1) / 24) - -sin t =
        sin t - (t - t ^ 3 / 6) by norm_num; ring) ▸ hd)
    (fun t ht => by linarith [sin_ge_3_nn ht]) x hx
  linarith

private theorem sin_le_5_nn {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_deriv_nonneg_nonneg
    (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - sin t)
    (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - cos t) (by simp)
    (fun t => by
      have hd := (((hasDerivAt_id t).sub (hasDerivAt_poly_term 6 3 t)).add
        (hasDerivAt_poly_term 120 5 t)).sub (hasDerivAt_sin t)
      exact (show (1 - ((3 : ℕ) : ℝ) * t ^ (3 - 1) / 6 + ((5 : ℕ) : ℝ) * t ^ (5 - 1) / 120) - cos t =
        (1 - t ^ 2 / 2 + t ^ 4 / 24) - cos t by norm_num; ring) ▸ hd)
    (fun t ht => by linarith [cos_le_4_nn ht]) x hx
  linarith

private theorem cos_ge_6_nn {x : ℝ} (hx : 0 ≤ x) : cosLo6 x ≤ cos x := by
  have h := nonneg_of_deriv_nonneg_nonneg
    (f := fun t => cos t - cosLo6 t)
    (f' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - sin t) (by simp [cosLo6])
    (fun t => by
      have hd := (hasDerivAt_cos t).sub
        ((((hasDerivAt_const t 1).sub (hasDerivAt_poly_term 2 2 t)).add
          (hasDerivAt_poly_term 24 4 t)).sub (hasDerivAt_poly_term 720 6 t))
      exact (show -sin t - (0 - ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 + ((4 : ℕ) : ℝ) * t ^ (4 - 1) / 24 -
        ((6 : ℕ) : ℝ) * t ^ (6 - 1) / 720) = (t - t ^ 3 / 6 + t ^ 5 / 120) - sin t by norm_num; ring) ▸ hd)
    (fun t ht => by linarith [sin_le_5_nn ht]) x hx
  linarith

private theorem sin_ge_7_nn {x : ℝ} (hx : 0 ≤ x) : sinHi7 x ≤ sin x := by
  have h := nonneg_of_deriv_nonneg_nonneg
    (f := fun t => sin t - sinHi7 t) (f' := fun t => cos t - cosLo6 t) (by simp [sinHi7])
    (fun t => by
      have hd := (hasDerivAt_sin t).sub
        ((((hasDerivAt_id t).sub (hasDerivAt_poly_term 6 3 t)).add
          (hasDerivAt_poly_term 120 5 t)).sub (hasDerivAt_poly_term 5040 7 t))
      exact (show cos t - (1 - ((3 : ℕ) : ℝ) * t ^ (3 - 1) / 6 + ((5 : ℕ) : ℝ) * t ^ (5 - 1) / 120 -
        ((7 : ℕ) : ℝ) * t ^ (7 - 1) / 5040) = cos t - cosLo6 t by unfold cosLo6; norm_num; ring) ▸ hd)
    (fun t ht => by linarith [cos_ge_6_nn ht]) x hx
  linarith

private theorem cos_le_8_nn {x : ℝ} (hx : 0 ≤ x) : cos x ≤ cosHi8 x := by
  have h := nonneg_of_deriv_nonneg_nonneg
    (f := fun t => cosHi8 t - cos t) (f' := fun t => sin t - sinHi7 t) (by simp [cosHi8, cosLo6])
    (fun t => by
      have hd := (((((hasDerivAt_const t 1).sub (hasDerivAt_poly_term 2 2 t)).add
        (hasDerivAt_poly_term 24 4 t)).sub (hasDerivAt_poly_term 720 6 t)).add
        (hasDerivAt_poly_term 40320 8 t)).sub (hasDerivAt_cos t)
      exact (show (0 - ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 + ((4 : ℕ) : ℝ) * t ^ (4 - 1) / 24 -
        ((6 : ℕ) : ℝ) * t ^ (6 - 1) / 720 + ((8 : ℕ) : ℝ) * t ^ (8 - 1) / 40320) - -sin t =
        sin t - sinHi7 t by unfold sinHi7; norm_num; ring) ▸ hd)
    (fun t ht => by linarith [sin_ge_7_nn ht]) x hx
  linarith

private theorem sin_le_9_nn {x : ℝ} (hx : 0 ≤ x) : sin x ≤ sinLo9 x := by
  have h := nonneg_of_deriv_nonneg_nonneg
    (f := fun t => sinLo9 t - sin t) (f' := fun t => cosHi8 t - cos t) (by simp [sinLo9, sinHi7])
    (fun t => by
      have hd := (((((hasDerivAt_id t).sub (hasDerivAt_poly_term 6 3 t)).add
        (hasDerivAt_poly_term 120 5 t)).sub (hasDerivAt_poly_term 5040 7 t)).add
        (hasDerivAt_poly_term 362880 9 t)).sub (hasDerivAt_sin t)
      exact (show (1 - ((3 : ℕ) : ℝ) * t ^ (3 - 1) / 6 + ((5 : ℕ) : ℝ) * t ^ (5 - 1) / 120 -
        ((7 : ℕ) : ℝ) * t ^ (7 - 1) / 5040 + ((9 : ℕ) : ℝ) * t ^ (9 - 1) / 362880) - cos t =
        cosHi8 t - cos t by unfold cosHi8 cosLo6; norm_num; ring) ▸ hd)
    (fun t ht => by linarith [cos_le_8_nn ht]) x hx
  linarith

private theorem cos_ge_10_nn {x : ℝ} (hx : 0 ≤ x) : cosLo10 x ≤ cos x := by
  have h := nonneg_of_deriv_nonneg_nonneg
    (f := fun t => cos t - cosLo10 t) (f' := fun t => sinLo9 t - sin t)
    (by simp [cosLo10, cosHi8, cosLo6])
    (fun t => by
      have hd := (hasDerivAt_cos t).sub
        ((((((hasDerivAt_const t 1).sub (hasDerivAt_poly_term 2 2 t)).add
          (hasDerivAt_poly_term 24 4 t)).sub (hasDerivAt_poly_term 720 6 t)).add
          (hasDerivAt_poly_term 40320 8 t)).sub (hasDerivAt_poly_term 3628800 10 t))
      exact (show -sin t - (0 - ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 + ((4 : ℕ) : ℝ) * t ^ (4 - 1) / 24 -
        ((6 : ℕ) : ℝ) * t ^ (6 - 1) / 720 + ((8 : ℕ) : ℝ) * t ^ (8 - 1) / 40320 -
        ((10 : ℕ) : ℝ) * t ^ (10 - 1) / 3628800) = sinLo9 t - sin t by
          unfold sinLo9 sinHi7; norm_num; ring) ▸ hd)
    (fun t ht => by linarith [sin_le_9_nn ht]) x hx
  linarith

/-- 全局（任意 `g : ℝ`）的 10 阶余弦下界。 -/
theorem cosLo10_le_cos (g : ℝ) : cosLo10 g ≤ cos g := by
  rcases le_total 0 g with hg | hg
  · exact cos_ge_10_nn hg
  · have h := cos_ge_10_nn (show 0 ≤ -g by linarith)
    rw [cos_neg] at h
    have heq : cosLo10 (-g) = cosLo10 g := by unfold cosLo10 cosHi8 cosLo6; ring
    linarith

/-- 全局（任意 `g : ℝ`）的 8 阶余弦上界。 -/
theorem cos_le_cosHi8 (g : ℝ) : cos g ≤ cosHi8 g := by
  rcases le_total 0 g with hg | hg
  · exact cos_le_8_nn hg
  · have h := cos_le_8_nn (show 0 ≤ -g by linarith)
    rw [cos_neg] at h
    have heq : cosHi8 (-g) = cosHi8 g := by unfold cosHi8 cosLo6; ring
    linarith

/-- `g ≤ 0` 时的 9 阶正弦下界与 7 阶正弦上界。 -/
theorem sinLo9_le_sin_of_nonpos {g : ℝ} (hg : g ≤ 0) : sinLo9 g ≤ sin g := by
  have h := sin_le_9_nn (show 0 ≤ -g by linarith)
  rw [sin_neg] at h
  have heq : sinLo9 (-g) = -sinLo9 g := by unfold sinLo9 sinHi7; ring
  linarith

theorem sin_le_sinHi7_of_nonpos {g : ℝ} (hg : g ≤ 0) : sin g ≤ sinHi7 g := by
  have h := sin_ge_7_nn (show 0 ≤ -g by linarith)
  rw [sin_neg] at h
  have heq : sinHi7 (-g) = -sinHi7 g := by unfold sinHi7; ring
  linarith

/-- `g ≥ 0` 时的 7 阶正弦下界与 9 阶正弦上界。 -/
theorem sinHi7_le_sin_of_nonneg {g : ℝ} (hg : 0 ≤ g) : sinHi7 g ≤ sin g := sin_ge_7_nn hg
theorem sin_le_sinLo9_of_nonneg {g : ℝ} (hg : 0 ≤ g) : sin g ≤ sinLo9 g := sin_le_9_nn hg

/-- 全实数上的 7 阶正弦余项界 `|sin g - sinHi7 g| ≤ |g|^9 / 362880`。 -/
theorem sin_taylor7_err_bound (g : ℝ) : |sin g - sinHi7 g| ≤ |g| ^ 9 / 362880 := by
  rcases le_total 0 g with hg | hg
  · have h1 := sin_ge_7_nn hg; have h2 := sin_le_9_nn hg
    rw [abs_of_nonneg hg, abs_of_nonneg (by linarith)]
    unfold sinLo9 at h2; linarith
  · have h1 := sinLo9_le_sin_of_nonpos hg; have h2 := sin_le_sinHi7_of_nonpos hg
    rw [abs_of_nonpos hg, abs_of_nonpos (by linarith)]
    unfold sinLo9 at h1
    have hneg : (-g) ^ 9 = -g ^ 9 := by ring
    linarith

/-- 全实数上的 3 阶正弦余项界 `|sin q - (q - q^3 / 6)| ≤ |q|^5 / 120`。 -/
theorem sin_taylor3_err_bound (q : ℝ) : |sin q - (q - q ^ 3 / 6)| ≤ |q| ^ 5 / 120 := by
  rcases le_total 0 q with hq | hq
  · have h1 := sin_ge_3_nn hq; have h2 := sin_le_5_nn hq
    rw [abs_of_nonneg hq, abs_of_nonneg (by linarith)]; linarith
  · have h1 := sin_ge_3_nn (show 0 ≤ -q by linarith)
    have h2 := sin_le_5_nn (show 0 ≤ -q by linarith)
    rw [sin_neg] at h1 h2
    rw [abs_of_nonpos hq, abs_of_nonpos (by linarith)]
    linarith

/-- 全实数上的 4 阶余弦余项界 `|cos q - (1 - q^2 / 2 + q^4 / 24)| ≤ |q|^6 / 720`。 -/
theorem cos_taylor4_err_bound (q : ℝ) :
    |cos q - (1 - q ^ 2 / 2 + q ^ 4 / 24)| ≤ |q| ^ 6 / 720 := by
  rcases le_total 0 q with hq | hq
  · have h1 := cos_ge_6_nn hq; have h2 := cos_le_4_nn hq
    rw [abs_of_nonneg hq, abs_of_nonpos (by linarith)]
    unfold cosLo6 at h1; linarith
  · have h1 := cos_ge_6_nn (show 0 ≤ -q by linarith)
    have h2 := cos_le_4_nn (show 0 ≤ -q by linarith)
    rw [cos_neg] at h1 h2
    rw [abs_of_nonpos hq, abs_of_nonpos (by linarith)]
    unfold cosLo6 at h1
    have h2eq : (-q) ^ 2 = q ^ 2 := by ring
    have h4eq : (-q) ^ 4 = q ^ 4 := by ring
    have h6eq : (-q) ^ 6 = q ^ 6 := by ring
    rw [h2eq, h4eq, h6eq] at h1
    rw [h2eq, h4eq] at h2
    rw [h6eq]; linarith

/-- Dottie 常数精确界：`0.739085 < X < 0.739086`。 -/
theorem dottie_X_bounds {X : ℝ} (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X) :
    (739085 / 1000000 : ℝ) < X ∧ X < (739086 / 1000000 : ℝ) := by
  have hanti : StrictAntiOn (fun t : ℝ => cos t - t) (Icc 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 1)
    · exact (continuous_cos.sub continuous_id).continuousOn
    · intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
      have hd : HasDerivAt (fun u : ℝ => cos u - u) (-sin t - 1) t :=
        (hasDerivAt_cos t).sub (hasDerivAt_id t)
      rw [hd.deriv]
      have hsn : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht'.1 (by linarith [ht'.2, Real.pi_gt_three])
      linarith
  have hlo : (0 : ℝ) < cos (739085 / 1000000) - 739085 / 1000000 := by
    have := cosLo10_le_cos (739085 / 1000000)
    unfold cosLo10 cosHi8 cosLo6 at this
    linarith
  have hhi : cos (739086 / 1000000) - 739086 / 1000000 < 0 := by
    have := cos_le_cosHi8 (739086 / 1000000)
    unfold cosHi8 cosLo6 at this
    linarith
  constructor
  · by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith
    · have := hanti ⟨hX0.le, hX1.le⟩ ⟨by norm_num, by norm_num⟩ hlt
      linarith
  · by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hlt
    · linarith
    · have := hanti ⟨by norm_num, by norm_num⟩ ⟨hX0.le, hX1.le⟩ hlt
      linarith

/-! ## 5. 纯整数 `powToBern` 引擎的实数可靠性定理 -/

theorem myFac_eq_factorial (n : ℕ) : Data.myFac n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Data.myFac, Nat.factorial_succ, ih]

theorem facList_getD_eq_factorial {i : ℕ} (hi : i < 65) :
    Data.facList.getD i 1 = i.factorial := by
  have h := Data.facList_sound
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  have h' := h i hi
  have hfl : Data.facList.length = 65 := by decide
  have hlen : i < Data.facList.length := by omega
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen,
    myFac_eq_factorial] using h'

/-- 一元整数幂基求值：`∑_{i=0}^{len-1} ps[i] * s^i`。 -/
def evalPow1 (ps : List Int) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range ps.length, (ps.getD i 0 : ℝ) * s ^ i

/-- 一元整数 Bernstein 基求值：`∑_{j=0}^{len-1} cs[j] * C(n, j) * s^j * (1 - s)^(n - j)`。 -/
def evalBern1 (cs : List Int) (s : ℝ) : ℝ :=
  let n := cs.length - 1
  ∑ j ∈ Finset.range cs.length,
    (cs.getD j 0 : ℝ) * (Nat.choose n j : ℝ) * s ^ j * (1 - s) ^ (n - j)

theorem evalBern1_pos_of_all_pos {cs : List Int} {s : ℝ}
    (hne : cs ≠ []) (hpos : cs.all (fun x => x > 0) = true) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 < evalBern1 cs s := by
  unfold evalBern1
  have hlen : 0 < cs.length := List.length_pos_of_ne_nil hne
  have hterm_nn : ∀ j ∈ Finset.range cs.length,
      0 ≤ (cs.getD j 0 : ℝ) * (Nat.choose (cs.length - 1) j : ℝ) *
        s ^ j * (1 - s) ^ (cs.length - 1 - j) := by
    intro j hj
    have hj' : j < cs.length := Finset.mem_range.mp hj
    have hc : 0 < cs.getD j 0 := by
      simp only [List.all_eq_true, decide_eq_true_eq] at hpos
      have hm : cs[j] ∈ cs := List.getElem_mem hj'
      have := hpos cs[j] hm
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj'] using this
    have hcR : (0 : ℝ) < (cs.getD j 0 : ℝ) := by exact_mod_cast hc
    have hch : (0 : ℝ) ≤ (Nat.choose (cs.length - 1) j : ℝ) := Nat.cast_nonneg _
    have h1 : 0 ≤ s ^ j := pow_nonneg hs0 j
    have h2 : 0 ≤ (1 - s) ^ (cs.length - 1 - j) := pow_nonneg (by linarith) _
    positivity
  have hsum_pos : 0 < ∑ j ∈ Finset.range cs.length,
      (Nat.choose (cs.length - 1) j : ℝ) * s ^ j * (1 - s) ^ (cs.length - 1 - j) := by
    have hbin := add_pow s (1 - s) (cs.length - 1)
    rw [show s + (1 - s) = 1 by ring, one_pow] at hbin
    have heq : ∑ j ∈ Finset.range cs.length,
        (Nat.choose (cs.length - 1) j : ℝ) * s ^ j * (1 - s) ^ (cs.length - 1 - j) = 1 := by
      have hsub : cs.length = cs.length - 1 + 1 := by omega
      calc ∑ j ∈ Finset.range cs.length,
            (Nat.choose (cs.length - 1) j : ℝ) * s ^ j * (1 - s) ^ (cs.length - 1 - j)
          = ∑ j ∈ Finset.range (cs.length - 1 + 1),
              s ^ j * (1 - s) ^ (cs.length - 1 - j) * (Nat.choose (cs.length - 1) j : ℝ) := by
            rw [hsub]; apply Finset.sum_congr rfl; intro j _; ring
        _ = 1 := hbin.symm
    linarith
  obtain ⟨j₀, hj₀, hgt⟩ : ∃ j ∈ Finset.range cs.length,
      0 < (Nat.choose (cs.length - 1) j : ℝ) * s ^ j * (1 - s) ^ (cs.length - 1 - j) := by
    by_contra hall; push Not at hall
    have : ∑ j ∈ Finset.range cs.length,
        (Nat.choose (cs.length - 1) j : ℝ) * s ^ j * (1 - s) ^ (cs.length - 1 - j) ≤ 0 :=
      Finset.sum_nonpos hall
    linarith
  have hj₀' : j₀ < cs.length := Finset.mem_range.mp hj₀
  have hc₀ : 0 < cs.getD j₀ 0 := by
    simp only [List.all_eq_true, decide_eq_true_eq] at hpos
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj₀'] using hpos cs[j₀] (List.getElem_mem hj₀')
  have hc₀R : (0 : ℝ) < (cs.getD j₀ 0 : ℝ) := by exact_mod_cast hc₀
  have hpos_j₀ : 0 < (cs.getD j₀ 0 : ℝ) * (Nat.choose (cs.length - 1) j₀ : ℝ) *
      s ^ j₀ * (1 - s) ^ (cs.length - 1 - j₀) := by
    have : (cs.getD j₀ 0 : ℝ) * (Nat.choose (cs.length - 1) j₀ : ℝ) *
        s ^ j₀ * (1 - s) ^ (cs.length - 1 - j₀) =
        (cs.getD j₀ 0 : ℝ) * ((Nat.choose (cs.length - 1) j₀ : ℝ) *
          s ^ j₀ * (1 - s) ^ (cs.length - 1 - j₀)) := by ring
    rw [this]; exact mul_pos hc₀R hgt
  exact Finset.sum_pos' hterm_nn ⟨j₀, hj₀, hpos_j₀⟩

/-- `powToBernStep.go` 的闭式求和刻画。 -/
private theorem powToBernStep_go_eq (n j : ℕ) (hn : n < 65) :
    ∀ (ps : List Int) (i : ℕ) (acc : Int) (c : ℕ),
      i + ps.length ≤ n + 1 →
      c = Nat.choose j i →
      Data.powToBernStep.go n j i ps acc c =
        acc + ∑ k ∈ Finset.range ps.length,
          (Int.ofNat ((i + k).factorial * (n - (i + k)).factorial * Nat.choose j (i + k))) *
            ps.getD k 0 := by
  intro ps
  induction ps with
  | nil => intro i acc c _ _; simp [Data.powToBernStep.go]
  | cons p rest ih =>
    intro i acc c hlen hc
    unfold Data.powToBernStep.go
    by_cases hgt : i > j
    · simp only [hgt, ↓reduceIte]
      have hzero : ∑ k ∈ Finset.range (rest.length + 1),
          (Int.ofNat ((i + k).factorial * (n - (i + k)).factorial * Nat.choose j (i + k))) *
            (p :: rest).getD k 0 = 0 := by
        apply Finset.sum_eq_zero; intro k _
        rw [Nat.choose_eq_zero_of_lt (by omega : j < i + k)]
        simp
      simp only [List.length_cons, hzero, add_zero]
    · simp only [hgt, ↓reduceIte]
      have hi_lt : i < 65 := by simp at hlen; omega
      have hni_lt : n - i < 65 := by omega
      have hfi : Data.facList.getD i 1 = i.factorial := facList_getD_eq_factorial hi_lt
      have hfni : Data.facList.getD (n - i) 1 = (n - i).factorial := facList_getD_eq_factorial hni_lt
      have hc_next : c * (j - i) / (i + 1) = Nat.choose j (i + 1) := by
        rw [hc]
        have hrec := Nat.choose_succ_right_eq j i
        -- hrec : j.choose (i + 1) * (i + 1) = j.choose i * (j - i)
        rw [← hrec, Nat.mul_div_cancel _ (Nat.succ_pos i)]
      rw [hfi, hfni, ih (i + 1) _ _ (by simp at hlen ⊢; omega) hc_next]
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, add_zero, hc]
      have hsum_eq : ∑ k ∈ Finset.range rest.length,
          (Int.ofNat ((i + 1 + k).factorial * (n - (i + 1 + k)).factorial *
            Nat.choose j (i + 1 + k))) * rest.getD k 0 =
          ∑ k ∈ Finset.range rest.length,
            (Int.ofNat ((i + (k + 1)).factorial * (n - (i + (k + 1))).factorial *
              Nat.choose j (i + (k + 1)))) * rest.getD k 0 := by
        apply Finset.sum_congr rfl; intro k _
        simp only [show i + 1 + k = i + (k + 1) by omega]
      rw [hsum_eq]; ring

theorem powToBernStep_eq {n j : ℕ} {ps : List Int} (hn : n < 65) (hlen : ps.length = n + 1) :
    Data.powToBernStep n ps j =
      ∑ i ∈ Finset.range (n + 1),
        (Int.ofNat (i.factorial * (n - i).factorial * Nat.choose j i)) * ps.getD i 0 := by
  unfold Data.powToBernStep
  have h := powToBernStep_go_eq n j hn ps 0 0 1 (by omega) (by simp)
  simpa [hlen] using h

/-- 核心无除法代数恒等式：
    `evalBern1 (powToBern1 ps) s = n! * evalPow1 ps s`。 -/
theorem evalBern1_powToBern1 {ps : List Int} (hne : ps ≠ []) (h65 : ps.length ≤ 65) (s : ℝ) :
    evalBern1 (Data.powToBern1 ps) s = ((ps.length - 1).factorial : ℝ) * evalPow1 ps s := by
  set n := ps.length - 1 with hn_def
  have hlen : ps.length = n + 1 := by
    have := List.length_pos_of_ne_nil hne; omega
  have hplen : (Data.powToBern1 ps).length = n + 1 := by
    simp [Data.powToBern1, ← hn_def]
  unfold evalBern1 evalPow1
  simp only [hplen, show n + 1 - 1 = n by omega, hlen]
  have hstep : ∀ j ∈ Finset.range (n + 1),
      ((Data.powToBern1 ps).getD j 0 : ℝ) =
        ∑ i ∈ Finset.range (n + 1),
          ((i.factorial * (n - i).factorial * Nat.choose j i : ℕ) : ℝ) * (ps.getD i 0 : ℝ) := by
    intro j hj
    have hj' : j < n + 1 := Finset.mem_range.mp hj
    have hget : (Data.powToBern1 ps).getD j 0 = Data.powToBernStep n ps j := by
      simp [Data.powToBern1, ← hn_def, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range hj']
    rw [hget, powToBernStep_eq (by omega) hlen]
    push_cast
    apply Finset.sum_congr rfl; intro x _
    rw [Int.ofNat_eq_natCast]; push_cast; ring
  trans ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1),
      (((i.factorial * (n - i).factorial * Nat.choose j i : ℕ) : ℝ) * (ps.getD i 0 : ℝ)) *
        (Nat.choose n j : ℝ) * s ^ j * (1 - s) ^ (n - j)
  · apply Finset.sum_congr rfl; intro j hj
    rw [hstep j hj, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i hi
  have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  -- 单项式恒等式：n! * s^i = ∑_{j=0}^n i!(n-i)! C(j,i) C(n,j) s^j (1-s)^(n-j)
  have hmono : ∑ j ∈ Finset.range (n + 1),
      ((i.factorial * (n - i).factorial * Nat.choose j i : ℕ) : ℝ) *
        (Nat.choose n j : ℝ) * s ^ j * (1 - s) ^ (n - j) = (n.factorial : ℝ) * s ^ i := by
    have hbin := add_pow s (1 - s) (n - i)
    rw [show s + (1 - s) = 1 by ring, one_pow] at hbin
    have hmul : (n.factorial : ℝ) * s ^ i =
        (n.factorial : ℝ) * s ^ i * ∑ k ∈ Finset.range (n - i + 1),
          s ^ k * (1 - s) ^ (n - i - k) * (Nat.choose (n - i) k : ℝ) := by
      rw [← hbin, mul_one]
    rw [hmul, Finset.mul_sum]
    have hsplit : ∑ j ∈ Finset.range (n + 1),
        ((i.factorial * (n - i).factorial * Nat.choose j i : ℕ) : ℝ) *
          (Nat.choose n j : ℝ) * s ^ j * (1 - s) ^ (n - j) =
        ∑ k ∈ Finset.range (n - i + 1),
          ((i.factorial * (n - i).factorial * Nat.choose (i + k) i : ℕ) : ℝ) *
            (Nat.choose n (i + k) : ℝ) * s ^ (i + k) * (1 - s) ^ (n - (i + k)) := by
      rw [show n + 1 = i + (n - i + 1) by omega, Finset.sum_range_add]
      have hzero : ∑ j ∈ Finset.range i,
          ((i.factorial * (n - i).factorial * Nat.choose j i : ℕ) : ℝ) *
            (Nat.choose n j : ℝ) * s ^ j * (1 - s) ^ (n - j) = 0 := by
        apply Finset.sum_eq_zero; intro j hj
        have hlt : j < i := Finset.mem_range.mp hj
        simp [Nat.choose_eq_zero_of_lt hlt]
      rw [hzero, zero_add]
    rw [hsplit]
    apply Finset.sum_congr rfl; intro k hk
    have hk_le : k ≤ n - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hnat : i.factorial * (n - i).factorial * Nat.choose (i + k) i * Nat.choose n (i + k) =
        n.factorial * Nat.choose (n - i) k := by
      have h1 : Nat.choose n (i + k) * Nat.choose (i + k) i =
          Nat.choose n i * Nat.choose (n - i) k := by
        have := Nat.choose_mul (n := n) (k := i + k) (s := i)
        simpa [show i + k - i = k by omega] using this
      have h2 : i.factorial * (n - i).factorial * Nat.choose n i = n.factorial := by
        have := Nat.choose_mul_factorial_mul_factorial hi_le
        linarith
      calc i.factorial * (n - i).factorial * Nat.choose (i + k) i * Nat.choose n (i + k)
          = i.factorial * (n - i).factorial * (Nat.choose n (i + k) * Nat.choose (i + k) i) := by ring
        _ = (i.factorial * (n - i).factorial * Nat.choose n i) * Nat.choose (n - i) k := by
            rw [h1]; ring
        _ = n.factorial * Nat.choose (n - i) k := by rw [h2]
    have hR : ((i.factorial * (n - i).factorial * Nat.choose (i + k) i : ℕ) : ℝ) *
        (Nat.choose n (i + k) : ℝ) = (n.factorial : ℝ) * (Nat.choose (n - i) k : ℝ) := by
      exact_mod_cast hnat
    have hpow : s ^ (i + k) = s ^ i * s ^ k := pow_add s i k
    have hsub : n - (i + k) = n - i - k := by omega
    rw [hR, hpow, hsub]; ring
  calc ∑ j ∈ Finset.range (n + 1),
        (((i.factorial * (n - i).factorial * Nat.choose j i : ℕ) : ℝ) * (ps.getD i 0 : ℝ)) *
          (Nat.choose n j : ℝ) * s ^ j * (1 - s) ^ (n - j)
      = (ps.getD i 0 : ℝ) * ∑ j ∈ Finset.range (n + 1),
          ((i.factorial * (n - i).factorial * Nat.choose j i : ℕ) : ℝ) *
            (Nat.choose n j : ℝ) * s ^ j * (1 - s) ^ (n - j) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    _ = (ps.getD i 0 : ℝ) * ((n.factorial : ℝ) * s ^ i) := by rw [hmono]
    _ = (n.factorial : ℝ) * ((ps.getD i 0 : ℝ) * s ^ i) := by ring

/-- 一元实数可靠性：`checkBernPos1 ps = true` ⇒ `∀ s ∈ [0, 1], 0 < evalPow1 ps s`。 -/
theorem evalPow1_pos_of_checkBernPos1 {ps : List Int} {s : ℝ}
    (hok : Data.checkBernPos1 ps = true) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 < evalPow1 ps s := by
  unfold Data.checkBernPos1 at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq] at hok
  obtain ⟨⟨hne, hlen⟩, hpos⟩ := hok
  have hbne : Data.powToBern1 ps ≠ [] := by
    intro h; simp [Data.powToBern1] at h
  have hbpos : 0 < evalBern1 (Data.powToBern1 ps) s :=
    evalBern1_pos_of_all_pos hbne hpos hs0 hs1
  rw [evalBern1_powToBern1 hne (by omega) s] at hbpos
  have hfpos : (0 : ℝ) < ((ps.length - 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (ps.length - 1)
  nlinarith

/-- 二元整数幂基求值。 -/
def evalPow2 (P : List (List Int)) (s t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range P.length, evalPow1 (P.getD i []) t * s ^ i

/-- 三元整数幂基求值。 -/
def evalPow3 (P : List (List (List Int))) (s t u : ℝ) : ℝ :=
  ∑ i ∈ Finset.range P.length, evalPow2 (P.getD i []) t u * s ^ i

/-- 线性性：对整数列表 `powToBern1` 的实数线性组合等于先组合后 `powToBern1`。 -/
private theorem evalBern1_powToBern1_real {n : ℕ} (fn : ℕ → ℝ) (s : ℝ) :
    ∑ j ∈ Finset.range (n + 1),
      (∑ i ∈ Finset.range (n + 1),
        ((i.factorial * (n - i).factorial * Nat.choose j i : ℕ) : ℝ) * fn i) *
      (Nat.choose n j : ℝ) * s ^ j * (1 - s) ^ (n - j) =
    (n.factorial : ℝ) * ∑ i ∈ Finset.range (n + 1), fn i * s ^ i := by
  trans ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1),
      (((i.factorial * (n - i).factorial * Nat.choose j i : ℕ) : ℝ) * fn i) *
        (Nat.choose n j : ℝ) * s ^ j * (1 - s) ^ (n - j)
  · apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i hi
  have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hmono : ∑ j ∈ Finset.range (n + 1),
      ((i.factorial * (n - i).factorial * Nat.choose j i : ℕ) : ℝ) *
        (Nat.choose n j : ℝ) * s ^ j * (1 - s) ^ (n - j) = (n.factorial : ℝ) * s ^ i := by
    have hbin := add_pow s (1 - s) (n - i)
    rw [show s + (1 - s) = 1 by ring, one_pow] at hbin
    have hmul : (n.factorial : ℝ) * s ^ i =
        (n.factorial : ℝ) * s ^ i * ∑ k ∈ Finset.range (n - i + 1),
          s ^ k * (1 - s) ^ (n - i - k) * (Nat.choose (n - i) k : ℝ) := by
      rw [← hbin, mul_one]
    rw [hmul, Finset.mul_sum]
    have hsplit : ∑ j ∈ Finset.range (n + 1),
        ((i.factorial * (n - i).factorial * Nat.choose j i : ℕ) : ℝ) *
          (Nat.choose n j : ℝ) * s ^ j * (1 - s) ^ (n - j) =
        ∑ k ∈ Finset.range (n - i + 1),
          ((i.factorial * (n - i).factorial * Nat.choose (i + k) i : ℕ) : ℝ) *
            (Nat.choose n (i + k) : ℝ) * s ^ (i + k) * (1 - s) ^ (n - (i + k)) := by
      rw [show n + 1 = i + (n - i + 1) by omega, Finset.sum_range_add]
      have hzero : ∑ j ∈ Finset.range i,
          ((i.factorial * (n - i).factorial * Nat.choose j i : ℕ) : ℝ) *
            (Nat.choose n j : ℝ) * s ^ j * (1 - s) ^ (n - j) = 0 := by
        apply Finset.sum_eq_zero; intro j hj
        simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj)]
      rw [hzero, zero_add]
    rw [hsplit]
    apply Finset.sum_congr rfl; intro k hk
    have hk_le : k ≤ n - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hnat : i.factorial * (n - i).factorial * Nat.choose (i + k) i * Nat.choose n (i + k) =
        n.factorial * Nat.choose (n - i) k := by
      have h1 : Nat.choose n (i + k) * Nat.choose (i + k) i =
          Nat.choose n i * Nat.choose (n - i) k := by
        have := Nat.choose_mul (n := n) (k := i + k) (s := i)
        simpa [show i + k - i = k by omega] using this
      have h2 : i.factorial * (n - i).factorial * Nat.choose n i = n.factorial := by
        have := Nat.choose_mul_factorial_mul_factorial hi_le; linarith
      calc i.factorial * (n - i).factorial * Nat.choose (i + k) i * Nat.choose n (i + k)
          = i.factorial * (n - i).factorial * (Nat.choose n (i + k) * Nat.choose (i + k) i) := by ring
        _ = (i.factorial * (n - i).factorial * Nat.choose n i) * Nat.choose (n - i) k := by
            rw [h1]; ring
        _ = n.factorial * Nat.choose (n - i) k := by rw [h2]
    have hR : ((i.factorial * (n - i).factorial * Nat.choose (i + k) i : ℕ) : ℝ) *
        (Nat.choose n (i + k) : ℝ) = (n.factorial : ℝ) * (Nat.choose (n - i) k : ℝ) := by
      exact_mod_cast hnat
    rw [hR, pow_add s i k, show n - (i + k) = n - i - k by omega]; ring
  calc ∑ j ∈ Finset.range (n + 1),
        (((i.factorial * (n - i).factorial * Nat.choose j i : ℕ) : ℝ) * fn i) *
          (Nat.choose n j : ℝ) * s ^ j * (1 - s) ^ (n - j)
      = fn i * ∑ j ∈ Finset.range (n + 1),
          ((i.factorial * (n - i).factorial * Nat.choose j i : ℕ) : ℝ) *
            (Nat.choose n j : ℝ) * s ^ j * (1 - s) ^ (n - j) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    _ = fn i * ((n.factorial : ℝ) * s ^ i) := by rw [hmono]
    _ = (n.factorial : ℝ) * (fn i * s ^ i) := by ring

/-- 二元实数可靠性：`checkBernPos2 P = true` ⇒ `∀ s, t ∈ [0, 1], 0 < evalPow2 P s t`。 -/
theorem evalPow2_pos_of_checkBernPos2 {P : List (List Int)} {s t : ℝ}
    (hok : Data.checkBernPos2 P = true) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < evalPow2 P s t := by
  cases P with
  | nil => simp [Data.checkBernPos2] at hok
  | cons r0 rest =>
    set rows := r0 :: rest
    set n₁ := rows.length - 1
    set m := r0.length
    have hn₁_eq : rows.length = n₁ + 1 := by simp [rows, n₁]
    dsimp only [Data.checkBernPos2, rows] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨hm0, hm65⟩, hn65⟩, hrowlen⟩, hcols⟩ := hok
    have hrowlen' : ∀ i < rows.length, (rows.getD i []).length = m := by
      intro i hi
      have hmem : rows[i] ∈ rows := List.getElem_mem hi
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hrowlen rows[i] hmem
    have hbern_pos : ∀ j < m,
        0 < evalPow1 ((Data.transposeInt m (rows.map Data.powToBern1)).getD j []) s := by
      intro j hj
      have hlen : j < (Data.transposeInt m (rows.map Data.powToBern1)).length := by
        simp [Data.transposeInt, hj]
      have hmem : (Data.transposeInt m (rows.map Data.powToBern1)).getD j [] ∈
          Data.transposeInt m (rows.map Data.powToBern1) := by
        have hget : (Data.transposeInt m (rows.map Data.powToBern1)).getD j [] =
            (Data.transposeInt m (rows.map Data.powToBern1))[j]'hlen := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
        rw [hget]; exact List.getElem_mem hlen
      exact evalPow1_pos_of_checkBernPos1 (hcols _ hmem) hs0 hs1
    set n₂ := m - 1
    have hm_eq : m = n₂ + 1 := by omega
    -- 交换求和并沿轴 1 应用 `evalBern1_powToBern1_real`
    have hident : (n₂.factorial : ℝ) * evalPow2 rows s t =
        ∑ j ∈ Finset.range m,
          evalPow1 ((Data.transposeInt m (rows.map Data.powToBern1)).getD j []) s *
          (Nat.choose n₂ j : ℝ) * t ^ j * (1 - t) ^ (n₂ - j) := by
      have hsum_rows : ∀ i ∈ Finset.range rows.length,
          (n₂.factorial : ℝ) * evalPow1 (rows.getD i []) t =
            evalBern1 (Data.powToBern1 (rows.getD i [])) t := by
        intro i hi
        have hi' : i < rows.length := Finset.mem_range.mp hi
        have hlen_i := hrowlen' i hi'
        have hne_i : rows.getD i [] ≠ [] := by intro h; rw [h] at hlen_i; simp at hlen_i; omega
        rw [evalBern1_powToBern1 hne_i (by omega) t, hlen_i]
      unfold evalPow2
      rw [Finset.mul_sum]
      trans ∑ i ∈ Finset.range rows.length,
          evalBern1 (Data.powToBern1 (rows.getD i [])) t * s ^ i
      · apply Finset.sum_congr rfl; intro i hi
        rw [← hsum_rows i hi]; ring
      have hlen_bi : ∀ i ∈ Finset.range rows.length,
          (Data.powToBern1 (rows.getD i [])).length = m := by
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have hl := hrowlen' i hi'
        simp only [Data.powToBern1, List.length_map, List.length_range, hl]; omega
      trans ∑ i ∈ Finset.range rows.length, ∑ j ∈ Finset.range m,
          ((Data.powToBern1 (rows.getD i [])).getD j 0 : ℝ) * s ^ i *
            (Nat.choose n₂ j : ℝ) * t ^ j * (1 - t) ^ (n₂ - j)
      · apply Finset.sum_congr rfl; intro i hi
        unfold evalBern1
        rw [hlen_bi i hi, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro j _
        simp only [show m - 1 = n₂ by omega]; ring
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j hj
      have hj' : j < m := Finset.mem_range.mp hj
      unfold evalPow1
      have hclen : ((Data.transposeInt m (rows.map Data.powToBern1)).getD j []).length =
          rows.length := by
        simp [Data.transposeInt, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_range hj']
      rw [hclen, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i hi
      have hi' : i < rows.length := Finset.mem_range.mp hi
      have hent : ((Data.transposeInt m (rows.map Data.powToBern1)).getD j []).getD i 0 =
          (Data.powToBern1 (rows.getD i [])).getD j 0 := by
        simp [Data.transposeInt, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_range hj', List.getElem?_eq_getElem hi']
      rw [hent]
    have hrhs_pos : 0 < ∑ j ∈ Finset.range m,
        evalPow1 ((Data.transposeInt m (rows.map Data.powToBern1)).getD j []) s *
        (Nat.choose n₂ j : ℝ) * t ^ j * (1 - t) ^ (n₂ - j) := by
      have hbin := add_pow t (1 - t) n₂
      rw [show t + (1 - t) = 1 by ring, one_pow] at hbin
      have hsum1 : ∑ j ∈ Finset.range m,
          (Nat.choose n₂ j : ℝ) * t ^ j * (1 - t) ^ (n₂ - j) = 1 := by
        calc ∑ j ∈ Finset.range m,
              (Nat.choose n₂ j : ℝ) * t ^ j * (1 - t) ^ (n₂ - j)
            = ∑ j ∈ Finset.range (n₂ + 1),
                t ^ j * (1 - t) ^ (n₂ - j) * (Nat.choose n₂ j : ℝ) := by
              rw [hm_eq]; apply Finset.sum_congr rfl; intro j _; ring
          _ = 1 := hbin.symm
      obtain ⟨j₀, hj₀, hgt⟩ : ∃ j ∈ Finset.range m,
          0 < (Nat.choose n₂ j : ℝ) * t ^ j * (1 - t) ^ (n₂ - j) := by
        by_contra hall; push Not at hall
        linarith [Finset.sum_nonpos hall]
      refine Finset.sum_pos' ?_ ⟨j₀, hj₀, ?_⟩
      · intro j hj
        have h1 := (hbern_pos j (Finset.mem_range.mp hj)).le
        have h2 : 0 ≤ (Nat.choose n₂ j : ℝ) := Nat.cast_nonneg _
        have h3 : 0 ≤ t ^ j := pow_nonneg ht0 j
        have h4 : 0 ≤ (1 - t) ^ (n₂ - j) := pow_nonneg (by linarith) _
        positivity
      · have h1 := hbern_pos j₀ (Finset.mem_range.mp hj₀)
        have : evalPow1 ((Data.transposeInt m (rows.map Data.powToBern1)).getD j₀ []) s *
            (Nat.choose n₂ j₀ : ℝ) * t ^ j₀ * (1 - t) ^ (n₂ - j₀) =
            evalPow1 ((Data.transposeInt m (rows.map Data.powToBern1)).getD j₀ []) s *
            ((Nat.choose n₂ j₀ : ℝ) * t ^ j₀ * (1 - t) ^ (n₂ - j₀)) := by ring
        rw [this]; exact mul_pos h1 hgt
    have hfpos : (0 : ℝ) < (n₂.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n₂
    nlinarith

/-- 三元实数可靠性：`checkBernPos3 P = true` 且 `n₂ ≤ n₃` ⇒ `∀ s, t, u ∈ [0, 1], 0 < evalPow3 P s t u`。
    （注：`Data.checkBernPos3` 外层转置使用 `n₃`，故对 `n₂ ≤ n₃` 的盒，`0..n₂-1` 索引精确无截断。） -/
theorem evalPow3_pos_of_checkBernPos3 {P : List (List (List Int))} {s t u : ℝ}
    (hok : Data.checkBernPos3 P = true)
    (hn23 : (P.getD 0 []).length ≤ ((P.getD 0 []).getD 0 []).length)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 < evalPow3 P s t u := by
  cases P with
  | nil => simp [Data.checkBernPos3] at hok
  | cons m0 rest =>
    cases m0 with
    | nil => simp [Data.checkBernPos3] at hok
    | cons r0 mrest =>
      set cube := (r0 :: mrest) :: rest
      set n₂ := (r0 :: mrest).length
      set n₃ := r0.length
      dsimp only [Data.checkBernPos3, cube] at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.mem_range, beq_iff_eq] at hok
      obtain ⟨⟨⟨⟨⟨⟨hn₂0, hn₃0⟩, hn₁65⟩, hn₂65⟩, hn₃65⟩, hshapes⟩, haxis0⟩ := hok
      set R : List (List (List Int)) := cube.map (fun mat =>
        Data.transposeInt n₃ ((Data.transposeInt n₃ (mat.map Data.powToBern1)).map Data.powToBern1))
      have hR_pos : ∀ j < n₂, ∀ k < n₃,
          0 < evalPow1 (R.map (fun mat => (mat.getD j []).getD k 0)) s := by
        intro j hj k hk
        exact evalPow1_pos_of_checkBernPos1 (haxis0 j hj k hk) hs0 hs1
      have hshape_i : ∀ i < cube.length, (cube.getD i []).length = n₂ ∧
          ∀ j < n₂, ((cube.getD i []).getD j []).length = n₃ := by
        intro i hi
        have hmi := hshapes cube[i] (List.getElem_mem hi)
        have hget : cube.getD i [] = cube[i] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        rw [hget]
        refine ⟨hmi.1, fun j hj => ?_⟩
        have hmj := hmi.2 (cube[i][j]'(by omega)) (List.getElem_mem (by omega))
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < cube[i].length)]
          using hmj
      set d₂ := n₂ - 1
      set d₃ := n₃ - 1
      have hn₂_eq : n₂ = d₂ + 1 := by omega
      have hn₃_eq : n₃ = d₃ + 1 := by omega
      -- 将每片 mat 的 (d₂! * d₃!) * evalPow2 mat t u 展开成 Bernstein 双和
      have hslice : ∀ i ∈ Finset.range cube.length,
          (d₂.factorial : ℝ) * (d₃.factorial : ℝ) * evalPow2 (cube.getD i []) t u =
            ∑ j ∈ Finset.range n₂, ∑ k ∈ Finset.range n₃,
              (((R.getD i []).getD j []).getD k 0 : ℝ) *
                ((Nat.choose d₂ j : ℝ) * t ^ j * (1 - t) ^ (d₂ - j)) *
                ((Nat.choose d₃ k : ℝ) * u ^ k * (1 - u) ^ (d₃ - k)) := by
        intro i hi
        have hi' := Finset.mem_range.mp hi
        obtain ⟨hmlen, hrlen⟩ := hshape_i i hi'
        set mat := cube.getD i []
        -- 先沿轴 2 (u) 应用 `evalBern1_powToBern1`
        have hstep_u : (d₃.factorial : ℝ) * evalPow2 mat t u =
            ∑ k ∈ Finset.range n₃,
              evalPow1 ((Data.transposeInt n₃ (mat.map Data.powToBern1)).getD k []) t *
                ((Nat.choose d₃ k : ℝ) * u ^ k * (1 - u) ^ (d₃ - k)) := by
          unfold evalPow2
          rw [Finset.mul_sum]
          trans ∑ j ∈ Finset.range mat.length,
              evalBern1 (Data.powToBern1 (mat.getD j [])) u * t ^ j
          · apply Finset.sum_congr rfl; intro j hj
            have hj' : j < n₂ := by rw [← hmlen]; exact Finset.mem_range.mp hj
            have hlj := hrlen j hj'
            have hnej : mat.getD j [] ≠ [] := by intro h; rw [h] at hlj; simp at hlj; omega
            rw [evalBern1_powToBern1 hnej (by omega) u, hlj]; ring
          trans ∑ j ∈ Finset.range mat.length, ∑ k ∈ Finset.range n₃,
              ((Data.powToBern1 (mat.getD j [])).getD k 0 : ℝ) * t ^ j *
                ((Nat.choose d₃ k : ℝ) * u ^ k * (1 - u) ^ (d₃ - k))
          · apply Finset.sum_congr rfl; intro j hj
            have hj' : j < n₂ := by rw [← hmlen]; exact Finset.mem_range.mp hj
            have hlen_p : (Data.powToBern1 (mat.getD j [])).length = n₃ := by
              have hl := hrlen j hj'
              simp only [Data.powToBern1, List.length_map, List.length_range, hl]; omega
            unfold evalBern1
            rw [hlen_p, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro k _
            simp only [show n₃ - 1 = d₃ by omega]; ring
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro k hk
          have hk' := Finset.mem_range.mp hk
          unfold evalPow1
          have hclen : ((Data.transposeInt n₃ (mat.map Data.powToBern1)).getD k []).length =
              mat.length := by
            simp [Data.transposeInt, List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_range hk']
          rw [hclen, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro j hj
          have hj' := Finset.mem_range.mp hj
          have hent : ((Data.transposeInt n₃ (mat.map Data.powToBern1)).getD k []).getD j 0 =
              (Data.powToBern1 (mat.getD j [])).getD k 0 := by
            simp [Data.transposeInt, List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_range hk', List.getElem?_eq_getElem hj']
          rw [hent]
        -- 再沿轴 1 (t) 应用 `evalBern1_powToBern1`
        have hRi : R.getD i [] = Data.transposeInt n₃
            ((Data.transposeInt n₃ (mat.map Data.powToBern1)).map Data.powToBern1) := by
          simp [R, mat, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi']
        calc (d₂.factorial : ℝ) * (d₃.factorial : ℝ) * evalPow2 mat t u
            = (d₂.factorial : ℝ) * ((d₃.factorial : ℝ) * evalPow2 mat t u) := by ring
          _ = ∑ k ∈ Finset.range n₃,
                ((d₂.factorial : ℝ) *
                  evalPow1 ((Data.transposeInt n₃ (mat.map Data.powToBern1)).getD k []) t) *
                ((Nat.choose d₃ k : ℝ) * u ^ k * (1 - u) ^ (d₃ - k)) := by
              rw [hstep_u, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro k _; ring
          _ = ∑ k ∈ Finset.range n₃, ∑ j ∈ Finset.range n₂,
                (((R.getD i []).getD j []).getD k 0 : ℝ) *
                  ((Nat.choose d₂ j : ℝ) * t ^ j * (1 - t) ^ (d₂ - j)) *
                  ((Nat.choose d₃ k : ℝ) * u ^ k * (1 - u) ^ (d₃ - k)) := by
              apply Finset.sum_congr rfl; intro k hk
              have hk' := Finset.mem_range.mp hk
              set col := (Data.transposeInt n₃ (mat.map Data.powToBern1)).getD k []
              have hclen : col.length = n₂ := by
                simp [col, Data.transposeInt, hmlen, List.getD_eq_getElem?_getD,
                  List.getElem?_map, List.getElem?_range hk']
              have hcne : col ≠ [] := by intro h; rw [h] at hclen; simp at hclen
              have hbt := evalBern1_powToBern1 hcne (by omega) t
              rw [hclen] at hbt
              rw [show d₂.factorial = (n₂ - 1).factorial from rfl, ← hbt]
              unfold evalBern1
              have hplen : (Data.powToBern1 col).length = n₂ := by
                simp only [Data.powToBern1, List.length_map, List.length_range, hclen]; omega
              rw [hplen, Finset.sum_mul]
              apply Finset.sum_congr rfl; intro j hj
              have hj' := Finset.mem_range.mp hj
              have hj3 : j < n₃ := lt_of_lt_of_le hj' (by simpa [cube, n₂, n₃] using hn23)
              have hent : ((R.getD i []).getD j []).getD k 0 =
                  (Data.powToBern1 col).getD j 0 := by
                rw [hRi]
                simp [col, Data.transposeInt, List.getD_eq_getElem?_getD,
                  List.getElem?_map, List.getElem?_range hj3, List.getElem?_range hk']
              rw [hent, show n₂ - 1 = d₂ by omega]; ring
          _ = _ := Finset.sum_comm
      have htot : (d₂.factorial : ℝ) * (d₃.factorial : ℝ) * evalPow3 cube s t u =
          ∑ j ∈ Finset.range n₂, ∑ k ∈ Finset.range n₃,
            evalPow1 (R.map (fun mat => (mat.getD j []).getD k 0)) s *
              ((Nat.choose d₂ j : ℝ) * t ^ j * (1 - t) ^ (d₂ - j)) *
              ((Nat.choose d₃ k : ℝ) * u ^ k * (1 - u) ^ (d₃ - k)) := by
        unfold evalPow3
        rw [Finset.mul_sum]
        trans ∑ i ∈ Finset.range cube.length, ∑ j ∈ Finset.range n₂, ∑ k ∈ Finset.range n₃,
            (((R.getD i []).getD j []).getD k 0 : ℝ) * s ^ i *
              ((Nat.choose d₂ j : ℝ) * t ^ j * (1 - t) ^ (d₂ - j)) *
              ((Nat.choose d₃ k : ℝ) * u ^ k * (1 - u) ^ (d₃ - k))
        · apply Finset.sum_congr rfl; intro i hi
          rw [show (d₂.factorial : ℝ) * (d₃.factorial : ℝ) * (evalPow2 (cube.getD i []) t u * s ^ i) =
            ((d₂.factorial : ℝ) * (d₃.factorial : ℝ) * evalPow2 (cube.getD i []) t u) * s ^ i by ring,
            hslice i hi, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro k _; ring
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro k _
        unfold evalPow1
        have hlenR : (R.map (fun mat => (mat.getD j []).getD k 0)).length = cube.length := by
          simp [R]
        rw [hlenR, Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i hi
        have hi' := Finset.mem_range.mp hi
        have hent : (R.map (fun mat => (mat.getD j []).getD k 0)).getD i 0 =
            ((R.getD i []).getD j []).getD k 0 := by
          simp [List.getD_eq_getElem?_getD, show i < R.length by simp [R]; exact hi']
        rw [hent]
      -- 双 Bernstein 权重非负且总和为 1，每项系数严格正
      have hsum_t : ∑ j ∈ Finset.range n₂, (Nat.choose d₂ j : ℝ) * t ^ j * (1 - t) ^ (d₂ - j) = 1 := by
        have h := add_pow t (1 - t) d₂
        rw [show t + (1 - t) = 1 by ring, one_pow] at h
        calc ∑ j ∈ Finset.range n₂, (Nat.choose d₂ j : ℝ) * t ^ j * (1 - t) ^ (d₂ - j)
            = ∑ j ∈ Finset.range (d₂ + 1), t ^ j * (1 - t) ^ (d₂ - j) * (Nat.choose d₂ j : ℝ) := by
              rw [hn₂_eq]; apply Finset.sum_congr rfl; intro j _; ring
          _ = 1 := h.symm
      have hsum_u : ∑ k ∈ Finset.range n₃, (Nat.choose d₃ k : ℝ) * u ^ k * (1 - u) ^ (d₃ - k) = 1 := by
        have h := add_pow u (1 - u) d₃
        rw [show u + (1 - u) = 1 by ring, one_pow] at h
        calc ∑ k ∈ Finset.range n₃, (Nat.choose d₃ k : ℝ) * u ^ k * (1 - u) ^ (d₃ - k)
            = ∑ k ∈ Finset.range (d₃ + 1), u ^ k * (1 - u) ^ (d₃ - k) * (Nat.choose d₃ k : ℝ) := by
              rw [hn₃_eq]; apply Finset.sum_congr rfl; intro k _; ring
          _ = 1 := h.symm
      obtain ⟨j₀, hj₀, hgt_t⟩ : ∃ j ∈ Finset.range n₂,
          0 < (Nat.choose d₂ j : ℝ) * t ^ j * (1 - t) ^ (d₂ - j) := by
        by_contra hall; push Not at hall; linarith [Finset.sum_nonpos hall]
      obtain ⟨k₀, hk₀, hgt_u⟩ : ∃ k ∈ Finset.range n₃,
          0 < (Nat.choose d₃ k : ℝ) * u ^ k * (1 - u) ^ (d₃ - k) := by
        by_contra hall; push Not at hall; linarith [Finset.sum_nonpos hall]
      have hwt_nn : ∀ j k,
          0 ≤ (Nat.choose d₂ j : ℝ) * t ^ j * (1 - t) ^ (d₂ - j) ∧
          0 ≤ (Nat.choose d₃ k : ℝ) * u ^ k * (1 - u) ^ (d₃ - k) := by
        intro j k
        have h1t : 0 ≤ 1 - t := by linarith
        have h1u : 0 ≤ 1 - u := by linarith
        exact ⟨by positivity, by positivity⟩
      have hterm_nn : ∀ j ∈ Finset.range n₂, ∀ k ∈ Finset.range n₃,
          0 ≤ evalPow1 (R.map (fun mat => (mat.getD j []).getD k 0)) s *
            ((Nat.choose d₂ j : ℝ) * t ^ j * (1 - t) ^ (d₂ - j)) *
            ((Nat.choose d₃ k : ℝ) * u ^ k * (1 - u) ^ (d₃ - k)) := by
        intro j hj k hk
        have h1 := (hR_pos j (Finset.mem_range.mp hj) k (Finset.mem_range.mp hk)).le
        have ⟨h2, h3⟩ := hwt_nn j k
        positivity
      have hpos_j0 : 0 < ∑ k ∈ Finset.range n₃,
          evalPow1 (R.map (fun mat => (mat.getD j₀ []).getD k 0)) s *
            ((Nat.choose d₂ j₀ : ℝ) * t ^ j₀ * (1 - t) ^ (d₂ - j₀)) *
            ((Nat.choose d₃ k : ℝ) * u ^ k * (1 - u) ^ (d₃ - k)) := by
        refine Finset.sum_pos' (hterm_nn j₀ hj₀) ⟨k₀, hk₀, ?_⟩
        have h1 := hR_pos j₀ (Finset.mem_range.mp hj₀) k₀ (Finset.mem_range.mp hk₀)
        positivity
      have hrhs_pos : 0 < ∑ j ∈ Finset.range n₂, ∑ k ∈ Finset.range n₃,
          evalPow1 (R.map (fun mat => (mat.getD j []).getD k 0)) s *
            ((Nat.choose d₂ j : ℝ) * t ^ j * (1 - t) ^ (d₂ - j)) *
            ((Nat.choose d₃ k : ℝ) * u ^ k * (1 - u) ^ (d₃ - k)) :=
        Finset.sum_pos' (fun j hj => Finset.sum_nonneg (hterm_nn j hj)) ⟨j₀, hj₀, hpos_j0⟩
      have hf2 : (0 : ℝ) < (d₂.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d₂
      have hf3 : (0 : ℝ) < (d₃.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d₃
      have hf23 : (0 : ℝ) < (d₂.factorial : ℝ) * (d₃.factorial : ℝ) := mul_pos hf2 hf3
      nlinarith

/-! ### `Lean17JData` 全部 99 个证书盒的实数正性推论 -/

theorem paG1Boxes_real_pos {b : Data.Box2Cert} (hb : b ∈ Data.paG1Boxes)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < evalPow2 b.poly s t :=
  evalPow2_pos_of_checkBernPos2 ((List.all_eq_true.mp Data.paG1Boxes_pos) b hb) hs.1 hs.2 ht.1 ht.2

theorem paG2Boxes_real_pos {b : Data.Box2Cert} (hb : b ∈ Data.paG2Boxes)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < evalPow2 b.poly s t :=
  evalPow2_pos_of_checkBernPos2 ((List.all_eq_true.mp Data.paG2Boxes_pos) b hb) hs.1 hs.2 ht.1 ht.2

theorem paY3Boxes_real_pos {b : Data.Box2Cert} (hb : b ∈ Data.paY3Boxes)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < evalPow2 b.poly s t :=
  evalPow2_pos_of_checkBernPos2 ((List.all_eq_true.mp Data.paY3Boxes_pos) b hb) hs.1 hs.2 ht.1 ht.2

theorem job1Certs_real_pos {b : Data.Job12Cert} (hb : b ∈ Data.job1Certs)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < evalPow2 b.poly s t :=
  evalPow2_pos_of_checkBernPos2 ((List.all_eq_true.mp Data.job1Certs_pos) b hb) hs.1 hs.2 ht.1 ht.2

theorem job2Certs_real_pos {b : Data.Job12Cert} (hb : b ∈ Data.job2Certs)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < evalPow2 b.poly s t :=
  evalPow2_pos_of_checkBernPos2 ((List.all_eq_true.mp Data.job2Certs_pos) b hb) hs.1 hs.2 ht.1 ht.2

theorem job3Certs_real_pos {b : Data.Job3Cert} (hb : b ∈ Data.job3Certs)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < evalPow2 b.poly s t :=
  evalPow2_pos_of_checkBernPos2 ((List.all_eq_true.mp Data.job3Certs_pos) b hb) hs.1 hs.2 ht.1 ht.2

theorem job0Certs_n2_le_n3 :
    Data.job0Certs.all (fun b => (b.poly.getD 0 []).length ≤ ((b.poly.getD 0 []).getD 0 []).length) = true := by
  decide

theorem job0Certs_real_pos {b : Data.Job0Cert} (hb : b ∈ Data.job0Certs)
    {s t u : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < evalPow3 b.poly s t u := by
  have hn23 : (b.poly.getD 0 []).length ≤ ((b.poly.getD 0 []).getD 0 []).length := by
    simpa [decide_eq_true_eq] using (List.all_eq_true.mp job0Certs_n2_le_n3) b hb
  exact evalPow3_pos_of_checkBernPos3 ((List.all_eq_true.mp Data.job0Certs_pos) b hb)
    hn23 hs.1 hs.2 ht.1 ht.2 hu.1 hu.2

/-! ## 6. 精确 ODE 下界比较引理、`odeK0` 单调性与初值界 -/

/-- 前向 ODE 严格下解比较定理：若 `p a ≤ x a` 且 `[a, b]` 上 `p'(g) < odeR U g (p g)`，
    则全程 `p g ≤ x g`。 -/
theorem ode_subsolution_forward {U a b : ℝ} {p p' x : ℝ → ℝ}
    (_hab : a ≤ b)
    (hp : ∀ g ∈ Icc a b, HasDerivAt p (p' g) g)
    (hx : ∀ g ∈ Icc a b, HasDerivAt x (DT.odeR U g (x g)) g)
    (hinit : p a ≤ x a)
    (hsub : ∀ g ∈ Icc a b, p' g < DT.odeR U g (p g)) :
    ∀ g ∈ Icc a b, p g ≤ x g := by
  intro g hg
  by_contra hlt; push Not at hlt
  let S : Set ℝ := {t ∈ Icc a g | x t < p t}
  have hS_ne : S.Nonempty := ⟨g, ⟨hg.1, le_rfl⟩, hlt⟩
  have hS_bdd : BddBelow S := ⟨a, fun t ht => ht.1.1⟩
  let t₀ := sInf S
  have ht₀_mem : t₀ ∈ Icc a g := ⟨le_csInf hS_ne (fun t ht => ht.1.1),
    csInf_le hS_bdd ⟨⟨hg.1, le_rfl⟩, hlt⟩⟩
  have ht₀_ab : t₀ ∈ Icc a b := ⟨ht₀_mem.1, ht₀_mem.2.trans hg.2⟩
  have hcont : ContinuousOn (fun t => x t - p t) (Icc a b) := fun t ht =>
    ((hx t ht).sub (hp t ht)).continuousAt.continuousWithinAt
  have hle_t₀ : p t₀ ≤ x t₀ := by
    by_contra hcontra; push Not at hcontra
    have hgt_a : a < t₀ := lt_of_le_of_ne ht₀_mem.1 (fun heq => by rw [← heq] at hcontra; linarith)
    obtain ⟨ε, hε, hball⟩ := Metric.continuousWithinAt_iff.mp (hcont t₀ ht₀_ab)
      (p t₀ - x t₀) (by linarith)
    let t₁ := max a (t₀ - ε / 2)
    have ht₁_lt : t₁ < t₀ := max_lt hgt_a (by linarith)
    have ht₁_ge : a ≤ t₁ := le_max_left _ _
    have hdist : dist t₁ t₀ < ε := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht₁_lt)]
      linarith [le_max_right a (t₀ - ε / 2)]
    have := hball ⟨ht₁_ge, ht₁_lt.le.trans ht₀_ab.2⟩ hdist
    rw [Real.dist_eq] at this
    have ht₁_S : t₁ ∈ S := ⟨⟨ht₁_ge, ht₁_lt.le.trans ht₀_mem.2⟩, by
      linarith [(abs_lt.mp this).2]⟩
    linarith [csInf_le hS_bdd ht₁_S]
  have hx_eq_p : x t₀ = p t₀ := by
    by_contra hne
    have hpos : 0 < x t₀ - p t₀ := by linarith [lt_of_le_of_ne hle_t₀ (Ne.symm hne)]
    obtain ⟨ε, hε, hball⟩ := Metric.continuousWithinAt_iff.mp (hcont t₀ ht₀_ab) _ hpos
    have hlt_inf : ∃ t ∈ S, t < t₀ + ε := by
      have := Real.lt_sInf_add_pos hS_ne hε
      exact exists_lt_of_csInf_lt hS_ne (by linarith)
    obtain ⟨t₁, ht₁_S, ht₁_lt⟩ := hlt_inf
    have ht₁_ge : t₀ ≤ t₁ := csInf_le hS_bdd ht₁_S
    have hdist : dist t₁ t₀ < ε := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
    have := hball ⟨ht₁_S.1.1, ht₁_S.1.2.trans hg.2⟩ hdist
    rw [Real.dist_eq] at this
    linarith [(abs_lt.mp this).1, ht₁_S.2]
  have hderiv : HasDerivAt (fun t => x t - p t) (DT.odeR U t₀ (p t₀) - p' t₀) t₀ := by
    have hd := (hx t₀ ht₀_ab).sub (hp t₀ ht₀_ab)
    rwa [hx_eq_p] at hd
  have hd_pos : 0 < DT.odeR U t₀ (p t₀) - p' t₀ := by linarith [hsub t₀ ht₀_ab]
  have hslope_pos : ∀ᶠ t in nhdsWithin t₀ (Ioi t₀), 0 < (x t - p t) / (t - t₀) := by
    have htend := hderiv.tendsto_slope_zero_right
    have hev : ∀ᶠ h in nhdsWithin (0 : ℝ) (Ioi 0),
        0 < h⁻¹ * ((x (t₀ + h) - p (t₀ + h)) - (x t₀ - p t₀)) :=
      htend (Ioi_mem_nhds hd_pos)
    have hmap : Filter.Tendsto (fun t : ℝ => t - t₀) (nhdsWithin t₀ (Ioi t₀))
        (nhdsWithin (0 : ℝ) (Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact (continuous_id.sub continuous_const |>.tendsto' t₀ 0 (by show t₀ - t₀ = 0; ring)).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact sub_pos.mpr (Set.mem_Ioi.mp ht)
    filter_upwards [hmap.eventually hev] with t ht
    have heq : (t - t₀)⁻¹ * ((x (t₀ + (t - t₀)) - p (t₀ + (t - t₀))) - (x t₀ - p t₀)) =
        (x t - p t) / (t - t₀) := by
      rw [show t₀ + (t - t₀) = t by ring, hx_eq_p, sub_self, sub_zero, div_eq_inv_mul]
    rwa [heq] at ht
  obtain ⟨δ, hδ, hpos_right⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hslope_pos)
  obtain ⟨t₁, ht₁_S, ht₁_lt⟩ := exists_lt_of_csInf_lt hS_ne (show t₀ < t₀ + δ by linarith)
  have ht₁_ge : t₀ ≤ t₁ := csInf_le hS_bdd ht₁_S
  have ht₁_gt : t₀ < t₁ := lt_of_le_of_ne ht₁_ge (fun heq => by
    rw [← heq] at ht₁_S; linarith [ht₁_S.2, hx_eq_p])
  have hdist : dist t₁ t₀ < δ := by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_gt)]; linarith
  have hq_pos : 0 < (x t₁ - p t₁) / (t₁ - t₀) := hpos_right hdist ht₁_gt
  have hq_neg : (x t₁ - p t₁) / (t₁ - t₀) < 0 :=
    div_neg_of_neg_of_pos (by linarith [ht₁_S.2]) (sub_pos.mpr ht₁_gt)
  linarith

/-- 后向 ODE 下解比较定理：若 `p b ≤ x b` 且 `[a, b]` 上 `odeR U g (p g) < p'(g)`，
    则全程 `p g ≤ x g`。 -/
theorem ode_subsolution_backward {U a b : ℝ} {p p' x : ℝ → ℝ}
    (_hab : a ≤ b)
    (hp : ∀ g ∈ Icc a b, HasDerivAt p (p' g) g)
    (hx : ∀ g ∈ Icc a b, HasDerivAt x (DT.odeR U g (x g)) g)
    (hinit : p b ≤ x b)
    (hsub : ∀ g ∈ Icc a b, DT.odeR U g (p g) < p' g) :
    ∀ g ∈ Icc a b, p g ≤ x g := by
  -- 对时间反转 `u ↦ -u` 复用 `ode_subsolution_forward`
  intro g hg
  by_contra hlt; push Not at hlt
  let S : Set ℝ := {t ∈ Icc g b | x t < p t}
  have hS_ne : S.Nonempty := ⟨g, ⟨le_rfl, hg.2⟩, hlt⟩
  have hS_bdd : BddAbove S := ⟨b, fun t ht => ht.1.2⟩
  let t₀ := sSup S
  have ht₀_mem : t₀ ∈ Icc g b := ⟨le_csSup hS_bdd ⟨⟨le_rfl, hg.2⟩, hlt⟩,
    csSup_le hS_ne (fun t ht => ht.1.2)⟩
  have ht₀_ab : t₀ ∈ Icc a b := ⟨hg.1.trans ht₀_mem.1, ht₀_mem.2⟩
  have hcont : ContinuousOn (fun t => x t - p t) (Icc a b) := fun t ht =>
    ((hx t ht).sub (hp t ht)).continuousAt.continuousWithinAt
  have hle_t₀ : p t₀ ≤ x t₀ := by
    by_contra hcontra; push Not at hcontra
    have hlt_b : t₀ < b := lt_of_le_of_ne ht₀_mem.2 (fun heq => by rw [heq] at hcontra; linarith)
    obtain ⟨ε, hε, hball⟩ := Metric.continuousWithinAt_iff.mp (hcont t₀ ht₀_ab) (p t₀ - x t₀) (by linarith)
    let t₁ := min b (t₀ + ε / 2)
    have ht₁_gt : t₀ < t₁ := lt_min hlt_b (by linarith)
    have hdist : dist t₁ t₀ < ε := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_gt)]
      linarith [min_le_right b (t₀ + ε / 2)]
    have := hball ⟨ht₀_ab.1.trans ht₁_gt.le, min_le_left _ _⟩ hdist
    rw [Real.dist_eq] at this
    have ht₁_S : t₁ ∈ S := ⟨⟨ht₀_mem.1.trans ht₁_gt.le, min_le_left _ _⟩, by
      linarith [(abs_lt.mp this).2]⟩
    linarith [le_csSup hS_bdd ht₁_S]
  have hx_eq_p : x t₀ = p t₀ := by
    by_contra hne
    have hpos : 0 < x t₀ - p t₀ := by linarith [lt_of_le_of_ne hle_t₀ (Ne.symm hne)]
    obtain ⟨ε, hε, hball⟩ := Metric.continuousWithinAt_iff.mp (hcont t₀ ht₀_ab) _ hpos
    obtain ⟨t₁, ht₁_S, ht₁_gt⟩ := exists_lt_of_lt_csSup hS_ne (show t₀ - ε < t₀ by linarith)
    have ht₁_le : t₁ ≤ t₀ := le_csSup hS_bdd ht₁_S
    have hdist : dist t₁ t₀ < ε := by rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
    have := hball ⟨hg.1.trans ht₁_S.1.1, ht₁_S.1.2⟩ hdist
    rw [Real.dist_eq] at this
    linarith [(abs_lt.mp this).1, ht₁_S.2]
  have hderiv : HasDerivAt (fun t => x t - p t) (DT.odeR U t₀ (p t₀) - p' t₀) t₀ := by
    have hd := (hx t₀ ht₀_ab).sub (hp t₀ ht₀_ab)
    rwa [hx_eq_p] at hd
  have hd_neg : DT.odeR U t₀ (p t₀) - p' t₀ < 0 := by linarith [hsub t₀ ht₀_ab]
  have hslope_neg : ∀ᶠ t in nhdsWithin t₀ (Iio t₀), (x t - p t) / (t - t₀) < 0 := by
    have htend := hderiv.tendsto_slope_zero_left
    have hev : ∀ᶠ h in nhdsWithin (0 : ℝ) (Iio 0),
        h⁻¹ * ((x (t₀ + h) - p (t₀ + h)) - (x t₀ - p t₀)) < 0 :=
      htend (Iio_mem_nhds hd_neg)
    have hmap : Filter.Tendsto (fun t : ℝ => t - t₀) (nhdsWithin t₀ (Iio t₀))
        (nhdsWithin (0 : ℝ) (Iio 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact (continuous_id.sub continuous_const |>.tendsto' t₀ 0 (by show t₀ - t₀ = 0; ring)).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact sub_neg.mpr (Set.mem_Iio.mp ht)
    filter_upwards [hmap.eventually hev] with t ht
    have heq : (t - t₀)⁻¹ * ((x (t₀ + (t - t₀)) - p (t₀ + (t - t₀))) - (x t₀ - p t₀)) =
        (x t - p t) / (t - t₀) := by
      rw [show t₀ + (t - t₀) = t by ring, hx_eq_p, sub_self, sub_zero, div_eq_inv_mul]
    rwa [heq] at ht
  obtain ⟨δ, hδ, hneg_left⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hslope_neg)
  obtain ⟨t₁, ht₁_S, ht₁_gt⟩ := exists_lt_of_lt_csSup hS_ne (show t₀ - δ < t₀ by linarith)
  have ht₁_le : t₁ ≤ t₀ := le_csSup hS_bdd ht₁_S
  have ht₁_lt : t₁ < t₀ := lt_of_le_of_ne ht₁_le (fun heq => by
    rw [heq] at ht₁_S; linarith [ht₁_S.2, hx_eq_p])
  have hdist : dist t₁ t₀ < δ := by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht₁_lt)]; linarith
  have hq_neg : (x t₁ - p t₁) / (t₁ - t₀) < 0 := hneg_left hdist ht₁_lt
  have hq_pos : 0 < (x t₁ - p t₁) / (t₁ - t₀) :=
    div_pos_of_neg_of_neg (by linarith [ht₁_S.2]) (sub_neg.mpr ht₁_lt)
  linarith

/-- 由 `odeDen` 关于 `x` 的严格凸性与 `odeK0Dx > 0`，只需两端 `odeDen < 0` 即可推出 `odeK0` 单调。 -/
theorem odeK0_mono_of_den_neg {U g p x : ℝ}
    (hconv : 0 < 2 + U * sin g)
    (hp0 : 0 < p) (hpx : p ≤ x) (hx1 : x < 1)
    (hDp : DT.odeDen U g p < 0) (hDx : DT.odeDen U g x < 0) :
    DT.odeK0 U g p ≤ DT.odeK0 U g x := by
  have hden_neg : ∀ t ∈ Icc p x, DT.odeDen U g t < 0 := by
    intro t ht
    rcases eq_or_lt_of_le hpx with rfl | hlt
    · have : t = p := le_antisymm ht.2 ht.1
      rwa [this]
    · set α := (t - p) / (x - p)
      have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hlt.le)
      have hα1 : α ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right ht.2 p)
      have hteq : t = (1 - α) * p + α * x := by
        simp only [α]; field_simp [(sub_pos.mpr hlt).ne']; ring
      have hq : DT.odeDen U g t = (1 - α) * DT.odeDen U g p + α * DT.odeDen U g x -
          (2 + U * sin g) * α * (1 - α) * (x - p) ^ 2 := by
        rw [DT.odeDen_quadratic_form, DT.odeDen_quadratic_form, DT.odeDen_quadratic_form, hteq]
        ring
      rw [hq]
      have hpen : 0 ≤ (2 + U * sin g) * α * (1 - α) * (x - p) ^ 2 := by positivity
      have hcomb : (1 - α) * DT.odeDen U g p + α * DT.odeDen U g x < 0 := by
        rcases eq_or_lt_of_le hα0 with h0 | hpos
        · rw [← h0]; simpa using hDp
        · nlinarith
      linarith
  have hmono : MonotoneOn (DT.odeK0 U g) (Icc p x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc p x)
    · intro t ht
      have h1 : 0 < t ∧ t < 1 := ⟨lt_of_lt_of_le hp0 ht.1, lt_of_le_of_lt ht.2 hx1⟩
      exact (DT.hasDerivAt_odeK0_x (U := U) (g := g) (x := t) (by nlinarith)).continuousAt.continuousWithinAt
    · intro t ht
      have h1 : t ∈ Icc p x := interior_subset ht
      have ht_pos : 0 < t := lt_of_lt_of_le hp0 h1.1
      have ht_lt1 : t < 1 := lt_of_le_of_lt h1.2 hx1
      exact (DT.hasDerivAt_odeK0_x (U := U) (g := g) (x := t)
        (by nlinarith)).differentiableAt.differentiableWithinAt
    · intro t ht
      have h1 : t ∈ Icc p x := interior_subset ht
      have ht_pos : 0 < t := lt_of_lt_of_le hp0 h1.1
      have ht_lt1 : t < 1 := lt_of_le_of_lt h1.2 hx1
      have h1t : 0 < 1 - t ^ 2 := by nlinarith
      rw [(DT.hasDerivAt_odeK0_x (U := U) (g := g) (x := t) h1t).deriv]
      unfold DT.odeK0Dx
      apply div_nonneg
      · nlinarith [hden_neg t h1]
      · positivity
  exact hmono ⟨le_rfl, hpx⟩ ⟨hpx, le_rfl⟩ hpx

/-- 纯多项式 `odeK0` 下界判定（非负分支）：无需开方即可由 `numK² ≥ klb² (1 - p²)³` 推出 `klb ≤ odeK0`。 -/
theorem odeK0_ge_klb_of_pos_cert {U g p klb : ℝ}
    (hp0 : -1 < p) (hp1 : p < 1)
    (_hklb : 0 ≤ klb)
    (hnum_nn : 0 ≤ 1 - 2 * p ^ 2 + U * (p ^ 3 * cos g + (1 - p ^ 2) * sin g))
    (hsq : klb ^ 2 * (1 - p ^ 2) ^ 3 ≤
      (1 - 2 * p ^ 2 + U * (p ^ 3 * cos g + (1 - p ^ 2) * sin g)) ^ 2) :
    klb ≤ DT.odeK0 U g p := by
  have h1p : 0 < 1 - p ^ 2 := by nlinarith
  have hden_pos : 0 < (Real.sqrt (1 - p ^ 2)) ^ 3 := pow_pos (Real.sqrt_pos.mpr h1p) 3
  unfold DT.odeK0
  rw [le_div_iff₀ hden_pos]
  have hden_sq : ((Real.sqrt (1 - p ^ 2)) ^ 3) ^ 2 = (1 - p ^ 2) ^ 3 := by
    calc ((Real.sqrt (1 - p ^ 2)) ^ 3) ^ 2
        = (Real.sqrt (1 - p ^ 2) ^ 2) ^ 3 := by ring
      _ = (1 - p ^ 2) ^ 3 := by rw [Real.sq_sqrt h1p.le]
  nlinarith [mul_nonneg _hklb hden_pos.le, hnum_nn, hden_sq]

/-- 纯多项式 `odeK0` 下界判定（负常数分支）：`1 - p² ≥ md²` 且 `numK ≥ klb * md³`（`klb < 0`）⇒ `klb ≤ odeK0`。 -/
theorem odeK0_ge_klb_of_neg_cert {U g p klb md : ℝ}
    (hp0 : -1 < p) (hp1 : p < 1)
    (hklb : klb ≤ 0) (hmd : 0 ≤ md) (h1p_ge : md ^ 2 ≤ 1 - p ^ 2)
    (hnum_ge : klb * md ^ 3 ≤ 1 - 2 * p ^ 2 + U * (p ^ 3 * cos g + (1 - p ^ 2) * sin g)) :
    klb ≤ DT.odeK0 U g p := by
  have h1p : 0 < 1 - p ^ 2 := by nlinarith
  have hsqrt_ge : md ≤ Real.sqrt (1 - p ^ 2) := by
    calc md = Real.sqrt (md ^ 2) := (Real.sqrt_sq hmd).symm
      _ ≤ Real.sqrt (1 - p ^ 2) := Real.sqrt_le_sqrt h1p_ge
  have hden_pos : 0 < (Real.sqrt (1 - p ^ 2)) ^ 3 := pow_pos (Real.sqrt_pos.mpr h1p) 3
  have hcube : md ^ 3 ≤ (Real.sqrt (1 - p ^ 2)) ^ 3 := pow_le_pow_left₀ hmd hsqrt_ge 3
  unfold DT.odeK0
  rw [le_div_iff₀ hden_pos]
  nlinarith

/-- 中央初值下界：对任意 `U ∈ [UWideLo, UWideHi]` 与 Dottie 根 `X ∈ (0, 1)`，
    初值方程 `odeK0 U (-X) x₀ = U sin X - 1` 的解必满足 `0.876835 ≤ x₀`。 -/
theorem ode_init_lower_bound {U X x₀ : ℝ}
    (hU : U ∈ Icc UWideLo UWideHi)
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hx0_pos : 0 < x₀) (_hx0_lt1 : x₀ < 1)
    (hDx0 : DT.odeDen U (-X) x₀ < 0)
    (hinit : DT.odeK0 U (-X) x₀ = U * sin X - 1) :
    (876835 / 1000000 : ℝ) ≤ x₀ := by
  have ⟨hXlo, hXhi⟩ := dottie_X_bounds hX0 hX1 hdot
  have hcos_bounds : (739085 / 1000000 : ℝ) < cos (-X) ∧ cos (-X) < (739086 / 1000000 : ℝ) := by
    rw [cos_neg, hdot]; exact ⟨hXlo, hXhi⟩
  have hsin_lo : sinLo9 (-X) ≤ sin (-X) := sinLo9_le_sin_of_nonpos (by linarith)
  have hsin_hi : sin (-X) ≤ sinHi7 (-X) := sin_le_sinHi7_of_nonpos (by linarith)
  have hsin_X_lo : -sinHi7 (-X) ≤ sin X := by
    have hsn : sin X = -sin (-X) := by rw [sin_neg, neg_neg]
    linarith
  have hsin_neg_val : (-673613 / 1000000 : ℝ) < sin (-X) ∧ sin (-X) < (-673611 / 1000000 : ℝ) := by
    have h1 : sinLo9 (-739086 / 1000000) ≤ sinLo9 (-X) := by
      have hm : MonotoneOn sinLo9 (Icc (-74 / 100) (-739 / 1000)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        · exact (by unfold sinLo9 sinHi7; fun_prop : Continuous sinLo9).continuousOn
        · exact (by unfold sinLo9 sinHi7; fun_prop : Differentiable ℝ sinLo9).differentiableOn
        · intro t ht
          have ht' : t ∈ Icc (-74 / 100 : ℝ) (-739 / 1000) := interior_subset ht
          have hd : HasDerivAt sinLo9 (cosHi8 t) t := by
            have hbase := ((((hasDerivAt_id t).sub (hasDerivAt_poly_term 6 3 t)).add
              (hasDerivAt_poly_term 120 5 t)).sub (hasDerivAt_poly_term 5040 7 t)).add
              (hasDerivAt_poly_term 362880 9 t)
            have hfeq : (fun g => sinLo9 g) =
                ((((id - fun u : ℝ => u ^ 3 / 6) + fun u => u ^ 5 / 120) -
                  fun u => u ^ 7 / 5040) + fun u => u ^ 9 / 362880) := by
              ext u; unfold sinLo9 sinHi7; simp [sub_eq_add_neg]
            have hdeq : (1 - (3 : ℕ) * t ^ (3 - 1) / 6 + (5 : ℕ) * t ^ (5 - 1) / 120 -
                (7 : ℕ) * t ^ (7 - 1) / 5040 + (9 : ℕ) * t ^ (9 - 1) / 362880 : ℝ) = cosHi8 t := by
              unfold cosHi8 cosLo6; norm_num; ring
            rw [show sinLo9 = (fun g => sinLo9 g) from rfl, hfeq, ← hdeq]
            exact hbase
          rw [hd.deriv]; unfold cosHi8 cosLo6
          have ht2 : t ^ 2 ≤ (74 / 100 : ℝ) ^ 2 := by nlinarith [ht'.1, ht'.2]
          have ht4 : t ^ 4 ≤ (74 / 100 : ℝ) ^ 4 := by nlinarith [ht2, sq_nonneg t]
          have ht6 : t ^ 6 ≤ (74 / 100 : ℝ) ^ 6 := by nlinarith [ht4, ht2, sq_nonneg t]
          nlinarith [sq_nonneg (t ^ 4)]
      exact hm ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have h2 : sinHi7 (-X) ≤ sinHi7 (-739085 / 1000000) := by
      have hm : MonotoneOn sinHi7 (Icc (-74 / 100) (-739 / 1000)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        · exact (by unfold sinHi7; fun_prop : Continuous sinHi7).continuousOn
        · exact (by unfold sinHi7; fun_prop : Differentiable ℝ sinHi7).differentiableOn
        · intro t ht
          have ht' : t ∈ Icc (-74 / 100 : ℝ) (-739 / 1000) := interior_subset ht
          have hd : HasDerivAt sinHi7 (cosLo6 t) t := by
            have hbase := (((hasDerivAt_id t).sub (hasDerivAt_poly_term 6 3 t)).add
              (hasDerivAt_poly_term 120 5 t)).sub (hasDerivAt_poly_term 5040 7 t)
            have hfeq : (fun g => sinHi7 g) =
                (((id - fun u : ℝ => u ^ 3 / 6) + fun u => u ^ 5 / 120) -
                  fun u => u ^ 7 / 5040) := by
              ext u; unfold sinHi7; simp [sub_eq_add_neg]
            have hdeq : (1 - (3 : ℕ) * t ^ (3 - 1) / 6 + (5 : ℕ) * t ^ (5 - 1) / 120 -
                (7 : ℕ) * t ^ (7 - 1) / 5040 : ℝ) = cosLo6 t := by
              unfold cosLo6; norm_num; ring
            rw [show sinHi7 = (fun g => sinHi7 g) from rfl, hfeq, ← hdeq]
            exact hbase
          rw [hd.deriv]; unfold cosLo6
          have ht2 : t ^ 2 ≤ (74 / 100 : ℝ) ^ 2 := by nlinarith [ht'.1, ht'.2]
          have ht4 : t ^ 4 ≤ (74 / 100 : ℝ) ^ 4 := by nlinarith [ht2, sq_nonneg t]
          have ht6 : t ^ 6 ≤ (74 / 100 : ℝ) ^ 6 := by nlinarith [ht4, ht2, sq_nonneg t]
          nlinarith
      exact hm ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have hval1 : (-673613 / 1000000 : ℝ) < sinLo9 (-739086 / 1000000) := by
      unfold sinLo9 sinHi7; norm_num
    have hval2 : sinHi7 (-739085 / 1000000) < (-673611 / 1000000 : ℝ) := by
      unfold sinHi7; norm_num
    constructor <;> linarith
  by_contra hlt; push Not at hlt
  set p : ℝ := 876835 / 1000000
  have hconv : 0 < 2 + U * sin (-X) := by
    unfold UWideLo UWideHi at hU; nlinarith [hU.1, hU.2, hsin_neg_val.1]
  have hDp : DT.odeDen U (-X) p < 0 := by
    unfold DT.odeDen; unfold UWideLo UWideHi at hU
    dsimp only [p]
    nlinarith [hU.1, hU.2, hcos_bounds.1, hcos_bounds.2, hsin_neg_val.1, hsin_neg_val.2]
  have hK_le : DT.odeK0 U (-X) x₀ ≤ DT.odeK0 U (-X) p :=
    odeK0_mono_of_den_neg hconv hx0_pos hlt.le (by dsimp only [p]; norm_num) hDx0 hDp
  have hK_lt : DT.odeK0 U (-X) p < U * sin X - 1 := by
    have h1p : 0 < 1 - p ^ 2 := by dsimp only [p]; norm_num
    have hden_pos : 0 < (Real.sqrt (1 - p ^ 2)) ^ 3 := pow_pos (Real.sqrt_pos.mpr h1p) 3
    have hsinX_lo : (673611 / 1000000 : ℝ) < sin X := by
      have hsn : sin X = -sin (-X) := by rw [sin_neg, neg_neg]
      linarith [hsin_neg_val.2]
    have hrhs_lb : (73398 / 1000000 : ℝ) < U * sin X - 1 := by
      unfold UWideLo UWideHi at hU; nlinarith [hU.1]
    have hrhs_pos : 0 < U * sin X - 1 := by linarith
    unfold DT.odeK0
    rw [div_lt_iff₀ hden_pos]
    have hden_ge : (111139 / 1000000 : ℝ) < (Real.sqrt (1 - p ^ 2)) ^ 3 := by
      have hsq : ((111139 / 1000000 : ℝ)) ^ 2 < (Real.sqrt (1 - p ^ 2) ^ 3) ^ 2 := by
        rw [show (Real.sqrt (1 - p ^ 2) ^ 3) ^ 2 = (Real.sqrt (1 - p ^ 2) ^ 2) ^ 3 by ring,
          Real.sq_sqrt h1p.le]
        dsimp only [p]; norm_num
      by_contra hle; push Not at hle
      have hsq_le : (Real.sqrt (1 - p ^ 2) ^ 3) ^ 2 ≤ (111139 / 1000000 : ℝ) ^ 2 :=
        pow_le_pow_left₀ hden_pos.le hle 2
      linarith
    have hnum_ub : 1 - 2 * p ^ 2 + U * (p ^ 3 * cos (-X) + (1 - p ^ 2) * sin (-X)) <
        (81571 / 10000000 : ℝ) := by
      unfold UWideLo UWideHi at hU
      dsimp only [p]
      nlinarith [hU.1, hU.2, hcos_bounds.1, hcos_bounds.2, hsin_neg_val.1, hsin_neg_val.2]
    have hprod_lb : (81571 / 10000000 : ℝ) < (U * sin X - 1) * (Real.sqrt (1 - p ^ 2)) ^ 3 := by
      have h1 : (73398 / 1000000 : ℝ) * (111139 / 1000000) <
          (U * sin X - 1) * (Real.sqrt (1 - p ^ 2)) ^ 3 :=
        mul_lt_mul'' hrhs_lb hden_ge (by norm_num) (by norm_num)
      linarith
    exact lt_trans hnum_ub hprod_lb
  linarith

/-! ## 7. 分段势函数 `K_pw` 接缝定理与 `Lean16D` 直接对接 -/

/-- **接缝定理 1（直角接缝 `a = π / 2`）**：
    只要 `job 0` 在 `a = π / 2, g ∈ GDom, y ∈ YDom, q ∈ QDom` 上成立，
    `K_pw` 在 `a = π / 2` 处精确退化为外层多项式 `B_prof`，并在整个 `y ∈ [-1, 1]` 上保持反射对称。 -/
theorem K_pw_eq_B_at_right_angle {U g y : ℝ} {K0 : ℝ → ℝ}
    (hjob0 : ∀ q ∈ QDom, B_prof U (π / 2) g y ≤ D_q U K0 q g y) :
    K_pw U K0 (π / 2) g y = B_prof U (π / 2) g y := by
  unfold K_pw
  simp only [le_refl, ↓reduceIte]
  split_ifs with hen
  · exact min_eq_left (le_Dmin_of_forall hjob0)
  · rfl

/-- **接缝定理 2（全域反射反对称性）**：
    在 `job 0` 成立下，对任意 `a ∈ [0, π]`、`g ∈ GDom`、`y ∈ [-1, 1]` 均精确成立
    `K_pw(π - a, g, -y) = -K_pw(a, g, y)`。 -/
theorem K_pw_reflect_all {U a g y : ℝ} {K0 : ℝ → ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ π)
    (hg : g ∈ GDom) (hy : y ∈ Icc (-1 : ℝ) 1)
    (hjob0 : ∀ g' ∈ GDom, ∀ y' ∈ YDom, ∀ q ∈ QDom,
      B_prof U (π / 2) g' y' ≤ D_q U K0 q g' y') :
    K_pw U K0 (π - a) g (-y) = -K_pw U K0 a g y := by
  by_cases hlt : a < π / 2
  · unfold K_pw
    have h1 : ¬ (π - a ≤ π / 2) := by linarith
    have h2 : a ≤ π / 2 := hlt.le
    simp only [h1, h2, ↓reduceIte]
    rw [show π - (π - a) = a by ring, neg_neg]
  · by_cases heq : a = π / 2
    · subst heq
      rw [show π - π / 2 = π / 2 by ring]
      have hL : K_pw U K0 (π / 2) g (-y) = B_prof U (π / 2) g (-y) := by
        by_cases hy_pos : yLo ≤ -y
        · exact K_pw_eq_B_at_right_angle (hjob0 g hg (-y) ⟨hy_pos, by linarith [hy.1]⟩)
        · unfold K_pw enableRegion; simp [hy_pos]
      have hR : K_pw U K0 (π / 2) g y = B_prof U (π / 2) g y := by
        by_cases hy_pos : yLo ≤ y
        · exact K_pw_eq_B_at_right_angle (hjob0 g hg y ⟨hy_pos, hy.2⟩)
        · unfold K_pw enableRegion; simp [hy_pos]
      rw [hL, hR]
      have hb := B_prof_reflect U (π / 2) g y
      simpa [show π - π / 2 = π / 2 by ring] using hb
    · have hgt : π / 2 < a := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      unfold K_pw
      have h1 : π - a ≤ π / 2 := by linarith
      have h2 : ¬ (a ≤ π / 2) := by linarith
      simp only [h1, h2, ↓reduceIte, neg_neg]

/-- 式 (5)：`F_K(π - a, g, -y) = -π - F_K(a, g, y)` 直接由 `K_pw_reflect_all` 与 `ExactUpper.F_K_reflect` 导出。 -/
theorem F_K_pw_reflect {U a g y : ℝ} {K0 : ℝ → ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ π)
    (hg : g ∈ GDom) (hy : y ∈ Icc (-1 : ℝ) 1)
    (hjob0 : ∀ g' ∈ GDom, ∀ y' ∈ YDom, ∀ q ∈ QDom,
      B_prof U (π / 2) g' y' ≤ D_q U K0 q g' y') :
    F_K U (K_pw U K0) (π - a) g (-y) = -π - F_K U (K_pw U K0) a g y :=
  F_K_reflect (K_pw_reflect_all ha0 ha1 hg hy hjob0)

/-- **接缝定理 3（左角边界 `g = -0.837`，`job 1`）**：
    由 `B_prof` 在 `g = -0.837` 沿 `a ∈ [0, π/2]` 非增与 `job 1`，推出整个边界上 `K_pw = B_prof`。 -/
theorem K_pw_eq_B_on_gLo_seam {U a y : ℝ} {K0 : ℝ → ℝ}
    (_ha0 : 0 ≤ a) (ha1 : a ≤ π / 2)
    (hB_anti : B_prof U a gLo y ≤ B_prof U 0 gLo y)
    (hjob1 : ∀ q ∈ QDom, B_prof U 0 gLo y ≤ D_q U K0 q gLo y) :
    K_pw U K0 a gLo y = B_prof U a gLo y := by
  unfold K_pw
  simp only [ha1, ↓reduceIte]
  split_ifs with hen
  · exact min_eq_left (le_Dmin_of_forall (fun q hq => hB_anti.trans (hjob1 q hq)))
  · rfl

/-- **接缝定理 4（右角边界 `g = +0.550`，`job 2`）**。 -/
theorem K_pw_eq_B_on_gHi_seam {U a y : ℝ} {K0 : ℝ → ℝ}
    (_ha0 : 0 ≤ a) (ha1 : a ≤ π / 2)
    (hB_anti : B_prof U a gHi y ≤ B_prof U 0 gHi y)
    (hjob2 : ∀ q ∈ QDom, B_prof U 0 gHi y ≤ D_q U K0 q gHi y) :
    K_pw U K0 a gHi y = B_prof U a gHi y := by
  unfold K_pw
  simp only [ha1, ↓reduceIte]
  split_ifs with hen
  · exact min_eq_left (le_Dmin_of_forall (fun q hq => hB_anti.trans (hjob2 q hq)))
  · rfl

/-- **接缝定理 5（高度边界 `y = 0.24`，`job 3` + `sin a ≤ a`）**：
    当 `enableRegion a g yLo` 成立时，`sin a ≤ a` 给出 `max 0 (θLo - g) ≤ a`，
    配合 `B_prof` 在 `y = 0.24` 沿 `a` 非增与 `job 3`，推出整个 `y = 0.24` 接缝上 `K_pw = B_prof`。 -/
theorem K_pw_eq_B_on_yLo_seam {U a g : ℝ} {K0 : ℝ → ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ π / 2)
    (hB_anti : ∀ a₀, 0 ≤ a₀ → a₀ ≤ a → B_prof U a g yLo ≤ B_prof U a₀ g yLo)
    (hjob3 : ∀ q ∈ QDom, B_prof U (max 0 (θLo - g)) g yLo ≤ D_q U K0 q g yLo) :
    K_pw U K0 a g yLo = B_prof U a g yLo := by
  unfold K_pw
  simp only [ha1, ↓reduceIte]
  split_ifs with hen
  · have hsin_le : sin a ≤ a := Real.sin_le ha0
    have hle : max 0 (θLo - g) ≤ a := max_le ha0 (by linarith [hen.2.2.2])
    exact min_eq_left (le_Dmin_of_forall (fun q hq =>
      (hB_anti (max 0 (θLo - g)) (le_max_left _ _) hle).trans (hjob3 q hq)))
  · rfl

/-- **接缝定理 6（`θ = -0.46` 单向跳变）**：
    固定 `g, y` 时，急角半区 `0 ≤ a₁ ≤ a₂ ≤ π/2` 上 `enableRegion` 单调只增不减，
    且 `Dmin` 与 `a` 无关，因此跨过 `θ = -0.46` 只能向下跳变，绝不上跳。 -/
theorem K_pw_theta_jump_nonpos {U a₁ a₂ g y : ℝ} {K0 : ℝ → ℝ}
    (ha₁0 : 0 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂ : a₂ ≤ π / 2)
    (hB_anti : B_prof U a₂ g y ≤ B_prof U a₁ g y) :
    K_pw U K0 a₂ g y ≤ K_pw U K0 a₁ g y := by
  unfold K_pw
  have h1 : a₁ ≤ π / 2 := ha₁₂.trans ha₂
  simp only [h1, ha₂, ↓reduceIte]
  have hsin_mono : sin a₁ ≤ sin a₂ :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) ha₂ ha₁₂
  by_cases h1e : enableRegion a₁ g y
  · have h2e : enableRegion a₂ g y := ⟨h1e.1, h1e.2.1, h1e.2.2.1, by linarith [h1e.2.2.2]⟩
    simp only [h1e, h2e, ↓reduceIte]
    exact min_le_min hB_anti le_rfl
  · by_cases h2e : enableRegion a₂ g y
    · simp only [h1e, h2e, ↓reduceIte]
      exact (min_le_left _ _).trans hB_anti
    · simp only [h1e, h2e, ↓reduceIte]
      exact hB_anti

/-- **条件 `(i)`（`hK_gate`）：固定 `g ∈ GDom, y ∈ [-1, 1]` 时 `K_pw` 在 `[0, π]` 上关于 `a` 非增**。 -/
theorem K_pw_antitone_in_a {U a₁ a₂ g y : ℝ} {K0 : ℝ → ℝ}
    (ha₁0 : 0 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂ : a₂ ≤ π)
    (hg : g ∈ GDom) (hy : y ∈ Icc (-1 : ℝ) 1)
    (hjob0 : ∀ g' ∈ GDom, ∀ y' ∈ YDom, ∀ q ∈ QDom,
      B_prof U (π / 2) g' y' ≤ D_q U K0 q g' y')
    (hB_anti : ∀ u₁ u₂, 0 ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ π / 2 →
      ∀ y' ∈ Icc (-1 : ℝ) 1, B_prof U u₂ g y' ≤ B_prof U u₁ g y') :
    K_pw U K0 a₂ g y ≤ K_pw U K0 a₁ g y := by
  have h_acute : ∀ u₁ u₂, 0 ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ π / 2 → ∀ y' ∈ Icc (-1 : ℝ) 1,
      K_pw U K0 u₂ g y' ≤ K_pw U K0 u₁ g y' := fun u₁ u₂ hu₁ hu₁₂ hu₂ y' hy' =>
    K_pw_theta_jump_nonpos hu₁ hu₁₂ hu₂ (hB_anti u₁ u₂ hu₁ hu₁₂ hu₂ y' hy')
  by_cases h1 : a₁ ≤ π / 2
  · by_cases h2 : a₂ ≤ π / 2
    · exact h_acute a₁ a₂ ha₁0 ha₁₂ h2 y hy
    · have ha₂_gt : π / 2 < a₂ := not_le.mp h2
      have hmid1 : K_pw U K0 (π / 2) g y ≤ K_pw U K0 a₁ g y :=
        h_acute a₁ (π / 2) ha₁0 h1 le_rfl y hy
      have hmid2 : K_pw U K0 a₂ g y ≤ K_pw U K0 (π / 2) g y := by
        have hny : -y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
        have hrefl2 := K_pw_reflect_all (U := U) (a := π - a₂) (g := g) (y := -y) (K0 := K0)
          (by linarith) (by linarith) hg hny hjob0
        have hrefl_m := K_pw_reflect_all (U := U) (a := π / 2) (g := g) (y := -y) (K0 := K0)
          (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hg hny hjob0
        have heq2 : K_pw U K0 a₂ g y = -K_pw U K0 (π - a₂) g (-y) := by
          simpa [show π - (π - a₂) = a₂ by ring, neg_neg] using hrefl2
        have heqm : K_pw U K0 (π / 2) g y = -K_pw U K0 (π / 2) g (-y) := by
          simpa [show π - π / 2 = π / 2 by ring, neg_neg] using hrefl_m
        rw [heq2, heqm]
        have := h_acute (π - a₂) (π / 2) (by linarith) (by linarith) le_rfl (-y) hny
        linarith
      exact hmid2.trans hmid1
  · have h1gt : π / 2 < a₁ := not_le.mp h1
    have hny : -y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hrefl1 := K_pw_reflect_all (U := U) (a := π - a₁) (g := g) (y := -y) (K0 := K0)
      (by linarith) (by linarith) hg hny hjob0
    have hrefl2 := K_pw_reflect_all (U := U) (a := π - a₂) (g := g) (y := -y) (K0 := K0)
      (by linarith) (by linarith) hg hny hjob0
    have heq1 : K_pw U K0 a₁ g y = -K_pw U K0 (π - a₁) g (-y) := by
      simpa [show π - (π - a₁) = a₁ by ring, neg_neg] using hrefl1
    have heq2 : K_pw U K0 a₂ g y = -K_pw U K0 (π - a₂) g (-y) := by
      simpa [show π - (π - a₂) = a₂ by ring, neg_neg] using hrefl2
    rw [heq1, heq2]
    have := h_acute (π - a₂) (π - a₁) (by linarith) (by linarith) (by linarith) (-y) hny
    linarith

/-- **与 `Lean16D` 的直接对接定理**：
    用实际分段势函数 `K_pw` 自动放电 `DT.Lean16D.strictRunSync_saturated_upper_bound` 的
    盘间单调性条件 `hK_gate`（条件 (i)），仅显式保留饱和平衡条件、三维 `B_prof` 单调性
    `hB_anti`、`job 0` 与盘内条件 `(ii)/(iii)`。 -/
theorem strictRunSync_saturated_upper_bound_pw {U : ℝ} {K0 : ℝ → ℝ}
    (σ : ℕ → Bool) {L R : ℝ} {ss : List DT.Ladder.Step} {bs : List DT.Ladder.Lean15A.BoundDisk}
    (hs : DT.Ladder.Lean15A.StrictRunSync L ss R bs)
    (hσ_start : σ 0 = σ 1)
    (hσ_end : σ (bs.length - 1) = σ bs.length)
    (hbal : ∀ j (hj : j < bs.length),
      DT.Lean15D.diskBalanceResidual (σ j) (σ (j + 1)) bs[j].d = 0)
    (hjob0 : ∀ g' ∈ GDom, ∀ y' ∈ YDom, ∀ q ∈ QDom,
      B_prof U (π / 2) g' y' ≤ D_q U K0 q g' y')
    (hB_anti : ∀ g ∈ GDom, ∀ u₁ u₂, 0 ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ π / 2 →
      ∀ y' ∈ Icc (-1 : ℝ) 1, B_prof U u₂ g y' ≤ B_prof U u₁ g y')
    (hgate_dom : ∀ i (hi : i + 1 < (DT.Lean16D.buildSatDisks σ hs).length),
      let d₁ := (DT.Lean16D.buildSatDisks σ hs)[i]'(Nat.lt_of_succ_lt hi)
      let d₂ := (DT.Lean16D.buildSatDisks σ hs)[i + 1]'hi
      0 ≤ d₁.a ∧ d₁.a ≤ d₂.b ∧ d₂.b ≤ π ∧ d₁.g_out ∈ GDom ∧ d₁.y_out ∈ Icc (-1 : ℝ) 1)
    (hK_same : ∀ j (hj : j < bs.length),
      σ j = σ (j + 1) →
      let d := (DT.Lean16D.buildSatDisks σ hs)[j]'(by rw [DT.Lean16D.buildSatDisks_length]; exact hj)
      let θ := d.g_in + sin d.b
      let β := DT.Lean15D.signVal (σ j) * (bs[j].a - π / 2)
      θ = d.g_out + sin d.a →
      (∀ t, d.a < t → t < d.b →
        -(π / 2) < θ - sin t ∧ θ - sin t < π / 2 ∧
        |(-sin β - cos t * sin (θ - sin t)) / (sin t * cos (θ - sin t))| < 1) →
      Z_inv d.b d.g_in d.y_in = DT.Lean15D.signVal (σ j) * cos bs[j].a →
      Z_inv d.a d.g_out d.y_out = DT.Lean15D.signVal (σ j) * cos bs[j].a →
      F_K U (K_pw U K0) d.a d.g_out d.y_out ≤ F_K U (K_pw U K0) d.b d.g_in d.y_in)
    (hK_switch : ∀ j (_hj0 : 0 < j) (hj1 : j + 1 < bs.length),
      σ j ≠ σ (j + 1) →
      let d := (DT.Lean16D.buildSatDisks σ hs)[j]'(by rw [DT.Lean16D.buildSatDisks_length]; omega)
      d.g_out = -d.g_in - (sin d.b + sin d.a) →
      (∃ α : ℝ, 0 < α ∧ α < d.b ∧ d.a ≤ α ∧
        α + sin α = d.b - sin d.b ∧
        d.g_out + sin d.a = (-d.g_in - (d.b - α)) + sin α) →
      Z_inv d.b d.g_in d.y_in = DT.Lean15D.signVal (σ j) * cos bs[j].a →
      Z_inv d.a d.g_out d.y_out = DT.Lean15D.signVal (σ (j + 1)) * cos bs[j].a →
      F_K U (K_pw U K0) d.a d.g_out d.y_out ≤ F_K U (K_pw U K0) d.b d.g_in d.y_in) :
    (ss.map (fun s => (s.rail true + s.rail false) / 2)).sum ≤ U * (R - L) ∧
    DT.Ladder.price ss ≤ U * (R - L) := by
  refine DT.Lean16D.strictRunSync_saturated_upper_bound (U := U) (K := K_pw U K0)
    σ hs hσ_start hσ_end hbal ?_ hK_same hK_switch
  intro i hi
  have hseam := DT.Lean16D.buildSatDisks_gate_seam σ hs i hi
  obtain ⟨ha0, hab, hb1, hg, hy⟩ := hgate_dom i hi
  dsimp only at hseam ⊢
  rw [← hseam.2.2.1, ← hseam.2.2.2.1]
  exact K_pw_antitone_in_a ha0 hab hb1 hg hy hjob0 (hB_anti _ hg)

end

/-! ## 8. 公理审计 -/

#print axioms U_root_mem_UWide
#print axioms inv_pi_div_two_mem_Icc
#print axioms abs_inv_pi_div_two_sub_invL0
#print axioms sub_mem_ZDom
#print axioms chebT_neg
#print axioms profCoefAt_eq_zero_of_even
#print axioms P_prof_reflect
#print axioms B_prof_reflect
#print axioms D_q_continuousOn_q
#print axioms Dmin_bddBelow
#print axioms Dmin_le_Dq
#print axioms le_Dmin_of_forall
#print axioms Dmin_attained
#print axioms cosLo10_le_cos
#print axioms cos_le_cosHi8
#print axioms sinLo9_le_sin_of_nonpos
#print axioms sin_le_sinHi7_of_nonpos
#print axioms sin_taylor7_err_bound
#print axioms sin_taylor3_err_bound
#print axioms cos_taylor4_err_bound
#print axioms dottie_X_bounds
#print axioms myFac_eq_factorial
#print axioms facList_getD_eq_factorial
#print axioms evalBern1_powToBern1
#print axioms evalPow1_pos_of_checkBernPos1
#print axioms evalPow2_pos_of_checkBernPos2
#print axioms evalPow3_pos_of_checkBernPos3
#print axioms paG1Boxes_real_pos
#print axioms paG2Boxes_real_pos
#print axioms paY3Boxes_real_pos
#print axioms job1Certs_real_pos
#print axioms job2Certs_real_pos
#print axioms job3Certs_real_pos
#print axioms job0Certs_n2_le_n3
#print axioms job0Certs_real_pos
#print axioms ode_subsolution_forward
#print axioms ode_subsolution_backward
#print axioms odeK0_mono_of_den_neg
#print axioms odeK0_ge_klb_of_pos_cert
#print axioms odeK0_ge_klb_of_neg_cert
#print axioms ode_init_lower_bound
#print axioms K_pw_eq_B_at_right_angle
#print axioms K_pw_reflect_all
#print axioms F_K_pw_reflect
#print axioms K_pw_eq_B_on_gLo_seam
#print axioms K_pw_eq_B_on_gHi_seam
#print axioms K_pw_eq_B_on_yLo_seam
#print axioms K_pw_theta_jump_nonpos
#print axioms K_pw_antitone_in_a
#print axioms strictRunSync_saturated_upper_bound_pw

end DT.Lean17J
