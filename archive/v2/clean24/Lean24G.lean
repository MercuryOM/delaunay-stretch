import Anchored19
import Lean19F

/-!
# Lean24G：角度分段的通用区间证书（`R = 10¹⁵`）

命名空间：`DT.Lean24G`

基于 `DT.Anchored19.Iv`（尺度 `S = 10²⁰`）、`Iv.cosMac`、`Iv.sinMacPos` 与
`Real.pi_gt_d20` / `Real.pi_lt_d20`，提供可计算整数检查器 `check (l h r s : ℤ) : Bool`
（公用比例 `R = 10¹⁵`，对应 `b / L ∈ [l / R, h / R]` 与 `α / L ∈ [r / R, s / R]`，其中 `L = π / 2`）：

1. 当 `x ≥ 1` 时切换至 `cosMac (x - π / 2)` 计算 `sin x`（利用 `cos (x - π / 2) = sin x`），
   使 `x ∈ [0, 2.57]` 全段误差保持在 `~1.2 × 10⁻¹⁹`，既覆盖极小角 `b / L = 0.0025`（精确至 1 ULP），
   也覆盖末端 `b / L = 1.47052`（避免 `sinMacPos` 在 `x > 1` 处的高阶余项放大）。
2. 核心定理 `alpha_mem_of_check`（不依赖 `X`）与 `alpha_mem_of_check_touching`（带 `b ≤ L + X`、
   `0 < X < 1`、`cos X = X` 签名）：由 `check l h r s = true` 与 `Touching` 严格推出
   `α / L ∈ [r / R, s / R]`。
3. 内核实测（全部 `by decide`，零 `native_decide`、零 `sorry`、零外加公理）：
   - 原提示字面值 `l=2500000000000, h=4000000000000, r=3000000000, s=30000000000`
     经 `check` 判定为 `false`（真值 `α/L ∈ [3.212759×10⁻⁹, 1.315945×10⁻⁸]`，提示中 `r` 偏大 `1000×`）。
   - 修正 `r=3000000, s=30000000` 及紧界 `r=3212759, s=13159447` 均为 `true`。
   - 末端 `b/L ∈ [1.447, 1.47052]`、`α/L ∈ [0.5063, 0.52949]` 及紧界 `[0.506345145, 0.529487582]` 均为 `true`。
   - 左端点含零示例 `b/L ∈ [0, 0.0025]`、`α/L ∈ [0, 3.21276×10⁻⁹]` 为 `true`。
-/

open Real Set DT.Anchored19 DT.Path19

namespace DT.Lean24G

/-! ## 1. 公共比例常量与 `π / 2`、`sin`、`ψ`、`φ` 的 `Iv` 包围 -/

/-- 公用有理比例 `R = 10¹⁵`。 -/
def R : ℤ := 1000000000000000

/-- 从 `R = 10¹⁵` 到 `DT.Anchored19.S = 10²⁰` 的精确整数缩放因子 `10⁵`。 -/
def scaleFactor : ℤ := 100000

lemma R_pos : (0 : ℤ) < R := by decide
lemma R_pos_real : (0 : ℝ) < (R : ℝ) := by unfold R; norm_num
lemma L_pos : (0 : ℝ) < π / 2 := by positivity
lemma scaleFactor_mul_R : scaleFactor * R = S := by decide

/-- `π` 的 `S = 10²⁰` 闭区间包围（来自 `Real.pi_gt_d20` / `Real.pi_lt_d20`）。 -/
def piIv : Iv := ⟨314159265358979323846, 314159265358979323847⟩

/-- `L = π / 2` 的 `S = 10²⁰` 闭区间包围。 -/
def LIv : Iv := Iv.divPosNat piIv 2

theorem mem_piIv : piIv.mem π := by
  unfold Iv.mem piIv SR S
  constructor <;> norm_num <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]

theorem mem_LIv : LIv.mem (π / 2) := by
  simpa [LIv] using Iv.mem_divPosNat (by decide : 0 < 2) mem_piIv

/-- 将 `q / R` 映射到角度 `(q / R) * (π / 2)` 的 `Iv` 包围。 -/
def angleIv (q : ℤ) : Iv :=
  Iv.mul (Iv.ofIntScaled (q * scaleFactor)) LIv

theorem mem_angleIv (q : ℤ) :
    (angleIv q).mem ((q : ℝ) / (R : ℝ) * (π / 2)) := by
  have hscale : ((q * scaleFactor : ℤ) : ℝ) / SR = (q : ℝ) / (R : ℝ) := by
    have hmul : (scaleFactor : ℝ) * (R : ℝ) = SR := by
      unfold SR
      exact_mod_cast scaleFactor_mul_R
    have hsf_ne : (scaleFactor : ℝ) ≠ 0 := by unfold scaleFactor; norm_num
    rw [Int.cast_mul, ← hmul]
    field_simp [hsf_ne, R_pos_real.ne']
  have hq : (Iv.ofIntScaled (q * scaleFactor)).mem ((q : ℝ) / (R : ℝ)) := by
    rw [← hscale]
    exact Iv.mem_ofIntScaled (q * scaleFactor)
  exact Iv.mem_mul hq mem_LIv

/-- 针对非负角度 `x ≥ 0` 的高精度 `sin` 区间包围：
当 `x ≥ 1` 时利用 `sin x = cos (x - π / 2)` 改用 `Iv.cosMac`，
在 `[0, 2.57]` 全区间保持 `< 2 × 10⁻¹⁹` 误差。 -/
def sinIvPos (I : Iv) : Iv :=
  if S ≤ I.lo then Iv.cosMac (Iv.sub I LIv) else Iv.sinMacPos I

theorem mem_sinIvPos {I : Iv} {x : ℝ} (hx_nn : 0 ≤ x) (hx : I.mem x) :
    (sinIvPos I).mem (Real.sin x) := by
  unfold sinIvPos
  split_ifs
  · have h := Iv.mem_cosMac (Iv.mem_sub hx mem_LIv)
    rwa [show x - π / 2 = -(π / 2 - x) by ring, Real.cos_neg, Real.cos_pi_div_two_sub] at h
  · exact Iv.mem_sinMacPos hx_nn hx

/-- `ψ(u) = u - sin u` 在 `u = (q / R) * (π / 2)` 处的 `Iv` 包围。 -/
def psiIv (q : ℤ) : Iv :=
  let I := angleIv q
  Iv.sub I (sinIvPos I)

/-- `φ(u) = u + sin u` 在 `u = (q / R) * (π / 2)` 处的 `Iv` 包围。 -/
def phiIv (q : ℤ) : Iv :=
  let I := angleIv q
  Iv.add I (sinIvPos I)

theorem mem_psiIv {q : ℤ} (hq : 0 ≤ q) :
    (psiIv q).mem ((q : ℝ) / (R : ℝ) * (π / 2) - Real.sin ((q : ℝ) / (R : ℝ) * (π / 2))) := by
  have hx_nn : 0 ≤ (q : ℝ) / (R : ℝ) * (π / 2) :=
    mul_nonneg (div_nonneg (by exact_mod_cast hq) R_pos_real.le) L_pos.le
  exact Iv.mem_sub (mem_angleIv q) (mem_sinIvPos hx_nn (mem_angleIv q))

theorem mem_phiIv {q : ℤ} (hq : 0 ≤ q) :
    (phiIv q).mem ((q : ℝ) / (R : ℝ) * (π / 2) + Real.sin ((q : ℝ) / (R : ℝ) * (π / 2))) := by
  have hx_nn : 0 ≤ (q : ℝ) / (R : ℝ) * (π / 2) :=
    mul_nonneg (div_nonneg (by exact_mod_cast hq) R_pos_real.le) L_pos.le
  exact Iv.mem_add (mem_angleIv q) (mem_sinIvPos hx_nn (mem_angleIv q))

/-! ## 2. 可计算分段检查器 `check` 与单调性推导定理 -/

/-- 可计算分段区间检查器（比例 `R = 10¹⁵`）。
返回 `true` 时保证 `0 ≤ l ≤ h ≤ 2R`、`0 ≤ r ≤ s ≤ 2R`，以及：
- `r L / R + sin(r L / R) ≤ l L / R - sin(l L / R)`
- `h L / R - sin(h L / R) ≤ s L / R + sin(s L / R)` -/
def check (l h r s : ℤ) : Bool :=
  decide (0 ≤ l) && decide (l ≤ h) && decide (h ≤ 2 * R) &&
  decide (0 ≤ r) && decide (r ≤ s) && decide (s ≤ 2 * R) &&
  decide ((phiIv r).hi ≤ (psiIv l).lo) &&
  decide ((psiIv h).hi ≤ (phiIv s).lo)

/-- `check` 的解包引理。 -/
theorem check_spec {l h r s : ℤ} (hchk : check l h r s = true) :
    0 ≤ l ∧ l ≤ h ∧ h ≤ 2 * R ∧
    0 ≤ r ∧ r ≤ s ∧ s ≤ 2 * R ∧
    (phiIv r).hi ≤ (psiIv l).lo ∧
    (psiIv h).hi ≤ (phiIv s).lo := by
  unfold check at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- 由 `(phiIv r).hi ≤ (psiIv l).lo` 推出实数不等式 `φ(r L / R) ≤ ψ(l L / R)`。 -/
theorem phi_le_psi_of_iv {l r : ℤ} (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hle : (phiIv r).hi ≤ (psiIv l).lo) :
    (r : ℝ) / (R : ℝ) * (π / 2) + Real.sin ((r : ℝ) / (R : ℝ) * (π / 2)) ≤
      (l : ℝ) / (R : ℝ) * (π / 2) - Real.sin ((l : ℝ) / (R : ℝ) * (π / 2)) := by
  have h1 := (mem_phiIv hr).2
  have h2 := (mem_psiIv hl).1
  have hmid : ((phiIv r).hi : ℝ) / SR ≤ ((psiIv l).lo : ℝ) / SR :=
    div_le_div_of_nonneg_right (by exact_mod_cast hle) SR_pos.le
  exact (h1.trans hmid).trans h2

/-- 由 `(psiIv h).hi ≤ (phiIv s).lo` 推出实数不等式 `ψ(h L / R) ≤ φ(s L / R)`。 -/
theorem psi_le_phi_of_iv {h s : ℤ} (hh : 0 ≤ h) (hs : 0 ≤ s)
    (hle : (psiIv h).hi ≤ (phiIv s).lo) :
    (h : ℝ) / (R : ℝ) * (π / 2) - Real.sin ((h : ℝ) / (R : ℝ) * (π / 2)) ≤
      (s : ℝ) / (R : ℝ) * (π / 2) + Real.sin ((s : ℝ) / (R : ℝ) * (π / 2)) := by
  have h1 := (mem_psiIv hh).2
  have h2 := (mem_phiIv hs).1
  have hmid : ((psiIv h).hi : ℝ) / SR ≤ ((phiIv s).lo : ℝ) / SR :=
    div_le_div_of_nonneg_right (by exact_mod_cast hle) SR_pos.le
  exact (h1.trans hmid).trans h2

/-- `u ↦ u - sin u` 在 `[0, π]` 上单调递增。 -/
theorem sub_sin_monoOn : MonotoneOn (fun u : ℝ => u - sin u) (Icc 0 π) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 π)
  · exact (continuous_id.sub continuous_sin).continuousOn
  · exact (differentiable_id.sub differentiable_sin).differentiableOn
  · intro u _
    have hd : HasDerivAt (fun x : ℝ => x - sin x) (1 - cos u) u :=
      (hasDerivAt_id u).sub (hasDerivAt_sin u)
    rw [hd.deriv]
    linarith [cos_le_one u]

private lemma angle_mem_Icc {q : ℤ} (hq0 : 0 ≤ q) (hq2 : q ≤ 2 * R) :
    (q : ℝ) / (R : ℝ) * (π / 2) ∈ Icc (0 : ℝ) π := by
  constructor
  · exact mul_nonneg (div_nonneg (by exact_mod_cast hq0) R_pos_real.le) L_pos.le
  · have hqR : (q : ℝ) / (R : ℝ) ≤ 2 := by
      rw [div_le_iff₀ R_pos_real]
      exact_mod_cast hq2
    nlinarith [L_pos]

/-- 角度缩放形式的核心定理：仅需 `Touching` 与 `check l h r s = true`。 -/
theorem alpha_mem_of_check_mul {l h r s : ℤ} {b α g θ y v : ℝ}
    (ht : Touching b α g θ y v)
    (hchk : check l h r s = true)
    (hb_lo : (l : ℝ) / (R : ℝ) * (π / 2) ≤ b)
    (hb_hi : b ≤ (h : ℝ) / (R : ℝ) * (π / 2)) :
    (r : ℝ) / (R : ℝ) * (π / 2) ≤ α ∧ α ≤ (s : ℝ) / (R : ℝ) * (π / 2) := by
  rcases check_spec hchk with ⟨hl0, hlh, hh2, hr0, hrs, hs2, hlow, hupp⟩
  have hl_mem := angle_mem_Icc hl0 (hlh.trans hh2)
  have hh_mem := angle_mem_Icc (hl0.trans hlh) hh2
  have hr_mem := angle_mem_Icc hr0 (hrs.trans hs2)
  have hs_mem := angle_mem_Icc (hr0.trans hrs) hs2
  have hb_mem : b ∈ Icc (0 : ℝ) π := ⟨ht.left.1.le, ht.left.2.1.le⟩
  have hα_mem : α ∈ Icc (0 : ℝ) π := ⟨ht.right.1.le, ht.right.2.1.le⟩
  have hphi_r := phi_le_psi_of_iv hl0 hr0 hlow
  have hpsi_h := psi_le_phi_of_iv (hl0.trans hlh) (hr0.trans hrs) hupp
  constructor
  · have hmono := sub_sin_monoOn hl_mem hb_mem hb_lo
    dsimp only at hmono
    have hcmp :
        (r : ℝ) / (R : ℝ) * (π / 2) + sin ((r : ℝ) / (R : ℝ) * (π / 2)) ≤ α + sin α := by
      linarith [ht.root]
    by_contra hlt
    push Not at hlt
    have hstrict := add_sin_strictMonoOn hα_mem hr_mem hlt
    linarith
  · have hmono := sub_sin_monoOn hb_mem hh_mem hb_hi
    dsimp only at hmono
    have hcmp :
        α + sin α ≤ (s : ℝ) / (R : ℝ) * (π / 2) + sin ((s : ℝ) / (R : ℝ) * (π / 2)) := by
      linarith [ht.root]
    by_contra hgt
    push Not at hgt
    have hstrict := add_sin_strictMonoOn hs_mem hα_mem hgt
    linarith

/-- 核心比值形式定理：`b / L ∈ [l / R, h / R]` 且 `check l h r s = true` 推出
`α / L ∈ [r / R, s / R]`（无需 `X` 参数）。 -/
theorem alpha_mem_of_check {l h r s : ℤ} {b α g θ y v : ℝ}
    (ht : Touching b α g θ y v)
    (hchk : check l h r s = true)
    (hb_lo : (l : ℝ) / (R : ℝ) ≤ b / (π / 2))
    (hb_hi : b / (π / 2) ≤ (h : ℝ) / (R : ℝ)) :
    (r : ℝ) / (R : ℝ) ≤ α / (π / 2) ∧ α / (π / 2) ≤ (s : ℝ) / (R : ℝ) := by
  have hb_lo' : (l : ℝ) / (R : ℝ) * (π / 2) ≤ b := (le_div_iff₀ L_pos).mp hb_lo
  have hb_hi' : b ≤ (h : ℝ) / (R : ℝ) * (π / 2) := (div_le_iff₀ L_pos).mp hb_hi
  obtain ⟨h1, h2⟩ := alpha_mem_of_check_mul ht hchk hb_lo' hb_hi'
  exact ⟨(le_div_iff₀ L_pos).mpr h1, (div_le_iff₀ L_pos).mpr h2⟩

/-- 带完整任务假设签名的主接口定理：
`Touching b α g θ y v`、`b ≤ L + X`、`0 < X < 1`、`cos X = X`、`b / L ∈ [l / R, h / R]`
且 `check l h r s = true` 推出 `α / L ∈ [r / R, s / R]`。 -/
theorem alpha_mem_of_check_touching {l h r s : ℤ} {X b α g θ y v : ℝ}
    (ht : Touching b α g θ y v)
    (_hX0 : 0 < X) (_hX1 : X < 1) (_hdot : Real.cos X = X)
    (_hbX : b ≤ π / 2 + X)
    (hchk : check l h r s = true)
    (hb_lo : (l : ℝ) / (R : ℝ) ≤ b / (π / 2))
    (hb_hi : b / (π / 2) ≤ (h : ℝ) / (R : ℝ)) :
    (r : ℝ) / (R : ℝ) ≤ α / (π / 2) ∧ α / (π / 2) ≤ (s : ℝ) / (R : ℝ) :=
  alpha_mem_of_check ht hchk hb_lo hb_hi

/-! ## 3. 内核实测示例（`by decide`） -/

/-- 原提示字面值 `l=2500000000000, h=4000000000000, r=3000000000, s=30000000000` 为 `false`：
因为 `b/L = 0.0025` 时 `α/L ≈ 3.212759 × 10⁻⁹`，而 `r / R = 3 × 10⁻⁶` 偏大 `1000×`。 -/
theorem test_small_orig_false :
    check 2500000000000 4000000000000 3000000000 30000000000 = false := by
  decide

/-- 修正 `1000×` 后的小角示例：`b/L ∈ [0.0025, 0.004]` ⇒ `α/L ∈ [3×10⁻⁹, 3×10⁻⁸]`。 -/
theorem test_small_corr :
    check 2500000000000 4000000000000 3000000 30000000 = true := by
  decide

/-- `R = 10¹⁵` 比例下小角段的 1-ULP 紧界：`r = 3212759, s = 13159447`。 -/
theorem test_small_tight :
    check 2500000000000 4000000000000 3212759 13159447 = true := by
  decide

/-- 左端含零示例：`b/L ∈ [0, 0.0025]` ⇒ `α/L ∈ [0, 3.21276 × 10⁻⁹]`。 -/
theorem test_zero_edge :
    check 0 2500000000000 0 3212760 = true := by
  decide

/-- `b` 末端示例：`b/L ∈ [1.447, 1.47052]` ⇒ `α/L ∈ [0.5063, 0.52949]`。 -/
theorem test_end_band :
    check 1447000000000000 1470520000000000 506300000000000 529490000000000 = true := by
  decide

/-- `b` 末端的紧界示例：`α/L ∈ [0.506345145, 0.529487582]`。 -/
theorem test_end_tight :
    check 1447000000000000 1470520000000000 506345145000000 529487582000000 = true := by
  decide

/-! ## 4. 可直接调用的分段推论 -/

theorem alpha_mem_small_corr {b α g θ y v : ℝ}
    (ht : Touching b α g θ y v)
    (hb_lo : (2500000000000 : ℝ) / (R : ℝ) ≤ b / (π / 2))
    (hb_hi : b / (π / 2) ≤ (4000000000000 : ℝ) / (R : ℝ)) :
    (3000000 : ℝ) / (R : ℝ) ≤ α / (π / 2) ∧ α / (π / 2) ≤ (30000000 : ℝ) / (R : ℝ) :=
  alpha_mem_of_check ht test_small_corr hb_lo hb_hi

theorem alpha_mem_small_tight {b α g θ y v : ℝ}
    (ht : Touching b α g θ y v)
    (hb_lo : (2500000000000 : ℝ) / (R : ℝ) ≤ b / (π / 2))
    (hb_hi : b / (π / 2) ≤ (4000000000000 : ℝ) / (R : ℝ)) :
    (3212759 : ℝ) / (R : ℝ) ≤ α / (π / 2) ∧ α / (π / 2) ≤ (13159447 : ℝ) / (R : ℝ) :=
  alpha_mem_of_check ht test_small_tight hb_lo hb_hi

theorem alpha_mem_end_band {b α g θ y v : ℝ}
    (ht : Touching b α g θ y v)
    (hb_lo : (1447000000000000 : ℝ) / (R : ℝ) ≤ b / (π / 2))
    (hb_hi : b / (π / 2) ≤ (1470520000000000 : ℝ) / (R : ℝ)) :
    (506300000000000 : ℝ) / (R : ℝ) ≤ α / (π / 2) ∧ α / (π / 2) ≤ (529490000000000 : ℝ) / (R : ℝ) :=
  alpha_mem_of_check ht test_end_band hb_lo hb_hi

theorem alpha_mem_end_tight {b α g θ y v : ℝ}
    (ht : Touching b α g θ y v)
    (hb_lo : (1447000000000000 : ℝ) / (R : ℝ) ≤ b / (π / 2))
    (hb_hi : b / (π / 2) ≤ (1470520000000000 : ℝ) / (R : ℝ)) :
    (506345145000000 : ℝ) / (R : ℝ) ≤ α / (π / 2) ∧ α / (π / 2) ≤ (529487582000000 : ℝ) / (R : ℝ) :=
  alpha_mem_of_check ht test_end_tight hb_lo hb_hi

theorem alpha_mem_zero_edge {b α g θ y v : ℝ}
    (ht : Touching b α g θ y v)
    (hb_lo : (0 : ℝ) / (R : ℝ) ≤ b / (π / 2))
    (hb_hi : b / (π / 2) ≤ (2500000000000 : ℝ) / (R : ℝ)) :
    (0 : ℝ) / (R : ℝ) ≤ α / (π / 2) ∧ α / (π / 2) ≤ (3212760 : ℝ) / (R : ℝ) :=
  alpha_mem_of_check ht test_zero_edge hb_lo hb_hi

#print axioms alpha_mem_of_check
#print axioms alpha_mem_of_check_touching
#print axioms alpha_mem_of_check_mul
#print axioms test_small_orig_false
#print axioms test_small_corr
#print axioms test_small_tight
#print axioms test_zero_edge
#print axioms test_end_band
#print axioms test_end_tight
#print axioms alpha_mem_small_corr
#print axioms alpha_mem_small_tight
#print axioms alpha_mem_zero_edge
#print axioms alpha_mem_end_band
#print axioms alpha_mem_end_tight

end DT.Lean24G
