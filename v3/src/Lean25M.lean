import Lean23I
import Lean23L
import Lean23Q
import Lean24H

/-!
# Lean25M：共角点 `W` 处 `p.turn` 与 `p.rep 1 '' p.upper p.H` 的 `Tiles` 完整证明

命名空间：`DT.Lean25M`
交付目录：`scratch/Lean25M`
依赖：`import Lean23I`、`import Lean23L`、`import Lean23Q`、`import Lean24H`

## 主要结论（地面集 `W = p.pool`，对任意 `p : Plan` 无额外假设）

1. **通用任意尺度角点楔形定理**：
   - `wide_W_wedge` / `wide_W_expand`：利用角点 `o ∈ K` 与几何保护射线 `o + (w0_rad * (1/1.18)^i) • e ∈ K`，
     以 `r_i ∈ [0.80 * min a b, 0.96 * min a b]` 选择保护点，在任意尺度比 `a / b` 下导出 `Four K (o + a • U) (o + b • V)`。
2. **`p.rep 1 '' p.upper p.H` 相对于 `p.W` 的统一正锥包围**：
   - `rep1_upper_cone`：直接由 `Lean23I.plan_upper_angle_and_curvature_first` 与单调性导出：
     对任意 `g ∈ (p.H, p.G]`，`p.pt 1 (p.s.rail 1 g) - p.W = c₁ • v₁ + c₂ • v₂`（`c₁, c₂ > 0`），
     且 `‖p.pt 1 (p.s.rail 1 g) - p.W‖ ≤ p.m`。
3. **共角点 `W` 近端任意尺度闭合**：
   - `turn_rep1_upper_near_W`：对全部 `θ ∈ [p.high - 0.0004, p.high)`（明确弧长宽度 `0.0004 * p.R > 0.000236`）
     与全部 `g ∈ (p.H, p.G]`（任意尺度比），由 `p.exitSite` 与 `p.rw0` 在 `p.pool` 中导出 `Four` 与 `Agrees`。
4. **全域完全闭合主定理**：
   - `turn_tiles_rep1_upper (p : Plan) : Tiles p.built p.pool p.turn (p.rep 1 '' p.upper p.H)`
   - 分区覆盖全部 `[p.low, p.high] × [p.H, p.G]`：
     - `A`（`s ∈ (0, 0.0004]`, `g ∈ (p.H, p.G]`）：`turn_rep1_upper_near_W`（`W` + `p.rw0` 楔形）。
     - `B1`（`s ∈ [0.0004, 0.001]`, `g ∈ (p.H, p.G]`）：`Lean23Q.turn_no_support_of_witness_ratio`（挡点 `p.extra 4` + AM-GM）。
     - `B2`（`s ∈ [0.001, 0.045]`, `g ∈ (p.H, p.G]`）：`Lean23Q.turn_no_support_of_witness_ratio`（挡点 `p.extra 0`）。
     - `C`（`s ∈ [0.045, p.high - p.low)`, `g ∈ (p.H, p.G]`）：`Lean23Q.turn_agrees_neg`。
     - `D`（`s ∈ (0, p.high - p.low)`, `g = p.H`）：`circleArcTag p.built (.right 0)`（`rightTag`）。
     - `E`（`s = 0` 即 `p.exitSite`, `g ∈ [p.H, p.G]`）：`g = p.H` 平凡；`g ∈ (p.H, p.G)` 用 `Lean23I.plan_copy_upper_stop_pool`；
       `g = p.G` 用 `Lean24H.agrees_norm_of_checkFourZ`（挡点 `p.pt 1 (p.s.rail 1 (-0.354))` 与 `p.extra 5`）。
     - `F`（`s = p.high - p.low` 即 `p.botSite`, `g ∈ [p.H, p.G]`）：`g = p.H` 用 `circleArcTag p.built (.right 0)`（`rightTag`）；
       `g ∈ (p.H, p.G]` 用圆上 `Four`（挡点 `p.T` 与 `switchArcPt p.O p.R ((p.low + p.high)/2)`）。

零 `sorry`、零 `admit`、零 `native_decide`、零自定义公理。
-/

open Real Set Filter Topology DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23I DT.Lean23L DT.Lean23M DT.Lean23N DT.Lean23Q DT.Lean24H
open scoped RealInnerProductSpace Classical

namespace DT.Lean25M

set_option maxRecDepth 4096

/-! ## 0. 可计算包围盒常数（供 `W` vs `Y` 处的 `checkFourZ` 使用） -/

/-- `g_mid = -0.354` 在 `Radial21.Window 13` 内，用于 `W` vs `Y` 的 `Four` 阻挡见证点。 -/
def gMidIv : Iv := Iv.ofIntScaled (-354 * (10 ^ 17 : ℤ))

/-- `p.s.rail 1 (-0.354)` 的字面量 `Iv` 包围（由 `upperIv 13 gMidIv` 推出）。 -/
def midRailRawIv : Iv × Iv × Iv := upperIv 13 gMidIv

/-- 归一化 `(p.pt 1 (p.s.rail 1 (-0.354)) - p.W) / p.m` 的坐标包围盒。 -/
def sMidNBox : PBox :=
  ((midRailRawIv.1.sub topH0Iv).div dTptHIv,
   (topH1Iv.sub midRailRawIv.2.1).div dTptHIv)

/-- `W` 在 `(p.W, p.m)` 归一化坐标下的包围盒。 -/
def WnBox : PBox := (Iv.ofIntScaled 0, Iv.ofIntScaled 0)

/-- `Y = p.rep 1 p.topSite` 在 `(p.W, p.m)` 归一化坐标下的包围盒（复用 `Lean24H.YnBoxLit`）。 -/
def YnBox : PBox := YnBoxLit.xy

/-- `D5 = p.extra 5` 在 `(p.W, p.m)` 归一化坐标下的包围盒。 -/
def D5nBox : PBox := (extraBox 5).xy

/-- 纯整数内核验证：`(W, Y)` 被 `(s_mid, D5)` 通过 `checkFourZ` 严格阻挡。 -/
theorem check_WY_four : checkFourZ WnBox YnBox sMidNBox D5nBox = true := by decide

noncomputable section

/-! ## 1. 初等三角界与基础几何恒等式 -/

private lemma norm2_sq (z : P) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [norm2]; ring

lemma sin_ge_sub_cube_div_six {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ sin x := by
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun u => sin u - (u - u ^ 3 / 6))
      (cos t - (1 - t ^ 2 / 2)) t := by
    intro t _
    have h1 := Real.hasDerivAt_sin t
    have h2 := (hasDerivAt_id t).sub (((hasDerivAt_pow 3 t).div_const (6 : ℝ)))
    have h := h1.sub h2
    have hfeq : (fun u => sin u - (u - u ^ 3 / 6)) = (sin - (id - fun u => u ^ 3 / 6)) := by
      funext u; rfl
    rw [hfeq]
    refine h.congr_deriv ?_
    norm_num; ring
  have hmono : MonotoneOn (fun u => sin u - (u - u ^ 3 / 6)) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hd t (interior_subset ht)).deriv]
        have hc : 1 - t ^ 2 / 2 ≤ cos t := Real.one_sub_sq_div_two_le_cos
        linarith)
  have h0 : (0 : ℝ) ∈ Ici 0 := by simp
  have := hmono h0 hx hx
  simp only [sin_zero] at this
  linarith

lemma cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24) - cos u)
      ((-t + t ^ 3 / 6) + sin t) t := by
    intro t _
    have h1 := ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const (2 : ℝ))).add
      ((hasDerivAt_pow 4 t).div_const (24 : ℝ))
    have h := h1.sub (Real.hasDerivAt_cos t)
    have hfeq : (fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24) - cos u) =
        ((((fun _ => (1 : ℝ)) - fun u => u ^ 2 / 2) + fun u => u ^ 4 / 24) - cos) := by
      funext u; rfl
    rw [hfeq]
    refine h.congr_deriv ?_
    norm_num; ring
  have hmono : MonotoneOn (fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24) - cos u) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hd t (interior_subset ht)).deriv]
        linarith [sin_ge_sub_cube_div_six (interior_subset ht)])
  have h0 : (0 : ℝ) ∈ Ici 0 := by simp
  have := hmono h0 hx hx
  simp only [cos_zero] at this
  linarith

lemma sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun u => (u - u ^ 3 / 6 + u ^ 5 / 120) - sin u)
      ((1 - t ^ 2 / 2 + t ^ 4 / 24) - cos t) t := by
    intro t _
    have h1 := ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const (6 : ℝ))).add
      ((hasDerivAt_pow 5 t).div_const (120 : ℝ))
    have h := h1.sub (Real.hasDerivAt_sin t)
    have hfeq : (fun u => (u - u ^ 3 / 6 + u ^ 5 / 120) - sin u) =
        (((id - fun u => u ^ 3 / 6) + fun u => u ^ 5 / 120) - sin) := by
      funext u; rfl
    rw [hfeq]
    refine h.congr_deriv ?_
    norm_num; ring
  have hmono : MonotoneOn (fun u => (u - u ^ 3 / 6 + u ^ 5 / 120) - sin u) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hd t (interior_subset ht)).deriv]
        linarith [cos_le_taylor4 (interior_subset ht)])
  have h0 : (0 : ℝ) ∈ Ici 0 := by simp
  have := hmono h0 hx hx
  simp only [sin_zero] at this
  linarith

private lemma sin_bounds_0594_0732 {x : ℝ} (hlo : 0.594 ≤ x) (hhi : x ≤ 0.732) :
    0.558 ≤ sin x ∧ sin x ≤ 0.672 := by
  have hm_lo := Real.strictMonoOn_sin.monotoneOn
    (show (0.594 : ℝ) ∈ Icc (-(π / 2)) (π / 2) by constructor <;> linarith [Real.pi_gt_three])
    (show x ∈ Icc (-(π / 2)) (π / 2) by constructor <;> linarith [Real.pi_gt_three]) hlo
  have hm_hi := Real.strictMonoOn_sin.monotoneOn
    (show x ∈ Icc (-(π / 2)) (π / 2) by constructor <;> linarith [Real.pi_gt_three])
    (show (0.732 : ℝ) ∈ Icc (-(π / 2)) (π / 2) by constructor <;> linarith [Real.pi_gt_three]) hhi
  have hs_lo := sin_ge_sub_cube_div_six (by norm_num : (0 : ℝ) ≤ 0.594)
  have hs_hi := sin_le_taylor5 (by norm_num : (0 : ℝ) ≤ 0.732)
  constructor <;> linarith

private lemma cos_bounds_0594_0732 {x : ℝ} (hlo : 0.594 ≤ x) (hhi : x ≤ 0.732) :
    0.73 ≤ cos x := by
  have hc : 1 - x ^ 2 / 2 ≤ cos x := Real.one_sub_sq_div_two_le_cos
  have hx2 : x ^ 2 ≤ 0.536 := by nlinarith
  linarith

private lemma sin_bounds_0346_0371 {x : ℝ} (hlo : 0.346 ≤ x) (hhi : x ≤ 0.371) :
    0.339 ≤ sin x ∧ sin x ≤ 0.363 := by
  have hm_lo := Real.strictMonoOn_sin.monotoneOn
    (show (0.346 : ℝ) ∈ Icc (-(π / 2)) (π / 2) by constructor <;> linarith [Real.pi_gt_three])
    (show x ∈ Icc (-(π / 2)) (π / 2) by constructor <;> linarith [Real.pi_gt_three]) hlo
  have hm_hi := Real.strictMonoOn_sin.monotoneOn
    (show x ∈ Icc (-(π / 2)) (π / 2) by constructor <;> linarith [Real.pi_gt_three])
    (show (0.371 : ℝ) ∈ Icc (-(π / 2)) (π / 2) by constructor <;> linarith [Real.pi_gt_three]) hhi
  have hs_lo := sin_ge_sub_cube_div_six (by norm_num : (0 : ℝ) ≤ 0.346)
  have hs_hi := sin_le_taylor5 (by norm_num : (0 : ℝ) ≤ 0.371)
  constructor <;> linarith

private lemma cos_bounds_0346_0371 {x : ℝ} (hlo : 0.346 ≤ x) (hhi : x ≤ 0.371) :
    0.931 ≤ cos x ∧ cos x ≤ 0.941 := by
  have hc1 : 1 - x ^ 2 / 2 ≤ cos x := Real.one_sub_sq_div_two_le_cos
  have hc2 := cos_le_taylor4 (by linarith : (0 : ℝ) ≤ x)
  have hx2_lo : (0.346 : ℝ) ^ 2 ≤ x ^ 2 := by nlinarith
  have hx2_hi : x ^ 2 ≤ (0.371 : ℝ) ^ 2 := by nlinarith
  have hx4_hi : x ^ 4 ≤ (0.371 : ℝ) ^ 4 := by nlinarith
  constructor <;> linarith

private lemma sin_lb_on_interval {a x : ℝ} (ha0 : 0 ≤ a) (hax : a ≤ x) (hxpi : x ≤ π / 2) :
    a - a ^ 3 / 6 ≤ sin x := by
  have hm := Real.strictMonoOn_sin.monotoneOn
    (show a ∈ Icc (-(π / 2)) (π / 2) by constructor <;> linarith [Real.pi_gt_three])
    (show x ∈ Icc (-(π / 2)) (π / 2) by constructor <;> linarith [Real.pi_gt_three]) hax
  linarith [sin_ge_sub_cube_div_six ha0]

lemma turn_eq_det2 (o p q : P) : turn o p q = det2 (p - o) (q - o) := by
  simp only [turn, det2, PiLp.sub_apply]

lemma turn_smul_add (o U V : P) (a b : ℝ) :
    turn o (o + a • U) (o + b • V) = a * b * det2 U V := by
  rw [turn_eq_det2]
  simp only [add_sub_cancel_left, det2, PiLp.smul_apply, smul_eq_mul]
  ring

lemma translated_inc_eq (o p q w : P) :
    inc o p q w =
      ‖w - o‖ ^ 2 * turn o p q - ‖p - o‖ ^ 2 * turn o w q - ‖q - o‖ ^ 2 * turn o p w := by
  unfold inc
  simp only [turn, norm2_sq, PiLp.sub_apply]
  ring

private lemma eVec_zero (α : ℝ) : eVec α 0 = cos α := by
  simp [eVec, linVec2, e0, e1]

private lemma eVec_one (α : ℝ) : eVec α 1 = sin α := by
  simp [eVec, linVec2, e0, e1]

lemma unitVec_eq_eVec (α : ℝ) : unitVec α = eVec α := by
  ext i; fin_cases i
  · change cos α = eVec α 0; rw [eVec_zero]
  · change sin α = eVec α 1; rw [eVec_one]

lemma norm_eVec (α : ℝ) : ‖eVec α‖ = 1 := by
  have hsq : ‖eVec α‖ ^ 2 = 1 := by
    rw [norm2_sq, eVec_zero, eVec_one]; exact cos_sq_add_sin_sq α
  nlinarith [norm_nonneg (eVec α)]

lemma norm_unitVec (α : ℝ) : ‖unitVec α‖ = 1 := by
  rw [unitVec_eq_eVec]; exact norm_eVec α

lemma det2_eVec (α β : ℝ) : det2 (eVec α) (eVec β) = sin (β - α) := by
  simp only [det2, eVec_zero, eVec_one, sin_sub]; ring

lemma inner_eVec (α β : ℝ) : ⟪eVec α, eVec β⟫ = cos (β - α) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, eVec_zero, eVec_one, eVec_zero, eVec_one, cos_sub]
  simp only [RCLike.inner_apply, conj_trivial]

lemma det2_add_right (u v w : P) : det2 u (v + w) = det2 u v + det2 u w := by
  simp only [det2, PiLp.add_apply]; ring

lemma det2_smul_right (u v : P) (c : ℝ) : det2 u (c • v) = c * det2 u v := by
  simp only [det2, PiLp.smul_apply, smul_eq_mul]; ring

lemma det2_smul_left (u v : P) (c : ℝ) : det2 (c • u) v = c * det2 u v := by
  simp only [det2, PiLp.smul_apply, smul_eq_mul]; ring

/-- 从 `0 < m ≤ r0` 选出 `i : ℕ`，使 `r0 * (1 / 1.18)^i ∈ [0.80 * m, 0.96 * m]`。 -/
lemma pick_min_band {m r0 : ℝ} (hm : 0 < m) (hfirst : m ≤ r0) :
    ∃ i : ℕ, 0.80 * m ≤ r0 * (1 / 1.18 : ℝ) ^ i ∧ r0 * (1 / 1.18 : ℝ) ^ i ≤ 0.96 * m := by
  have hlt : (1 / 1.18 : ℝ) < 1 := by norm_num
  have hr0 : 0 < r0 := by linarith
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < 0.96 * m / r0 by positivity) hlt
  have hsmall : r0 * (1 / 1.18 : ℝ) ^ N ≤ 0.96 * m := by
    have := mul_lt_mul_of_pos_left hN hr0
    rw [mul_div_cancel₀ _ hr0.ne'] at this
    exact this.le
  have hex : ∃ i : ℕ, r0 * (1 / 1.18 : ℝ) ^ i ≤ 0.96 * m := ⟨N, hsmall⟩
  let i := Nat.find hex
  have hi : r0 * (1 / 1.18 : ℝ) ^ i ≤ 0.96 * m := Nat.find_spec hex
  have hi_ne : i ≠ 0 := by
    intro h0
    have : r0 ≤ 0.96 * m := by simpa [h0] using hi
    linarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hi_ne
  have hprev : 0.96 * m < r0 * (1 / 1.18 : ℝ) ^ j :=
    lt_of_not_ge (Nat.find_min hex (by omega))
  refine ⟨i, ?_, hi⟩
  rw [hj, pow_succ]
  nlinarith

/-- `W` 角点专用楔形引理：对任意正数 `a, b`，只要 `r ∈ [0.80 * min a b, 0.96 * min a b]`，
    即可导出 `Four K p q`，完全不限制 `a / b` 比值。 -/
theorem wide_W_wedge {K : Set P} {p q o w : P} {a b r : ℝ}
    (ho : o ∈ K) (hw : w ∈ K) (ha : 0 < a) (hb : 0 < b)
    (lo : 0.80 * min a b ≤ r) (hi : r ≤ 0.96 * min a b)
    (pq : 0 < turn o p q) (angle : turn o p q ≤ 0.68 * a * b)
    (pw : 0.88 * a * r ≤ turn o p w) (wq : 0.94 * r * b ≤ turn o w q)
    (np : 0.95 * a ^ 2 ≤ ‖p - o‖ ^ 2) (nq : 0.95 * b ^ 2 ≤ ‖q - o‖ ^ 2)
    (nw : ‖w - o‖ ^ 2 = r ^ 2) : Four K p q := by
  have hr : 0 < r := lt_of_lt_of_le (mul_pos (by norm_num) (lt_min ha hb)) lo
  have htri : turn p q w = turn o p q - turn o p w - turn o w q := by unfold turn; ring
  have ht_w : turn p q w < 0 := by
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab] at lo
      have h1 : 0.80 * a * b ≤ r * b := by nlinarith
      nlinarith
    · rw [min_eq_right hba] at lo
      have h1 : 0.80 * a * b ≤ a * r := by nlinarith
      nlinarith
  refine ⟨o, ho, w, hw, by rwa [show turn p q o = turn o p q by unfold turn; ring], ht_w, ?_⟩
  have cyc : inc p q o w = inc o p q w := by unfold inc turn; ring
  rw [cyc, translated_inc_eq, nw]
  have h1 : r ^ 2 * turn o p q ≤ r ^ 2 * (0.68 * a * b) :=
    mul_le_mul_of_nonneg_left angle (sq_nonneg r)
  have h2 : 0.95 * a ^ 2 * (0.94 * r * b) ≤ ‖p - o‖ ^ 2 * turn o w q :=
    mul_le_mul np wq (by positivity) (sq_nonneg _)
  have h3 : 0.95 * b ^ 2 * (0.88 * a * r) ≤ ‖q - o‖ ^ 2 * turn o p w :=
    mul_le_mul nq pw (by positivity) (sq_nonneg _)
  have hrm1 : r ≤ 0.96 * a := hi.trans (mul_le_mul_of_nonneg_left (min_le_left a b) (by norm_num))
  have hrm2 : r ≤ 0.96 * b := hi.trans (mul_le_mul_of_nonneg_left (min_le_right a b) (by norm_num))
  nlinarith [mul_pos (mul_pos ha hb) hr]

/-- 归一化弦向量版本：只要 `min a b ≤ w0_rad`，就可在任意 `a / b` 比值下由几何保护射线导出 `Four`。 -/
theorem wide_W_expand {K : Set P} {o U V e : P} {a b w0_rad : ℝ}
    (ho : o ∈ K)
    (hray : ∀ i : ℕ, o + (w0_rad * (1 / 1.18 : ℝ) ^ i) • e ∈ K)
    (ha : 0 < a) (hb : 0 < b)
    (hfirst : min a b ≤ w0_rad)
    (he : ‖e‖ = 1)
    (hdet_pos : 0 < det2 U V) (hdet_hi : det2 U V ≤ 0.68)
    (hUe : 0.88 ≤ det2 U e) (heV : 0.94 ≤ det2 e V)
    (hU2 : 0.95 ≤ ‖U‖ ^ 2) (hV2 : 0.95 ≤ ‖V‖ ^ 2) :
    Four K (o + a • U) (o + b • V) := by
  obtain ⟨i, hr_lo, hr_hi⟩ := pick_min_band (lt_min ha hb) hfirst
  have hr_pos : 0 < w0_rad * (1 / 1.18 : ℝ) ^ i :=
    lt_of_lt_of_le (mul_pos (by norm_num) (lt_min ha hb)) hr_lo
  refine wide_W_wedge ho (hray i) ha hb hr_lo hr_hi ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [turn_smul_add]; exact mul_pos (mul_pos ha hb) hdet_pos
  · rw [turn_smul_add]; nlinarith [mul_pos ha hb]
  · rw [turn_smul_add]; nlinarith [mul_pos ha hr_pos]
  · rw [turn_smul_add]; nlinarith [mul_pos hr_pos hb]
  · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    nlinarith [sq_nonneg a]
  · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    nlinarith [sq_nonneg b]
  · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he, one_pow, mul_one]

/-- 圆上四点 `inc` 恒等式（推广至任意圆心 `O` 与半径 `R`）。 -/
lemma inc_on_circle {O p q a b : P} {R : ℝ}
    (hp : dist O p = R) (ha : dist O a = R) (hb : dist O b = R) :
    inc p q a b = turn p a b * (dist O q ^ 2 - R ^ 2) := by
  have hp_n : ‖p - O‖ ^ 2 = R ^ 2 := by
    have := congrArg (· ^ 2) hp; rwa [dist_comm, dist_eq_norm] at this
  have ha_n : ‖a - O‖ ^ 2 = R ^ 2 := by
    have := congrArg (· ^ 2) ha; rwa [dist_comm, dist_eq_norm] at this
  have hb_n : ‖b - O‖ ^ 2 = R ^ 2 := by
    have := congrArg (· ^ 2) hb; rwa [dist_comm, dist_eq_norm] at this
  have hshift : inc p q a b = inc (p - O) (q - O) (a - O) (b - O) := by
    unfold inc turn; rw [norm2_sq, norm2_sq, norm2_sq, norm2_sq, norm2_sq, norm2_sq, norm2_sq, norm2_sq]
    simp only [PiLp.sub_apply]; ring
  have htshift : turn p a b = turn (p - O) (a - O) (b - O) := by
    unfold turn; simp only [PiLp.sub_apply]; ring
  rw [hshift, htshift, show dist O q = ‖q - O‖ by rw [dist_comm, dist_eq_norm]]
  unfold inc
  rw [hp_n, ha_n, hb_n]
  ring

/-- 若 `p, a, b` 同在圆 `(O, R)` 上、`q` 在圆外，且 `turn p q a > 0`、`turn p q b < 0`、`turn p a b < 0`，
    则 `Four K p q`。 -/
lemma circle_four {K : Set P} {O p q a b : P} {R : ℝ}
    (haK : a ∈ K) (hbK : b ∈ K)
    (hp : dist O p = R) (ha : dist O a = R) (hb : dist O b = R)
    (hq : R < dist O q) (hR : 0 ≤ R)
    (hta : 0 < turn p q a) (htb : turn p q b < 0) (htab : turn p a b < 0) :
    Four K p q := by
  refine ⟨a, haK, b, hbK, hta, htb, ?_⟩
  rw [inc_on_circle hp ha hb]
  exact mul_neg_of_neg_of_pos htab (by nlinarith)

/-! ## 2. `Plan` 成员与常数界（复用 `Lean23I`, `Lean23L`, `Lean23M`, `Lean24H`） -/

private lemma unit_subset_pool (p : Plan) : ground p.unit ⊆ p.pool := by
  rintro _ ⟨x, hx, rfl⟩
  exact Or.inl (mem_iUnion.mpr ⟨0, ⟨x.1, ⟨x, hx, rfl⟩, by simp [Plan.pt, simIter]⟩⟩)

lemma exitSite_mem_pool (p : Plan) : p.W ∈ p.pool :=
  unit_subset_pool p ⟨p.exitSite, Or.inl (Or.inl (Or.inl (by
    rw [← turn_high_eq_exitSite p]; exact ⟨p.high, ⟨p.corners.1.le, le_rfl⟩, rfl⟩))), rfl⟩

lemma topSite_mem_pool (p : Plan) : p.T ∈ p.pool :=
  unit_subset_pool p ⟨p.topSite, Or.inl (Or.inl (Or.inr rfl)), rfl⟩

lemma turn_mem_pool (p : Plan) {θ : ℝ} (hθ : θ ∈ Icc p.low p.high) :
    switchArcPt p.O p.R θ ∈ p.pool :=
  unit_subset_pool p ⟨(switchArcPt p.O p.R θ, switchArcLabel (p.v p.G) p.R p.G p.B θ),
    Or.inl (Or.inl (Or.inl ⟨θ, hθ, rfl⟩)), rfl⟩

lemma rw0_guard_mem_pool (p : Plan) (i : ℕ) :
    (Layer20.guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 i).1 ∈ p.pool :=
  unit_subset_pool p ⟨Layer20.guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 i,
    Or.inr (Or.inl (Or.inl (Or.inl (mem_insert_of_mem _ ⟨i, rfl⟩)))), rfl⟩

lemma extra_mem_pool (p : Plan) (i : Fin 6) : (p.extra i).1 ∈ p.pool :=
  DT.Lean24H.extra_fst_mem_pool p i

lemma rw0_guard_eq (p : Plan) (i : ℕ) :
    (Layer20.guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 i).1 =
      p.W + (0.381308 * p.m * (1 / 1.18 : ℝ) ^ i) • eVec (-0.054) := by
  unfold Layer20.guard guardRayPt Plan.exitSite
  rw [unitVec_eq_eVec, one_div, inv_pow]

lemma switchArcPt_sub_O_eq (p : Plan) (θ : ℝ) : switchArcPt p.O p.R θ - p.O = p.R • eVec θ := by
  unfold switchArcPt; rw [add_sub_cancel_left, unitVec_eq_eVec]

lemma W_sub_O_eq (p : Plan) : p.W - p.O = p.R • eVec p.high := by
  have h : p.W = switchArcPt p.O p.R p.high := (congrArg Prod.fst (turn_high_eq_exitSite p)).symm
  rw [h, switchArcPt_sub_O_eq]

private lemma switchArcPt_sub_eq_chord (O : P) (R a b : ℝ) :
    switchArcPt O R a - switchArcPt O R b =
      (2 * R * sin ((a - b) / 2)) • eVec ((a + b) / 2 + π / 2) := by
  have ha : a = (a + b) / 2 + (a - b) / 2 := by ring
  have hb : b = (a + b) / 2 - (a - b) / 2 := by ring
  have hcos : cos a - cos b = -2 * sin ((a + b) / 2) * sin ((a - b) / 2) := by
    rw [ha, hb, cos_add, cos_sub]; ring
  have hsin : sin a - sin b = 2 * cos ((a + b) / 2) * sin ((a - b) / 2) := by
    rw [ha, hb, sin_add, sin_sub]; ring
  ext i; fin_cases i
  · change (O 0 + R * cos a) - (O 0 + R * cos b) =
        (2 * R * sin ((a - b) / 2)) * eVec ((a + b) / 2 + π / 2) 0
    rw [eVec_zero, cos_add, cos_pi_div_two, sin_pi_div_two]
    linarith [congrArg (R * ·) hcos]
  · change (O 1 + R * sin a) - (O 1 + R * sin b) =
        (2 * R * sin ((a - b) / 2)) * eVec ((a + b) / 2 + π / 2) 1
    rw [eVec_one, sin_add, cos_pi_div_two, sin_pi_div_two]
    linarith [congrArg (R * ·) hsin]

lemma W_sub_switchArcPt (p : Plan) (θ : ℝ) :
    p.W - switchArcPt p.O p.R θ =
      (2 * p.R * sin ((p.high - θ) / 2)) • eVec (p.high - (p.high - θ) / 2 + π / 2) := by
  have hW : p.W = switchArcPt p.O p.R p.high := (congrArg Prod.fst (turn_high_eq_exitSite p)).symm
  rw [hW, switchArcPt_sub_eq_chord]
  congr 2; ring

lemma switchArcPt_sub_W (p : Plan) (θ : ℝ) :
    switchArcPt p.O p.R θ - p.W =
      (2 * p.R * sin ((p.high - θ) / 2)) • eVec (p.high - (p.high - θ) / 2 - π / 2) := by
  rw [show switchArcPt p.O p.R θ - p.W = -(p.W - switchArcPt p.O p.R θ) by abel,
    W_sub_switchArcPt, ← smul_neg]
  congr 1
  set α := p.high - (p.high - θ) / 2
  ext i; fin_cases i
  · change -(eVec (α + π / 2) 0) = eVec (α - π / 2) 0
    rw [eVec_zero, eVec_zero, cos_add_pi_div_two, cos_sub_pi_div_two, neg_neg]
  · change -(eVec (α + π / 2) 1) = eVec (α - π / 2) 1
    rw [eVec_one, eVec_one, sin_add_pi_div_two, sin_sub_pi_div_two]

lemma norm_switchArcPt_sub_W (p : Plan) {θ : ℝ} (hθ : θ ∈ Icc p.low p.high) :
    ‖switchArcPt p.O p.R θ - p.W‖ = 2 * p.R * sin ((p.high - θ) / 2) := by
  rw [switchArcPt_sub_W, norm_smul, Real.norm_eq_abs, norm_eVec, mul_one]
  have hs0 : 0 ≤ (p.high - θ) / 2 := by linarith [hθ.2]
  have hsp : (p.high - θ) / 2 ≤ π := by linarith [p.corners.2.1, p.corners.2.2, hθ.1]
  exact abs_of_nonneg (mul_nonneg (by linarith [p.rpos]) (sin_nonneg_of_nonneg_of_le_pi hs0 hsp))

lemma switchArc_dist_R' (p : Plan) (θ : ℝ) : dist p.O (switchArcPt p.O p.R θ) = p.R := by
  rw [dist_comm, dist_eq_norm, switchArcPt_sub_O_eq, norm_smul, Real.norm_eq_abs, norm_eVec,
    mul_one, abs_of_pos p.rpos]

lemma W_dist_R (p : Plan) : dist p.O p.W = p.R := by
  rw [show p.W = switchArcPt p.O p.R p.high from (congrArg Prod.fst (turn_high_eq_exitSite p)).symm]
  exact switchArc_dist_R' p p.high

lemma bot_dist_R (p : Plan) : dist p.O p.bot = p.R := by
  rw [show p.bot = switchArcPt p.O p.R p.low from (congrArg Prod.fst (turn_low_eq_botSite p)).symm]
  exact switchArc_dist_R' p p.low

lemma T_dist_R' (p : Plan) : dist p.O p.T = p.R := by
  rw [show p.T = switchArcPt p.O p.R p.tip from p.tip_eq.symm]
  exact switchArc_dist_R' p p.tip

lemma plan_H_G_bounds (p : Plan) :
    (-3991 / 10000 : ℝ) ≤ p.H ∧ p.H ≤ (-3988 / 10000 : ℝ) ∧
    (-2841 / 10000 : ℝ) ≤ p.G ∧ p.G ≤ (-2838 / 10000 : ℝ) := by
  have hH := (DT.Radial21.goodH p).2.2
  have hG := (DT.Radial21.goodG p).2.2
  norm_num [Iv.mem, SR, S, DT.Radial21.intervalH, DT.Radial21.intervalG,
    DT.Lean20A.h0MidZ, DT.Lean20A.rHZ, DT.Anchored19.GGZ, DT.Lean20A.rGZ] at hH hG
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma plan_B_bounds (p : Plan) : (7122 / 10000 : ℝ) ≤ p.B ∧ p.B ≤ (7123 / 10000 : ℝ) := by
  have hB := DT.Lean23M.b_tight_mem p
  norm_num [Iv.mem, SR, S, DT.Lean23M.intervalB, DT.Anchored19.BBZ, DT.Lean20A.rBZ] at hB
  exact ⟨by linarith, by linarith⟩

lemma plan_high_bounds (p : Plan) : (369 / 1000 : ℝ) ≤ p.high ∧ p.high ≤ (371 / 1000 : ℝ) := by
  have hHG := plan_H_G_bounds p
  have hB := plan_B_bounds p
  have hhigh : p.high = -2 * p.H - p.G - p.B := by
    unfold Plan.high Plan.α Plan.H hOf; ring
  rw [hhigh]; constructor <;> linarith

lemma plan_low_bounds (p : Plan) : (-100 / 100 : ℝ) ≤ p.low ∧ p.low ≤ (-99 / 100 : ℝ) := by
  have hHG := plan_H_G_bounds p
  have hB := plan_B_bounds p
  unfold Plan.low; constructor <;> linarith

lemma plan_tip_bounds (p : Plan) : (428 / 1000 : ℝ) ≤ p.tip ∧ p.tip ≤ (429 / 1000 : ℝ) := by
  have hHG := plan_H_G_bounds p
  have hB := plan_B_bounds p
  unfold Plan.tip; constructor <;> linarith

lemma plan_R_bounds (p : Plan) : (591 / 1000 : ℝ) ≤ p.R ∧ p.R ≤ (592 / 1000 : ℝ) := by
  have h := DT.Lean23M.R_mem p
  norm_num [Iv.mem, SR, S, DT.Lean23M.RIv] at h
  exact ⟨by linarith, by linarith⟩

lemma plan_m_bounds (p : Plan) : (758 / 1000000 : ℝ) ≤ p.m ∧ p.m ≤ (759 / 1000000 : ℝ) := by
  have h := DT.Lean24H.m_mem p
  have hSR : SR = (100000000000000000000 : ℝ) := by norm_num [SR, S]
  have h1 : (758 / 1000000 : ℝ) ≤ (DT.Lean24H.mIv.lo : ℝ) / SR := by
    change (758 / 1000000 : ℝ) ≤
      ((DT.Anchored19.fdiv (DT.Lean20C.scaleIv.lo * DT.Lean24H.dTptHIv.lo) : ℤ) : ℝ) / SR
    have hZ : (758 * 10 ^ 14 : ℤ) ≤
        DT.Anchored19.fdiv (DT.Lean20C.scaleIv.lo * DT.Lean24H.dTptHIv.lo) := by decide
    have hR : ((758 * 10 ^ 14 : ℤ) : ℝ) / SR ≤
        ((DT.Anchored19.fdiv (DT.Lean20C.scaleIv.lo * DT.Lean24H.dTptHIv.lo) : ℤ) : ℝ) / SR :=
      div_le_div_of_nonneg_right (by exact_mod_cast hZ) SR_pos.le
    rw [hSR] at hR ⊢; linarith [hR]
  have h2 : (DT.Lean24H.mIv.hi : ℝ) / SR ≤ (759 / 1000000 : ℝ) := by
    change ((DT.Anchored19.cdiv (DT.Lean20C.scaleIv.hi * DT.Lean24H.dTptHIv.hi) : ℤ) : ℝ) / SR ≤
      (759 / 1000000 : ℝ)
    have hZ : DT.Anchored19.cdiv (DT.Lean20C.scaleIv.hi * DT.Lean24H.dTptHIv.hi) ≤
        (759 * 10 ^ 14 : ℤ) := by decide
    have hR : ((DT.Anchored19.cdiv (DT.Lean20C.scaleIv.hi * DT.Lean24H.dTptHIv.hi) : ℤ) : ℝ) / SR ≤
        ((759 * 10 ^ 14 : ℤ) : ℝ) / SR :=
      div_le_div_of_nonneg_right (by exact_mod_cast hZ) SR_pos.le
    rw [hSR] at hR ⊢; linarith [hR]
  exact ⟨h1.trans h.1, h.2.trans h2⟩

/-! ## 3. `p.rep 1 '' p.upper p.H` 相对于 `p.W` 的统一正锥包围 -/

private lemma inner_conjY (u w : P) : ⟪conjY u, w⟫ = ⟪u, conjY w⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, conjY_apply_zero, conjY_apply_one,
    RCLike.inner_apply, conj_trivial]; ring

private lemma conjY_eVec_sub_pi_div_two (α : ℝ) :
    conjY (eVec (α - π / 2)) = eVec (π / 2 - α) := by
  ext i; fin_cases i
  · change conjY (eVec (α - π / 2)) 0 = eVec (π / 2 - α) 0
    rw [conjY_apply_zero, eVec_zero, eVec_zero, cos_sub, cos_sub, cos_pi_div_two, sin_pi_div_two]
    ring
  · change conjY (eVec (α - π / 2)) 1 = eVec (π / 2 - α) 1
    rw [conjY_apply_one, eVec_one, eVec_one, sin_sub, sin_sub, cos_pi_div_two, sin_pi_div_two]
    ring

lemma pt1_sub_W (p : Plan) (z : P) :
    p.pt 1 z - p.W = p.k • conjY (z - p.s.rail 1 p.H) := by
  have hW : p.pt 1 (p.s.rail 1 p.H) = p.W := (DT.Lean20D.ideal_glue_and_width_eq p.ideal).2.1
  rw [← hW]
  unfold Plan.pt simIter simStep
  simp only [Function.iterate_one]
  ext i; fin_cases i
  · simp [conjY_apply_zero, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · simp [conjY_apply_one, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- 对任意 `g ∈ (p.H, p.G]`，向量 `q - p.W` 落在由 `v₁ = eVec (π/2 - 0.361)` 与 `v₂ = eVec (π/2 - 0.248)`
    张成的严格正锥内：`q - p.W = c₁ • v₁ + c₂ • v₂`（`c₁, c₂ > 0`），且 `‖q - p.W‖ ≤ p.m`。 -/
theorem rep1_upper_cone (p : Plan) {g : ℝ} (hg : g ∈ Ioc p.H p.G) :
    let v₁ := eVec (π / 2 - 361 / 1000)
    let v₂ := eVec (π / 2 - 248 / 1000)
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      p.pt 1 (p.s.rail 1 g) - p.W = c₁ • v₁ + c₂ • v₂ ∧
      ‖p.pt 1 (p.s.rail 1 g) - p.W‖ ≤ p.m := by
  intro v₁ v₂
  have hsub : Icc p.H p.G ⊆ Icc p.s.lo p.s.hi := DT.Lean23I.short_subset_strip p
  have hangle := (DT.Lean23I.plan_upper_angle_and_curvature_first p).1
  have hHleG : p.H ≤ p.G := hg.1.le.trans hg.2
  have hd_pos : ∀ (w : P),
      (∀ θ ∈ Icc (249 / 1000 : ℝ) (360 / 1000), 0 < ⟪eVec (π / 2 - θ), w⟫) →
      0 < ⟪p.pt 1 (p.s.rail 1 g) - p.W, w⟫ := by
    intro w hw
    let f : ℝ → ℝ := fun t => ⟪p.pt 1 (p.s.rail 1 t) - p.W, w⟫
    have hderiv : ∀ t ∈ Icc p.H p.G,
        HasDerivAt f (p.k * p.s.speed 1 t * ⟪eVec (π / 2 - p.s.normalAngle 1 t), w⟫) t := by
      intro t ht
      have hrail := p.s.hasDerivAt_rail (σ := 1) (by norm_num) (hsub ht)
      have hfeq : f = fun s => p.k * ⟪p.s.rail 1 s - p.s.rail 1 p.H, conjY w⟫ := by
        ext s; simp only [f, pt1_sub_W, real_inner_smul_left, inner_conjY]
      rw [hfeq]
      have hi := ((hrail.sub_const (p.s.rail 1 p.H)).inner ℝ (hasDerivAt_const t (conjY w))).const_mul p.k
      convert hi using 1
      have htan : p.s.tangent 1 t = eVec (p.s.normalAngle 1 t - π / 2) := by
        unfold StripData.tangent railTangent StripData.normalAngle StripData.angle
        ext i; fin_cases i
        · change (-(1 : ℝ)) * (rot90 (eVec (t + 1 * Real.arcsin (p.s.x t))) 0) =
              eVec (t + 1 * Real.arcsin (p.s.x t) - π / 2) 0
          rw [eVec_zero, show rot90 (eVec (t + 1 * Real.arcsin (p.s.x t))) 0 =
                -(eVec (t + 1 * Real.arcsin (p.s.x t)) 1) by simp [rot90],
              eVec_one, cos_sub, cos_pi_div_two, sin_pi_div_two]; ring
        · change (-(1 : ℝ)) * (rot90 (eVec (t + 1 * Real.arcsin (p.s.x t))) 1) =
              eVec (t + 1 * Real.arcsin (p.s.x t) - π / 2) 1
          rw [eVec_one, show rot90 (eVec (t + 1 * Real.arcsin (p.s.x t))) 1 =
                eVec (t + 1 * Real.arcsin (p.s.x t)) 0 by simp [rot90],
              eVec_zero, sin_sub, cos_pi_div_two, sin_pi_div_two]; ring
      rw [inner_zero_right, zero_add, real_inner_smul_left, htan, ← inner_conjY,
        conjY_eVec_sub_pi_div_two]
      ring
    have hmono : StrictMonoOn f (Icc p.H p.G) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc p.H p.G)
      · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht' : t ∈ Icc p.H p.G := Ioo_subset_Icc_self ht
        rw [(hderiv t ht').deriv]
        have hk : 0 < p.k := p.ideal.k.1
        have hsp : 0 < p.s.speed 1 t := p.s.speed_pos (by norm_num) (hsub ht')
        have ha := hangle t (DT.Lean23I.short_subset_first p ht')
        exact mul_pos (mul_pos hk hsp) (hw _ ha)
    have hfg := hmono ⟨le_rfl, hHleG⟩ ⟨hg.1.le, hg.2⟩ hg.1
    have hfH : f p.H = 0 := by
      have hW : p.pt 1 (p.s.rail 1 p.H) = p.W := (DT.Lean20D.ideal_glue_and_width_eq p.ideal).2.1
      change ⟪p.pt 1 (p.s.rail 1 p.H) - p.W, w⟫ = 0
      rw [hW, sub_self, inner_zero_left]
    linarith
  have hd1 : 0 < det2 v₁ (p.pt 1 (p.s.rail 1 g) - p.W) := by
    have := hd_pos (rot90 v₁) (fun θ hθ => by
      have heq : ⟪eVec (π / 2 - θ), rot90 v₁⟫ = det2 v₁ (eVec (π / 2 - θ)) := by
        simp [PiLp.inner_apply, Fin.sum_univ_two, rot90, det2, RCLike.inner_apply, conj_trivial]
        ring
      rw [heq, det2_eVec]
      exact sin_pos_of_pos_of_lt_pi (by linarith [hθ.2])
        (by linarith [hθ.1, Real.pi_gt_three]))
    have heq : ⟪p.pt 1 (p.s.rail 1 g) - p.W, rot90 v₁⟫ =
        det2 v₁ (p.pt 1 (p.s.rail 1 g) - p.W) := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, rot90, det2, RCLike.inner_apply, conj_trivial]
      ring
    linarith
  have hd2 : 0 < det2 (p.pt 1 (p.s.rail 1 g) - p.W) v₂ := by
    have := hd_pos (-(rot90 v₂)) (fun θ hθ => by
      have heq : ⟪eVec (π / 2 - θ), -(rot90 v₂)⟫ = det2 (eVec (π / 2 - θ)) v₂ := by
        simp [PiLp.inner_apply, Fin.sum_univ_two, rot90, det2, RCLike.inner_apply, conj_trivial]
        ring
      rw [heq, det2_eVec]
      exact sin_pos_of_pos_of_lt_pi (by linarith [hθ.1])
        (by linarith [hθ.2, Real.pi_gt_three]))
    have heq : ⟪p.pt 1 (p.s.rail 1 g) - p.W, -(rot90 v₂)⟫ =
        det2 (p.pt 1 (p.s.rail 1 g) - p.W) v₂ := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, rot90, det2, RCLike.inner_apply, conj_trivial]
      ring
    linarith
  have hdet12 : 0 < det2 v₁ v₂ := by
    rw [det2_eVec]
    exact sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  refine ⟨det2 (p.pt 1 (p.s.rail 1 g) - p.W) v₂ / det2 v₁ v₂,
          det2 v₁ (p.pt 1 (p.s.rail 1 g) - p.W) / det2 v₁ v₂,
          div_pos hd2 hdet12, div_pos hd1 hdet12, ?_, ?_⟩
  · have cramer : ∀ (d : P),
        d = (det2 d v₂ / det2 v₁ v₂) • v₁ + (det2 v₁ d / det2 v₁ v₂) • v₂ := by
      intro d
      have hne : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0 := by simpa [det2] using hdet12.ne'
      have hne' : v₂ 1 * v₁ 0 - v₂ 0 * v₁ 1 ≠ 0 := by
        intro h; apply hne; linarith
      ext i; fin_cases i
      · change d 0 = (d 0 * v₂ 1 - d 1 * v₂ 0) / (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) * v₁ 0 +
            (v₁ 0 * d 1 - v₁ 1 * d 0) / (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) * v₂ 0
        field_simp [hne, hne']; ring
      · change d 1 = (d 0 * v₂ 1 - d 1 * v₂ 0) / (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) * v₁ 1 +
            (v₁ 0 * d 1 - v₁ 1 * d 0) / (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) * v₂ 1
        field_simp [hne, hne']; ring
    exact cramer _
  · have htimes : Icc p.H p.G ⊆ times p.X :=
      (DT.Lean23I.short_subset_first p).trans (DT.Lean23I.first_subset_times p)
    have hx_mono := DT.Lean23I.plan_upper_x_strictMono_times p
    have hy_anti := DT.Lean23I.plan_upper_y_strictAnti_times p
    have hH_t := htimes ⟨le_rfl, hHleG⟩
    have hg_t := htimes ⟨hg.1.le, hg.2⟩
    have hG_t := htimes ⟨hHleG, le_rfl⟩
    have hx_lo : p.s.rail 1 p.H 0 ≤ p.s.rail 1 g 0 := hx_mono.monotoneOn hH_t hg_t hg.1.le
    have hx_hi : p.s.rail 1 g 0 ≤ p.T 0 := hx_mono.monotoneOn hg_t hG_t hg.2
    have hy_lo : p.T 1 ≤ p.s.rail 1 g 1 := hy_anti.antitoneOn hg_t hG_t hg.2
    have hy_hi : p.s.rail 1 g 1 ≤ p.s.rail 1 p.H 1 := hy_anti.antitoneOn hH_t hg_t hg.1.le
    have hnorm_le : ‖p.s.rail 1 g - p.s.rail 1 p.H‖ ≤ dist p.T (p.s.rail 1 p.H) := by
      have hsq : ‖p.s.rail 1 g - p.s.rail 1 p.H‖ ^ 2 ≤ dist p.T (p.s.rail 1 p.H) ^ 2 := by
        rw [dist_eq_norm, norm2_sq, norm2_sq]
        simp only [PiLp.sub_apply]
        nlinarith
      nlinarith [norm_nonneg (p.s.rail 1 g - p.s.rail 1 p.H),
                 dist_nonneg (x := p.T) (y := p.s.rail 1 p.H)]
    rw [pt1_sub_W p _, norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < p.k from p.ideal.k.1)]
    have hconj_n : ‖conjY (p.s.rail 1 g - p.s.rail 1 p.H)‖ = ‖p.s.rail 1 g - p.s.rail 1 p.H‖ := by
      have hsq : ‖conjY (p.s.rail 1 g - p.s.rail 1 p.H)‖ ^ 2 = ‖p.s.rail 1 g - p.s.rail 1 p.H‖ ^ 2 := by
        rw [norm2_sq, norm2_sq, conjY_apply_zero, conjY_apply_one]; ring
      nlinarith [norm_nonneg (conjY (p.s.rail 1 g - p.s.rail 1 p.H)),
                 norm_nonneg (p.s.rail 1 g - p.s.rail 1 p.H)]
    rw [hconj_n]
    have hm_eq : p.m = p.k * dist p.T (p.s.rail 1 p.H) :=
      (DT.Lean20D.ideal_glue_and_width_eq p.ideal).2.2.2
    rw [hm_eq]
    exact mul_le_mul_of_nonneg_left hnorm_le p.ideal.k.1.le

/-- 正锥推论：对任意 `g ∈ (p.H, p.G]`，向量 `d = p.pt 1 (p.s.rail 1 g) - p.W` 满足全部所需线性界。 -/
lemma rep1_upper_cone_bounds (p : Plan) {g : ℝ} (hg : g ∈ Ioc p.H p.G) :
    0 < ‖p.pt 1 (p.s.rail 1 g) - p.W‖ ∧ ‖p.pt 1 (p.s.rail 1 g) - p.W‖ ≤ 759 / 1000000 ∧
    0.94 * ‖p.pt 1 (p.s.rail 1 g) - p.W‖ ≤ det2 (eVec (-0.054)) (p.pt 1 (p.s.rail 1 g) - p.W) ∧
    (0 < ⟪p.W - p.O, p.pt 1 (p.s.rail 1 g) - p.W⟫ ∧
     ⟪p.W - p.O, p.pt 1 (p.s.rail 1 g) - p.W⟫ ≤ 0.68 * p.R * ‖p.pt 1 (p.s.rail 1 g) - p.W‖) ∧
    (∀ θ ∈ Icc (p.high - 0.045) p.high,
      0.55 * ‖p.pt 1 (p.s.rail 1 g) - p.W‖ ≤
        det2 (eVec (p.high - (p.high - θ) / 2 - π / 2)) (p.pt 1 (p.s.rail 1 g) - p.W) ∧
      det2 (eVec (p.high - (p.high - θ) / 2 - π / 2)) (p.pt 1 (p.s.rail 1 g) - p.W) ≤
        0.68 * ‖p.pt 1 (p.s.rail 1 g) - p.W‖ ∧
      0.73 * ‖p.pt 1 (p.s.rail 1 g) - p.W‖ ≤
        ⟪eVec (p.high - (p.high - θ) / 2 + π / 2), p.pt 1 (p.s.rail 1 g) - p.W⟫) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hdeq, hdm⟩ := rep1_upper_cone p hg
  set v₁ := eVec (π / 2 - 361 / 1000)
  set v₂ := eVec (π / 2 - 248 / 1000)
  have hcos12 : (99 / 100 : ℝ) ≤ ⟪v₁, v₂⟫ := by
    rw [inner_eVec]
    have hc : 1 - ((π / 2 - 248 / 1000) - (π / 2 - 361 / 1000)) ^ 2 / 2 ≤
        cos ((π / 2 - 248 / 1000) - (π / 2 - 361 / 1000)) := Real.one_sub_sq_div_two_le_cos
    nlinarith
  have hd_sq_lo : (99 / 100 : ℝ) * (c₁ + c₂) ^ 2 ≤ ‖p.pt 1 (p.s.rail 1 g) - p.W‖ ^ 2 := by
    have : ‖p.pt 1 (p.s.rail 1 g) - p.W‖ ^ 2 = c₁ ^ 2 + 2 * c₁ * c₂ * ⟪v₁, v₂⟫ + c₂ ^ 2 := by
      rw [hdeq, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        norm_eVec, norm_eVec, mul_one, mul_one, sq_abs, sq_abs,
        real_inner_smul_left, real_inner_smul_right]
      ring
    nlinarith [mul_pos hc₁ hc₂]
  have hd_lo : (99 / 100 : ℝ) * (c₁ + c₂) ≤ ‖p.pt 1 (p.s.rail 1 g) - p.W‖ := by
    nlinarith [norm_nonneg (p.pt 1 (p.s.rail 1 g) - p.W)]
  have hd_hi : ‖p.pt 1 (p.s.rail 1 g) - p.W‖ ≤ c₁ + c₂ := by
    have : ‖p.pt 1 (p.s.rail 1 g) - p.W‖ ≤ ‖c₁ • v₁‖ + ‖c₂ • v₂‖ := by
      rw [hdeq]; exact norm_add_le _ _
    rwa [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hc₁, abs_of_pos hc₂,
      norm_eVec, norm_eVec, mul_one, mul_one] at this
  have hd_pos : 0 < ‖p.pt 1 (p.s.rail 1 g) - p.W‖ := by linarith
  have hsum_hi : c₁ + c₂ ≤ (1011 / 1000 : ℝ) * ‖p.pt 1 (p.s.rail 1 g) - p.W‖ := by nlinarith
  have hhigh := plan_high_bounds p
  have hm := plan_m_bounds p
  have h_eV : 0.94 * ‖p.pt 1 (p.s.rail 1 g) - p.W‖ ≤
      det2 (eVec (-0.054)) (p.pt 1 (p.s.rail 1 g) - p.W) := by
    have h1 : 0.94 ≤ det2 (eVec (-0.054)) v₁ := by
      rw [det2_eVec, show (π / 2 - 361 / 1000) - (-0.054) = π / 2 - 0.307 by ring,
        sin_pi_div_two_sub]
      have hc : 1 - (0.307 : ℝ) ^ 2 / 2 ≤ cos 0.307 := Real.one_sub_sq_div_two_le_cos
      linarith
    have h2 : 0.94 ≤ det2 (eVec (-0.054)) v₂ := by
      rw [det2_eVec, show (π / 2 - 248 / 1000) - (-0.054) = π / 2 - 0.194 by ring,
        sin_pi_div_two_sub]
      have hc : 1 - (0.194 : ℝ) ^ 2 / 2 ≤ cos 0.194 := Real.one_sub_sq_div_two_le_cos
      linarith
    have hlin : det2 (eVec (-0.054)) (p.pt 1 (p.s.rail 1 g) - p.W) =
        c₁ * det2 (eVec (-0.054)) v₁ + c₂ * det2 (eVec (-0.054)) v₂ := by
      rw [hdeq, det2_add_right, det2_smul_right, det2_smul_right]
    rw [hlin]; nlinarith
  have hWO_inner : 0 < ⟪p.W - p.O, p.pt 1 (p.s.rail 1 g) - p.W⟫ ∧
      ⟪p.W - p.O, p.pt 1 (p.s.rail 1 g) - p.W⟫ ≤ 0.68 * p.R * ‖p.pt 1 (p.s.rail 1 g) - p.W‖ := by
    have hlin : ⟪p.W - p.O, p.pt 1 (p.s.rail 1 g) - p.W⟫ =
        p.R * (c₁ * sin (361 / 1000 + p.high) + c₂ * sin (248 / 1000 + p.high)) := by
      rw [W_sub_O_eq, real_inner_smul_left, hdeq, inner_add_right,
        real_inner_smul_right, real_inner_smul_right, inner_eVec, inner_eVec]
      rw [show (π / 2 - 361 / 1000) - p.high = π / 2 - (361 / 1000 + p.high) by ring,
          show (π / 2 - 248 / 1000) - p.high = π / 2 - (248 / 1000 + p.high) by ring,
          cos_pi_div_two_sub, cos_pi_div_two_sub]
    obtain ⟨hs1_lo, hs1_hi⟩ :=
      sin_bounds_0594_0732 (x := 361 / 1000 + p.high) (by linarith [hhigh.1]) (by linarith [hhigh.2])
    obtain ⟨hs2_lo, hs2_hi⟩ :=
      sin_bounds_0594_0732 (x := 248 / 1000 + p.high) (by linarith [hhigh.1]) (by linarith [hhigh.2])
    rw [hlin]
    constructor
    · exact mul_pos p.rpos (add_pos (mul_pos hc₁ (by linarith)) (mul_pos hc₂ (by linarith)))
    · have hcomb : c₁ * sin (361 / 1000 + p.high) + c₂ * sin (248 / 1000 + p.high) ≤
          0.672 * (c₁ + c₂) := by nlinarith
      have hprod : 0.672 * (c₁ + c₂) ≤ 0.68 * ‖p.pt 1 (p.s.rail 1 g) - p.W‖ := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left (hcomb.trans hprod) p.rpos.le
      linarith
  have hθ_bnds : ∀ θ ∈ Icc (p.high - 0.045) p.high,
      0.55 * ‖p.pt 1 (p.s.rail 1 g) - p.W‖ ≤
        det2 (eVec (p.high - (p.high - θ) / 2 - π / 2)) (p.pt 1 (p.s.rail 1 g) - p.W) ∧
      det2 (eVec (p.high - (p.high - θ) / 2 - π / 2)) (p.pt 1 (p.s.rail 1 g) - p.W) ≤
        0.68 * ‖p.pt 1 (p.s.rail 1 g) - p.W‖ ∧
      0.73 * ‖p.pt 1 (p.s.rail 1 g) - p.W‖ ≤
        ⟪eVec (p.high - (p.high - θ) / 2 + π / 2), p.pt 1 (p.s.rail 1 g) - p.W⟫ := by
    intro θ hθ
    set α := p.high - (p.high - θ) / 2
    have hα_lo : (346 / 1000 : ℝ) ≤ α := by
      have : p.high - 0.0225 ≤ α := by simp only [α]; linarith [hθ.1]
      linarith [hhigh.1]
    have hα_hi : α ≤ (371 / 1000 : ℝ) := by
      have : α ≤ p.high := by simp only [α]; linarith [hθ.2]
      linarith [hhigh.2]
    have hsin_eq : ∀ φ : ℝ, det2 (eVec (α - π / 2)) (eVec (π / 2 - φ)) = sin (φ + α) := by
      intro φ; rw [det2_eVec, show (π / 2 - φ) - (α - π / 2) = π - (φ + α) by ring, sin_pi_sub]
    have hcos_eq : ∀ φ : ℝ, ⟪eVec (α + π / 2), eVec (π / 2 - φ)⟫ = cos (φ + α) := by
      intro φ; rw [inner_eVec, show (π / 2 - φ) - (α + π / 2) = -(φ + α) by ring, cos_neg]
    obtain ⟨hst1_lo, hst1_hi⟩ :=
      sin_bounds_0594_0732 (x := 361 / 1000 + α) (by linarith) (by linarith)
    obtain ⟨hst2_lo, hst2_hi⟩ :=
      sin_bounds_0594_0732 (x := 248 / 1000 + α) (by linarith) (by linarith)
    have hct1_lo := cos_bounds_0594_0732 (x := 361 / 1000 + α) (by linarith) (by linarith)
    have hct2_lo := cos_bounds_0594_0732 (x := 248 / 1000 + α) (by linarith) (by linarith)
    have hdet_lin : det2 (eVec (α - π / 2)) (p.pt 1 (p.s.rail 1 g) - p.W) =
        c₁ * sin (361 / 1000 + α) + c₂ * sin (248 / 1000 + α) := by
      rw [hdeq, det2_add_right, det2_smul_right, det2_smul_right, hsin_eq, hsin_eq]
    have hdot_lin : ⟪eVec (α + π / 2), p.pt 1 (p.s.rail 1 g) - p.W⟫ =
        c₁ * cos (361 / 1000 + α) + c₂ * cos (248 / 1000 + α) := by
      rw [hdeq, inner_add_right, real_inner_smul_right, real_inner_smul_right, hcos_eq, hcos_eq]
    refine ⟨?_, ?_, ?_⟩
    · rw [hdet_lin]; nlinarith
    · rw [hdet_lin]; nlinarith
    · rw [hdot_lin]; nlinarith
  exact ⟨hd_pos, hdm.trans hm.2, h_eV, hWO_inner, hθ_bnds⟩

/-- `p.rep 1 '' p.upper p.H` 上除端点 `W` 外均严格位于圆 `(p.O, p.R)` 之外。 -/
lemma rep1_upper_strict_outside (p : Plan) {g : ℝ} (hg : g ∈ Ioc p.H p.G) :
    p.R < dist p.O (p.pt 1 (p.s.rail 1 g)) := by
  set d := p.pt 1 (p.s.rail 1 g) - p.W
  obtain ⟨hd_pos, _, _, ⟨hWO_pos, _⟩, _⟩ := rep1_upper_cone_bounds p hg
  have hsq : dist p.O (p.pt 1 (p.s.rail 1 g)) ^ 2 - p.R ^ 2 =
      2 * ⟪p.W - p.O, d⟫ + ‖d‖ ^ 2 := by
    have heq : p.pt 1 (p.s.rail 1 g) - p.O = (p.W - p.O) + d := by simp [d]
    have hWsq : ‖p.W - p.O‖ ^ 2 = p.R ^ 2 := by
      have := congrArg (· ^ 2) (W_dist_R p); rwa [dist_comm, dist_eq_norm] at this
    rw [dist_comm, dist_eq_norm, heq, norm_add_sq_real, hWsq]; ring
  nlinarith [p.rpos, dist_nonneg (x := p.O) (y := p.pt 1 (p.s.rail 1 g))]

/-! ## 4. 分区 A：共角点 `W` 近端任意尺度闭合（`s ∈ (0, 0.0004]`, `g ∈ (p.H, p.G]`） -/

/-- **核心近端定理**：对任意 `p : Plan`、`θ ∈ [p.high - 0.0004, p.high)` 与全部 `g ∈ (p.H, p.G]`
    （无尺度比限制，弧长宽度 `0.0004 * p.R > 0.000236`），由 `p.W` 与 `p.rw0` 导出 `Four p.pool`。 -/
theorem turn_rep1_upper_near_W_four (p : Plan) {θ g : ℝ}
    (hθ : θ ∈ Ico (p.high - 0.0004) p.high) (hg : g ∈ Ioc p.H p.G) :
    Four p.pool (switchArcPt p.O p.R θ) (p.pt 1 (p.s.rail 1 g)) := by
  have hhigh := plan_high_bounds p
  have hR := plan_R_bounds p
  have hm := plan_m_bounds p
  set s := p.high - θ
  have hs_pos : 0 < s := by linarith [hθ.2]
  have hs_hi : s ≤ 0.0004 := by linarith [hθ.1]
  set a := 2 * p.R * sin (s / 2)
  set U := eVec (p.high - s / 2 - π / 2)
  set d := p.pt 1 (p.s.rail 1 g) - p.W
  obtain ⟨hd_pos, _, h_eV, _, hθ_bnds⟩ := rep1_upper_cone_bounds p hg
  obtain ⟨hUV_lo, hUV_hi, _⟩ := hθ_bnds θ ⟨by linarith [hθ.1], hθ.2.le⟩
  set b := ‖d‖
  set V := b⁻¹ • d
  have ha_pos : 0 < a := mul_pos (by linarith [p.rpos])
    (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_gt_three]))
  have ha_le : a ≤ 0.381308 * p.m := by
    have hsin_le : sin (s / 2) ≤ s / 2 := Real.sin_le (by linarith)
    nlinarith [hR.2, hm.1]
  have hUe : 0.88 ≤ det2 U (eVec (-0.054)) := by
    rw [det2_eVec, show -0.054 - (p.high - s / 2 - π / 2) = π / 2 - (p.high - s / 2 + 0.054) by ring,
      sin_pi_div_two_sub]
    have hc : 1 - (p.high - s / 2 + 0.054) ^ 2 / 2 ≤ cos (p.high - s / 2 + 0.054) :=
      Real.one_sub_sq_div_two_le_cos
    have harg_hi : p.high - s / 2 + 0.054 ≤ 0.426 := by linarith [hhigh.2]
    have harg_lo : 0 ≤ p.high - s / 2 + 0.054 := by linarith [hhigh.1]
    nlinarith
  have hV_eq : p.pt 1 (p.s.rail 1 g) = p.W + b • V := by
    simp [V, smul_smul, mul_inv_cancel₀ hd_pos.ne', d]
  have hU_eq : switchArcPt p.O p.R θ = p.W + a • U := by
    rw [← switchArcPt_sub_W p θ]; abel
  rw [hU_eq, hV_eq]
  apply wide_W_expand (exitSite_mem_pool p) (fun i => by
    rw [← rw0_guard_eq p i]; exact rw0_guard_mem_pool p i)
    ha_pos hd_pos ((min_le_left a b).trans ha_le) (norm_eVec (-0.054))
  · rw [det2_smul_right]
    exact mul_pos (inv_pos.mpr hd_pos) (lt_of_lt_of_le (by positivity) hUV_lo)
  · rw [det2_smul_right]
    have hmul : b⁻¹ * det2 U d ≤ b⁻¹ * (0.68 * b) :=
      mul_le_mul_of_nonneg_left hUV_hi (inv_pos.mpr hd_pos).le
    have hcancel : b⁻¹ * (0.68 * b) = 0.68 := by field_simp [hd_pos.ne']
    linarith
  · exact hUe
  · rw [det2_smul_right]
    have hmul : b⁻¹ * (0.94 * b) ≤ b⁻¹ * det2 (eVec (-0.054)) d :=
      mul_le_mul_of_nonneg_left h_eV (inv_pos.mpr hd_pos).le
    have hcancel : b⁻¹ * (0.94 * b) = 0.94 := by field_simp [hd_pos.ne']
    linarith
  · rw [norm_eVec]; norm_num
  · have hVn : ‖V‖ = 1 := by
      simp [V, norm_smul, b, inv_mul_cancel₀ hd_pos.ne']
    rw [hVn]; norm_num

theorem turn_rep1_upper_near_W (p : Plan) {θ g : ℝ}
    (hθ : θ ∈ Ico (p.high - 0.0004) p.high) (hg : g ∈ Ioc p.H p.G) :
    Agrees p.built p.pool
      (switchArcPt p.O p.R θ, switchArcLabel (p.v p.G) p.R p.G p.B θ)
      (p.rep 1 (p.s.rail 1 g, p.u g)) :=
  agrees_of_four (turn_rep1_upper_near_W_four p hθ hg)

/-! ## 5. 分区 B1 / B2：`s ∈ [0.0004, 0.045]`（`Lean23Q.turn_no_support_of_witness_ratio`） -/

private lemma extraZ0_eq : extraZ 0 = vec2 1.125559 0.475346 := rfl
private lemma extraZ4_eq : extraZ 4 = vec2 0.751379 0.321784 := rfl

private lemma inner_eVec_vec2 (α x y : ℝ) : ⟪eVec α, vec2 x y⟫ = cos α * x + sin α * y := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, eVec_zero, eVec_one]
  simp [vec2, RCLike.inner_apply, conj_trivial]; ring

private lemma norm_sq_vec2 (x y : ℝ) : ‖vec2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [norm2_sq]; simp [vec2]

private lemma witness_identities (p : Plan) (θ : ℝ) (i : Fin 6) :
    let q_a := (p.extra i).1
    let δ := 2 * p.R * sin ((p.high - θ) / 2)
    dist p.O q_a ^ 2 - p.R ^ 2 =
      2 * p.m * p.R * ⟪eVec p.high, extraZ i⟫ + p.m ^ 2 * ‖extraZ i‖ ^ 2 ∧
    dist p.O q_a ^ 2 - p.R ^ 2 -
      2 * ⟪switchArcPt p.O p.R θ - p.O, q_a - switchArcPt p.O p.R θ⟫ =
      p.m ^ 2 * ‖extraZ i‖ ^ 2 + δ ^ 2 +
        2 * p.m * δ * ⟪eVec (p.high - (p.high - θ) / 2 + π / 2), extraZ i⟫ := by
  intro q_a δ
  have hqa_W : q_a - p.W = p.m • extraZ i := by simp [q_a, Plan.extra]
  have hWsq : ‖p.W - p.O‖ ^ 2 = p.R ^ 2 := by
    have := congrArg (· ^ 2) (W_dist_R p); rwa [dist_comm, dist_eq_norm] at this
  have h1 : dist p.O q_a ^ 2 - p.R ^ 2 =
      2 * p.m * p.R * ⟪eVec p.high, extraZ i⟫ + p.m ^ 2 * ‖extraZ i‖ ^ 2 := by
    have hqO : q_a - p.O = (p.W - p.O) + p.m • extraZ i := by rw [← hqa_W]; abel
    rw [dist_comm, dist_eq_norm, hqO, norm_add_sq_real, hWsq, W_sub_O_eq,
      real_inner_smul_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    ring
  have hpsq : ‖switchArcPt p.O p.R θ - p.O‖ ^ 2 = p.R ^ 2 := by
    have := congrArg (· ^ 2) (switchArc_dist_R' p θ); rwa [dist_comm, dist_eq_norm] at this
  have hqp_sq : ‖q_a - switchArcPt p.O p.R θ‖ ^ 2 =
      p.m ^ 2 * ‖extraZ i‖ ^ 2 + δ ^ 2 +
        2 * p.m * δ * ⟪eVec (p.high - (p.high - θ) / 2 + π / 2), extraZ i⟫ := by
    have hqp : q_a - switchArcPt p.O p.R θ = (p.W - switchArcPt p.O p.R θ) + p.m • extraZ i := by
      rw [← hqa_W]; abel
    rw [hqp, norm_add_sq_real, W_sub_switchArcPt, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, norm_eVec, mul_one, mul_pow, mul_pow, sq_abs, sq_abs,
      real_inner_smul_left, real_inner_smul_right]
    ring
  have h2 : 2 * ⟪switchArcPt p.O p.R θ - p.O, q_a - switchArcPt p.O p.R θ⟫ =
      (dist p.O q_a ^ 2 - p.R ^ 2) - ‖q_a - switchArcPt p.O p.R θ‖ ^ 2 := by
    have hqO : q_a - p.O = (switchArcPt p.O p.R θ - p.O) + (q_a - switchArcPt p.O p.R θ) := by abel
    rw [dist_comm, dist_eq_norm, hqO, norm_add_sq_real, hpsq]; ring
  exact ⟨h1, by linarith⟩

/-- 纯实数代数辅助：`B1` 区域 `AM-GM` 二次不等式。 -/
private lemma b1_quad_ineq {δ : ℝ} (hδ_lo : 236 / 1000000 ≤ δ) (_hδ_hi : δ ≤ 592 / 1000000) :
    0.806 * (0.386 / 1000000 + δ ^ 2 + 0.000084 * δ) < 2 * (1 + 0.73) * δ * 0.000717 := by
  nlinarith

/-- 纯实数代数辅助：`B2` 区域线性界二次不等式。 -/
private lemma b2_quad_ineq {δ : ℝ} (hδ_lo : 590 / 1000000 ≤ δ) (_hδ_hi : δ ≤ 267 / 10000) :
    0.806 * (0.861 / 1000000 + δ ^ 2 + 0.000107 * δ) * (759 / 1000000) <
      δ ^ 2 * 0.001075 + 2 * 0.73 * δ * 0.001075 * (759 / 1000000) := by
  nlinarith

private lemma two_mul_le_sq_add_sq (x y : ℝ) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
  have h := sq_nonneg (x - y)
  rw [sub_sq] at h; linarith

/-- 公共 `witness ratio` 代数转换引理（供 `B1` 与 `B2` 复用，避免大上下文超时）。 -/
private lemma ratio_from_bounds {dO_q dO_a ip_q ip_a num_q num_a B_q B_a : ℝ}
    (hq_id : 2 * ip_q = dO_q - num_q) (ha_id : 2 * ip_a = dO_a - num_a)
    (hdO_q_hi : dO_q ≤ B_q) (hnum_q_lo : B_a ≤ num_q)
    (hdO_a_pos : 0 < dO_a) (hnum_a_nn : 0 ≤ num_a)
    (hcmp : B_q * num_a < B_a * dO_a) :
    ip_q * dO_a < dO_q * ip_a := by
  have h1 : dO_q * num_a ≤ B_q * num_a := mul_le_mul_of_nonneg_right hdO_q_hi hnum_a_nn
  have h2 : B_a * dO_a ≤ num_q * dO_a := mul_le_mul_of_nonneg_right hnum_q_lo hdO_a_pos.le
  have hlt : dO_q * num_a < num_q * dO_a := lt_of_le_of_lt h1 (lt_of_lt_of_le hcmp h2)
  have hsub : 2 * (dO_q * ip_a - ip_q * dO_a) = num_q * dO_a - dO_q * num_a := by
    linear_combination dO_q * ha_id - dO_a * hq_id
  linarith

set_option maxHeartbeats 2000000 in
/-- 分区 `B1`：`s ∈ [0.0004, 0.001]` 与 `g ∈ (p.H, p.G]` 无支撑（挡点 `p.extra 4` + AM-GM）。 -/
private lemma turn_rep1_upper_b1 (p : Plan) {θ g s : ℝ} {v : P}
    (hθ : θ ∈ Icc (p.high - 0.001) (p.high - 0.0004)) (hg : g ∈ Ioc p.H p.G)
    (hsupp : Support p.pool (switchArcPt p.O p.R θ) (p.pt 1 (p.s.rail 1 g)) s v) : False := by
  have hlow := plan_low_bounds p
  have hhigh := plan_high_bounds p
  have hR := plan_R_bounds p
  have hm := plan_m_bounds p
  have hθ_oo : θ ∈ Ioo p.low p.high := ⟨by linarith [hlow.2, hhigh.1, hθ.1], by linarith [hθ.2]⟩
  have hq_out := rep1_upper_strict_outside p hg
  set d := p.pt 1 (p.s.rail 1 g) - p.W
  set t := ‖d‖
  set δ := 2 * p.R * sin ((p.high - θ) / 2)
  have hδ_nn : 0 ≤ δ := mul_nonneg (by linarith [p.rpos])
    (sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.2]) (by linarith [hθ.1, Real.pi_gt_three]))
  have hδ_lo : 236 / 1000000 ≤ δ := by
    have h1 := sin_lb_on_interval (a := 0.0002) (x := (p.high - θ) / 2)
      (by norm_num) (by linarith [hθ.2]) (by linarith [hθ.1, Real.pi_gt_three])
    nlinarith [hR.1]
  have hδ_hi : δ ≤ 592 / 1000000 := by
    have h1 := Real.sin_le (show (0 : ℝ) ≤ (p.high - θ) / 2 by linarith [hθ.2])
    nlinarith [hR.2, hθ.1]
  obtain ⟨ht_pos, ht_hi, _, ⟨_, hWO_hi⟩, hθ_bnds⟩ := rep1_upper_cone_bounds p hg
  obtain ⟨_, _, hWd_lo⟩ := hθ_bnds θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hWsq : ‖p.W - p.O‖ ^ 2 = p.R ^ 2 := by
    have := congrArg (· ^ 2) (W_dist_R p); rwa [dist_comm, dist_eq_norm] at this
  have hpsq : ‖switchArcPt p.O p.R θ - p.O‖ ^ 2 = p.R ^ 2 := by
    have := congrArg (· ^ 2) (switchArc_dist_R' p θ); rwa [dist_comm, dist_eq_norm] at this
  have hdO_q_hi : dist p.O (p.pt 1 (p.s.rail 1 g)) ^ 2 - p.R ^ 2 ≤ t * (2 * 0.68 * p.R + t) := by
    have hqO : p.pt 1 (p.s.rail 1 g) - p.O = (p.W - p.O) + d := by simp [d]
    have heq : dist p.O (p.pt 1 (p.s.rail 1 g)) ^ 2 - p.R ^ 2 = 2 * ⟪p.W - p.O, d⟫ + t ^ 2 := by
      rw [dist_comm, dist_eq_norm, hqO, norm_add_sq_real, hWsq]; ring
    rw [heq]; nlinarith
  have hqp_sq_lo : δ ^ 2 + 2 * 0.73 * δ * t + t ^ 2 ≤
      ‖p.pt 1 (p.s.rail 1 g) - switchArcPt p.O p.R θ‖ ^ 2 := by
    have hqp : p.pt 1 (p.s.rail 1 g) - switchArcPt p.O p.R θ = (p.W - switchArcPt p.O p.R θ) + d := by
      simp [d]
    have hWn : ‖p.W - switchArcPt p.O p.R θ‖ = δ := by
      rw [norm_sub_rev]; exact norm_switchArcPt_sub_W p (Ioo_subset_Icc_self hθ_oo)
    rw [hqp, norm_add_sq_real, hWn, W_sub_switchArcPt, real_inner_smul_left]
    nlinarith
  have hq_id : 2 * ⟪switchArcPt p.O p.R θ - p.O, p.pt 1 (p.s.rail 1 g) - switchArcPt p.O p.R θ⟫ =
      (dist p.O (p.pt 1 (p.s.rail 1 g)) ^ 2 - p.R ^ 2) -
        ‖p.pt 1 (p.s.rail 1 g) - switchArcPt p.O p.R θ‖ ^ 2 := by
    have hqO : p.pt 1 (p.s.rail 1 g) - p.O =
        (switchArcPt p.O p.R θ - p.O) + (p.pt 1 (p.s.rail 1 g) - switchArcPt p.O p.R θ) := by abel
    rw [dist_comm, dist_eq_norm, hqO, norm_add_sq_real, hpsq]; ring
  set α := p.high - (p.high - θ) / 2
  obtain ⟨hcos_h_lo, _⟩ := cos_bounds_0346_0371 (x := p.high) (by linarith [hhigh.1]) (by linarith [hhigh.2])
  obtain ⟨hsin_h_lo, _⟩ := sin_bounds_0346_0371 (x := p.high) (by linarith [hhigh.1]) (by linarith [hhigh.2])
  obtain ⟨hcos_α_lo, hcos_α_hi⟩ := cos_bounds_0346_0371 (x := α) (by simp only [α]; linarith [hhigh.1, hθ.1]) (by simp only [α]; linarith [hhigh.2, hθ.2])
  obtain ⟨hsin_α_lo, hsin_α_hi⟩ := sin_bounds_0346_0371 (x := α) (by simp only [α]; linarith [hhigh.1, hθ.1]) (by simp only [α]; linarith [hhigh.2, hθ.2])
  have hcos_ap : cos (α + π / 2) = -sin α := by rw [cos_add, cos_pi_div_two, sin_pi_div_two]; ring
  have hsin_ap : sin (α + π / 2) = cos α := by rw [sin_add, cos_pi_div_two, sin_pi_div_two]; ring
  obtain ⟨hdO4, hnum4_eq⟩ := witness_identities p θ 4
  have hc4_uh : 0.80 ≤ ⟪eVec p.high, extraZ 4⟫ := by
    rw [extraZ4_eq, inner_eVec_vec2]; linarith
  have hc4_up : ⟪eVec (α + π / 2), extraZ 4⟫ ≤ 0.055 := by
    rw [extraZ4_eq, inner_eVec_vec2, hcos_ap, hsin_ap]; linarith
  have hc4_up_lo : -0.01 ≤ ⟪eVec (α + π / 2), extraZ 4⟫ := by
    rw [extraZ4_eq, inner_eVec_vec2, hcos_ap, hsin_ap]; linarith
  have hn4 : 0.66 ≤ ‖extraZ 4‖ ^ 2 ∧ ‖extraZ 4‖ ^ 2 ≤ 0.67 := by
    rw [extraZ4_eq, norm_sq_vec2]; norm_num
  set dO4 := dist p.O (p.extra 4).1 ^ 2 - p.R ^ 2
  set num4 := dO4 - 2 * ⟪switchArcPt p.O p.R θ - p.O, (p.extra 4).1 - switchArcPt p.O p.R θ⟫
  have hdO4_lo : 0.000717 ≤ dO4 := by
    have hmR : (758 / 1000000 : ℝ) * (591 / 1000) ≤ p.m * p.R :=
      mul_le_mul hm.1 hR.1 (by norm_num) (by linarith [hm.1])
    have hm2 : (758 / 1000000 : ℝ) ^ 2 ≤ p.m ^ 2 := by
      have := mul_le_mul hm.1 hm.1 (by norm_num) (by linarith [hm.1]); linarith
    have h1 : 2 * p.m * p.R * 0.80 + p.m ^ 2 * 0.66 ≤ dO4 := by
      rw [hdO4]
      have ha := mul_le_mul_of_nonneg_left hc4_uh (show 0 ≤ 2 * p.m * p.R by linarith [hm.1, hR.1, hmR])
      have hb := mul_le_mul_of_nonneg_left hn4.1 (sq_nonneg p.m)
      linarith
    linarith
  have hnum4_hi : num4 ≤ 0.386 / 1000000 + δ ^ 2 + 0.000084 * δ := by
    have hm2 : p.m ^ 2 ≤ (759 / 1000000 : ℝ) ^ 2 := by
      have := mul_le_mul hm.2 hm.2 (by linarith [hm.1]) (by norm_num); linarith
    have ha : p.m ^ 2 * ‖extraZ 4‖ ^ 2 ≤ (759 / 1000000 : ℝ) ^ 2 * 0.67 := by
      exact mul_le_mul hm2 hn4.2 (sq_nonneg _) (by norm_num)
    have hb : 2 * p.m * δ * ⟪eVec (α + π / 2), extraZ 4⟫ ≤ 2 * (759 / 1000000) * δ * 0.055 := by
      have hmd : 0 ≤ 2 * p.m * δ := by linarith [mul_nonneg (by linarith [hm.1] : 0 ≤ p.m) hδ_nn]
      have h1 := mul_le_mul_of_nonneg_left hc4_up hmd
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show 2 * p.m ≤ 2 * (759 / 1000000) by linarith [hm.2]) hδ_nn) (by norm_num : (0 : ℝ) ≤ 0.055)
      linarith
    change num4 = p.m ^ 2 * ‖extraZ 4‖ ^ 2 + δ ^ 2 + 2 * p.m * δ * ⟪eVec (α + π / 2), extraZ 4⟫ at hnum4_eq
    linarith
  have hnum4_nn : 0 ≤ num4 := by
    change num4 = p.m ^ 2 * ‖extraZ 4‖ ^ 2 + δ ^ 2 + 2 * p.m * δ * ⟪eVec (α + π / 2), extraZ 4⟫ at hnum4_eq
    have ha : 0.66 * p.m ^ 2 ≤ p.m ^ 2 * ‖extraZ 4‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hn4.1 (sq_nonneg p.m); linarith
    have hb : -0.02 * p.m * δ ≤ 2 * p.m * δ * ⟪eVec (α + π / 2), extraZ 4⟫ := by
      have hmd : 0 ≤ 2 * p.m * δ := by linarith [mul_nonneg (by linarith [hm.1] : 0 ≤ p.m) hδ_nn]
      have := mul_le_mul_of_nonneg_left hc4_up_lo hmd; linarith
    have hsq := two_mul_le_sq_add_sq p.m δ
    have hm2 : 0 ≤ p.m ^ 2 := sq_nonneg p.m
    have hδ2 : 0 ≤ δ ^ 2 := sq_nonneg δ
    linarith
  have hden_hi : 2 * 0.68 * p.R + t ≤ 0.806 := by linarith [hR.2, ht_hi]
  have hcmp : t * (2 * 0.68 * p.R + t) * num4 < (δ ^ 2 + 2 * 0.73 * δ * t + t ^ 2) * dO4 := by
    have hq := b1_quad_ineq hδ_lo hδ_hi
    have h1 : (2 * 0.68 * p.R + t) * num4 ≤ 0.806 * (0.386 / 1000000 + δ ^ 2 + 0.000084 * δ) :=
      mul_le_mul hden_hi hnum4_hi hnum4_nn (by norm_num)
    have h2 : 2 * (1 + 0.73) * δ * t * 0.000717 ≤ (δ ^ 2 + 2 * 0.73 * δ * t + t ^ 2) * dO4 := by
      have hamgm : 2 * (1 + 0.73) * δ * t ≤ δ ^ 2 + 2 * 0.73 * δ * t + t ^ 2 := by
        linarith [two_mul_le_sq_add_sq δ t]
      exact mul_le_mul hamgm hdO4_lo (by norm_num) (by linarith [sq_nonneg δ, sq_nonneg t, mul_nonneg hδ_nn ht_pos.le])
    have h3 := mul_lt_mul_of_pos_left hq ht_pos
    have h4 := mul_le_mul_of_nonneg_left h1 ht_pos.le
    linarith
  exact turn_no_support_of_witness_ratio p ((arc_subset_T0 p).trans (T0_subset_pool p))
    hθ_oo hq_out (extra_mem_pool p 4)
    (ratio_from_bounds hq_id (show 2 * ⟪switchArcPt p.O p.R θ - p.O, (p.extra 4).1 - switchArcPt p.O p.R θ⟫ = dO4 - num4 by ring)
      hdO_q_hi hqp_sq_lo (by linarith) hnum4_nn hcmp) hsupp

set_option maxHeartbeats 2000000 in
/-- 分区 `B2`：`s ∈ [0.001, 0.045]` 与 `g ∈ (p.H, p.G]` 无支撑（挡点 `p.extra 0`）。 -/
private lemma turn_rep1_upper_b2 (p : Plan) {θ g s : ℝ} {v : P}
    (hθ : θ ∈ Icc (p.high - 0.045) (p.high - 0.001)) (hg : g ∈ Ioc p.H p.G)
    (hsupp : Support p.pool (switchArcPt p.O p.R θ) (p.pt 1 (p.s.rail 1 g)) s v) : False := by
  have hlow := plan_low_bounds p
  have hhigh := plan_high_bounds p
  have hR := plan_R_bounds p
  have hm := plan_m_bounds p
  have hθ_oo : θ ∈ Ioo p.low p.high := ⟨by linarith [hlow.2, hhigh.1, hθ.1], by linarith [hθ.2]⟩
  have hq_out := rep1_upper_strict_outside p hg
  set d := p.pt 1 (p.s.rail 1 g) - p.W
  set t := ‖d‖
  set δ := 2 * p.R * sin ((p.high - θ) / 2)
  have hδ_nn : 0 ≤ δ := mul_nonneg (by linarith [p.rpos])
    (sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.2]) (by linarith [hθ.1, Real.pi_gt_three]))
  have hδ_lo : 590 / 1000000 ≤ δ := by
    have h1 := sin_lb_on_interval (a := 0.0005) (x := (p.high - θ) / 2)
      (by norm_num) (by linarith [hθ.2]) (by linarith [hθ.1, Real.pi_gt_three])
    nlinarith [hR.1]
  have hδ_hi : δ ≤ 267 / 10000 := by
    have h1 := Real.sin_le (show (0 : ℝ) ≤ (p.high - θ) / 2 by linarith [hθ.2])
    nlinarith [hR.2, hθ.1]
  obtain ⟨ht_pos, ht_hi, _, ⟨_, hWO_hi⟩, hθ_bnds⟩ := rep1_upper_cone_bounds p hg
  obtain ⟨_, _, hWd_lo⟩ := hθ_bnds θ ⟨hθ.1, by linarith [hθ.2]⟩
  have hWsq : ‖p.W - p.O‖ ^ 2 = p.R ^ 2 := by
    have := congrArg (· ^ 2) (W_dist_R p); rwa [dist_comm, dist_eq_norm] at this
  have hpsq : ‖switchArcPt p.O p.R θ - p.O‖ ^ 2 = p.R ^ 2 := by
    have := congrArg (· ^ 2) (switchArc_dist_R' p θ); rwa [dist_comm, dist_eq_norm] at this
  have hdO_q_hi : dist p.O (p.pt 1 (p.s.rail 1 g)) ^ 2 - p.R ^ 2 ≤ t * (2 * 0.68 * p.R + t) := by
    have hqO : p.pt 1 (p.s.rail 1 g) - p.O = (p.W - p.O) + d := by simp [d]
    have heq : dist p.O (p.pt 1 (p.s.rail 1 g)) ^ 2 - p.R ^ 2 = 2 * ⟪p.W - p.O, d⟫ + t ^ 2 := by
      rw [dist_comm, dist_eq_norm, hqO, norm_add_sq_real, hWsq]; ring
    rw [heq]; nlinarith
  have hqp_sq_lo : δ ^ 2 + 2 * 0.73 * δ * t + t ^ 2 ≤
      ‖p.pt 1 (p.s.rail 1 g) - switchArcPt p.O p.R θ‖ ^ 2 := by
    have hqp : p.pt 1 (p.s.rail 1 g) - switchArcPt p.O p.R θ = (p.W - switchArcPt p.O p.R θ) + d := by
      simp [d]
    have hWn : ‖p.W - switchArcPt p.O p.R θ‖ = δ := by
      rw [norm_sub_rev]; exact norm_switchArcPt_sub_W p (Ioo_subset_Icc_self hθ_oo)
    rw [hqp, norm_add_sq_real, hWn, W_sub_switchArcPt, real_inner_smul_left]
    nlinarith
  have hq_id : 2 * ⟪switchArcPt p.O p.R θ - p.O, p.pt 1 (p.s.rail 1 g) - switchArcPt p.O p.R θ⟫ =
      (dist p.O (p.pt 1 (p.s.rail 1 g)) ^ 2 - p.R ^ 2) -
        ‖p.pt 1 (p.s.rail 1 g) - switchArcPt p.O p.R θ‖ ^ 2 := by
    have hqO : p.pt 1 (p.s.rail 1 g) - p.O =
        (switchArcPt p.O p.R θ - p.O) + (p.pt 1 (p.s.rail 1 g) - switchArcPt p.O p.R θ) := by abel
    rw [dist_comm, dist_eq_norm, hqO, norm_add_sq_real, hpsq]; ring
  set α := p.high - (p.high - θ) / 2
  obtain ⟨hcos_h_lo, _⟩ := cos_bounds_0346_0371 (x := p.high) (by linarith [hhigh.1]) (by linarith [hhigh.2])
  obtain ⟨hsin_h_lo, _⟩ := sin_bounds_0346_0371 (x := p.high) (by linarith [hhigh.1]) (by linarith [hhigh.2])
  obtain ⟨hcos_α_lo, hcos_α_hi⟩ := cos_bounds_0346_0371 (x := α) (by simp only [α]; linarith [hhigh.1, hθ.1]) (by simp only [α]; linarith [hhigh.2, hθ.2])
  obtain ⟨hsin_α_lo, hsin_α_hi⟩ := sin_bounds_0346_0371 (x := α) (by simp only [α]; linarith [hhigh.1, hθ.1]) (by simp only [α]; linarith [hhigh.2, hθ.2])
  have hcos_ap : cos (α + π / 2) = -sin α := by rw [cos_add, cos_pi_div_two, sin_pi_div_two]; ring
  have hsin_ap : sin (α + π / 2) = cos α := by rw [sin_add, cos_pi_div_two, sin_pi_div_two]; ring
  obtain ⟨hdO0, hnum0_eq⟩ := witness_identities p θ 0
  have hc0_uh : 1.20 ≤ ⟪eVec p.high, extraZ 0⟫ := by
    rw [extraZ0_eq, inner_eVec_vec2]; linarith
  have hc0_up : ⟪eVec (α + π / 2), extraZ 0⟫ ≤ 0.070 := by
    rw [extraZ0_eq, inner_eVec_vec2, hcos_ap, hsin_ap]; linarith
  have hc0_up_lo : -0.01 ≤ ⟪eVec (α + π / 2), extraZ 0⟫ := by
    rw [extraZ0_eq, inner_eVec_vec2, hcos_ap, hsin_ap]; linarith
  have hn0 : 1.492 ≤ ‖extraZ 0‖ ^ 2 ∧ ‖extraZ 0‖ ^ 2 ≤ 1.493 := by
    rw [extraZ0_eq, norm_sq_vec2]; norm_num
  set dO0 := dist p.O (p.extra 0).1 ^ 2 - p.R ^ 2
  set num0 := dO0 - 2 * ⟪switchArcPt p.O p.R θ - p.O, (p.extra 0).1 - switchArcPt p.O p.R θ⟫
  have hdO0_lo : 0.001075 ≤ dO0 := by
    have hmR : (758 / 1000000 : ℝ) * (591 / 1000) ≤ p.m * p.R :=
      mul_le_mul hm.1 hR.1 (by norm_num) (by linarith [hm.1])
    have hm2 : (758 / 1000000 : ℝ) ^ 2 ≤ p.m ^ 2 := by
      have := mul_le_mul hm.1 hm.1 (by norm_num) (by linarith [hm.1]); linarith
    have h1 : 2 * p.m * p.R * 1.20 + p.m ^ 2 * 1.492 ≤ dO0 := by
      rw [hdO0]
      have ha := mul_le_mul_of_nonneg_left hc0_uh (show 0 ≤ 2 * p.m * p.R by linarith [hm.1, hR.1, hmR])
      have hb := mul_le_mul_of_nonneg_left hn0.1 (sq_nonneg p.m)
      linarith
    linarith
  have hnum0_hi : num0 ≤ 0.861 / 1000000 + δ ^ 2 + 0.000107 * δ := by
    have hm2 : p.m ^ 2 ≤ (759 / 1000000 : ℝ) ^ 2 := by
      have := mul_le_mul hm.2 hm.2 (by linarith [hm.1]) (by norm_num); linarith
    have ha : p.m ^ 2 * ‖extraZ 0‖ ^ 2 ≤ (759 / 1000000 : ℝ) ^ 2 * 1.493 := by
      exact mul_le_mul hm2 hn0.2 (sq_nonneg _) (by norm_num)
    have hb : 2 * p.m * δ * ⟪eVec (α + π / 2), extraZ 0⟫ ≤ 2 * (759 / 1000000) * δ * 0.070 := by
      have hmd : 0 ≤ 2 * p.m * δ := by linarith [mul_nonneg (by linarith [hm.1] : 0 ≤ p.m) hδ_nn]
      have h1 := mul_le_mul_of_nonneg_left hc0_up hmd
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show 2 * p.m ≤ 2 * (759 / 1000000) by linarith [hm.2]) hδ_nn) (by norm_num : (0 : ℝ) ≤ 0.070)
      linarith
    change num0 = p.m ^ 2 * ‖extraZ 0‖ ^ 2 + δ ^ 2 + 2 * p.m * δ * ⟪eVec (α + π / 2), extraZ 0⟫ at hnum0_eq
    linarith
  have hnum0_nn : 0 ≤ num0 := by
    change num0 = p.m ^ 2 * ‖extraZ 0‖ ^ 2 + δ ^ 2 + 2 * p.m * δ * ⟪eVec (α + π / 2), extraZ 0⟫ at hnum0_eq
    have ha : 1.492 * p.m ^ 2 ≤ p.m ^ 2 * ‖extraZ 0‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hn0.1 (sq_nonneg p.m); linarith
    have hb : -0.02 * p.m * δ ≤ 2 * p.m * δ * ⟪eVec (α + π / 2), extraZ 0⟫ := by
      have hmd : 0 ≤ 2 * p.m * δ := by linarith [mul_nonneg (by linarith [hm.1] : 0 ≤ p.m) hδ_nn]
      have := mul_le_mul_of_nonneg_left hc0_up_lo hmd; linarith
    have hsq := two_mul_le_sq_add_sq p.m δ
    have hm2 : 0 ≤ p.m ^ 2 := sq_nonneg p.m
    have hδ2 : 0 ≤ δ ^ 2 := sq_nonneg δ
    linarith
  have hcmp : t * (2 * 0.68 * p.R + t) * num0 < (δ ^ 2 + 2 * 0.73 * δ * t + t ^ 2) * dO0 := by
    have hnum0_le_dO0 : num0 ≤ dO0 := by
      have hδ2 : δ ^ 2 ≤ (267 / 10000 : ℝ) ^ 2 := by
        have := mul_le_mul hδ_hi hδ_hi hδ_nn (by norm_num); linarith
      linarith
    have hcoeff : 2 * 0.68 * p.R ≤ 0.806 := by linarith [hR.2]
    have hq := b2_quad_ineq hδ_lo hδ_hi
    have hlin : 0 < δ ^ 2 * dO0 + (2 * 0.73 * δ * dO0 - 2 * 0.68 * p.R * num0) * (759 / 1000000) := by
      have hm1 : 2 * 0.68 * p.R * num0 ≤ 0.806 * (0.861 / 1000000 + δ ^ 2 + 0.000107 * δ) :=
        mul_le_mul hcoeff hnum0_hi hnum0_nn (by norm_num)
      have hm1' := mul_le_mul_of_nonneg_right hm1 (by norm_num : (0 : ℝ) ≤ 759 / 1000000)
      have hm2a := mul_le_mul_of_nonneg_left hdO0_lo (sq_nonneg δ)
      have hm2b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdO0_lo (by linarith [hδ_nn] : 0 ≤ 2 * 0.73 * δ)) (by norm_num : (0 : ℝ) ≤ 759 / 1000000)
      linarith
    have ht_lin : 0 < δ ^ 2 * dO0 + (2 * 0.73 * δ * dO0 - 2 * 0.68 * p.R * num0) * t := by
      by_cases hc : 0 ≤ 2 * 0.73 * δ * dO0 - 2 * 0.68 * p.R * num0
      · have h1 : 0 ≤ δ ^ 2 * dO0 := mul_nonneg (sq_nonneg δ) (by linarith)
        have h2 : 0 ≤ (2 * 0.73 * δ * dO0 - 2 * 0.68 * p.R * num0) * t := mul_nonneg hc ht_pos.le
        have hpos : 0 < δ ^ 2 * dO0 := mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
        linarith
      · have hle := mul_le_mul_of_nonpos_left ht_hi (le_of_not_ge hc)
        linarith
    have htsq : 0 ≤ (dO0 - num0) * t ^ 2 := mul_nonneg (by linarith) (sq_nonneg t)
    linarith
  exact turn_no_support_of_witness_ratio p ((arc_subset_T0 p).trans (T0_subset_pool p))
    hθ_oo hq_out (extra_mem_pool p 0)
    (ratio_from_bounds hq_id (show 2 * ⟪switchArcPt p.O p.R θ - p.O, (p.extra 0).1 - switchArcPt p.O p.R θ⟫ = dO0 - num0 by ring)
      hdO_q_hi hqp_sq_lo (by linarith) hnum0_nn hcmp) hsupp

/-! ## 6. 分区 C：`s ∈ [0.045, p.high - p.low)`（`Lean23Q.turn_agrees_neg`） -/

private lemma cone_sum_le {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    let v₁ := eVec (π / 2 - 361 / 1000)
    let v₂ := eVec (π / 2 - 248 / 1000)
    c₁ + c₂ ≤ (1011 / 1000 : ℝ) * ‖c₁ • v₁ + c₂ • v₂‖ := by
  intro v₁ v₂
  have hcos12 : (99 / 100 : ℝ) ≤ ⟪v₁, v₂⟫ := by
    rw [inner_eVec]
    have hc : 1 - ((π / 2 - 248 / 1000) - (π / 2 - 361 / 1000)) ^ 2 / 2 ≤
        cos ((π / 2 - 248 / 1000) - (π / 2 - 361 / 1000)) := Real.one_sub_sq_div_two_le_cos
    have harg : (π / 2 - 248 / 1000) - (π / 2 - 361 / 1000) = 113 / 1000 := by ring
    rw [harg] at hc ⊢
    norm_num at hc ⊢
    linarith only [hc]
  have hsq : (99 / 100 : ℝ) * (c₁ + c₂) ^ 2 ≤ ‖c₁ • v₁ + c₂ • v₂‖ ^ 2 := by
    have : ‖c₁ • v₁ + c₂ • v₂‖ ^ 2 = c₁ ^ 2 + 2 * c₁ * c₂ * ⟪v₁, v₂⟫ + c₂ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        norm_eVec, norm_eVec, mul_one, mul_one, sq_abs, sq_abs,
        real_inner_smul_left, real_inner_smul_right]; ring
    have hmul := mul_le_mul_of_nonneg_left hcos12 (show 0 ≤ 2 * c₁ * c₂ by linarith [mul_pos hc₁ hc₂])
    have hc1s : 0 ≤ c₁ ^ 2 := sq_nonneg c₁
    have hc2s : 0 ≤ c₂ ^ 2 := sq_nonneg c₂
    have hexp : (c₁ + c₂) ^ 2 = c₁ ^ 2 + 2 * c₁ * c₂ + c₂ ^ 2 := by ring
    linarith
  have hlo : (99 / 100 : ℝ) * (c₁ + c₂) ≤ ‖c₁ • v₁ + c₂ • v₂‖ := by
    nlinarith [norm_nonneg (c₁ • v₁ + c₂ • v₂)]
  linarith

private lemma sin_le_064_of_le {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 0.687) : sin x ≤ 0.64 := by
  have := Real.strictMonoOn_sin.monotoneOn
    (show x ∈ Icc (-(π / 2)) (π / 2) by constructor <;> linarith [Real.pi_gt_three])
    (show (0.687 : ℝ) ∈ Icc (-(π / 2)) (π / 2) by constructor <;> linarith [Real.pi_gt_three]) hx2
  linarith [sin_le_taylor5 (by norm_num : (0 : ℝ) ≤ 0.687)]

private lemma far_neg_scalar {R dnorm sinHalf : ℝ}
    (hR1 : 591 / 1000 ≤ R) (hR2 : R ≤ 592 / 1000)
    (hd0 : 0 ≤ dnorm) (hd1 : dnorm ≤ 759 / 1000000)
    (hs : (0.02249 : ℝ) ≤ sinHalf) :
    0.65 * R * dnorm + (-(2 * R * sinHalf) ^ 2) / 2 < 0 := by
  have hpos : 0.65 * R * dnorm ≤ 0.65 * 0.592 * (759 / 1000000) := by
    have h1 := mul_le_mul (show 0.65 * R ≤ 0.65 * 0.592 by linarith) hd1 hd0 (by norm_num)
    linarith
  have hneg : (2 * 0.591 * 0.02249) ^ 2 ≤ (2 * R * sinHalf) ^ 2 := by
    have h1 : 2 * 0.591 * 0.02249 ≤ 2 * R * sinHalf := by
      have := mul_le_mul (show 2 * 0.591 ≤ 2 * R by linarith) hs (by norm_num) (by linarith)
      linarith
    have := mul_le_mul h1 h1 (by norm_num) (by linarith)
    linarith
  linarith

private lemma far_cone_inner_le {R θ c₁ c₂ dnorm : ℝ}
    (hR : 0 ≤ R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hd0 : 0 ≤ dnorm)
    (hsum : c₁ + c₂ ≤ (1011 / 1000 : ℝ) * dnorm)
    (hs1 : sin (361 / 1000 + θ) ≤ 0.64) (hs2 : sin (248 / 1000 + θ) ≤ 0.64) :
    ⟪c₁ • eVec (π / 2 - 361 / 1000) + c₂ • eVec (π / 2 - 248 / 1000), R • eVec θ⟫ ≤
      0.65 * R * dnorm := by
  have hlin :
      ⟪c₁ • eVec (π / 2 - 361 / 1000) + c₂ • eVec (π / 2 - 248 / 1000), R • eVec θ⟫ =
        R * (c₁ * sin (361 / 1000 + θ) + c₂ * sin (248 / 1000 + θ)) := by
    rw [real_inner_smul_right, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, inner_eVec, inner_eVec]
    rw [show θ - (π / 2 - 361 / 1000) = 361 / 1000 + θ - π / 2 by ring,
        show θ - (π / 2 - 248 / 1000) = 248 / 1000 + θ - π / 2 by ring,
        show cos (361 / 1000 + θ - π / 2) = sin (361 / 1000 + θ) by
          rw [cos_sub, cos_pi_div_two, sin_pi_div_two]; ring,
        show cos (248 / 1000 + θ - π / 2) = sin (248 / 1000 + θ) by
          rw [cos_sub, cos_pi_div_two, sin_pi_div_two]; ring]
  rw [hlin]
  have hcomb : c₁ * sin (361 / 1000 + θ) + c₂ * sin (248 / 1000 + θ) ≤ 0.64 * (c₁ + c₂) := by
    linarith only [mul_le_mul_of_nonneg_left hs1 hc₁.le, mul_le_mul_of_nonneg_left hs2 hc₂.le]
  have hprod : 0.64 * (c₁ + c₂) ≤ 0.65 * dnorm := by
    linarith only [hsum, hd0]
  have hmul := mul_le_mul_of_nonneg_left (hcomb.trans hprod) hR
  linarith only [hmul]

private lemma chord_inner_eq {O W pθ : P} {R δ : ℝ}
    (hW : ‖W - O‖ ^ 2 = R ^ 2) (hp : ‖pθ - O‖ ^ 2 = R ^ 2) (hn : ‖W - pθ‖ = δ) :
    2 * ⟪W - pθ, pθ - O⟫ = -(δ ^ 2) := by
  have heq : W - O = (pθ - O) + (W - pθ) := by abel
  have h := congrArg (fun x : P => ‖x‖ ^ 2) heq
  rw [norm_add_sq_real, hW, hp, hn, real_inner_comm] at h
  linarith only [h]

set_option maxHeartbeats 1200000 in
lemma turn_rep1_upper_far (p : Plan) {θ g : ℝ}
    (hθ : θ ∈ Ioo p.low (p.high - 0.045)) (hg : g ∈ Ioc p.H p.G) :
    Agrees p.built p.pool
      (switchArcPt p.O p.R θ, switchArcLabel (p.v p.G) p.R p.G p.B θ)
      (p.rep 1 (p.s.rail 1 g, p.u g)) := by
  have hlow := plan_low_bounds p
  have hhigh := plan_high_bounds p
  have hR := plan_R_bounds p
  have hm := plan_m_bounds p
  have hθ_oo : θ ∈ Ioo p.low p.high := ⟨hθ.1, by linarith only [hθ.2]⟩
  have hq_out := rep1_upper_strict_outside p hg
  refine turn_agrees_neg p ((arc_subset_T0 p).trans (T0_subset_pool p)) hθ_oo hq_out ?_
  obtain ⟨c₁, c₂, hc₁, hc₂, hdeq, hdm⟩ := rep1_upper_cone p hg
  have hsum_hi : c₁ + c₂ ≤ (1011 / 1000 : ℝ) * ‖p.pt 1 (p.s.rail 1 g) - p.W‖ := by
    have h := cone_sum_le hc₁ hc₂
    dsimp only at h
    rw [← hdeq] at h
    exact h
  have hs1 : sin (361 / 1000 + θ) ≤ 0.64 :=
    sin_le_064_of_le (by linarith only [hlow.1, hθ.1]) (by linarith only [hhigh.2, hθ.2])
  have hs2 : sin (248 / 1000 + θ) ≤ 0.64 :=
    sin_le_064_of_le (by linarith only [hlow.1, hθ.1]) (by linarith only [hhigh.2, hθ.2])
  have hd_pO_hi : ⟪p.pt 1 (p.s.rail 1 g) - p.W, switchArcPt p.O p.R θ - p.O⟫ ≤
      0.65 * p.R * ‖p.pt 1 (p.s.rail 1 g) - p.W‖ := by
    rw [hdeq, switchArcPt_sub_O_eq]
    exact far_cone_inner_le p.rpos.le hc₁ hc₂ (norm_nonneg _)
      (by rwa [hdeq] at hsum_hi) hs1 hs2
  have hWsq : ‖p.W - p.O‖ ^ 2 = p.R ^ 2 := by
    have := congrArg (· ^ 2) (W_dist_R p); rwa [dist_comm, dist_eq_norm] at this
  have hpsq : ‖switchArcPt p.O p.R θ - p.O‖ ^ 2 = p.R ^ 2 := by
    have := congrArg (· ^ 2) (switchArc_dist_R' p θ); rwa [dist_comm, dist_eq_norm] at this
  have hnW : ‖p.W - switchArcPt p.O p.R θ‖ = 2 * p.R * sin ((p.high - θ) / 2) := by
    rw [norm_sub_rev]; exact norm_switchArcPt_sub_W p ⟨hθ.1.le, by linarith only [hθ.2]⟩
  have hWpO := chord_inner_eq hWsq hpsq hnW
  have hsin_lb : (0.02249 : ℝ) ≤ sin ((p.high - θ) / 2) := by
    have hlb := sin_lb_on_interval (a := 0.0225) (x := (p.high - θ) / 2)
      (by norm_num) (by linarith only [hθ.2])
      (by linarith only [hlow.1, hhigh.2, hθ.1, Real.pi_gt_three])
    linarith only [hlb]
  have hfin := far_neg_scalar hR.1 hR.2 (norm_nonneg (p.pt 1 (p.s.rail 1 g) - p.W))
    (hdm.trans hm.2) hsin_lb
  have hsplit : (p.rep 1 (p.s.rail 1 g, p.u g)).1 - switchArcPt p.O p.R θ =
      (p.pt 1 (p.s.rail 1 g) - p.W) + (p.W - switchArcPt p.O p.R θ) := by
    change p.pt 1 (p.s.rail 1 g) - switchArcPt p.O p.R θ = _
    abel
  rw [hsplit, inner_add_left]
  linarith only [hd_pO_hi, hWpO, hfin]

/-! ## 7. 分区 E：`p = p.exitSite`（`θ = p.high`）vs `p.rep 1 '' p.upper p.H` -/

/-- `g_mid = -0.354` 落在 `Radial21.Window 13` 内，给出 `p.s.rail 1 (-0.354)` 的字面量 `Iv` 包围。 -/
private lemma mid_rail_raw_mem (p : Plan) :
    midRailRawIv.1.mem (p.s.rail 1 (-354 / 1000) 0) ∧
    midRailRawIv.2.1.mem (p.s.rail 1 (-354 / 1000) 1) := by
  have hg_mem : (-354 / 1000 : ℝ) ∈ times p.X := by
    have hXH : -p.X ≤ p.H := p.pars.hXH
    have hH := (plan_H_G_bounds p).2.1
    exact ⟨by linarith, by norm_num⟩
  have hw : DT.Radial21.Window 13 (-354 / 1000) := by
    rw [DT.Radial21.Window, DT.Radial21.w_eq, DT.Radial21.ctr_eq (by decide : 13 < 16), abs_le]
    norm_num
  have hgm : gMidIv.mem (-354 / 1000) := by
    simp only [gMidIv, Iv.mem, Iv.ofIntScaled, SR, S]; norm_num
  have hu := DT.Lean23M.upperIv_mem (p := p) (by decide : 13 < 16) hg_mem hw hgm
  exact ⟨hu.1, hu.2.1⟩

private lemma mid_pt_mem_pool (p : Plan) : p.pt 1 (p.s.rail 1 (-354 / 1000)) ∈ p.pool := by
  have hHG := plan_H_G_bounds p
  exact DT.Lean23I.plan_copy_upper_mem_pool p 0 ⟨by linarith [hHG.2.1], by linarith [hHG.2.2.1]⟩

/-- `W` vs `Y = p.rep 1 p.topSite` 被 `(p.pt 1 (p.s.rail 1 (-0.354)), p.extra 5)` 通过 `checkFourZ` 严格阻挡。 -/
theorem exitSite_tiles_rep1_topSite (p : Plan) :
    Agrees p.built p.pool p.exitSite (p.rep 1 p.topSite) := by
  have hm_pos : 0 < p.m := lt_of_lt_of_le (by norm_num) (plan_m_bounds p).1
  have hk_pos : 0 < p.k := p.ideal.k.1
  have hm_eq : p.m = p.k * dist p.T (p.s.rail 1 p.H) :=
    (DT.Lean20D.ideal_glue_and_width_eq p.ideal).2.2.2
  have hd_pos : 0 < dist p.T (p.s.rail 1 p.H) := by nlinarith
  have hW_mem : WnBox.mem (0 : P) := by
    simp [WnBox, PBox.mem, Iv.mem, Iv.ofIntScaled, SR, S]
  have hY_mem : YnBox.mem (p.m⁻¹ • ((p.rep 1 p.topSite).1 - p.W)) :=
    (DT.Lean24H.Yn_mem p).xy
  have hD5_mem : D5nBox.mem (extraZ 5) :=
    (DT.Lean24H.extra_mem_extraBox 5).xy
  have hMid_mem : sMidNBox.mem (p.m⁻¹ • (p.pt 1 (p.s.rail 1 (-354 / 1000)) - p.W)) := by
    have hraw := mid_rail_raw_mem p
    have hH := DT.Lean24H.topH_mem p
    have hdiv_pos : 0 < DT.Lean24H.dTptHIv.lo := by decide
    have hden := DT.Lean24H.dTptH_mem p
    have h0 : (p.m⁻¹ • (p.pt 1 (p.s.rail 1 (-354 / 1000)) - p.W)) 0 =
        (p.s.rail 1 (-354 / 1000) 0 - p.s.rail 1 p.H 0) / dist p.T (p.s.rail 1 p.H) := by
      rw [PiLp.smul_apply, smul_eq_mul, pt1_sub_W, PiLp.smul_apply, smul_eq_mul, conjY_apply_zero,
        PiLp.sub_apply, hm_eq]
      field_simp [hk_pos.ne', hd_pos.ne']
    have h1 : (p.m⁻¹ • (p.pt 1 (p.s.rail 1 (-354 / 1000)) - p.W)) 1 =
        (p.s.rail 1 p.H 1 - p.s.rail 1 (-354 / 1000) 1) / dist p.T (p.s.rail 1 p.H) := by
      rw [PiLp.smul_apply, smul_eq_mul, pt1_sub_W, PiLp.smul_apply, smul_eq_mul, conjY_apply_one,
        PiLp.sub_apply, hm_eq]
      field_simp [hk_pos.ne', hd_pos.ne']; ring
    refine ⟨?_, ?_⟩
    · rw [h0]; exact Iv.mem_div_of_pos hdiv_pos (Iv.mem_sub hraw.1 hH.1) hden
    · rw [h1]; exact Iv.mem_div_of_pos hdiv_pos (Iv.mem_sub hH.2 hraw.2) hden
  have hmid_eq : p.W + p.m • (p.m⁻¹ • (p.pt 1 (p.s.rail 1 (-354 / 1000)) - p.W)) =
      p.pt 1 (p.s.rail 1 (-354 / 1000)) := by
    rw [smul_smul, mul_inv_cancel₀ hm_pos.ne', one_smul, add_sub_cancel]
  have hD5_eq : p.W + p.m • extraZ 5 = (p.extra 5).1 := rfl
  have hag := DT.Lean24H.agrees_norm_of_checkFourZ p
    (hx := 0) (hy := ((p.rep 1 p.topSite).2 - p.hw) / p.m)
    check_WY_four hW_mem hY_mem hMid_mem hD5_mem
    (by rw [hmid_eq]; exact mid_pt_mem_pool p)
    (by rw [hD5_eq]; exact extra_mem_pool p 5)
  have h1 : DT.Lean24H.normSite p 0 0 = p.exitSite := by
    simp [DT.Lean24H.normSite, Plan.exitSite]
  have h2 : DT.Lean24H.normSite p (p.m⁻¹ • ((p.rep 1 p.topSite).1 - p.W))
      (((p.rep 1 p.topSite).2 - p.hw) / p.m) = p.rep 1 p.topSite :=
    (DT.Lean24H.site_eq_normSite p (p.rep 1 p.topSite)).symm
  rwa [h1, h2] at hag

/-! ## 8. 分区 F：`p = p.botSite`（`θ = p.low`）vs `p.rep 1 '' p.upper p.H` -/

lemma built_right0_bounds (p : Plan) :
    p.built.l (.right 0) = p.low ∧ p.built.r (.right 0) = p.high ∧
    p.built.F (.right 0) = p.face := by
  refine ⟨?_, ?_, ?_⟩
  · change (p.built.g.pow 0).mapArcL p.low p.high = p.low
    simp [Similar.pow, Similar.mapArcL, Similar.fanId]
  · change (p.built.g.pow 0).mapArcR p.low p.high = p.high
    simp [Similar.pow, Similar.mapArcR, Similar.fanId]
  · change (p.built.g.pow 0).mapCircle p.face = p.face
    rw [Similar.pow]
    cases p.face with
    | mk atAngle center r rpos hx hy =>
      simp only [Similar.mapCircle, Similar.fanId, Similar.f, flip]
      congr 1
      · funext t; ext i; fin_cases i <;> simp [Similar.angleShift, hx, hy]
      · ext i; fin_cases i <;> simp
      · exact one_mul r

lemma botSite_agrees_exitSite (p : Plan) :
    Agrees p.built p.pool p.botSite p.exitSite := by
  have hbot_eq : p.bot = switchArcPt p.O p.R p.low := (congrArg Prod.fst (turn_low_eq_botSite p)).symm
  have hW_eq : p.W = switchArcPt p.O p.R p.high := (congrArg Prod.fst (turn_high_eq_exitSite p)).symm
  have hpt_ne : p.bot ≠ p.W := by
    intro heq
    rw [hbot_eq, hW_eq] at heq
    exact p.corners.1.ne (switchArcPt_injOn p.rpos (by linarith [p.corners.2.1, p.corners.2.2])
      ⟨le_rfl, p.corners.1.le⟩ ⟨p.corners.1.le, le_rfl⟩ heq)
  obtain ⟨hl, hr, hF⟩ := built_right0_bounds p
  have htag : circleArcTag p.built (.right 0) p.bot p.W :=
    ⟨p.low, p.high, by rw [hl, hr]; exact ⟨le_rfl, p.corners.1.le⟩,
      by rw [hl, hr]; exact ⟨p.corners.1.le, le_rfl⟩,
      p.corners.1.ne, by rw [hF]; exact hbot_eq, by rw [hF]; exact hW_eq⟩
  exact fun _ _ _ _ => ⟨hpt_ne, Or.inr (Or.inr (Or.inl ⟨0, htag⟩))⟩

set_option maxHeartbeats 2000000 in
theorem botSite_tiles_rep1_upper (p : Plan) {g : ℝ} (hg : g ∈ Icc p.H p.G) :
    Agrees p.built p.pool p.botSite (p.rep 1 (p.s.rail 1 g, p.u g)) := by
  by_cases hgH : g = p.H
  · subst hgH
    rw [DT.Lean23L.rep_one_upperH_eq_exitSite p]
    exact botSite_agrees_exitSite p
  · have hg_oc : g ∈ Ioc p.H p.G := ⟨lt_of_le_of_ne hg.1 (Ne.symm hgH), hg.2⟩
    have hq_out := rep1_upper_strict_outside p hg_oc
    set θm := (p.low + p.high) / 2
    have hlow := plan_low_bounds p
    have hhigh := plan_high_bounds p
    have htip := plan_tip_bounds p
    have hR := plan_R_bounds p
    have hθm_mem : θm ∈ Icc p.low p.high :=
      ⟨by simp only [θm]; linarith [hlow.2, hhigh.1], by simp only [θm]; linarith [hlow.2, hhigh.1]⟩
    set q := p.pt 1 (p.s.rail 1 g)
    have hq_d : ‖q - p.W‖ ≤ 759 / 1000000 := (rep1_upper_cone_bounds p hg_oc).2.1
    have hturn_eq : ∀ a b : ℝ,
        turn (switchArcPt p.O p.R p.low) (switchArcPt p.O p.R a) (switchArcPt p.O p.R b) =
          4 * p.R ^ 2 * sin ((a - p.low) / 2) * sin ((b - p.low) / 2) * sin ((b - a) / 2) := by
      intro a b
      rw [turn_eq_det2, switchArcPt_sub_eq_chord, switchArcPt_sub_eq_chord,
        det2_smul_left, det2_smul_right, det2_eVec]
      rw [show ((b + p.low) / 2 + π / 2) - ((a + p.low) / 2 + π / 2) = (b - a) / 2 by ring]
      ring
    have hbot_eq : p.bot = switchArcPt p.O p.R p.low := (congrArg Prod.fst (turn_low_eq_botSite p)).symm
    have hW_eq : p.W = switchArcPt p.O p.R p.high := (congrArg Prod.fst (turn_high_eq_exitSite p)).symm
    have hT_eq : p.T = switchArcPt p.O p.R p.tip := p.tip_eq.symm
    have hpert : ∀ z : P, |turn p.bot q z - turn p.bot p.W z| ≤ ‖q - p.W‖ * ‖z - p.bot‖ := by
      intro z
      have heq : turn p.bot q z - turn p.bot p.W z = det2 (q - p.W) (z - p.bot) := by
        simp only [turn, det2, PiLp.sub_apply]; ring
      rw [heq]
      have hcs : det2 (q - p.W) (z - p.bot) ^ 2 ≤ ‖q - p.W‖ ^ 2 * ‖z - p.bot‖ ^ 2 := by
        rw [norm2_sq, norm2_sq]; simp only [det2, PiLp.sub_apply]
        nlinarith [sq_nonneg ((q 0 - p.W 0) * (z 0 - p.bot 0) + (q 1 - p.W 1) * (z 1 - p.bot 1))]
      have hsq : |det2 (q - p.W) (z - p.bot)| ^ 2 ≤ (‖q - p.W‖ * ‖z - p.bot‖) ^ 2 := by
        rw [sq_abs, mul_pow]; exact hcs
      nlinarith [abs_nonneg (det2 (q - p.W) (z - p.bot)),
        mul_nonneg (norm_nonneg (q - p.W)) (norm_nonneg (z - p.bot))]
    have hdist_T : ‖p.T - p.bot‖ ≤ 2 * p.R := by
      have := norm_sub_le (p.T - p.O) (p.bot - p.O)
      rw [show p.T - p.O - (p.bot - p.O) = p.T - p.bot by abel] at this
      have h1 : ‖p.T - p.O‖ = p.R := by rw [← dist_eq_norm, dist_comm]; exact T_dist_R' p
      have h2 : ‖p.bot - p.O‖ = p.R := by rw [← dist_eq_norm, dist_comm]; exact bot_dist_R p
      linarith
    have hdist_m : ‖switchArcPt p.O p.R θm - p.bot‖ ≤ 2 * p.R := by
      have := norm_sub_le (switchArcPt p.O p.R θm - p.O) (p.bot - p.O)
      rw [show switchArcPt p.O p.R θm - p.O - (p.bot - p.O) = switchArcPt p.O p.R θm - p.bot by abel] at this
      have h1 : ‖switchArcPt p.O p.R θm - p.O‖ = p.R := by
        rw [← dist_eq_norm, dist_comm]; exact switchArc_dist_R' p θm
      have h2 : ‖p.bot - p.O‖ = p.R := by rw [← dist_eq_norm, dist_comm]; exact bot_dist_R p
      linarith
    have ht_WT : 0.01 < turn p.bot p.W p.T := by
      rw [hbot_eq, hW_eq, hT_eq, hturn_eq]
      have s1 : 0.6 ≤ sin ((p.high - p.low) / 2) := by
        linarith [sin_lb_on_interval (a := 0.67) (x := (p.high - p.low) / 2)
          (by norm_num) (by linarith [hlow.2, hhigh.1]) (by linarith [hlow.1, hhigh.2, Real.pi_gt_three])]
      have s2 : 0.6 ≤ sin ((p.tip - p.low) / 2) := by
        linarith [sin_lb_on_interval (a := 0.70) (x := (p.tip - p.low) / 2)
          (by norm_num) (by linarith [hlow.2, htip.1]) (by linarith [hlow.1, htip.2, Real.pi_gt_three])]
      have s3 : 0.027 ≤ sin ((p.tip - p.high) / 2) := by
        linarith [sin_lb_on_interval (a := 0.028) (x := (p.tip - p.high) / 2)
          (by norm_num) (by linarith [hhigh.2, htip.1]) (by linarith [hhigh.1, htip.2, Real.pi_gt_three])]
      have hR2 : (0.591 : ℝ) ^ 2 ≤ p.R ^ 2 := by nlinarith [hR.1]
      have h12 : (0.36 : ℝ) ≤ sin ((p.high - p.low) / 2) * sin ((p.tip - p.low) / 2) := by nlinarith
      have h123 : (0.00972 : ℝ) ≤ sin ((p.high - p.low) / 2) * sin ((p.tip - p.low) / 2) *
          sin ((p.tip - p.high) / 2) := by nlinarith
      have h4R : (1.397 : ℝ) ≤ 4 * p.R ^ 2 := by nlinarith
      have hprod := mul_le_mul h4R h123 (by norm_num) (by positivity)
      have hassoc : 4 * p.R ^ 2 * sin ((p.high - p.low) / 2) * sin ((p.tip - p.low) / 2) *
          sin ((p.tip - p.high) / 2) =
          4 * p.R ^ 2 * (sin ((p.high - p.low) / 2) * sin ((p.tip - p.low) / 2) *
          sin ((p.tip - p.high) / 2)) := by ring
      linarith
    have ht_Wm : turn p.bot p.W (switchArcPt p.O p.R θm) < -0.01 := by
      rw [hbot_eq, hW_eq, hturn_eq]
      have s1 : 0.5 ≤ sin ((p.high - p.low) / 2) := by
        linarith [sin_lb_on_interval (a := 0.67) (x := (p.high - p.low) / 2)
          (by norm_num) (by linarith [hlow.2, hhigh.1]) (by linarith [hlow.1, hhigh.2, Real.pi_gt_three])]
      have s2 : 0.3 ≤ sin ((θm - p.low) / 2) := by
        linarith [sin_lb_on_interval (a := 0.33) (x := (θm - p.low) / 2)
          (by norm_num) (by simp only [θm]; linarith [hlow.2, hhigh.1])
          (by simp only [θm]; linarith [hlow.1, hhigh.2, Real.pi_gt_three])]
      have s3 : sin ((θm - p.high) / 2) ≤ -0.3 := by
        rw [show (θm - p.high) / 2 = -((p.high - θm) / 2) by ring, sin_neg]
        linarith [sin_lb_on_interval (a := 0.33) (x := (p.high - θm) / 2)
          (by norm_num) (by simp only [θm]; linarith [hlow.2, hhigh.1])
          (by simp only [θm]; linarith [hlow.1, hhigh.2, Real.pi_gt_three])]
      have hR2 : (0.591 : ℝ) ^ 2 ≤ p.R ^ 2 := by nlinarith [hR.1]
      have h12 : (0.15 : ℝ) ≤ sin ((p.high - p.low) / 2) * sin ((θm - p.low) / 2) := by nlinarith
      have h123 : sin ((p.high - p.low) / 2) * sin ((θm - p.low) / 2) *
          sin ((θm - p.high) / 2) ≤ -0.045 := by nlinarith
      have h4R : (1.397 : ℝ) ≤ 4 * p.R ^ 2 := by nlinarith
      have hneg := mul_le_mul_of_nonpos_right h4R (show sin ((p.high - p.low) / 2) *
          sin ((θm - p.low) / 2) * sin ((θm - p.high) / 2) ≤ 0 by linarith)
      have hneg2 := mul_le_mul_of_nonneg_left h123 (show (0 : ℝ) ≤ 1.397 by norm_num)
      linarith
    have ht_Tm : turn p.bot p.T (switchArcPt p.O p.R θm) < 0 := by
      rw [hbot_eq, hT_eq, hturn_eq]
      have s1 : 0 < sin ((p.tip - p.low) / 2) :=
        sin_pos_of_pos_of_lt_pi (by linarith [hlow.2, htip.1]) (by linarith [hlow.1, htip.2, Real.pi_gt_three])
      have s2 : 0 < sin ((θm - p.low) / 2) :=
        sin_pos_of_pos_of_lt_pi (by simp only [θm]; linarith [hlow.2, hhigh.1])
          (by simp only [θm]; linarith [hlow.1, hhigh.2, Real.pi_gt_three])
      have s3 : sin ((θm - p.tip) / 2) < 0 := by
        rw [show (θm - p.tip) / 2 = -((p.tip - θm) / 2) by ring, sin_neg]
        exact neg_lt_zero.mpr (sin_pos_of_pos_of_lt_pi
          (by simp only [θm]; linarith [hhigh.2, htip.1])
          (by simp only [θm]; linarith [hlow.1, htip.2, Real.pi_gt_three]))
      have hpos : 0 < 4 * p.R ^ 2 * sin ((p.tip - p.low) / 2) * sin ((θm - p.low) / 2) :=
        mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos p.rpos)) s1) s2
      exact mul_neg_of_pos_of_neg hpos s3
    have herr_T : ‖q - p.W‖ * ‖p.T - p.bot‖ < 0.01 := by
      have : ‖q - p.W‖ * ‖p.T - p.bot‖ ≤ (759 / 1000000) * (2 * 0.592) := by
        nlinarith [hR.2, norm_nonneg (q - p.W), norm_nonneg (p.T - p.bot)]
      linarith
    have herr_m : ‖q - p.W‖ * ‖switchArcPt p.O p.R θm - p.bot‖ < 0.01 := by
      have : ‖q - p.W‖ * ‖switchArcPt p.O p.R θm - p.bot‖ ≤ (759 / 1000000) * (2 * 0.592) := by
        nlinarith [hR.2, norm_nonneg (q - p.W), norm_nonneg (switchArcPt p.O p.R θm - p.bot)]
      linarith
    have hta : 0 < turn p.bot q p.T := by
      linarith [(abs_le.mp (hpert p.T)).1]
    have htb : turn p.bot q (switchArcPt p.O p.R θm) < 0 := by
      linarith [(abs_le.mp (hpert (switchArcPt p.O p.R θm))).2]
    have hfour : Four p.pool p.bot q :=
      circle_four (O := p.O) (R := p.R) (p := p.bot) (q := q)
        (a := p.T) (b := switchArcPt p.O p.R θm)
        (topSite_mem_pool p) (turn_mem_pool p hθm_mem)
        (bot_dist_R p) (T_dist_R' p) (switchArc_dist_R' p θm) hq_out p.rpos.le hta htb ht_Tm
    have hq_fst : (p.rep 1 (p.s.rail 1 g, p.u g)).1 = q := rfl
    have hb_fst : p.botSite.1 = p.bot := rfl
    intro s v hsupp
    rw [hb_fst, hq_fst] at hsupp
    exact (excludes_four hsupp hfour).elim

/-! ## 9. 全域总装主定理：`Tiles p.built p.pool p.turn (p.rep 1 '' p.upper p.H)` -/

/-- **Lean25M 主定理**：对任意 `p : Plan`（无额外假设，地面集 `W = p.pool`），
    `p.turn` 与 `p.rep 1 '' p.upper p.H` 满足全局 `Tiles`。 -/
theorem turn_tiles_rep1_upper (p : Plan) :
    Tiles p.built p.pool p.turn (p.rep 1 '' p.upper p.H) := by
  rintro x ⟨θ, hθ, rfl⟩ y ⟨_, ⟨g, hg, rfl⟩, rfl⟩
  dsimp only
  -- 边界 1: θ = p.low (p.botSite)
  by_cases hθ_lo : θ = p.low
  · subst hθ_lo
    rw [DT.Lean23L.turn_low_eq_botSite p]
    exact botSite_tiles_rep1_upper p hg
  -- 边界 2: θ = p.high (p.exitSite)
  by_cases hθ_hi : θ = p.high
  · subst hθ_hi
    rw [DT.Lean23L.turn_high_eq_exitSite p]
    by_cases hgH : g = p.H
    · subst hgH
      rw [DT.Lean23L.rep_one_upperH_eq_exitSite p]
      intro s v _ hdist
      simp [dist_self] at hdist
    · by_cases hgG : g = p.G
      · subst hgG
        exact exitSite_tiles_rep1_topSite p
      · exact agrees_of_no_support fun s v hsupp =>
          DT.Lean23I.plan_copy_upper_stop_pool p 0 ⟨le_rfl, hg.1.trans hg.2⟩ hg
            (Ne.symm hgH) (Or.inr ⟨lt_of_le_of_ne hg.1 (Ne.symm hgH), lt_of_le_of_ne hg.2 hgG⟩)
            (by rw [show p.pt 1 (p.s.rail 1 p.H) = p.W from (DT.Lean20D.ideal_glue_and_width_eq p.ideal).2.1]
                exact hsupp)
  -- 严格内点: θ ∈ (p.low, p.high)
  have hθ_oo : θ ∈ Ioo p.low p.high :=
    ⟨lt_of_le_of_ne hθ.1 (Ne.symm hθ_lo), lt_of_le_of_ne hθ.2 hθ_hi⟩
  -- 边界 3: g = p.H (y = p.exitSite = W)，与 p_θ 同在换向圆弧 right 0 上，直接命中 circleArcTag
  by_cases hgH : g = p.H
  · subst hgH
    rw [DT.Lean23L.rep_one_upperH_eq_exitSite p]
    have hW_eq : p.W = switchArcPt p.O p.R p.high :=
      (congrArg Prod.fst (DT.Lean23L.turn_high_eq_exitSite p)).symm
    have hpt_ne : switchArcPt p.O p.R θ ≠ p.W := by
      intro heq
      rw [hW_eq] at heq
      exact hθ_hi (switchArcPt_injOn p.rpos (by linarith [p.corners.2.1, p.corners.2.2])
        hθ ⟨p.corners.1.le, le_rfl⟩ heq)
    obtain ⟨hl, hr, hF⟩ := built_right0_bounds p
    have htag : circleArcTag p.built (.right 0) (switchArcPt p.O p.R θ) p.W :=
      ⟨θ, p.high, by rw [hl, hr]; exact hθ, by rw [hl, hr]; exact ⟨p.corners.1.le, le_rfl⟩,
        hθ_hi, by rw [hF]; rfl, by rw [hF]; exact hW_eq⟩
    exact fun _ _ _ _ => ⟨hpt_ne, Or.inr (Or.inr (Or.inl ⟨0, htag⟩))⟩
  -- 内点区域: θ ∈ (p.low, p.high), g ∈ (p.H, p.G]
  have hg_oc : g ∈ Ioc p.H p.G := ⟨lt_of_le_of_ne hg.1 (Ne.symm hgH), hg.2⟩
  by_cases hA : p.high - 0.0004 ≤ θ
  · exact turn_rep1_upper_near_W p ⟨hA, hθ_oo.2⟩ hg_oc
  · by_cases hB1 : p.high - 0.001 ≤ θ
    · exact agrees_of_no_support fun s v hsupp =>
        turn_rep1_upper_b1 p ⟨hB1, le_of_not_ge hA⟩ hg_oc hsupp
    · by_cases hB2 : p.high - 0.045 ≤ θ
      · exact agrees_of_no_support fun s v hsupp =>
          turn_rep1_upper_b2 p ⟨hB2, le_of_not_ge hB1⟩ hg_oc hsupp
      · exact turn_rep1_upper_far p ⟨hθ_oo.1, lt_of_not_ge hB2⟩ hg_oc

#print axioms wide_W_wedge
#print axioms wide_W_expand
#print axioms rep1_upper_cone
#print axioms turn_rep1_upper_near_W_four
#print axioms turn_rep1_upper_near_W
#print axioms exitSite_tiles_rep1_topSite
#print axioms botSite_tiles_rep1_upper
#print axioms turn_tiles_rep1_upper

end

end DT.Lean25M
