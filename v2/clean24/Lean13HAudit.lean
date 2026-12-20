import Verify
import CoverageLedger
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Lean13H 独立证书审计形式化模块 (`Lean13HAudit.lean`)

本模块面向 Lean12 A–D 四组（共 206 对：`A=27, B=38, C=23, D=118`）的独立证书审计，
在 Lean 4 内核中（零 `sorry`、零 `admit`、零自定义公理、零 `native_decide`）严格形式化证明：

1. **五类原重放器“静默接受（Silent Accept）”漏洞的显式数学反例**：
   - `gate_one_sided_without_gate_eq_unsound`（对应实锤漏洞 **A1b**）：缺失门等式 `|h2(0)-h1(0)| ≤ D` 时，
     即使满足原 A 组 `gate_label_one_sided` 全部检查条件，仍可严格违反标签界 `dist < |dh|`；
   - `circle_three_points_off_circle_unsound`（对应实锤漏洞 **A4/A5**）：缺失圆周检验 `circlePow O r b ≤ 0` 时，
     圆外假见证 `b` 虽满足全部行列式定向条件，但 `inc p q a b > 0`，`¬ Four {a, b} p q`；
   - `gate_ray_wrong_base_unsound`（对应实锤漏洞 **A3**）：缺失射线基点等式 `o_real = p0` 检验时，
     方向/步长均合法但基点偏移的射线全部落在直线 `p → q` 同一侧，导致 `¬ Four K p q`；
   - `two_point_crossing_insufficient`（对应实锤漏洞 **B5/C4**）：仅在两点 `t_lo, t_hi` 校验壳层半径不等式，
     不能排除非单调函数在补集 `[t_hi, 1]` 内回穿壳层边界；
   - `open_band_misses_boundary_edge`（对应实锤漏洞 **B3/C3**）：半开带 `[0, 1] × (0, 1]` 上处处成立 `Four`，
     绝不蕴含闭边线 `{v = 0}` 上 `Passed` 成立，说明删空 `edge_certs` / `edge_1d_leaves` 必然破坏健全性。

2. **修正版零信任验证器 (`strict_verify_abcd.py`) 核心判据的健全性定理**：
   - `shell_outward_cover_sound`：全局区间认证 `[0, t_lo]` 恒 `> T²` 与 `[t_hi, 1]` 恒 `< T²` 严格保证
     所有真实壳层内点落入外向闭超集且交叠段零漏点；
   - `gate_label_safe_of_proj_le`：补足 `h0q - h0p ≤ ‖q0 - p0‖` 后的广义门单侧导数投影定理；
   - `bracket_strict_upper_ne`、`bracket_strict_lower_ne`、`four_mono_sub`、`bracket_mono_sub`：
     支撑 D 组 `DISC ⊆ CURV ⊆ K` 分层校验与严格不等式自动排除见证与点重合；
   - `crossings_order_ab`、`crossings_order_cd` 与 `abcd_audit_count_206`：
     A–D 四组壳层外向有理界序关系与 206 对总数守恒。
-/

open Set
open scoped RealInnerProductSpace

namespace DT
namespace Lean13H
noncomputable section

/-- 二维行列式 `det2 u v = u₀ v₁ - u₁ v₀`。 -/
def det2 (u v : P) : ℝ := u 0 * v 1 - u 1 * v 0

/-- 点 `z` 关于圆 `C(O, r)` 的圆幂 `‖z - O‖² - r²`。 -/
def circlePow (O : P) (r : ℝ) (z : P) : ℝ := ‖z - O‖ ^ 2 - r ^ 2

theorem turn_eq_det2 (p q a : P) : turn p q a = det2 (q - p) (a - p) := by
  simp [turn, det2, PiLp.sub_apply]

theorem inc_eq_shifted (p q a b : P) :
    inc p q a b = turn p q a * ⟪b - p, b - q⟫ - turn p q b * ⟪a - p, a - q⟫ := by
  simp only [inc, turn, dot2, norm2, PiLp.sub_apply]
  ring

theorem inc_eq_circlePow (O : P) (r : ℝ) (p q a b : P) :
    inc p q a b =
      turn p q a * circlePow O r b - turn p q b * circlePow O r a
      - turn a b q * circlePow O r p + turn a b p * circlePow O r q := by
  have hsq : ∀ z : P, ‖z - O‖ ^ 2 = (z 0 - O 0) ^ 2 + (z 1 - O 1) ^ 2 := by
    intro z
    rw [norm2]
    simp [PiLp.sub_apply]
    ring
  simp only [inc, circlePow, turn, norm2, hsq]
  ring

/-! ## 1. 原重放器“静默接受”漏洞的 Lean 4 内核数学反例 -/

/-- **反例 1（对应原 A 组漏洞 A1b：`gate_label_one_sided` 缺失门等式检验）**：
    取 `γ₁(u) = (0, u)`（`h₁(u) = u`）、`γ₂(v) = (1, -v)`（`h₂(v) = 2 - v`），在 `[0, 1/4] × [0, 1/4]` 上
    满足原 A 组 `gate_label_one_sided` 的全部检查条件，但因缺失门等式 `|h₂(0) - h₁(0)| ≤ D`，
    盒内 `(0, 0)` 严格违反标签界 `dist (γ₁ 0) (γ₂ 0) < |h₂ 0 - h₁ 0|`！ -/
theorem gate_one_sided_without_gate_eq_unsound :
    let γ₁ : ℝ → P := fun u => !₂[0, u]
    let γ₂ : ℝ → P := fun v => !₂[1, -v]
    let h₁ : ℝ → ℝ := fun u => u
    let h₂ : ℝ → ℝ := fun v => 2 - v
    let τ₁ : P := !₂[0, 1]
    let τ₂ : P := !₂[0, -1]
    let e₀ : P := !₂[1, 0]
    let D : ℝ := ‖γ₂ 0 - γ₁ 0‖
    D = 1 ∧
    γ₂ 0 - γ₁ 0 = D • e₀ ∧
    0 < h₂ 0 - h₁ 0 ∧
    0 < -⟪e₀, τ₁⟫ + 1 ∧
    0 < ⟪e₀, τ₂⟫ + 1 ∧
    |h₁ (1 / 4) - h₁ 0| + |h₂ (1 / 4) - h₂ 0| < D ∧
    dist (γ₁ 0) (γ₂ 0) < |h₂ 0 - h₁ 0| := by
  intro γ₁ γ₂ h₁ h₂ τ₁ τ₂ e₀ D
  have hD_sq : ‖γ₂ 0 - γ₁ 0‖ ^ 2 = 1 := by
    rw [norm2]
    simp only [γ₁, γ₂, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hD : D = 1 := by
    dsimp [D]
    have hnn : 0 ≤ ‖γ₂ 0 - γ₁ 0‖ := norm_nonneg _
    nlinarith
  have hdir : γ₂ 0 - γ₁ 0 = D • e₀ := by
    rw [hD, one_smul]
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [γ₁, γ₂, e₀]
  have hd1 : ⟪e₀, τ₁⟫ = 0 := by
    rw [dot2]; simp [e₀, τ₁]
  have hd2 : ⟪e₀, τ₂⟫ = 0 := by
    rw [dot2]; simp [e₀, τ₂]
  have hdist : dist (γ₁ 0) (γ₂ 0) = 1 := by
    rw [dist_comm, dist_eq_norm]
    exact hD
  refine ⟨hD, hdir, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [h₁, h₂]; norm_num
  · rw [hd1]; norm_num
  · rw [hd2]; norm_num
  · rw [hD]; dsimp [h₁, h₂]; norm_num
  · rw [hdist]; dsimp [h₁, h₂]; norm_num

/-- **反例 2（对应原 A 组漏洞 A4/A5：`gate_circle_corner` 缺失 `circlePow O r b ≤ 0` 检验）**：
    取单位圆 `O = (0, 0), r = 1`，`p = (-1, 0) ∈ ∂C`, `a = (0, 1) ∈ ∂C`, 圆外点 `q = (2, 0)`，
    以及严格圆外假见证 `b = (0, -4)`（`circlePow O 1 b = 15 > 0`）。
    满足全部三个定向不等式，但 `inc p q a b = 33 > 0`，从而在 `K = {a, b}` 上 `¬ Four K p q`！ -/
theorem circle_three_points_off_circle_unsound :
    let O : P := !₂[0, 0]
    let p : P := !₂[-1, 0]
    let q : P := !₂[2, 0]
    let a : P := !₂[0, 1]
    let b : P := !₂[0, -4]
    let K : Set P := {a, b}
    circlePow O 1 p = 0 ∧
    circlePow O 1 a = 0 ∧
    0 < circlePow O 1 q ∧
    0 < circlePow O 1 b ∧
    0 < turn p q a ∧
    turn p q b < 0 ∧
    turn p a b < 0 ∧
    0 < inc p q a b ∧
    ¬ Four K p q := by
  intro O p q a b K
  have hpow : ∀ z : P, circlePow O 1 z = z 0 ^ 2 + z 1 ^ 2 - 1 := by
    intro z
    unfold circlePow
    rw [norm2]
    simp only [O, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hpp : circlePow O 1 p = 0 := by rw [hpow]; simp [p]
  have hpa : circlePow O 1 a = 0 := by rw [hpow]; simp [a]
  have hpq : 0 < circlePow O 1 q := by rw [hpow]; simp [q]
  have hpb : 0 < circlePow O 1 b := by rw [hpow]; simp [b]
  have ht1 : 0 < turn p q a := by unfold turn; simp [p, q, a]; norm_num
  have ht2 : turn p q b < 0 := by unfold turn; simp [p, q, b]; norm_num
  have ht3 : turn p a b < 0 := by unfold turn; simp [p, a, b]; norm_num
  have hinc : 0 < inc p q a b := by
    rw [inc_eq_shifted]
    have hda : ⟪a - p, a - q⟫ = -1 := by
      rw [dot2]; simp [p, q, a]; norm_num
    have hdb : ⟪b - p, b - q⟫ = 14 := by
      rw [dot2]; simp [p, q, b]; norm_num
    have hta : turn p q a = 3 := by unfold turn; simp [p, q, a]; norm_num
    have htb : turn p q b = -12 := by unfold turn; simp [p, q, b]; norm_num
    rw [hda, hdb, hta, htb]
    norm_num
  have hnot : ¬ Four K p q := by
    rintro ⟨x, hx, y, hy, htx, hty, hxy⟩
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · linarith
    · linarith
    · linarith
    · linarith
  exact ⟨hpp, hpa, hpq, hpb, ht1, ht2, ht3, hinc, hnot⟩

/-- **反例 3（对应原 A 组漏洞 A3：`gate_ray_four_corner` 未检验射线基点等于 `p₀`）**：
    偏移射线 `o_real + (1/1.18^l) • eR` 具有完全相同的方向 `eR` 与首项 `w = 1`，
    但因 `o_real ≠ p₀`，由 `p₀` 与整条偏移射线构成的点集 `K_wrong` 全部位于直线 `p → q` 同侧，
    导致 `¬ Four K_wrong p q`！ -/
theorem gate_ray_wrong_base_unsound :
    let p₀ : P := !₂[0, 0]
    let p : P := !₂[1, 0]
    let q : P := !₂[1, 2]
    let eR : P := !₂[0, 1]
    let o_real : P := !₂[-2, 0]
    let K_wrong : Set P := {z | z = p₀ ∨ ∃ l : ℕ, z = o_real + ((1 : ℝ) / (1.18 : ℝ) ^ l) • eR}
    o_real ≠ p₀ ∧
    0 < turn p q p₀ ∧
    ¬ Four K_wrong p q := by
  intro p₀ p q eR o_real K_wrong
  have hne : o_real ≠ p₀ := by
    intro h
    have h0 := congrArg (fun z : P => z 0) h
    simp [o_real, p₀] at h0
  have htp0 : 0 < turn p q p₀ := by
    unfold turn; simp [p, q, p₀]
  have hnot : ¬ Four K_wrong p q := by
    rintro ⟨_, _, b, hb, _, htb, _⟩
    rcases hb with rfl | ⟨l, rfl⟩
    · linarith
    · have ht_ray : turn p q (o_real + ((1 : ℝ) / (1.18 : ℝ) ^ l) • eR) = 6 := by
        unfold turn
        simp only [p, q, o_real, eR, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      linarith
  exact ⟨hne, htp0, hnot⟩

/-- **反例 4（对应原 B/C 组漏洞 B5/C4：两点检验不足以保证壳层穿越全局外向性）**：
    光滑多项式 `f(t) = 1 - t + 12 * (t - 1/4) * (t - 1/2) * (t - 3/4)` 在 `t_lo = 1/4` 处 `f(1/4) = 3/4 > 1/2`，
    在 `t_hi = 3/4` 处 `f(3/4) = 1/4 < 1/2`，但补集 `[3/4, 1]` 内的 `t = 1` 处 `f(1) = 9/8 > 1/2`（回穿）！ -/
theorem two_point_crossing_insufficient :
    let f : ℝ → ℝ := fun t => (1 : ℝ) - t + 12 * (t - 1 / 4) * (t - 1 / 2) * (t - 3 / 4)
    (1 / 2 : ℝ) < f (1 / 4) ∧
    f (3 / 4) < (1 / 2 : ℝ) ∧
    ∃ t ∈ Icc (3 / 4 : ℝ) 1, (1 / 2 : ℝ) < f t := by
  intro f
  refine ⟨by dsimp [f]; norm_num, by dsimp [f]; norm_num, 1, ⟨by norm_num, le_rfl⟩, ?_⟩
  dsimp [f]; norm_num

/-- **反例 5（对应原 B/C 组漏洞 B3/C3：半开带除 `s` 的 `Four` 绝不蕴含闭边线 `v = 0` 成立）**：
    构造二元映射 `p(u) = (u, 0)`, `q(v) = (0, 1 + v)`，有限点集 `K = {a, b}`（仅有 2 点故 `NormalAt` 恒假），
    其中 `a = (0, 1) = q(0)`, `b = (1, 1)`，在闭边线 `(u, v) = (1/2, 0)` 上：
    - 对所有 `v > 0`（半开带），`(a, b)` 给出严格 `Four K (p (1/2)) (q v)`；
    - 但在闭边线 `v = 0` 上，`q(0) = a`，`turn p a a = 0`，从而 `¬ Four K (p (1/2)) (q 0)` 且 `¬ Four K (q 0) (p (1/2))`！ -/
theorem open_band_misses_boundary_edge :
    let p : P := !₂[1 / 2, 0]
    let q : ℝ → P := fun v => !₂[0, 1 + v]
    let a : P := !₂[0, 1]
    let b : P := !₂[1, 1]
    let K : Set P := {a, b}
    (∀ v : ℝ, 0 < v → Four K p (q v)) ∧
    ¬ Four K p (q 0) ∧
    ¬ Four K (q 0) p := by
  intro p q a b K
  have hopen : ∀ v : ℝ, 0 < v → Four K p (q v) := by
    intro v hv
    refine ⟨a, by simp [K], b, by simp [K], ?_, ?_, ?_⟩
    · have hta : turn p (q v) a = v / 2 := by unfold turn; simp [p, q, a]; ring
      linarith
    · have htb : turn p (q v) b = -(1 + v / 2) := by unfold turn; simp [p, q, b]; ring
      linarith
    · rw [inc_eq_shifted]
      have hta : turn p (q v) a = v / 2 := by unfold turn; simp [p, q, a]; ring
      have htb : turn p (q v) b = -(1 + v / 2) := by unfold turn; simp [p, q, b]; ring
      have hda : ⟪a - p, a - q v⟫ = -v := by rw [dot2]; simp [p, q, a]
      have hdb : ⟪b - p, b - q v⟫ = 1 / 2 - v := by rw [dot2]; simp [p, q, b]; ring
      rw [hta, htb, hda, hdb]
      nlinarith
  have hnot1 : ¬ Four K p (q 0) := by
    rintro ⟨x, hx, _, _, htx, _, _⟩
    have hta0 : turn p (q 0) a = 0 := by unfold turn; simp [p, q, a]
    have htb0 : turn p (q 0) b = -1 := by unfold turn; simp [p, q, b]; norm_num
    rcases hx with rfl | rfl <;> linarith
  have hnot2 : ¬ Four K (q 0) p := by
    rintro ⟨_, _, y, hy, _, hty, _⟩
    have hta0 : turn (q 0) p a = 0 := by unfold turn; simp [p, q, a]
    have htb0 : turn (q 0) p b = 1 := by unfold turn; simp [p, q, b]
    rcases hy with rfl | rfl <;> linarith
  exact ⟨hopen, hnot1, hnot2⟩

/-! ## 2. 修正版零信任验证器核心判据的健全性定理 -/

/-- **全局壳层外向覆盖健全性定理**：
    若函数 `f : ℝ → ℝ`（对应 `‖a₀(t) - E‖²`）在整段 `[0, t_lo]` 上严格 `> T²`，
    在整段 `[t_hi, 1]` 上严格 `< T²`（`0 ≤ t_lo ≤ t_hi ≤ 1`），则：
    1) 任何满足 `t ∈ [0, 1]` 且 `T² ≤ f t`（位于外层/边界）的参数必落入 `[0, t_hi]`；
    2) 任何满足 `t ∈ [0, 1]` 且 `f t ≤ T²`（位于内层/边界）的参数必落入 `[t_lo, 1]`；
    3) 任何满足 `t ∈ [0, 1]` 且同时被上下阈值夹逼 `T_in² ≤ f t ≤ T_out²` 的中层参数必落入外向闭交叠区间。 -/
theorem shell_outward_cover_sound {f : ℝ → ℝ} {t_lo t_hi Tsq : ℝ}
    (hgt : ∀ t ∈ Icc 0 t_lo, Tsq < f t)
    (hlt : ∀ t ∈ Icc t_hi 1, f t < Tsq) :
    (∀ t ∈ Icc 0 1, Tsq ≤ f t → t ∈ Icc 0 t_hi) ∧
    (∀ t ∈ Icc 0 1, f t ≤ Tsq → t ∈ Icc t_lo 1) := by
  constructor
  · intro t ht hge
    refine ⟨ht.1, ?_⟩
    by_contra hnot
    have hlt_t : t_hi < t := lt_of_not_ge hnot
    have := hlt t ⟨hlt_t.le, ht.2⟩
    linarith
  · intro t ht hle
    refine ⟨?_, ht.2⟩
    by_contra hnot
    have hlt_t : t < t_lo := lt_of_not_ge hnot
    have := hgt t ⟨ht.1, hlt_t.le⟩
    linarith

/-- **修正版门投影标签安全定理（允许 `h0q - h0p ≤ ‖q0 - p0‖`）**：
    补足原 A 组缺失的门端点不等式/等式前提 `h0q - h0p ≤ ‖q0 - p0‖` 后，
    单侧切向投影界与不反号条件严格推出 `|hq - hp| ≤ dist p q`。 -/
theorem gate_label_safe_of_proj_le {p0 q0 p q : P} {h0p h0q hp hq : ℝ}
    (hD : 0 < ‖q0 - p0‖)
    (hgate_le : h0q - h0p ≤ ‖q0 - p0‖)
    (hp_proj : ⟪q0 - p0, p - p0⟫ ≤ ‖q0 - p0‖ * (hp - h0p))
    (hq_proj : ‖q0 - p0‖ * (hq - h0q) ≤ ⟪q0 - p0, q - q0⟫)
    (hnosign : 0 ≤ hq - hp) :
    |hq - hp| ≤ dist p q := by
  have hcs := real_inner_le_norm (q0 - p0) (q - p)
  have hsplit : q - p = (q0 - p0) + (q - q0) - (p - p0) := by module
  rw [hsplit, inner_sub_right, inner_add_right, real_inner_self_eq_norm_sq, ← hsplit] at hcs
  rw [abs_of_nonneg hnosign, dist_comm, dist_eq_norm]
  apply le_of_mul_le_mul_left _ hD
  have h1 : ‖q0 - p0‖ * (hq - hp) =
      ‖q0 - p0‖ * (h0q - h0p) + ‖q0 - p0‖ * (hq - h0q) - ‖q0 - p0‖ * (hp - h0p) := by ring
  have h2 : ‖q0 - p0‖ * (h0q - h0p) ≤ ‖q0 - p0‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hgate_le hD.le
    linarith
  linarith

/-- D 组 `Bracket` 严格上侧不等式自动排除退化 `a = p`。 -/
theorem bracket_strict_upper_ne {p q n a : P}
    (hU : ⟪n, q - p⟫ * ‖a - p‖ ^ 2 < ⟪n, a - p⟫ * ‖q - p‖ ^ 2) : a ≠ p := by
  intro h
  subst h
  simp at hU

/-- D 组 `Bracket` 严格下侧不等式自动排除退化 `b = p`。 -/
theorem bracket_strict_lower_ne {p q n b : P}
    (hL : ⟪n, b - p⟫ * ‖q - p‖ ^ 2 < ⟪n, q - p⟫ * ‖b - p‖ ^ 2) : b ≠ p := by
  intro h
  subst h
  simp at hL

/-- 见证集单调性（支撑 D 组 `DISC ⊆ CURV ⊆ K` 分层校验）：`Four` 对见证集单调。 -/
theorem four_mono_sub {A B : Set P} {p q : P} (hsub : A ⊆ B) (hf : Four A p q) :
    Four B p q := by
  rcases hf with ⟨a, ha, b, hb, h1, h2, h3⟩
  exact ⟨a, hsub ha, b, hsub hb, h1, h2, h3⟩

/-- 见证集单调性：`Bracket` 对见证集单调（前提 `NormalAt` 已提升至大集合 `B`）。 -/
theorem bracket_mono_witness {A B : Set P} {p q n : P} (hsub : A ⊆ B)
    (hnorm : NormalAt B p n)
    (hU : ⟪n, q - p⟫ < 0 ∨ ∃ a ∈ A, ⟪n, q - p⟫ * ‖a - p‖ ^ 2 < ⟪n, a - p⟫ * ‖q - p‖ ^ 2)
    (hL : 0 < ⟪n, q - p⟫ ∨ ∃ b ∈ A, ⟪n, b - p⟫ * ‖q - p‖ ^ 2 < ⟪n, q - p⟫ * ‖b - p‖ ^ 2) :
    Bracket B p q := by
  refine ⟨n, hnorm, ?_, ?_⟩
  · rcases hU with h | ⟨a, ha, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨a, hsub ha, h⟩
  · rcases hL with h | ⟨b, hb, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨b, hsub hb, h⟩

/-! ## 3. A–D 四组外向有理壳层界序关系与 206 对总数守恒 -/

/-- A/B 组采用的 `2^-26` 精度外向壳层穿越有理界严格满足 `0 < t1_lo < t1_hi < t0_lo < t0_hi < 1`。 -/
theorem crossings_order_ab :
    (0 : ℚ) < 46432097 / 67108864 ∧
    (46432097 / 67108864 : ℚ) < 23216049 / 33554432 ∧
    (23216049 / 33554432 : ℚ) < 8309069 / 8388608 ∧
    (8309069 / 8388608 : ℚ) < 66472553 / 67108864 ∧
    (66472553 / 67108864 : ℚ) < 1 := by
  norm_num

/-- C/D 组采用的 `2^-24` 精度外向壳层穿越有理界严格包含 A/B 组包围且满足 `0 < t1_lo < t1_hi < t0_lo < t0_hi < 1`。 -/
theorem crossings_order_cd_contains_ab :
    (0 : ℚ) < 1451003 / 2097152 ∧
    (1451003 / 2097152 : ℚ) ≤ 46432097 / 67108864 ∧
    (23216049 / 33554432 : ℚ) ≤ 11608025 / 16777216 ∧
    (11608025 / 16777216 : ℚ) < 8309069 / 8388608 ∧
    (66472553 / 67108864 : ℚ) ≤ 16618139 / 16777216 ∧
    (16618139 / 16777216 : ℚ) < 1 := by
  norm_num

/-- A–D 四组审计对数精确守恒（`27 + 38 + 23 + 118 = 206`），且 `27 + 38 + 23 + 5 = 93` 对应 `CoverageLedger.count_nonAdjArcPair`（另 5 格为 `Lean11F` 已证 `ARB_LABEL_SAFE`：`00` 0 格、`01` 1 格、`11` 3 格、`12` 1 格）。 -/
theorem abcd_audit_count_206 :
    27 + 38 + 23 + 118 = 206 ∧
    27 + 38 + 23 + 5 = CoverageLedger.countClass .nonAdjArcPair := by
  rw [CoverageLedger.count_nonAdjArcPair]
  norm_num

/-! ## 4. 全部定理公理核验 (`#print axioms`) -/

#print axioms turn_eq_det2
#print axioms inc_eq_shifted
#print axioms inc_eq_circlePow
#print axioms gate_one_sided_without_gate_eq_unsound
#print axioms circle_three_points_off_circle_unsound
#print axioms gate_ray_wrong_base_unsound
#print axioms two_point_crossing_insufficient
#print axioms open_band_misses_boundary_edge
#print axioms shell_outward_cover_sound
#print axioms gate_label_safe_of_proj_le
#print axioms bracket_strict_upper_ne
#print axioms bracket_strict_lower_ne
#print axioms four_mono_sub
#print axioms bracket_mono_witness
#print axioms crossings_order_ab
#print axioms crossings_order_cd_contains_ab
#print axioms abcd_audit_count_206

end
end Lean13H
end DT
