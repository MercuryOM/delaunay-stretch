import Lean17Q
import BarrierCert

/-!
# Lean18N：`#348`（`t1 × t2`）`diagS0` 缺失函数界的 Lean 4 内核单证书闭合

独立命名空间：`DT.Lean18N`
唯一写入目录：`scratch/Lean18N`

本文件继续 `Lean17Q.md` 所定位的 `#348` 首个缺失函数界（`BarrierCert` 仅给出
`barrierP g < S.x g ≤ x₀`，中点宽度 `> 0.28`，而 `diagS0` 容许半宽 `5.53e-5`），
在 Lean 4 内核中（零 `sorry`、零 `admit`、零 `native_decide`、零自定义公理、
不重复 `#49` `root(table)` 选根与 `#378` `W` 管内 Lipschitz）：
1. 证明高阶初等三角 Maclaurin 界与中点 6/5 阶和差角包络；
2. 证明精确 Dottie 根 `X ∈ [73908513/10⁸, 73908514/10⁸]` 与
   中央初值 `x₀ ∈ [87683692/10⁸, 87683693/10⁸]`；
3. 由 `S.rail 1 (-X) = centralC X ∧ S.rail (-1) (-X) = centralZ` 自动反推
   `S.r (-X) = X / S.x (-X)` 与 `S.O (-X) = (sin X - S.r (-X) * √(1 - S.x(-X)²)) • eVec (-X)`；
4. 证明 1D Peano/Müller 微分不等式比较定理与无需 `W` Lipschitz 的 `R0 = N0 / D0` 初等 MVT 界；
5. 内核 `by decide` 核验全部 **82 条**两段（`L: [-0.7390852, -0.511]`、`R: [-0.511, -0.2839076]`）
   纯整数单区间 Bernstein 证书；
6. 导出 `x, r, O_x, O_y` 的紧区间定量包络（`x` 宽 `≤ 2.3e-6`，较 `BarrierCert` 的 `0.28` 收紧逾 12 万倍），
   用和差角公式（无需 `arcsin`）直接核验 `diagS0` 全部四枚有理包围盒成员条件，
   并端到端连接 `DT.Lean16J.global_central_stripData_wide`、`DT.Lean17Q.diagS0_check_true`、
   `DT.Lean17Q.four_Dg_iter_two` 与 `DT.Lean16H.cellOK_top_top_1d_edge_of_four`！

仍显式保留的外部参数与池归属前提（绝不伪称为无前提全证）：
- `U ∈ [15934986018/10¹⁰, 15934986019/10¹⁰]`（严格包含 `chart.py` 区间）；
- `G ∈ [-28390763/10⁸, -28390762/10⁸]`、`H ∈ [-39898727/10⁸, -39898726/10⁸]`
  （来自 `chart.py:root(table)` 的外部换向根包围，本组不重复 `#49` 选根）；
- `D.g.f^[2] a₀ ∈ rightPool D`、`D.g.f^[2] b₀ ∈ rightPool D` 与 `cellOK` 原有 1D/2D 接口前提。
-/

open Set Real Filter Topology
open scoped RealInnerProductSpace Classical

namespace DT
namespace Lean18N
noncomputable section

open DT.Lean16J
open DT.Lean16H
open DT.Lean17Q
open DT.Lean13K
open DT.CoverageLedger

/-! ## 1. 初等高阶三角 Maclaurin 界与中点 6/5 阶包络 -/

def cosLo10' (t : ℝ) : ℝ := 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800
def cosHi12' (t : ℝ) : ℝ := cosLo10' t + t ^ 12 / 479001600
def sinHi11' (t : ℝ) : ℝ := t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800
def sinLo11' (t : ℝ) : ℝ := t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880
def cosLo6' (t : ℝ) : ℝ := 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720
def cosHi8' (t : ℝ) : ℝ := cosLo6' t + t ^ 8 / 40320
def sinHi5' (t : ℝ) : ℝ := t - t ^ 3 / 6 + t ^ 5 / 120
def sinLo7' (t : ℝ) : ℝ := sinHi5' t - t ^ 7 / 5040

private theorem nn_of_d_nn {f f' : ℝ → ℝ} (h0 : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hp : ∀ x, 0 ≤ x → 0 ≤ f' x) : ∀ x, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  have hm : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun y _ => (hd y).continuousAt.continuousWithinAt)
    (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
    (fun y hy => by rw [(hd y).deriv]; exact hp y (interior_subset hy))
  linarith [hm (show (0 : ℝ) ∈ Ici 0 by simp) hx hx]

private theorem hpt (c : ℝ) (n : ℕ) (t : ℝ) : HasDerivAt (fun u : ℝ => u ^ n / c) ((n : ℝ) * t ^ (n - 1) / c) t :=
  (hasDerivAt_pow n t).div_const c

private theorem sin_le_1_nn {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have := nn_of_d_nn (f := fun t => t - Real.sin t) (f' := fun t => 1 - Real.cos t) (by simp)
    (fun t => (hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
    (fun t _ => by linarith [Real.cos_le_one t]) x hx; linarith

private theorem cos_ge_2_nn {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have := nn_of_d_nn (f := fun t => Real.cos t - (1 - t ^ 2 / 2)) (f' := fun t => t - Real.sin t) (by simp)
    (fun t => by
      have hd := (Real.hasDerivAt_cos t).sub ((hasDerivAt_const t (1 : ℝ)).sub (hpt 2 2 t))
      exact (show -Real.sin t - (0 - (2 : ℕ) * t ^ (2 - 1) / 2) = t - Real.sin t by norm_num; ring) ▸ hd)
    (fun t ht => by linarith [sin_le_1_nn ht]) x hx; linarith

private theorem sin_ge_3_nn {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have := nn_of_d_nn (f := fun t => Real.sin t - (t - t ^ 3 / 6)) (f' := fun t => Real.cos t - (1 - t ^ 2 / 2)) (by simp)
    (fun t => by
      have hd := (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).sub (hpt 6 3 t))
      exact (show Real.cos t - (1 - (3 : ℕ) * t ^ (3 - 1) / 6) = Real.cos t - (1 - t ^ 2 / 2) by norm_num; ring) ▸ hd)
    (fun t ht => by linarith [cos_ge_2_nn ht]) x hx; linarith

private theorem cos_le_4_nn {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have := nn_of_d_nn (f := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) (f' := fun t => Real.sin t - (t - t ^ 3 / 6)) (by simp)
    (fun t => by
      have hd := (((hasDerivAt_const t (1 : ℝ)).sub (hpt 2 2 t)).add (hpt 24 4 t)).sub (Real.hasDerivAt_cos t)
      exact (show (0 - (2 : ℕ) * t ^ (2 - 1) / 2 + (4 : ℕ) * t ^ (4 - 1) / 24) - -Real.sin t = Real.sin t - (t - t ^ 3 / 6) by norm_num; ring) ▸ hd)
    (fun t ht => by linarith [sin_ge_3_nn ht]) x hx; linarith

private theorem sin_le_5_nn {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ sinHi5' x := by
  have := nn_of_d_nn (f := fun t => sinHi5' t - Real.sin t) (f' := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) (by simp [sinHi5'])
    (fun t => by
      have hd := (((hasDerivAt_id t).sub (hpt 6 3 t)).add (hpt 120 5 t)).sub (Real.hasDerivAt_sin t)
      exact (show (1 - (3 : ℕ) * t ^ (3 - 1) / 6 + (5 : ℕ) * t ^ (5 - 1) / 120) - Real.cos t = 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t by norm_num; ring) ▸ hd)
    (fun t ht => by linarith [cos_le_4_nn ht]) x hx; linarith

private theorem cos_ge_6_nn {x : ℝ} (hx : 0 ≤ x) : cosLo6' x ≤ Real.cos x := by
  have := nn_of_d_nn (f := fun t => Real.cos t - cosLo6' t) (f' := fun t => sinHi5' t - Real.sin t) (by simp [cosLo6'])
    (fun t => by
      have hd := (Real.hasDerivAt_cos t).sub ((((hasDerivAt_const t (1 : ℝ)).sub (hpt 2 2 t)).add (hpt 24 4 t)).sub (hpt 720 6 t))
      exact (show -Real.sin t - (0 - (2 : ℕ) * t ^ (2 - 1) / 2 + (4 : ℕ) * t ^ (4 - 1) / 24 - (6 : ℕ) * t ^ (6 - 1) / 720) = sinHi5' t - Real.sin t by unfold sinHi5'; norm_num; ring) ▸ hd)
    (fun t ht => by linarith [sin_le_5_nn ht]) x hx; linarith

private theorem sin_ge_7_nn {x : ℝ} (hx : 0 ≤ x) : sinLo7' x ≤ Real.sin x := by
  have := nn_of_d_nn (f := fun t => Real.sin t - sinLo7' t) (f' := fun t => Real.cos t - cosLo6' t) (by simp [sinLo7', sinHi5'])
    (fun t => by
      have hd := (Real.hasDerivAt_sin t).sub ((((hasDerivAt_id t).sub (hpt 6 3 t)).add (hpt 120 5 t)).sub (hpt 5040 7 t))
      exact (show Real.cos t - (1 - (3 : ℕ) * t ^ (3 - 1) / 6 + (5 : ℕ) * t ^ (5 - 1) / 120 - (7 : ℕ) * t ^ (7 - 1) / 5040) = Real.cos t - cosLo6' t by unfold cosLo6'; norm_num; ring) ▸ hd)
    (fun t ht => by linarith [cos_ge_6_nn ht]) x hx; linarith

private theorem cos_le_8_nn {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ cosHi8' x := by
  have := nn_of_d_nn (f := fun t => cosHi8' t - Real.cos t) (f' := fun t => Real.sin t - sinLo7' t) (by simp [cosHi8', cosLo6'])
    (fun t => by
      have hd := (((((hasDerivAt_const t (1 : ℝ)).sub (hpt 2 2 t)).add (hpt 24 4 t)).sub (hpt 720 6 t)).add (hpt 40320 8 t)).sub (Real.hasDerivAt_cos t)
      exact (show (0 - (2 : ℕ) * t ^ (2 - 1) / 2 + (4 : ℕ) * t ^ (4 - 1) / 24 - (6 : ℕ) * t ^ (6 - 1) / 720 + (8 : ℕ) * t ^ (8 - 1) / 40320) - -Real.sin t = Real.sin t - sinLo7' t by unfold sinLo7' sinHi5'; norm_num; ring) ▸ hd)
    (fun t ht => by linarith [sin_ge_7_nn ht]) x hx; linarith

private theorem sin_le_9_nn {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ sinLo7' x + x ^ 9 / 362880 := by
  have := nn_of_d_nn (f := fun t => sinLo7' t + t ^ 9 / 362880 - Real.sin t) (f' := fun t => cosHi8' t - Real.cos t) (by simp [sinLo7', sinHi5'])
    (fun t => by
      have hd := (((((hasDerivAt_id t).sub (hpt 6 3 t)).add (hpt 120 5 t)).sub (hpt 5040 7 t)).add (hpt 362880 9 t)).sub (Real.hasDerivAt_sin t)
      exact (show (1 - (3 : ℕ) * t ^ (3 - 1) / 6 + (5 : ℕ) * t ^ (5 - 1) / 120 - (7 : ℕ) * t ^ (7 - 1) / 5040 + (9 : ℕ) * t ^ (9 - 1) / 362880) - Real.cos t = cosHi8' t - Real.cos t by unfold cosHi8' cosLo6'; norm_num; ring) ▸ hd)
    (fun t ht => by linarith [cos_le_8_nn ht]) x hx; linarith

private theorem cos_ge_10_nn {x : ℝ} (hx : 0 ≤ x) : cosLo10' x ≤ Real.cos x := by
  have := nn_of_d_nn (f := fun t => Real.cos t - cosLo10' t) (f' := fun t => sinLo7' t + t ^ 9 / 362880 - Real.sin t) (by simp [cosLo10'])
    (fun t => by
      have hd := (Real.hasDerivAt_cos t).sub ((((((hasDerivAt_const t (1 : ℝ)).sub (hpt 2 2 t)).add (hpt 24 4 t)).sub (hpt 720 6 t)).add (hpt 40320 8 t)).sub (hpt 3628800 10 t))
      exact (show -Real.sin t - (0 - (2 : ℕ) * t ^ (2 - 1) / 2 + (4 : ℕ) * t ^ (4 - 1) / 24 - (6 : ℕ) * t ^ (6 - 1) / 720 + (8 : ℕ) * t ^ (8 - 1) / 40320 - (10 : ℕ) * t ^ (10 - 1) / 3628800) = sinLo7' t + t ^ 9 / 362880 - Real.sin t by unfold sinLo7' sinHi5'; norm_num; ring) ▸ hd)
    (fun t ht => by linarith [sin_le_9_nn ht]) x hx; linarith

private theorem sin_ge_11_nn {x : ℝ} (hx : 0 ≤ x) : sinHi11' x ≤ Real.sin x := by
  have := nn_of_d_nn (f := fun t => Real.sin t - sinHi11' t) (f' := fun t => Real.cos t - cosLo10' t) (by simp [sinHi11'])
    (fun t => by
      have hd := (Real.hasDerivAt_sin t).sub ((((((hasDerivAt_id t).sub (hpt 6 3 t)).add (hpt 120 5 t)).sub (hpt 5040 7 t)).add (hpt 362880 9 t)).sub (hpt 39916800 11 t))
      exact (show Real.cos t - (1 - (3 : ℕ) * t ^ (3 - 1) / 6 + (5 : ℕ) * t ^ (5 - 1) / 120 - (7 : ℕ) * t ^ (7 - 1) / 5040 + (9 : ℕ) * t ^ (9 - 1) / 362880 - (11 : ℕ) * t ^ (11 - 1) / 39916800) = Real.cos t - cosLo10' t by unfold cosLo10'; norm_num; ring) ▸ hd)
    (fun t ht => by linarith [cos_ge_10_nn ht]) x hx; linarith

private theorem cos_le_12_nn {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ cosHi12' x := by
  have := nn_of_d_nn (f := fun t => cosHi12' t - Real.cos t) (f' := fun t => Real.sin t - sinHi11' t) (by simp [cosHi12', cosLo10'])
    (fun t => by
      have hd := (((((((hasDerivAt_const t (1 : ℝ)).sub (hpt 2 2 t)).add (hpt 24 4 t)).sub (hpt 720 6 t)).add (hpt 40320 8 t)).sub (hpt 3628800 10 t)).add (hpt 479001600 12 t)).sub (Real.hasDerivAt_cos t)
      exact (show (0 - (2 : ℕ) * t ^ (2 - 1) / 2 + (4 : ℕ) * t ^ (4 - 1) / 24 - (6 : ℕ) * t ^ (6 - 1) / 720 + (8 : ℕ) * t ^ (8 - 1) / 40320 - (10 : ℕ) * t ^ (10 - 1) / 3628800 + (12 : ℕ) * t ^ (12 - 1) / 479001600) - -Real.sin t = Real.sin t - sinHi11' t by unfold sinHi11'; norm_num; ring) ▸ hd)
    (fun t ht => by linarith [sin_ge_11_nn ht]) x hx; linarith

theorem cos_bounds_12 (t : ℝ) : cosLo10' t ≤ Real.cos t ∧ Real.cos t ≤ cosHi12' t := by
  rcases le_total 0 t with ht | ht
  · exact ⟨cos_ge_10_nn ht, cos_le_12_nn ht⟩
  · have h1 := cos_ge_10_nn (x := -t) (by linarith)
    have h2 := cos_le_12_nn (x := -t) (by linarith)
    rw [Real.cos_neg] at h1 h2
    have e1 : cosLo10' (-t) = cosLo10' t := by unfold cosLo10'; ring
    have e2 : cosHi12' (-t) = cosHi12' t := by unfold cosHi12' cosLo10'; ring
    exact ⟨e1 ▸ h1, e2 ▸ h2⟩

theorem sin_bounds_11_nn {t : ℝ} (ht : 0 ≤ t) : sinHi11' t ≤ Real.sin t ∧ Real.sin t ≤ sinLo11' t := by
  refine ⟨sin_ge_11_nn ht, ?_⟩
  have h := sin_le_9_nn ht
  have he : sinLo7' t + t ^ 9 / 362880 = sinLo11' t := by unfold sinLo7' sinHi5' sinLo11'; ring
  rwa [he] at h

theorem sin_bounds_11_np {t : ℝ} (ht : t ≤ 0) : sinLo11' t ≤ Real.sin t ∧ Real.sin t ≤ sinHi11' t := by
  have h := sin_bounds_11_nn (t := -t) (by linarith)
  rw [Real.sin_neg] at h
  have o1 : sinHi11' (-t) = -sinHi11' t := by unfold sinHi11'; ring
  have o2 : sinLo11' (-t) = -sinLo11' t := by unfold sinLo11'; ring
  rw [o1, o2] at h; exact ⟨by linarith, by linarith⟩

theorem cosLo6_err {d : ℝ} (hd : |d| ≤ 0.115) : |Real.cos d - cosLo6' d| ≤ 1e-12 := by
  have ha : |d| ^ 8 ≤ (0.115 : ℝ) ^ 8 := pow_le_pow_left₀ (abs_nonneg d) hd 8
  have hd8 : d ^ 8 = |d| ^ 8 := by rw [show d ^ 8 = (d ^ 2) ^ 4 by ring, show |d| ^ 8 = (|d| ^ 2) ^ 4 by ring, sq_abs]
  have hnn : ∀ t : ℝ, 0 ≤ t → cosLo6' t ≤ Real.cos t ∧ Real.cos t ≤ cosHi8' t := fun t ht => ⟨cos_ge_6_nn ht, cos_le_8_nn ht⟩
  have hb : cosLo6' d ≤ Real.cos d ∧ Real.cos d ≤ cosHi8' d := by
    rcases le_total 0 d with h | h
    · exact hnn d h
    · have hm := hnn (-d) (by linarith); rw [Real.cos_neg] at hm
      have e1 : cosLo6' (-d) = cosLo6' d := by unfold cosLo6'; ring
      have e2 : cosHi8' (-d) = cosHi8' d := by unfold cosHi8' cosLo6'; ring
      exact ⟨e1 ▸ hm.1, e2 ▸ hm.2⟩
  have hgap : cosHi8' d - cosLo6' d ≤ 1e-12 := by
    unfold cosHi8'; rw [hd8]; nlinarith [ha]
  rw [abs_le]; constructor <;> linarith

theorem sinHi5_err {d : ℝ} (hd : |d| ≤ 0.115) : |Real.sin d - sinHi5' d| ≤ 6e-11 := by
  have ha : |d| ^ 7 ≤ (0.115 : ℝ) ^ 7 := pow_le_pow_left₀ (abs_nonneg d) hd 7
  have hnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ sinHi5' t - Real.sin t ∧ sinHi5' t - Real.sin t ≤ t ^ 7 / 5040 := fun t ht =>
    ⟨by linarith [sin_le_5_nn ht], by have := sin_ge_7_nn ht; unfold sinLo7' at this; linarith⟩
  rcases le_total 0 d with h | h
  · have hm := hnn d h
    have hpow : d ^ 7 = |d| ^ 7 := by rw [abs_of_nonneg h]
    rw [abs_le]; constructor <;> linarith [hm.1, hm.2, hpow, ha]
  · have hm := hnn (-d) (by linarith)
    rw [Real.sin_neg] at hm
    have ho : sinHi5' (-d) = -sinHi5' d := by unfold sinHi5'; ring
    rw [ho] at hm
    have hpow : (-d) ^ 7 = |d| ^ 7 := by rw [abs_of_nonpos h]
    rw [abs_le]; constructor <;> linarith [hm.1, hm.2, hpow, ha]

theorem trig_midpoint_err {m d cm sm : ℝ} (hd : |d| ≤ 0.115)
    (hcm : |Real.cos m - cm| ≤ 5e-12) (hsm : |Real.sin m - sm| ≤ 5e-12)
    (hcm1 : |cm| ≤ 1) (hsm1 : |sm| ≤ 1) :
    |Real.cos (m + d) - (cm * cosLo6' d - sm * sinHi5' d)| ≤ 2e-10 ∧
    |Real.sin (m + d) - (sm * cosLo6' d + cm * sinHi5' d)| ≤ 2e-10 := by
  have hc := cosLo6_err hd
  have hs := sinHi5_err hd
  have hcb : |Real.cos d| ≤ 1 := Real.abs_cos_le_one d
  have hsb : |Real.sin d| ≤ 1 := Real.abs_sin_le_one d
  have hbnd : ∀ (u v u0 v0 : ℝ), |u - u0| ≤ 5e-12 → |u0| ≤ 1 → |v| ≤ 1 → ∀ e : ℝ, |v - v0| ≤ e →
      |u * v - u0 * v0| ≤ 5e-12 + e := fun u v u0 v0 hu hu0 hv e hvv => by
    have he : u * v - u0 * v0 = (u - u0) * v + u0 * (v - v0) := by ring
    rw [he]
    calc |(u - u0) * v + u0 * (v - v0)|
        ≤ |(u - u0) * v| + |u0 * (v - v0)| := abs_add_le _ _
      _ = |u - u0| * |v| + |u0| * |v - v0| := by rw [abs_mul, abs_mul]
      _ ≤ 5e-12 * 1 + 1 * e := add_le_add (mul_le_mul hu hv (abs_nonneg _) (by norm_num)) (mul_le_mul hu0 hvv (abs_nonneg _) (by norm_num))
      _ = 5e-12 + e := by ring
  have t1 := hbnd (Real.cos m) (Real.cos d) cm (cosLo6' d) hcm hcm1 hcb 1e-12 hc
  have t2 := hbnd (Real.sin m) (Real.sin d) sm (sinHi5' d) hsm hsm1 hsb 6e-11 hs
  have t3 := hbnd (Real.sin m) (Real.cos d) sm (cosLo6' d) hsm hsm1 hcb 1e-12 hc
  have t4 := hbnd (Real.cos m) (Real.sin d) cm (sinHi5' d) hcm hcm1 hsb 6e-11 hs
  constructor
  · rw [Real.cos_add]
    have he : Real.cos m * Real.cos d - Real.sin m * Real.sin d - (cm * cosLo6' d - sm * sinHi5' d) =
        (Real.cos m * Real.cos d - cm * cosLo6' d) - (Real.sin m * Real.sin d - sm * sinHi5' d) := by ring
    rw [he]; linarith [abs_sub (Real.cos m * Real.cos d - cm * cosLo6' d) (Real.sin m * Real.sin d - sm * sinHi5' d)]
  · rw [Real.sin_add]
    have he : Real.sin m * Real.cos d + Real.cos m * Real.sin d - (sm * cosLo6' d + cm * sinHi5' d) =
        (Real.sin m * Real.cos d - sm * cosLo6' d) + (Real.cos m * Real.sin d - cm * sinHi5' d) := by ring
    rw [he]; linarith [abs_add_le (Real.sin m * Real.cos d - sm * cosLo6' d) (Real.cos m * Real.sin d - cm * sinHi5' d)]

/-! ## 2. 精确参数定位（`X`, `x₀`）与从 `StripData.rail` 自动反推中央初值 -/

theorem dottie_X_sharp8 {X : ℝ} (hX : X ∈ Ioo (0 : ℝ) 1) (hcosX : Real.cos X = X) :
    X ∈ Icc ((73908513 : ℝ) / 10 ^ 8) ((73908514 : ℝ) / 10 ^ 8) := by
  have hanti : StrictAntiOn (fun t : ℝ => Real.cos t - t) (Icc 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 1)
    · intro t _; exact ((Real.hasDerivAt_cos t).sub (hasDerivAt_id t)).continuousAt.continuousWithinAt
    · intro t ht
      rw [show deriv (fun u : ℝ => Real.cos u - u) t = -Real.sin t - 1 by simp]
      have ht' : t ∈ Ioo (0 : ℝ) 1 := by rwa [interior_Icc] at ht
      linarith [Real.sin_pos_of_pos_of_lt_pi ht'.1 (by linarith [ht'.2, Real.two_le_pi])]
  have hlo : (0 : ℝ) < Real.cos (73908513 / 10 ^ 8) - 73908513 / 10 ^ 8 := by
    have h1 := (cos_bounds_12 (73908513 / 10 ^ 8)).1
    have h2 : (73908513 : ℝ) / 10 ^ 8 < cosLo10' (73908513 / 10 ^ 8) := by unfold cosLo10'; norm_num
    linarith
  have hhi : Real.cos (73908514 / 10 ^ 8) - 73908514 / 10 ^ 8 < 0 := by
    have h1 := (cos_bounds_12 (73908514 / 10 ^ 8)).2
    have h2 : cosHi12' (73908514 / 10 ^ 8) < (73908514 : ℝ) / 10 ^ 8 := by unfold cosHi12' cosLo10'; norm_num
    linarith
  have h0 : Real.cos X - X = 0 := sub_eq_zero.mpr hcosX
  constructor
  · by_contra h; push Not at h
    linarith [hanti.antitoneOn ⟨hX.1.le, hX.2.le⟩ ⟨by norm_num, by norm_num⟩ h.le]
  · by_contra h; push Not at h
    linarith [hanti.antitoneOn ⟨by norm_num, by norm_num⟩ ⟨hX.1.le, hX.2.le⟩ h.le]

theorem sin_X_sharp {X : ℝ} (hX : X ∈ Icc ((73908513 : ℝ) / 10 ^ 8) ((73908514 : ℝ) / 10 ^ 8)) :
    Real.sin X ∈ Icc ((673612024 : ℝ) / 10 ^ 9) ((673612037 : ℝ) / 10 ^ 9) := by
  have hmono : MonotoneOn Real.sin (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact Real.continuous_sin.continuousOn
    · exact Real.differentiable_sin.differentiableOn
    · intro t ht; rw [Real.deriv_sin]
      have ht' : t ∈ Ioo (0 : ℝ) 1 := by rwa [interior_Icc] at ht
      exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht'.1, Real.two_le_pi], by linarith [ht'.2, Real.two_le_pi]⟩).le
  have h1 := hmono ⟨by norm_num, by norm_num⟩ ⟨by linarith [hX.1], by linarith [hX.2]⟩ hX.1
  have h2 := hmono ⟨by linarith [hX.1], by linarith [hX.2]⟩ ⟨by norm_num, by norm_num⟩ hX.2
  have l1 := (sin_bounds_11_nn (t := 73908513 / 10 ^ 8) (by norm_num)).1
  have l2 : (673612024 : ℝ) / 10 ^ 9 < sinHi11' (73908513 / 10 ^ 8) := by unfold sinHi11'; norm_num
  have u1 := (sin_bounds_11_nn (t := 73908514 / 10 ^ 8) (by norm_num)).2
  have u2 : sinLo11' (73908514 / 10 ^ 8) < (673612037 : ℝ) / 10 ^ 9 := by unfold sinLo11'; norm_num
  exact ⟨by linarith, by linarith⟩

theorem x0_sharp8 {U X x₀ : ℝ}
    (hU : U ∈ Icc ((15934986018 : ℝ) / 10 ^ 10) ((15934986019 : ℝ) / 10 ^ 10))
    (hX : X ∈ Ioo (0 : ℝ) 1) (hcosX : Real.cos X = X)
    (hx₀ : x₀ ∈ Ioo (0.875 : ℝ) 0.879)
    (heq : odeK0 U (-X) x₀ = U * Real.sin X - 1) :
    x₀ ∈ Icc ((87683691 : ℝ) / 10 ^ 8) ((87683694 : ℝ) / 10 ^ 8) := by
  have hXb := dottie_X_sharp8 hX hcosX
  have hsinX := sin_X_sharp hXb
  have hmono : StrictMonoOn (fun t : ℝ => odeK0 U (-X) t - (U * Real.sin X - 1)) (Icc 0.875 0.879) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0.875 0.879)
    · intro t ht; exact ((hasDerivAt_odeK0_x (by nlinarith [ht.1, ht.2])).sub_const _).continuousAt.continuousWithinAt
    · intro t ht
      have ht' : t ∈ Ioo (0.875 : ℝ) 0.879 := by rwa [interior_Icc] at ht
      have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2]
      rw [((hasDerivAt_odeK0_x h1t).sub_const _).deriv]
      unfold odeK0Dx odeDen; rw [Real.cos_neg, Real.sin_neg, hcosX]
      have hsq : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr h1t
      have hdpos : 0 < (1 - t ^ 2) ^ 2 * Real.sqrt (1 - t ^ 2) := mul_pos (pow_pos h1t 2) hsq
      have h3tx : (1.94 : ℝ) ≤ 3 * t * X := by nlinarith [ht'.1, hXb.1]
      have h1ts : (-0.16 : ℝ) ≤ (1 - t ^ 2) * (-Real.sin X) := by nlinarith [ht'.1, ht'.2, hsinX.2]
      have hprod : (1.59 * 1.78 : ℝ) ≤ U * (3 * t * X + (1 - t ^ 2) * (-Real.sin X)) := mul_le_mul (by linarith [hU.1]) (by linarith) (by norm_num) (by linarith [hU.1])
      have hden_neg : 1 + 2 * t ^ 2 - U * (3 * t * X + (1 - t ^ 2) * (-Real.sin X)) < 0 := by nlinarith [ht'.1, ht'.2, hprod]
      exact div_pos (by nlinarith [ht'.1, hden_neg]) hdpos
  have h0 : odeK0 U (-X) x₀ - (U * Real.sin X - 1) = 0 := sub_eq_zero.mpr heq
  have hUpos : 0 < U := by linarith [hU.1]
  have hSpos : 0 < U * Real.sin X - 1 := by nlinarith [hU.1, hsinX.1]
  have hlo_val : odeK0 U (-X) (87683691 / 10 ^ 8) - (U * Real.sin X - 1) < 0 := by
    unfold odeK0; rw [Real.cos_neg, Real.sin_neg, hcosX]
    have h1t : (0 : ℝ) < 1 - (87683691 / 10 ^ 8) ^ 2 := by norm_num
    have hsq : 0 < Real.sqrt (1 - (87683691 / 10 ^ 8) ^ 2) := Real.sqrt_pos.mpr h1t
    have hsq_lo : (48078792 : ℝ) / 10 ^ 8 ≤ Real.sqrt (1 - (87683691 / 10 ^ 8) ^ 2) := Real.le_sqrt_of_sq_le (by norm_num)
    have h3_lo : ((48078792 : ℝ) / 10 ^ 8) ^ 3 ≤ Real.sqrt (1 - (87683691 / 10 ^ 8) ^ 2) ^ 3 := pow_le_pow_left₀ (by norm_num) hsq_lo 3
    have hrhs_lo : (U * Real.sin X - 1) * ((48078792 : ℝ) / 10 ^ 8) ^ 3 ≤ (U * Real.sin X - 1) * Real.sqrt (1 - (87683691 / 10 ^ 8) ^ 2) ^ 3 := mul_le_mul_of_nonneg_left h3_lo hSpos.le
    have hUX_hi : U * X ≤ ((15934986019 : ℝ) / 10 ^ 10) * ((73908514 : ℝ) / 10 ^ 8) := mul_le_mul hU.2 hXb.2 (by linarith [hXb.1]) (by norm_num)
    have hUs_lo : ((15934986018 : ℝ) / 10 ^ 10) * ((673612024 : ℝ) / 10 ^ 9) ≤ U * Real.sin X := mul_le_mul hU.1 hsinX.1 (by norm_num) (by linarith [hU.1])
    have hnum_lt : 1 - 2 * (87683691 / 10 ^ 8) ^ 2 + U * ((87683691 / 10 ^ 8) ^ 3 * X + (1 - (87683691 / 10 ^ 8) ^ 2) * (-Real.sin X)) <
        (U * Real.sin X - 1) * Real.sqrt (1 - (87683691 / 10 ^ 8) ^ 2) ^ 3 := by
      have hrew : 1 - 2 * (87683691 / 10 ^ 8) ^ 2 + U * ((87683691 / 10 ^ 8) ^ 3 * X + (1 - (87683691 / 10 ^ 8) ^ 2) * (-Real.sin X)) - (U * Real.sin X - 1) * ((48078792 : ℝ) / 10 ^ 8) ^ 3 =
          (1 - 2 * (87683691 / 10 ^ 8) ^ 2 + ((48078792 : ℝ) / 10 ^ 8) ^ 3) + (87683691 / 10 ^ 8) ^ 3 * (U * X) - (1 - (87683691 / 10 ^ 8) ^ 2 + ((48078792 : ℝ) / 10 ^ 8) ^ 3) * (U * Real.sin X) := by ring
      have hneg : (1 - 2 * (87683691 / 10 ^ 8) ^ 2 + ((48078792 : ℝ) / 10 ^ 8) ^ 3) + (87683691 / 10 ^ 8) ^ 3 * (U * X) - (1 - (87683691 / 10 ^ 8) ^ 2 + ((48078792 : ℝ) / 10 ^ 8) ^ 3) * (U * Real.sin X) < 0 := by
        linarith [mul_le_mul_of_nonneg_left hUX_hi (by norm_num : (0 : ℝ) ≤ (87683691 / 10 ^ 8) ^ 3), mul_le_mul_of_nonneg_left hUs_lo (by norm_num : (0 : ℝ) ≤ 1 - (87683691 / 10 ^ 8) ^ 2 + ((48078792 : ℝ) / 10 ^ 8) ^ 3)]
      linarith
    linarith [(div_lt_iff₀ (pow_pos hsq 3)).mpr hnum_lt]
  have hhi_val : 0 < odeK0 U (-X) (87683694 / 10 ^ 8) - (U * Real.sin X - 1) := by
    unfold odeK0; rw [Real.cos_neg, Real.sin_neg, hcosX]
    have h1t : (0 : ℝ) < 1 - (87683694 / 10 ^ 8) ^ 2 := by norm_num
    have hsq : 0 < Real.sqrt (1 - (87683694 / 10 ^ 8) ^ 2) := Real.sqrt_pos.mpr h1t
    have hsq_hi : Real.sqrt (1 - (87683694 / 10 ^ 8) ^ 2) ≤ (48078788 : ℝ) / 10 ^ 8 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have h3_hi : Real.sqrt (1 - (87683694 / 10 ^ 8) ^ 2) ^ 3 ≤ ((48078788 : ℝ) / 10 ^ 8) ^ 3 := pow_le_pow_left₀ hsq.le hsq_hi 3
    have hrhs_hi : (U * Real.sin X - 1) * Real.sqrt (1 - (87683694 / 10 ^ 8) ^ 2) ^ 3 ≤ (U * Real.sin X - 1) * ((48078788 : ℝ) / 10 ^ 8) ^ 3 := mul_le_mul_of_nonneg_left h3_hi hSpos.le
    have hUX_lo : ((15934986018 : ℝ) / 10 ^ 10) * ((73908513 : ℝ) / 10 ^ 8) ≤ U * X := mul_le_mul hU.1 hXb.1 (by norm_num) (by linarith [hU.1])
    have hUs_hi : U * Real.sin X ≤ ((15934986019 : ℝ) / 10 ^ 10) * ((673612037 : ℝ) / 10 ^ 9) := mul_le_mul hU.2 hsinX.2 (by linarith [hsinX.1]) (by norm_num)
    have hnum_gt : (U * Real.sin X - 1) * Real.sqrt (1 - (87683694 / 10 ^ 8) ^ 2) ^ 3 <
        1 - 2 * (87683694 / 10 ^ 8) ^ 2 + U * ((87683694 / 10 ^ 8) ^ 3 * X + (1 - (87683694 / 10 ^ 8) ^ 2) * (-Real.sin X)) := by
      have hrew : 1 - 2 * (87683694 / 10 ^ 8) ^ 2 + U * ((87683694 / 10 ^ 8) ^ 3 * X + (1 - (87683694 / 10 ^ 8) ^ 2) * (-Real.sin X)) - (U * Real.sin X - 1) * ((48078788 : ℝ) / 10 ^ 8) ^ 3 =
          (1 - 2 * (87683694 / 10 ^ 8) ^ 2 + ((48078788 : ℝ) / 10 ^ 8) ^ 3) + (87683694 / 10 ^ 8) ^ 3 * (U * X) - (1 - (87683694 / 10 ^ 8) ^ 2 + ((48078788 : ℝ) / 10 ^ 8) ^ 3) * (U * Real.sin X) := by ring
      have hpos : 0 < (1 - 2 * (87683694 / 10 ^ 8) ^ 2 + ((48078788 : ℝ) / 10 ^ 8) ^ 3) + (87683694 / 10 ^ 8) ^ 3 * (U * X) - (1 - (87683694 / 10 ^ 8) ^ 2 + ((48078788 : ℝ) / 10 ^ 8) ^ 3) * (U * Real.sin X) := by
        linarith [mul_le_mul_of_nonneg_left hUX_lo (by norm_num : (0 : ℝ) ≤ (87683694 / 10 ^ 8) ^ 3), mul_le_mul_of_nonneg_left hUs_hi (by norm_num : (0 : ℝ) ≤ 1 - (87683694 / 10 ^ 8) ^ 2 + ((48078788 : ℝ) / 10 ^ 8) ^ 3)]
      linarith
    linarith [(lt_div_iff₀ (pow_pos hsq 3)).mpr hnum_gt]
  constructor
  · by_contra h; push Not at h
    linarith [hmono.monotoneOn ⟨hx₀.1.le, hx₀.2.le⟩ ⟨by norm_num, by norm_num⟩ h.le]
  · by_contra h; push Not at h
    linarith [hmono.monotoneOn ⟨by norm_num, by norm_num⟩ ⟨hx₀.1.le, hx₀.2.le⟩ h.le]

/-- 由 `S.rail 1 (-X) = centralC X` 与 `S.rail (-1) (-X) = centralZ` 直接反推 `S.r (-X)` 与 `S.O (-X)`。 -/
theorem central_init_from_rails (S : StripData) {X : ℝ}
    (hX_mem : -X ∈ Icc S.lo S.hi) (_hX_pos : 0 < X) (hcosX : Real.cos X = X)
    (htop : S.rail 1 (-X) = centralC X) (hbot : S.rail (-1) (-X) = centralZ) :
    S.r (-X) = X / S.x (-X) ∧
    S.O (-X) = (Real.sin X - S.r (-X) * Real.sqrt (1 - S.x (-X) ^ 2)) • eVec (-X) := by
  have hxpos : 0 < S.x (-X) := S.x_pos hX_mem
  have hx_mem_Icc : S.x (-X) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith [S.hx_hi (-X) hX_mem]⟩
  have hsub := S.rail_top_sub_bot hX_mem
  rw [htop, hbot] at hsub
  have hC_sub_Z : centralC X - centralZ = (2 * X) • normalVec (-X) := by
    apply PiLp.ext; intro i; fin_cases i
    · simp [centralC, centralZ, unitVec, normalVec, vec2, Real.cos_pi_div_two_sub, Real.sin_neg, Real.sin_two_mul, hcosX]; ring
    · simp [centralC, centralZ, unitVec, normalVec, vec2, Real.sin_pi_div_two_sub, Real.cos_neg, Real.cos_two_mul, hcosX]; ring
  rw [hC_sub_Z] at hsub
  have hnorm_ne : normalVec (-X) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : P => v 0 ^ 2 + v 1 ^ 2) h0
    simp [normalVec, vec2] at h1
  have hr_eq_prod : 2 * S.r (-X) * S.x (-X) = 2 * X := by
    have hd := sub_eq_zero.mpr hsub
    rw [← sub_smul] at hd
    rcases smul_eq_zero.mp hd with hsc | hvn
    · linarith
    · exact absurd hvn hnorm_ne
  have hr0 : S.r (-X) = X / S.x (-X) := by field_simp [hxpos.ne']; linarith
  refine ⟨hr0, ?_⟩
  have hadd : S.rail 1 (-X) + S.rail (-1) (-X) =
      (2 : ℝ) • S.O (-X) + (2 * S.r (-X) * Real.sqrt (1 - S.x (-X) ^ 2)) • eVec (-X) := by
    rw [S.rail_top_eq_stripTop (-X), S.rail_bot_eq_stripBot (-X)]
    apply PiLp.ext; intro i; fin_cases i
    · simp [stripTop, stripBot, unitVec, eVec, linVec2, vec2, e0, e1, Real.cos_add, Real.cos_sub, Real.cos_arcsin]; ring
    · simp [stripTop, stripBot, unitVec, eVec, linVec2, vec2, e0, e1, Real.sin_add, Real.sin_sub, Real.cos_arcsin]; ring
  rw [htop, hbot] at hadd
  have hC_add_Z : centralC X + centralZ = (2 * Real.sin X) • eVec (-X) := by
    apply PiLp.ext; intro i; fin_cases i
    · simp [centralC, centralZ, unitVec, eVec, linVec2, vec2, e0, e1, Real.cos_pi_div_two_sub, Real.cos_neg, Real.sin_two_mul]
    · simp [centralC, centralZ, unitVec, eVec, linVec2, vec2, e0, e1, Real.sin_pi_div_two_sub, Real.sin_neg, Real.cos_two_mul']; nlinarith [Real.sin_sq_add_cos_sq X]
  rw [hC_add_Z] at hadd
  apply PiLp.ext; intro i
  have hi := congrArg (fun v : P => v i) hadd
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
  linarith

/-! ## 3. 1D Peano/Müller 微分不等式比较定理与无需 `W` Lipschitz 的 `R0` 初等 MVT 界 -/

theorem le_of_strict_super {a b : ℝ} {f f' u u' : ℝ → ℝ}
    (hf : ∀ g ∈ Icc a b, HasDerivAt f (f' g) g)
    (hu : ∀ g ∈ Icc a b, HasDerivAt u (u' g) g)
    (hinit : f a ≤ u a)
    (hcmp : ∀ g ∈ Icc a b, f g = u g → f' g < u' g) :
    ∀ g ∈ Icc a b, f g ≤ u g := by
  intro g hg; by_contra hgt; push Not at hgt
  let S : Set ℝ := {t ∈ Icc a g | f t ≤ u t}
  have hSne : S.Nonempty := ⟨a, ⟨le_rfl, hg.1⟩, hinit⟩
  have hSbd : BddAbove S := ⟨g, fun _ ht => ht.1.2⟩
  set t₀ := sSup S
  have hfc : ContinuousOn f (Icc a g) := fun t ht => (hf t ⟨ht.1, ht.2.trans hg.2⟩).continuousAt.continuousWithinAt
  have huc : ContinuousOn u (Icc a g) := fun t ht => (hu t ⟨ht.1, ht.2.trans hg.2⟩).continuousAt.continuousWithinAt
  have hSclosed : IsClosed S := by
    have : S = (Icc a g) ∩ (fun t => f t - u t) ⁻¹' Iic 0 := by ext t; simp [S]
    rw [this]; exact (hfc.sub huc).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have ht₀_mem : t₀ ∈ S := hSclosed.csSup_mem hSne hSbd
  have ht₀_lt : t₀ < g := lt_of_le_of_ne ht₀_mem.1.2 (fun heq => by linarith [heq ▸ ht₀_mem.2])
  have ht₀_gt : ∀ t ∈ Ioo t₀ g, u t < f t := by
    intro t ht; by_contra hle; push Not at hle
    have hmem : t ∈ S := ⟨⟨ht₀_mem.1.1.trans ht.1.le, ht.2.le⟩, hle⟩
    have hle_sup : t ≤ t₀ := le_csSup hSbd hmem
    linarith [ht.1]
  have hfeq : f t₀ = u t₀ := by
    refine le_antisymm ht₀_mem.2 ?_
    have hcont : ContinuousAt (fun t => f t - u t) t₀ := (hf t₀ ⟨ht₀_mem.1.1, ht₀_mem.1.2.trans hg.2⟩).continuousAt.sub (hu t₀ ⟨ht₀_mem.1.1, ht₀_mem.1.2.trans hg.2⟩).continuousAt
    by_contra hlt; push Not at hlt
    have hnhds : ∀ᶠ t in 𝓝 t₀, f t - u t < 0 := hcont.eventually (gt_mem_nhds (by linarith))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
    let t₁ := t₀ + min (ε / 2) ((g - t₀) / 2)
    have ht₁_in : t₁ ∈ Ioo t₀ g := ⟨by dsimp [t₁]; linarith [lt_min (half_pos hε) (half_pos (sub_pos.mpr ht₀_lt))], by dsimp [t₁]; linarith [min_le_right (ε / 2) ((g - t₀) / 2)]⟩
    have ht₁_dist : dist t₁ t₀ < ε := by
      rw [Real.dist_eq, abs_of_pos (by linarith [ht₁_in.1])]; dsimp [t₁]; linarith [min_le_left (ε / 2) ((g - t₀) / 2)]
    linarith [hball ht₁_dist, ht₀_gt t₁ ht₁_in]
  have hd_neg : HasDerivAt (fun t => f t - u t) (f' t₀ - u' t₀) t₀ :=
    (hf t₀ ⟨ht₀_mem.1.1, ht₀_mem.1.2.trans hg.2⟩).sub (hu t₀ ⟨ht₀_mem.1.1, ht₀_mem.1.2.trans hg.2⟩)
  have hneg : f' t₀ - u' t₀ < 0 := by linarith [hcmp t₀ ⟨ht₀_mem.1.1, ht₀_mem.1.2.trans hg.2⟩ hfeq]
  have hslope := hd_neg.tendsto_slope_zero_right
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), h⁻¹ * ((f (t₀ + h) - u (t₀ + h)) - (f t₀ - u t₀)) < 0 :=
    hslope.eventually (gt_mem_nhds hneg)
  have hev2 : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < g - t₀ :=
    nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr ht₀_lt))
  have hev_all : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ h⁻¹ * ((f (t₀ + h) - u (t₀ + h)) - (f t₀ - u t₀)) < 0 ∧ h < g - t₀ :=
    Filter.Eventually.and self_mem_nhdsWithin (Filter.Eventually.and hev hev2)
  obtain ⟨h, hh_pos, hh_neg, hh_lt⟩ := hev_all.exists
  have hpos_diff : 0 < f (t₀ + h) - u (t₀ + h) := by linarith [ht₀_gt (t₀ + h) ⟨by linarith, by linarith⟩]
  have hmul_pos : 0 < h⁻¹ * ((f (t₀ + h) - u (t₀ + h)) - (f t₀ - u t₀)) := by
    rw [hfeq, sub_self, sub_zero]; exact mul_pos (inv_pos.mpr hh_pos) hpos_diff
  linarith

theorem ge_of_strict_sub {a b : ℝ} {f f' l l' : ℝ → ℝ}
    (hf : ∀ g ∈ Icc a b, HasDerivAt f (f' g) g)
    (hl : ∀ g ∈ Icc a b, HasDerivAt l (l' g) g)
    (hinit : l a ≤ f a)
    (hcmp : ∀ g ∈ Icc a b, f g = l g → l' g < f' g) :
    ∀ g ∈ Icc a b, l g ≤ f g := by
  have h := le_of_strict_super (f := fun g => -f g) (f' := fun g => -f' g)
    (u := fun g => -l g) (u' := fun g => -l' g)
    (fun g hg => (hf g hg).neg) (fun g hg => (hl g hg).neg)
    (by linarith) (fun g hg heq => by linarith [hcmp g hg (by linarith)])
  intro g hg; linarith [h g hg]

theorem integral_encl_seg {a b : ℝ} {f f' lo lo' hi hi' : ℝ → ℝ}
    (hf : ∀ g ∈ Icc a b, HasDerivAt f (f' g) g)
    (hlo : ∀ g ∈ Icc a b, HasDerivAt lo (lo' g) g)
    (hhi : ∀ g ∈ Icc a b, HasDerivAt hi (hi' g) g)
    (hi_init : lo a ≤ f a ∧ f a ≤ hi a)
    (hder : ∀ g ∈ Icc a b, lo' g ≤ f' g ∧ f' g ≤ hi' g) :
    ∀ g ∈ Icc a b, lo g ≤ f g ∧ f g ≤ hi g := by
  have hm1 : MonotoneOn (fun g => f g - lo g) (Icc a b) := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun g hg => ((hf g hg).sub (hlo g hg)).continuousAt.continuousWithinAt)
    (fun g hg => ((hf g (interior_subset hg)).sub (hlo g (interior_subset hg))).differentiableAt.differentiableWithinAt)
    (fun g hg => by have hd1 : HasDerivAt (fun t => f t - lo t) (f' g - lo' g) g := (hf g (interior_subset hg)).sub (hlo g (interior_subset hg)); rw [hd1.deriv]; linarith [(hder g (interior_subset hg)).1])
  have hm2 : MonotoneOn (fun g => hi g - f g) (Icc a b) := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun g hg => ((hhi g hg).sub (hf g hg)).continuousAt.continuousWithinAt)
    (fun g hg => ((hhi g (interior_subset hg)).sub (hf g (interior_subset hg))).differentiableAt.differentiableWithinAt)
    (fun g hg => by have hd2 : HasDerivAt (fun t => hi t - f t) (hi' g - f' g) g := (hhi g (interior_subset hg)).sub (hf g (interior_subset hg)); rw [hd2.deriv]; linarith [(hder g (interior_subset hg)).2])
  intro g hg
  exact ⟨by linarith [hm1 ⟨le_rfl, hg.1.trans hg.2⟩ hg hg.1, hi_init.1],
         by linarith [hm2 ⟨le_rfl, hg.1.trans hg.2⟩ hg hg.1, hi_init.2]⟩

/-- 精确 `R0` 分子分母多项式：`R0(U,g,x) = (1 + odeR U g x) / x = odeN0 / odeD0`。 -/
def odeN0 (U g x : ℝ) : ℝ := -(odeNum U g x + odeDen U g x)
def odeD0 (U g x : ℝ) : ℝ := x * (-odeDen U g x)

theorem one_add_odeR_div_x (U g x : ℝ) (hx : x ≠ 0) (hd : odeDen U g x ≠ 0) :
    (1 + odeR U g x) / x = odeN0 U g x / odeD0 U g x := by
  unfold odeR odeN0 odeD0; field_simp [hx, hd]; ring

/-- **无需 `W` Lipschitz 的初等 MVT 界**：在分段域 `L`/`R` 上直接证
    `|r0 * ∂D0/∂x - ∂N0/∂x| ≤ 8`，从而将 `R0` 比较从 `[px-dx, px+dx]` 缩至中心 `px`。 -/
theorem r0_mvt_bound {U g p x r0 δ : ℝ}
    (hU : U ∈ Icc (1.59 : ℝ) 1.60)
    (hseg : (Real.cos g ∈ Icc (0.73 : ℝ) 0.88 ∧ Real.sin g ∈ Icc (-0.68 : ℝ) (-0.48) ∧
             p ∈ Icc (0.70 : ℝ) 0.89 ∧ x ∈ Icc (0.70 : ℝ) 0.89) ∨
            (Real.cos g ∈ Icc (0.87 : ℝ) 0.97 ∧ Real.sin g ∈ Icc (-0.49 : ℝ) (-0.27) ∧
             p ∈ Icc (0.55 : ℝ) 0.72 ∧ x ∈ Icc (0.55 : ℝ) 0.72))
    (hr0 : r0 ∈ Icc (0 : ℝ) 1) (hpx : |x - p| ≤ δ) :
    |(r0 * odeD0 U g x - odeN0 U g x) - (r0 * odeD0 U g p - odeN0 U g p)| ≤ 8 * δ := by
  let F : ℝ → ℝ := fun t => r0 * odeD0 U g t - odeN0 U g t
  let F' : ℝ → ℝ := fun t =>
    r0 * ((-odeDen U g t) + t * (3 * U * Real.cos g - 2 * U * t * Real.sin g - 4 * t)) -
    (U * (4 - 3 * t ^ 2) * Real.cos g - 4 * U * t * Real.sin g - 2 * t)
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (F' t) t := fun t => by
    have hdN : HasDerivAt (fun u => odeN0 U g u) (U * (4 - 3 * t ^ 2) * Real.cos g - 4 * U * t * Real.sin g - 2 * t) t := by
      have h1 := ((hasDerivAt_id t).const_mul (4 * U * Real.cos g)).sub ((hasDerivAt_pow 3 t).const_mul (U * Real.cos g))
      have h2 := (hasDerivAt_const t (2 * U * Real.sin g)).sub ((hasDerivAt_pow 2 t).const_mul (2 * U * Real.sin g))
      have h3 := (hasDerivAt_const t (2 : ℝ)).add (hasDerivAt_pow 2 t)
      have h := (h1.add h2).sub h3
      have hfun : (fun u => (4 * U * Real.cos g * u - U * Real.cos g * u ^ 3) + (2 * U * Real.sin g - 2 * U * Real.sin g * u ^ 2) - (2 + u ^ 2)) = fun u => odeN0 U g u := by
        funext u; unfold odeN0; rw [odeNum_add_odeDen]; ring
      have hdval : (4 * U * Real.cos g * 1 - U * Real.cos g * ((3 : ℕ) * t ^ (3 - 1))) + (0 - 2 * U * Real.sin g * ((2 : ℕ) * t ^ (2 - 1))) - (0 + (2 : ℕ) * t ^ (2 - 1)) = U * (4 - 3 * t ^ 2) * Real.cos g - 4 * U * t * Real.sin g - 2 * t := by norm_num; ring
      have h' : HasDerivAt (fun u => (4 * U * Real.cos g * u - U * Real.cos g * u ^ 3) + (2 * U * Real.sin g - 2 * U * Real.sin g * u ^ 2) - (2 + u ^ 2)) (U * (4 - 3 * t ^ 2) * Real.cos g - 4 * U * t * Real.sin g - 2 * t) t := hdval ▸ h
      exact hfun ▸ h'
    have hdD : HasDerivAt (fun u => odeD0 U g u) ((-odeDen U g t) + t * (3 * U * Real.cos g - 2 * U * t * Real.sin g - 4 * t)) t := by
      have h1 := (hasDerivAt_odeDen_x U g t).neg
      have hmul := (hasDerivAt_id t).mul h1
      have hfun : (fun u => id u * (-odeDen U g u)) = fun u => odeD0 U g u := rfl
      have hdval : 1 * (-odeDen U g t) + id t * (-(4 * t - U * (3 * Real.cos g - 2 * t * Real.sin g))) = (-odeDen U g t) + t * (3 * U * Real.cos g - 2 * U * t * Real.sin g - 4 * t) := by dsimp [id]; ring
      exact hfun ▸ hdval ▸ hmul
    exact (hdD.const_mul r0).sub hdN
  have hF'_bound : ∀ t : ℝ, t ∈ Icc (min x p) (max x p) → |F' t| ≤ 8 := by
    intro t ht
    rcases hseg with ⟨hcg, hsg, hp, hx⟩ | ⟨hcg, hsg, hp, hx⟩
    · have ht' : t ∈ Icc (0.70 : ℝ) 0.89 := ⟨le_trans (le_min hx.1 hp.1) ht.1, le_trans ht.2 (max_le hx.2 hp.2)⟩
      have ht2_lo : (0.49 : ℝ) ≤ t ^ 2 := by nlinarith [ht'.1]
      have ht2_hi : t ^ 2 ≤ (0.7921 : ℝ) := by nlinarith [ht'.1, ht'.2]
      have hUt1 : (1.59 * 0.70 : ℝ) ≤ U * t := mul_le_mul hU.1 ht'.1 (by norm_num) (by linarith [hU.1])
      have hUt2 : U * t ≤ (1.60 * 0.89 : ℝ) := mul_le_mul hU.2 ht'.2 (by linarith [ht'.1]) (by norm_num)
      have hd_b : odeDen U g t ∈ Icc (-1.7 : ℝ) 0.8 := by
        unfold odeDen
        have h3l : (1.53 : ℝ) ≤ 3 * t * Real.cos g := by nlinarith [mul_le_mul ht'.1 hcg.1 (by norm_num) (by linarith [ht'.1])]
        have h3u : 3 * t * Real.cos g ≤ (2.35 : ℝ) := by nlinarith [mul_le_mul ht'.2 hcg.2 (by linarith [hcg.1]) (by norm_num)]
        have h1tl : (-0.35 : ℝ) ≤ (1 - t ^ 2) * Real.sin g := by nlinarith [mul_le_mul_of_nonneg_left hsg.1 (by linarith : 0 ≤ 1 - t ^ 2), ht2_lo, hsg.1]
        have h1tu : (1 - t ^ 2) * Real.sin g ≤ (-0.09 : ℝ) := by nlinarith [mul_le_mul_of_nonneg_left hsg.2 (by linarith : 0 ≤ 1 - t ^ 2), ht2_hi, hsg.2]
        have hUl : (1.59 * 1.18 : ℝ) ≤ U * (3 * t * Real.cos g + (1 - t ^ 2) * Real.sin g) := mul_le_mul hU.1 (by linarith) (by norm_num) (by linarith [hU.1])
        have hUu : U * (3 * t * Real.cos g + (1 - t ^ 2) * Real.sin g) ≤ (1.60 * 2.26 : ℝ) := mul_le_mul hU.2 (by linarith) (by linarith) (by norm_num)
        constructor <;> linarith
      have hdN_b : U * (4 - 3 * t ^ 2) * Real.cos g - 4 * U * t * Real.sin g - 2 * t ∈ Icc (0 : ℝ) 7.5 := by
        have h4t : (1.6237 : ℝ) ≤ 4 - 3 * t ^ 2 ∧ 4 - 3 * t ^ 2 ≤ (2.53 : ℝ) := ⟨by linarith, by linarith⟩
        have ha1 : (1.59 * 1.6237 : ℝ) ≤ U * (4 - 3 * t ^ 2) := mul_le_mul hU.1 h4t.1 (by norm_num) (by linarith [hU.1])
        have ha2 : U * (4 - 3 * t ^ 2) ≤ (1.60 * 2.53 : ℝ) := mul_le_mul hU.2 h4t.2 (by linarith [h4t.1]) (by norm_num)
        have ha : U * (4 - 3 * t ^ 2) * Real.cos g ∈ Icc (1.8 : ℝ) 3.6 := ⟨by linarith [mul_le_mul ha1 hcg.1 (by norm_num) (by linarith)], by linarith [mul_le_mul ha2 hcg.2 (by linarith [hcg.1]) (by norm_num)]⟩
        have hb1 : (1.59 * 0.70 : ℝ) * 0.48 ≤ (U * t) * (-Real.sin g) := mul_le_mul hUt1 (by linarith [hsg.2]) (by norm_num) (by linarith)
        have hb2 : (U * t) * (-Real.sin g) ≤ (1.60 * 0.89 : ℝ) * 0.68 := mul_le_mul hUt2 (by linarith [hsg.1]) (by linarith [hsg.2]) (by norm_num)
        constructor <;> linarith [ha.1, ha.2, hb1, hb2, ht'.1, ht'.2]
      have hdD_b : (-odeDen U g t) + t * (3 * U * Real.cos g - 2 * U * t * Real.sin g - 4 * t) ∈ Icc (-0.5 : ℝ) 5.0 := by
        have ha1 : (4.77 : ℝ) * 0.73 ≤ (3 * U) * Real.cos g := mul_le_mul (by linarith [hU.1]) hcg.1 (by norm_num) (by linarith [hU.1])
        have ha2 : (3 * U) * Real.cos g ≤ (4.80 : ℝ) * 0.88 := mul_le_mul (by linarith [hU.2]) hcg.2 (by linarith [hcg.1]) (by norm_num)
        have hb1 : (1.59 * 0.70 : ℝ) * 0.48 ≤ (U * t) * (-Real.sin g) := mul_le_mul hUt1 (by linarith [hsg.2]) (by norm_num) (by linarith)
        have hb2 : (U * t) * (-Real.sin g) ≤ (1.60 * 0.89 : ℝ) * 0.68 := mul_le_mul hUt2 (by linarith [hsg.1]) (by linarith [hsg.2]) (by norm_num)
        have hc1 : (0.8 : ℝ) ≤ 3 * U * Real.cos g - 2 * U * t * Real.sin g - 4 * t := by linarith [ha1, hb1, ht'.2]
        have hc2 : 3 * U * Real.cos g - 2 * U * t * Real.sin g - 4 * t ≤ (3.6 : ℝ) := by linarith [ha2, hb2, ht'.1]
        have htc1 := mul_le_mul ht'.1 hc1 (by norm_num) (by linarith [ht'.1])
        have htc2 := mul_le_mul ht'.2 hc2 (by linarith [hc1]) (by norm_num)
        constructor <;> linarith [hd_b.1, hd_b.2, htc1, htc2]
      rw [abs_le]; dsimp [F']
      have hlo_p : (-0.5 : ℝ) ≤ r0 * ((-odeDen U g t) + t * (3 * U * Real.cos g - 2 * U * t * Real.sin g - 4 * t)) := by
        rcases le_or_gt 0 ((-odeDen U g t) + t * (3 * U * Real.cos g - 2 * U * t * Real.sin g - 4 * t)) with hp | hn
        · linarith [mul_nonneg hr0.1 hp]
        · linarith [mul_le_mul_of_nonpos_right hr0.2 hn.le, hdD_b.1]
      have hhi_p : r0 * ((-odeDen U g t) + t * (3 * U * Real.cos g - 2 * U * t * Real.sin g - 4 * t)) ≤ (5.0 : ℝ) := by
        rcases le_or_gt 0 ((-odeDen U g t) + t * (3 * U * Real.cos g - 2 * U * t * Real.sin g - 4 * t)) with hp | hn
        · linarith [mul_le_mul_of_nonneg_right hr0.2 hp, hdD_b.2]
        · linarith [mul_nonpos_of_nonneg_of_nonpos hr0.1 hn.le]
      constructor <;> linarith [hdN_b.1, hdN_b.2, hlo_p, hhi_p]
    · have ht' : t ∈ Icc (0.55 : ℝ) 0.72 := ⟨le_trans (le_min hx.1 hp.1) ht.1, le_trans ht.2 (max_le hx.2 hp.2)⟩
      have ht2_lo : (0.3025 : ℝ) ≤ t ^ 2 := by nlinarith [ht'.1]
      have ht2_hi : t ^ 2 ≤ (0.5184 : ℝ) := by nlinarith [ht'.1, ht'.2]
      have hUt1 : (1.59 * 0.55 : ℝ) ≤ U * t := mul_le_mul hU.1 ht'.1 (by norm_num) (by linarith [hU.1])
      have hUt2 : U * t ≤ (1.60 * 0.72 : ℝ) := mul_le_mul hU.2 ht'.2 (by linarith [ht'.1]) (by norm_num)
      have hd_b : odeDen U g t ∈ Icc (-1.6 : ℝ) 0.5 := by
        unfold odeDen
        have h3l : (1.43 : ℝ) ≤ 3 * t * Real.cos g := by nlinarith [mul_le_mul ht'.1 hcg.1 (by norm_num) (by linarith [ht'.1])]
        have h3u : 3 * t * Real.cos g ≤ (2.10 : ℝ) := by nlinarith [mul_le_mul ht'.2 hcg.2 (by linarith [hcg.1]) (by norm_num)]
        have h1tl : (-0.35 : ℝ) ≤ (1 - t ^ 2) * Real.sin g := by nlinarith [mul_le_mul_of_nonneg_left hsg.1 (by linarith : 0 ≤ 1 - t ^ 2), ht2_lo, hsg.1]
        have h1tu : (1 - t ^ 2) * Real.sin g ≤ (-0.12 : ℝ) := by nlinarith [mul_le_mul_of_nonneg_left hsg.2 (by linarith : 0 ≤ 1 - t ^ 2), ht2_hi, hsg.2]
        have hUl : (1.59 * 1.08 : ℝ) ≤ U * (3 * t * Real.cos g + (1 - t ^ 2) * Real.sin g) := mul_le_mul hU.1 (by linarith) (by norm_num) (by linarith [hU.1])
        have hUu : U * (3 * t * Real.cos g + (1 - t ^ 2) * Real.sin g) ≤ (1.60 * 1.98 : ℝ) := mul_le_mul hU.2 (by linarith) (by linarith) (by norm_num)
        constructor <;> linarith
      have hdN_b : U * (4 - 3 * t ^ 2) * Real.cos g - 4 * U * t * Real.sin g - 2 * t ∈ Icc (0 : ℝ) 7.5 := by
        have h4t : (2.4448 : ℝ) ≤ 4 - 3 * t ^ 2 ∧ 4 - 3 * t ^ 2 ≤ (3.0925 : ℝ) := ⟨by linarith, by linarith⟩
        have ha1 : (1.59 * 2.4448 : ℝ) ≤ U * (4 - 3 * t ^ 2) := mul_le_mul hU.1 h4t.1 (by norm_num) (by linarith [hU.1])
        have ha2 : U * (4 - 3 * t ^ 2) ≤ (1.60 * 3.0925 : ℝ) := mul_le_mul hU.2 h4t.2 (by linarith [h4t.1]) (by norm_num)
        have ha : U * (4 - 3 * t ^ 2) * Real.cos g ∈ Icc (3.3 : ℝ) 4.9 := ⟨by linarith [mul_le_mul ha1 hcg.1 (by norm_num) (by linarith)], by linarith [mul_le_mul ha2 hcg.2 (by linarith [hcg.1]) (by norm_num)]⟩
        have hb1 : (1.59 * 0.55 : ℝ) * 0.27 ≤ (U * t) * (-Real.sin g) := mul_le_mul hUt1 (by linarith [hsg.2]) (by norm_num) (by linarith)
        have hb2 : (U * t) * (-Real.sin g) ≤ (1.60 * 0.72 : ℝ) * 0.49 := mul_le_mul hUt2 (by linarith [hsg.1]) (by linarith [hsg.2]) (by norm_num)
        constructor <;> linarith [ha.1, ha.2, hb1, hb2, ht'.1, ht'.2]
      have hdD_b : (-odeDen U g t) + t * (3 * U * Real.cos g - 2 * U * t * Real.sin g - 4 * t) ∈ Icc (-0.5 : ℝ) 5.0 := by
        have ha1 : (4.77 : ℝ) * 0.87 ≤ (3 * U) * Real.cos g := mul_le_mul (by linarith [hU.1]) hcg.1 (by norm_num) (by linarith [hU.1])
        have ha2 : (3 * U) * Real.cos g ≤ (4.80 : ℝ) * 0.97 := mul_le_mul (by linarith [hU.2]) hcg.2 (by linarith [hcg.1]) (by norm_num)
        have hb1 : (1.59 * 0.55 : ℝ) * 0.27 ≤ (U * t) * (-Real.sin g) := mul_le_mul hUt1 (by linarith [hsg.2]) (by norm_num) (by linarith)
        have hb2 : (U * t) * (-Real.sin g) ≤ (1.60 * 0.72 : ℝ) * 0.49 := mul_le_mul hUt2 (by linarith [hsg.1]) (by linarith [hsg.2]) (by norm_num)
        have hc1 : (1.6 : ℝ) ≤ 3 * U * Real.cos g - 2 * U * t * Real.sin g - 4 * t := by linarith [ha1, hb1, ht'.2]
        have hc2 : 3 * U * Real.cos g - 2 * U * t * Real.sin g - 4 * t ≤ (3.7 : ℝ) := by linarith [ha2, hb2, ht'.1]
        have htc1 := mul_le_mul ht'.1 hc1 (by norm_num) (by linarith [ht'.1])
        have htc2 := mul_le_mul ht'.2 hc2 (by linarith [hc1]) (by norm_num)
        constructor <;> linarith [hd_b.1, hd_b.2, htc1, htc2]
      rw [abs_le]; dsimp [F']
      have hlo_p : (-0.5 : ℝ) ≤ r0 * ((-odeDen U g t) + t * (3 * U * Real.cos g - 2 * U * t * Real.sin g - 4 * t)) := by
        rcases le_or_gt 0 ((-odeDen U g t) + t * (3 * U * Real.cos g - 2 * U * t * Real.sin g - 4 * t)) with hp | hn
        · linarith [mul_nonneg hr0.1 hp]
        · linarith [mul_le_mul_of_nonpos_right hr0.2 hn.le, hdD_b.1]
      have hhi_p : r0 * ((-odeDen U g t) + t * (3 * U * Real.cos g - 2 * U * t * Real.sin g - 4 * t)) ≤ (5.0 : ℝ) := by
        rcases le_or_gt 0 ((-odeDen U g t) + t * (3 * U * Real.cos g - 2 * U * t * Real.sin g - 4 * t)) with hp | hn
        · linarith [mul_le_mul_of_nonneg_right hr0.2 hp, hdD_b.2]
        · linarith [mul_nonpos_of_nonneg_of_nonpos hr0.1 hn.le]
      constructor <;> linarith [hdN_b.1, hdN_b.2, hlo_p, hhi_p]
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := F) (f' := F') (s := Icc (min x p) (max x p)) (C := 8)
    (fun t _ => (hF_deriv t).hasDerivWithinAt)
    (fun t ht => by simpa [Real.norm_eq_abs] using hF'_bound t ht)
    (convex_Icc _ _) ⟨min_le_right x p, le_max_right x p⟩ ⟨min_le_left x p, le_max_left x p⟩
  simp only [Real.norm_eq_abs] at hlip
  exact le_trans hlip (mul_le_mul_of_nonneg_left hpx (by norm_num))

/-! ## 4. 纯整数 Bernstein 引擎（复用 `DT.Lean16J`） -/

def polyDerivVal : List Int → ℝ → ℝ
  | [], _ => 0
  | _ :: xs, s => polyEval xs s + s * polyDerivVal xs s

def polyDerivListAux : Nat → List Int → List Int
  | _, [] => []
  | k, a :: as => ((k : Int) * a) :: polyDerivListAux (k + 1) as

def polyDerivList : List Int → List Int
  | [] => []
  | _ :: as => polyDerivListAux 1 as

theorem hasDerivAt_polyEval (p : List Int) (s : ℝ) :
    HasDerivAt (fun t => polyEval p t) (polyDerivVal p s) s := by
  induction p with
  | nil => simpa [polyEval, polyDerivVal] using hasDerivAt_const s (0 : ℝ)
  | cons a as ih =>
    have h := (hasDerivAt_const s (a : ℝ)).add ((hasDerivAt_id s).mul ih)
    have hv : 0 + (1 * polyEval as s + s * polyDerivVal as s) = polyDerivVal (a :: as) s := by dsimp [polyDerivVal]; ring
    have hf : (fun t => (a : ℝ) + id t * polyEval as t) = fun t => polyEval (a :: as) t := by funext t; simp [polyEval]
    exact hf ▸ hv ▸ h

private theorem polyDerivVal_eq_aux (k : Nat) (p : List Int) (s : ℝ) :
    polyEval (polyDerivListAux k p) s = (k : ℝ) * polyEval p s + s * polyDerivVal p s := by
  induction p generalizing k with
  | nil => simp [polyDerivListAux, polyEval, polyDerivVal]
  | cons a as ih =>
    simp only [polyDerivListAux, polyEval, polyDerivVal, Int.cast_mul, Int.cast_natCast, ih (k + 1)]
    push_cast; ring

theorem polyDerivVal_eq_polyDerivList (p : List Int) (s : ℝ) :
    polyDerivVal p s = polyEval (polyDerivList p) s := by
  cases p with
  | nil => simp [polyDerivVal, polyDerivList, polyEval]
  | cons a as =>
    simp only [polyDerivVal, polyDerivList, polyDerivVal_eq_aux 1 as, Nat.cast_one, one_mul]

theorem hasDerivAt_qEval (q : QPoly) (s : ℝ) :
    HasDerivAt (fun t => qEval q t) (polyEval (polyDerivList q.num) s / (q.den : ℝ)) s := by
  unfold qEval
  rw [← polyDerivVal_eq_polyDerivList]
  exact (hasDerivAt_polyEval q.num s).div_const (q.den : ℝ)

theorem hasDerivAt_qComp (q : QPoly) (a h : ℝ) (_hh : h ≠ 0) (g : ℝ) :
    HasDerivAt (fun t => qEval q ((t - a) / h))
      (polyEval (polyDerivList q.num) ((g - a) / h) / ((q.den : ℝ) * h)) g := by
  have hs : HasDerivAt (fun t => (t - a) / h) (1 / h) g := ((hasDerivAt_id g).sub_const a).div_const h
  have hc := (hasDerivAt_qEval q ((g - a) / h)).comp g hs
  have hv : polyEval (polyDerivList q.num) ((g - a) / h) / (q.den : ℝ) * (1 / h) = polyEval (polyDerivList q.num) ((g - a) / h) / ((q.den : ℝ) * h) := by rw [div_mul_div_comm, mul_one]
  exact hv ▸ hc

theorem qEval_pos_of_scaled_cert {cs : List Int} {q : QPoly} {cden : Int} {s : ℝ}
    (hne : cs ≠ []) (hall : cs.all (fun x => decide (0 < x)) = true)
    (hcden : 0 < cden) (hqden : 0 < q.den)
    (heq : polyTrim (polyScale q.den (bernToPower cs)) = polyTrim (polyScale cden q.num))
    (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval q s := by
  have hb : 0 < polyEval (bernToPower cs) s := by
    rw [← evalBern_eq_polyEval_bernToPower]; exact evalBern_pos_of_all_pos hne hall hs
  have hqden_r : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast hqden
  have hcden_r : (0 : ℝ) < (cden : ℝ) := by exact_mod_cast hcden
  have h1 : 0 < polyEval (polyScale q.den (bernToPower cs)) s := by rw [polyEval_scale]; exact mul_pos hqden_r hb
  rw [← polyEval_trim (polyScale q.den (bernToPower cs)), heq, polyEval_trim, polyEval_scale] at h1
  exact div_pos (pos_of_mul_pos_right h1 hcden_r.le) hqden_r

def qN0 (U x c s : QPoly) : QPoly := qScale (-1) (qAdd (qNum U x c s) (qDen U x c s))
def qD0 (U x c s : QPoly) : QPoly := qMul x (qScale (-1) (qDen U x c s))
def qUlo : QPoly := qRat 15934986018 10000000000
def qUhi : QPoly := qRat 15934986019 10000000000
private theorem dp_int (n : Int) : 0 < (qInt n).den := by unfold qInt; norm_num
private theorem dp_rat (n d : Int) (hd : 0 < d) : 0 < (qRat n d).den := hd
private theorem dp_scale {k : Int} {a : QPoly} (ha : 0 < a.den) : 0 < (qScale k a).den := ha
private theorem dp_add {a b : QPoly} (ha : 0 < a.den) (hb : 0 < b.den) : 0 < (qAdd a b).den := Int.mul_pos ha hb
private theorem dp_sub {a b : QPoly} (ha : 0 < a.den) (hb : 0 < b.den) : 0 < (qSub a b).den := Int.mul_pos ha hb
private theorem dp_mul {a b : QPoly} (ha : 0 < a.den) (hb : 0 < b.den) : 0 < (qMul a b).den := Int.mul_pos ha hb
private theorem dp_qDen {U x c s : QPoly} (hU : 0 < U.den) (hx : 0 < x.den) (hc : 0 < c.den) (hs : 0 < s.den) : 0 < (qDen U x c s).den :=
  dp_sub (dp_add (dp_int 1) (dp_mul (dp_int 2) (dp_mul hx hx))) (dp_mul hU (dp_add (dp_mul (dp_int 3) (dp_mul hx hc)) (dp_mul (dp_sub (dp_int 1) (dp_mul hx hx)) hs)))
private theorem dp_qNum {U x c s : QPoly} (hU : 0 < U.den) (hx : 0 < x.den) (hc : 0 < c.den) (hs : 0 < s.den) : 0 < (qNum U x c s).den :=
  dp_mul (dp_sub (dp_int 1) (dp_mul hx hx)) (dp_sub (dp_int 1) (dp_mul hU (dp_add (dp_mul hx hc) hs)))
private theorem qE_den {U x c s : QPoly} (hU : 0 < U.den) (hx : 0 < x.den) (hc : 0 < c.den) (hs : 0 < s.den) (t : ℝ) :
    qEval (qDen U x c s) t = 1 + 2 * (qEval x t) ^ 2 - qEval U t * (3 * qEval x t * qEval c t + (1 - (qEval x t) ^ 2) * qEval s t) := by
  unfold qDen
  rw [qEval_sub (dp_add (dp_int 1) (dp_mul (dp_int 2) (dp_mul hx hx))) (dp_mul hU (dp_add (dp_mul (dp_int 3) (dp_mul hx hc)) (dp_mul (dp_sub (dp_int 1) (dp_mul hx hx)) hs))),
      qEval_add (dp_int 1) (dp_mul (dp_int 2) (dp_mul hx hx)), qEval_mul, qEval_mul, qEval_mul,
      qEval_add (dp_mul (dp_int 3) (dp_mul hx hc)) (dp_mul (dp_sub (dp_int 1) (dp_mul hx hx)) hs),
      qEval_mul, qEval_mul, qEval_mul, qEval_sub (dp_int 1) (dp_mul hx hx), qEval_mul, qEval_int, qEval_int, qEval_int]
  push_cast; ring
private theorem qE_num {U x c s : QPoly} (hU : 0 < U.den) (hx : 0 < x.den) (hc : 0 < c.den) (hs : 0 < s.den) (t : ℝ) :
    qEval (qNum U x c s) t = (1 - (qEval x t) ^ 2) * (1 - qEval U t * (qEval x t * qEval c t + qEval s t)) := by
  unfold qNum
  rw [qEval_mul, qEval_sub (dp_int 1) (dp_mul hx hx), qEval_mul,
      qEval_sub (dp_int 1) (dp_mul hU (dp_add (dp_mul hx hc) hs)),
      qEval_mul, qEval_add (dp_mul hx hc) hs, qEval_mul, qEval_int]
  push_cast; ring
private theorem qE_N0 {U x c s : QPoly} (hU : 0 < U.den) (hx : 0 < x.den) (hc : 0 < c.den) (hs : 0 < s.den) (t : ℝ) :
    qEval (qN0 U x c s) t = -(qEval (qNum U x c s) t + qEval (qDen U x c s) t) := by
  unfold qN0; rw [qEval_scale, qEval_add (dp_qNum hU hx hc hs) (dp_qDen hU hx hc hs)]; push_cast; ring
private theorem qE_D0 {U x c s : QPoly} (_hU : 0 < U.den) (_hx : 0 < x.den) (_hc : 0 < c.den) (_hs : 0 < s.den) (t : ℝ) :
    qEval (qD0 U x c s) t = qEval x t * (-qEval (qDen U x c s) t) := by
  unfold qD0; rw [qEval_mul, qEval_scale]; push_cast; ring

/-! ## 5. 两段（`L`/`R`）精确有理多项式与 82 条内核 Bernstein 证书 -/

def aL : ℝ := (-7390852 : ℝ) / 10000000
def bL : ℝ := (-511 : ℝ) / 1000
def hL : ℝ := bL - aL
def mL : ℝ := (aL + bL) / 2
def aR : ℝ := (-511 : ℝ) / 1000
def bR : ℝ := (-2839076 : ℝ) / 10000000
def hR : ℝ := bR - aR
def mR : ℝ := (aR + bR) / 2

/-! ### 段 `L` 多项式 -/
def px_L : QPoly := { num := [8768369752, -1757404641, 105204850, -9509713, 312795, 117189, -48482, 11340], den := 10000000000 }
def dx_L : QPoly := { num := [34, 100, 173, 11], den := 1000000000 }
def xLo_L : QPoly := { num := [8768369412, -1757405641, 105203120, -9509823, 312795, 117189, -48482, 11340], den := 10000000000 }
def xHi_L : QPoly := { num := [8768370092, -1757403641, 105206580, -9509603, 312795, 117189, -48482, 11340], den := 10000000000 }
def pr0_L : QPoly := { num := [261732120, 157667796, 14174005, 1950298, 497601, 96336], den := 1000000000 }
def dr0_L : QPoly := { num := [1418, 2700, 4671, 297], den := 1000000000 }
def r0Lo_L : QPoly := { num := [261730702, 157665096, 14169334, 1950001, 497601, 96336], den := 1000000000 }
def r0Hi_L : QPoly := { num := [261733538, 157670496, 14178676, 1950595, 497601, 96336], den := 1000000000 }
def pr_L : QPoly := { num := [8428992051, -503187326, -136541203, -336759, 714049, -85874, 1618], den := 10000000000 }
def dr_L : QPoly := { num := [92, 318, 307, 284], den := 1000000000 }
def rLo_L : QPoly := { num := [8428991131, -503190506, -136544273, -339599, 714049, -85874, 1618], den := 10000000000 }
def rHi_L : QPoly := { num := [8428992971, -503184146, -136538133, -333919, 714049, -85874, 1618], den := 10000000000 }
def pc_L : QPoly := { num := [480787969, 320486331, -157686644, 107081575, -82643051, 54285246, -23552369, 4730864], den := 1000000000 }
def dc_L : QPoly := { num := [234, 100, 173, 11], den := 500000000 }
def cSQ_Lo_L : QPoly := { num := [480787501, 320486131, -157686990, 107081553, -82643051, 54285246, -23552369, 4730864], den := 1000000000 }
def cSQ_Hi_L : QPoly := { num := [480788437, 320486531, -157686298, 107081597, -82643051, 54285246, -23552369, 4730864], den := 1000000000 }
def pox_L : QPoly := { num := [19833812430000000, 7735175823735360, 325396062749520, 922296536511840, -829841180010570, 688848998719392, -444743772444720, 180724569205320, -33384913404885], den := 100000000000000000 }
def dox_L : QPoly := { num := [225, 1433, 508, 550], den := 1000000000 }
def oxLo_L : QPoly := { num := [19833789930000000, 7735032523735360, 325345262749520, 922241536511840, -829841180010570, 688848998719392, -444743772444720, 180724569205320, -33384913404885], den := 100000000000000000 }
def oxHi_L : QPoly := { num := [19833834930000000, 7735319123735360, 325446862749520, 922351536511840, -829841180010570, 688848998719392, -444743772444720, 180724569205320, -33384913404885], den := 100000000000000000 }
def poy_L : QPoly := { num := [-18076800680000000, -7049939092439040, 1318079281428000, -970136776176120, 1057455469604520, -887515153793352, 570644601822540, -231473096101800, 42732859880025], den := 100000000000000000 }
def doy_L : QPoly := { num := [225, 1340, 455, 124], den := 1000000000 }
def oyLo_L : QPoly := { num := [-18076823180000000, -7050073092439040, 1318033781428000, -970149176176120, 1057455469604520, -887515153793352, 570644601822540, -231473096101800, 42732859880025], den := 100000000000000000 }
def oyHi_L : QPoly := { num := [-18076778180000000, -7049805092439040, 1318124781428000, -970124376176120, 1057455469604520, -887515153793352, 570644601822540, -231473096101800, 42732859880025], den := 100000000000000000 }
def cPoly_L : QPoly := { num := [1847712720495843997974928478129195321109919512523675149, 384102365184427888452125678453114985239335149975898212, -48061654943416695482684709843003667851522251179491060, -3330329463028255833871705510901444348349993388023840, 208316333918816030526642041420808999138984882035760, 8714173952965973942535886550995180997616254371392, -396440396322539506949131695064640968806804790464], den := 2500000000000000000000000000000000000000000000000000000 }
def sPoly_L : QPoly := { num := [-1684030196457242628191199350936995548981770176023485923, 421435926809685350623562531144700835891258468661831076, 43804023914701596851682142548111039594625874790844620, -3654022469766598357808261695673915324117581042252320, -189956229277100150434917677756574002150756036621520, 9570591177340466883137846638546069182306909297216, 286051257941186282671150652279262185330336900928], den := 2500000000000000000000000000000000000000000000000000000 }
def cLo_L : QPoly := { num := [1847712719995843997974928478129195321109919512523675149, 384102365184427888452125678453114985239335149975898212, -48061654943416695482684709843003667851522251179491060, -3330329463028255833871705510901444348349993388023840, 208316333918816030526642041420808999138984882035760, 8714173952965973942535886550995180997616254371392, -396440396322539506949131695064640968806804790464], den := 2500000000000000000000000000000000000000000000000000000 }
def cHi_L : QPoly := { num := [1847712720995843997974928478129195321109919512523675149, 384102365184427888452125678453114985239335149975898212, -48061654943416695482684709843003667851522251179491060, -3330329463028255833871705510901444348349993388023840, 208316333918816030526642041420808999138984882035760, 8714173952965973942535886550995180997616254371392, -396440396322539506949131695064640968806804790464], den := 2500000000000000000000000000000000000000000000000000000 }
def sLo_L : QPoly := { num := [-1684030196957242628191199350936995548981770176023485923, 421435926809685350623562531144700835891258468661831076, 43804023914701596851682142548111039594625874790844620, -3654022469766598357808261695673915324117581042252320, -189956229277100150434917677756574002150756036621520, 9570591177340466883137846638546069182306909297216, 286051257941186282671150652279262185330336900928], den := 2500000000000000000000000000000000000000000000000000000 }
def sHi_L : QPoly := { num := [-1684030195957242628191199350936995548981770176023485923, 421435926809685350623562531144700835891258468661831076, 43804023914701596851682142548111039594625874790844620, -3654022469766598357808261695673915324117581042252320, -189956229277100150434917677756574002150756036621520, 9570591177340466883137846638546069182306909297216, 286051257941186282671150652279262185330336900928], den := 2500000000000000000000000000000000000000000000000000000 }

/-! ### 段 `R` 多项式 -/
def px_R : QPoly := { num := [7107053090, -1567047671, 78546425, -7560125, 542462, 62724, -1350, 14000], den := 10000000000 }
def dx_R : QPoly := { num := [319, 542, 297, 230], den := 1000000000 }
def xLo_R : QPoly := { num := [7107049900, -1567053091, 78543455, -7562425, 542462, 62724, -1350, 14000], den := 10000000000 }
def xHi_R : QPoly := { num := [7107056280, -1567042251, 78549395, -7557825, 542462, 62724, -1350, 14000], den := 10000000000 }
def pr0_R : QPoly := { num := [436118102, 193500508, 23722061, 5203504, 659974, 629877], den := 1000000000 }
def dr0_R : QPoly := { num := [2039, 3252, 1782, 1380], den := 250000000 }
def r0Lo_R : QPoly := { num := [436109946, 193487500, 23714933, 5197984, 659974, 629877], den := 1000000000 }
def r0Hi_R : QPoly := { num := [436126258, 193513516, 23729189, 5209024, 659974, 629877], den := 1000000000 }
def pr_R : QPoly := { num := [7789556554, -771470706, -132940782, 1676593, 239250, -53741, -54895], den := 10000000000 }
def dr_R : QPoly := { num := [1011, 1593, 977, 632], den := 1000000000 }
def rLo_R : QPoly := { num := [7789546444, -771486636, -132950552, 1670273, 239250, -53741, -54895], den := 10000000000 }
def rHi_R : QPoly := { num := [7789566664, -771454776, -132931012, 1682913, 239250, -53741, -54895], den := 10000000000 }
def pc_R : QPoly := { num := [703489847, 158311909, -43198875, 12212904, -4252872, 1520848, -447900, 70839], den := 1000000000 }
def dc_R : QPoly := { num := [519, 542, 297, 230], den := 500000000 }
def cSQ_Lo_R : QPoly := { num := [703488809, 158310825, -43199469, 12212444, -4252872, 1520848, -447900, 70839], den := 1000000000 }
def cSQ_Hi_R : QPoly := { num := [703490885, 158312993, -43198281, 12213364, -4252872, 1520848, -447900, 70839], den := 1000000000 }
def pox_R : QPoly := { num := [85134853320000000, 28696363213879440, 3542892081881880, 167067404959720, -131520307981050, 41223565601328, -14059790087280, 4495816370520, -571957757295], den := 300000000000000000 }
def dox_R : QPoly := { num := [2726, 3848, 1751, 1429], den := 1000000000 }
def oxLo_R : QPoly := { num := [85134035520000000, 28695208813879440, 3542366781881880, 166638704959720, -131520307981050, 41223565601328, -14059790087280, 4495816370520, -571957757295], den := 300000000000000000 }
def oxHi_R : QPoly := { num := [85135671120000000, 28697517613879440, 3543417381881880, 167496104959720, -131520307981050, 41223565601328, -14059790087280, 4495816370520, -571957757295], den := 300000000000000000 }
def poy_R : QPoly := { num := [-169588667010000000, -37541599249612640, 5357881886933100, 578318592709760, 268329200546400, -126301507755808, 46825669411220, -13646073152960, 2168298105785], den := 700000000000000000 }
def doy_R : QPoly := { num := [2154, 2396, 829, -43], den := 1000000000 }
def oyLo_R : QPoly := { num := [-169590174810000000, -37543276449612640, 5357301586933100, 578348692709760, 268329200546400, -126301507755808, 46825669411220, -13646073152960, 2168298105785], den := 700000000000000000 }
def oyHi_R : QPoly := { num := [-169587159210000000, -37539922049612640, 5358462186933100, 578288492709760, 268329200546400, -126301507755808, 46825669411220, -13646073152960, 2168298105785], den := 700000000000000000 }
def cPoly_R : QPoly := { num := [6541919205667787697764576789418338178045062522824412683, 832946108046031661957567353914915038144417808527047804, -168686533052421406282076976148734178956929454735239020, -7159263443103561181996994267276581331280355106029280, 724860046217890414774419578914000585558884259043920, 18563184768470147197608137023464049442211312764864, -1317342263351559355170122668031985377176677588288], den := 7500000000000000000000000000000000000000000000000000000 }
def sPoly_R : QPoly := { num := [-11003619312012586263848564354858344865148181825610019451, 4456860413086625292580824839344082170925399610060233412, 283733511981944402964932772458278527709913435998832940, -38307149177538509897417836215016634986199792796887840, -1219921660175374501133103232390893589054365604668240, 99439230972302354066714120490741892326736323734592, 1659041466048758541166999700626973396673278755136], den := 22500000000000000000000000000000000000000000000000000000 }
def cLo_R : QPoly := { num := [6541919204167787697764576789418338178045062522824412683, 832946108046031661957567353914915038144417808527047804, -168686533052421406282076976148734178956929454735239020, -7159263443103561181996994267276581331280355106029280, 724860046217890414774419578914000585558884259043920, 18563184768470147197608137023464049442211312764864, -1317342263351559355170122668031985377176677588288], den := 7500000000000000000000000000000000000000000000000000000 }
def cHi_R : QPoly := { num := [6541919207167787697764576789418338178045062522824412683, 832946108046031661957567353914915038144417808527047804, -168686533052421406282076976148734178956929454735239020, -7159263443103561181996994267276581331280355106029280, 724860046217890414774419578914000585558884259043920, 18563184768470147197608137023464049442211312764864, -1317342263351559355170122668031985377176677588288], den := 7500000000000000000000000000000000000000000000000000000 }
def sLo_R : QPoly := { num := [-11003619316512586263848564354858344865148181825610019451, 4456860413086625292580824839344082170925399610060233412, 283733511981944402964932772458278527709913435998832940, -38307149177538509897417836215016634986199792796887840, -1219921660175374501133103232390893589054365604668240, 99439230972302354066714120490741892326736323734592, 1659041466048758541166999700626973396673278755136], den := 22500000000000000000000000000000000000000000000000000000 }
def sHi_R : QPoly := { num := [-11003619307512586263848564354858344865148181825610019451, 4456860413086625292580824839344082170925399610060233412, 283733511981944402964932772458278527709913435998832940, -38307149177538509897417836215016634986199792796887840, -1219921660175374501133103232390893589054365604668240, 99439230972302354066714120490741892326736323734592, 1659041466048758541166999700626973396673278755136], den := 22500000000000000000000000000000000000000000000000000000 }

def dxLo_L : QPoly := { num := [-1757405641, 210406240, -28529469, 1251180, 585945, -290892, 79380], den := 2280852000 }
def dxHi_L : QPoly := { num := [-1757403641, 210413160, -28528809, 1251180, 585945, -290892, 79380], den := 2280852000 }
def drLo_L : QPoly := { num := [-503190506, -273088546, -1018797, 2856196, -429370, 9708], den := 2280852000 }
def drHi_L : QPoly := { num := [-503184146, -273076266, -1001757, 2856196, -429370, 9708], den := 2280852000 }
def doxLo_L : QPoly := { num := [193375813093384, 16267263137476, 69168115238388, -82984118001057, 86106124839924, -66711565866708, 31626799610931, -6676982680977], den := 570213000000000 }
def doxHi_L : QPoly := { num := [193382978093384, 16272343137476, 69176365238388, -82984118001057, 86106124839924, -66711565866708, 31626799610931, -6676982680977], den := 570213000000000 }
def doyLo_L : QPoly := { num := [-176251827310976, 65901689071400, -72761188213209, 105745546960452, -110939394224169, 85596690273381, -40507791817815, 8546571976005], den := 570213000000000 }
def doyHi_L : QPoly := { num := [-176245127310976, 65906239071400, -72759328213209, 105745546960452, -110939394224169, 85596690273381, -40507791817815, 8546571976005], den := 570213000000000 }
def dxLo_R : QPoly := { num := [-1567053091, 157086910, -22687275, 2169848, 313620, -8100, 98000], den := 2270924000 }
def dxHi_R : QPoly := { num := [-1567042251, 157098790, -22673475, 2169848, 313620, -8100, 98000], den := 2270924000 }
def drLo_R : QPoly := { num := [-771486636, -265901104, 5010819, 957000, -268705, -329370], den := 2270924000 }
def drHi_R : QPoly := { num := [-771454776, -265862024, 5048739, 957000, -268705, -329370], den := 2270924000 }
def doxLo_R : QPoly := { num := [239126740115662, 59039446364698, 4165967623993, -4384010266035, 1717648566722, -702989504364, 262255954947, -38130517153], den := 567731000000000 }
def doxHi_R : QPoly := { num := [239145980115662, 59056956364698, 4187402623993, -4384010266035, 1717648566722, -702989504364, 262255954947, -38130517153], den := 567731000000000 }
def doyLo_R : QPoly := { num := [-134083130177188, 38266439906665, 6196593136176, 3833274293520, -2255384067068, 1003407201669, -341151828824, 61951374451], den := 567731000000000 }
def doyHi_R : QPoly := { num := [-134071150177188, 38274729906665, 6195948136176, 3833274293520, -2255384067068, 1003407201669, -341151828824, 61951374451], den := 567731000000000 }
def dcSQ_Lo_R : QPoly := { num := [158310825, -86398938, 36637332, -17011488, 7604240, -2687400, 495873], den := 1000000000 }
def dcSQ_Hi_R : QPoly := { num := [158312993, -86396562, 36640092, -17011488, 7604240, -2687400, 495873], den := 1000000000 }
def dcLo_R : QPoly := { num := [208236527011507915489391838478728759536104452131761951, -84343266526210703141038488074367089478464727367619510, -5369447582327670886497745700457435998460266329521960, 724860046217890414774419578914000585558884259043920, 23203980960587683997010171279330061802764140956080, -1976013395027339032755184002047978065765016382432], den := 1875000000000000000000000000000000000000000000000000000 }
def dcHi_R : QPoly := { num := [208236527011507915489391838478728759536104452131761951, -84343266526210703141038488074367089478464727367619510, -5369447582327670886497745700457435998460266329521960, 724860046217890414774419578914000585558884259043920, 23203980960587683997010171279330061802764140956080, -1976013395027339032755184002047978065765016382432], den := 1875000000000000000000000000000000000000000000000000000 }
def dsLo_R : QPoly := { num := [371405034423885441048402069945340180910449967505019451, 47288918663657400494155462076379754618318905999805490, -9576787294384627474354459053754158746549948199221960, -406640553391791500377701077463631196351455201556080, 41433012905125980861130883537809121802806801556080, 829520733024379270583499850313486698336639377568], den := 1875000000000000000000000000000000000000000000000000000 }
def dsHi_R : QPoly := { num := [371405034423885441048402069945340180910449967505019451, 47288918663657400494155462076379754618318905999805490, -9576787294384627474354459053754158746549948199221960, -406640553391791500377701077463631196351455201556080, 41433012905125980861130883537809121802806801556080, 829520733024379270583499850313486698336639377568], den := 1875000000000000000000000000000000000000000000000000000 }

/-! ### 82 条纯整数单区间 Bernstein 证书（内核 `by decide`） -/

private def cs_L_xLo_gt : List Int := [3268369412, 21121180243, 58196526926, 88548350582, 80259121303, 43270700873, 12823252627, 1607049910]
private def den_L_xLo_gt : Int := 10000000000
private theorem cert_L_xLo_gt {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qSub xLo_L (qRat 55 100)) s :=
  qEval_pos_of_scaled_cert (cs := cs_L_xLo_gt) (cden := den_L_xLo_gt) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_L_xHi_lt : List Int := [131629908, 2678812997, 13203443334, 30451578098, 38740779417, 28129218927, 10976712433, 1792943730]
private def den_L_xHi_lt : Int := 10000000000
private theorem cert_L_xHi_lt {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qSub (qRat 89 100) xHi_L) s :=
  qEval_pos_of_scaled_cert (cs := cs_L_xHi_lt) (cden := den_L_xHi_lt) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_L_dx_pos : List Int := [34, 202, 475, 318]
private def den_L_dx_pos : Int := 1000000000
private theorem cert_L_dx_pos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (dx_L) s :=
  qEval_pos_of_scaled_cert (cs := cs_L_dx_pos) (cden := den_L_dx_pos) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_L_neg_dxLo : List Int := [1757405641, 10334027606, 25337582884, 33156917116, 24423859544, 9601885984, 1573903257]
private def den_L_neg_dxLo : Int := 2280852000
private theorem cert_L_neg_dxLo {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qScale (-1) dxLo_L) s :=
  qEval_pos_of_scaled_cert (cs := cs_L_neg_dxLo) (cden := den_L_neg_dxLo) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_L_neg_dxHi : List Int := [1757403641, 10334008686, 25337517624, 33156805276, 24423756384, 9601836744, 1573893677]
private def den_L_neg_dxHi : Int := 2280852000
private theorem cert_L_neg_dxHi {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qScale (-1) dxHi_L) s :=
  qEval_pos_of_scaled_cert (cs := cs_L_neg_dxHi) (cden := den_L_neg_dxHi) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_L_one_add_dxLo : List Int := [523446359, 3351084394, 8875197116, 12460122884, 9788920456, 4083226016, 706948743]
private def den_L_one_add_dxLo : Int := 2280852000
private theorem cert_L_one_add_dxLo {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qAdd (qInt 1) dxLo_L) s :=
  qEval_pos_of_scaled_cert (cs := cs_L_one_add_dxLo) (cden := den_L_one_add_dxLo) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_L_cLo_pos : List Int := [1847712719995843997974928478129195321109919512523675149, 11470378685159491876301696547228286911898852225117949106, 29588140970916382716401870854360501074993946186555127235, 40599701102524463806255215802232140158837302752126497020, 31258561850066272729777987222919774137887099685255127235, 12804975884576242478712841125105420461584329426157949106, 2180639734841302394575459970024681933688550212263675149]
private def den_L_cLo_pos : Int := 2500000000000000000000000000000000000000000000000000000
private theorem cert_L_cLo_pos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (cLo_L) s :=
  qEval_pos_of_scaled_cert (cs := cs_L_cLo_pos) (cden := den_L_cLo_pos) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_L_neg_sHi : List Int := [1684030195957242628191199350936995548981770176023485923, 9682745248933770418523633574477272457999362587479084462, 23109469281395511072898495465783318015675634422252288845, 29294682577858959268539441398796132377668432915730281540, 20794421551412153230746131800084036958220716204152288845, 7833117855312899283530066362301921303963297161959084462, 1222624367289464097571032047620323337490786532403485923]
private def den_L_neg_sHi : Int := 2500000000000000000000000000000000000000000000000000000
private theorem cert_L_neg_sHi {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qScale (-1) sHi_L) s :=
  qEval_pos_of_scaled_cert (cs := cs_L_neg_sHi) (cden := den_L_neg_sHi) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_L_negD_Ulo_xLo : List Int := [390280454803609470034964955713051060494932813970946496179617083628907987439382831408, 8269056889368860278863607743890019744866913959969161153146198332527867126382345844776, 82797590313091894713331949299461856299708938295641642300440091865491905489965547568187, 521286016127613175681135093297321405332257892251092057484326127386410289530565313512162, 2315636739259491904367111852362234350538629511473574917036966291957013956338988143290237, 7718167165389047315657868004758393271286393430503195963729645129384982882538819708137630, 20035286447000720144223218456293882509959455620793855921056541093369721433966394518326003, 41490556629142838531161215822394510373756912308425857502871673254655088837773204411022646, 69634375178125641280656438527609477594850851599713426587910232585791977931996730873878628, 95670874006952330498267916105699577664001692389476659121236355460188536637111124090618020, 108211070828586912511010358971544949460186517382510182763559267934721656198733684583429752, 100956645328798327681017413354006194662970214669057788409312150366213777248008953454015658, 77566499082912990576798859902294224326252890722556615960518795804434337280614926860831321, 48817852174534073354225995664600831554336700183942286190065165661370395147658213401062302, 24925131305256535800836723310512907452475095876432156848194424639976721065320727405826143, 10166293325650180989992402804271372748510788709548642382196786032890939419440831225960650, 3235153320111766084972079021961550337301031426236018963021662746684515085956760135604778, 774179343480367222147758514776252307282609737210200654381103949405796645824135259959976, 131072675399201971358330326675956391107306818910901272429287590634723013440216205301243, 13999939507959285296682986205653118891106563386262826095423020756762150487800676291780, 709539050951135320471590545964886087783812501699908950426402894996094654136456686700]
private def den_L_negD_Ulo_xLo : Int := 1250000000000000000000000000000000000000000000000000000000000000000000000000000000000
private theorem cert_L_negD_Ulo_xLo {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qScale (-1) (qDen qUlo xLo_L cLo_L sLo_L)) s :=
  qEval_pos_of_scaled_cert (cs := cs_L_negD_Ulo_xLo) (cden := den_L_negD_Ulo_xLo) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_L_negD_Ulo_xHi : List Int := [390280617003900261259457501362055809443859279448914667371250311803080960837202326448, 8269060660506576476351614954157858725433438375496272003039165449069019633438702430776, 82797632113632169502153131525493593123561289086233559046693834003449498369289252681707, 521286308872198403553423249362411437062531443281238868903919422742607841161434178677322, 2315638188795375132148593819556245102971568006785744046320830798488024246760685168371997, 7718172551763650054880035367657229135135297915551817559094171321078721711567381109974950, 20035302018884539607691322225431918284600731566992928627992158397867555101651480829165003, 41490592476451891542348458970005863744384362715124653706715848282085670930960313638861486, 69634441902832873415922728294848921013634816338131364920912249811545783110347347909720868, 95670975416885366049505944380251225144193212655006696890650691495702050476276556464757340, 108211197372773187499338778345074821702256397867704073307501909964672647702635435367291312, 100956775225388435899631989375138463402150291795937125902605829099420735913629925716018658, 77566608596691191050835834749745804636898658022845041627715350400178187214837432724554201, 48817927610343321045019547399582674617511319958196222359274821699378401511856776588101142, 24925173354304234769512416930578466836419722188907101133919995453885209531136871542590183, 10166312005135370143870816045235669822531188978901647393583950641293770198140199433546130, 3235159779553441391121298081952277134371310212333191075628016255121851088243644675454378, 774181019599104185399842366005845871912065694645436424108894934842596989585615054474336, 131072982480799201296185306281842373735982461584609888279899049525119222098463208558003, 13999974932971734478818735403139052207089402741618891584609138591592532688388999583460, 709540986537497534364077401852441996826028588308629489749583815153077458482232860300]
private def den_L_negD_Ulo_xHi : Int := 1250000000000000000000000000000000000000000000000000000000000000000000000000000000000
private theorem cert_L_negD_Ulo_xHi {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qScale (-1) (qDen qUlo xHi_L cLo_L sLo_L)) s :=
  qEval_pos_of_scaled_cert (cs := cs_L_negD_Ulo_xHi) (cden := den_L_negD_Ulo_xHi) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_L_super_Ulo : List Int := [74198289845413023274479738557195042915686011082808280534006416666879894357495445345059277504, 5410950019013776882705262740224672412730197410840564187662838642850846733290389972860275642384, 96690793875464283389004737760666214043659687264135751190516838140163990463436245866522413357060, 972989347041001005702004542136931784211123002989290409201080011708003400651113419748583418696283, 6824349371742033840437473876811546477684111654183506974297663704539702994713444625940867907005272, 36362573094169784648844487762825786984013773794193748403649875104484384879972075557394561704199311, 153162171841487228203067021893273355092737492673641027631492943154995796333020228223680417170496723, 521092277278486961664401834838423304579768275885700212559933770466463056236097518755519624665692676, 1453094789573617913039882395698746735143640523266787367402698744136207962756759171635222754828836002, 3360422736540707521986570902570176647733289492033846360074889462663519604873672259355140216872204259, 6510387085724707415585076253738773294197236319137354568863168292897661386187470670993528860789655718, 10659340393795524875617016430915916089813979748727775669923220328112171486585907613867874142262201655, 14858030049467914283722247319834835806638750012271986342483804704473790074948779224364982868544862959, 17735509669685765335879577635223285864088048727223698417929315169149057742340730698451995410175842225, 18204739926670169318796414680533294203074782419049269319561218994646498494548319045490460377645617384, 16104141992500292700549171547686073938526786711643271024998551150249692845458337062544048179241740547, 12276294879158911515382732541159205499719160556585794123956537981667315527510444415058477625877613531, 8042785278333698703035810778740031546313331024306559131895958584000662799917370142663773625167531863, 4503202577438710983325651343263316459721944825385369624032106528511732678880871567651875169022788106, 2135886096354063109168761136893872064947476457440309344569439221892903343301767223600796665631431486, 847566384716081778297915168684423406011738374614515042525984815933557272581762452567393246589943285, 276738921886269670848511883718350593332691558851462274862594498385700546624062276352526861446182992, 72731374796897114291033519436616211923768571011143787216072819193416253115085289847829407983480237, 14942313139946826106770991485529544373581685135297990050793890689407302139311129894436558080279249, 2304868753128628678875800326573521031304304201190960553964819573962337820956998953240284036720519, 251475493935757425932446636612541916466715370866229089662756954597155446658517978209056237040070, 17509446519899071242195783452823591225110048593685411077330218735940165103751176889580391721700, 603552132160217030580680126708755889448444506111256705860524018619235085022837730326559939000]
private def den_L_super_Ulo : Int := 7127662500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private theorem cert_L_super_Ulo {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qSub (qNum qUlo xHi_L cHi_L sHi_L) (qMul dxHi_L (qDen qUlo xHi_L cHi_L sHi_L))) s :=
  qEval_pos_of_scaled_cert (cs := cs_L_super_Ulo) (cden := den_L_super_Ulo) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_L_sub_Ulo : List Int := [136052346769057085932914619553493678216391023165587476464324211386195415739429497173905891776, 4322792238611372104351287547572268281874091459745208267182187795699859046965393304943868324336, 81815836615401990367484392807378389007204179908949408309144186612349002262496688901710755812020, 938947777031040345953805228637061765494981305089350823854896005231961602930147095028608458760077, 7127838381948535820437706573097513483395388262355944815613360263581826786280419397698703767093668, 38862480173512128773752290717834543223107633081455953813730738585561057970620666267793487128077529, 161586636194500655067960235027821822752415834292458778916351675248080399690749222594561876930286257, 534492688826457681578933544336180445058020874424647520067289256521564945004092211435530713193437484, 1448849054809812903357269691658339851116410054980882947665664220445129543930983982389763393729505638, 3284856385363853240986005084808828072616886955019643269696189970033810770416527658747324481563952501, 6313148158399478765621712822258836079353054762989950427311448897846247708824226034351677037784950262, 10369007070035945953264386450870450222955795421880278375944414889623223360327064789688739339825005185, 14616238700334155730916578262465028877169941983939963452771519481026265036215564205263280346603102941, 17709846897250271596070332839118472989474013260346292410797319825645698831042391917327885009260308975, 18439689155307541347205023597919809264844522721485535179554039809449819889640857498765705781820252316, 16473261834094125799436797435128217711873249849468262238062725643884670709199382362463673765626082453, 12594844662769019919334575126997337796658264189909224120496199129738520245184092352039654318323238089, 8212793195526510398114428412365913904014672959427050813089935160740036898983895607807446101051350777, 4546819375903543298253837522302583888824667912281600582433967199131042360429845575945295507009294754, 2124488574249286222106015382059972143581534175496002046407373363079789734400044173318678263357029954, 831031907032998463021491494193305436644532973484184778447869894012749156535895314247525749122481555, 269042795458900708009824498070249051800202074342692423083446769278284763599106367679230118632463048, 70873217551276120616178402025111169056696236378556801902034199186855541928762454580484143334597083, 14796345299420239347555985678722925552851652315224530337959190726690669167504589960449765666625191, 2345941007106939524966054698686198511992203100489111629554497689395726733727032260741438604210941, 262574399383602281223056613591190860407060952599732407692771080610048436340504954654588954501490, 18055374586013647263371549806706130741474655910675088055338494518570187693617714379490047906700, 543707993641747437195183293999595914107396564434871697031564000808704696092191094141675457000]
private def den_L_sub_Ulo : Int := 7127662500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private theorem cert_L_sub_Ulo {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qSub (qMul dxLo_L (qDen qUlo xLo_L cLo_L sLo_L)) (qNum qUlo xLo_L cLo_L sLo_L)) s :=
  qEval_pos_of_scaled_cert (cs := cs_L_sub_Ulo) (cden := den_L_sub_Ulo) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_L_r0Lo_Ulo : List Int := [1551166674888342670499146322561058002291548170351765496055261193514910354558766040230458664485888, 45285668061646852137169562127748333473793218039642977242398304432773867796064758494142723615308672, 735642410594790244264114711604879215407486807561764077934680913198050806166007730639250943707346736, 8318281038811225514746950132484131955568286527964781855689621020847246092157303094621634240313946154, 69704624857349830794442833914672420481424170747313421591789561827726510370647156397293952698268770374, 448171375615347323581405712385420152832041066890985778670024335571848556138626626253253843403842734724, 2275874465256680859123577861300237522762575817446856015459770414564890339582077626015234235475802751345, 9361058448023308682145973854292271922560201356030286584129855988337311794268826921461413429971059061203, 31864120846080583586955911632994249809695580297190061305153381604925194909005081062580781163808600368731, 91391012793429463662408571389957986421751664222705473279563547719190444655538652074534877649617198787894, 224201950987329023910911281163924653255842408505308086816672262689504824182121659707054823682119497771527, 476284351845944085866243544361658789058290310679879403798193609067508315153622500647419148071806858075012, 884886066680742834911749274693581004983035067114846339630782674129366955331652728553490399857899237381171, 1448768297653915257144298355017858515127757699512484585438901005804550245858027332196021135955720271612607, 2101435279714431921990912196915152002064862611642418612066768808543641463553989527749074267793562136220167, 2709008563203181506195354077690606441137427978196237721512402151431227114026183793547305595394427322122744, 3107307896566073782963213139397080379212430899242310489152503757738561324087800295513940835697632218968672, 3169425887225163082037508346157503225827497409650787925784509735668372958421022296017614512193330325939749, 2868865519764908462181938265444603045928525766344722540115169546586052759795330530469143656278166683967417, 2297042867201890287572268420985024787664712241791379629002270028351829981656631675613905613573166555973914, 1620022353041617129543015183282508564298608326326454957877093168227599780423876085960024827852221322972840, 1001221866973963185369364241968172967733191267039389376860382062591725346745303824273170765219643802944053, 538939199500868812690929639410808625859914427757206295611719872646619168916047758547039754349715819991104, 250835530133733170452327310046699416031323519300051451738953842144520787591668813916219690137125949279545, 100061412774063487931300667718386472732691790300946857121108045060549491648938725846639310371265316249481, 33843306016558886675811695937648253175594551664670384419016686144571929258009823519741204110374602580757, 9572916407031212299266079735224117359787510254632976081855652529712901354556149165614489286997062496176, 2223994997018621817320093687568846338183100806218545173362126169282494684240855028371583968586493369332, 413912622487807214208509318641537355259440625846049133936425605076875761988454546322154937590886375371, 59484441143562310459425846594873409847342271305018757171503504093191366615205178427269165168746235640, 6219629009482965134006358149004546334761405273096204069008095698233699357533064159210427139160237000, 423076931780592655727708780683605737846013577606933879605539885186147399231867083052077873579884000, 14134882576016074964104640774052355258932327296424882329350131581985034813670624050065125075790000]
private def den_L_r0Lo_Ulo : Int := 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private theorem cert_L_r0Lo_Ulo {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qSub (qSub (qN0 qUlo px_L cLo_L sLo_L) (qMul r0Lo_L (qD0 qUlo px_L cHi_L sHi_L))) (qScale 8 dx_L)) s :=
  qEval_pos_of_scaled_cert (cs := cs_L_r0Lo_Ulo) (cden := den_L_r0Lo_Ulo) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_L_r0Hi_Ulo : List Int := [1322487589944193144107061689936511277015851408220010165243905229205630115435906686374488181859328, 54725945205744550628550694058485226098157108798087370951958287189221334956791842352685133193428864, 948794427433899393918814314871159969740348771874385994683781478629379401451055527226007904375292336, 9983716532699264467497870577386922710441655048213711834000585357950924312780840560330201324089234650, 74522904933280438949552653946572923490920915013616606063204852689493669414499172508462345330732921678, 430224532267049453337843905979397621727802947825898105538620625874106985938064804549120668831155380550, 2025306787508210201162789917967096725121936640499577248289233219205921853860274127487316968520613473935, 8029345620742990764541024615185931402312024573665846317837754078186632479580048636970576648803986513537, 27300750223110988934833834781726258229365599316320730110158681746052426392125142772960984188226879239547, 80349442223388972554607635382899717497633097083784705212192102819205046229782843117302644556054786764292, 205580838828821757703160342288909482659151603334304048450650727030970242867911172719548845020905677956827, 458287281207996102983260947250075180896346191682941123589969708736216141108617940988959817390079385334410, 891570968008468120216427511981782098811851202804256564203430185601275028260876640006142849821967576286709, 1516156693245105695429151650992114592229433244599522245145215436936562483021688957643658383130460741713433, 2257611508431810378692057215200953928449142728405147190387571952605443310835006513798843523877820969930231, 2948569552124382018062798602650143359177395547083789246369472213210252445788603424538685515881069191705108, 3382949263739022693032202951563588712215470145681055315397488827761921690708587288465993250167252953089778, 3413690082120609663809606081360859026498835992063501240149957142666596994639661690374953016866600590190611, 3031888913975109860368930728630861719077237252675049690354962525387329840438715074909537575815154484468929, 2370306493486718004078714266292836699235674908549220245975933083022029478916533080662144292062323005978538, 1629979978481508201279862147917623847526201328576556338685247688856010195687630655002261357236239614825690, 984163964669376334750755943602335019630528281686201954137543244731825216289878311038747013320883732343129, 520087518888940745995876468343633189678152352491466263746891777379463810983410128004038609249145755578074, 239351605807254263411296926980132071665941104276018823533190340262778752737824574978478223720122630530951, 95223528462902993942181446091676731033901513312523126322745182220206288933266673481619672739401955494519, 32407618209067627123639250788825063952197092654610318401908088490427335787665171687149494910744521435497, 9298070687981440358395776479788969469006775519485960354989906227037758321973133167470881007657569501004, 2203659094498177172679735677651443430570777591082648659322373332917416079274124966978089928770987436598, 419194454280178748989382762655096515702813504055031281970702150396477532080177138239460224385949803695, 61356000775638065339121088327405387080748690656295700650066063799522168090035786704862031708336083432, 6462940249729285169307530397386837361954968037785193971983609417067574659671724495755639822128207720, 434014502547877005478454035034149799656446377047179481835999690851686582582346934035429909128070400, 13867599387503966116395463557579908821368280969718608328807189023290082799812799773882955119926000]
private def den_L_r0Hi_Ulo : Int := 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private theorem cert_L_r0Hi_Ulo {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qSub (qSub (qMul r0Hi_L (qD0 qUlo px_L cLo_L sLo_L)) (qN0 qUlo px_L cHi_L sHi_L)) (qScale 8 dx_L)) s :=
  qEval_pos_of_scaled_cert (cs := cs_L_r0Hi_Ulo) (cden := den_L_r0Hi_Ulo) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_L_negD_Uhi_xLo : List Int := [780560910054334237744117065976131918915358989425297189968232219430392042918702864528, 16538113787641491014573868052726596036362863028623776812722470791920424462187612455416, 165595180710398768570956525910340654352201265359200424833621822814415116174000315999617, 1042572032758263293053968016993226734078074615945177338717220724647498837142349646206342, 4631273480647199927493543214427359091446754275370110511876464549340816314389269706096167, 15436334337557012745223732335780813516726658160786831236596962821706712877745860005678330, 40070572910869415844051441021154563444365935756066260488530081624743787038844595786373673, 82981113291861257309335996335653171315906812882824464265098969936738486982853023973387586, 139268750410548249983753805594957036123060132155012379388324660741680154562244742250637548, 191341748085945906934767610540591651781149576383475087881778416286856216357482722823355820, 216422141736025174937492551526616769508122922235324704689985843101185279770271330192429032, 201913290728918096659732262599106230303794018398349192728541666862533455460758091626781278, 155132998219043371077354449857119397149042356733905291496543723811427698583140274111542011, 97635704381647393128445668119609731813713770432718437888444865971875010283857667472281082, 49850262626717010679060472379616003372414325231901935011536984962264202052134938617898413, 20332586657747381566731483409187107857738067725654488636494094467658113234820865643689150, 6470306642227341263453540184441402950775613284425862992303389150366418162553489853887198, 1548358687429638277476264782095485040389180471294444469558685813158402597948823641098616, 262145350876121303845239212744352573770627338380206990759595898742320007865273838712513, 27999879024053414150355821687267238654382592254526248118355166748757126864455816275980, 1419078102306700617586027308824593996422878933348237953705582500903816403118362349700]
private def den_L_negD_Uhi_xLo : Int := 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000
private theorem cert_L_negD_Uhi_xLo {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qScale (-1) (qDen qUhi xLo_L cLo_L sLo_L)) s :=
  qEval_pos_of_scaled_cert (cs := cs_L_negD_Uhi_xLo) (cden := den_L_negD_Uhi_xLo) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_L_negD_Uhi_xHi : List Int := [780561234454915877968472884207463605266857885663677179046384426031378497324503345168, 16538121329916924733769979440464772262062363891636916597268171753013041699285440581416, 165595264311479332621607193107288429438523236372098465781995794785199359600365297345937, 1042572618247433848746739669056498686877873478587752954874708175060038710917835504963902, 4631276379718966871051464372417191975974679081470974216531619069334193464249894291544327, 15436345110306220011679746051871172850207697491023685625452216359237497069540003980930450, 40070604054637059867793299242572025594288553522244361916442303603363341207611779508922673, 82981184986479374900976642846638201438650777186736058880517251644413753441059004521194026, 139268883859962735489269475597071661775650276785797437855037563356187368904636000688473388, 191341950905812009864467033494521249146958630571699016260020359535491419585768878889689940, 216422394824397764084905882108473857756525014953441526111591222998066571011811242623678992, 201913550522098352759168603909572305280501322910546215235601801626528767975525694976454278, 155133217246599805014681997473314812881925615896564625519223610471388299197088010877428091, 97635855253265910932154796322475515141637328057063434538328250544224939285667617667287522, 49850346724812420951029116089957687168496319805945465556772372967413089211729936920058053, 20332624016717765283059328261756284671518148246453596253519855930858503270907976742151830, 6470319561110693722213751418572220847168642001156893786963599037664550554808326555880798, 1548362039667112677086380452116306945251269017032475764589477949833328682710898691993376, 262145965039315849325454994932850414132651211037913965656213017320284591095920103085673, 27999949874078322269526545746327259266614403297402040660770585313313120138851845962860, 1419081973479425571964402495135281005482361751764458658492777336496934935150369027300]
private def den_L_negD_Uhi_xHi : Int := 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000
private theorem cert_L_negD_Uhi_xHi {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qScale (-1) (qDen qUhi xHi_L cLo_L sLo_L)) s :=
  qEval_pos_of_scaled_cert (cs := cs_L_negD_Uhi_xHi) (cden := den_L_negD_Uhi_xHi) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_L_super_Uhi : List Int := [48813531734677574991225798443566530598824718399717519039529292738871511736893737780653098688, 3589815681995796841242730984985555147694124294518281280217245729776210337569442356594533068048, 64234752456412087882647558547027061320361286228853535533276818766334866091130736862914984746820, 646790473741063259696198555403889898054337491498539779363028617385904526068636045517445368031051, 4538424351944096066422502179384001859756762656058250476122142001292254247615082366146674197805784, 24190789468917678004313822862405868698827147052218851181898553135421388827903269730478821468690367, 101922557892594481211706245761712758169110824179600469569847548234897976993440865525522824772561731, 346841618945055239794378741048230677532136221231726205299093256765272170172804089894779745271144772, 967355181805559353925450380330105705421201443107456006663848910849598969431842526588875896439382594, 2237397075107846293856869469377756511243178177998739913823224181361546411492825434705162363058819923, 4335096045794607585669967268045041825137254813410227752251312935389792913578926110075169452680058246, 7098295426812640803071080313442036608750516093768445683204944612037543920756637753305044452960866535, 9894838206588058790821357386630570261286441116607874465423681080664347928861787306751965303729953823, 11811608139136911642965764072153485239249212987220766026829910547195848199550153213238782263812765825, 12124494715640131694718836663651817249895872261275851547654353178497579834229636021671297714790643048, 10725752184840990451412083783539051632607133244490578182184956679827702954830540755132734806264057459, 8176481010925275009691305352173182766884631388640728028501149564109233733002808237562206481662613707, 5356890545512588833999403054660620498810400686797513780609367125568887077070823344209738154823298311, 2999390186669582118515612524365541736612220871796406460919636389770404257718673868039505401947837482, 1422630440934520461433466742742381277792081851353441956635800610738619914733081882773662550617021342, 564529379763983525226253919353123535796290254365174626835025921853621278423814626030947130498480645, 184321827745835731086739946081260163396243134205401976259262694837734760455442780239065361630988624, 48441228698468931144596460247716923346554821468401029150156497109725624202981516613286149321795389, 9951512600687276711004516799011498334802587235648810296860165423473237422472130809201504456641953, 1534915342031257025320050744953235881232201061121379540855684773359445299744837362976909301849143, 167451580405184024656644533000455183139635239040921613566619844335056377316623186342832129050790, 11657744468266104286214581703315868042639898101176467447989814876845760729420205682260567844900, 401806870601470272307329755837711233869368508250013981547983709092083989230862950208056883000]
private def den_L_super_Uhi : Int := 4751775000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private theorem cert_L_super_Uhi {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qSub (qNum qUhi xHi_L cHi_L sHi_L) (qMul dxHi_L (qDen qUhi xHi_L cHi_L sHi_L))) s :=
  qEval_pos_of_scaled_cert (cs := cs_L_super_Uhi) (cden := den_L_super_Uhi) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_L_sub_Uhi : List Int := [274060679984237473388034742092941042577207965866536671771367457088436405982882436251459332416, 8698037528939665067244802034506484555834870206582341921172732973816868802936179230366582343376, 164309004475122475767347268644113892986855069749766192030120304498770891083625186232347701209820, 1883502834822579474280649565494412750842990254736121717494926455613568897282319961542917018123607, 14289102503174754083375185467214412816445497380632679339993184135818871441680380659344390935638188, 77877738385190505199275199065377118004945504042573112496358771463524392285122722939781637825993339, 323729943403940644541601284320505219554105092020489452702559116304508517160848981132687733032249987, 1070645078607571099001848234091196780417941911465179285138833843424843596325358669293307921443138244, 2901822151933071185167918740971666367746797952363461067622741360492817627169389093378471753585653458, 6578367037644634576214490020785242299308594268958146427283075831319728941337184303347459475301813391, 12641782387190248125756767457733087663512024829087141367419681653819561757675691584141782499091053442, 20761808706157617046723379629489135666491493861903988852624831614368284715808525247367083914042094835, 29264022962073443986120473521094649202206070464231321693938511710784441696631998171994532657794255431, 35455888815487026014272382615589851603473498004476099900465076901874910514922443454250472560584421725, 36915374120122379063349519637170651962806339473450780406819215951263384914442312399147639012377473556, 32977551191458880687473681042154860224917318989438050644388733944395858910694774684212569712043120623, 25212836123210064793813327712729438336253293195329096427355836601151799922810194424477682989589652299, 16440485359460968251837496769795640222868191986301548188404654422710771866941777672611844379510937307, 9101873374369830715358884679954369917617926274420810561394936808391713389245641957866358839878415814, 4252858031925495620444999434085196200954860188079957309931400997755109570768175273941498723962479014, 1663608449773030343828850716851531520169021739176148194870592986726042023082939149922752610928490505, 538597953359794102617876758696939267119440636088495672585529235546290823014951212724986956696055768, 141885499134674154880239054326230941232470674769339082793322294297905700140100117621846203779705953, 29622779195592560388382363788493723494708487823180451036806306562316842231438224050545229521330181, 4696873514666200753887029950206997698961440060587374891122571913020264070906923695962390361483431, 525745047912497734588185337224823984109390629094125587293065074704308890093782067329970086977590, 36156409002596047828925213596733304119173372139377203313390796659050331997348619721632839369700, 1089099647189368171786821289557554161256608781137157459444565438537482879356324894922027187000]
private def den_L_sub_Uhi : Int := 14255325000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private theorem cert_L_sub_Uhi {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qSub (qMul dxLo_L (qDen qUhi xLo_L cLo_L sLo_L)) (qNum qUhi xLo_L cLo_L sLo_L)) s :=
  qEval_pos_of_scaled_cert (cs := cs_L_sub_Uhi) (cden := den_L_sub_Uhi) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_L_r0Lo_Uhi : List Int := [3105763627014380924544504567047566977334700797403663400140322202829729519996403396274928611806208, 90680476134224529405002798944218113918686744637309217387874604806641921801383317639604570150746752, 1472966925002815232493907214757857818680678162917438470872659757489985163074149636920300399175301776, 16653289228529423053645988941921991206895014543577223161991353881664808375507293822784096742761813214, 139529853516122939599313069633271757671294291952996949893680087810787814813873148284928171397929893234, 897014460948653719735817586739479306152336674393146264539717803438259799049715352590745944123394379084, 4554755408979390420528202726357395579179710225299319981098647916371376828591650826200990799428145523395, 18733224706273736358552117440065610797814936361306879191096949785179094908662700694315530343826833436873, 63762772310696653087669963127152128334946937332159319863090955932717626362694928839966605850006914724321, 182873632775555400177940072277013271546416703931650003794138655306015477620157607059133928042650340703554, 448613527505705901955732730334415479171238798579885399772844748543456765444795604864144067307468948075557, 952985852502882379890605241981148278061615675224904949035553105176988380478818740187292779707681961455692, 1770498533107267498362827256976452022615567177487074477751806902687286114508655195189399583869323472208361, 2898648681547314431753397437045799843582599812508297361836053354511395971572000684947631482619968086277837, 4204372557635014195204539644775932940147992965600516438511423569753422104707305326027668058601879172213797, 5419810971788668793128078229087562977480051822530615154343406066258416581689523707757883653981210561804904, 6216512835275816521487689712506623688341476110786207197273512981178310533301809093244566866545580111806752, 6340628987440179467879581548764651680118877089284998740023390492396340264290109351099145298231189670931359, 5739205312127384745286679148994149770805225617261334130549896460494443078052904420754874574336150218763547, 4595167167422015208685473069207842818307553990384195629593250870092999961208180861742395184858332356147374, 3240744528627619366799258747460120804467813518555187650194110582126676769197267496913524787846855402200440, 2002841888869613419451243894122287655740234826772565322820393111988173481618469229798380232325165942806223, 1078076620736509024180586579765396551063247815218342521305817844008896699151734444550846324991098091113664, 501756878446883793001681691845556721603271976132244328830999130188163272441487150181354291498646509149595, 200154872949081631507779121774543097042487832958780443742821398668676027687167293823711637335421540722571, 67696824981527566081610639793707832924390314671560793328132097698520202801503779964186907766265054149487, 19148571296624026866573732267094043440682220788352825254513031306896634036165289706443142777048587852816, 4448596111960435965259654399637559406782501263812548592353011719050581479439594260170757669291141894812, 827933053717591293287822562690265303931200196230056459364757812457545977808588101022898155198443040561, 118983694698893251478222632336622504778456295794307207789438842660993127468811045561713721651007355240, 12440733590320210788077475569930859710970229196166074562741410012471344768636327234868132476266167000, 846248702634149504580075123009752233243623236927607431424569864393604768738494077001978674016644000, 28272717857708571794984003872217306943275883373374738859706792384678687582274810416315349178890000]
private def den_L_r0Lo_Uhi : Int := 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private theorem cert_L_r0Lo_Uhi {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qSub (qSub (qN0 qUhi px_L cLo_L sLo_L) (qMul r0Lo_L (qD0 qUhi px_L cHi_L sHi_L))) (qScale 8 dx_L)) s :=
  qEval_pos_of_scaled_cert (cs := cs_L_r0Lo_Uhi) (cden := den_L_r0Lo_Uhi) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_L_r0Hi_Uhi : List Int := [2641544913765198478468386377543375430119693780752625654321362900910040367448853212789318805941248, 109342750774205857509538607936360626156094748367915907142771115424448912752474807597699351121757824, 1895906757155608021823689200549570210752313537424047867086803262234316200172414627485380678970831376, 19950705978896951371916365468691761575285761817542156942091416213097563247863764437465587253810823150, 148925206558808128826741319883921602800803658694075399124507717273107954390556808809798182784094745098, 859777357741937101433263795433580084739590689867735879914407608342957565189787323779025540726193320050, 4047607110492615287973427756922289590813725013346866763080635546030728500043046526759471360986724001085, 16047583486109554877336249424621195066149689600828954634172461756629351996309907025293524849713413556467, 54566970009227904290982957789317443745037190708032887691643398277227898224007184916189761324693668781377, 160607277770646979154757824237092385218882437951729233724680333355061610492821741047641001826257076404172, 410952053374140796745925226671033531391378260951530104462275273606166800228089036158187240073137758677857, 916157416243573706154508285877650107671156601492941565404556277451903612649653477728158709886570303309310, 1782415541150257865087864201311549296674246958686604972993536501689686350361866899653979023156224769672719, 3031201308175111365170876403804402040556175167972145406179734322541543551277252010428262870810388102623803, 4513721029999845195310194208761965668187961427200501688756874346461603501038340228703488044863092746520821, 5895345273206437151557924104839580754137347797699942464102648605902825691591636136390047658992886608831228, 6764001501369577922042681882397276101881710602590233121097504799592215268426874454625169084771963208022198, 6825602967117287378220601306792091819725225163272535759055691257003952206152532185926237213915972899819401, 6062303569236842687437171732471742456886432592609114163320203672527129991126224475487082157585315709730739, 4739531564686342661583101888798843703249374909042870073634505110418680006593377596812682506939087014507358, 3259260141727081542551541983371104447399399729286853827738984686126705401217610102417204033839578702839790, 1967929778787972593036089538799592195816048519142415338439643782787476083235162828319686201126140082642939, 1039976818327915760809545966328452795937150817978235734604695029641765737222637960985169860212592965053934, 478617394472521780217153822351166771265090167581684045627283242534092346006536994848672570812180838962341, 190415009930701497599989789825813132690924439305350308035283192349343245397691552079057185223283023181429, 64805023605068944314257845910905336678160654817718964581214333264810576140897479071507754286330193622827, 18593402931336198478370058686184016359720112125746358508483811160877507918468859182060648413257490934564, 4406712079840523743001059718678326959768609699323616370403910708211762637373275794643963608439281738818, 838281101445045998171581872325146938240832407990673052727467480628335343989662568763131116755111417245, 122697189372403841649853263917004379088040335306007160148687610611463263524940507964949323822653657912, 12924404952256694790792015914600690187359324382646462347057441109093107731411830972023378829175278520, 867934167637266462669068843329469818736831730236665658107302836870295633041274917052404890614726400, 27732246121559132689849183042597866222269354952945122324823305286795732009454887770717496864066000]
private def den_L_r0Hi_Uhi : Int := 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private theorem cert_L_r0Hi_Uhi {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qSub (qSub (qMul r0Hi_L (qD0 qUhi px_L cLo_L sLo_L)) (qN0 qUhi px_L cHi_L sHi_L)) (qScale 8 dx_L)) s :=
  qEval_pos_of_scaled_cert (cs := cs_L_r0Hi_Uhi) (cden := den_L_r0Hi_Uhi) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_L_r0Lo_pos : List Int := [261730702, 1466318606, 3262136738, 3607755599, 1986219499, 436109070]
private def den_L_r0Lo_pos : Int := 1000000000
private theorem cert_L_r0Lo_pos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (r0Lo_L) s :=
  qEval_pos_of_scaled_cert (cs := cs_L_r0Lo_pos) (cden := den_L_r0Lo_pos) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_L_r0Hi_lt1 : List Int := [738266462, 3533661814, 6737803960, 6392155021, 3013715507, 563872758]
private def den_L_r0Hi_lt1 : Int := 1000000000
private theorem cert_L_r0Hi_lt1 {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qSub (qInt 1) r0Hi_L) s :=
  qEval_pos_of_scaled_cert (cs := cs_L_r0Hi_lt1) (cden := den_L_r0Hi_lt1) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_L_rLo_pos : List Int := [8428991131, 50070756280, 123782370162, 163001400869, 120583391519, 47512140591, 7789546546]
private def den_L_rLo_pos : Int := 10000000000
private theorem cert_L_rLo_pos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (rLo_L) s :=
  qEval_pos_of_scaled_cert (cs := cs_L_rLo_pos) (cden := den_L_rLo_pos) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_L_r_super : List Int := [1500938857982711746, 18631874144036920418, 86882404334852695666, 313508126053104715387, 852901351125023758801, 1512325165508532756618, 1705630266670788553397, 1271702054356456313678, 672066500484364822104, 262013717777766157229, 66053878619096021652, 6854491132251721060]
private def den_L_r_super : Int := 5702130000000000000000000
private theorem cert_L_r_super {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qAdd drHi_L (qMul rHi_L r0Lo_L)) s :=
  qEval_pos_of_scaled_cert (cs := cs_L_r_super) (cden := den_L_r_super) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_L_r_sub : List Int := [1042942452872975186, 16025013673627467722, 120745560344761392612, 417023646577069249061, 837557343122072633693, 1204172439824630612904, 1400646048576487649257, 1263705756450294069466, 778816086796561289478, 293189445464219940565, 61917807964120074400, 6609398386994653884]
private def den_L_r_sub : Int := 5702130000000000000000000
private theorem cert_L_r_sub {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qSub (qScale (-1) drLo_L) (qMul rLo_L r0Hi_L)) s :=
  qEval_pos_of_scaled_cert (cs := cs_L_r_sub) (cden := den_L_r_sub) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_L_cLo_pos_sq : List Int := [480787501, 3685998638, 11861767317, 20953501103, 22006098416, 13775804997, 4765409525, 703488885]
private def den_L_cLo_pos_sq : Int := 1000000000
private theorem cert_L_cLo_pos_sq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (cSQ_Lo_L) s :=
  qEval_pos_of_scaled_cert (cs := cs_L_cLo_pos_sq) (cden := den_L_cLo_pos_sq) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_L_cLo_sq : List Int := [23817937411436, 2700383025226824, 26153044577817535, 79783069202860508, 29382753532948676, 1150245678012780614, 18663443522287646522, 119661339397971431294, 467790126821458027459, 1275610062915345572062, 2569839003676974311059, 3929581717609409070294, 4633709203710018686211, 4349901086841737309280, 3669893377221028504060, 3639447367967811561068, 4603592825204940103250, 5741997551494665491684, 5917084621128670428301, 4806896820912590616808, 3055503457034907738210, 1514806514587158266086, 581897428628612681986, 172070602228868045558, 39663077124611027679, 7748896038676222998, 1525048151541859057, 305725839092325254, 47081708211342711, 3928628943118420, 90043199364600]
private def den_L_cLo_sq : Int := 100000000000000000000
private theorem cert_L_cLo_sq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qSub (qSub (qInt 1) (qMul xHi_L xHi_L)) (qMul cSQ_Lo_L cSQ_Lo_L)) s :=
  qEval_pos_of_scaled_cert (cs := cs_L_cLo_sq) (cden := den_L_cLo_sq) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_L_cHi_sq : List Int := [54260587522644, 33310917918400, 8787842810580941, 319298663187244362, 4082028557194374191, 29877960213470384794, 146171235060721371649, 512660695085476657070, 1341567372695383315464, 2744380250454951255760, 4983563551048500576574, 10515098340044577461886, 28543090744756302790729, 78600000496806520417086, 184835898118331825388099, 356310142001415826776526, 564402459684726308877854, 741733833782351278138236, 815463224248497033496494, 754424417953613625056066, 590074588112322728649129, 392661123698607207494486, 225389895923070281576919, 115132195542980275782426, 55358698203674669869964, 26618685166286390431960, 12902281373707924813734, 5929610233187896714842, 2389264659796924623191, 796073256520561896722, 210514432059362408773, 42611454955296122090, 6337876332506033434, 660958588337831900, 47157536133423169, 2552272710701340, 111081308593000]
private def den_L_cHi_sq : Int := 100000000000000000000
private theorem cert_L_cHi_sq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qSub (qMul cSQ_Hi_L cSQ_Hi_L) (qSub (qInt 1) (qMul xLo_L xLo_L))) s :=
  qEval_pos_of_scaled_cert (cs := cs_L_cHi_sq) (cden := den_L_cHi_sq) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_L_ox_sub : List Int := [30260303114202333005517599175448497843687005563275622762340407728003751994, 232145389829895030804012221237204330815574216852147282945039973156661008238, 6557301213966107515048088243516736463202465537643193189559875254013517581132, 31775258095850128501399710466035485639070956161703840211514342334365872524649, 69543170895678653679039887898690738002817066207602954690971357259881752194751, 132851652544613258590674767849024960152742698748406634213387094744157075849099, 375433279996288400816436071859976615192854571431617276792631141931506138635628, 919618481119541639239177922439239030033117235146172205250695671928480856826837, 1452329687829263397805125727289716696674337608645642816786861149395085207513330, 1475451582526627408007523179900081562902298364950178165165048866788439724786814, 1021369174188968726180600908826071246523015957993689493145701101340990681781214, 551574889016855433769516740743517845446989676234184161379411612044362570105001, 287399633382915959119547183291795962121749232259887421459836308253645178260181, 143652056262766255105911576571505763532996684920701373297408562642471904923341, 52362641532075420251000286804386520574170804594839628705993007066898991124890, 10908801195161674752184592617438109855983495499411167143932254554255744572313, 1121656803112635158244936484339061702095414679332264718970607503351766514448, 81939994137774625217814391661892353898505766571980942369666577208352046140]
private def den_L_ox_sub : Int := 14255325000000000000000000000000000000000000000000000000000000000000000000000000
private theorem cert_L_ox_sub {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qSub (qMul (qMul rLo_L r0Lo_L) cLo_L) (qMul doxLo_L cSQ_Hi_L)) s :=
  qEval_pos_of_scaled_cert (cs := cs_L_ox_sub) (cden := den_L_ox_sub) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_L_ox_super : List Int := [25641445081685114103729766405893795872028602907239795579112337352644521674, 780483508968359313658165556580384615395517565036895260141458029243340195254, 2056729144950667573571141374660805259832627353661365166875185861175250859270, 13980863940658953033332521408174529040518046868479203592803866770514855042951, 100561621535681216730260253661559455580144113239277912036901343352465773657933, 337046464068982074337959984721221045339188092252358827089987045956868002757575, 623554397793207383625782429084009790368992113382992580669923546555559014515518, 750050842948973655166706190586461886599914214600559094819308246400088537253901, 768733150944743843819606340798957077606177684672502154912146752120062953956622, 889350865629220023311155320601441865402590460179497952345561547016138468293690, 993680859005473296999632717340699502170969062766673796176578427820972014544936, 814593682445514716304853736319387674104353740181559548321498008838797918712779, 440449696215378135149019889899139767494642279260859880599913330214141264023223, 154632823321424243789626895612988963432422579828290028225474473428161829320997, 38433163087598976163732149032319383009010060948765492889850826574669903306052, 8432464540565272066950301536414639633990675032027515519947271834320003518785, 1452432393433100671226189150044258962273221416541252638944586750499943257204, 79201161241043758330014863052117583713481848009259938564970138968282261636]
private def den_L_ox_super : Int := 14255325000000000000000000000000000000000000000000000000000000000000000000000000
private theorem cert_L_ox_super {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qSub (qMul doxHi_L cSQ_Lo_L) (qMul (qMul rHi_L r0Hi_L) cHi_L)) s :=
  qEval_pos_of_scaled_cert (cs := cs_L_ox_super) (cden := den_L_ox_super) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_L_oy_sub : List Int := [23166569924921596722649009895653636021224058493837722751495562793241944598, 871241413524287530305762913214909889967194416974652831069666824902562129258, 1090597957827083202853690116337405839765325169374354384723046240649759787290, 9332392559909998160158986402487487106870401183765384025273228916469813512777, 100762796767275104555961343070471317019807980332010943127279333462578862371491, 361149962541191385887714418931745536006142172468967089519082649016809607062025, 638876860387170224835447921018781949100382133233945556577269876357084677714786, 650010023791812519726813820204529736083002832475396509008376380356261544403427, 517619803734368953457084199343164405996578794101585006717097315014908468366994, 618833486019210720563806483534831159991765484327503945737753706972606468318630, 836670286476691438826790943408156629645409668301607747396054100022019831894872, 754045784486985448197565578104584315707654661889135004154431518492710722804933, 404284186031490796906162758800685634420488812396233481322946178491059726583321, 125614146478808267455502102731691247200713861556092928454718975061132210892619, 24934795079608406568698664882433355372705987164093420997517227100174269684604, 5569558584485756132570435737818200087380689885661456911086406742145102915695, 1221267395334466274904293707636639859501461500062893670878851577891099096908, 57164523763037994436128673556497035841315539095787441690043787802030515772]
private def den_L_oy_sub : Int := 14255325000000000000000000000000000000000000000000000000000000000000000000000000
private theorem cert_L_oy_sub {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qSub (qMul (qMul rHi_L r0Hi_L) sLo_L) (qMul doyLo_L cSQ_Lo_L)) s :=
  qEval_pos_of_scaled_cert (cs := cs_L_oy_sub) (cden := den_L_oy_sub) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_L_oy_super : List Int := [29822941645128402293226666403005352980589559465067171122718221022830755238, 99376310989680506528706762647138152851535167626755433698603745882328050226, 7197528665888435569934097780024507941309516824873484944958769361897489259764, 34583720058709890164240419025794154884914094070343035470490348190912748372423, 61231573659088185762864987464479605267343238162461053323047098923264976191377, 80890103179321389442924605523418516088010182924699394001304861367068593677573, 286071661109764199525108096613464747734627631330903517213934824037787266348756, 867219915099721528247292881070492565979589046269013281198512528144688138854299, 1459024882068657565804164915856657020770936245335089813648703414230353404332910, 1439383555258577744570625374109544476864261755389970139548954978866866279737378, 877160767164274032881234612633538308283321313695819044897064003368884453226178, 381175748185553016886790564881788332155237903575099990445524965561652070293127, 186794099458536345213304563701934227614471905712768552878365410843817048440987, 111300829069804864050684408264967970030257510911990199431701143418382201942307, 45678306143558697109918343100392929244648936184439390140553851298529757481030, 9180897939108709572121414974426349095999080375952907624108351651872024537751, 707160023182140953941906395240576899699236936772833865732485885282836518896, 61656132807882357309121722159327639540277572711538762221642881835551979780]
private def den_L_oy_super : Int := 14255325000000000000000000000000000000000000000000000000000000000000000000000000
private theorem cert_L_oy_super {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qSub (qMul doyHi_L cSQ_Hi_L) (qMul (qMul rLo_L r0Lo_L) sHi_L)) s :=
  qEval_pos_of_scaled_cert (cs := cs_L_oy_super) (cden := den_L_oy_super) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_L_oxLo_inc : List Int := [193375813093384, 1369897954791164, 4227663769024308, 7275018863521463, 7539349526237536, 4690284275053806, 1621660417063543, 240171449371361]
private def den_L_oxLo_inc : Int := 570213000000000
private theorem cert_L_oxLo_inc {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (doxLo_L) s :=
  qEval_pos_of_scaled_cert (cs := cs_L_oxLo_inc) (cden := den_L_oxLo_inc) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_L_oxHi_inc : List Int := [193382978093384, 1369953189791164, 4227852964024308, 7275387088521463, 7539784401237536, 4690593440053806, 1621782302063543, 240191944371361]
private def den_L_oxHi_inc : Int := 570213000000000
private theorem cert_L_oxHi_inc {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (doxHi_L) s :=
  qEval_pos_of_scaled_cert (cs := cs_L_oxHi_inc) (cden := den_L_oxHi_inc) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_L_neg_oyLo_dec : List Int := [176251827310976, 1167861102105432, 3378639427315305, 5438349013918753, 5266349262970611, 3053123130228000, 981309003916229, 134669703284931]
private def den_L_neg_oyLo_dec : Int := 570213000000000
private theorem cert_L_neg_oyLo_dec {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qScale (-1) doyLo_L) s :=
  qEval_pos_of_scaled_cert (cs := cs_L_neg_oyLo_dec) (cden := den_L_neg_oyLo_dec) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_L_neg_oyHi_dec : List Int := [176245127310976, 1167809652105432, 3378469567315305, 5438036963918753, 5266005162970611, 3052895580228000, 981225503916229, 134656593284931]
private def den_L_neg_oyHi_dec : Int := 570213000000000
private theorem cert_L_neg_oyHi_dec {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qScale (-1) doyHi_L) s :=
  qEval_pos_of_scaled_cert (cs := cs_L_neg_oyHi_dec) (cden := den_L_neg_oyHi_dec) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_L_neg_drLo : List Int := [503190506, 2789041076, 6125278041, 6670636531, 3606080083, 774861315]
private def den_L_neg_drLo : Int := 2280852000
private theorem cert_L_neg_drLo {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qScale (-1) drLo_L) s :=
  qEval_pos_of_scaled_cert (cs := cs_L_neg_drLo) (cden := den_L_neg_drLo) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_L_neg_drHi : List Int := [503184146, 2788996996, 6125148281, 6670448131, 3605948043, 774825635]
private def den_L_neg_drHi : Int := 2280852000
private theorem cert_L_neg_drHi {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qScale (-1) drHi_L) s :=
  qEval_pos_of_scaled_cert (cs := cs_L_neg_drHi) (cden := den_L_neg_drHi) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_xLo_gt : List Int := [1607049900, 9682296209, 24424272809, 33126104985, 25661411992, 10984001645, 2211249813, 111595675]
private def den_R_xLo_gt : Int := 10000000000
private theorem cert_R_xLo_gt {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qSub xLo_R (qRat 55 100)) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_xLo_gt) (cden := den_R_xLo_gt) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_xHi_lt : List Int := [1792943720, 14117648291, 46975522231, 85873474815, 93338070108, 60415614775, 21588592387, 3288376565]
private def den_R_xHi_lt : Int := 10000000000
private theorem cert_R_xHi_lt {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qSub (qRat 89 100) xHi_R) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_xHi_lt) (cden := den_R_xHi_lt) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_dx_pos : List Int := [319, 1499, 2338, 1388]
private def den_R_dx_pos : Int := 1000000000
private theorem cert_R_dx_pos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (dx_R) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_dx_pos) (cden := den_R_dx_pos) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_neg_dxLo : List Int := [1567053091, 9245231636, 22743049090, 29858771972, 22064227751, 8700504412, 1430080088]
private def den_R_neg_dxLo : Int := 2270924000
private theorem cert_R_neg_dxLo {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qScale (-1) dxLo_R) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_neg_dxLo) (cden := den_R_neg_dxLo) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_neg_dxHi : List Int := [1567042251, 9245154716, 22742813290, 29858381172, 22063863551, 8700324772, 1430043568]
private def den_R_neg_dxHi : Int := 2270924000
private theorem cert_R_neg_dxHi {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qScale (-1) dxHi_R) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_neg_dxHi) (cden := den_R_neg_dxHi) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_one_add_dxLo : List Int := [703870909, 4380312364, 11320810910, 15559708028, 11999632249, 4925039588, 840843912]
private def den_R_one_add_dxLo : Int := 2270924000
private theorem cert_R_one_add_dxLo {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qAdd (qInt 1) dxLo_R) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_one_add_dxLo) (cden := den_R_one_add_dxLo) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_cLo_pos : List Int := [6541919204167787697764576789418338178045062522824412683, 40084461333052757848545028090424944106414792945473523902, 102124832069694552369974411634700913682441097430266190245, 138485939768163281388556904428653700645186430367711746340, 105425377014379510855220646960308902234970257018166190245, 42721490125975092438677745065982689264391465275153523902, 7199761621607017401260687030510511888550894440404412683]
private def den_R_cLo_pos : Int := 7500000000000000000000000000000000000000000000000000000
private theorem cert_R_cLo_pos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (cLo_R) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_cLo_pos) (cden := den_R_cLo_pos) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_neg_sHi : List Int := [11003619307512586263848564354858344865148181825610019451, 61564855431988892290510561289805987019963691343599883294, 142486254035273723091859408353696483594885815897850291765, 174407155120635233249200725450107978117856186460399610980, 118899425779123665518324006906562120900256904411550291765, 42719741583336607484667983843585885175666820532639883294, 6302451355009292101588749801383200326222399528350019451]
private def den_R_neg_sHi : Int := 22500000000000000000000000000000000000000000000000000000
private theorem cert_R_neg_sHi {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qScale (-1) sHi_R) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_neg_sHi) (cden := den_R_neg_sHi) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_negD_Ulo_xLo : List Int := [709539047622537750092191852022843428345045413665364785078257291197129680241054510000, 14380791575566249055855505140394311941108527218496215692193850765789557940448063988200, 138309852943462544190303472046551370503547043057840566722495719276666981514909728343131, 839350005114109875148958727581359315174919348684883779541798008755640467567347722669076, 3604812083005651218186780643711922970937971880914779924456175951941548108835401061057354, 11646977999880004583886416549873625772791886020047487157093425872411429635637757056889830, 29375184458365589862894725086016583483923660823502718964300697477695482700889943961190665, 59224296708498320109003256918110558173180733340495456192246838823357940973558473409473252, 96943484059435619717841053663550562102652477146681866138491287368448946550983231256353763, 130110303382573403387473079880620524347487243879424602678545930873681569847092179512063278, 143965900266808025737183199079342711476831290622467542450879150960665108848552055962934427, 131563129017378284304319629360179824671963283922475615852066091301276600941962637326217508, 99125388424007351038619513838776038531979350732628470484050930837469257123148365741850711, 61242464967209012417677114264506735381789026844476453474728312627750589840512617696417842, 30724460952365463761811428930299718417086843247150873198232724446260764062073038323940723, 12324080584006627546559159628038618308729429946518854469408642411367776355320011027158108, 3859855938935986900142958314530552419937599313970026140240171620609181326667721999466257, 909729117649630905743324277350733571968017631839410225132155315361548580390569542129106, 151796165009430040320214599003800732476021672084608581042619309996282336385120964866094, 15988708754576509108075828849447232034979049559183572137785658223245813537817970993800, 799542715332529034313253715651472800425881387164570205493307393432817750110617486875]
private def den_R_negD_Ulo_xLo : Int := 1250000000000000000000000000000000000000000000000000000000000000000000000000000000000
private theorem cert_R_negD_Ulo_xLo {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qScale (-1) (qDen qUlo xLo_R cLo_R sLo_R)) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_negD_Ulo_xLo) (cden := den_R_negD_Ulo_xLo) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_negD_Ulo_xHi : List Int := [709540989295649502801294278119977888263455995268902918119560516761008598341961118400, 14380834078755019382669854800509720824907804057471614861057869255981021475009539762640, 138310293978851840878626418426925029545362931529732563834131196503967448968039171197531, 839352890883923452067668768025679306348208575777050779811775290177842969392903153157916, 3604825441090234898264702680765795178727358961177803308431718776802582523867950591772274, 11647024510725740316881305544966084853734205265531968876558788511634458550802258663760030, 29375310873914019591306827330115901563182182561936521624684565860612081428063182692797185, 59224571395781882741440982164182146618171346072129310455894664112837195806922794879191932, 96943968720835659517647255300363400040542672241569351473755931630810393178687101021710123, 130111004650335008857934387200441281273132890214284344573290140546272955132430144903422518, 143966736935886496982136270651530479185185587250906392205920577089301192852493175301952627, 131563953554525616696211452334298704454463452103549226928143280432672134695747800223785868, 99126058444230412741962256635391859785895221246631898841420696913057168827806405400323311, 61242911454271412182532226225428976452114671724710482193177912483444070234814058485293402, 30724702553412511846350105354448941361606818492431670809674342124259557220831179673699803, 12324185106608942858974002258818579484263287098059617021602148018659287339045936389907108, 3859891243281153410243102526028599245461069714489078403506625948612063896299219164934937, 909738090048524276869405589804251616105513596919872974542455015932949395450981110650626, 151797779046107451162071021326981569175244778407207954084243493687581709554487244793334, 15988891993919814851346335335252885684213255721098198710952462065256867437971979067960, 799552588982287691139196018758463129818974184630295175872662884517891311058447700475]
private def den_R_negD_Ulo_xHi : Int := 1250000000000000000000000000000000000000000000000000000000000000000000000000000000000
private theorem cert_R_negD_Ulo_xHi {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qScale (-1) (qDen qUlo xHi_R cLo_R sLo_R)) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_negD_Ulo_xHi) (cden := den_R_negD_Ulo_xHi) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_super_Ulo : List Int := [1722923679116743114173165349372611064580274763545142747320916875558678886058087709012519488000, 45283920545534483538583030789089051585189907627767484095450237113559234533417771294229152571200, 589968046697078003843562209959565514332607044532626037988971125432038055309935373960749653264760, 5010874945881033980423581883702219355773270214038835127393859202033844635766287640827747587575511, 30910328429938149536938962886780445696250947851653226050385623360812702483736809618643131594619607, 146789510916903032696986520021605999967462045433435022349445423956228351266821574947808965608330265, 556819048314354106819119304700314183047518553145374998131098294912474710304422333814205889066455672, 1730777147554490690149319644876094264365256973545529161650701918441656211145241297282469990001994288, 4490034617641065553188025242447687721588755638205065932564928285210762891341434056316714290990398126, 9851726492436627113575719883004122590166879698610274144088578385060273384167568002467134365371631827, 18455128641387184257431982761517603258337778032681129821162384361171057359145634687329287706493757149, 29703596377248406913476384154572957673622464455448039184180950392111152559764691250063625167810904101, 41233155081059140507361296395397986255547214716240021750823864153060700086695305793763342283833727764, 49454205777491055882284004844093593216953699623597038676313645227540029468630690679005185653056762292, 51253416853124655763032117327187447487565351028465019641166489350019933354473938758934492025571601250, 45837977419012941854564016089399493173448946422274333181887111615572040406503481041777229598482686090, 35282623964724021723792193662585774807439822122269634340116117072320287209437693599843351811222891338, 23281169976166962106401932268120551844356407770430731829189196121022639243232381115285763636185151552, 13097547203794543453541087155362333665065456727776343227305881112660442509062298031269719218381669884, 6236703444893466159257023823932309523070605921888461008786616881094379721122116471496966771488430523, 2489294849750722614785751380793131409271461159424122448602330915276511649491530090433130197403236421, 821889010557062737870108844096132471062050373201514170857833538360772568400316315876588290148973339, 220361659593717244569765925978242109224185755921637514216218080327691897285784358215990398115401766, 46705224371974390771082506949054386956168797221511434363295488945292207255395004339221617890176382, 7509432585400506639826536338289291966604473173891135327169257833711906690964722562218866791115288, 855709435230939952345643720362982267239364316308054686373007492296740705823102520371645221968005, 60861317215418119911620596033408618389514483306546243986653939474308507092961987847666362372975, 1983740787104102082173098775089636558731116613016783173238827923552281142241974899073992844625]
private def den_R_super_Ulo : Int := 7096637500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private theorem cert_R_super_Ulo {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qSub (qNum qUlo xHi_R cHi_R sHi_R) (qMul dxHi_R (qDen qUlo xHi_R cHi_R sHi_R))) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_super_Ulo) (cden := den_R_super_Ulo) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_sub_Ulo : List Int := [1678786111449254036971984457258158505225725166820771168862463695183056980536972301216319000000, 45989000188021869675803038776700754415535904570942454474881441678184974210690752563423630870000, 601418087912254593750360838280879334939032915101963683399645753757286875897420127619289357021700, 5052092679986138743778743950264933390304979208693075397383692864560665757552434799038852549589749, 30791141931653060958182470437409290036822411086766151660361233818406525317120511957396691776325953, 145243598156505452422689933362503935565414375579925199235032324092264740790309174517168503658173055, 550841859241578094361232324661596404529228688586610202389671121255974664622897121760804277951683808, 1720064871976674319813872251072077811145464720974003612587674436927020297068812365405086925292151792, 4491651034284371913668020323263147488313249947166774312784039217462999170865756103905714951389341214, 9913848144000746719090002219977294821810450606818529291201482196952837354130713544516572589323072953, 18636804466770228865254880735981547198113426313084791427983009332657266217756045235304926582209112851, 30007762218367999216268704816658760167085791376459720809181142368937702580606896971965129175753896819, 41553418168692371718587059969962089448250460585050515048117786647840319599140419387856460851648904156, 49624129386741534748529032743417739858896147924604948562892052522603777533883455908008433783352419068, 51183046980115419983103043555088530022983071165033923271423155027949335618051154572301505578834336670, 45596432712945280793353038977004459931342788031467843422799468663140897453258086638780981390475369510, 35030364296102679001106150425871993599783930051031316507898337632432684214730111643512390257689403982, 23131907002830643061909336326360078308117706436199757198390862827424125538707127111690645345218996168, 13056998226867197223840328869851137548637223567123058616086886393183290297563256156558945301795567376, 6249415844517321121143966746207354865665903157703566894076035369075132063108455969073313856355748497, 2508037725702334621036580372302422097365587905896191252535523517117299395083446490523347747041816979, 831230133267870214824731661621963846856017686272311618087462628933551707996089956373618906455202941, 222869399538764205652535503682063319457547110110787479420617494532216802791587888721157012488493154, 46986987320592433968946542691747688879457200902921053649077283225202313397987634440723699347726098, 7477653126327421820385834928268722668159757621795460772224502158453604185951895884865817255266532, 843146794980703193106476421838151205415085087750238950406314735140504150217063399079380005173975, 60137621640496848436457086337691489926206559771381182229919238133238305342837061951176243725625, 2058268267364953746384521808405619888069559069242949033941782277243824116733828257416581609375]
private def den_R_sub_Ulo : Int := 7096637500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private theorem cert_R_sub_Ulo {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qSub (qMul dxLo_R (qDen qUlo xLo_R cLo_R sLo_R)) (qNum qUlo xLo_R cLo_R sLo_R)) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_sub_Ulo) (cden := den_R_sub_Ulo) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_r0Lo_Ulo : List Int := [9614307040684679995844000257840582143874115063243351592496752469672642383379098630400628036666000, 292192706944170471831568287029460596077620466965454786741161273853755417761027562026375132724863800, 4618451463849942367264617471968838124092824392293485923753346547349044030576766034703168788300494980, 49037294684454509102105435310572169413837143505387501857100383998435636650690247442434202511570648246, 382999381394084448636208008059367440787590038598968116269354486866319099634572066548120918451747957802, 2306621748959052907042067957140900975305263396398373561020106503077590401428117164048045748860321751273, 11052597884143150200843440336788167621611766057665032152147921506820920103770726528206195565557555786166, 43146646034834352729413072421888928706983146840381172478647843766866426462090298025615483872267341358615, 139847331744168739699093382684283179065159836769450445075654062146319408082928538005094241643425180048418, 382253814913239072836090142594985817945836963781664116746019517675268509546081933441773297216387184641105, 892673704901373833547925426868471186750750566552238286423716721962506655788308705037393690868394464163238, 1800706383938088128450928671545812221978393959628944491630487794740758347337214726407629863577078619819831, 3166778887851400643650982450213970619979961740554486959393205324200307313379683342004944139910625787561710, 4892622517988433513588539911227311084697745892038917647698411525955934312360686740609279562875527432640813, 6681050195870672489175828796770398339259233588844561282165590766789757213442376797479079966757558280865972, 8098731480895881368974352962643642014861546368100334793235777999748947000393048178557150641000238122184075, 8736800287870730107406612362927477245683638664773810242844242649318420797654857520136139080447957779773272, 8392914265289971945752398090489806325160080861690856453744316021606297581819318221498632109092614404649120, 7170252794702667280190623769218432066886264910159041529167661349084784132660512769610261562491478862397546, 5430983689225089164788624278420664279532186010904237554504253875941033630322090238112808520798273511744038, 3629985987984083714402822625729702679522661280467771548147431164125136555777481169898076004167696358297072, 2127847102584184605437062576106017082882643905952566832910712282815644531391886403886288912691441635352969, 1085697304977018047371098114786383534131708063190442552612730183280074598747242762925310243338723897808680, 477862831805909275325774526434184863160414352358711801472733293384357657098784783475961323329561264215671, 179509050589247046740341151847744886980970662105789820058333972639490754771177228861878416913409070391156, 56820429862549784977801704771853552874134672913832544883519041811751902843017508183690871630465794259207, 14920925523845152227697330403225287476225859976752972021821300785644691843894496011810472279354320497412, 3188128667842370330973436711834241893636815825878907684654152008057747927700426043946485301599907272765, 540601908751896610685736970391194510771881476885123815396807238920067715967666178729578833392076618416, 70314652951816529102168178332798637168267998264538867874147312509479795940009023597541626007024448497, 6662054987245516650330877497475692439632515437136520339608521508265061565905195218657334885629413910, 417591171528881612824274752869746108065846168105738137140740195206978203176376694805464849140149975, 13376243058372401982680065621811949990311514898166067362514170273084365627834054370156856651258250]
private def den_R_r0Lo_Ulo : Int := 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private theorem cert_R_r0Lo_Ulo {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qSub (qSub (qN0 qUlo px_R cLo_R sLo_R) (qMul r0Lo_R (qD0 qUlo px_R cHi_R sHi_R))) (qScale 8 dx_R)) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_r0Lo_Ulo) (cden := den_R_r0Lo_Ulo) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_r0Hi_Ulo : List Int := [8808681112922943267287144733612601682866478814535375368462991766710328785361768412884368359182000, 324024672527281683078487459560261187040086357369475531801629764947426419418094360563634686373746600, 5348160648759108388806212216904831502643102343958907295970972852814065394115834843915139122828711660, 54788537353172547181544082061418290948057078445370605951845470414923156356736847934761958492021104562, 399874439415211307038032048874901331149919789815684965781221534181709353192230369769813250434024152918, 2245662027234128907388200924482079269980796017780460386381487953306812412782851278129285558370705385015, 10184694498346633096065683746126086842919844500343553265889109944585567751934771857164681087652600702226, 38500652911369820203993213054211118246087479391960982401319428982905797381667943985676365488387667626817, 123826557730200245622909755934170089019464488568403846896313509652620050686709651754821063301167477899614, 343204347614973437825697532810027560102924433271155395551893335365720094637803944887017901385675531373479, 826052278411599235042499627898285063348240154013534661762906821338155268329693398315108247565718006183026, 1734192088376037444907991386814200573218597698525136298731173716473910653149254628656918152005121015350425, 3183725715894353636084805989771535913684287479577888491446760286618329397899282963825169607397691547572874, 5119243548542113309885035266094426169957019021588225037720761713432807866071527013195091704753392910995675, 7217076625506298088860481972510813992234774863968711350389681492344086030073750335782722005910829451591436, 8927227535287716766641254225838673906571385865397035394194535014161595258590971393839577634757210980986821, 9693381691339989934133308220462095042846247362586633451415777606130661658927126124974153197210104120509872, 9241237883404451988635237877806610138905687702275436823340291841748759579804924098152957704358920922803888, 7734819580750415581661194229016616265865063617069126980875754569597829882662160298324316267835259972846006, 5681455718828476195914210552724116759701306725535422864462078358288547176540568270462481675015154937806370, 3659332196334505448749731725289705515652885427261705069867370356018760508771350040265849200158833166326464, 2063826973683353322971392207325232932112260044919788100653977215173210982793022158460883313331076864403815, 1016956431910169848636949136344453098537301670156971465981530851606910215358711365635883697772865714289696, 436254265522626745467887286847746240991656525811879194069913635296453949700915640732407022790807084170753, 162002907832723257027772706477722297312312180746467016141897120219195171496359715829782105847393557525916, 51615470598639054589951546238683724767025470719572255876603429053372464649707778933560189340842353364049, 13916763127970167773454853242363765948227045844175243926990328521517766710032592579816880468791538843092, 3110062492646632430777722405505159162034569423854359664696598333908521622572948801811657975608805772995, 558421858927920978184332785976526639501813121217780717348186622548771994175455026715284617573559713320, 76847085598097686326122954137150661706255161943263920122040157608615767323846627650554382504854536311, 7515671394990718153140979273552877704721383169557677996203552728812847735793999278850162988622815130, 455739684695290380601033727553118766119657858646451691792921740142224622114961419588460930970572425, 12401307269462506885431389799943741081853040423435578942418016820431621572344958694192021451134750]
private def den_R_r0Hi_Ulo : Int := 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private theorem cert_R_r0Hi_Ulo {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qSub (qSub (qMul r0Hi_R (qD0 qUlo px_R cLo_R sLo_R)) (qN0 qUlo px_R cHi_R sHi_R)) (qScale 8 dx_R)) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_r0Hi_Ulo) (cden := den_R_r0Hi_Ulo) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_negD_Uhi_xLo : List Int := [12771702860845549283671092877572368898923114545791367954849839995008605478920765690000, 258854248432575493541134157907899826857344430874261642836372995745123903063229284375800, 2489577353666001230124899186956262524817710836515316225925546143789447822059728355232489, 15108300096132097586354060011724161319681402590448872469509042961845984337365959540660444, 64886617511331385802026804484774210016443796938301067449363275588351792073166042049031726, 209645604052645554180538041252191067489707410038203693901639943263011538531644202117996770, 528753320386765978099801522289726247184489825558920007800606778012327557550698886708417635, 1066037341023674838330886201987659761180129389288135658859706842025093115512080859377187788, 1744982713507016193721956557270112071967583472947460598445715390238117419482352575850370497, 2341985461465575789262723717126489988325878047970969896965909498106860081606690071833196282, 2591386205435695564765694884165663537996800911459289222217180659386393489333165450847475113, 2368136322884722140303215280516663418293870474769033809420163550763949139193797779700416652, 1784256992058296343967785614588603685050772304341307613259350612429395501261514608532216509, 1102364369670305203314506230392345803457895061677252330984818650616528103532616231137704998, 553040297271990766890180539293036444144464629384620967914968209548510333611831302786602737, 221833450563539448579333176342292578254476636800844511818422785415743521489205785872088052, 69477406916808462107349698929982517822184179752046171060295813645076132169264410744669883, 16375124121423304325696433961428608071005666257567772497329948570100504123130409002091014, 2732330970787135551365971946322037117812083087663135082396167601252510085567621760417786, 287796757646916244099613818489201323276713108334210904311172097654137995080943366282200, 14391768879189935318544705834881415327252127665089711594890750259557780224980367875625]
private def den_R_negD_Uhi_xLo : Int := 22500000000000000000000000000000000000000000000000000000000000000000000000000000000000
private theorem cert_R_negD_Uhi_xLo {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qScale (-1) (qDen qUhi xLo_R cLo_R sLo_R)) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_negD_Uhi_xLo) (cden := den_R_negD_Uhi_xLo) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_negD_Uhi_xHi : List Int := [12771737810961565586679136620817448813478568470380603670176560483142029777997064449600, 258855013489973462440500159367499975771424117929616986966444160615878813882815164210160, 2489585292303009628681753780471384141342355103391127956690140706933900090483430700666089, 15108352039988748825132300036846155432469347072423500401490365500361164065588728271268404, 64886857956853923454726510928692607463816933903564337026068729333779376067773307579775206, 209646441247868905659693601099317712844798303811721984004763986593697711848349478403130570, 528755595866638004631096397515752997698048550426946055559891047337779218256994310482901515, 1066042285394779592748667447950821405028196966573845430414374888718883315490628181147482708, 1744991437412218005724202306146403604881802995514967643842808716494921666831229385520421337, 2341998084285286257703249532342025134930416119432976148067758184576857162239876886319541842, 2591401265479109902337898775887124206187643685056602983950189580201718380103383571047420913, 2368151164553375934222816280315227425242563295074840729289680814065818860223192464158495492, 1784269052422312912227737616213459036054466170373255928375192369203774722053146039532995909, 1102372406437429361270222013921355144345297994382253414681263692518864870138217980236220638, 553044646090838148206785501183826354759842536620884531106180913529796765883761328686865257, 221835331970381345278834544934086436906289526912224707470656011832509240655401042291319052, 69478042395021533273372137876646348763076129105457000444624591648005380230433347984214803, 16375285624603403636507435478774002906011916597540273513318080202591833579042551222959894, 2732360023447332267474784072894210579721371192406716366460777421804194476832311793555346, 287800055955096121096854302341285393008129755909214634375338646331213170495344017371240, 14391946604885611092866184967615093065760482388275303575150744472003751509498374734025]
private def den_R_negD_Uhi_xHi : Int := 22500000000000000000000000000000000000000000000000000000000000000000000000000000000000
private theorem cert_R_negD_Uhi_xHi {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qScale (-1) (qDen qUhi xHi_R cLo_R sLo_R)) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_negD_Uhi_xHi) (cden := den_R_negD_Uhi_xHi) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_super_Uhi : List Int := [30997539314109565676722222220396085649141792694409306758798379896337904370166871267211694272000, 814705016691811384930175648938512946588986293464520169143990209585035088490177747043584476452800, 10614175447876763437859865568609045835479281100682639675521874039913323972187738892652066513510440, 90152189865281162760027299972470868986257836596184175892836992713045541590607684733156929031387709, 556125646812457693323724656898331561978924125163839248037961281921013337785731808646345962974633533, 2641018881391248475593453641160617326692554784776262222453653648171558503425102235724857062734870035, 10018388631313739041934578297611713882245784172376414271866080545048547282199241413706083375209513768, 31140977532782370995615059165155813176080081835075550608210961567614778678525651713590130852692115472, 80788221460456307680775973261055706065052610084021766979570871100232221148428736648968135638880662394, 177262933856989641193011343226493268688490185767527526919010841967553898815256821601926540526032925713, 332070116783420108908139013442360280975068884829528208635058130380555368664132674703331230054407112831, 534476575554380533547155158191598944252961267410005778271526123679817345592406751115423476261215200919, 741946816940401337376217083665292271724676859302793294691764139719899412522794981925152889731066199516, 889888292892604746567891306080585628024104104419566157685440879492334674743773282600234692203371599548, 922275091277958988991987782063049027664337283497797949697948161926642026674376447766187186607314173750, 824836216968185981372621664379419310623031652947258221425227003757248819078872746040706990607084105710, 634902320765966506410614102212689935799496707700207758766786957773899051707606907959319719977606309422, 418941805332366944828522735946446524474895990068623361092002588119133559557353431618357688174425975488, 235689811455107969816138964617905805465337714875262548796367697082780438431677951078155480696789859796, 112229480047971691821768065860775445914440019791219259577761668468498173799906550339709748660437308937, 44794873399354121041303102856592575433314008065058635031480038670678949055560249949348605465496874999, 14789870251007621112458318481075962632763227945238193963032769073832757410014045636175995193331590441, 3965386370495381031685731005936904523524915290632564675224572848783167836739675783829263600407451554, 840450521010947591265798468981391631586242631337522742927046608216359139871487248168035051463537258, 135129318134902892733848053599397392373634356879464213333244737063722115146596254623779049168414472, 15397927487040691880590841234881602155283137313556330742677120795020872056473237746888930300007095, 1095132266687539923837273989228177114872342185344791634437019953841970723713753871316274471011525, 35693614958125852728129609811990794094030254388909707231753982852822809091798850800251402922875]
private def den_R_super_Uhi : Int := 127739475000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private theorem cert_R_super_Uhi {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qSub (qNum qUhi xHi_R cHi_R sHi_R) (qMul dxHi_R (qDen qUhi xHi_R cHi_R sHi_R))) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_super_Uhi) (cden := den_R_super_Uhi) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_sub_Uhi : List Int := [30233236994077923416264374666578578442543170702370286986165189122130024284384418038747061000000, 828207558681716864599443553423544643241349896686727780145708043560076018899346400653577996530000, 10830775004216378888629491166224796553569912203706515645060903909865702121405927964215317572512300, 90981227651484373786548266002497616401960626374173522349782602084524580825442783848050278237732231, 554500821258236021520058994118823291691366458365147591392459429075236944720633151723816901793212107, 2615577089388652460782165136451513810638750497492844126056799683451073310488313145072331073989053045, 9919507733111335089186688763121158016527899643787694475169325795262594877898651681490770854619176352, 30974178907442174789273622961290190851951323542831407668118201304266985873182931275161839910952500048, 80882120504854814000353421948887949191051111244846444774568358967930075523959551776045155661497205066, 178517410105756906780780358026471843274993344922267251270698716051385217947680391880377696974262405107, 335584680113305305840254935083088257214084195411276552711935073850902015355421608176755933015957417169, 540327880695101484204551137995295768364269512472555939370828487712481339503307760486186818233141176561, 748211503676482233304333708878214211632838424357858719183540658251620352844560419528270611934541966964, 893521742610932046758863917758250753208982495583363428468756751485860499022519132030989408333006126292, 921581260370422249916837737239203578201278706537297255495793364232267248648407925980257580476074806730, 820983167795292077157025975459784954818162080749594235748580843328357088477869896213044894928117750690, 630731469790464084650022696767348011341355751298974483450433513799322551157483783878035086116003661658, 416493581540705989928473265730747354606217569936835449820471511890491606979631580715205189239014391192, 235092007018282406512742272282731095951026056357566265408788162073372408548642321074917960659296628144, 112520667515919434275707502080747944970949595405804844356882685501011603018264643190318634163893552443, 45157113105781130947594561355112753658735679740279726610116312675008568356213150018142358068767339601, 14966274388586828381705104661809581014518075045717824833715503370725352602864314060588519925638198879, 4012772708212959186666945086567381711527987457170201607494138431500587122516733242888532674653711926, 846009292675452706243394058619056765114936350523039473109270846678306615630003628150072130189649862, 134638225230788661088850888937745400695905025733001457566455389508298663418347786866181596028700108, 15181484725482515635345363810640843053593999292200572867512978204860900519791523511595821807230525, 1082848638171970507219617911266505447947789701658641615556275253503715561716441319802264132661875, 37062548230508228303824560598188012338769397972738078361296835551500246366672048251121753703125]
private def den_R_sub_Uhi : Int := 127739475000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private theorem cert_R_sub_Uhi {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qSub (qMul dxLo_R (qDen qUhi xLo_R cLo_R sLo_R)) (qNum qUhi xLo_R cLo_R sLo_R)) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_sub_Uhi) (cden := den_R_sub_Uhi) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_r0Lo_Uhi : List Int := [173084101060747455867643029674029052283721386351456913564545585554116612463461901968303880214654000, 5260315944704997312977415497664989211432629751422598385900043810901874805022161062516909381699812200, 83145210205627215255295432478801573661862117266750127104886662741246271391903216594722156863719944620, 882801671327342020909212936546679934846206181460763480593608186252432856210745589780479934041902174674, 6894930670581389017895501495012096975931547474063688321864503273557553964591896010966452777247788044238, 41524447150479174269920344431174863873198258116947892616939949741710711762821052483887513138231422653187, 198970330974806668501057721023225904971620364727786523768126909727660229806763675777947986571876895955154, 776726873906721380140487759184293862879856167924804146220083454364486309651571454925582144852874209458685, 2517523702060368595800038873540228985095799333294624886108246335863137260141949452595444633453645801133942, 6881290899384693303232603765357057963932118689021835402794796866135379339520177646209003956390663542095995, 16069782436642163901824632960349440521385572432252078948245989138137627730126860754656455077371510474175522, 32416015839765694788061008150751966861358841903317000214104608285586904108758228706888649839698733047389789, 57007778451690759647870992846015385656811719018115895914535960665636065015325870522074005962289538610002490, 88076037088484070404054052086179837853304506456716377657219353419773602451861191067865039200407241886974447, 120270852957234640432480761065462433904516333068711313325418021236575952466891967895999970426504591830209468, 145791462929886546516296179037222880868612566663482639734172172622145479142787772739282550340213438632722425, 157277550068041874189977109280335443519488926411761028023229987211124391663473230307952377522092346187348168, 151086669287501414604014794131070481047178154489895835767399085526467951118323861712626427856353283162093280, 129076360106540780580760175192856780011433038308539281518878026635408676565831525828954056468518615089311374, 97766383793086329153647556145128561015774684304075190787521696826671465022721540702472157326206827696610722, 65345372399263674622209125321612279308044672809590336798792879688850004793900633726461854374336815286700368, 38304453108905261791341204286785727370053346097641113755303928088829757774542610596933604388907912135293411, 19544149797083716803498711026088767126095179355481494780532005927472746230661817839333827072776346974004920, 8602224042140760055639367232794165282796093410368555626035413789989066325201790288663995135056374603230749, 3231422131383845891483244718087843312728319723801379859389431510198030892433030332485951315923801651219964, 1022850474270045855723234346535624705236766639223901620851060508676360611451296863273342987535034998585933, 268598878116571305200381047598476228508145121899546867573509447734587516336055955506802028226754034326828, 57391241148601588280309259546862800122868741833307078472216599580113782457263353022124566483777342277535, 9731711675475746007419613387641045528526632815449725737799959280122845654360361739607639362881258517904, 1265784468404240099003411310407802709440468751616809621666231083286647309238090952913693612596698852443, 119929032383727863148456104693251370042542297717019449606113648678719655339689021118905447939345794290, 7517416196114993175458291430469783467215296995126230472368048840720452059787899112949521091019774525, 240796540826353712817955050670577954338226307719233849340535966313875557563501882548663840838656750]
private def den_R_r0Lo_Uhi : Int := 225000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private theorem cert_R_r0Lo_Uhi {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qSub (qSub (qN0 qUhi px_R cLo_R sLo_R) (qMul r0Lo_R (qD0 qUhi px_R cHi_R sHi_R))) (qScale 8 dx_R)) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_r0Lo_Uhi) (cden := den_R_r0Lo_Uhi) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_r0Hi_Uhi : List Int := [158529686126122461429942222847034686136326286142139256227412991746118115653648424010541113410458000, 5831596899814907598465556734790108415963056400733526134631345952984376992143912875925106843692985400, 96253808047259789995019556307783322053001175727789314693621581432477174296079508231007109541655701540, 986063307694934710096010449267537575684712772506519528474925057168946632901347279327502638536765312678, 7196798121622651002887854563492543642014888999397329329955402919054562842573749367865001605194892619442, 40416660923406821163573220453995975698710339980861551455093487215038336475602614237514169700084413160285, 183300932387648037194918984038351276912372360254368069806802488672497306722935920645106489231315640740294, 692924508963035955425414874181597142922775800344466280287485010576556558788231181340977839676410604600523, 2228606314427529371039162106620677813869059416638285202033134394005704045633271398886632162209326103014666, 6176956042549830246315412355469185799777190910345681355948650797528205479632428325829371447980788918413101, 14867285302100529051177091403110885524623210215145453182245061047082635180855509183964272083728635363275494, 31212156742835201754196007713748320194867846179429774704325183990035720171373265832666794310890405923933075, 57301304562295071960550646668750547586538894694988863867192147071385978256834622092118442433348535373786606, 92137552342300326819183346842863472370544389541035247284263386765180718663855819981078007057215069206942825, 129895430154894128472487404816348336313878321800543694709523109798224687446227268632718303935643192736465284, 160675799767554028349026292188647568190225172055253415411543114534013504155614925774472494557351824213332599, 174465726003805637475054775402419699514297496604777183999822595537761386192639947890516561532029633023143568, 166328069822855244429000606955067575372474156798988297976855860257061218305369462830339093766265978328297872, 139214943025166470233380320758470522314275798624838959525608221965563953053561745985237505176856082204412114, 102257525836196782033884433151959284345910173379592839591295505252836080428114363920016325099820587733831030, 65862355109320773037389865941746431163058777918574111632702366801296808126364947505725831058490741345674816, 37145680376504394412969886171603586594727105446131498857682050728582828815795766579314284203708920426917485, 18303617524993094122802344553567810641909333029488687513974655072478583418580581290018403820162765749712224, 7851883735842329232087624260769101268584472309000471346957607777033460523348013608420098138739430832663307, 2915793130296447008665603603895391260959958490230396130968478566438254587873111798080464128644628018260404, 928995737359463718360438682579507495258097675056569968492795207240393031505700654412261577595548228343931, 250479518539891271573002251981640236795475900540428209500616566609079402916142164404545659094093349534748, 55976199951780641848527633395183460953455396970410063040977862620076115227869942104676422868615970071905, 10050716181689282102095687981523352371852323897157346331141324415043186999957570662870221650139124913080, 1383126831024731992447142825232668626447073813609093678885534139443716019737028113432128914884162042909, 135270043065980234437755330023253938665786308332258939237491325962688176892390751685836950393762477470, 8202539253736143785013475703896884170427489433439699144154209166366336478405213230956304566579151075, 223199366290648476444675760771115764806184526372992028508150415722010520524994090337926172245810250]
private def den_R_r0Hi_Uhi : Int := 225000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private theorem cert_R_r0Hi_Uhi {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qSub (qSub (qMul r0Hi_R (qD0 qUhi px_R cLo_R sLo_R)) (qN0 qUhi px_R cHi_R sHi_R)) (qScale 8 dx_R)) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_r0Hi_Uhi) (cden := den_R_r0Hi_Uhi) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_r0Lo_pos : List Int := [436109946, 2374037230, 5158764393, 5598367243, 3036700471, 659800214]
private def den_R_r0Lo_pos : Int := 1000000000
private theorem cert_R_r0Lo_pos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (r0Lo_R) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_r0Lo_pos) (cden := den_R_r0Lo_pos) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_r0Hi_lt1 : List Int := [563873742, 2625855194, 4840954167, 4401259733, 1963049057, 340132162]
private def den_R_r0Hi_lt1 : Int := 1000000000
private theorem cert_R_r0Hi_lt1 {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qSub (qInt 1) r0Hi_R) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_r0Hi_lt1) (cden := den_R_r0Hi_lt1) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_rLo_pos : List Int := [7789546444, 45965792028, 112852812928, 147545930585, 108335877057, 42353478854, 6886910143]
private def den_R_rLo_pos : Int := 10000000000
private theorem cert_R_rLo_pos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (rLo_R) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_rLo_pos) (cden := den_R_rLo_pos) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_r_super : List Int := [6296493103083393264, 82248889835692261728, 318210927876139312720, 1009293175717513373526, 2835420720835811711364, 5270588612971794162397, 5986290060938710459554, 4309023488776517984630, 2166679464966716397038, 834198997737941942631, 212224625745789884739, 19749497936415052902]
private def den_R_r_super : Int := 5677310000000000000000000
private theorem cert_R_r_super {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qAdd drHi_R (qMul rHi_R r0Lo_R)) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_r_super) (cden := den_R_r_super) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_r_sub : List Int := [6222189725089706488, 55358387790750868672, 422325178375185588036, 1493920977120710355130, 2920338470614374564752, 4021929297287633087539, 4663764959488428945278, 4321261850731350265882, 2674953776783938629742, 958217213305871800361, 182622979989300994769, 19559459230378432346]
private def den_R_r_sub : Int := 5677310000000000000000000
private theorem cert_R_r_sub {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qSub (qScale (-1) drLo_R) (qMul rLo_R r0Hi_R)) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_r_sub) (cden := den_R_r_sub) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_cLo_pos_sq : List Int := [703488809, 5082732488, 15679930470, 26792985789, 27400927029, 16777969570, 5696974224, 827703524]
private def den_R_cLo_pos_sq : Int := 1000000000
private theorem cert_R_cLo_pos_sq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (cSQ_Lo_R) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_cLo_pos_sq) (cden := den_R_cLo_pos_sq) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_cLo_sq : List Int := [100594088713500, 1544513020276560, 10630116752040279, 46839028986929758, 142187911087168189, 309606083607856214, 503514829270602249, 629413695941847276, 609042826579544962, 450406366097099560, 248554762769466433, 99269213769350910, 27370965016992881, 4693665710503490, 370059556943175]
private def den_R_cLo_sq : Int := 100000000000000000000
private theorem cert_R_cLo_sq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qSub (qSub (qInt 1) (qMul xHi_R xHi_R)) (qMul cSQ_Lo_R cSQ_Lo_R)) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_cLo_sq) (cden := den_R_cLo_sq) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_cHi_sq : List Int := [100808898332500, 1511807717934200, 10940777632418281, 47034395356449362, 139280104160983611, 305565042044113386, 507160303688603591, 638475066130153684, 611215193058476398, 446013434423335840, 246102204375652367, 99493794655255570, 27588741249318519, 4663993196394350, 369902472243225]
private def den_R_cHi_sq : Int := 100000000000000000000
private theorem cert_R_cHi_sq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qSub (qMul cSQ_Hi_R cSQ_Hi_R) (qSub (qInt 1) (qMul xLo_R xLo_R))) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_cHi_sq) (cden := den_R_cHi_sq) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_ox_sub : List Int := [234323440306874353073540928828276103946287133991796939831674611007362010552, 4280061931496588488306631215296802857727128530470244396252658852554221418672, 35173514486420083224317360441787532538879557689312301068522803739578375826236, 180434547186725064392545649976755619952521527472449000657785156428817263535218, 660675984663444079417322952217307736417420723318835877695731401959083037793944, 1837827033654449174090824115274991109152732593242973874162763091100649404880477, 3989308977529508149648494846197148413347685066942558536109509920748959095899184, 6825517063356083674563206955875479815613792078632306560391351076792068472440197, 9238640293734934951785707103934211397424878836745719253529136651873184653718616, 9908771739198561911174144730063129095126679614733886509045753972272546696559690, 8425095409313296352700318548039168780755126341588762055428555807738809916806745, 5669489485277391434406035796085679162041407044142446477694699275935455314845488, 3000277857864031261817358517256794698746348034622934733942015637277517993852591, 1229208200202092873034233597270619918175508877892621458851914206949221425754411, 377340453301417723163270274493607398250552186930090613732019329670254565253891, 81458209471892251789861800778721561861508313283683114458080704537157346582061, 10905806674231746855759951567342030789897290927506431803897161946792023183681, 666280728924111101086941108510570843388496169451160092179467566342829638346]
private def den_R_ox_sub : Int := 42579825000000000000000000000000000000000000000000000000000000000000000000000000
private theorem cert_R_ox_sub {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qSub (qMul (qMul rLo_R r0Lo_R) cLo_R) (qMul doxLo_R cSQ_Hi_R)) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_ox_sub) (cden := den_R_ox_sub) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_ox_super : List Int := [238902158818964420889635728592319206745156989991550039739196656317922531824, 4032676490613463778738897089094737450771282171026076201808690652980964127552, 34245117083922970948434680449809401761539964783028825014902300325269139547392, 184971135737165184627685773345238829029643073459596733963941821676937121471542, 694839430257839662812058424977298300111162649924089200054284622353954938448736, 1916601162303757328107796479847924808225904602300178473702315066735430624173867, 4038259275936222622957206628403789177339425773713315289321252113069397094853120, 6690827197321379113489848371049735665104783960321395768327811639446715687044355, 8884768632109255057252961659170659471576617390563686784620249033324745553363908, 9536359947419734545358346707724424767752791504956193507235608580128134460010886, 8257549325187204022221789824498380362867166298485911956047421304297031072943043, 5703939419872995584181062937044687170961565982868215840772866529036186893161704, 3083366755813620069347903947213061812655523921453944081525178131287450255299745, 1269683646748213987748460287545136296087250391542696716558217707840785897610845, 383693104460432967351950138535336802440326418419331316233670042738021443689973, 80450351609359258717169038402552471441334727889657076270645670370213605217611, 10577254484489057973490179413099447666758099766989396894082866382625554976819, 672259988561069202953503768244958320688800390751407216004683677801771527078]
private def den_R_ox_super : Int := 42579825000000000000000000000000000000000000000000000000000000000000000000000000
private theorem cert_R_ox_super {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qSub (qMul doxHi_R cSQ_Lo_R) (qMul (qMul rHi_R r0Hi_R) cHi_R)) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_ox_super) (cden := den_R_ox_super) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_oy_sub : List Int := [496100911471953428984642620368155971558080277294144734708101490146100364528, 8537080096373131213104694819641940811313360841204003587017810022161829697344, 72100074586226897254241964599220924821345698674983211654405405648955677037824, 382301173385317989005896058759528504324165828254558532917121007186174099140374, 1400678676690850492352509217147311284373245063032735139151561360962898364093792, 3753419777541041011925301949549918934190317354804355293348186100094154668095899, 7657599377469122891644075619752185212604237048130501561567708663335712160240640, 12243833520353099360839739066175316320255140045716267150205821633012592906504435, 15635380138443046256561599576168171031375021811058787920097202623196853387478276, 16085580106959826506686328668129566640443360386234038243121737284038682922282342, 13315585407141099918355500761697609223108925706692671100881545995752712396328371, 8780964593799802823756011153737551381741685949680487887236534333518675721174888, 4533671090786156355595171785762630978743835226757200575662297238050648591713265, 1788258317522209746670207472655228253078349756716860690558682355534920377529965, 520562457283721119647586048445662003972601056197023672939187941174663731912581, 105924981615094507923783628290938118212509591289966029417913378250452284724667, 13581189567450897324198212682759531653157176304687864372003563625851696267043, 834961606349136345961849802111160319230859336376978546365205103743085413766]
private def den_R_oy_sub : Int := 127739475000000000000000000000000000000000000000000000000000000000000000000000000
private theorem cert_R_oy_sub {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qSub (qMul (qMul rHi_R r0Hi_R) sLo_R) (qMul doyLo_R cSQ_Lo_R)) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_oy_sub) (cden := den_R_oy_sub) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_oy_super : List Int := [488646092832726201913307798630639939893491952871303398581746680754333548344, 8940198958445836871549901941689924431851388394572443871417711197038497623984, 73571610786684142372445618448174099235796618693774686476613919100674030711292, 374828334436716193625821550229627816899720147658191992698707044408795448739346, 1347478219240178859146290252507412186380011724649463769644527778485652471878168, 3639412777645884097555561378603397000812663871536678787546801368258246721001069, 7606966181730108095432805202597749480443572037388882959158463178568356134662448, 12471053050977411818905417915643326242294139084951868966777801745363202659621909, 16140723856859187296299551709072285347141506045506902102699032538789517150984152, 16552589236003520871647554385874410766059947637366408971122644407069805816045930, 13475817949696120491032902854419288692693950056986507464754125510588306404692265, 8701965257925361957097749139765613700604809911838150663302308659319282529983536, 4428747527585640082092057079396077794344695288061639954461209935146262579269727, 1747037412548840640288198072618381494217369853919472810834359289189753965114267, 516194931997621760406616439283717699934428243752254550330994440636717453315827, 107177079857076003365367934835899217875552671817312129935625356440593704256317, 13844164407231296778203394613211633262219625881818018015830058765317335501457, 829740042379898203098865580318503427872299643228424970955311991722763049962]
private def den_R_oy_super : Int := 127739475000000000000000000000000000000000000000000000000000000000000000000000000
private theorem cert_R_oy_super {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qSub (qMul doyHi_R cSQ_Hi_R) (qMul (qMul rLo_R r0Lo_R) sHi_R)) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_oy_super) (cden := den_R_oy_super) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_oxLo_inc : List Int := [239126740115662, 1732926627174332, 5380064188241083, 9271473427372570, 9576066115084642, 5927058808738894, 2035426878700032, 299186928338470]
private def den_R_oxLo_inc : Int := 567731000000000
private theorem cert_R_oxLo_inc {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (doxLo_R) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_oxLo_inc) (cden := den_R_oxLo_inc) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_oxHi_inc : List Int := [239145980115662, 1733078817174332, 5380594723241083, 9272516652372570, 9577304065084642, 5927939848738894, 2035773793700032, 299245113338470]
private def den_R_oxHi_inc : Int := 567731000000000
private theorem cert_R_oxHi_inc {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (doxHi_R) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_oxHi_inc) (cden := den_R_oxHi_inc) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_neg_oyLo_dec : List Int := [134083130177188, 900315471333651, 2579950501144782, 4084096717627205, 3852537113599508, 2162546302997628, 667767698572056, 87318000160599]
private def den_R_neg_oyLo_dec : Int := 567731000000000
private theorem cert_R_neg_oyLo_dec {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qScale (-1) doyLo_R) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_neg_oyLo_dec) (cden := den_R_neg_oyLo_dec) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_neg_oyHi_dec : List Int := [134071150177188, 900223321333651, 2579649826144782, 4083556292627205, 3851958463599508, 2162176822997628, 667637323572056, 87298375160599]
private def den_R_neg_oyHi_dec : Int := 567731000000000
private theorem cert_R_neg_oyHi_dec {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qScale (-1) doyHi_R) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_neg_oyHi_dec) (cden := den_R_neg_oyHi_dec) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_neg_drLo : List Int := [771486636, 4123334284, 8773459957, 9294283527, 4904359844, 1032017996]
private def den_R_neg_drLo : Int := 2270924000
private theorem cert_R_neg_drLo {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qScale (-1) drLo_R) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_neg_drLo) (cden := den_R_neg_drLo) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_neg_drHi : List Int := [771454776, 4123135904, 8772947117, 9293616687, 4903930464, 1031909136]
private def den_R_neg_drHi : Int := 2270924000
private theorem cert_R_neg_drHi {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (qScale (-1) drHi_R) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_neg_drHi) (cden := den_R_neg_drHi) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_dcSQ_Lo_inc : List Int := [158310825, 863466012, 1979305017, 2431764960, 1687066763, 625906204, 96950444]
private def den_R_dcSQ_Lo_inc : Int := 1000000000
private theorem cert_R_dcSQ_Lo_inc {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (dcSQ_Lo_R) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_dcSQ_Lo_inc) (cden := den_R_dcSQ_Lo_inc) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_dcSQ_Hi_inc : List Int := [158312993, 863481396, 1979352177, 2431843120, 1687139603, 625942132, 96957748]
private def den_R_dcSQ_Hi_inc : Int := 1000000000
private theorem cert_R_dcSQ_Hi_inc {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (dcSQ_Hi_R) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_dcSQ_Hi_inc) (cden := den_R_dcSQ_Hi_inc) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_dcLo_inc : List Int := [208236527011507915489391838478728759536104452131761951, 956839368531328874305920704319276708202057533291190245, 1739622756427908671443266686789361801448725345517619510, 1560922188257049813802968638818626751080434242382380490, 689174150279110120736857852323910463004203084858809755, 119269900916752992221594279270095516728475341818238049]
private def den_R_dcLo_inc : Int := 1875000000000000000000000000000000000000000000000000000
private theorem cert_R_dcLo_inc {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (dcLo_R) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_dcLo_inc) (cden := den_R_dcLo_inc) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_dcHi_inc : List Int := [208236527011507915489391838478728759536104452131761951, 956839368531328874305920704319276708202057533291190245, 1739622756427908671443266686789361801448725345517619510, 1560922188257049813802968638818626751080434242382380490, 689174150279110120736857852323910463004203084858809755, 119269900916752992221594279270095516728475341818238049]
private def den_R_dcHi_inc : Int := 1875000000000000000000000000000000000000000000000000000
private theorem cert_R_dcHi_inc {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (dcHi_R) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_dcHi_inc) (cden := den_R_dcHi_inc) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_dsLo_inc : List Int := [371405034423885441048402069945340180910449967505019451, 1904314090783084605736165811803080659170568743524902745, 3893629231599099384986288088705166668831225350850194510, 3968646853784253139525512393672954229378411811249805490, 2016678636797024467775674549599567993514975513325097255, 408752787773404572927957086273890268194368613544980549]
private def den_R_dsLo_inc : Int := 1875000000000000000000000000000000000000000000000000000
private theorem cert_R_dsLo_inc {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (dsLo_R) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_dsLo_inc) (cden := den_R_dsLo_inc) (by decide) (by decide) (by decide) (by decide) (by decide) hs
private def cs_R_dsHi_inc : List Int := [371405034423885441048402069945340180910449967505019451, 1904314090783084605736165811803080659170568743524902745, 3893629231599099384986288088705166668831225350850194510, 3968646853784253139525512393672954229378411811249805490, 2016678636797024467775674549599567993514975513325097255, 408752787773404572927957086273890268194368613544980549]
private def den_R_dsHi_inc : Int := 1875000000000000000000000000000000000000000000000000000
private theorem cert_R_dsHi_inc {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < qEval (dsHi_R) s :=
  qEval_pos_of_scaled_cert (cs := cs_R_dsHi_inc) (cden := den_R_dsHi_inc) (by decide) (by decide) (by decide) (by decide) (by decide) hs

/-! ### 导数多项式与 `QPoly` 的精确匹配定理 -/

private theorem hd_xLo_L (g : ℝ) : HasDerivAt (fun t => qEval xLo_L ((t - aL) / hL)) (qEval dxLo_L ((g - aL) / hL)) g := by
  have h := hasDerivAt_qComp xLo_L aL hL (by unfold hL bL aL; norm_num) g
  have hEq : ∀ s : ℝ, polyEval (polyDerivList xLo_L.num) s / ((xLo_L.den : ℝ) * hL) = qEval dxLo_L s := by
    intro s; unfold qEval
    have hden_eq : (xLo_L.den : ℝ) * hL = ((xLo_L.den * 570213 : Int) : ℝ) / (2500000 : ℝ) := by unfold hL bL aL; push_cast; ring
    rw [hden_eq]; have hl : polyTrim (polyScale (dxLo_L.den * 2500000) (polyDerivList xLo_L.num)) = polyTrim (polyScale (xLo_L.den * 570213) dxLo_L.num) := by decide
    have hv := congrArg (fun p => polyEval p s) hl
    rw [polyEval_trim, polyEval_trim, polyEval_scale, polyEval_scale] at hv
    have hd1 : (dxLo_L.den : ℝ) ≠ 0 := by norm_num [dxLo_L]
    have hd2 : (xLo_L.den : ℝ) ≠ 0 := by norm_num [xLo_L]
    have hd3 : ((xLo_L.den * 570213 : Int) : ℝ) ≠ 0 := by push_cast; norm_num [xLo_L]
    field_simp [hd1, hd2, hd3]; push_cast at hv ⊢; linarith
  rwa [hEq] at h
private theorem hd_xHi_L (g : ℝ) : HasDerivAt (fun t => qEval xHi_L ((t - aL) / hL)) (qEval dxHi_L ((g - aL) / hL)) g := by
  have h := hasDerivAt_qComp xHi_L aL hL (by unfold hL bL aL; norm_num) g
  have hEq : ∀ s : ℝ, polyEval (polyDerivList xHi_L.num) s / ((xHi_L.den : ℝ) * hL) = qEval dxHi_L s := by
    intro s; unfold qEval
    have hden_eq : (xHi_L.den : ℝ) * hL = ((xHi_L.den * 570213 : Int) : ℝ) / (2500000 : ℝ) := by unfold hL bL aL; push_cast; ring
    rw [hden_eq]; have hl : polyTrim (polyScale (dxHi_L.den * 2500000) (polyDerivList xHi_L.num)) = polyTrim (polyScale (xHi_L.den * 570213) dxHi_L.num) := by decide
    have hv := congrArg (fun p => polyEval p s) hl
    rw [polyEval_trim, polyEval_trim, polyEval_scale, polyEval_scale] at hv
    have hd1 : (dxHi_L.den : ℝ) ≠ 0 := by norm_num [dxHi_L]
    have hd2 : (xHi_L.den : ℝ) ≠ 0 := by norm_num [xHi_L]
    have hd3 : ((xHi_L.den * 570213 : Int) : ℝ) ≠ 0 := by push_cast; norm_num [xHi_L]
    field_simp [hd1, hd2, hd3]; push_cast at hv ⊢; linarith
  rwa [hEq] at h
private theorem hd_rLo_L (g : ℝ) : HasDerivAt (fun t => qEval rLo_L ((t - aL) / hL)) (qEval drLo_L ((g - aL) / hL)) g := by
  have h := hasDerivAt_qComp rLo_L aL hL (by unfold hL bL aL; norm_num) g
  have hEq : ∀ s : ℝ, polyEval (polyDerivList rLo_L.num) s / ((rLo_L.den : ℝ) * hL) = qEval drLo_L s := by
    intro s; unfold qEval
    have hden_eq : (rLo_L.den : ℝ) * hL = ((rLo_L.den * 570213 : Int) : ℝ) / (2500000 : ℝ) := by unfold hL bL aL; push_cast; ring
    rw [hden_eq]; have hl : polyTrim (polyScale (drLo_L.den * 2500000) (polyDerivList rLo_L.num)) = polyTrim (polyScale (rLo_L.den * 570213) drLo_L.num) := by decide
    have hv := congrArg (fun p => polyEval p s) hl
    rw [polyEval_trim, polyEval_trim, polyEval_scale, polyEval_scale] at hv
    have hd1 : (drLo_L.den : ℝ) ≠ 0 := by norm_num [drLo_L]
    have hd2 : (rLo_L.den : ℝ) ≠ 0 := by norm_num [rLo_L]
    have hd3 : ((rLo_L.den * 570213 : Int) : ℝ) ≠ 0 := by push_cast; norm_num [rLo_L]
    field_simp [hd1, hd2, hd3]; push_cast at hv ⊢; linarith
  rwa [hEq] at h
private theorem hd_rHi_L (g : ℝ) : HasDerivAt (fun t => qEval rHi_L ((t - aL) / hL)) (qEval drHi_L ((g - aL) / hL)) g := by
  have h := hasDerivAt_qComp rHi_L aL hL (by unfold hL bL aL; norm_num) g
  have hEq : ∀ s : ℝ, polyEval (polyDerivList rHi_L.num) s / ((rHi_L.den : ℝ) * hL) = qEval drHi_L s := by
    intro s; unfold qEval
    have hden_eq : (rHi_L.den : ℝ) * hL = ((rHi_L.den * 570213 : Int) : ℝ) / (2500000 : ℝ) := by unfold hL bL aL; push_cast; ring
    rw [hden_eq]; have hl : polyTrim (polyScale (drHi_L.den * 2500000) (polyDerivList rHi_L.num)) = polyTrim (polyScale (rHi_L.den * 570213) drHi_L.num) := by decide
    have hv := congrArg (fun p => polyEval p s) hl
    rw [polyEval_trim, polyEval_trim, polyEval_scale, polyEval_scale] at hv
    have hd1 : (drHi_L.den : ℝ) ≠ 0 := by norm_num [drHi_L]
    have hd2 : (rHi_L.den : ℝ) ≠ 0 := by norm_num [rHi_L]
    have hd3 : ((rHi_L.den * 570213 : Int) : ℝ) ≠ 0 := by push_cast; norm_num [rHi_L]
    field_simp [hd1, hd2, hd3]; push_cast at hv ⊢; linarith
  rwa [hEq] at h
private theorem hd_oxLo_L (g : ℝ) : HasDerivAt (fun t => qEval oxLo_L ((t - aL) / hL)) (qEval doxLo_L ((g - aL) / hL)) g := by
  have h := hasDerivAt_qComp oxLo_L aL hL (by unfold hL bL aL; norm_num) g
  have hEq : ∀ s : ℝ, polyEval (polyDerivList oxLo_L.num) s / ((oxLo_L.den : ℝ) * hL) = qEval doxLo_L s := by
    intro s; unfold qEval
    have hden_eq : (oxLo_L.den : ℝ) * hL = ((oxLo_L.den * 570213 : Int) : ℝ) / (2500000 : ℝ) := by unfold hL bL aL; push_cast; ring
    rw [hden_eq]; have hl : polyTrim (polyScale (doxLo_L.den * 2500000) (polyDerivList oxLo_L.num)) = polyTrim (polyScale (oxLo_L.den * 570213) doxLo_L.num) := by decide
    have hv := congrArg (fun p => polyEval p s) hl
    rw [polyEval_trim, polyEval_trim, polyEval_scale, polyEval_scale] at hv
    have hd1 : (doxLo_L.den : ℝ) ≠ 0 := by norm_num [doxLo_L]
    have hd2 : (oxLo_L.den : ℝ) ≠ 0 := by norm_num [oxLo_L]
    have hd3 : ((oxLo_L.den * 570213 : Int) : ℝ) ≠ 0 := by push_cast; norm_num [oxLo_L]
    field_simp [hd1, hd2, hd3]; push_cast at hv ⊢; linarith
  rwa [hEq] at h
private theorem hd_oxHi_L (g : ℝ) : HasDerivAt (fun t => qEval oxHi_L ((t - aL) / hL)) (qEval doxHi_L ((g - aL) / hL)) g := by
  have h := hasDerivAt_qComp oxHi_L aL hL (by unfold hL bL aL; norm_num) g
  have hEq : ∀ s : ℝ, polyEval (polyDerivList oxHi_L.num) s / ((oxHi_L.den : ℝ) * hL) = qEval doxHi_L s := by
    intro s; unfold qEval
    have hden_eq : (oxHi_L.den : ℝ) * hL = ((oxHi_L.den * 570213 : Int) : ℝ) / (2500000 : ℝ) := by unfold hL bL aL; push_cast; ring
    rw [hden_eq]; have hl : polyTrim (polyScale (doxHi_L.den * 2500000) (polyDerivList oxHi_L.num)) = polyTrim (polyScale (oxHi_L.den * 570213) doxHi_L.num) := by decide
    have hv := congrArg (fun p => polyEval p s) hl
    rw [polyEval_trim, polyEval_trim, polyEval_scale, polyEval_scale] at hv
    have hd1 : (doxHi_L.den : ℝ) ≠ 0 := by norm_num [doxHi_L]
    have hd2 : (oxHi_L.den : ℝ) ≠ 0 := by norm_num [oxHi_L]
    have hd3 : ((oxHi_L.den * 570213 : Int) : ℝ) ≠ 0 := by push_cast; norm_num [oxHi_L]
    field_simp [hd1, hd2, hd3]; push_cast at hv ⊢; linarith
  rwa [hEq] at h
private theorem hd_oyLo_L (g : ℝ) : HasDerivAt (fun t => qEval oyLo_L ((t - aL) / hL)) (qEval doyLo_L ((g - aL) / hL)) g := by
  have h := hasDerivAt_qComp oyLo_L aL hL (by unfold hL bL aL; norm_num) g
  have hEq : ∀ s : ℝ, polyEval (polyDerivList oyLo_L.num) s / ((oyLo_L.den : ℝ) * hL) = qEval doyLo_L s := by
    intro s; unfold qEval
    have hden_eq : (oyLo_L.den : ℝ) * hL = ((oyLo_L.den * 570213 : Int) : ℝ) / (2500000 : ℝ) := by unfold hL bL aL; push_cast; ring
    rw [hden_eq]; have hl : polyTrim (polyScale (doyLo_L.den * 2500000) (polyDerivList oyLo_L.num)) = polyTrim (polyScale (oyLo_L.den * 570213) doyLo_L.num) := by decide
    have hv := congrArg (fun p => polyEval p s) hl
    rw [polyEval_trim, polyEval_trim, polyEval_scale, polyEval_scale] at hv
    have hd1 : (doyLo_L.den : ℝ) ≠ 0 := by norm_num [doyLo_L]
    have hd2 : (oyLo_L.den : ℝ) ≠ 0 := by norm_num [oyLo_L]
    have hd3 : ((oyLo_L.den * 570213 : Int) : ℝ) ≠ 0 := by push_cast; norm_num [oyLo_L]
    field_simp [hd1, hd2, hd3]; push_cast at hv ⊢; linarith
  rwa [hEq] at h
private theorem hd_oyHi_L (g : ℝ) : HasDerivAt (fun t => qEval oyHi_L ((t - aL) / hL)) (qEval doyHi_L ((g - aL) / hL)) g := by
  have h := hasDerivAt_qComp oyHi_L aL hL (by unfold hL bL aL; norm_num) g
  have hEq : ∀ s : ℝ, polyEval (polyDerivList oyHi_L.num) s / ((oyHi_L.den : ℝ) * hL) = qEval doyHi_L s := by
    intro s; unfold qEval
    have hden_eq : (oyHi_L.den : ℝ) * hL = ((oyHi_L.den * 570213 : Int) : ℝ) / (2500000 : ℝ) := by unfold hL bL aL; push_cast; ring
    rw [hden_eq]; have hl : polyTrim (polyScale (doyHi_L.den * 2500000) (polyDerivList oyHi_L.num)) = polyTrim (polyScale (oyHi_L.den * 570213) doyHi_L.num) := by decide
    have hv := congrArg (fun p => polyEval p s) hl
    rw [polyEval_trim, polyEval_trim, polyEval_scale, polyEval_scale] at hv
    have hd1 : (doyHi_L.den : ℝ) ≠ 0 := by norm_num [doyHi_L]
    have hd2 : (oyHi_L.den : ℝ) ≠ 0 := by norm_num [oyHi_L]
    have hd3 : ((oyHi_L.den * 570213 : Int) : ℝ) ≠ 0 := by push_cast; norm_num [oyHi_L]
    field_simp [hd1, hd2, hd3]; push_cast at hv ⊢; linarith
  rwa [hEq] at h
private theorem hd_xLo_R (g : ℝ) : HasDerivAt (fun t => qEval xLo_R ((t - aR) / hR)) (qEval dxLo_R ((g - aR) / hR)) g := by
  have h := hasDerivAt_qComp xLo_R aR hR (by unfold hR bR aR; norm_num) g
  have hEq : ∀ s : ℝ, polyEval (polyDerivList xLo_R.num) s / ((xLo_R.den : ℝ) * hR) = qEval dxLo_R s := by
    intro s; unfold qEval
    have hden_eq : (xLo_R.den : ℝ) * hR = ((xLo_R.den * 567731 : Int) : ℝ) / (2500000 : ℝ) := by unfold hR bR aR; push_cast; ring
    rw [hden_eq]; have hl : polyTrim (polyScale (dxLo_R.den * 2500000) (polyDerivList xLo_R.num)) = polyTrim (polyScale (xLo_R.den * 567731) dxLo_R.num) := by decide
    have hv := congrArg (fun p => polyEval p s) hl
    rw [polyEval_trim, polyEval_trim, polyEval_scale, polyEval_scale] at hv
    have hd1 : (dxLo_R.den : ℝ) ≠ 0 := by norm_num [dxLo_R]
    have hd2 : (xLo_R.den : ℝ) ≠ 0 := by norm_num [xLo_R]
    have hd3 : ((xLo_R.den * 567731 : Int) : ℝ) ≠ 0 := by push_cast; norm_num [xLo_R]
    field_simp [hd1, hd2, hd3]; push_cast at hv ⊢; linarith
  rwa [hEq] at h
private theorem hd_xHi_R (g : ℝ) : HasDerivAt (fun t => qEval xHi_R ((t - aR) / hR)) (qEval dxHi_R ((g - aR) / hR)) g := by
  have h := hasDerivAt_qComp xHi_R aR hR (by unfold hR bR aR; norm_num) g
  have hEq : ∀ s : ℝ, polyEval (polyDerivList xHi_R.num) s / ((xHi_R.den : ℝ) * hR) = qEval dxHi_R s := by
    intro s; unfold qEval
    have hden_eq : (xHi_R.den : ℝ) * hR = ((xHi_R.den * 567731 : Int) : ℝ) / (2500000 : ℝ) := by unfold hR bR aR; push_cast; ring
    rw [hden_eq]; have hl : polyTrim (polyScale (dxHi_R.den * 2500000) (polyDerivList xHi_R.num)) = polyTrim (polyScale (xHi_R.den * 567731) dxHi_R.num) := by decide
    have hv := congrArg (fun p => polyEval p s) hl
    rw [polyEval_trim, polyEval_trim, polyEval_scale, polyEval_scale] at hv
    have hd1 : (dxHi_R.den : ℝ) ≠ 0 := by norm_num [dxHi_R]
    have hd2 : (xHi_R.den : ℝ) ≠ 0 := by norm_num [xHi_R]
    have hd3 : ((xHi_R.den * 567731 : Int) : ℝ) ≠ 0 := by push_cast; norm_num [xHi_R]
    field_simp [hd1, hd2, hd3]; push_cast at hv ⊢; linarith
  rwa [hEq] at h
private theorem hd_rLo_R (g : ℝ) : HasDerivAt (fun t => qEval rLo_R ((t - aR) / hR)) (qEval drLo_R ((g - aR) / hR)) g := by
  have h := hasDerivAt_qComp rLo_R aR hR (by unfold hR bR aR; norm_num) g
  have hEq : ∀ s : ℝ, polyEval (polyDerivList rLo_R.num) s / ((rLo_R.den : ℝ) * hR) = qEval drLo_R s := by
    intro s; unfold qEval
    have hden_eq : (rLo_R.den : ℝ) * hR = ((rLo_R.den * 567731 : Int) : ℝ) / (2500000 : ℝ) := by unfold hR bR aR; push_cast; ring
    rw [hden_eq]; have hl : polyTrim (polyScale (drLo_R.den * 2500000) (polyDerivList rLo_R.num)) = polyTrim (polyScale (rLo_R.den * 567731) drLo_R.num) := by decide
    have hv := congrArg (fun p => polyEval p s) hl
    rw [polyEval_trim, polyEval_trim, polyEval_scale, polyEval_scale] at hv
    have hd1 : (drLo_R.den : ℝ) ≠ 0 := by norm_num [drLo_R]
    have hd2 : (rLo_R.den : ℝ) ≠ 0 := by norm_num [rLo_R]
    have hd3 : ((rLo_R.den * 567731 : Int) : ℝ) ≠ 0 := by push_cast; norm_num [rLo_R]
    field_simp [hd1, hd2, hd3]; push_cast at hv ⊢; linarith
  rwa [hEq] at h
private theorem hd_rHi_R (g : ℝ) : HasDerivAt (fun t => qEval rHi_R ((t - aR) / hR)) (qEval drHi_R ((g - aR) / hR)) g := by
  have h := hasDerivAt_qComp rHi_R aR hR (by unfold hR bR aR; norm_num) g
  have hEq : ∀ s : ℝ, polyEval (polyDerivList rHi_R.num) s / ((rHi_R.den : ℝ) * hR) = qEval drHi_R s := by
    intro s; unfold qEval
    have hden_eq : (rHi_R.den : ℝ) * hR = ((rHi_R.den * 567731 : Int) : ℝ) / (2500000 : ℝ) := by unfold hR bR aR; push_cast; ring
    rw [hden_eq]; have hl : polyTrim (polyScale (drHi_R.den * 2500000) (polyDerivList rHi_R.num)) = polyTrim (polyScale (rHi_R.den * 567731) drHi_R.num) := by decide
    have hv := congrArg (fun p => polyEval p s) hl
    rw [polyEval_trim, polyEval_trim, polyEval_scale, polyEval_scale] at hv
    have hd1 : (drHi_R.den : ℝ) ≠ 0 := by norm_num [drHi_R]
    have hd2 : (rHi_R.den : ℝ) ≠ 0 := by norm_num [rHi_R]
    have hd3 : ((rHi_R.den * 567731 : Int) : ℝ) ≠ 0 := by push_cast; norm_num [rHi_R]
    field_simp [hd1, hd2, hd3]; push_cast at hv ⊢; linarith
  rwa [hEq] at h
private theorem hd_oxLo_R (g : ℝ) : HasDerivAt (fun t => qEval oxLo_R ((t - aR) / hR)) (qEval doxLo_R ((g - aR) / hR)) g := by
  have h := hasDerivAt_qComp oxLo_R aR hR (by unfold hR bR aR; norm_num) g
  have hEq : ∀ s : ℝ, polyEval (polyDerivList oxLo_R.num) s / ((oxLo_R.den : ℝ) * hR) = qEval doxLo_R s := by
    intro s; unfold qEval
    have hden_eq : (oxLo_R.den : ℝ) * hR = ((oxLo_R.den * 567731 : Int) : ℝ) / (2500000 : ℝ) := by unfold hR bR aR; push_cast; ring
    rw [hden_eq]; have hl : polyTrim (polyScale (doxLo_R.den * 2500000) (polyDerivList oxLo_R.num)) = polyTrim (polyScale (oxLo_R.den * 567731) doxLo_R.num) := by decide
    have hv := congrArg (fun p => polyEval p s) hl
    rw [polyEval_trim, polyEval_trim, polyEval_scale, polyEval_scale] at hv
    have hd1 : (doxLo_R.den : ℝ) ≠ 0 := by norm_num [doxLo_R]
    have hd2 : (oxLo_R.den : ℝ) ≠ 0 := by norm_num [oxLo_R]
    have hd3 : ((oxLo_R.den * 567731 : Int) : ℝ) ≠ 0 := by push_cast; norm_num [oxLo_R]
    field_simp [hd1, hd2, hd3]; push_cast at hv ⊢; linarith
  rwa [hEq] at h
private theorem hd_oxHi_R (g : ℝ) : HasDerivAt (fun t => qEval oxHi_R ((t - aR) / hR)) (qEval doxHi_R ((g - aR) / hR)) g := by
  have h := hasDerivAt_qComp oxHi_R aR hR (by unfold hR bR aR; norm_num) g
  have hEq : ∀ s : ℝ, polyEval (polyDerivList oxHi_R.num) s / ((oxHi_R.den : ℝ) * hR) = qEval doxHi_R s := by
    intro s; unfold qEval
    have hden_eq : (oxHi_R.den : ℝ) * hR = ((oxHi_R.den * 567731 : Int) : ℝ) / (2500000 : ℝ) := by unfold hR bR aR; push_cast; ring
    rw [hden_eq]; have hl : polyTrim (polyScale (doxHi_R.den * 2500000) (polyDerivList oxHi_R.num)) = polyTrim (polyScale (oxHi_R.den * 567731) doxHi_R.num) := by decide
    have hv := congrArg (fun p => polyEval p s) hl
    rw [polyEval_trim, polyEval_trim, polyEval_scale, polyEval_scale] at hv
    have hd1 : (doxHi_R.den : ℝ) ≠ 0 := by norm_num [doxHi_R]
    have hd2 : (oxHi_R.den : ℝ) ≠ 0 := by norm_num [oxHi_R]
    have hd3 : ((oxHi_R.den * 567731 : Int) : ℝ) ≠ 0 := by push_cast; norm_num [oxHi_R]
    field_simp [hd1, hd2, hd3]; push_cast at hv ⊢; linarith
  rwa [hEq] at h
private theorem hd_oyLo_R (g : ℝ) : HasDerivAt (fun t => qEval oyLo_R ((t - aR) / hR)) (qEval doyLo_R ((g - aR) / hR)) g := by
  have h := hasDerivAt_qComp oyLo_R aR hR (by unfold hR bR aR; norm_num) g
  have hEq : ∀ s : ℝ, polyEval (polyDerivList oyLo_R.num) s / ((oyLo_R.den : ℝ) * hR) = qEval doyLo_R s := by
    intro s; unfold qEval
    have hden_eq : (oyLo_R.den : ℝ) * hR = ((oyLo_R.den * 567731 : Int) : ℝ) / (2500000 : ℝ) := by unfold hR bR aR; push_cast; ring
    rw [hden_eq]; have hl : polyTrim (polyScale (doyLo_R.den * 2500000) (polyDerivList oyLo_R.num)) = polyTrim (polyScale (oyLo_R.den * 567731) doyLo_R.num) := by decide
    have hv := congrArg (fun p => polyEval p s) hl
    rw [polyEval_trim, polyEval_trim, polyEval_scale, polyEval_scale] at hv
    have hd1 : (doyLo_R.den : ℝ) ≠ 0 := by norm_num [doyLo_R]
    have hd2 : (oyLo_R.den : ℝ) ≠ 0 := by norm_num [oyLo_R]
    have hd3 : ((oyLo_R.den * 567731 : Int) : ℝ) ≠ 0 := by push_cast; norm_num [oyLo_R]
    field_simp [hd1, hd2, hd3]; push_cast at hv ⊢; linarith
  rwa [hEq] at h
private theorem hd_oyHi_R (g : ℝ) : HasDerivAt (fun t => qEval oyHi_R ((t - aR) / hR)) (qEval doyHi_R ((g - aR) / hR)) g := by
  have h := hasDerivAt_qComp oyHi_R aR hR (by unfold hR bR aR; norm_num) g
  have hEq : ∀ s : ℝ, polyEval (polyDerivList oyHi_R.num) s / ((oyHi_R.den : ℝ) * hR) = qEval doyHi_R s := by
    intro s; unfold qEval
    have hden_eq : (oyHi_R.den : ℝ) * hR = ((oyHi_R.den * 567731 : Int) : ℝ) / (2500000 : ℝ) := by unfold hR bR aR; push_cast; ring
    rw [hden_eq]; have hl : polyTrim (polyScale (doyHi_R.den * 2500000) (polyDerivList oyHi_R.num)) = polyTrim (polyScale (oyHi_R.den * 567731) doyHi_R.num) := by decide
    have hv := congrArg (fun p => polyEval p s) hl
    rw [polyEval_trim, polyEval_trim, polyEval_scale, polyEval_scale] at hv
    have hd1 : (doyHi_R.den : ℝ) ≠ 0 := by norm_num [doyHi_R]
    have hd2 : (oyHi_R.den : ℝ) ≠ 0 := by norm_num [oyHi_R]
    have hd3 : ((oyHi_R.den * 567731 : Int) : ℝ) ≠ 0 := by push_cast; norm_num [oyHi_R]
    field_simp [hd1, hd2, hd3]; push_cast at hv ⊢; linarith
  rwa [hEq] at h
private theorem hd_cSQ_Lo_R (s : ℝ) : HasDerivAt (fun t => qEval cSQ_Lo_R t) (qEval dcSQ_Lo_R s) s := by
  have h := hasDerivAt_qEval cSQ_Lo_R s
  have hl : polyTrim (polyScale dcSQ_Lo_R.den (polyDerivList cSQ_Lo_R.num)) = polyTrim (polyScale cSQ_Lo_R.den dcSQ_Lo_R.num) := by decide
  have hv := congrArg (fun p => polyEval p s) hl
  rw [polyEval_trim, polyEval_trim, polyEval_scale, polyEval_scale] at hv
  have hEq : polyEval (polyDerivList cSQ_Lo_R.num) s / (cSQ_Lo_R.den : ℝ) = qEval dcSQ_Lo_R s := by
    unfold qEval
    have d1 : (cSQ_Lo_R.den : ℝ) ≠ 0 := by norm_num [cSQ_Lo_R]
    have d2 : (dcSQ_Lo_R.den : ℝ) ≠ 0 := by norm_num [dcSQ_Lo_R]
    field_simp [d1, d2]; linarith
  rwa [hEq] at h
private theorem hd_cSQ_Hi_R (s : ℝ) : HasDerivAt (fun t => qEval cSQ_Hi_R t) (qEval dcSQ_Hi_R s) s := by
  have h := hasDerivAt_qEval cSQ_Hi_R s
  have hl : polyTrim (polyScale dcSQ_Hi_R.den (polyDerivList cSQ_Hi_R.num)) = polyTrim (polyScale cSQ_Hi_R.den dcSQ_Hi_R.num) := by decide
  have hv := congrArg (fun p => polyEval p s) hl
  rw [polyEval_trim, polyEval_trim, polyEval_scale, polyEval_scale] at hv
  have hEq : polyEval (polyDerivList cSQ_Hi_R.num) s / (cSQ_Hi_R.den : ℝ) = qEval dcSQ_Hi_R s := by
    unfold qEval
    have d1 : (cSQ_Hi_R.den : ℝ) ≠ 0 := by norm_num [cSQ_Hi_R]
    have d2 : (dcSQ_Hi_R.den : ℝ) ≠ 0 := by norm_num [dcSQ_Hi_R]
    field_simp [d1, d2]; linarith
  rwa [hEq] at h
private theorem hd_cLo_R (s : ℝ) : HasDerivAt (fun t => qEval cLo_R t) (qEval dcLo_R s) s := by
  have h := hasDerivAt_qEval cLo_R s
  have hl : polyTrim (polyScale dcLo_R.den (polyDerivList cLo_R.num)) = polyTrim (polyScale cLo_R.den dcLo_R.num) := by decide
  have hv := congrArg (fun p => polyEval p s) hl
  rw [polyEval_trim, polyEval_trim, polyEval_scale, polyEval_scale] at hv
  have hEq : polyEval (polyDerivList cLo_R.num) s / (cLo_R.den : ℝ) = qEval dcLo_R s := by
    unfold qEval
    have d1 : (cLo_R.den : ℝ) ≠ 0 := by norm_num [cLo_R]
    have d2 : (dcLo_R.den : ℝ) ≠ 0 := by norm_num [dcLo_R]
    field_simp [d1, d2]; linarith
  rwa [hEq] at h
private theorem hd_cHi_R (s : ℝ) : HasDerivAt (fun t => qEval cHi_R t) (qEval dcHi_R s) s := by
  have h := hasDerivAt_qEval cHi_R s
  have hl : polyTrim (polyScale dcHi_R.den (polyDerivList cHi_R.num)) = polyTrim (polyScale cHi_R.den dcHi_R.num) := by decide
  have hv := congrArg (fun p => polyEval p s) hl
  rw [polyEval_trim, polyEval_trim, polyEval_scale, polyEval_scale] at hv
  have hEq : polyEval (polyDerivList cHi_R.num) s / (cHi_R.den : ℝ) = qEval dcHi_R s := by
    unfold qEval
    have d1 : (cHi_R.den : ℝ) ≠ 0 := by norm_num [cHi_R]
    have d2 : (dcHi_R.den : ℝ) ≠ 0 := by norm_num [dcHi_R]
    field_simp [d1, d2]; linarith
  rwa [hEq] at h
private theorem hd_sLo_R (s : ℝ) : HasDerivAt (fun t => qEval sLo_R t) (qEval dsLo_R s) s := by
  have h := hasDerivAt_qEval sLo_R s
  have hl : polyTrim (polyScale dsLo_R.den (polyDerivList sLo_R.num)) = polyTrim (polyScale sLo_R.den dsLo_R.num) := by decide
  have hv := congrArg (fun p => polyEval p s) hl
  rw [polyEval_trim, polyEval_trim, polyEval_scale, polyEval_scale] at hv
  have hEq : polyEval (polyDerivList sLo_R.num) s / (sLo_R.den : ℝ) = qEval dsLo_R s := by
    unfold qEval
    have d1 : (sLo_R.den : ℝ) ≠ 0 := by norm_num [sLo_R]
    have d2 : (dsLo_R.den : ℝ) ≠ 0 := by norm_num [dsLo_R]
    field_simp [d1, d2]; linarith
  rwa [hEq] at h
private theorem hd_sHi_R (s : ℝ) : HasDerivAt (fun t => qEval sHi_R t) (qEval dsHi_R s) s := by
  have h := hasDerivAt_qEval sHi_R s
  have hl : polyTrim (polyScale dsHi_R.den (polyDerivList sHi_R.num)) = polyTrim (polyScale sHi_R.den dsHi_R.num) := by decide
  have hv := congrArg (fun p => polyEval p s) hl
  rw [polyEval_trim, polyEval_trim, polyEval_scale, polyEval_scale] at hv
  have hEq : polyEval (polyDerivList sHi_R.num) s / (sHi_R.den : ℝ) = qEval dsHi_R s := by
    unfold qEval
    have d1 : (sHi_R.den : ℝ) ≠ 0 := by norm_num [sHi_R]
    have d2 : (dsHi_R.den : ℝ) ≠ 0 := by norm_num [dsHi_R]
    field_simp [d1, d2]; linarith
  rwa [hEq] at h

/-! ### 两段中点三角包络定理 -/

private theorem trig_bounds_L {g : ℝ} (hg : g ∈ Icc aL bL) :
    qEval cLo_L ((g - aL) / hL) ≤ Real.cos g ∧ Real.cos g ≤ qEval cHi_L ((g - aL) / hL) ∧
    qEval sLo_L ((g - aL) / hL) ≤ Real.sin g ∧ Real.sin g ≤ qEval sHi_L ((g - aL) / hL) := by
  set s := (g - aL) / hL
  set d := g - mL
  have hd_abs : |d| ≤ 0.115 := by dsimp [d]; rw [abs_le]; unfold mL aL bL at *; constructor <;> linarith [hg.1, hg.2]
  have hcm_err : |Real.cos mL - (1621876387251 : ℝ) / (2000000000000 : ℝ)| ≤ 5e-12 := by
    have hcb2 := cos_bounds_12 (mL / 2)
    have h1 : cosLo10' (mL / 2) ≤ Real.cos (mL / 2) := hcb2.1
    have h2 : Real.cos (mL / 2) ≤ cosHi12' (mL / 2) := hcb2.2
    have h1n : (0 : ℝ) ≤ cosLo10' (mL / 2) := by unfold cosLo10' mL aL bL; norm_num
    have hsq1 : cosLo10' (mL / 2) ^ 2 ≤ Real.cos (mL / 2) ^ 2 := pow_le_pow_left₀ h1n h1 2
    have hsq2 : Real.cos (mL / 2) ^ 2 ≤ cosHi12' (mL / 2) ^ 2 := pow_le_pow_left₀ (le_trans h1n h1) h2 2
    have hdbl : Real.cos mL = 2 * Real.cos (mL / 2) ^ 2 - 1 := by have h := Real.cos_two_mul (mL / 2); rwa [show 2 * (mL / 2) = mL by ring] at h
    have hn1 : (810938193623 : ℝ) / (1000000000000 : ℝ) ≤ 2 * cosLo10' (mL / 2) ^ 2 - 1 := by unfold cosLo10' mL aL bL; norm_num
    have hn2 : 2 * cosHi12' (mL / 2) ^ 2 - 1 ≤ (202734548407 : ℝ) / (250000000000 : ℝ) := by unfold cosHi12' cosLo10' mL aL bL; norm_num
    rw [hdbl, abs_le]; constructor <;> linarith
  have hsm_err : |Real.sin mL - (-1170263638877 : ℝ) / (2000000000000 : ℝ)| ≤ 5e-12 := by
    have hm_np : mL / 2 ≤ 0 := by unfold mL aL bL; norm_num
    have hcb2 := cos_bounds_12 (mL / 2)
    have hsb2 := sin_bounds_11_np hm_np
    have hc_lo : (0 : ℝ) ≤ cosLo10' (mL / 2) := by unfold cosLo10' mL aL bL; norm_num
    have hs_hi : sinHi11' (mL / 2) ≤ 0 := by unfold sinHi11' mL aL bL; norm_num
    have hdbl : Real.sin mL = 2 * Real.sin (mL / 2) * Real.cos (mL / 2) := by have h := Real.sin_two_mul (mL / 2); rwa [show 2 * (mL / 2) = mL by ring] at h
    have hp1 : sinLo11' (mL / 2) * cosHi12' (mL / 2) ≤ Real.sin (mL / 2) * Real.cos (mL / 2) := by
      nlinarith [hsb2.1, hsb2.2, hcb2.1, hcb2.2, hc_lo, hs_hi]
    have hp2 : Real.sin (mL / 2) * Real.cos (mL / 2) ≤ sinHi11' (mL / 2) * cosLo10' (mL / 2) := by
      nlinarith [hsb2.1, hsb2.2, hcb2.1, hcb2.2, hc_lo, hs_hi]
    have hn1 : (-585131819441 : ℝ) / (1000000000000 : ℝ) ≤ 2 * (sinLo11' (mL / 2) * cosHi12' (mL / 2)) := by unfold sinLo11' cosHi12' cosLo10' mL aL bL; norm_num
    have hn2 : 2 * (sinHi11' (mL / 2) * cosLo10' (mL / 2)) ≤ (-146282954859 : ℝ) / (250000000000 : ℝ) := by unfold sinHi11' cosLo10' mL aL bL; norm_num
    rw [hdbl, abs_le]; constructor <;> linarith
  have ht := trig_midpoint_err hd_abs hcm_err hsm_err (by norm_num) (by norm_num)
  have hgd : mL + d = g := by dsimp [d]; ring
  rw [hgd] at ht
  have hc_id : ((1621876387251 : ℝ) / (2000000000000 : ℝ)) * cosLo6' d - ((-1170263638877 : ℝ) / (2000000000000 : ℝ)) * sinHi5' d = qEval cPoly_L s := by
    dsimp only [s, d]; unfold cosLo6' sinHi5' qEval cPoly_L mL hL aL bL; simp only [polyEval]; norm_num; ring
  have hs_id : ((-1170263638877 : ℝ) / (2000000000000 : ℝ)) * cosLo6' d + ((1621876387251 : ℝ) / (2000000000000 : ℝ)) * sinHi5' d = qEval sPoly_L s := by
    dsimp only [s, d]; unfold cosLo6' sinHi5' qEval sPoly_L mL hL aL bL; simp only [polyEval]; norm_num; ring
  have hc_lo_eq : qEval cLo_L s = qEval cPoly_L s - 2e-10 := by unfold qEval cLo_L cPoly_L; simp only [polyEval]; norm_num; ring
  have hc_hi_eq : qEval cHi_L s = qEval cPoly_L s + 2e-10 := by unfold qEval cHi_L cPoly_L; simp only [polyEval]; norm_num; ring
  have hs_lo_eq : qEval sLo_L s = qEval sPoly_L s - 2e-10 := by unfold qEval sLo_L sPoly_L; simp only [polyEval]; norm_num; ring
  have hs_hi_eq : qEval sHi_L s = qEval sPoly_L s + 2e-10 := by unfold qEval sHi_L sPoly_L; simp only [polyEval]; norm_num; ring
  rw [hc_id] at ht; rw [hs_id] at ht
  rw [hc_lo_eq, hc_hi_eq, hs_lo_eq, hs_hi_eq]
  exact ⟨by linarith [(abs_le.mp ht.1).1], by linarith [(abs_le.mp ht.1).2], by linarith [(abs_le.mp ht.2).1], by linarith [(abs_le.mp ht.2).2]⟩
private theorem trig_bounds_R {g : ℝ} (hg : g ∈ Icc aR bR) :
    qEval cLo_R ((g - aR) / hR) ≤ Real.cos g ∧ Real.cos g ≤ qEval cHi_R ((g - aR) / hR) ∧
    qEval sLo_R ((g - aR) / hR) ≤ Real.sin g ∧ Real.sin g ≤ qEval sHi_R ((g - aR) / hR) := by
  set s := (g - aR) / hR
  set d := g - mR
  have hd_abs : |d| ≤ 0.115 := by dsimp [d]; rw [abs_le]; unfold mR aR bR at *; constructor <;> linarith [hg.1, hg.2]
  have hcm_err : |Real.cos mR - (1844099088471 : ℝ) / (2000000000000 : ℝ)| ≤ 5e-12 := by
    have hcb2 := cos_bounds_12 (mR / 2)
    have h1 : cosLo10' (mR / 2) ≤ Real.cos (mR / 2) := hcb2.1
    have h2 : Real.cos (mR / 2) ≤ cosHi12' (mR / 2) := hcb2.2
    have h1n : (0 : ℝ) ≤ cosLo10' (mR / 2) := by unfold cosLo10' mR aR bR; norm_num
    have hsq1 : cosLo10' (mR / 2) ^ 2 ≤ Real.cos (mR / 2) ^ 2 := pow_le_pow_left₀ h1n h1 2
    have hsq2 : Real.cos (mR / 2) ^ 2 ≤ cosHi12' (mR / 2) ^ 2 := pow_le_pow_left₀ (le_trans h1n h1) h2 2
    have hdbl : Real.cos mR = 2 * Real.cos (mR / 2) ^ 2 - 1 := by have h := Real.cos_two_mul (mR / 2); rwa [show 2 * (mR / 2) = mR by ring] at h
    have hn1 : (922049544233 : ℝ) / (1000000000000 : ℝ) ≤ 2 * cosLo10' (mR / 2) ^ 2 - 1 := by unfold cosLo10' mR aR bR; norm_num
    have hn2 : 2 * cosHi12' (mR / 2) ^ 2 - 1 ≤ (461024772119 : ℝ) / (500000000000 : ℝ) := by unfold cosHi12' cosLo10' mR aR bR; norm_num
    rw [hdbl, abs_le]; constructor <;> linarith
  have hsm_err : |Real.sin mR - (-774143754029 : ℝ) / (2000000000000 : ℝ)| ≤ 5e-12 := by
    have hm_np : mR / 2 ≤ 0 := by unfold mR aR bR; norm_num
    have hcb2 := cos_bounds_12 (mR / 2)
    have hsb2 := sin_bounds_11_np hm_np
    have hc_lo : (0 : ℝ) ≤ cosLo10' (mR / 2) := by unfold cosLo10' mR aR bR; norm_num
    have hs_hi : sinHi11' (mR / 2) ≤ 0 := by unfold sinHi11' mR aR bR; norm_num
    have hdbl : Real.sin mR = 2 * Real.sin (mR / 2) * Real.cos (mR / 2) := by have h := Real.sin_two_mul (mR / 2); rwa [show 2 * (mR / 2) = mR by ring] at h
    have hp1 : sinLo11' (mR / 2) * cosHi12' (mR / 2) ≤ Real.sin (mR / 2) * Real.cos (mR / 2) := by
      nlinarith [hsb2.1, hsb2.2, hcb2.1, hcb2.2, hc_lo, hs_hi]
    have hp2 : Real.sin (mR / 2) * Real.cos (mR / 2) ≤ sinHi11' (mR / 2) * cosLo10' (mR / 2) := by
      nlinarith [hsb2.1, hsb2.2, hcb2.1, hcb2.2, hc_lo, hs_hi]
    have hn1 : (-387071877017 : ℝ) / (1000000000000 : ℝ) ≤ 2 * (sinLo11' (mR / 2) * cosHi12' (mR / 2)) := by unfold sinLo11' cosHi12' cosLo10' mR aR bR; norm_num
    have hn2 : 2 * (sinHi11' (mR / 2) * cosLo10' (mR / 2)) ≤ (-96767969253 : ℝ) / (250000000000 : ℝ) := by unfold sinHi11' cosLo10' mR aR bR; norm_num
    rw [hdbl, abs_le]; constructor <;> linarith
  have ht := trig_midpoint_err hd_abs hcm_err hsm_err (by norm_num) (by norm_num)
  have hgd : mR + d = g := by dsimp [d]; ring
  rw [hgd] at ht
  have hc_id : ((1844099088471 : ℝ) / (2000000000000 : ℝ)) * cosLo6' d - ((-774143754029 : ℝ) / (2000000000000 : ℝ)) * sinHi5' d = qEval cPoly_R s := by
    dsimp only [s, d]; unfold cosLo6' sinHi5' qEval cPoly_R mR hR aR bR; simp only [polyEval]; norm_num; ring
  have hs_id : ((-774143754029 : ℝ) / (2000000000000 : ℝ)) * cosLo6' d + ((1844099088471 : ℝ) / (2000000000000 : ℝ)) * sinHi5' d = qEval sPoly_R s := by
    dsimp only [s, d]; unfold cosLo6' sinHi5' qEval sPoly_R mR hR aR bR; simp only [polyEval]; norm_num; ring
  have hc_lo_eq : qEval cLo_R s = qEval cPoly_R s - 2e-10 := by unfold qEval cLo_R cPoly_R; simp only [polyEval]; norm_num; ring
  have hc_hi_eq : qEval cHi_R s = qEval cPoly_R s + 2e-10 := by unfold qEval cHi_R cPoly_R; simp only [polyEval]; norm_num; ring
  have hs_lo_eq : qEval sLo_R s = qEval sPoly_R s - 2e-10 := by unfold qEval sLo_R sPoly_R; simp only [polyEval]; norm_num; ring
  have hs_hi_eq : qEval sHi_R s = qEval sPoly_R s + 2e-10 := by unfold qEval sHi_R sPoly_R; simp only [polyEval]; norm_num; ring
  rw [hc_id] at ht; rw [hs_id] at ht
  rw [hc_lo_eq, hc_hi_eq, hs_lo_eq, hs_hi_eq]
  exact ⟨by linarith [(abs_le.mp ht.1).1], by linarith [(abs_le.mp ht.1).2], by linarith [(abs_le.mp ht.2).1], by linarith [(abs_le.mp ht.2).2]⟩

/-! ## 6. 分段 `x, R0, r, c, O_x, O_y` 紧定量包络定理 -/

private theorem dp_qUlo : 0 < qUlo.den := by decide
private theorem dp_qUhi : 0 < qUhi.den := by decide
private theorem dp_qN0 {U x c s : QPoly} (hU : 0 < U.den) (hx : 0 < x.den) (hc : 0 < c.den) (hs : 0 < s.den) : 0 < (qN0 U x c s).den :=
  dp_scale (dp_add (dp_qNum hU hx hc hs) (dp_qDen hU hx hc hs))
private theorem dp_qD0 {U x c s : QPoly} (hU : 0 < U.den) (hx : 0 < x.den) (hc : 0 < c.den) (hs : 0 < s.den) : 0 < (qD0 U x c s).den :=
  dp_mul hx (dp_scale (dp_qDen hU hx hc hs))
private theorem dp_px_L : 0 < px_L.den := by decide
private theorem dp_dx_L : 0 < dx_L.den := by decide
private theorem dp_xLo_L : 0 < xLo_L.den := by decide
private theorem dp_xHi_L : 0 < xHi_L.den := by decide
private theorem dp_r0Lo_L : 0 < r0Lo_L.den := by decide
private theorem dp_r0Hi_L : 0 < r0Hi_L.den := by decide
private theorem dp_rLo_L : 0 < rLo_L.den := by decide
private theorem dp_rHi_L : 0 < rHi_L.den := by decide
private theorem dp_cSQ_Lo_L : 0 < cSQ_Lo_L.den := by decide
private theorem dp_cSQ_Hi_L : 0 < cSQ_Hi_L.den := by decide
private theorem dp_dxLo_L : 0 < dxLo_L.den := by decide
private theorem dp_dxHi_L : 0 < dxHi_L.den := by decide
private theorem dp_drLo_L : 0 < drLo_L.den := by decide
private theorem dp_drHi_L : 0 < drHi_L.den := by decide
private theorem dp_doxLo_L : 0 < doxLo_L.den := by decide
private theorem dp_doxHi_L : 0 < doxHi_L.den := by decide
private theorem dp_doyLo_L : 0 < doyLo_L.den := by decide
private theorem dp_doyHi_L : 0 < doyHi_L.den := by decide
private theorem dp_cLo_L : 0 < cLo_L.den := by decide
private theorem dp_cHi_L : 0 < cHi_L.den := by decide
private theorem dp_sLo_L : 0 < sLo_L.den := by decide
private theorem dp_sHi_L : 0 < sHi_L.den := by decide
private theorem dp_px_R : 0 < px_R.den := by decide
private theorem dp_dx_R : 0 < dx_R.den := by decide
private theorem dp_xLo_R : 0 < xLo_R.den := by decide
private theorem dp_xHi_R : 0 < xHi_R.den := by decide
private theorem dp_r0Lo_R : 0 < r0Lo_R.den := by decide
private theorem dp_r0Hi_R : 0 < r0Hi_R.den := by decide
private theorem dp_rLo_R : 0 < rLo_R.den := by decide
private theorem dp_rHi_R : 0 < rHi_R.den := by decide
private theorem dp_cSQ_Lo_R : 0 < cSQ_Lo_R.den := by decide
private theorem dp_cSQ_Hi_R : 0 < cSQ_Hi_R.den := by decide
private theorem dp_dxLo_R : 0 < dxLo_R.den := by decide
private theorem dp_dxHi_R : 0 < dxHi_R.den := by decide
private theorem dp_drLo_R : 0 < drLo_R.den := by decide
private theorem dp_drHi_R : 0 < drHi_R.den := by decide
private theorem dp_doxLo_R : 0 < doxLo_R.den := by decide
private theorem dp_doxHi_R : 0 < doxHi_R.den := by decide
private theorem dp_doyLo_R : 0 < doyLo_R.den := by decide
private theorem dp_doyHi_R : 0 < doyHi_R.den := by decide
private theorem dp_cLo_R : 0 < cLo_R.den := by decide
private theorem dp_cHi_R : 0 < cHi_R.den := by decide
private theorem dp_sLo_R : 0 < sLo_R.den := by decide
private theorem dp_sHi_R : 0 < sHi_R.den := by decide

private lemma lin_neg_of_endpoints {u u0 u1 a b : ℝ} (h0 : u0 ≤ u) (h1 : u ≤ u1)
    (hf0 : a + u0 * b < 0) (hf1 : a + u1 * b < 0) : a + u * b < 0 := by
  rcases le_or_gt 0 b with hb | hb <;> nlinarith

private lemma lin_pos_of_endpoints {u u0 u1 a b : ℝ} (h0 : u0 ≤ u) (h1 : u ≤ u1)
    (hf0 : 0 < a + u0 * b) (hf1 : 0 < a + u1 * b) : 0 < a + u * b := by
  rcases le_or_gt 0 b with hb | hb <;> nlinarith

private theorem trig_range_L {g : ℝ} (hg : g ∈ Icc aL bL) :
    Real.cos g ∈ Icc (0.73 : ℝ) 0.88 ∧ Real.sin g ∈ Icc (-0.68 : ℝ) (-0.48) := by
  have hgb : (-7390852 : ℝ) / 10000000 ≤ g ∧ g ≤ (-511 : ℝ) / 1000 := by have h := hg; unfold aL bL at h; exact h
  constructor
  · have h1 := Real.strictAntiOn_cos.antitoneOn ⟨by unfold bL; norm_num, by unfold bL; linarith [Real.pi_gt_three]⟩ ⟨by linarith [hgb.2], by linarith [hgb.1, Real.pi_gt_three]⟩ (neg_le_neg hg.2)
    have h2 := Real.strictAntiOn_cos.antitoneOn ⟨by linarith [hgb.2], by linarith [hgb.1, Real.pi_gt_three]⟩ ⟨by unfold aL; norm_num, by unfold aL; linarith [Real.pi_gt_three]⟩ (neg_le_neg hg.1)
    rw [Real.cos_neg, Real.cos_neg] at h1 h2
    have hl : (0.73 : ℝ) ≤ Real.cos aL := by linarith [(cos_bounds_12 aL).1, (show (0.73 : ℝ) ≤ cosLo10' aL by simp only [cosLo10', aL]; norm_num)]
    have hu : Real.cos bL ≤ (0.88 : ℝ) := by linarith [(cos_bounds_12 bL).2, (show cosHi12' bL ≤ (0.88 : ℝ) by simp only [cosHi12', cosLo10', bL]; norm_num)]
    exact ⟨by linarith, by linarith⟩
  · have hs1 := Real.strictMonoOn_sin.monotoneOn ⟨by unfold aL; linarith [Real.pi_gt_three], by unfold aL; linarith [Real.pi_gt_three]⟩ ⟨by linarith [hgb.1, Real.pi_gt_three], by linarith [hgb.2, Real.pi_gt_three]⟩ hg.1
    have hs2 := Real.strictMonoOn_sin.monotoneOn ⟨by linarith [hgb.1, Real.pi_gt_three], by linarith [hgb.2, Real.pi_gt_three]⟩ ⟨by unfold bL; linarith [Real.pi_gt_three], by unfold bL; linarith [Real.pi_gt_three]⟩ hg.2
    have hl : (-0.68 : ℝ) ≤ Real.sin aL := by linarith [(sin_bounds_11_np (t := aL) (by unfold aL; norm_num)).1, (show (-0.68 : ℝ) ≤ sinLo11' aL by simp only [sinLo11', aL]; norm_num)]
    have hu : Real.sin bL ≤ (-0.48 : ℝ) := by linarith [(sin_bounds_11_np (t := bL) (by unfold bL; norm_num)).2, (show sinHi11' bL ≤ (-0.48 : ℝ) by simp only [sinHi11', bL]; norm_num)]
    exact ⟨by linarith, by linarith⟩

private theorem trig_range_R {g : ℝ} (hg : g ∈ Icc aR bR) :
    Real.cos g ∈ Icc (0.87 : ℝ) 0.97 ∧ Real.sin g ∈ Icc (-0.49 : ℝ) (-0.27) := by
  have hgb : (-511 : ℝ) / 1000 ≤ g ∧ g ≤ (-2839076 : ℝ) / 10000000 := by have h := hg; unfold aR bR at h; exact h
  constructor
  · have h1 := Real.strictAntiOn_cos.antitoneOn ⟨by unfold bR; norm_num, by unfold bR; linarith [Real.pi_gt_three]⟩ ⟨by linarith [hgb.2], by linarith [hgb.1, Real.pi_gt_three]⟩ (neg_le_neg hg.2)
    have h2 := Real.strictAntiOn_cos.antitoneOn ⟨by linarith [hgb.2], by linarith [hgb.1, Real.pi_gt_three]⟩ ⟨by unfold aR; norm_num, by unfold aR; linarith [Real.pi_gt_three]⟩ (neg_le_neg hg.1)
    rw [Real.cos_neg, Real.cos_neg] at h1 h2
    have hl : (0.87 : ℝ) ≤ Real.cos aR := by linarith [(cos_bounds_12 aR).1, (show (0.87 : ℝ) ≤ cosLo10' aR by simp only [cosLo10', aR]; norm_num)]
    have hu : Real.cos bR ≤ (0.97 : ℝ) := by linarith [(cos_bounds_12 bR).2, (show cosHi12' bR ≤ (0.97 : ℝ) by simp only [cosHi12', cosLo10', bR]; norm_num)]
    exact ⟨by linarith, by linarith⟩
  · have hs1 := Real.strictMonoOn_sin.monotoneOn ⟨by unfold aR; linarith [Real.pi_gt_three], by unfold aR; linarith [Real.pi_gt_three]⟩ ⟨by linarith [hgb.1, Real.pi_gt_three], by linarith [hgb.2, Real.pi_gt_three]⟩ hg.1
    have hs2 := Real.strictMonoOn_sin.monotoneOn ⟨by linarith [hgb.1, Real.pi_gt_three], by linarith [hgb.2, Real.pi_gt_three]⟩ ⟨by unfold bR; linarith [Real.pi_gt_three], by unfold bR; linarith [Real.pi_gt_three]⟩ hg.2
    have hl : (-0.49 : ℝ) ≤ Real.sin aR := by linarith [(sin_bounds_11_np (t := aR) (by unfold aR; norm_num)).1, (show (-0.49 : ℝ) ≤ sinLo11' aR by simp only [sinLo11', aR]; norm_num)]
    have hu : Real.sin bR ≤ (-0.27 : ℝ) := by linarith [(sin_bounds_11_np (t := bR) (by unfold bR; norm_num)).2, (show sinHi11' bR ≤ (-0.27 : ℝ) by simp only [sinHi11', bR]; norm_num)]
    exact ⟨by linarith, by linarith⟩

private theorem seg_L_x_encl {U g0 : ℝ} {x : ℝ → ℝ}
    (hU : U ∈ Icc ((15934986018 : ℝ) / 10 ^ 10) ((15934986019 : ℝ) / 10 ^ 10))
    (hg0 : g0 ∈ Icc aL bL)
    (hx_init : qEval xLo_L ((g0 - aL) / hL) ≤ x g0 ∧ x g0 ≤ qEval xHi_L ((g0 - aL) / hL))
    (hd_x : ∀ g ∈ Icc g0 bL, HasDerivAt x (odeR U g (x g)) g) :
    ∀ g ∈ Icc g0 bL, qEval xLo_L ((g - aL) / hL) ≤ x g ∧ x g ≤ qEval xHi_L ((g - aL) / hL) := by
  have hh_pos : 0 < hL := by unfold hL bL aL; norm_num
  have hsm : ∀ g ∈ Icc g0 bL, (g - aL) / hL ∈ Icc (0 : ℝ) 1 := fun g hg =>
    ⟨div_nonneg (by linarith [hg.1, hg0.1]) hh_pos.le, (div_le_one hh_pos).mpr (by unfold hL; linarith [hg.2])⟩
  have hgm : ∀ g ∈ Icc g0 bL, g ∈ Icc aL bL := fun g hg => ⟨by linarith [hg.1, hg0.1], hg.2⟩
  have hxlo_55 : ∀ s ∈ Icc (0 : ℝ) 1, 0.55 < qEval xLo_L s := fun s hs => by
    have hc := cert_L_xLo_gt hs; rw [qEval_sub dp_xLo_L (dp_rat 55 100 (by norm_num)), qEval_rat] at hc; norm_num at hc; linarith
  have hxhi_89 : ∀ s ∈ Icc (0 : ℝ) 1, qEval xHi_L s < 0.89 := fun s hs => by
    have hc := cert_L_xHi_lt hs; rw [qEval_sub (dp_rat 89 100 (by norm_num)) dp_xHi_L, qEval_rat] at hc; norm_num at hc; linarith
  have hx_gap : ∀ s : ℝ, qEval xHi_L s - qEval xLo_L s = 2 * qEval dx_L s := fun s => by
    unfold qEval xLo_L xHi_L dx_L; simp only [polyEval]; norm_num; ring
  have hx_lo_le : ∀ g ∈ Icc g0 bL, qEval xLo_L ((g - aL) / hL) ≤ x g := by
    refine ge_of_strict_sub hd_x (fun g _ => hd_xLo_L g) hx_init.1 ?_
    intro g hg heq; set s := (g - aL) / hL; have hs := hsm g hg
    have ht := trig_bounds_L (hgm g hg)
    have hdx_pos : 0 < qEval xLo_L s := by linarith [hxlo_55 s hs]
    have hdx_lt1 : qEval xLo_L s < 1 := by linarith [hxhi_89 s hs, cert_L_dx_pos hs, hx_gap s]
    have hneg_dl : qEval dxLo_L s < 0 := by have := cert_L_neg_dxLo hs; rw [qEval_scale] at this; push_cast at this; linarith
    have h1dl : 0 < 1 + qEval dxLo_L s := by have := cert_L_one_add_dxLo hs; rw [qEval_add (dp_int 1) dp_dxLo_L, qEval_int] at this; push_cast at this; linarith
    have hden_at : ∀ Uv : ℝ, Uv = 15934986018 / 10 ^ 10 ∨ Uv = 15934986019 / 10 ^ 10 →
        odeDen Uv g (qEval xLo_L s) < 0 ∧ qEval dxLo_L s * odeDen Uv g (qEval xLo_L s) - odeNum Uv g (qEval xLo_L s) > 0 := by
      intro Uv hUv; rcases hUv with rfl | rfl
      · have hd1 := cert_L_negD_Ulo_xLo hs; rw [qEval_scale, qE_den dp_qUlo dp_xLo_L dp_cLo_L dp_sLo_L, show qEval qUlo s = 15934986018 / 10 ^ 10 by simp [qEval, qUlo, qRat, polyEval]; norm_num] at hd1
        have hb1 := cert_L_sub_Ulo hs; rw [qEval_sub (dp_mul dp_dxLo_L (dp_qDen dp_qUlo dp_xLo_L dp_cLo_L dp_sLo_L)) (dp_qNum dp_qUlo dp_xLo_L dp_cLo_L dp_sLo_L), qEval_mul, qE_den dp_qUlo dp_xLo_L dp_cLo_L dp_sLo_L, qE_num dp_qUlo dp_xLo_L dp_cLo_L dp_sLo_L, show qEval qUlo s = 15934986018 / 10 ^ 10 by simp [qEval, qUlo, qRat, polyEval]; norm_num] at hb1
        have h1x : 0 ≤ 1 - qEval xLo_L s ^ 2 := by have hsq : qEval xLo_L s ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hdx_pos.le hdx_lt1.le 2; linarith
        push_cast at hd1 hb1
        have hc_le : 3 * qEval xLo_L s * qEval cLo_L s ≤ 3 * qEval xLo_L s * Real.cos g := mul_le_mul_of_nonneg_left ht.1 (by linarith)
        have hs_le : (1 - qEval xLo_L s ^ 2) * qEval sLo_L s ≤ (1 - qEval xLo_L s ^ 2) * Real.sin g := mul_le_mul_of_nonneg_left ht.2.2.1 h1x
        have hd_le : odeDen (15934986018 / 10 ^ 10) g (qEval xLo_L s) ≤ 1 + 2 * qEval xLo_L s ^ 2 - (15934986018 / 10 ^ 10) * (3 * qEval xLo_L s * qEval cLo_L s + (1 - qEval xLo_L s ^ 2) * qEval sLo_L s) := by unfold odeDen; linarith [mul_le_mul_of_nonneg_left (add_le_add hc_le hs_le) (by norm_num : (0 : ℝ) ≤ 15934986018 / 10 ^ 10)]
        have hn_le : odeNum (15934986018 / 10 ^ 10) g (qEval xLo_L s) ≤ (1 - qEval xLo_L s ^ 2) * (1 - (15934986018 / 10 ^ 10) * (qEval xLo_L s * qEval cLo_L s + qEval sLo_L s)) := by unfold odeNum; have hxc : qEval xLo_L s * qEval cLo_L s ≤ qEval xLo_L s * Real.cos g := mul_le_mul_of_nonneg_left ht.1 hdx_pos.le; have hu := mul_le_mul_of_nonneg_left (add_le_add hxc ht.2.2.1) (by norm_num : (0 : ℝ) ≤ 15934986018 / 10 ^ 10); exact mul_le_mul_of_nonneg_left (by linarith) h1x
        have hmul_d : qEval dxLo_L s * (1 + 2 * qEval xLo_L s ^ 2 - (15934986018 / 10 ^ 10) * (3 * qEval xLo_L s * qEval cLo_L s + (1 - qEval xLo_L s ^ 2) * qEval sLo_L s)) ≤ qEval dxLo_L s * odeDen (15934986018 / 10 ^ 10) g (qEval xLo_L s) := mul_le_mul_of_nonpos_left hd_le hneg_dl.le
        exact ⟨by linarith, by linarith⟩
      · have hd1 := cert_L_negD_Uhi_xLo hs; rw [qEval_scale, qE_den dp_qUhi dp_xLo_L dp_cLo_L dp_sLo_L, show qEval qUhi s = 15934986019 / 10 ^ 10 by simp [qEval, qUhi, qRat, polyEval]; norm_num] at hd1
        have hb1 := cert_L_sub_Uhi hs; rw [qEval_sub (dp_mul dp_dxLo_L (dp_qDen dp_qUhi dp_xLo_L dp_cLo_L dp_sLo_L)) (dp_qNum dp_qUhi dp_xLo_L dp_cLo_L dp_sLo_L), qEval_mul, qE_den dp_qUhi dp_xLo_L dp_cLo_L dp_sLo_L, qE_num dp_qUhi dp_xLo_L dp_cLo_L dp_sLo_L, show qEval qUhi s = 15934986019 / 10 ^ 10 by simp [qEval, qUhi, qRat, polyEval]; norm_num] at hb1
        have h1x : 0 ≤ 1 - qEval xLo_L s ^ 2 := by have hsq : qEval xLo_L s ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hdx_pos.le hdx_lt1.le 2; linarith
        push_cast at hd1 hb1
        have hc_le : 3 * qEval xLo_L s * qEval cLo_L s ≤ 3 * qEval xLo_L s * Real.cos g := mul_le_mul_of_nonneg_left ht.1 (by linarith)
        have hs_le : (1 - qEval xLo_L s ^ 2) * qEval sLo_L s ≤ (1 - qEval xLo_L s ^ 2) * Real.sin g := mul_le_mul_of_nonneg_left ht.2.2.1 h1x
        have hd_le : odeDen (15934986019 / 10 ^ 10) g (qEval xLo_L s) ≤ 1 + 2 * qEval xLo_L s ^ 2 - (15934986019 / 10 ^ 10) * (3 * qEval xLo_L s * qEval cLo_L s + (1 - qEval xLo_L s ^ 2) * qEval sLo_L s) := by unfold odeDen; linarith [mul_le_mul_of_nonneg_left (add_le_add hc_le hs_le) (by norm_num : (0 : ℝ) ≤ 15934986019 / 10 ^ 10)]
        have hn_le : odeNum (15934986019 / 10 ^ 10) g (qEval xLo_L s) ≤ (1 - qEval xLo_L s ^ 2) * (1 - (15934986019 / 10 ^ 10) * (qEval xLo_L s * qEval cLo_L s + qEval sLo_L s)) := by unfold odeNum; have hxc : qEval xLo_L s * qEval cLo_L s ≤ qEval xLo_L s * Real.cos g := mul_le_mul_of_nonneg_left ht.1 hdx_pos.le; have hu := mul_le_mul_of_nonneg_left (add_le_add hxc ht.2.2.1) (by norm_num : (0 : ℝ) ≤ 15934986019 / 10 ^ 10); exact mul_le_mul_of_nonneg_left (by linarith) h1x
        have hmul_d : qEval dxLo_L s * (1 + 2 * qEval xLo_L s ^ 2 - (15934986019 / 10 ^ 10) * (3 * qEval xLo_L s * qEval cLo_L s + (1 - qEval xLo_L s ^ 2) * qEval sLo_L s)) ≤ qEval dxLo_L s * odeDen (15934986019 / 10 ^ 10) g (qEval xLo_L s) := mul_le_mul_of_nonpos_left hd_le hneg_dl.le
        exact ⟨by linarith, by linarith⟩
    have hDlo := hden_at _ (Or.inl rfl); have hDhi := hden_at _ (Or.inr rfl)
    have hD : odeDen U g (qEval xLo_L s) < 0 := by
      have he : ∀ u : ℝ, odeDen u g (qEval xLo_L s) = (1 + 2 * qEval xLo_L s ^ 2) + u * (-(3 * qEval xLo_L s * Real.cos g + (1 - qEval xLo_L s ^ 2) * Real.sin g)) := fun u => by unfold odeDen; ring
      rw [he]; exact lin_neg_of_endpoints hU.1 hU.2 (by rw [← he]; exact hDlo.1) (by rw [← he]; exact hDhi.1)
    have hB : 0 < qEval dxLo_L s * odeDen U g (qEval xLo_L s) - odeNum U g (qEval xLo_L s) := by
      have he : ∀ u : ℝ, qEval dxLo_L s * odeDen u g (qEval xLo_L s) - odeNum u g (qEval xLo_L s) = (qEval dxLo_L s * (1 + 2 * qEval xLo_L s ^ 2) - (1 - qEval xLo_L s ^ 2)) + u * ((1 - qEval xLo_L s ^ 2) * (qEval xLo_L s * Real.cos g + Real.sin g) - qEval dxLo_L s * (3 * qEval xLo_L s * Real.cos g + (1 - qEval xLo_L s ^ 2) * Real.sin g)) := fun u => by unfold odeDen odeNum; ring
      rw [he]; exact lin_pos_of_endpoints hU.1 hU.2 (by rw [← he]; exact hDlo.2) (by rw [← he]; exact hDhi.2)
    rw [heq]; unfold odeR; exact (lt_div_iff_of_neg hD).mpr (by linarith)
  have hx_hi_ge : ∀ g ∈ Icc g0 bL, x g ≤ qEval xHi_L ((g - aL) / hL) := by
    refine le_of_strict_super hd_x (fun g _ => hd_xHi_L g) hx_init.2 ?_
    intro g hg heq; set s := (g - aL) / hL; have hs := hsm g hg
    have ht := trig_bounds_L (hgm g hg)
    have hdx_pos : 0 < qEval xHi_L s := by linarith [hxlo_55 s hs, cert_L_dx_pos hs, hx_gap s]
    have hdx_lt1 : qEval xHi_L s < 1 := by linarith [hxhi_89 s hs]
    have hneg_dh : qEval dxHi_L s < 0 := by have := cert_L_neg_dxHi hs; rw [qEval_scale] at this; push_cast at this; linarith
    have hden_at : ∀ Uv : ℝ, Uv = 15934986018 / 10 ^ 10 ∨ Uv = 15934986019 / 10 ^ 10 →
        odeDen Uv g (qEval xHi_L s) < 0 ∧ odeNum Uv g (qEval xHi_L s) - qEval dxHi_L s * odeDen Uv g (qEval xHi_L s) > 0 := by
      intro Uv hUv; rcases hUv with rfl | rfl
      · have hd1 := cert_L_negD_Ulo_xHi hs; rw [qEval_scale, qE_den dp_qUlo dp_xHi_L dp_cLo_L dp_sLo_L, show qEval qUlo s = 15934986018 / 10 ^ 10 by simp [qEval, qUlo, qRat, polyEval]; norm_num] at hd1
        have hb1 := cert_L_super_Ulo hs; rw [qEval_sub (dp_qNum dp_qUlo dp_xHi_L dp_cHi_L dp_sHi_L) (dp_mul dp_dxHi_L (dp_qDen dp_qUlo dp_xHi_L dp_cHi_L dp_sHi_L)), qEval_mul, qE_den dp_qUlo dp_xHi_L dp_cHi_L dp_sHi_L, qE_num dp_qUlo dp_xHi_L dp_cHi_L dp_sHi_L, show qEval qUlo s = 15934986018 / 10 ^ 10 by simp [qEval, qUlo, qRat, polyEval]; norm_num] at hb1
        have h1x : 0 ≤ 1 - qEval xHi_L s ^ 2 := by have hsq : qEval xHi_L s ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hdx_pos.le hdx_lt1.le 2; linarith
        push_cast at hd1 hb1
        have hc_le1 : 3 * qEval xHi_L s * qEval cLo_L s ≤ 3 * qEval xHi_L s * Real.cos g := mul_le_mul_of_nonneg_left ht.1 (by linarith)
        have hs_le1 : (1 - qEval xHi_L s ^ 2) * qEval sLo_L s ≤ (1 - qEval xHi_L s ^ 2) * Real.sin g := mul_le_mul_of_nonneg_left ht.2.2.1 h1x
        have hd_lt : odeDen (15934986018 / 10 ^ 10) g (qEval xHi_L s) < 0 := by unfold odeDen; linarith [mul_le_mul_of_nonneg_left (add_le_add hc_le1 hs_le1) (by norm_num : (0 : ℝ) ≤ 15934986018 / 10 ^ 10)]
        have hc_ge : 3 * qEval xHi_L s * Real.cos g ≤ 3 * qEval xHi_L s * qEval cHi_L s := mul_le_mul_of_nonneg_left ht.2.1 (by linarith)
        have hs_ge : (1 - qEval xHi_L s ^ 2) * Real.sin g ≤ (1 - qEval xHi_L s ^ 2) * qEval sHi_L s := mul_le_mul_of_nonneg_left ht.2.2.2 h1x
        have hd_ge : 1 + 2 * qEval xHi_L s ^ 2 - (15934986018 / 10 ^ 10) * (3 * qEval xHi_L s * qEval cHi_L s + (1 - qEval xHi_L s ^ 2) * qEval sHi_L s) ≤ odeDen (15934986018 / 10 ^ 10) g (qEval xHi_L s) := by unfold odeDen; linarith [mul_le_mul_of_nonneg_left (add_le_add hc_ge hs_ge) (by norm_num : (0 : ℝ) ≤ 15934986018 / 10 ^ 10)]
        have hn_ge : (1 - qEval xHi_L s ^ 2) * (1 - (15934986018 / 10 ^ 10) * (qEval xHi_L s * qEval cHi_L s + qEval sHi_L s)) ≤ odeNum (15934986018 / 10 ^ 10) g (qEval xHi_L s) := by unfold odeNum; have hxc : qEval xHi_L s * Real.cos g ≤ qEval xHi_L s * qEval cHi_L s := mul_le_mul_of_nonneg_left ht.2.1 hdx_pos.le; have hu := mul_le_mul_of_nonneg_left (add_le_add hxc ht.2.2.2) (by norm_num : (0 : ℝ) ≤ 15934986018 / 10 ^ 10); exact mul_le_mul_of_nonneg_left (by linarith) h1x
        have hmul_d : qEval dxHi_L s * odeDen (15934986018 / 10 ^ 10) g (qEval xHi_L s) ≤ qEval dxHi_L s * (1 + 2 * qEval xHi_L s ^ 2 - (15934986018 / 10 ^ 10) * (3 * qEval xHi_L s * qEval cHi_L s + (1 - qEval xHi_L s ^ 2) * qEval sHi_L s)) := mul_le_mul_of_nonpos_left hd_ge hneg_dh.le
        exact ⟨hd_lt, by linarith⟩
      · have hd1 := cert_L_negD_Uhi_xHi hs; rw [qEval_scale, qE_den dp_qUhi dp_xHi_L dp_cLo_L dp_sLo_L, show qEval qUhi s = 15934986019 / 10 ^ 10 by simp [qEval, qUhi, qRat, polyEval]; norm_num] at hd1
        have hb1 := cert_L_super_Uhi hs; rw [qEval_sub (dp_qNum dp_qUhi dp_xHi_L dp_cHi_L dp_sHi_L) (dp_mul dp_dxHi_L (dp_qDen dp_qUhi dp_xHi_L dp_cHi_L dp_sHi_L)), qEval_mul, qE_den dp_qUhi dp_xHi_L dp_cHi_L dp_sHi_L, qE_num dp_qUhi dp_xHi_L dp_cHi_L dp_sHi_L, show qEval qUhi s = 15934986019 / 10 ^ 10 by simp [qEval, qUhi, qRat, polyEval]; norm_num] at hb1
        have h1x : 0 ≤ 1 - qEval xHi_L s ^ 2 := by have hsq : qEval xHi_L s ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hdx_pos.le hdx_lt1.le 2; linarith
        push_cast at hd1 hb1
        have hc_le1 : 3 * qEval xHi_L s * qEval cLo_L s ≤ 3 * qEval xHi_L s * Real.cos g := mul_le_mul_of_nonneg_left ht.1 (by linarith)
        have hs_le1 : (1 - qEval xHi_L s ^ 2) * qEval sLo_L s ≤ (1 - qEval xHi_L s ^ 2) * Real.sin g := mul_le_mul_of_nonneg_left ht.2.2.1 h1x
        have hd_lt : odeDen (15934986019 / 10 ^ 10) g (qEval xHi_L s) < 0 := by unfold odeDen; linarith [mul_le_mul_of_nonneg_left (add_le_add hc_le1 hs_le1) (by norm_num : (0 : ℝ) ≤ 15934986019 / 10 ^ 10)]
        have hc_ge : 3 * qEval xHi_L s * Real.cos g ≤ 3 * qEval xHi_L s * qEval cHi_L s := mul_le_mul_of_nonneg_left ht.2.1 (by linarith)
        have hs_ge : (1 - qEval xHi_L s ^ 2) * Real.sin g ≤ (1 - qEval xHi_L s ^ 2) * qEval sHi_L s := mul_le_mul_of_nonneg_left ht.2.2.2 h1x
        have hd_ge : 1 + 2 * qEval xHi_L s ^ 2 - (15934986019 / 10 ^ 10) * (3 * qEval xHi_L s * qEval cHi_L s + (1 - qEval xHi_L s ^ 2) * qEval sHi_L s) ≤ odeDen (15934986019 / 10 ^ 10) g (qEval xHi_L s) := by unfold odeDen; linarith [mul_le_mul_of_nonneg_left (add_le_add hc_ge hs_ge) (by norm_num : (0 : ℝ) ≤ 15934986019 / 10 ^ 10)]
        have hn_ge : (1 - qEval xHi_L s ^ 2) * (1 - (15934986019 / 10 ^ 10) * (qEval xHi_L s * qEval cHi_L s + qEval sHi_L s)) ≤ odeNum (15934986019 / 10 ^ 10) g (qEval xHi_L s) := by unfold odeNum; have hxc : qEval xHi_L s * Real.cos g ≤ qEval xHi_L s * qEval cHi_L s := mul_le_mul_of_nonneg_left ht.2.1 hdx_pos.le; have hu := mul_le_mul_of_nonneg_left (add_le_add hxc ht.2.2.2) (by norm_num : (0 : ℝ) ≤ 15934986019 / 10 ^ 10); exact mul_le_mul_of_nonneg_left (by linarith) h1x
        have hmul_d : qEval dxHi_L s * odeDen (15934986019 / 10 ^ 10) g (qEval xHi_L s) ≤ qEval dxHi_L s * (1 + 2 * qEval xHi_L s ^ 2 - (15934986019 / 10 ^ 10) * (3 * qEval xHi_L s * qEval cHi_L s + (1 - qEval xHi_L s ^ 2) * qEval sHi_L s)) := mul_le_mul_of_nonpos_left hd_ge hneg_dh.le
        exact ⟨hd_lt, by linarith⟩
    have hDlo := hden_at _ (Or.inl rfl); have hDhi := hden_at _ (Or.inr rfl)
    have hD : odeDen U g (qEval xHi_L s) < 0 := by
      have he : ∀ u : ℝ, odeDen u g (qEval xHi_L s) = (1 + 2 * qEval xHi_L s ^ 2) + u * (-(3 * qEval xHi_L s * Real.cos g + (1 - qEval xHi_L s ^ 2) * Real.sin g)) := fun u => by unfold odeDen; ring
      rw [he]; exact lin_neg_of_endpoints hU.1 hU.2 (by rw [← he]; exact hDlo.1) (by rw [← he]; exact hDhi.1)
    have hB : 0 < odeNum U g (qEval xHi_L s) - qEval dxHi_L s * odeDen U g (qEval xHi_L s) := by
      have he : ∀ u : ℝ, odeNum u g (qEval xHi_L s) - qEval dxHi_L s * odeDen u g (qEval xHi_L s) = ((1 - qEval xHi_L s ^ 2) - qEval dxHi_L s * (1 + 2 * qEval xHi_L s ^ 2)) + u * (qEval dxHi_L s * (3 * qEval xHi_L s * Real.cos g + (1 - qEval xHi_L s ^ 2) * Real.sin g) - (1 - qEval xHi_L s ^ 2) * (qEval xHi_L s * Real.cos g + Real.sin g)) := fun u => by unfold odeDen odeNum; ring
      rw [he]; exact lin_pos_of_endpoints hU.1 hU.2 (by rw [← he]; exact hDlo.2) (by rw [← he]; exact hDhi.2)
    rw [heq]; unfold odeR; exact (div_lt_iff_of_neg hD).mpr (by linarith)
  intro g hg; exact ⟨hx_lo_le g hg, hx_hi_ge g hg⟩

private theorem seg_L_r0_encl {U g0 : ℝ} {x : ℝ → ℝ}
    (hU : U ∈ Icc ((15934986018 : ℝ) / 10 ^ 10) ((15934986019 : ℝ) / 10 ^ 10))
    (hg0 : g0 ∈ Icc aL bL)
    (hx_lo_le : ∀ g ∈ Icc g0 bL, qEval xLo_L ((g - aL) / hL) ≤ x g)
    (hx_hi_ge : ∀ g ∈ Icc g0 bL, x g ≤ qEval xHi_L ((g - aL) / hL)) :
    ∀ g ∈ Icc g0 bL, qEval r0Lo_L ((g - aL) / hL) ≤ (1 + odeR U g (x g)) / x g ∧ (1 + odeR U g (x g)) / x g ≤ qEval r0Hi_L ((g - aL) / hL) := by
  have hh_pos : 0 < hL := by unfold hL bL aL; norm_num
  have hsm : ∀ g ∈ Icc g0 bL, (g - aL) / hL ∈ Icc (0 : ℝ) 1 := fun g hg =>
    ⟨div_nonneg (by linarith [hg.1, hg0.1]) hh_pos.le, (div_le_one hh_pos).mpr (by unfold hL; linarith [hg.2])⟩
  have hgm : ∀ g ∈ Icc g0 bL, g ∈ Icc aL bL := fun g hg => ⟨by linarith [hg.1, hg0.1], hg.2⟩
  have hxlo_55 : ∀ s ∈ Icc (0 : ℝ) 1, 0.55 < qEval xLo_L s := fun s hs => by
    have hc := cert_L_xLo_gt hs; rw [qEval_sub dp_xLo_L (dp_rat 55 100 (by norm_num)), qEval_rat] at hc; norm_num at hc; linarith
  have hxhi_89 : ∀ s ∈ Icc (0 : ℝ) 1, qEval xHi_L s < 0.89 := fun s hs => by
    have hc := cert_L_xHi_lt hs; rw [qEval_sub (dp_rat 89 100 (by norm_num)) dp_xHi_L, qEval_rat] at hc; norm_num at hc; linarith
  have hx_gap : ∀ s : ℝ, qEval xHi_L s - qEval xLo_L s = 2 * qEval dx_L s := fun s => by
    unfold qEval xLo_L xHi_L dx_L; simp only [polyEval]; norm_num; ring
  intro g hg; set s := (g - aL) / hL; have hs := hsm g hg
  have ht := trig_bounds_L (hgm g hg)
  have hxb : qEval xLo_L s ≤ x g ∧ x g ≤ qEval xHi_L s := ⟨hx_lo_le g hg, hx_hi_ge g hg⟩
  have hx_gt : 0.55 < x g := by linarith [hxlo_55 s hs, hxb.1]
  have hx_lt : x g < 0.89 := by linarith [hxhi_89 s hs, hxb.2]
  have hxp_eq : qEval px_L s - qEval dx_L s = qEval xLo_L s ∧ qEval px_L s + qEval dx_L s = qEval xHi_L s := by
    constructor <;> (simp only [qEval, px_L, dx_L, xLo_L, xHi_L, polyEval]; norm_num; ring)
  have hdiff_x : |x g - qEval px_L s| ≤ qEval dx_L s := abs_le.mpr ⟨by linarith [hxb.1, hxp_eq.1], by linarith [hxb.2, hxp_eq.2]⟩
  have hseg_mvt :
      (Real.cos g ∈ Icc (0.73 : ℝ) 0.88 ∧ Real.sin g ∈ Icc (-0.68 : ℝ) (-0.48) ∧ qEval px_L s ∈ Icc (0.70 : ℝ) 0.89 ∧ x g ∈ Icc (0.70 : ℝ) 0.89) ∨
      (Real.cos g ∈ Icc (0.87 : ℝ) 0.97 ∧ Real.sin g ∈ Icc (-0.49 : ℝ) (-0.27) ∧ qEval px_L s ∈ Icc (0.55 : ℝ) 0.72 ∧ x g ∈ Icc (0.55 : ℝ) 0.72) := by
    have hxLo_ge70 : (0.70 : ℝ) ≤ qEval xLo_L s := by
      have hs_ab : ∀ t ∈ Icc aL bL, (t - aL) / hL ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨div_nonneg (by linarith [ht.1]) hh_pos.le, (div_le_one hh_pos).mpr (by unfold hL; linarith [ht.2])⟩
      have hm : AntitoneOn (fun t => qEval xLo_L ((t - aL) / hL)) (Icc aL bL) := antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun t _ => (hd_xLo_L t).continuousAt.continuousWithinAt) (fun t _ => (hd_xLo_L t).differentiableAt.differentiableWithinAt) (fun t ht => by rw [(hd_xLo_L t).deriv]; have := cert_L_neg_dxLo (hs_ab t (interior_subset ht)); rw [qEval_scale] at this; push_cast at this; linarith)
      have he1 : (bL - aL) / hL = 1 := div_self hh_pos.ne'
      have hle : qEval xLo_L ((bL - aL) / hL) ≤ qEval xLo_L s := hm (hgm g hg) ⟨by unfold aL bL; norm_num, le_rfl⟩ (hgm g hg).2
      rw [he1] at hle
      have hval : (0.70 : ℝ) ≤ qEval xLo_L 1 := by simp only [qEval, xLo_L, polyEval]; norm_num
      linarith
    left; refine ⟨(trig_range_L (hgm g hg)).1, (trig_range_L (hgm g hg)).2, ?_, ?_⟩
    · exact ⟨by linarith [hxLo_ge70, hxp_eq.1, cert_L_dx_pos hs], by linarith [hxhi_89 s hs, hxp_eq.2, cert_L_dx_pos hs]⟩
    · exact ⟨by linarith [hxLo_ge70, hxb.1], by linarith [hx_lt]⟩
  have hD_neg : odeDen U g (x g) < 0 := by
    have hconv : 0 ≤ 2 + U * Real.sin g := by
      have hs_ge : (-0.68 : ℝ) ≤ Real.sin g := by rcases hseg_mvt with ⟨_, hsg, _, _⟩ | ⟨_, hsg, _, _⟩ <;> linarith [hsg.1]
      have h1 : (-0.68 : ℝ) * U ≤ U * Real.sin g := by linarith [mul_le_mul_of_nonneg_left hs_ge (by linarith [hU.1] : 0 ≤ U)]
      linarith [hU.2, h1]
    have hxlo_p : 0 < qEval xLo_L s := by linarith [hxlo_55 s hs]
    have h1xlo : 0 ≤ 1 - qEval xLo_L s ^ 2 := by
      have hsq : qEval xLo_L s ^ 2 ≤ (0.89 : ℝ) ^ 2 := pow_le_pow_left₀ hxlo_p.le (by linarith [hxhi_89 s hs, cert_L_dx_pos hs, hx_gap s]) 2
      linarith
    have hxhi_p : 0 < qEval xHi_L s := by linarith [hxlo_55 s hs, cert_L_dx_pos hs, hx_gap s]
    have h1xhi : 0 ≤ 1 - qEval xHi_L s ^ 2 := by
      have hsq : qEval xHi_L s ^ 2 ≤ (0.89 : ℝ) ^ 2 := pow_le_pow_left₀ hxhi_p.le (hxhi_89 s hs).le 2
      linarith
    have hd_lo_u : ∀ Uv : ℝ, Uv = 15934986018 / 10 ^ 10 ∨ Uv = 15934986019 / 10 ^ 10 → odeDen Uv g (qEval xLo_L s) < 0 := by
      rintro _ (rfl | rfl)
      · have hc := cert_L_negD_Ulo_xLo hs; rw [qEval_scale, qE_den dp_qUlo dp_xLo_L dp_cLo_L dp_sLo_L, show qEval qUlo s = 15934986018 / 10 ^ 10 by simp [qEval, qUlo, qRat, polyEval]; norm_num] at hc; push_cast at hc
        unfold odeDen; linarith [mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ht.1 (by linarith : 0 ≤ 3 * qEval xLo_L s)) (mul_le_mul_of_nonneg_left ht.2.2.1 h1xlo)) (by norm_num : (0 : ℝ) ≤ 15934986018 / 10 ^ 10)]
      · have hc := cert_L_negD_Uhi_xLo hs; rw [qEval_scale, qE_den dp_qUhi dp_xLo_L dp_cLo_L dp_sLo_L, show qEval qUhi s = 15934986019 / 10 ^ 10 by simp [qEval, qUhi, qRat, polyEval]; norm_num] at hc; push_cast at hc
        unfold odeDen; linarith [mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ht.1 (by linarith : 0 ≤ 3 * qEval xLo_L s)) (mul_le_mul_of_nonneg_left ht.2.2.1 h1xlo)) (by norm_num : (0 : ℝ) ≤ 15934986019 / 10 ^ 10)]
    have hd_hi_u : ∀ Uv : ℝ, Uv = 15934986018 / 10 ^ 10 ∨ Uv = 15934986019 / 10 ^ 10 → odeDen Uv g (qEval xHi_L s) < 0 := by
      rintro _ (rfl | rfl)
      · have hc := cert_L_negD_Ulo_xHi hs; rw [qEval_scale, qE_den dp_qUlo dp_xHi_L dp_cLo_L dp_sLo_L, show qEval qUlo s = 15934986018 / 10 ^ 10 by simp [qEval, qUlo, qRat, polyEval]; norm_num] at hc; push_cast at hc
        unfold odeDen; linarith [mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ht.1 (by linarith : 0 ≤ 3 * qEval xHi_L s)) (mul_le_mul_of_nonneg_left ht.2.2.1 h1xhi)) (by norm_num : (0 : ℝ) ≤ 15934986018 / 10 ^ 10)]
      · have hc := cert_L_negD_Uhi_xHi hs; rw [qEval_scale, qE_den dp_qUhi dp_xHi_L dp_cLo_L dp_sLo_L, show qEval qUhi s = 15934986019 / 10 ^ 10 by simp [qEval, qUhi, qRat, polyEval]; norm_num] at hc; push_cast at hc
        unfold odeDen; linarith [mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ht.1 (by linarith : 0 ≤ 3 * qEval xHi_L s)) (mul_le_mul_of_nonneg_left ht.2.2.1 h1xhi)) (by norm_num : (0 : ℝ) ≤ 15934986019 / 10 ^ 10)]
    have h1 : odeDen U g (qEval xLo_L s) < 0 := by
      have he : ∀ u : ℝ, odeDen u g (qEval xLo_L s) = (1 + 2 * qEval xLo_L s ^ 2) + u * (-(3 * qEval xLo_L s * Real.cos g + (1 - qEval xLo_L s ^ 2) * Real.sin g)) := fun u => by unfold odeDen; ring
      rw [he]; exact lin_neg_of_endpoints hU.1 hU.2 (by rw [← he]; exact hd_lo_u _ (Or.inl rfl)) (by rw [← he]; exact hd_lo_u _ (Or.inr rfl))
    have h2 : odeDen U g (qEval xHi_L s) < 0 := by
      have he : ∀ u : ℝ, odeDen u g (qEval xHi_L s) = (1 + 2 * qEval xHi_L s ^ 2) + u * (-(3 * qEval xHi_L s * Real.cos g + (1 - qEval xHi_L s ^ 2) * Real.sin g)) := fun u => by unfold odeDen; ring
      rw [he]; exact lin_neg_of_endpoints hU.1 hU.2 (by rw [← he]; exact hd_hi_u _ (Or.inl rfl)) (by rw [← he]; exact hd_hi_u _ (Or.inr rfl))
    exact lt_of_le_of_lt (odeDen_le_of_endpoints hconv hxb (le_max_left _ _) (le_max_right _ _)) (max_lt h1 h2)
  have hD0_pos : 0 < odeD0 U g (x g) := by unfold odeD0; exact mul_pos (by linarith) (by linarith)
  have hr0lo_pos : 0 < qEval r0Lo_L s := cert_L_r0Lo_pos hs
  have hr0hi_lt1 : qEval r0Hi_L s < 1 := by have := cert_L_r0Hi_lt1 hs; rw [qEval_sub (dp_int 1) dp_r0Hi_L, qEval_int] at this; push_cast at this; linarith
  have hr0lo_lt1 : qEval r0Lo_L s < 1 := by
    have hgap : qEval r0Hi_L s - qEval r0Lo_L s = 2 * (27 * qEval dx_L s + 5e-7) := by simp only [qEval, r0Lo_L, r0Hi_L, dx_L, polyEval]; norm_num; ring
    linarith [hr0hi_lt1, cert_L_dx_pos hs, hgap]
  rw [one_add_odeR_div_x U g (x g) (by linarith) hD_neg.ne]
  have hU_w : U ∈ Icc (1.59 : ℝ) 1.60 := ⟨by linarith [hU.1], by linarith [hU.2]⟩
  have hmv1 := r0_mvt_bound (r0 := qEval r0Lo_L s) hU_w hseg_mvt ⟨hr0lo_pos.le, hr0lo_lt1.le⟩ hdiff_x
  have hmv2 := r0_mvt_bound (r0 := qEval r0Hi_L s) hU_w hseg_mvt ⟨by linarith [hr0lo_pos, cert_L_dx_pos hs, (show qEval r0Hi_L s - qEval r0Lo_L s = 2 * (27 * qEval dx_L s + 5e-7) by simp only [qEval, r0Lo_L, r0Hi_L, dx_L, polyEval]; norm_num; ring)], hr0hi_lt1.le⟩ hdiff_x
  have hpx_pos : 0 < qEval px_L s := by linarith [hxlo_55 s hs, hxp_eq.1, cert_L_dx_pos hs]
  have h1x_px : 0 ≤ 1 - qEval px_L s ^ 2 := by have hsq : qEval px_L s ^ 2 ≤ (0.89 : ℝ) ^ 2 := pow_le_pow_left₀ hpx_pos.le (by linarith [hxhi_89 s hs, hxp_eq.2, cert_L_dx_pos hs]) 2; linarith
  have hD_lo_cs : ∀ Uv : ℝ, 0 ≤ Uv → odeDen Uv g (qEval px_L s) ≤ 1 + 2 * qEval px_L s ^ 2 - Uv * (3 * qEval px_L s * qEval cLo_L s + (1 - qEval px_L s ^ 2) * qEval sLo_L s) := fun Uv hUv => by
    unfold odeDen; linarith [mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ht.1 (by linarith : 0 ≤ 3 * qEval px_L s)) (mul_le_mul_of_nonneg_left ht.2.2.1 h1x_px)) hUv]
  have hD_hi_cs : ∀ Uv : ℝ, 0 ≤ Uv → 1 + 2 * qEval px_L s ^ 2 - Uv * (3 * qEval px_L s * qEval cHi_L s + (1 - qEval px_L s ^ 2) * qEval sHi_L s) ≤ odeDen Uv g (qEval px_L s) := fun Uv hUv => by
    unfold odeDen; linarith [mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ht.2.1 (by linarith : 0 ≤ 3 * qEval px_L s)) (mul_le_mul_of_nonneg_left ht.2.2.2 h1x_px)) hUv]
  have hN_lo_cs : ∀ Uv : ℝ, 0 ≤ Uv → odeNum Uv g (qEval px_L s) ≤ (1 - qEval px_L s ^ 2) * (1 - Uv * (qEval px_L s * qEval cLo_L s + qEval sLo_L s)) := fun Uv hUv => by
    unfold odeNum; exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ht.1 hpx_pos.le) ht.2.2.1) hUv]) h1x_px
  have hN_hi_cs : ∀ Uv : ℝ, 0 ≤ Uv → (1 - qEval px_L s ^ 2) * (1 - Uv * (qEval px_L s * qEval cHi_L s + qEval sHi_L s)) ≤ odeNum Uv g (qEval px_L s) := fun Uv hUv => by
    unfold odeNum; exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ht.2.1 hpx_pos.le) ht.2.2.2) hUv]) h1x_px
  have hr0_lo_p : qEval r0Lo_L s * odeD0 U g (qEval px_L s) - odeN0 U g (qEval px_L s) + 8 * qEval dx_L s < 0 := by
    have hb_at : ∀ Uv : ℝ, Uv = 15934986018 / 10 ^ 10 ∨ Uv = 15934986019 / 10 ^ 10 → qEval r0Lo_L s * odeD0 Uv g (qEval px_L s) - odeN0 Uv g (qEval px_L s) + 8 * qEval dx_L s < 0 := by
      intro Uv hUv; rcases hUv with rfl | rfl
      · have hc := cert_L_r0Lo_Ulo hs
        rw [qEval_sub (dp_sub (dp_qN0 dp_qUlo dp_px_L dp_cLo_L dp_sLo_L) (dp_mul dp_r0Lo_L (dp_qD0 dp_qUlo dp_px_L dp_cHi_L dp_sHi_L))) (dp_scale dp_dx_L),
            qEval_sub (dp_qN0 dp_qUlo dp_px_L dp_cLo_L dp_sLo_L) (dp_mul dp_r0Lo_L (dp_qD0 dp_qUlo dp_px_L dp_cHi_L dp_sHi_L)),
            qEval_mul, qEval_scale, qE_N0 dp_qUlo dp_px_L dp_cLo_L dp_sLo_L, qE_D0 dp_qUlo dp_px_L dp_cHi_L dp_sHi_L,
            qE_num dp_qUlo dp_px_L dp_cLo_L dp_sLo_L, qE_den dp_qUlo dp_px_L dp_cLo_L dp_sLo_L, qE_den dp_qUlo dp_px_L dp_cHi_L dp_sHi_L,
            show qEval qUlo s = 15934986018 / 10 ^ 10 by simp [qEval, qUlo, qRat, polyEval]; norm_num] at hc
        push_cast at hc; unfold odeD0 odeN0
        have hDle : qEval px_L s * (-odeDen (15934986018 / 10 ^ 10) g (qEval px_L s)) ≤ qEval px_L s * (-(1 + 2 * qEval px_L s ^ 2 - (15934986018 / 10 ^ 10) * (3 * qEval px_L s * qEval cHi_L s + (1 - qEval px_L s ^ 2) * qEval sHi_L s))) := mul_le_mul_of_nonneg_left (neg_le_neg (hD_hi_cs _ (by norm_num))) hpx_pos.le
        have hrD := mul_le_mul_of_nonneg_left hDle hr0lo_pos.le
        linarith [hD_lo_cs (15934986018 / 10 ^ 10) (by norm_num), hN_lo_cs (15934986018 / 10 ^ 10) (by norm_num)]
      · have hc := cert_L_r0Lo_Uhi hs
        rw [qEval_sub (dp_sub (dp_qN0 dp_qUhi dp_px_L dp_cLo_L dp_sLo_L) (dp_mul dp_r0Lo_L (dp_qD0 dp_qUhi dp_px_L dp_cHi_L dp_sHi_L))) (dp_scale dp_dx_L),
            qEval_sub (dp_qN0 dp_qUhi dp_px_L dp_cLo_L dp_sLo_L) (dp_mul dp_r0Lo_L (dp_qD0 dp_qUhi dp_px_L dp_cHi_L dp_sHi_L)),
            qEval_mul, qEval_scale, qE_N0 dp_qUhi dp_px_L dp_cLo_L dp_sLo_L, qE_D0 dp_qUhi dp_px_L dp_cHi_L dp_sHi_L,
            qE_num dp_qUhi dp_px_L dp_cLo_L dp_sLo_L, qE_den dp_qUhi dp_px_L dp_cLo_L dp_sLo_L, qE_den dp_qUhi dp_px_L dp_cHi_L dp_sHi_L,
            show qEval qUhi s = 15934986019 / 10 ^ 10 by simp [qEval, qUhi, qRat, polyEval]; norm_num] at hc
        push_cast at hc; unfold odeD0 odeN0
        have hDle : qEval px_L s * (-odeDen (15934986019 / 10 ^ 10) g (qEval px_L s)) ≤ qEval px_L s * (-(1 + 2 * qEval px_L s ^ 2 - (15934986019 / 10 ^ 10) * (3 * qEval px_L s * qEval cHi_L s + (1 - qEval px_L s ^ 2) * qEval sHi_L s))) := mul_le_mul_of_nonneg_left (neg_le_neg (hD_hi_cs _ (by norm_num))) hpx_pos.le
        have hrD := mul_le_mul_of_nonneg_left hDle hr0lo_pos.le
        linarith [hD_lo_cs (15934986019 / 10 ^ 10) (by norm_num), hN_lo_cs (15934986019 / 10 ^ 10) (by norm_num)]
    have he : ∀ u : ℝ, qEval r0Lo_L s * odeD0 u g (qEval px_L s) - odeN0 u g (qEval px_L s) + 8 * qEval dx_L s = (qEval r0Lo_L s * (qEval px_L s * (-(1 + 2 * qEval px_L s ^ 2))) + ((1 - qEval px_L s ^ 2) + (1 + 2 * qEval px_L s ^ 2)) + 8 * qEval dx_L s) + u * (qEval r0Lo_L s * qEval px_L s * (3 * qEval px_L s * Real.cos g + (1 - qEval px_L s ^ 2) * Real.sin g) - ((1 - qEval px_L s ^ 2) * (qEval px_L s * Real.cos g + Real.sin g) + (3 * qEval px_L s * Real.cos g + (1 - qEval px_L s ^ 2) * Real.sin g))) := fun u => by unfold odeD0 odeN0 odeDen odeNum; ring
    rw [he]; exact lin_neg_of_endpoints hU.1 hU.2 (by rw [← he]; exact hb_at _ (Or.inl rfl)) (by rw [← he]; exact hb_at _ (Or.inr rfl))
  have hr0_hi_p : 0 < qEval r0Hi_L s * odeD0 U g (qEval px_L s) - odeN0 U g (qEval px_L s) - 8 * qEval dx_L s := by
    have hr0hi_pos : 0 < qEval r0Hi_L s := by linarith [hr0lo_pos, cert_L_dx_pos hs, (show qEval r0Hi_L s - qEval r0Lo_L s = 2 * (27 * qEval dx_L s + 5e-7) by simp only [qEval, r0Lo_L, r0Hi_L, dx_L, polyEval]; norm_num; ring)]
    have hb_at : ∀ Uv : ℝ, Uv = 15934986018 / 10 ^ 10 ∨ Uv = 15934986019 / 10 ^ 10 → 0 < qEval r0Hi_L s * odeD0 Uv g (qEval px_L s) - odeN0 Uv g (qEval px_L s) - 8 * qEval dx_L s := by
      intro Uv hUv; rcases hUv with rfl | rfl
      · have hc := cert_L_r0Hi_Ulo hs
        rw [qEval_sub (dp_sub (dp_mul dp_r0Hi_L (dp_qD0 dp_qUlo dp_px_L dp_cLo_L dp_sLo_L)) (dp_qN0 dp_qUlo dp_px_L dp_cHi_L dp_sHi_L)) (dp_scale dp_dx_L),
            qEval_sub (dp_mul dp_r0Hi_L (dp_qD0 dp_qUlo dp_px_L dp_cLo_L dp_sLo_L)) (dp_qN0 dp_qUlo dp_px_L dp_cHi_L dp_sHi_L),
            qEval_mul, qEval_scale, qE_N0 dp_qUlo dp_px_L dp_cHi_L dp_sHi_L, qE_D0 dp_qUlo dp_px_L dp_cLo_L dp_sLo_L,
            qE_num dp_qUlo dp_px_L dp_cHi_L dp_sHi_L, qE_den dp_qUlo dp_px_L dp_cHi_L dp_sHi_L, qE_den dp_qUlo dp_px_L dp_cLo_L dp_sLo_L,
            show qEval qUlo s = 15934986018 / 10 ^ 10 by simp [qEval, qUlo, qRat, polyEval]; norm_num] at hc
        push_cast at hc; unfold odeD0 odeN0
        have hDge : qEval px_L s * (-(1 + 2 * qEval px_L s ^ 2 - (15934986018 / 10 ^ 10) * (3 * qEval px_L s * qEval cLo_L s + (1 - qEval px_L s ^ 2) * qEval sLo_L s))) ≤ qEval px_L s * (-odeDen (15934986018 / 10 ^ 10) g (qEval px_L s)) := mul_le_mul_of_nonneg_left (neg_le_neg (hD_lo_cs _ (by norm_num))) hpx_pos.le
        have hrD := mul_le_mul_of_nonneg_left hDge hr0hi_pos.le
        linarith [hD_hi_cs (15934986018 / 10 ^ 10) (by norm_num), hN_hi_cs (15934986018 / 10 ^ 10) (by norm_num)]
      · have hc := cert_L_r0Hi_Uhi hs
        rw [qEval_sub (dp_sub (dp_mul dp_r0Hi_L (dp_qD0 dp_qUhi dp_px_L dp_cLo_L dp_sLo_L)) (dp_qN0 dp_qUhi dp_px_L dp_cHi_L dp_sHi_L)) (dp_scale dp_dx_L),
            qEval_sub (dp_mul dp_r0Hi_L (dp_qD0 dp_qUhi dp_px_L dp_cLo_L dp_sLo_L)) (dp_qN0 dp_qUhi dp_px_L dp_cHi_L dp_sHi_L),
            qEval_mul, qEval_scale, qE_N0 dp_qUhi dp_px_L dp_cHi_L dp_sHi_L, qE_D0 dp_qUhi dp_px_L dp_cLo_L dp_sLo_L,
            qE_num dp_qUhi dp_px_L dp_cHi_L dp_sHi_L, qE_den dp_qUhi dp_px_L dp_cHi_L dp_sHi_L, qE_den dp_qUhi dp_px_L dp_cLo_L dp_sLo_L,
            show qEval qUhi s = 15934986019 / 10 ^ 10 by simp [qEval, qUhi, qRat, polyEval]; norm_num] at hc
        push_cast at hc; unfold odeD0 odeN0
        have hDge : qEval px_L s * (-(1 + 2 * qEval px_L s ^ 2 - (15934986019 / 10 ^ 10) * (3 * qEval px_L s * qEval cLo_L s + (1 - qEval px_L s ^ 2) * qEval sLo_L s))) ≤ qEval px_L s * (-odeDen (15934986019 / 10 ^ 10) g (qEval px_L s)) := mul_le_mul_of_nonneg_left (neg_le_neg (hD_lo_cs _ (by norm_num))) hpx_pos.le
        have hrD := mul_le_mul_of_nonneg_left hDge hr0hi_pos.le
        linarith [hD_hi_cs (15934986019 / 10 ^ 10) (by norm_num), hN_hi_cs (15934986019 / 10 ^ 10) (by norm_num)]
    have he : ∀ u : ℝ, qEval r0Hi_L s * odeD0 u g (qEval px_L s) - odeN0 u g (qEval px_L s) - 8 * qEval dx_L s = (qEval r0Hi_L s * (qEval px_L s * (-(1 + 2 * qEval px_L s ^ 2))) + ((1 - qEval px_L s ^ 2) + (1 + 2 * qEval px_L s ^ 2)) - 8 * qEval dx_L s) + u * (qEval r0Hi_L s * qEval px_L s * (3 * qEval px_L s * Real.cos g + (1 - qEval px_L s ^ 2) * Real.sin g) - ((1 - qEval px_L s ^ 2) * (qEval px_L s * Real.cos g + Real.sin g) + (3 * qEval px_L s * Real.cos g + (1 - qEval px_L s ^ 2) * Real.sin g))) := fun u => by unfold odeD0 odeN0 odeDen odeNum; ring
    rw [he]; exact lin_pos_of_endpoints hU.1 hU.2 (by rw [← he]; exact hb_at _ (Or.inl rfl)) (by rw [← he]; exact hb_at _ (Or.inr rfl))
  exact ⟨(le_div_iff₀ hD0_pos).mpr (by linarith [(abs_le.mp hmv1).2]), (div_le_iff₀ hD0_pos).mpr (by linarith [(abs_le.mp hmv2).1])⟩

private theorem seg_L_enclosure {U g0 : ℝ} {x r ox oy : ℝ → ℝ}
    (hU : U ∈ Icc ((15934986018 : ℝ) / 10 ^ 10) ((15934986019 : ℝ) / 10 ^ 10))
    (hg0 : g0 ∈ Icc aL bL)
    (hx_init : qEval xLo_L ((g0 - aL) / hL) ≤ x g0 ∧ x g0 ≤ qEval xHi_L ((g0 - aL) / hL))
    (hr_init : qEval rLo_L ((g0 - aL) / hL) ≤ r g0 ∧ r g0 ≤ qEval rHi_L ((g0 - aL) / hL))
    (hox_init : qEval oxLo_L ((g0 - aL) / hL) ≤ ox g0 ∧ ox g0 ≤ qEval oxHi_L ((g0 - aL) / hL))
    (hoy_init : qEval oyLo_L ((g0 - aL) / hL) ≤ oy g0 ∧ oy g0 ≤ qEval oyHi_L ((g0 - aL) / hL))
    (hd_x : ∀ g ∈ Icc g0 bL, HasDerivAt x (odeR U g (x g)) g)
    (hd_r : ∀ g ∈ Icc g0 bL, HasDerivAt r (-(r g * (1 + odeR U g (x g)) / x g)) g)
    (hd_ox : ∀ g ∈ Icc g0 bL, HasDerivAt ox (r g * (1 + odeR U g (x g)) / (x g * Real.sqrt (1 - x g ^ 2)) * Real.cos g) g)
    (hd_oy : ∀ g ∈ Icc g0 bL, HasDerivAt oy (r g * (1 + odeR U g (x g)) / (x g * Real.sqrt (1 - x g ^ 2)) * Real.sin g) g) :
    ∀ g ∈ Icc g0 bL,
      qEval xLo_L ((g - aL) / hL) ≤ x g ∧ x g ≤ qEval xHi_L ((g - aL) / hL) ∧
      qEval rLo_L ((g - aL) / hL) ≤ r g ∧ r g ≤ qEval rHi_L ((g - aL) / hL) ∧
      qEval oxLo_L ((g - aL) / hL) ≤ ox g ∧ ox g ≤ qEval oxHi_L ((g - aL) / hL) ∧
      qEval oyLo_L ((g - aL) / hL) ≤ oy g ∧ oy g ≤ qEval oyHi_L ((g - aL) / hL) := by
  have hh_pos : 0 < hL := by unfold hL bL aL; norm_num
  have hsm : ∀ g ∈ Icc g0 bL, (g - aL) / hL ∈ Icc (0 : ℝ) 1 := fun g hg =>
    ⟨div_nonneg (by linarith [hg.1, hg0.1]) hh_pos.le, (div_le_one hh_pos).mpr (by unfold hL; linarith [hg.2])⟩
  have hgm : ∀ g ∈ Icc g0 bL, g ∈ Icc aL bL := fun g hg => ⟨by linarith [hg.1, hg0.1], hg.2⟩
  have hxlo_55 : ∀ s ∈ Icc (0 : ℝ) 1, 0.55 < qEval xLo_L s := fun s hs => by
    have hc := cert_L_xLo_gt hs; rw [qEval_sub dp_xLo_L (dp_rat 55 100 (by norm_num)), qEval_rat] at hc; norm_num at hc; linarith
  have hxhi_89 : ∀ s ∈ Icc (0 : ℝ) 1, qEval xHi_L s < 0.89 := fun s hs => by
    have hc := cert_L_xHi_lt hs; rw [qEval_sub (dp_rat 89 100 (by norm_num)) dp_xHi_L, qEval_rat] at hc; norm_num at hc; linarith
  have hx_gap : ∀ s : ℝ, qEval xHi_L s - qEval xLo_L s = 2 * qEval dx_L s := fun s => by
    unfold qEval xLo_L xHi_L dx_L; simp only [polyEval]; norm_num; ring
  have hx_encl := seg_L_x_encl hU hg0 hx_init hd_x
  have hx_lo_le : ∀ g ∈ Icc g0 bL, qEval xLo_L ((g - aL) / hL) ≤ x g := fun g hg => (hx_encl g hg).1
  have hx_hi_ge : ∀ g ∈ Icc g0 bL, x g ≤ qEval xHi_L ((g - aL) / hL) := fun g hg => (hx_encl g hg).2
  have hr0_encl := seg_L_r0_encl hU hg0 hx_lo_le hx_hi_ge
  have hr_lo_le : ∀ g ∈ Icc g0 bL, qEval rLo_L ((g - aL) / hL) ≤ r g := by
    refine ge_of_strict_sub hd_r (fun g _ => hd_rLo_L g) hr_init.1 ?_
    intro g hg heq; set s := (g - aL) / hL; have hs := hsm g hg
    have hr0b := hr0_encl g hg; have hrpos := cert_L_rLo_pos hs
    have hsub := cert_L_r_sub hs; rw [qEval_sub (dp_scale dp_drLo_L) (dp_mul dp_rLo_L dp_r0Hi_L), qEval_scale, qEval_mul] at hsub; push_cast at hsub
    have hrew : r g * (1 + odeR U g (x g)) / x g = r g * ((1 + odeR U g (x g)) / x g) := by ring
    rw [hrew, heq]; linarith [mul_le_mul_of_nonneg_left hr0b.2 hrpos.le, hsub]
  have hr_hi_ge : ∀ g ∈ Icc g0 bL, r g ≤ qEval rHi_L ((g - aL) / hL) := by
    refine le_of_strict_super hd_r (fun g _ => hd_rHi_L g) hr_init.2 ?_
    intro g hg heq; set s := (g - aL) / hL; have hs := hsm g hg
    have hr0b := hr0_encl g hg
    have hrgap : qEval rHi_L s - qEval rLo_L s = 2 * qEval dr_L s := by unfold qEval rLo_L rHi_L dr_L; simp only [polyEval]; norm_num; ring
    have hdr_pos : 0 < qEval dr_L s := by have hs0 : 0 ≤ s := hs.1; simp only [qEval, dr_L, polyEval]; positivity
    have hrpos : 0 < qEval rHi_L s := by linarith [cert_L_rLo_pos hs, hrgap, hdr_pos]
    have hsup := cert_L_r_super hs; rw [qEval_add dp_drHi_L (dp_mul dp_rHi_L dp_r0Lo_L), qEval_mul] at hsup
    have hrew : r g * (1 + odeR U g (x g)) / x g = r g * ((1 + odeR U g (x g)) / x g) := by ring
    rw [hrew, heq]; linarith [mul_le_mul_of_nonneg_left hr0b.1 hrpos.le, hsup]
  have ho_encl : ∀ g ∈ Icc g0 bL,
      qEval doxLo_L ((g - aL) / hL) ≤ r g * (1 + odeR U g (x g)) / (x g * Real.sqrt (1 - x g ^ 2)) * Real.cos g ∧
      r g * (1 + odeR U g (x g)) / (x g * Real.sqrt (1 - x g ^ 2)) * Real.cos g ≤ qEval doxHi_L ((g - aL) / hL) ∧
      qEval doyLo_L ((g - aL) / hL) ≤ r g * (1 + odeR U g (x g)) / (x g * Real.sqrt (1 - x g ^ 2)) * Real.sin g ∧
      r g * (1 + odeR U g (x g)) / (x g * Real.sqrt (1 - x g ^ 2)) * Real.sin g ≤ qEval doyHi_L ((g - aL) / hL) := by
    intro g hg; set s := (g - aL) / hL; have hs := hsm g hg
    have hxb : qEval xLo_L s ≤ x g ∧ x g ≤ qEval xHi_L s := ⟨hx_lo_le g hg, hx_hi_ge g hg⟩; have hrb : qEval rLo_L s ≤ r g ∧ r g ≤ qEval rHi_L s := ⟨hr_lo_le g hg, hr_hi_ge g hg⟩; have hr0b := hr0_encl g hg; have ht := trig_bounds_L (hgm g hg)
    have hcLo_pos : 0 < qEval cSQ_Lo_L s := cert_L_cLo_pos_sq hs
    have hcLo_sq : qEval cSQ_Lo_L s ^ 2 ≤ 1 - qEval xHi_L s ^ 2 := by
      have hc := cert_L_cLo_sq hs; rw [qEval_sub (dp_sub (dp_int 1) (dp_mul dp_xHi_L dp_xHi_L)) (dp_mul dp_cSQ_Lo_L dp_cSQ_Lo_L), qEval_sub (dp_int 1) (dp_mul dp_xHi_L dp_xHi_L), qEval_int, qEval_mul, qEval_mul] at hc; push_cast at hc; linarith
    have hcHi_sq : 1 - qEval xLo_L s ^ 2 ≤ qEval cSQ_Hi_L s ^ 2 := by
      have hc := cert_L_cHi_sq hs; rw [qEval_sub (dp_mul dp_cSQ_Hi_L dp_cSQ_Hi_L) (dp_sub (dp_int 1) (dp_mul dp_xLo_L dp_xLo_L)), qEval_sub (dp_int 1) (dp_mul dp_xLo_L dp_xLo_L), qEval_int, qEval_mul, qEval_mul] at hc; push_cast at hc; linarith
    have hsqrt_lo : qEval cSQ_Lo_L s ≤ Real.sqrt (1 - x g ^ 2) := by
      exact Real.le_sqrt_of_sq_le (by nlinarith [hxb.2, hcLo_sq, hxlo_55 s hs, cert_L_dx_pos hs, hx_gap s])
    have hsqrt_hi : Real.sqrt (1 - x g ^ 2) ≤ qEval cSQ_Hi_L s := by
      have hcg : qEval cSQ_Hi_L s - qEval cSQ_Lo_L s = 2 * (2 * qEval dx_L s + 4e-7) := by unfold qEval cSQ_Hi_L cSQ_Lo_L dx_L; simp only [polyEval]; norm_num; ring
      have hcp : 0 ≤ qEval cSQ_Hi_L s := by linarith [hcLo_pos, cert_L_dx_pos hs, hcg]
      exact Real.sqrt_le_iff.mpr ⟨hcp, by nlinarith [hxb.1, hcHi_sq, hxlo_55 s hs]⟩
    have hox_sub : qEval doxLo_L s * qEval cSQ_Hi_L s ≤ qEval rLo_L s * qEval r0Lo_L s * qEval cLo_L s := by
      have hc := cert_L_ox_sub hs; rw [qEval_sub (dp_mul (dp_mul dp_rLo_L dp_r0Lo_L) dp_cLo_L) (dp_mul dp_doxLo_L dp_cSQ_Hi_L), qEval_mul, qEval_mul, qEval_mul] at hc; linarith
    have hox_sup : qEval rHi_L s * qEval r0Hi_L s * qEval cHi_L s ≤ qEval doxHi_L s * qEval cSQ_Lo_L s := by
      have hc := cert_L_ox_super hs; rw [qEval_sub (dp_mul dp_doxHi_L dp_cSQ_Lo_L) (dp_mul (dp_mul dp_rHi_L dp_r0Hi_L) dp_cHi_L), qEval_mul, qEval_mul, qEval_mul] at hc; linarith
    have hoy_sub : qEval doyLo_L s * qEval cSQ_Lo_L s ≤ qEval rHi_L s * qEval r0Hi_L s * qEval sLo_L s := by
      have hc := cert_L_oy_sub hs; rw [qEval_sub (dp_mul (dp_mul dp_rHi_L dp_r0Hi_L) dp_sLo_L) (dp_mul dp_doyLo_L dp_cSQ_Lo_L), qEval_mul, qEval_mul, qEval_mul] at hc; linarith
    have hoy_sup : qEval rLo_L s * qEval r0Lo_L s * qEval sHi_L s ≤ qEval doyHi_L s * qEval cSQ_Hi_L s := by
      have hc := cert_L_oy_super hs; rw [qEval_sub (dp_mul dp_doyHi_L dp_cSQ_Hi_L) (dp_mul (dp_mul dp_rLo_L dp_r0Lo_L) dp_sHi_L), qEval_mul, qEval_mul, qEval_mul] at hc; linarith
    have hsqrt_pos : 0 < Real.sqrt (1 - x g ^ 2) := lt_of_lt_of_le hcLo_pos hsqrt_lo
    have hc_pos : 0 < qEval cLo_L s := cert_L_cLo_pos hs
    have hsh_neg : qEval sHi_L s < 0 := by have := cert_L_neg_sHi hs; rw [qEval_scale] at this; push_cast at this; linarith
    have hr0_pos : 0 < qEval r0Lo_L s := cert_L_r0Lo_pos hs
    have hrl_pos : 0 < qEval rLo_L s := cert_L_rLo_pos hs
    have hrew : r g * (1 + odeR U g (x g)) / (x g * Real.sqrt (1 - x g ^ 2)) = r g * ((1 + odeR U g (x g)) / x g) / Real.sqrt (1 - x g ^ 2) := by ring
    have hdoxl_pos : 0 < qEval doxLo_L s := cert_L_oxLo_inc hs
    have hdoxh_pos : 0 < qEval doxHi_L s := cert_L_oxHi_inc hs
    have hdoyl_neg : qEval doyLo_L s < 0 := by have := cert_L_neg_oyLo_dec hs; rw [qEval_scale] at this; push_cast at this; linarith
    have hdoyh_neg : qEval doyHi_L s < 0 := by have := cert_L_neg_oyHi_dec hs; rw [qEval_scale] at this; push_cast at this; linarith
    have hrr0_lo : qEval rLo_L s * qEval r0Lo_L s ≤ r g * ((1 + odeR U g (x g)) / x g) := mul_le_mul hrb.1 hr0b.1 hr0_pos.le (hrl_pos.le.trans hrb.1)
    have hrr0_hi : r g * ((1 + odeR U g (x g)) / x g) ≤ qEval rHi_L s * qEval r0Hi_L s := mul_le_mul hrb.2 hr0b.2 (hr0_pos.le.trans hr0b.1) (by linarith [hrl_pos, hrb.1, hrb.2])
    have hrr0_p : 0 ≤ qEval rLo_L s * qEval r0Lo_L s := mul_nonneg hrl_pos.le hr0_pos.le
    rw [hrew]; refine ⟨?_, ?_, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, le_div_iff₀ hsqrt_pos]; linarith [mul_le_mul_of_nonneg_left hsqrt_hi hdoxl_pos.le, mul_le_mul hrr0_lo ht.1 hc_pos.le (hrr0_p.trans hrr0_lo), hox_sub]
    · rw [div_mul_eq_mul_div, div_le_iff₀ hsqrt_pos]; linarith [mul_le_mul_of_nonneg_left hsqrt_lo hdoxh_pos.le, mul_le_mul hrr0_hi ht.2.1 (hc_pos.le.trans ht.1) (by linarith [hrr0_p, hrr0_lo, hrr0_hi]), hox_sup]
    · rw [div_mul_eq_mul_div, le_div_iff₀ hsqrt_pos]; linarith [mul_le_mul_of_nonpos_left hsqrt_lo hdoyl_neg.le, mul_le_mul_of_nonpos_right hrr0_hi (ht.2.2.2.trans hsh_neg.le), mul_le_mul_of_nonneg_left ht.2.2.1 (by linarith [hrr0_p, hrr0_lo, hrr0_hi] : 0 ≤ qEval rHi_L s * qEval r0Hi_L s), hoy_sub]
    · rw [div_mul_eq_mul_div, div_le_iff₀ hsqrt_pos]; linarith [mul_le_mul_of_nonpos_left hsqrt_hi hdoyh_neg.le, mul_le_mul_of_nonpos_right hrr0_lo (ht.2.2.2.trans hsh_neg.le), mul_le_mul_of_nonneg_left ht.2.2.2 hrr0_p, hoy_sup]
  have hox := integral_encl_seg hd_ox (fun g _ => hd_oxLo_L g) (fun g _ => hd_oxHi_L g) hox_init (fun g hg => ⟨(ho_encl g hg).1, (ho_encl g hg).2.1⟩)
  have hoy := integral_encl_seg hd_oy (fun g _ => hd_oyLo_L g) (fun g _ => hd_oyHi_L g) hoy_init (fun g hg => ⟨(ho_encl g hg).2.2.1, (ho_encl g hg).2.2.2⟩)
  intro g hg; exact ⟨hx_lo_le g hg, hx_hi_ge g hg, hr_lo_le g hg, hr_hi_ge g hg, (hox g hg).1, (hox g hg).2, (hoy g hg).1, (hoy g hg).2⟩
private theorem seg_R_x_encl {U g0 : ℝ} {x : ℝ → ℝ}
    (hU : U ∈ Icc ((15934986018 : ℝ) / 10 ^ 10) ((15934986019 : ℝ) / 10 ^ 10))
    (hg0 : g0 ∈ Icc aR bR)
    (hx_init : qEval xLo_R ((g0 - aR) / hR) ≤ x g0 ∧ x g0 ≤ qEval xHi_R ((g0 - aR) / hR))
    (hd_x : ∀ g ∈ Icc g0 bR, HasDerivAt x (odeR U g (x g)) g) :
    ∀ g ∈ Icc g0 bR, qEval xLo_R ((g - aR) / hR) ≤ x g ∧ x g ≤ qEval xHi_R ((g - aR) / hR) := by
  have hh_pos : 0 < hR := by unfold hR bR aR; norm_num
  have hsm : ∀ g ∈ Icc g0 bR, (g - aR) / hR ∈ Icc (0 : ℝ) 1 := fun g hg =>
    ⟨div_nonneg (by linarith [hg.1, hg0.1]) hh_pos.le, (div_le_one hh_pos).mpr (by unfold hR; linarith [hg.2])⟩
  have hgm : ∀ g ∈ Icc g0 bR, g ∈ Icc aR bR := fun g hg => ⟨by linarith [hg.1, hg0.1], hg.2⟩
  have hxlo_55 : ∀ s ∈ Icc (0 : ℝ) 1, 0.55 < qEval xLo_R s := fun s hs => by
    have hc := cert_R_xLo_gt hs; rw [qEval_sub dp_xLo_R (dp_rat 55 100 (by norm_num)), qEval_rat] at hc; norm_num at hc; linarith
  have hxhi_89 : ∀ s ∈ Icc (0 : ℝ) 1, qEval xHi_R s < 0.89 := fun s hs => by
    have hc := cert_R_xHi_lt hs; rw [qEval_sub (dp_rat 89 100 (by norm_num)) dp_xHi_R, qEval_rat] at hc; norm_num at hc; linarith
  have hx_gap : ∀ s : ℝ, qEval xHi_R s - qEval xLo_R s = 2 * qEval dx_R s := fun s => by
    unfold qEval xLo_R xHi_R dx_R; simp only [polyEval]; norm_num; ring
  have hx_lo_le : ∀ g ∈ Icc g0 bR, qEval xLo_R ((g - aR) / hR) ≤ x g := by
    refine ge_of_strict_sub hd_x (fun g _ => hd_xLo_R g) hx_init.1 ?_
    intro g hg heq; set s := (g - aR) / hR; have hs := hsm g hg
    have ht := trig_bounds_R (hgm g hg)
    have hdx_pos : 0 < qEval xLo_R s := by linarith [hxlo_55 s hs]
    have hdx_lt1 : qEval xLo_R s < 1 := by linarith [hxhi_89 s hs, cert_R_dx_pos hs, hx_gap s]
    have hneg_dl : qEval dxLo_R s < 0 := by have := cert_R_neg_dxLo hs; rw [qEval_scale] at this; push_cast at this; linarith
    have h1dl : 0 < 1 + qEval dxLo_R s := by have := cert_R_one_add_dxLo hs; rw [qEval_add (dp_int 1) dp_dxLo_R, qEval_int] at this; push_cast at this; linarith
    have hden_at : ∀ Uv : ℝ, Uv = 15934986018 / 10 ^ 10 ∨ Uv = 15934986019 / 10 ^ 10 →
        odeDen Uv g (qEval xLo_R s) < 0 ∧ qEval dxLo_R s * odeDen Uv g (qEval xLo_R s) - odeNum Uv g (qEval xLo_R s) > 0 := by
      intro Uv hUv; rcases hUv with rfl | rfl
      · have hd1 := cert_R_negD_Ulo_xLo hs; rw [qEval_scale, qE_den dp_qUlo dp_xLo_R dp_cLo_R dp_sLo_R, show qEval qUlo s = 15934986018 / 10 ^ 10 by simp [qEval, qUlo, qRat, polyEval]; norm_num] at hd1
        have hb1 := cert_R_sub_Ulo hs; rw [qEval_sub (dp_mul dp_dxLo_R (dp_qDen dp_qUlo dp_xLo_R dp_cLo_R dp_sLo_R)) (dp_qNum dp_qUlo dp_xLo_R dp_cLo_R dp_sLo_R), qEval_mul, qE_den dp_qUlo dp_xLo_R dp_cLo_R dp_sLo_R, qE_num dp_qUlo dp_xLo_R dp_cLo_R dp_sLo_R, show qEval qUlo s = 15934986018 / 10 ^ 10 by simp [qEval, qUlo, qRat, polyEval]; norm_num] at hb1
        have h1x : 0 ≤ 1 - qEval xLo_R s ^ 2 := by have hsq : qEval xLo_R s ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hdx_pos.le hdx_lt1.le 2; linarith
        push_cast at hd1 hb1
        have hc_le : 3 * qEval xLo_R s * qEval cLo_R s ≤ 3 * qEval xLo_R s * Real.cos g := mul_le_mul_of_nonneg_left ht.1 (by linarith)
        have hs_le : (1 - qEval xLo_R s ^ 2) * qEval sLo_R s ≤ (1 - qEval xLo_R s ^ 2) * Real.sin g := mul_le_mul_of_nonneg_left ht.2.2.1 h1x
        have hd_le : odeDen (15934986018 / 10 ^ 10) g (qEval xLo_R s) ≤ 1 + 2 * qEval xLo_R s ^ 2 - (15934986018 / 10 ^ 10) * (3 * qEval xLo_R s * qEval cLo_R s + (1 - qEval xLo_R s ^ 2) * qEval sLo_R s) := by unfold odeDen; linarith [mul_le_mul_of_nonneg_left (add_le_add hc_le hs_le) (by norm_num : (0 : ℝ) ≤ 15934986018 / 10 ^ 10)]
        have hn_le : odeNum (15934986018 / 10 ^ 10) g (qEval xLo_R s) ≤ (1 - qEval xLo_R s ^ 2) * (1 - (15934986018 / 10 ^ 10) * (qEval xLo_R s * qEval cLo_R s + qEval sLo_R s)) := by unfold odeNum; have hxc : qEval xLo_R s * qEval cLo_R s ≤ qEval xLo_R s * Real.cos g := mul_le_mul_of_nonneg_left ht.1 hdx_pos.le; have hu := mul_le_mul_of_nonneg_left (add_le_add hxc ht.2.2.1) (by norm_num : (0 : ℝ) ≤ 15934986018 / 10 ^ 10); exact mul_le_mul_of_nonneg_left (by linarith) h1x
        have hmul_d : qEval dxLo_R s * (1 + 2 * qEval xLo_R s ^ 2 - (15934986018 / 10 ^ 10) * (3 * qEval xLo_R s * qEval cLo_R s + (1 - qEval xLo_R s ^ 2) * qEval sLo_R s)) ≤ qEval dxLo_R s * odeDen (15934986018 / 10 ^ 10) g (qEval xLo_R s) := mul_le_mul_of_nonpos_left hd_le hneg_dl.le
        exact ⟨by linarith, by linarith⟩
      · have hd1 := cert_R_negD_Uhi_xLo hs; rw [qEval_scale, qE_den dp_qUhi dp_xLo_R dp_cLo_R dp_sLo_R, show qEval qUhi s = 15934986019 / 10 ^ 10 by simp [qEval, qUhi, qRat, polyEval]; norm_num] at hd1
        have hb1 := cert_R_sub_Uhi hs; rw [qEval_sub (dp_mul dp_dxLo_R (dp_qDen dp_qUhi dp_xLo_R dp_cLo_R dp_sLo_R)) (dp_qNum dp_qUhi dp_xLo_R dp_cLo_R dp_sLo_R), qEval_mul, qE_den dp_qUhi dp_xLo_R dp_cLo_R dp_sLo_R, qE_num dp_qUhi dp_xLo_R dp_cLo_R dp_sLo_R, show qEval qUhi s = 15934986019 / 10 ^ 10 by simp [qEval, qUhi, qRat, polyEval]; norm_num] at hb1
        have h1x : 0 ≤ 1 - qEval xLo_R s ^ 2 := by have hsq : qEval xLo_R s ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hdx_pos.le hdx_lt1.le 2; linarith
        push_cast at hd1 hb1
        have hc_le : 3 * qEval xLo_R s * qEval cLo_R s ≤ 3 * qEval xLo_R s * Real.cos g := mul_le_mul_of_nonneg_left ht.1 (by linarith)
        have hs_le : (1 - qEval xLo_R s ^ 2) * qEval sLo_R s ≤ (1 - qEval xLo_R s ^ 2) * Real.sin g := mul_le_mul_of_nonneg_left ht.2.2.1 h1x
        have hd_le : odeDen (15934986019 / 10 ^ 10) g (qEval xLo_R s) ≤ 1 + 2 * qEval xLo_R s ^ 2 - (15934986019 / 10 ^ 10) * (3 * qEval xLo_R s * qEval cLo_R s + (1 - qEval xLo_R s ^ 2) * qEval sLo_R s) := by unfold odeDen; linarith [mul_le_mul_of_nonneg_left (add_le_add hc_le hs_le) (by norm_num : (0 : ℝ) ≤ 15934986019 / 10 ^ 10)]
        have hn_le : odeNum (15934986019 / 10 ^ 10) g (qEval xLo_R s) ≤ (1 - qEval xLo_R s ^ 2) * (1 - (15934986019 / 10 ^ 10) * (qEval xLo_R s * qEval cLo_R s + qEval sLo_R s)) := by unfold odeNum; have hxc : qEval xLo_R s * qEval cLo_R s ≤ qEval xLo_R s * Real.cos g := mul_le_mul_of_nonneg_left ht.1 hdx_pos.le; have hu := mul_le_mul_of_nonneg_left (add_le_add hxc ht.2.2.1) (by norm_num : (0 : ℝ) ≤ 15934986019 / 10 ^ 10); exact mul_le_mul_of_nonneg_left (by linarith) h1x
        have hmul_d : qEval dxLo_R s * (1 + 2 * qEval xLo_R s ^ 2 - (15934986019 / 10 ^ 10) * (3 * qEval xLo_R s * qEval cLo_R s + (1 - qEval xLo_R s ^ 2) * qEval sLo_R s)) ≤ qEval dxLo_R s * odeDen (15934986019 / 10 ^ 10) g (qEval xLo_R s) := mul_le_mul_of_nonpos_left hd_le hneg_dl.le
        exact ⟨by linarith, by linarith⟩
    have hDlo := hden_at _ (Or.inl rfl); have hDhi := hden_at _ (Or.inr rfl)
    have hD : odeDen U g (qEval xLo_R s) < 0 := by
      have he : ∀ u : ℝ, odeDen u g (qEval xLo_R s) = (1 + 2 * qEval xLo_R s ^ 2) + u * (-(3 * qEval xLo_R s * Real.cos g + (1 - qEval xLo_R s ^ 2) * Real.sin g)) := fun u => by unfold odeDen; ring
      rw [he]; exact lin_neg_of_endpoints hU.1 hU.2 (by rw [← he]; exact hDlo.1) (by rw [← he]; exact hDhi.1)
    have hB : 0 < qEval dxLo_R s * odeDen U g (qEval xLo_R s) - odeNum U g (qEval xLo_R s) := by
      have he : ∀ u : ℝ, qEval dxLo_R s * odeDen u g (qEval xLo_R s) - odeNum u g (qEval xLo_R s) = (qEval dxLo_R s * (1 + 2 * qEval xLo_R s ^ 2) - (1 - qEval xLo_R s ^ 2)) + u * ((1 - qEval xLo_R s ^ 2) * (qEval xLo_R s * Real.cos g + Real.sin g) - qEval dxLo_R s * (3 * qEval xLo_R s * Real.cos g + (1 - qEval xLo_R s ^ 2) * Real.sin g)) := fun u => by unfold odeDen odeNum; ring
      rw [he]; exact lin_pos_of_endpoints hU.1 hU.2 (by rw [← he]; exact hDlo.2) (by rw [← he]; exact hDhi.2)
    rw [heq]; unfold odeR; exact (lt_div_iff_of_neg hD).mpr (by linarith)
  have hx_hi_ge : ∀ g ∈ Icc g0 bR, x g ≤ qEval xHi_R ((g - aR) / hR) := by
    refine le_of_strict_super hd_x (fun g _ => hd_xHi_R g) hx_init.2 ?_
    intro g hg heq; set s := (g - aR) / hR; have hs := hsm g hg
    have ht := trig_bounds_R (hgm g hg)
    have hdx_pos : 0 < qEval xHi_R s := by linarith [hxlo_55 s hs, cert_R_dx_pos hs, hx_gap s]
    have hdx_lt1 : qEval xHi_R s < 1 := by linarith [hxhi_89 s hs]
    have hneg_dh : qEval dxHi_R s < 0 := by have := cert_R_neg_dxHi hs; rw [qEval_scale] at this; push_cast at this; linarith
    have hden_at : ∀ Uv : ℝ, Uv = 15934986018 / 10 ^ 10 ∨ Uv = 15934986019 / 10 ^ 10 →
        odeDen Uv g (qEval xHi_R s) < 0 ∧ odeNum Uv g (qEval xHi_R s) - qEval dxHi_R s * odeDen Uv g (qEval xHi_R s) > 0 := by
      intro Uv hUv; rcases hUv with rfl | rfl
      · have hd1 := cert_R_negD_Ulo_xHi hs; rw [qEval_scale, qE_den dp_qUlo dp_xHi_R dp_cLo_R dp_sLo_R, show qEval qUlo s = 15934986018 / 10 ^ 10 by simp [qEval, qUlo, qRat, polyEval]; norm_num] at hd1
        have hb1 := cert_R_super_Ulo hs; rw [qEval_sub (dp_qNum dp_qUlo dp_xHi_R dp_cHi_R dp_sHi_R) (dp_mul dp_dxHi_R (dp_qDen dp_qUlo dp_xHi_R dp_cHi_R dp_sHi_R)), qEval_mul, qE_den dp_qUlo dp_xHi_R dp_cHi_R dp_sHi_R, qE_num dp_qUlo dp_xHi_R dp_cHi_R dp_sHi_R, show qEval qUlo s = 15934986018 / 10 ^ 10 by simp [qEval, qUlo, qRat, polyEval]; norm_num] at hb1
        have h1x : 0 ≤ 1 - qEval xHi_R s ^ 2 := by have hsq : qEval xHi_R s ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hdx_pos.le hdx_lt1.le 2; linarith
        push_cast at hd1 hb1
        have hc_le1 : 3 * qEval xHi_R s * qEval cLo_R s ≤ 3 * qEval xHi_R s * Real.cos g := mul_le_mul_of_nonneg_left ht.1 (by linarith)
        have hs_le1 : (1 - qEval xHi_R s ^ 2) * qEval sLo_R s ≤ (1 - qEval xHi_R s ^ 2) * Real.sin g := mul_le_mul_of_nonneg_left ht.2.2.1 h1x
        have hd_lt : odeDen (15934986018 / 10 ^ 10) g (qEval xHi_R s) < 0 := by unfold odeDen; linarith [mul_le_mul_of_nonneg_left (add_le_add hc_le1 hs_le1) (by norm_num : (0 : ℝ) ≤ 15934986018 / 10 ^ 10)]
        have hc_ge : 3 * qEval xHi_R s * Real.cos g ≤ 3 * qEval xHi_R s * qEval cHi_R s := mul_le_mul_of_nonneg_left ht.2.1 (by linarith)
        have hs_ge : (1 - qEval xHi_R s ^ 2) * Real.sin g ≤ (1 - qEval xHi_R s ^ 2) * qEval sHi_R s := mul_le_mul_of_nonneg_left ht.2.2.2 h1x
        have hd_ge : 1 + 2 * qEval xHi_R s ^ 2 - (15934986018 / 10 ^ 10) * (3 * qEval xHi_R s * qEval cHi_R s + (1 - qEval xHi_R s ^ 2) * qEval sHi_R s) ≤ odeDen (15934986018 / 10 ^ 10) g (qEval xHi_R s) := by unfold odeDen; linarith [mul_le_mul_of_nonneg_left (add_le_add hc_ge hs_ge) (by norm_num : (0 : ℝ) ≤ 15934986018 / 10 ^ 10)]
        have hn_ge : (1 - qEval xHi_R s ^ 2) * (1 - (15934986018 / 10 ^ 10) * (qEval xHi_R s * qEval cHi_R s + qEval sHi_R s)) ≤ odeNum (15934986018 / 10 ^ 10) g (qEval xHi_R s) := by unfold odeNum; have hxc : qEval xHi_R s * Real.cos g ≤ qEval xHi_R s * qEval cHi_R s := mul_le_mul_of_nonneg_left ht.2.1 hdx_pos.le; have hu := mul_le_mul_of_nonneg_left (add_le_add hxc ht.2.2.2) (by norm_num : (0 : ℝ) ≤ 15934986018 / 10 ^ 10); exact mul_le_mul_of_nonneg_left (by linarith) h1x
        have hmul_d : qEval dxHi_R s * odeDen (15934986018 / 10 ^ 10) g (qEval xHi_R s) ≤ qEval dxHi_R s * (1 + 2 * qEval xHi_R s ^ 2 - (15934986018 / 10 ^ 10) * (3 * qEval xHi_R s * qEval cHi_R s + (1 - qEval xHi_R s ^ 2) * qEval sHi_R s)) := mul_le_mul_of_nonpos_left hd_ge hneg_dh.le
        exact ⟨hd_lt, by linarith⟩
      · have hd1 := cert_R_negD_Uhi_xHi hs; rw [qEval_scale, qE_den dp_qUhi dp_xHi_R dp_cLo_R dp_sLo_R, show qEval qUhi s = 15934986019 / 10 ^ 10 by simp [qEval, qUhi, qRat, polyEval]; norm_num] at hd1
        have hb1 := cert_R_super_Uhi hs; rw [qEval_sub (dp_qNum dp_qUhi dp_xHi_R dp_cHi_R dp_sHi_R) (dp_mul dp_dxHi_R (dp_qDen dp_qUhi dp_xHi_R dp_cHi_R dp_sHi_R)), qEval_mul, qE_den dp_qUhi dp_xHi_R dp_cHi_R dp_sHi_R, qE_num dp_qUhi dp_xHi_R dp_cHi_R dp_sHi_R, show qEval qUhi s = 15934986019 / 10 ^ 10 by simp [qEval, qUhi, qRat, polyEval]; norm_num] at hb1
        have h1x : 0 ≤ 1 - qEval xHi_R s ^ 2 := by have hsq : qEval xHi_R s ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hdx_pos.le hdx_lt1.le 2; linarith
        push_cast at hd1 hb1
        have hc_le1 : 3 * qEval xHi_R s * qEval cLo_R s ≤ 3 * qEval xHi_R s * Real.cos g := mul_le_mul_of_nonneg_left ht.1 (by linarith)
        have hs_le1 : (1 - qEval xHi_R s ^ 2) * qEval sLo_R s ≤ (1 - qEval xHi_R s ^ 2) * Real.sin g := mul_le_mul_of_nonneg_left ht.2.2.1 h1x
        have hd_lt : odeDen (15934986019 / 10 ^ 10) g (qEval xHi_R s) < 0 := by unfold odeDen; linarith [mul_le_mul_of_nonneg_left (add_le_add hc_le1 hs_le1) (by norm_num : (0 : ℝ) ≤ 15934986019 / 10 ^ 10)]
        have hc_ge : 3 * qEval xHi_R s * Real.cos g ≤ 3 * qEval xHi_R s * qEval cHi_R s := mul_le_mul_of_nonneg_left ht.2.1 (by linarith)
        have hs_ge : (1 - qEval xHi_R s ^ 2) * Real.sin g ≤ (1 - qEval xHi_R s ^ 2) * qEval sHi_R s := mul_le_mul_of_nonneg_left ht.2.2.2 h1x
        have hd_ge : 1 + 2 * qEval xHi_R s ^ 2 - (15934986019 / 10 ^ 10) * (3 * qEval xHi_R s * qEval cHi_R s + (1 - qEval xHi_R s ^ 2) * qEval sHi_R s) ≤ odeDen (15934986019 / 10 ^ 10) g (qEval xHi_R s) := by unfold odeDen; linarith [mul_le_mul_of_nonneg_left (add_le_add hc_ge hs_ge) (by norm_num : (0 : ℝ) ≤ 15934986019 / 10 ^ 10)]
        have hn_ge : (1 - qEval xHi_R s ^ 2) * (1 - (15934986019 / 10 ^ 10) * (qEval xHi_R s * qEval cHi_R s + qEval sHi_R s)) ≤ odeNum (15934986019 / 10 ^ 10) g (qEval xHi_R s) := by unfold odeNum; have hxc : qEval xHi_R s * Real.cos g ≤ qEval xHi_R s * qEval cHi_R s := mul_le_mul_of_nonneg_left ht.2.1 hdx_pos.le; have hu := mul_le_mul_of_nonneg_left (add_le_add hxc ht.2.2.2) (by norm_num : (0 : ℝ) ≤ 15934986019 / 10 ^ 10); exact mul_le_mul_of_nonneg_left (by linarith) h1x
        have hmul_d : qEval dxHi_R s * odeDen (15934986019 / 10 ^ 10) g (qEval xHi_R s) ≤ qEval dxHi_R s * (1 + 2 * qEval xHi_R s ^ 2 - (15934986019 / 10 ^ 10) * (3 * qEval xHi_R s * qEval cHi_R s + (1 - qEval xHi_R s ^ 2) * qEval sHi_R s)) := mul_le_mul_of_nonpos_left hd_ge hneg_dh.le
        exact ⟨hd_lt, by linarith⟩
    have hDlo := hden_at _ (Or.inl rfl); have hDhi := hden_at _ (Or.inr rfl)
    have hD : odeDen U g (qEval xHi_R s) < 0 := by
      have he : ∀ u : ℝ, odeDen u g (qEval xHi_R s) = (1 + 2 * qEval xHi_R s ^ 2) + u * (-(3 * qEval xHi_R s * Real.cos g + (1 - qEval xHi_R s ^ 2) * Real.sin g)) := fun u => by unfold odeDen; ring
      rw [he]; exact lin_neg_of_endpoints hU.1 hU.2 (by rw [← he]; exact hDlo.1) (by rw [← he]; exact hDhi.1)
    have hB : 0 < odeNum U g (qEval xHi_R s) - qEval dxHi_R s * odeDen U g (qEval xHi_R s) := by
      have he : ∀ u : ℝ, odeNum u g (qEval xHi_R s) - qEval dxHi_R s * odeDen u g (qEval xHi_R s) = ((1 - qEval xHi_R s ^ 2) - qEval dxHi_R s * (1 + 2 * qEval xHi_R s ^ 2)) + u * (qEval dxHi_R s * (3 * qEval xHi_R s * Real.cos g + (1 - qEval xHi_R s ^ 2) * Real.sin g) - (1 - qEval xHi_R s ^ 2) * (qEval xHi_R s * Real.cos g + Real.sin g)) := fun u => by unfold odeDen odeNum; ring
      rw [he]; exact lin_pos_of_endpoints hU.1 hU.2 (by rw [← he]; exact hDlo.2) (by rw [← he]; exact hDhi.2)
    rw [heq]; unfold odeR; exact (div_lt_iff_of_neg hD).mpr (by linarith)
  intro g hg; exact ⟨hx_lo_le g hg, hx_hi_ge g hg⟩

private theorem seg_R_r0_encl {U g0 : ℝ} {x : ℝ → ℝ}
    (hU : U ∈ Icc ((15934986018 : ℝ) / 10 ^ 10) ((15934986019 : ℝ) / 10 ^ 10))
    (hg0 : g0 ∈ Icc aR bR)
    (hx_lo_le : ∀ g ∈ Icc g0 bR, qEval xLo_R ((g - aR) / hR) ≤ x g)
    (hx_hi_ge : ∀ g ∈ Icc g0 bR, x g ≤ qEval xHi_R ((g - aR) / hR)) :
    ∀ g ∈ Icc g0 bR, qEval r0Lo_R ((g - aR) / hR) ≤ (1 + odeR U g (x g)) / x g ∧ (1 + odeR U g (x g)) / x g ≤ qEval r0Hi_R ((g - aR) / hR) := by
  have hh_pos : 0 < hR := by unfold hR bR aR; norm_num
  have hsm : ∀ g ∈ Icc g0 bR, (g - aR) / hR ∈ Icc (0 : ℝ) 1 := fun g hg =>
    ⟨div_nonneg (by linarith [hg.1, hg0.1]) hh_pos.le, (div_le_one hh_pos).mpr (by unfold hR; linarith [hg.2])⟩
  have hgm : ∀ g ∈ Icc g0 bR, g ∈ Icc aR bR := fun g hg => ⟨by linarith [hg.1, hg0.1], hg.2⟩
  have hxlo_55 : ∀ s ∈ Icc (0 : ℝ) 1, 0.55 < qEval xLo_R s := fun s hs => by
    have hc := cert_R_xLo_gt hs; rw [qEval_sub dp_xLo_R (dp_rat 55 100 (by norm_num)), qEval_rat] at hc; norm_num at hc; linarith
  have hxhi_89 : ∀ s ∈ Icc (0 : ℝ) 1, qEval xHi_R s < 0.89 := fun s hs => by
    have hc := cert_R_xHi_lt hs; rw [qEval_sub (dp_rat 89 100 (by norm_num)) dp_xHi_R, qEval_rat] at hc; norm_num at hc; linarith
  have hx_gap : ∀ s : ℝ, qEval xHi_R s - qEval xLo_R s = 2 * qEval dx_R s := fun s => by
    unfold qEval xLo_R xHi_R dx_R; simp only [polyEval]; norm_num; ring
  intro g hg; set s := (g - aR) / hR; have hs := hsm g hg
  have ht := trig_bounds_R (hgm g hg)
  have hxb : qEval xLo_R s ≤ x g ∧ x g ≤ qEval xHi_R s := ⟨hx_lo_le g hg, hx_hi_ge g hg⟩
  have hx_gt : 0.55 < x g := by linarith [hxlo_55 s hs, hxb.1]
  have hx_lt : x g < 0.89 := by linarith [hxhi_89 s hs, hxb.2]
  have hxp_eq : qEval px_R s - qEval dx_R s = qEval xLo_R s ∧ qEval px_R s + qEval dx_R s = qEval xHi_R s := by
    constructor <;> (simp only [qEval, px_R, dx_R, xLo_R, xHi_R, polyEval]; norm_num; ring)
  have hdiff_x : |x g - qEval px_R s| ≤ qEval dx_R s := abs_le.mpr ⟨by linarith [hxb.1, hxp_eq.1], by linarith [hxb.2, hxp_eq.2]⟩
  have hseg_mvt :
      (Real.cos g ∈ Icc (0.73 : ℝ) 0.88 ∧ Real.sin g ∈ Icc (-0.68 : ℝ) (-0.48) ∧ qEval px_R s ∈ Icc (0.70 : ℝ) 0.89 ∧ x g ∈ Icc (0.70 : ℝ) 0.89) ∨
      (Real.cos g ∈ Icc (0.87 : ℝ) 0.97 ∧ Real.sin g ∈ Icc (-0.49 : ℝ) (-0.27) ∧ qEval px_R s ∈ Icc (0.55 : ℝ) 0.72 ∧ x g ∈ Icc (0.55 : ℝ) 0.72) := by
    have hxHi_le72 : qEval xHi_R s ≤ (0.72 : ℝ) := by
      have hs_ab : ∀ t ∈ Icc aR bR, (t - aR) / hR ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨div_nonneg (by linarith [ht.1]) hh_pos.le, (div_le_one hh_pos).mpr (by unfold hR; linarith [ht.2])⟩
      have hm : AntitoneOn (fun t => qEval xHi_R ((t - aR) / hR)) (Icc aR bR) := antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun t _ => (hd_xHi_R t).continuousAt.continuousWithinAt) (fun t _ => (hd_xHi_R t).differentiableAt.differentiableWithinAt) (fun t ht => by rw [(hd_xHi_R t).deriv]; have := cert_R_neg_dxHi (hs_ab t (interior_subset ht)); rw [qEval_scale] at this; push_cast at this; linarith)
      have hle : qEval xHi_R s ≤ qEval xHi_R ((aR - aR) / hR) := hm ⟨le_rfl, by unfold aR bR; norm_num⟩ (hgm g hg) (hgm g hg).1
      simp only [sub_self, zero_div] at hle
      have hval : qEval xHi_R 0 ≤ (0.72 : ℝ) := by simp only [qEval, xHi_R, polyEval]; norm_num
      linarith
    right; refine ⟨(trig_range_R (hgm g hg)).1, (trig_range_R (hgm g hg)).2, ?_, ?_⟩
    · exact ⟨by linarith [hxlo_55 s hs, hxp_eq.1, cert_R_dx_pos hs], by linarith [hxHi_le72, hxp_eq.2, cert_R_dx_pos hs]⟩
    · exact ⟨by linarith [hx_gt], by linarith [hxHi_le72, hxb.2]⟩
  have hD_neg : odeDen U g (x g) < 0 := by
    have hconv : 0 ≤ 2 + U * Real.sin g := by
      have hs_ge : (-0.68 : ℝ) ≤ Real.sin g := by rcases hseg_mvt with ⟨_, hsg, _, _⟩ | ⟨_, hsg, _, _⟩ <;> linarith [hsg.1]
      have h1 : (-0.68 : ℝ) * U ≤ U * Real.sin g := by linarith [mul_le_mul_of_nonneg_left hs_ge (by linarith [hU.1] : 0 ≤ U)]
      linarith [hU.2, h1]
    have hxlo_p : 0 < qEval xLo_R s := by linarith [hxlo_55 s hs]
    have h1xlo : 0 ≤ 1 - qEval xLo_R s ^ 2 := by
      have hsq : qEval xLo_R s ^ 2 ≤ (0.89 : ℝ) ^ 2 := pow_le_pow_left₀ hxlo_p.le (by linarith [hxhi_89 s hs, cert_R_dx_pos hs, hx_gap s]) 2
      linarith
    have hxhi_p : 0 < qEval xHi_R s := by linarith [hxlo_55 s hs, cert_R_dx_pos hs, hx_gap s]
    have h1xhi : 0 ≤ 1 - qEval xHi_R s ^ 2 := by
      have hsq : qEval xHi_R s ^ 2 ≤ (0.89 : ℝ) ^ 2 := pow_le_pow_left₀ hxhi_p.le (hxhi_89 s hs).le 2
      linarith
    have hd_lo_u : ∀ Uv : ℝ, Uv = 15934986018 / 10 ^ 10 ∨ Uv = 15934986019 / 10 ^ 10 → odeDen Uv g (qEval xLo_R s) < 0 := by
      rintro _ (rfl | rfl)
      · have hc := cert_R_negD_Ulo_xLo hs; rw [qEval_scale, qE_den dp_qUlo dp_xLo_R dp_cLo_R dp_sLo_R, show qEval qUlo s = 15934986018 / 10 ^ 10 by simp [qEval, qUlo, qRat, polyEval]; norm_num] at hc; push_cast at hc
        unfold odeDen; linarith [mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ht.1 (by linarith : 0 ≤ 3 * qEval xLo_R s)) (mul_le_mul_of_nonneg_left ht.2.2.1 h1xlo)) (by norm_num : (0 : ℝ) ≤ 15934986018 / 10 ^ 10)]
      · have hc := cert_R_negD_Uhi_xLo hs; rw [qEval_scale, qE_den dp_qUhi dp_xLo_R dp_cLo_R dp_sLo_R, show qEval qUhi s = 15934986019 / 10 ^ 10 by simp [qEval, qUhi, qRat, polyEval]; norm_num] at hc; push_cast at hc
        unfold odeDen; linarith [mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ht.1 (by linarith : 0 ≤ 3 * qEval xLo_R s)) (mul_le_mul_of_nonneg_left ht.2.2.1 h1xlo)) (by norm_num : (0 : ℝ) ≤ 15934986019 / 10 ^ 10)]
    have hd_hi_u : ∀ Uv : ℝ, Uv = 15934986018 / 10 ^ 10 ∨ Uv = 15934986019 / 10 ^ 10 → odeDen Uv g (qEval xHi_R s) < 0 := by
      rintro _ (rfl | rfl)
      · have hc := cert_R_negD_Ulo_xHi hs; rw [qEval_scale, qE_den dp_qUlo dp_xHi_R dp_cLo_R dp_sLo_R, show qEval qUlo s = 15934986018 / 10 ^ 10 by simp [qEval, qUlo, qRat, polyEval]; norm_num] at hc; push_cast at hc
        unfold odeDen; linarith [mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ht.1 (by linarith : 0 ≤ 3 * qEval xHi_R s)) (mul_le_mul_of_nonneg_left ht.2.2.1 h1xhi)) (by norm_num : (0 : ℝ) ≤ 15934986018 / 10 ^ 10)]
      · have hc := cert_R_negD_Uhi_xHi hs; rw [qEval_scale, qE_den dp_qUhi dp_xHi_R dp_cLo_R dp_sLo_R, show qEval qUhi s = 15934986019 / 10 ^ 10 by simp [qEval, qUhi, qRat, polyEval]; norm_num] at hc; push_cast at hc
        unfold odeDen; linarith [mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ht.1 (by linarith : 0 ≤ 3 * qEval xHi_R s)) (mul_le_mul_of_nonneg_left ht.2.2.1 h1xhi)) (by norm_num : (0 : ℝ) ≤ 15934986019 / 10 ^ 10)]
    have h1 : odeDen U g (qEval xLo_R s) < 0 := by
      have he : ∀ u : ℝ, odeDen u g (qEval xLo_R s) = (1 + 2 * qEval xLo_R s ^ 2) + u * (-(3 * qEval xLo_R s * Real.cos g + (1 - qEval xLo_R s ^ 2) * Real.sin g)) := fun u => by unfold odeDen; ring
      rw [he]; exact lin_neg_of_endpoints hU.1 hU.2 (by rw [← he]; exact hd_lo_u _ (Or.inl rfl)) (by rw [← he]; exact hd_lo_u _ (Or.inr rfl))
    have h2 : odeDen U g (qEval xHi_R s) < 0 := by
      have he : ∀ u : ℝ, odeDen u g (qEval xHi_R s) = (1 + 2 * qEval xHi_R s ^ 2) + u * (-(3 * qEval xHi_R s * Real.cos g + (1 - qEval xHi_R s ^ 2) * Real.sin g)) := fun u => by unfold odeDen; ring
      rw [he]; exact lin_neg_of_endpoints hU.1 hU.2 (by rw [← he]; exact hd_hi_u _ (Or.inl rfl)) (by rw [← he]; exact hd_hi_u _ (Or.inr rfl))
    exact lt_of_le_of_lt (odeDen_le_of_endpoints hconv hxb (le_max_left _ _) (le_max_right _ _)) (max_lt h1 h2)
  have hD0_pos : 0 < odeD0 U g (x g) := by unfold odeD0; exact mul_pos (by linarith) (by linarith)
  have hr0lo_pos : 0 < qEval r0Lo_R s := cert_R_r0Lo_pos hs
  have hr0hi_lt1 : qEval r0Hi_R s < 1 := by have := cert_R_r0Hi_lt1 hs; rw [qEval_sub (dp_int 1) dp_r0Hi_R, qEval_int] at this; push_cast at this; linarith
  have hr0lo_lt1 : qEval r0Lo_R s < 1 := by
    have hgap : qEval r0Hi_R s - qEval r0Lo_R s = 2 * (24 * qEval dx_R s + 5e-7) := by simp only [qEval, r0Lo_R, r0Hi_R, dx_R, polyEval]; norm_num; ring
    linarith [hr0hi_lt1, cert_R_dx_pos hs, hgap]
  rw [one_add_odeR_div_x U g (x g) (by linarith) hD_neg.ne]
  have hU_w : U ∈ Icc (1.59 : ℝ) 1.60 := ⟨by linarith [hU.1], by linarith [hU.2]⟩
  have hmv1 := r0_mvt_bound (r0 := qEval r0Lo_R s) hU_w hseg_mvt ⟨hr0lo_pos.le, hr0lo_lt1.le⟩ hdiff_x
  have hmv2 := r0_mvt_bound (r0 := qEval r0Hi_R s) hU_w hseg_mvt ⟨by linarith [hr0lo_pos, cert_R_dx_pos hs, (show qEval r0Hi_R s - qEval r0Lo_R s = 2 * (24 * qEval dx_R s + 5e-7) by simp only [qEval, r0Lo_R, r0Hi_R, dx_R, polyEval]; norm_num; ring)], hr0hi_lt1.le⟩ hdiff_x
  have hpx_pos : 0 < qEval px_R s := by linarith [hxlo_55 s hs, hxp_eq.1, cert_R_dx_pos hs]
  have h1x_px : 0 ≤ 1 - qEval px_R s ^ 2 := by have hsq : qEval px_R s ^ 2 ≤ (0.89 : ℝ) ^ 2 := pow_le_pow_left₀ hpx_pos.le (by linarith [hxhi_89 s hs, hxp_eq.2, cert_R_dx_pos hs]) 2; linarith
  have hD_lo_cs : ∀ Uv : ℝ, 0 ≤ Uv → odeDen Uv g (qEval px_R s) ≤ 1 + 2 * qEval px_R s ^ 2 - Uv * (3 * qEval px_R s * qEval cLo_R s + (1 - qEval px_R s ^ 2) * qEval sLo_R s) := fun Uv hUv => by
    unfold odeDen; linarith [mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ht.1 (by linarith : 0 ≤ 3 * qEval px_R s)) (mul_le_mul_of_nonneg_left ht.2.2.1 h1x_px)) hUv]
  have hD_hi_cs : ∀ Uv : ℝ, 0 ≤ Uv → 1 + 2 * qEval px_R s ^ 2 - Uv * (3 * qEval px_R s * qEval cHi_R s + (1 - qEval px_R s ^ 2) * qEval sHi_R s) ≤ odeDen Uv g (qEval px_R s) := fun Uv hUv => by
    unfold odeDen; linarith [mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ht.2.1 (by linarith : 0 ≤ 3 * qEval px_R s)) (mul_le_mul_of_nonneg_left ht.2.2.2 h1x_px)) hUv]
  have hN_lo_cs : ∀ Uv : ℝ, 0 ≤ Uv → odeNum Uv g (qEval px_R s) ≤ (1 - qEval px_R s ^ 2) * (1 - Uv * (qEval px_R s * qEval cLo_R s + qEval sLo_R s)) := fun Uv hUv => by
    unfold odeNum; exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ht.1 hpx_pos.le) ht.2.2.1) hUv]) h1x_px
  have hN_hi_cs : ∀ Uv : ℝ, 0 ≤ Uv → (1 - qEval px_R s ^ 2) * (1 - Uv * (qEval px_R s * qEval cHi_R s + qEval sHi_R s)) ≤ odeNum Uv g (qEval px_R s) := fun Uv hUv => by
    unfold odeNum; exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ht.2.1 hpx_pos.le) ht.2.2.2) hUv]) h1x_px
  have hr0_lo_p : qEval r0Lo_R s * odeD0 U g (qEval px_R s) - odeN0 U g (qEval px_R s) + 8 * qEval dx_R s < 0 := by
    have hb_at : ∀ Uv : ℝ, Uv = 15934986018 / 10 ^ 10 ∨ Uv = 15934986019 / 10 ^ 10 → qEval r0Lo_R s * odeD0 Uv g (qEval px_R s) - odeN0 Uv g (qEval px_R s) + 8 * qEval dx_R s < 0 := by
      intro Uv hUv; rcases hUv with rfl | rfl
      · have hc := cert_R_r0Lo_Ulo hs
        rw [qEval_sub (dp_sub (dp_qN0 dp_qUlo dp_px_R dp_cLo_R dp_sLo_R) (dp_mul dp_r0Lo_R (dp_qD0 dp_qUlo dp_px_R dp_cHi_R dp_sHi_R))) (dp_scale dp_dx_R),
            qEval_sub (dp_qN0 dp_qUlo dp_px_R dp_cLo_R dp_sLo_R) (dp_mul dp_r0Lo_R (dp_qD0 dp_qUlo dp_px_R dp_cHi_R dp_sHi_R)),
            qEval_mul, qEval_scale, qE_N0 dp_qUlo dp_px_R dp_cLo_R dp_sLo_R, qE_D0 dp_qUlo dp_px_R dp_cHi_R dp_sHi_R,
            qE_num dp_qUlo dp_px_R dp_cLo_R dp_sLo_R, qE_den dp_qUlo dp_px_R dp_cLo_R dp_sLo_R, qE_den dp_qUlo dp_px_R dp_cHi_R dp_sHi_R,
            show qEval qUlo s = 15934986018 / 10 ^ 10 by simp [qEval, qUlo, qRat, polyEval]; norm_num] at hc
        push_cast at hc; unfold odeD0 odeN0
        have hDle : qEval px_R s * (-odeDen (15934986018 / 10 ^ 10) g (qEval px_R s)) ≤ qEval px_R s * (-(1 + 2 * qEval px_R s ^ 2 - (15934986018 / 10 ^ 10) * (3 * qEval px_R s * qEval cHi_R s + (1 - qEval px_R s ^ 2) * qEval sHi_R s))) := mul_le_mul_of_nonneg_left (neg_le_neg (hD_hi_cs _ (by norm_num))) hpx_pos.le
        have hrD := mul_le_mul_of_nonneg_left hDle hr0lo_pos.le
        linarith [hD_lo_cs (15934986018 / 10 ^ 10) (by norm_num), hN_lo_cs (15934986018 / 10 ^ 10) (by norm_num)]
      · have hc := cert_R_r0Lo_Uhi hs
        rw [qEval_sub (dp_sub (dp_qN0 dp_qUhi dp_px_R dp_cLo_R dp_sLo_R) (dp_mul dp_r0Lo_R (dp_qD0 dp_qUhi dp_px_R dp_cHi_R dp_sHi_R))) (dp_scale dp_dx_R),
            qEval_sub (dp_qN0 dp_qUhi dp_px_R dp_cLo_R dp_sLo_R) (dp_mul dp_r0Lo_R (dp_qD0 dp_qUhi dp_px_R dp_cHi_R dp_sHi_R)),
            qEval_mul, qEval_scale, qE_N0 dp_qUhi dp_px_R dp_cLo_R dp_sLo_R, qE_D0 dp_qUhi dp_px_R dp_cHi_R dp_sHi_R,
            qE_num dp_qUhi dp_px_R dp_cLo_R dp_sLo_R, qE_den dp_qUhi dp_px_R dp_cLo_R dp_sLo_R, qE_den dp_qUhi dp_px_R dp_cHi_R dp_sHi_R,
            show qEval qUhi s = 15934986019 / 10 ^ 10 by simp [qEval, qUhi, qRat, polyEval]; norm_num] at hc
        push_cast at hc; unfold odeD0 odeN0
        have hDle : qEval px_R s * (-odeDen (15934986019 / 10 ^ 10) g (qEval px_R s)) ≤ qEval px_R s * (-(1 + 2 * qEval px_R s ^ 2 - (15934986019 / 10 ^ 10) * (3 * qEval px_R s * qEval cHi_R s + (1 - qEval px_R s ^ 2) * qEval sHi_R s))) := mul_le_mul_of_nonneg_left (neg_le_neg (hD_hi_cs _ (by norm_num))) hpx_pos.le
        have hrD := mul_le_mul_of_nonneg_left hDle hr0lo_pos.le
        linarith [hD_lo_cs (15934986019 / 10 ^ 10) (by norm_num), hN_lo_cs (15934986019 / 10 ^ 10) (by norm_num)]
    have he : ∀ u : ℝ, qEval r0Lo_R s * odeD0 u g (qEval px_R s) - odeN0 u g (qEval px_R s) + 8 * qEval dx_R s = (qEval r0Lo_R s * (qEval px_R s * (-(1 + 2 * qEval px_R s ^ 2))) + ((1 - qEval px_R s ^ 2) + (1 + 2 * qEval px_R s ^ 2)) + 8 * qEval dx_R s) + u * (qEval r0Lo_R s * qEval px_R s * (3 * qEval px_R s * Real.cos g + (1 - qEval px_R s ^ 2) * Real.sin g) - ((1 - qEval px_R s ^ 2) * (qEval px_R s * Real.cos g + Real.sin g) + (3 * qEval px_R s * Real.cos g + (1 - qEval px_R s ^ 2) * Real.sin g))) := fun u => by unfold odeD0 odeN0 odeDen odeNum; ring
    rw [he]; exact lin_neg_of_endpoints hU.1 hU.2 (by rw [← he]; exact hb_at _ (Or.inl rfl)) (by rw [← he]; exact hb_at _ (Or.inr rfl))
  have hr0_hi_p : 0 < qEval r0Hi_R s * odeD0 U g (qEval px_R s) - odeN0 U g (qEval px_R s) - 8 * qEval dx_R s := by
    have hr0hi_pos : 0 < qEval r0Hi_R s := by linarith [hr0lo_pos, cert_R_dx_pos hs, (show qEval r0Hi_R s - qEval r0Lo_R s = 2 * (24 * qEval dx_R s + 5e-7) by simp only [qEval, r0Lo_R, r0Hi_R, dx_R, polyEval]; norm_num; ring)]
    have hb_at : ∀ Uv : ℝ, Uv = 15934986018 / 10 ^ 10 ∨ Uv = 15934986019 / 10 ^ 10 → 0 < qEval r0Hi_R s * odeD0 Uv g (qEval px_R s) - odeN0 Uv g (qEval px_R s) - 8 * qEval dx_R s := by
      intro Uv hUv; rcases hUv with rfl | rfl
      · have hc := cert_R_r0Hi_Ulo hs
        rw [qEval_sub (dp_sub (dp_mul dp_r0Hi_R (dp_qD0 dp_qUlo dp_px_R dp_cLo_R dp_sLo_R)) (dp_qN0 dp_qUlo dp_px_R dp_cHi_R dp_sHi_R)) (dp_scale dp_dx_R),
            qEval_sub (dp_mul dp_r0Hi_R (dp_qD0 dp_qUlo dp_px_R dp_cLo_R dp_sLo_R)) (dp_qN0 dp_qUlo dp_px_R dp_cHi_R dp_sHi_R),
            qEval_mul, qEval_scale, qE_N0 dp_qUlo dp_px_R dp_cHi_R dp_sHi_R, qE_D0 dp_qUlo dp_px_R dp_cLo_R dp_sLo_R,
            qE_num dp_qUlo dp_px_R dp_cHi_R dp_sHi_R, qE_den dp_qUlo dp_px_R dp_cHi_R dp_sHi_R, qE_den dp_qUlo dp_px_R dp_cLo_R dp_sLo_R,
            show qEval qUlo s = 15934986018 / 10 ^ 10 by simp [qEval, qUlo, qRat, polyEval]; norm_num] at hc
        push_cast at hc; unfold odeD0 odeN0
        have hDge : qEval px_R s * (-(1 + 2 * qEval px_R s ^ 2 - (15934986018 / 10 ^ 10) * (3 * qEval px_R s * qEval cLo_R s + (1 - qEval px_R s ^ 2) * qEval sLo_R s))) ≤ qEval px_R s * (-odeDen (15934986018 / 10 ^ 10) g (qEval px_R s)) := mul_le_mul_of_nonneg_left (neg_le_neg (hD_lo_cs _ (by norm_num))) hpx_pos.le
        have hrD := mul_le_mul_of_nonneg_left hDge hr0hi_pos.le
        linarith [hD_hi_cs (15934986018 / 10 ^ 10) (by norm_num), hN_hi_cs (15934986018 / 10 ^ 10) (by norm_num)]
      · have hc := cert_R_r0Hi_Uhi hs
        rw [qEval_sub (dp_sub (dp_mul dp_r0Hi_R (dp_qD0 dp_qUhi dp_px_R dp_cLo_R dp_sLo_R)) (dp_qN0 dp_qUhi dp_px_R dp_cHi_R dp_sHi_R)) (dp_scale dp_dx_R),
            qEval_sub (dp_mul dp_r0Hi_R (dp_qD0 dp_qUhi dp_px_R dp_cLo_R dp_sLo_R)) (dp_qN0 dp_qUhi dp_px_R dp_cHi_R dp_sHi_R),
            qEval_mul, qEval_scale, qE_N0 dp_qUhi dp_px_R dp_cHi_R dp_sHi_R, qE_D0 dp_qUhi dp_px_R dp_cLo_R dp_sLo_R,
            qE_num dp_qUhi dp_px_R dp_cHi_R dp_sHi_R, qE_den dp_qUhi dp_px_R dp_cHi_R dp_sHi_R, qE_den dp_qUhi dp_px_R dp_cLo_R dp_sLo_R,
            show qEval qUhi s = 15934986019 / 10 ^ 10 by simp [qEval, qUhi, qRat, polyEval]; norm_num] at hc
        push_cast at hc; unfold odeD0 odeN0
        have hDge : qEval px_R s * (-(1 + 2 * qEval px_R s ^ 2 - (15934986019 / 10 ^ 10) * (3 * qEval px_R s * qEval cLo_R s + (1 - qEval px_R s ^ 2) * qEval sLo_R s))) ≤ qEval px_R s * (-odeDen (15934986019 / 10 ^ 10) g (qEval px_R s)) := mul_le_mul_of_nonneg_left (neg_le_neg (hD_lo_cs _ (by norm_num))) hpx_pos.le
        have hrD := mul_le_mul_of_nonneg_left hDge hr0hi_pos.le
        linarith [hD_hi_cs (15934986019 / 10 ^ 10) (by norm_num), hN_hi_cs (15934986019 / 10 ^ 10) (by norm_num)]
    have he : ∀ u : ℝ, qEval r0Hi_R s * odeD0 u g (qEval px_R s) - odeN0 u g (qEval px_R s) - 8 * qEval dx_R s = (qEval r0Hi_R s * (qEval px_R s * (-(1 + 2 * qEval px_R s ^ 2))) + ((1 - qEval px_R s ^ 2) + (1 + 2 * qEval px_R s ^ 2)) - 8 * qEval dx_R s) + u * (qEval r0Hi_R s * qEval px_R s * (3 * qEval px_R s * Real.cos g + (1 - qEval px_R s ^ 2) * Real.sin g) - ((1 - qEval px_R s ^ 2) * (qEval px_R s * Real.cos g + Real.sin g) + (3 * qEval px_R s * Real.cos g + (1 - qEval px_R s ^ 2) * Real.sin g))) := fun u => by unfold odeD0 odeN0 odeDen odeNum; ring
    rw [he]; exact lin_pos_of_endpoints hU.1 hU.2 (by rw [← he]; exact hb_at _ (Or.inl rfl)) (by rw [← he]; exact hb_at _ (Or.inr rfl))
  exact ⟨(le_div_iff₀ hD0_pos).mpr (by linarith [(abs_le.mp hmv1).2]), (div_le_iff₀ hD0_pos).mpr (by linarith [(abs_le.mp hmv2).1])⟩

private theorem seg_R_enclosure {U g0 : ℝ} {x r ox oy : ℝ → ℝ}
    (hU : U ∈ Icc ((15934986018 : ℝ) / 10 ^ 10) ((15934986019 : ℝ) / 10 ^ 10))
    (hg0 : g0 ∈ Icc aR bR)
    (hx_init : qEval xLo_R ((g0 - aR) / hR) ≤ x g0 ∧ x g0 ≤ qEval xHi_R ((g0 - aR) / hR))
    (hr_init : qEval rLo_R ((g0 - aR) / hR) ≤ r g0 ∧ r g0 ≤ qEval rHi_R ((g0 - aR) / hR))
    (hox_init : qEval oxLo_R ((g0 - aR) / hR) ≤ ox g0 ∧ ox g0 ≤ qEval oxHi_R ((g0 - aR) / hR))
    (hoy_init : qEval oyLo_R ((g0 - aR) / hR) ≤ oy g0 ∧ oy g0 ≤ qEval oyHi_R ((g0 - aR) / hR))
    (hd_x : ∀ g ∈ Icc g0 bR, HasDerivAt x (odeR U g (x g)) g)
    (hd_r : ∀ g ∈ Icc g0 bR, HasDerivAt r (-(r g * (1 + odeR U g (x g)) / x g)) g)
    (hd_ox : ∀ g ∈ Icc g0 bR, HasDerivAt ox (r g * (1 + odeR U g (x g)) / (x g * Real.sqrt (1 - x g ^ 2)) * Real.cos g) g)
    (hd_oy : ∀ g ∈ Icc g0 bR, HasDerivAt oy (r g * (1 + odeR U g (x g)) / (x g * Real.sqrt (1 - x g ^ 2)) * Real.sin g) g) :
    ∀ g ∈ Icc g0 bR,
      qEval xLo_R ((g - aR) / hR) ≤ x g ∧ x g ≤ qEval xHi_R ((g - aR) / hR) ∧
      qEval rLo_R ((g - aR) / hR) ≤ r g ∧ r g ≤ qEval rHi_R ((g - aR) / hR) ∧
      qEval oxLo_R ((g - aR) / hR) ≤ ox g ∧ ox g ≤ qEval oxHi_R ((g - aR) / hR) ∧
      qEval oyLo_R ((g - aR) / hR) ≤ oy g ∧ oy g ≤ qEval oyHi_R ((g - aR) / hR) := by
  have hh_pos : 0 < hR := by unfold hR bR aR; norm_num
  have hsm : ∀ g ∈ Icc g0 bR, (g - aR) / hR ∈ Icc (0 : ℝ) 1 := fun g hg =>
    ⟨div_nonneg (by linarith [hg.1, hg0.1]) hh_pos.le, (div_le_one hh_pos).mpr (by unfold hR; linarith [hg.2])⟩
  have hgm : ∀ g ∈ Icc g0 bR, g ∈ Icc aR bR := fun g hg => ⟨by linarith [hg.1, hg0.1], hg.2⟩
  have hxlo_55 : ∀ s ∈ Icc (0 : ℝ) 1, 0.55 < qEval xLo_R s := fun s hs => by
    have hc := cert_R_xLo_gt hs; rw [qEval_sub dp_xLo_R (dp_rat 55 100 (by norm_num)), qEval_rat] at hc; norm_num at hc; linarith
  have hxhi_89 : ∀ s ∈ Icc (0 : ℝ) 1, qEval xHi_R s < 0.89 := fun s hs => by
    have hc := cert_R_xHi_lt hs; rw [qEval_sub (dp_rat 89 100 (by norm_num)) dp_xHi_R, qEval_rat] at hc; norm_num at hc; linarith
  have hx_gap : ∀ s : ℝ, qEval xHi_R s - qEval xLo_R s = 2 * qEval dx_R s := fun s => by
    unfold qEval xLo_R xHi_R dx_R; simp only [polyEval]; norm_num; ring
  have hx_encl := seg_R_x_encl hU hg0 hx_init hd_x
  have hx_lo_le : ∀ g ∈ Icc g0 bR, qEval xLo_R ((g - aR) / hR) ≤ x g := fun g hg => (hx_encl g hg).1
  have hx_hi_ge : ∀ g ∈ Icc g0 bR, x g ≤ qEval xHi_R ((g - aR) / hR) := fun g hg => (hx_encl g hg).2
  have hr0_encl := seg_R_r0_encl hU hg0 hx_lo_le hx_hi_ge
  have hr_lo_le : ∀ g ∈ Icc g0 bR, qEval rLo_R ((g - aR) / hR) ≤ r g := by
    refine ge_of_strict_sub hd_r (fun g _ => hd_rLo_R g) hr_init.1 ?_
    intro g hg heq; set s := (g - aR) / hR; have hs := hsm g hg
    have hr0b := hr0_encl g hg; have hrpos := cert_R_rLo_pos hs
    have hsub := cert_R_r_sub hs; rw [qEval_sub (dp_scale dp_drLo_R) (dp_mul dp_rLo_R dp_r0Hi_R), qEval_scale, qEval_mul] at hsub; push_cast at hsub
    have hrew : r g * (1 + odeR U g (x g)) / x g = r g * ((1 + odeR U g (x g)) / x g) := by ring
    rw [hrew, heq]; linarith [mul_le_mul_of_nonneg_left hr0b.2 hrpos.le, hsub]
  have hr_hi_ge : ∀ g ∈ Icc g0 bR, r g ≤ qEval rHi_R ((g - aR) / hR) := by
    refine le_of_strict_super hd_r (fun g _ => hd_rHi_R g) hr_init.2 ?_
    intro g hg heq; set s := (g - aR) / hR; have hs := hsm g hg
    have hr0b := hr0_encl g hg
    have hrgap : qEval rHi_R s - qEval rLo_R s = 2 * qEval dr_R s := by unfold qEval rLo_R rHi_R dr_R; simp only [polyEval]; norm_num; ring
    have hdr_pos : 0 < qEval dr_R s := by have hs0 : 0 ≤ s := hs.1; simp only [qEval, dr_R, polyEval]; positivity
    have hrpos : 0 < qEval rHi_R s := by linarith [cert_R_rLo_pos hs, hrgap, hdr_pos]
    have hsup := cert_R_r_super hs; rw [qEval_add dp_drHi_R (dp_mul dp_rHi_R dp_r0Lo_R), qEval_mul] at hsup
    have hrew : r g * (1 + odeR U g (x g)) / x g = r g * ((1 + odeR U g (x g)) / x g) := by ring
    rw [hrew, heq]; linarith [mul_le_mul_of_nonneg_left hr0b.1 hrpos.le, hsup]
  have ho_encl : ∀ g ∈ Icc g0 bR,
      qEval doxLo_R ((g - aR) / hR) ≤ r g * (1 + odeR U g (x g)) / (x g * Real.sqrt (1 - x g ^ 2)) * Real.cos g ∧
      r g * (1 + odeR U g (x g)) / (x g * Real.sqrt (1 - x g ^ 2)) * Real.cos g ≤ qEval doxHi_R ((g - aR) / hR) ∧
      qEval doyLo_R ((g - aR) / hR) ≤ r g * (1 + odeR U g (x g)) / (x g * Real.sqrt (1 - x g ^ 2)) * Real.sin g ∧
      r g * (1 + odeR U g (x g)) / (x g * Real.sqrt (1 - x g ^ 2)) * Real.sin g ≤ qEval doyHi_R ((g - aR) / hR) := by
    intro g hg; set s := (g - aR) / hR; have hs := hsm g hg
    have hxb : qEval xLo_R s ≤ x g ∧ x g ≤ qEval xHi_R s := ⟨hx_lo_le g hg, hx_hi_ge g hg⟩; have hrb : qEval rLo_R s ≤ r g ∧ r g ≤ qEval rHi_R s := ⟨hr_lo_le g hg, hr_hi_ge g hg⟩; have hr0b := hr0_encl g hg; have ht := trig_bounds_R (hgm g hg)
    have hcLo_pos : 0 < qEval cSQ_Lo_R s := cert_R_cLo_pos_sq hs
    have hcLo_sq : qEval cSQ_Lo_R s ^ 2 ≤ 1 - qEval xHi_R s ^ 2 := by
      have hc := cert_R_cLo_sq hs; rw [qEval_sub (dp_sub (dp_int 1) (dp_mul dp_xHi_R dp_xHi_R)) (dp_mul dp_cSQ_Lo_R dp_cSQ_Lo_R), qEval_sub (dp_int 1) (dp_mul dp_xHi_R dp_xHi_R), qEval_int, qEval_mul, qEval_mul] at hc; push_cast at hc; linarith
    have hcHi_sq : 1 - qEval xLo_R s ^ 2 ≤ qEval cSQ_Hi_R s ^ 2 := by
      have hc := cert_R_cHi_sq hs; rw [qEval_sub (dp_mul dp_cSQ_Hi_R dp_cSQ_Hi_R) (dp_sub (dp_int 1) (dp_mul dp_xLo_R dp_xLo_R)), qEval_sub (dp_int 1) (dp_mul dp_xLo_R dp_xLo_R), qEval_int, qEval_mul, qEval_mul] at hc; push_cast at hc; linarith
    have hsqrt_lo : qEval cSQ_Lo_R s ≤ Real.sqrt (1 - x g ^ 2) := by
      exact Real.le_sqrt_of_sq_le (by nlinarith [hxb.2, hcLo_sq, hxlo_55 s hs, cert_R_dx_pos hs, hx_gap s])
    have hsqrt_hi : Real.sqrt (1 - x g ^ 2) ≤ qEval cSQ_Hi_R s := by
      have hcg : qEval cSQ_Hi_R s - qEval cSQ_Lo_R s = 2 * (2 * qEval dx_R s + 4e-7) := by unfold qEval cSQ_Hi_R cSQ_Lo_R dx_R; simp only [polyEval]; norm_num; ring
      have hcp : 0 ≤ qEval cSQ_Hi_R s := by linarith [hcLo_pos, cert_R_dx_pos hs, hcg]
      exact Real.sqrt_le_iff.mpr ⟨hcp, by nlinarith [hxb.1, hcHi_sq, hxlo_55 s hs]⟩
    have hox_sub : qEval doxLo_R s * qEval cSQ_Hi_R s ≤ qEval rLo_R s * qEval r0Lo_R s * qEval cLo_R s := by
      have hc := cert_R_ox_sub hs; rw [qEval_sub (dp_mul (dp_mul dp_rLo_R dp_r0Lo_R) dp_cLo_R) (dp_mul dp_doxLo_R dp_cSQ_Hi_R), qEval_mul, qEval_mul, qEval_mul] at hc; linarith
    have hox_sup : qEval rHi_R s * qEval r0Hi_R s * qEval cHi_R s ≤ qEval doxHi_R s * qEval cSQ_Lo_R s := by
      have hc := cert_R_ox_super hs; rw [qEval_sub (dp_mul dp_doxHi_R dp_cSQ_Lo_R) (dp_mul (dp_mul dp_rHi_R dp_r0Hi_R) dp_cHi_R), qEval_mul, qEval_mul, qEval_mul] at hc; linarith
    have hoy_sub : qEval doyLo_R s * qEval cSQ_Lo_R s ≤ qEval rHi_R s * qEval r0Hi_R s * qEval sLo_R s := by
      have hc := cert_R_oy_sub hs; rw [qEval_sub (dp_mul (dp_mul dp_rHi_R dp_r0Hi_R) dp_sLo_R) (dp_mul dp_doyLo_R dp_cSQ_Lo_R), qEval_mul, qEval_mul, qEval_mul] at hc; linarith
    have hoy_sup : qEval rLo_R s * qEval r0Lo_R s * qEval sHi_R s ≤ qEval doyHi_R s * qEval cSQ_Hi_R s := by
      have hc := cert_R_oy_super hs; rw [qEval_sub (dp_mul dp_doyHi_R dp_cSQ_Hi_R) (dp_mul (dp_mul dp_rLo_R dp_r0Lo_R) dp_sHi_R), qEval_mul, qEval_mul, qEval_mul] at hc; linarith
    have hsqrt_pos : 0 < Real.sqrt (1 - x g ^ 2) := lt_of_lt_of_le hcLo_pos hsqrt_lo
    have hc_pos : 0 < qEval cLo_R s := cert_R_cLo_pos hs
    have hsh_neg : qEval sHi_R s < 0 := by have := cert_R_neg_sHi hs; rw [qEval_scale] at this; push_cast at this; linarith
    have hr0_pos : 0 < qEval r0Lo_R s := cert_R_r0Lo_pos hs
    have hrl_pos : 0 < qEval rLo_R s := cert_R_rLo_pos hs
    have hrew : r g * (1 + odeR U g (x g)) / (x g * Real.sqrt (1 - x g ^ 2)) = r g * ((1 + odeR U g (x g)) / x g) / Real.sqrt (1 - x g ^ 2) := by ring
    have hdoxl_pos : 0 < qEval doxLo_R s := cert_R_oxLo_inc hs
    have hdoxh_pos : 0 < qEval doxHi_R s := cert_R_oxHi_inc hs
    have hdoyl_neg : qEval doyLo_R s < 0 := by have := cert_R_neg_oyLo_dec hs; rw [qEval_scale] at this; push_cast at this; linarith
    have hdoyh_neg : qEval doyHi_R s < 0 := by have := cert_R_neg_oyHi_dec hs; rw [qEval_scale] at this; push_cast at this; linarith
    have hrr0_lo : qEval rLo_R s * qEval r0Lo_R s ≤ r g * ((1 + odeR U g (x g)) / x g) := mul_le_mul hrb.1 hr0b.1 hr0_pos.le (hrl_pos.le.trans hrb.1)
    have hrr0_hi : r g * ((1 + odeR U g (x g)) / x g) ≤ qEval rHi_R s * qEval r0Hi_R s := mul_le_mul hrb.2 hr0b.2 (hr0_pos.le.trans hr0b.1) (by linarith [hrl_pos, hrb.1, hrb.2])
    have hrr0_p : 0 ≤ qEval rLo_R s * qEval r0Lo_R s := mul_nonneg hrl_pos.le hr0_pos.le
    rw [hrew]; refine ⟨?_, ?_, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, le_div_iff₀ hsqrt_pos]; linarith [mul_le_mul_of_nonneg_left hsqrt_hi hdoxl_pos.le, mul_le_mul hrr0_lo ht.1 hc_pos.le (hrr0_p.trans hrr0_lo), hox_sub]
    · rw [div_mul_eq_mul_div, div_le_iff₀ hsqrt_pos]; linarith [mul_le_mul_of_nonneg_left hsqrt_lo hdoxh_pos.le, mul_le_mul hrr0_hi ht.2.1 (hc_pos.le.trans ht.1) (by linarith [hrr0_p, hrr0_lo, hrr0_hi]), hox_sup]
    · rw [div_mul_eq_mul_div, le_div_iff₀ hsqrt_pos]; linarith [mul_le_mul_of_nonpos_left hsqrt_lo hdoyl_neg.le, mul_le_mul_of_nonpos_right hrr0_hi (ht.2.2.2.trans hsh_neg.le), mul_le_mul_of_nonneg_left ht.2.2.1 (by linarith [hrr0_p, hrr0_lo, hrr0_hi] : 0 ≤ qEval rHi_R s * qEval r0Hi_R s), hoy_sub]
    · rw [div_mul_eq_mul_div, div_le_iff₀ hsqrt_pos]; linarith [mul_le_mul_of_nonpos_left hsqrt_hi hdoyh_neg.le, mul_le_mul_of_nonpos_right hrr0_lo (ht.2.2.2.trans hsh_neg.le), mul_le_mul_of_nonneg_left ht.2.2.2 hrr0_p, hoy_sup]
  have hox := integral_encl_seg hd_ox (fun g _ => hd_oxLo_R g) (fun g _ => hd_oxHi_R g) hox_init (fun g hg => ⟨(ho_encl g hg).1, (ho_encl g hg).2.1⟩)
  have hoy := integral_encl_seg hd_oy (fun g _ => hd_oyLo_R g) (fun g _ => hd_oyHi_R g) hoy_init (fun g hg => ⟨(ho_encl g hg).2.2.1, (ho_encl g hg).2.2.2⟩)
  intro g hg; exact ⟨hx_lo_le g hg, hx_hi_ge g hg, hr_lo_le g hg, hr_hi_ge g hg, (hox g hg).1, (hox g hg).2, (hoy g hg).1, (hoy g hg).2⟩

/-! ## 7. 和差角 `S.rail` 包围（无需 `arcsin`）、全区间紧包络与 `#348` `diagS0` 端到端闭合 -/

/-- **核心定理 A**：对任意覆盖 `[-X, G]` 的中央条带 `S : StripData`（`S.x' = odeR U g (S.x g)`、
    `S.x (-X) = x₀`、`S.rail 1 (-X) = centralC X`、`S.rail (-1) (-X) = centralZ`），
    在 Lean 4 内核无条件推出 `[-X, G]` 上的 `x, r, O_x, O_y` 两段紧定量包络（`x` 宽 `≤ 2.3e-6`）！ -/
theorem tight_strip_enclosure_R {U X x₀ G : ℝ} (S : StripData)
    (hU : U ∈ Icc ((15934986018 : ℝ) / 10 ^ 10) ((15934986019 : ℝ) / 10 ^ 10))
    (hX : X ∈ Ioo (0 : ℝ) 1) (hcosX : Real.cos X = X)
    (hx₀ : x₀ ∈ Ioo (0.875 : ℝ) 0.879)
    (hx₀_eq : odeK0 U (-X) x₀ = U * Real.sin X - 1)
    (hG : G ∈ Icc ((-28390763 : ℝ) / 10 ^ 8) ((-28390762 : ℝ) / 10 ^ 8))
    (hlo : S.lo ≤ -X) (hhi : bR ≤ S.hi)
    (hx_init_eq : S.x (-X) = x₀)
    (hxp_ode : ∀ g ∈ Icc S.lo S.hi, S.x' g = odeR U g (S.x g))
    (htop_init : S.rail 1 (-X) = centralC X)
    (hbot_init : S.rail (-1) (-X) = centralZ) :
    ∀ g ∈ Icc aR G,
      qEval xLo_R ((g - aR) / hR) ≤ S.x g ∧ S.x g ≤ qEval xHi_R ((g - aR) / hR) ∧
      qEval rLo_R ((g - aR) / hR) ≤ S.r g ∧ S.r g ≤ qEval rHi_R ((g - aR) / hR) ∧
      qEval oxLo_R ((g - aR) / hR) ≤ S.O g 0 ∧ S.O g 0 ≤ qEval oxHi_R ((g - aR) / hR) ∧
      qEval oyLo_R ((g - aR) / hR) ≤ S.O g 1 ∧ S.O g 1 ≤ qEval oyHi_R ((g - aR) / hR) := by
  have hXb := dottie_X_sharp8 hX hcosX
  have hx₀b := x0_sharp8 hU hX hcosX hx₀ hx₀_eq
  have hsinXb := sin_X_sharp hXb
  have hX_mem : -X ∈ Icc S.lo S.hi := ⟨hlo, by unfold bR at hhi; linarith [hXb.1, hhi]⟩
  obtain ⟨hr0_eq, hO0_eq⟩ := central_init_from_rails S hX_mem hX.1 hcosX htop_init hbot_init
  have hs0_lo : (-73908514 / 10 ^ 8 - aL) / hL ≤ (-X - aL) / hL := div_le_div_of_nonneg_right (by linarith [hXb.2]) (by unfold hL bL aL; norm_num)
  have hs0_hi : (-X - aL) / hL ≤ (-73908513 / 10 ^ 8 - aL) / hL := div_le_div_of_nonneg_right (by linarith [hXb.1]) (by unfold hL bL aL; norm_num)
  have hg0_L : -X ∈ Icc aL bL := ⟨by unfold aL; linarith [hXb.2], by unfold bL; linarith [hXb.1]⟩
  have hs0_in : (-X - aL) / hL ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith [hg0_L.1]) (by unfold hL bL aL; norm_num), (div_le_one (by unfold hL bL aL; norm_num)).mpr (by unfold hL; linarith [hg0_L.2])⟩
  -- Monotonicity on L gives initial inequalities at -X
  have hhL_pos : 0 < hL := by unfold hL bL aL; norm_num
  have hs_in_L : ∀ t ∈ Icc aL bL, (t - aL) / hL ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨div_nonneg (by linarith [ht.1]) hhL_pos.le, (div_le_one hhL_pos).mpr (by unfold hL; linarith [ht.2])⟩
  have hg0_L_lo : (-73908514 / 10 ^ 8 : ℝ) ∈ Icc aL bL := ⟨by unfold aL; norm_num, by unfold bL; norm_num⟩
  have hg0_L_hi : (-73908513 / 10 ^ 8 : ℝ) ∈ Icc aL bL := ⟨by unfold aL; norm_num, by unfold bL; norm_num⟩
  have hx_init_L : qEval xLo_L ((-X - aL) / hL) ≤ S.x (-X) ∧ S.x (-X) ≤ qEval xHi_L ((-X - aL) / hL) := by
    have hm1 : AntitoneOn (fun t => qEval xLo_L ((t - aL) / hL)) (Icc aL bL) := antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun t _ => (hd_xLo_L t).continuousAt.continuousWithinAt) (fun t _ => (hd_xLo_L t).differentiableAt.differentiableWithinAt) (fun t ht => by rw [(hd_xLo_L t).deriv]; have := cert_L_neg_dxLo (hs_in_L t (interior_subset ht)); rw [qEval_scale] at this; push_cast at this; linarith)
    have hm2 : AntitoneOn (fun t => qEval xHi_L ((t - aL) / hL)) (Icc aL bL) := antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun t _ => (hd_xHi_L t).continuousAt.continuousWithinAt) (fun t _ => (hd_xHi_L t).differentiableAt.differentiableWithinAt) (fun t ht => by rw [(hd_xHi_L t).deriv]; have := cert_L_neg_dxHi (hs_in_L t (interior_subset ht)); rw [qEval_scale] at this; push_cast at this; linarith)
    rw [hx_init_eq]
    exact ⟨by linarith [hm1 hg0_L_lo hg0_L (by linarith [hXb.2]), hx₀b.1, (show qEval xLo_L ((-73908514 / 10 ^ 8 - aL) / hL) ≤ 87683691 / 10 ^ 8 by norm_num [qEval, xLo_L, aL, bL, hL, polyEval])],
           by linarith [hm2 hg0_L hg0_L_hi (by linarith [hXb.1]), hx₀b.2, (show (87683694 : ℝ) / 10 ^ 8 ≤ qEval xHi_L ((-73908513 / 10 ^ 8 - aL) / hL) by norm_num [qEval, xHi_L, aL, bL, hL, polyEval])]⟩
  have hr0_b : S.r (-X) ∈ Icc ((73908513 / 10 ^ 8) / (87683694 / 10 ^ 8) : ℝ) ((73908514 / 10 ^ 8) / (87683691 / 10 ^ 8)) := by
    rw [hr0_eq, hx_init_eq]; exact ⟨div_le_div₀ (by linarith [hXb.1]) hXb.1 (by linarith [hx₀b.1]) hx₀b.2, div_le_div₀ (by linarith [hXb.2]) hXb.2 (by norm_num) hx₀b.1⟩
  have hc0_b : Real.sqrt (1 - S.x (-X) ^ 2) ∈ Icc ((480787873 : ℝ) / 10 ^ 9) ((480787931 : ℝ) / 10 ^ 9) := by
    rw [hx_init_eq]; constructor
    · exact Real.le_sqrt_of_sq_le (by have hsq : x₀ ^ 2 ≤ ((87683694 : ℝ) / 10 ^ 8) ^ 2 := pow_le_pow_left₀ (by linarith [hx₀b.1]) hx₀b.2 2; linarith [show ((480787873 : ℝ) / 10 ^ 9) ^ 2 ≤ 1 - ((87683694 : ℝ) / 10 ^ 8) ^ 2 by norm_num])
    · exact Real.sqrt_le_iff.mpr ⟨by norm_num, by have hsq : ((87683691 : ℝ) / 10 ^ 8) ^ 2 ≤ x₀ ^ 2 := pow_le_pow_left₀ (by norm_num) hx₀b.1 2; linarith [show 1 - ((87683691 : ℝ) / 10 ^ 8) ^ 2 ≤ ((480787931 : ℝ) / 10 ^ 9) ^ 2 by norm_num]⟩
  have hrc0_lo : (73908513 / 10 ^ 8) / (87683694 / 10 ^ 8) * ((480787873 : ℝ) / 10 ^ 9) ≤ S.r (-X) * Real.sqrt (1 - S.x (-X) ^ 2) := mul_le_mul hr0_b.1 hc0_b.1 (by norm_num) (by linarith [hr0_b.1])
  have hrc0_hi : S.r (-X) * Real.sqrt (1 - S.x (-X) ^ 2) ≤ (73908514 / 10 ^ 8) / (87683691 / 10 ^ 8) * ((480787931 : ℝ) / 10 ^ 9) := mul_le_mul hr0_b.2 hc0_b.2 (by linarith [hc0_b.1]) (by norm_num)
  have hs_diff_lo : (673612024 : ℝ) / 10 ^ 9 - (73908514 / 10 ^ 8) / (87683691 / 10 ^ 8) * (480787931 / 10 ^ 9) ≤ Real.sin X - S.r (-X) * Real.sqrt (1 - S.x (-X) ^ 2) := by linarith [hsinXb.1, hrc0_hi]
  have hs_diff_hi : Real.sin X - S.r (-X) * Real.sqrt (1 - S.x (-X) ^ 2) ≤ (673612037 : ℝ) / 10 ^ 9 - (73908513 / 10 ^ 8) / (87683694 / 10 ^ 8) * (480787873 / 10 ^ 9) := by linarith [hsinXb.2, hrc0_lo]
  have hsd_nn : 0 ≤ (673612024 : ℝ) / 10 ^ 9 - (73908514 / 10 ^ 8) / (87683691 / 10 ^ 8) * (480787931 / 10 ^ 9) := by norm_num
  have hox0_b : S.O (-X) 0 ∈ Icc (((673612024 / 10 ^ 9 - (73908514 / 10 ^ 8) / (87683691 / 10 ^ 8) * (480787931 / 10 ^ 9)) * (73908513 / 10 ^ 8)) : ℝ)
      ((673612037 / 10 ^ 9 - (73908513 / 10 ^ 8) / (87683694 / 10 ^ 8) * (480787873 / 10 ^ 9)) * (73908514 / 10 ^ 8)) := by
    rw [hO0_eq]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eVec, linVec2, e0, e1, Real.cos_neg, hcosX]
    change (Real.sin X - S.r (-X) * Real.sqrt (1 - S.x (-X) ^ 2)) * (X * 1 + Real.sin (-X) * 0) ∈ _
    rw [mul_one, mul_zero, add_zero]
    exact ⟨mul_le_mul hs_diff_lo hXb.1 (by norm_num) (by linarith [hs_diff_lo, hsd_nn]), mul_le_mul hs_diff_hi hXb.2 (by linarith [hXb.1]) (by linarith [hs_diff_hi, hs_diff_lo, hsd_nn])⟩
  have hoy0_b : S.O (-X) 1 ∈ Icc (-((673612037 / 10 ^ 9 - (73908513 / 10 ^ 8) / (87683694 / 10 ^ 8) * (480787873 / 10 ^ 9)) * (673612037 / 10 ^ 9)) : ℝ)
      (-((673612024 / 10 ^ 9 - (73908514 / 10 ^ 8) / (87683691 / 10 ^ 8) * (480787931 / 10 ^ 9)) * (673612024 / 10 ^ 9))) := by
    rw [hO0_eq]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eVec, linVec2, e0, e1, Real.sin_neg]
    change (Real.sin X - S.r (-X) * Real.sqrt (1 - S.x (-X) ^ 2)) * (Real.cos (-X) * 0 + (-Real.sin X) * 1) ∈ _
    rw [mul_zero, zero_add, mul_one, mul_neg]
    have h1 := mul_le_mul hs_diff_lo hsinXb.1 (by norm_num) (by linarith [hs_diff_lo, hsd_nn])
    have h2 := mul_le_mul hs_diff_hi hsinXb.2 (by linarith [hsinXb.1]) (by linarith [hs_diff_hi, hs_diff_lo, hsd_nn])
    exact ⟨by linarith, by linarith⟩
  have hr_init_L : qEval rLo_L ((-X - aL) / hL) ≤ S.r (-X) ∧ S.r (-X) ≤ qEval rHi_L ((-X - aL) / hL) := by
    have hm1 : AntitoneOn (fun t => qEval rLo_L ((t - aL) / hL)) (Icc aL bL) := antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun t _ => (hd_rLo_L t).continuousAt.continuousWithinAt) (fun t _ => (hd_rLo_L t).differentiableAt.differentiableWithinAt) (fun t ht => by rw [(hd_rLo_L t).deriv]; have := cert_L_neg_drLo (hs_in_L t (interior_subset ht)); rw [qEval_scale] at this; push_cast at this; linarith)
    have hm2 : AntitoneOn (fun t => qEval rHi_L ((t - aL) / hL)) (Icc aL bL) := antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun t _ => (hd_rHi_L t).continuousAt.continuousWithinAt) (fun t _ => (hd_rHi_L t).differentiableAt.differentiableWithinAt) (fun t ht => by rw [(hd_rHi_L t).deriv]; have := cert_L_neg_drHi (hs_in_L t (interior_subset ht)); rw [qEval_scale] at this; push_cast at this; linarith)
    exact ⟨by linarith [hm1 hg0_L_lo hg0_L (by linarith [hXb.2]), hr0_b.1, (show qEval rLo_L ((-73908514 / 10 ^ 8 - aL) / hL) ≤ (73908513 / 10 ^ 8) / (87683694 / 10 ^ 8) by norm_num [qEval, rLo_L, aL, bL, hL, polyEval])],
           by linarith [hm2 hg0_L hg0_L_hi (by linarith [hXb.1]), hr0_b.2, (show (73908514 / 10 ^ 8) / (87683691 / 10 ^ 8) ≤ qEval rHi_L ((-73908513 / 10 ^ 8 - aL) / hL) by norm_num [qEval, rHi_L, aL, bL, hL, polyEval])]⟩
  have hox_init_L : qEval oxLo_L ((-X - aL) / hL) ≤ S.O (-X) 0 ∧ S.O (-X) 0 ≤ qEval oxHi_L ((-X - aL) / hL) := by
    have hm1 : MonotoneOn (fun t => qEval oxLo_L ((t - aL) / hL)) (Icc aL bL) := monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t _ => (hd_oxLo_L t).continuousAt.continuousWithinAt) (fun t _ => (hd_oxLo_L t).differentiableAt.differentiableWithinAt) (fun t ht => by rw [(hd_oxLo_L t).deriv]; exact (cert_L_oxLo_inc (hs_in_L t (interior_subset ht))).le)
    have hm2 : MonotoneOn (fun t => qEval oxHi_L ((t - aL) / hL)) (Icc aL bL) := monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t _ => (hd_oxHi_L t).continuousAt.continuousWithinAt) (fun t _ => (hd_oxHi_L t).differentiableAt.differentiableWithinAt) (fun t ht => by rw [(hd_oxHi_L t).deriv]; exact (cert_L_oxHi_inc (hs_in_L t (interior_subset ht))).le)
    exact ⟨by linarith [hm1 hg0_L hg0_L_hi (by linarith [hXb.1]), hox0_b.1, (show qEval oxLo_L ((-73908513 / 10 ^ 8 - aL) / hL) ≤ ((673612024 / 10 ^ 9 - (73908514 / 10 ^ 8) / (87683691 / 10 ^ 8) * (480787931 / 10 ^ 9)) * (73908513 / 10 ^ 8)) by norm_num [qEval, oxLo_L, aL, bL, hL, polyEval])],
           by linarith [hm2 hg0_L_lo hg0_L (by linarith [hXb.2]), hox0_b.2, (show ((673612037 / 10 ^ 9 - (73908513 / 10 ^ 8) / (87683694 / 10 ^ 8) * (480787873 / 10 ^ 9)) * (73908514 / 10 ^ 8)) ≤ qEval oxHi_L ((-73908514 / 10 ^ 8 - aL) / hL) by norm_num [qEval, oxHi_L, aL, bL, hL, polyEval])]⟩
  have hoy_init_L : qEval oyLo_L ((-X - aL) / hL) ≤ S.O (-X) 1 ∧ S.O (-X) 1 ≤ qEval oyHi_L ((-X - aL) / hL) := by
    have hm1 : AntitoneOn (fun t => qEval oyLo_L ((t - aL) / hL)) (Icc aL bL) := antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun t _ => (hd_oyLo_L t).continuousAt.continuousWithinAt) (fun t _ => (hd_oyLo_L t).differentiableAt.differentiableWithinAt) (fun t ht => by rw [(hd_oyLo_L t).deriv]; have := cert_L_neg_oyLo_dec (hs_in_L t (interior_subset ht)); rw [qEval_scale] at this; push_cast at this; linarith)
    have hm2 : AntitoneOn (fun t => qEval oyHi_L ((t - aL) / hL)) (Icc aL bL) := antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun t _ => (hd_oyHi_L t).continuousAt.continuousWithinAt) (fun t _ => (hd_oyHi_L t).differentiableAt.differentiableWithinAt) (fun t ht => by rw [(hd_oyHi_L t).deriv]; have := cert_L_neg_oyHi_dec (hs_in_L t (interior_subset ht)); rw [qEval_scale] at this; push_cast at this; linarith)
    exact ⟨by linarith [hm1 hg0_L_lo hg0_L (by linarith [hXb.2]), hoy0_b.1, (show qEval oyLo_L ((-73908514 / 10 ^ 8 - aL) / hL) ≤ -((673612037 / 10 ^ 9 - (73908513 / 10 ^ 8) / (87683694 / 10 ^ 8) * (480787873 / 10 ^ 9)) * (673612037 / 10 ^ 9)) by norm_num [qEval, oyLo_L, aL, bL, hL, polyEval])],
           by linarith [hm2 hg0_L hg0_L_hi (by linarith [hXb.1]), hoy0_b.2, (show -((673612024 / 10 ^ 9 - (73908514 / 10 ^ 8) / (87683691 / 10 ^ 8) * (480787931 / 10 ^ 9)) * (673612024 / 10 ^ 9)) ≤ qEval oyHi_L ((-73908513 / 10 ^ 8 - aL) / hL) by norm_num [qEval, oyHi_L, aL, bL, hL, polyEval])]⟩
  -- Project S.hd_O to components 0 and 1
  have hd_ox_S : ∀ g ∈ Icc S.lo S.hi, HasDerivAt (fun t => S.O t 0) (S.r g * (1 + odeR U g (S.x g)) / (S.x g * Real.sqrt (1 - S.x g ^ 2)) * Real.cos g) g := fun g hg => by
    have h := (S.hd_O g hg).inner ℝ (hasDerivAt_const g e0)
    have h1 : (fun t => ⟪S.O t, e0⟫) = fun t => S.O t 0 := funext fun t => by rw [dot2]; simp [e0]
    rw [h1] at h; rw [← hxp_ode g hg]; convert h using 1; rw [inner_zero_right, zero_add, inner_smul_left, dot2]; simp [e0, e1, eVec, linVec2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hd_oy_S : ∀ g ∈ Icc S.lo S.hi, HasDerivAt (fun t => S.O t 1) (S.r g * (1 + odeR U g (S.x g)) / (S.x g * Real.sqrt (1 - S.x g ^ 2)) * Real.sin g) g := fun g hg => by
    have h := (S.hd_O g hg).inner ℝ (hasDerivAt_const g e1)
    have h1 : (fun t => ⟪S.O t, e1⟫) = fun t => S.O t 1 := funext fun t => by rw [dot2]; simp [e1]
    rw [h1] at h; rw [← hxp_ode g hg]; convert h using 1; rw [inner_zero_right, zero_add, inner_smul_left, dot2]; simp [e0, e1, eVec, linVec2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hd_r_S : ∀ g ∈ Icc S.lo S.hi, HasDerivAt S.r (-(S.r g * (1 + odeR U g (S.x g)) / S.x g)) g := fun g hg => by rw [← hxp_ode g hg]; exact S.hd_r g hg
  have hd_x_S : ∀ g ∈ Icc S.lo S.hi, HasDerivAt S.x (odeR U g (S.x g)) g := fun g hg => by rw [← hxp_ode g hg]; exact S.hd_x g hg
  have hsubL : ∀ g ∈ Icc (-X) bL, g ∈ Icc S.lo S.hi := fun g hg => ⟨by linarith [hg.1, hlo], by unfold bL at hg; unfold bR at hhi; linarith [hg.2, hhi]⟩
  have hL_res := seg_L_enclosure hU hg0_L hx_init_L hr_init_L hox_init_L hoy_init_L (fun g hg => hd_x_S g (hsubL g hg)) (fun g hg => hd_r_S g (hsubL g hg)) (fun g hg => hd_ox_S g (hsubL g hg)) (fun g hg => hd_oy_S g (hsubL g hg)) bL ⟨hg0_L.2, le_rfl⟩
  have hseam_L : (bL - aL) / hL = 1 := div_self (by unfold bL aL; norm_num)
  have hseam_R : (aR - aR) / hR = 0 := by simp
  rw [hseam_L, show bL = aR from rfl] at hL_res
  have hx_init_R : qEval xLo_R ((aR - aR) / hR) ≤ S.x aR ∧ S.x aR ≤ qEval xHi_R ((aR - aR) / hR) := by
    rw [hseam_R]; exact ⟨by linarith [hL_res.1, (show qEval xLo_R 0 ≤ qEval xLo_L 1 by norm_num [qEval, xLo_R, xLo_L, polyEval])], by linarith [hL_res.2.1, (show qEval xHi_L 1 ≤ qEval xHi_R 0 by norm_num [qEval, xHi_L, xHi_R, polyEval])]⟩
  have hr_init_R : qEval rLo_R ((aR - aR) / hR) ≤ S.r aR ∧ S.r aR ≤ qEval rHi_R ((aR - aR) / hR) := by
    rw [hseam_R]; exact ⟨by linarith [hL_res.2.2.1, (show qEval rLo_R 0 ≤ qEval rLo_L 1 by norm_num [qEval, rLo_R, rLo_L, polyEval])], by linarith [hL_res.2.2.2.1, (show qEval rHi_L 1 ≤ qEval rHi_R 0 by norm_num [qEval, rHi_L, rHi_R, polyEval])]⟩
  have hox_init_R : qEval oxLo_R ((aR - aR) / hR) ≤ S.O aR 0 ∧ S.O aR 0 ≤ qEval oxHi_R ((aR - aR) / hR) := by
    rw [hseam_R]; exact ⟨by linarith [hL_res.2.2.2.2.1, (show qEval oxLo_R 0 ≤ qEval oxLo_L 1 by norm_num [qEval, oxLo_R, oxLo_L, polyEval])], by linarith [hL_res.2.2.2.2.2.1, (show qEval oxHi_L 1 ≤ qEval oxHi_R 0 by norm_num [qEval, oxHi_L, oxHi_R, polyEval])]⟩
  have hoy_init_R : qEval oyLo_R ((aR - aR) / hR) ≤ S.O aR 1 ∧ S.O aR 1 ≤ qEval oyHi_R ((aR - aR) / hR) := by
    rw [hseam_R]; exact ⟨by linarith [hL_res.2.2.2.2.2.2.1, (show qEval oyLo_R 0 ≤ qEval oyLo_L 1 by norm_num [qEval, oyLo_R, oyLo_L, polyEval])], by linarith [hL_res.2.2.2.2.2.2.2, (show qEval oyHi_L 1 ≤ qEval oyHi_R 0 by norm_num [qEval, oyHi_L, oyHi_R, polyEval])]⟩
  have hsubR : ∀ g ∈ Icc aR bR, g ∈ Icc S.lo S.hi := fun g hg => ⟨by unfold aR at hg; linarith [hg.1, hXb.1, hlo], by linarith [hg.2, hhi]⟩
  -- Note: S.hi may be G + 0.001 > bR! Check: G >= -0.28390763, bR = -0.28390760, G + 0.001 >= -0.28290763 > bR!
  intro g hg; exact seg_R_enclosure hU ⟨le_rfl, by unfold aR bR; norm_num⟩ hx_init_R hr_init_R hox_init_R hoy_init_R (fun t ht => hd_x_S t (hsubR t ht)) (fun t ht => hd_r_S t (hsubR t ht)) (fun t ht => hd_ox_S t (hsubR t ht)) (fun t ht => hd_oy_S t (hsubR t ht)) g ⟨hg.1, by unfold bR; linarith [hg.2, hG.2]⟩

/-! ### 4 枚 `diagS0` 盒成员性证明（全部由两段单调端点 + 和差角公式内核证毕） -/

private theorem seg_R_mono_iv {g gl gh : ℝ} (hgl : aR ≤ gl) (hgh : gh ≤ bR) (hg : g ∈ Icc gl gh) :
    let sl := (gl - aR) / hR; let sh := (gh - aR) / hR; let s := (g - aR) / hR
    qEval xLo_R sh ≤ qEval xLo_R s ∧ qEval xHi_R s ≤ qEval xHi_R sl ∧
    qEval rLo_R sh ≤ qEval rLo_R s ∧ qEval rHi_R s ≤ qEval rHi_R sl ∧
    qEval cSQ_Lo_R sl ≤ qEval cSQ_Lo_R s ∧ qEval cSQ_Hi_R s ≤ qEval cSQ_Hi_R sh ∧
    qEval oxLo_R sl ≤ qEval oxLo_R s ∧ qEval oxHi_R s ≤ qEval oxHi_R sh ∧
    qEval oyLo_R sh ≤ qEval oyLo_R s ∧ qEval oyHi_R s ≤ qEval oyHi_R sl ∧
    qEval cLo_R sl ≤ qEval cLo_R s ∧ qEval cHi_R s ≤ qEval cHi_R sh ∧
    qEval sLo_R sl ≤ qEval sLo_R s ∧ qEval sHi_R s ≤ qEval sHi_R sh := by
  intro sl sh s
  have hh : 0 < hR := by unfold hR bR aR; norm_num
  have hsub : Icc sl sh ⊆ Icc (0 : ℝ) 1 := fun t ht => ⟨(div_nonneg (by linarith) hh.le).trans ht.1, ht.2.trans ((div_le_one hh).mpr (by unfold hR; linarith))⟩
  have hsm : s ∈ Icc sl sh := ⟨div_le_div_of_nonneg_right (by linarith [hg.1]) hh.le, div_le_div_of_nonneg_right (by linarith [hg.2]) hh.le⟩
  have hlo : sl ∈ Icc sl sh := ⟨le_rfl, hsm.1.trans hsm.2⟩
  have hhi : sh ∈ Icc sl sh := ⟨hsm.1.trans hsm.2, le_rfl⟩
  have anti : ∀ q dq : QPoly, (∀ t, HasDerivAt (fun u => qEval q u) (qEval dq t) t) → (∀ t ∈ Icc (0 : ℝ) 1, 0 < qEval (qScale (-1) dq) t) → ∀ u v, u ∈ Icc sl sh → v ∈ Icc sl sh → u ≤ v → qEval q v ≤ qEval q u :=
    fun q dq hd hpos _ _ hu hv huv => antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).differentiableAt.differentiableWithinAt) (fun t ht => by rw [(hd t).deriv]; have := hpos t (hsub (interior_subset ht)); rw [qEval_scale] at this; push_cast at this; linarith) hu hv huv
  have mono : ∀ q dq : QPoly, (∀ t, HasDerivAt (fun u => qEval q u) (qEval dq t) t) → (∀ t ∈ Icc (0 : ℝ) 1, 0 < qEval dq t) → ∀ u v, u ∈ Icc sl sh → v ∈ Icc sl sh → u ≤ v → qEval q u ≤ qEval q v :=
    fun q dq hd hpos _ _ hu hv huv => monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).differentiableAt.differentiableWithinAt) (fun t ht => by rw [(hd t).deriv]; exact (hpos t (hsub (interior_subset ht))).le) hu hv huv
  have anti_s : ∀ q dq : QPoly, (∀ t, HasDerivAt (fun u => qEval q ((u - aR) / hR)) (qEval dq ((t - aR) / hR)) t) → (∀ t ∈ Icc (0 : ℝ) 1, 0 < qEval (qScale (-1) dq) t) → ∀ u v, u ∈ Icc gl gh → v ∈ Icc gl gh → u ≤ v → qEval q ((v - aR) / hR) ≤ qEval q ((u - aR) / hR) :=
    fun q dq hd hpos _ _ hu hv huv => antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).differentiableAt.differentiableWithinAt) (fun t ht => by rw [(hd t).deriv]; have := hpos ((t - aR) / hR) ⟨div_nonneg (by linarith [(interior_subset ht).1]) hh.le, (div_le_one hh).mpr (by unfold hR; linarith [(interior_subset ht).2])⟩; rw [qEval_scale] at this; push_cast at this; linarith) hu hv huv
  have mono_s : ∀ q dq : QPoly, (∀ t, HasDerivAt (fun u => qEval q ((u - aR) / hR)) (qEval dq ((t - aR) / hR)) t) → (∀ t ∈ Icc (0 : ℝ) 1, 0 < qEval dq t) → ∀ u v, u ∈ Icc gl gh → v ∈ Icc gl gh → u ≤ v → qEval q ((u - aR) / hR) ≤ qEval q ((v - aR) / hR) :=
    fun q dq hd hpos _ _ hu hv huv => monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).differentiableAt.differentiableWithinAt) (fun t ht => by rw [(hd t).deriv]; exact (hpos ((t - aR) / hR) ⟨div_nonneg (by linarith [(interior_subset ht).1]) hh.le, (div_le_one hh).mpr (by unfold hR; linarith [(interior_subset ht).2])⟩).le) hu hv huv
  exact ⟨anti_s xLo_R dxLo_R hd_xLo_R (fun _ ht => cert_R_neg_dxLo ht) g gh hg ⟨hg.1.trans hg.2, le_rfl⟩ hg.2,
         anti_s xHi_R dxHi_R hd_xHi_R (fun _ ht => cert_R_neg_dxHi ht) gl g ⟨le_rfl, hg.1.trans hg.2⟩ hg hg.1,
         anti_s rLo_R drLo_R hd_rLo_R (fun _ ht => cert_R_neg_drLo ht) g gh hg ⟨hg.1.trans hg.2, le_rfl⟩ hg.2,
         anti_s rHi_R drHi_R hd_rHi_R (fun _ ht => cert_R_neg_drHi ht) gl g ⟨le_rfl, hg.1.trans hg.2⟩ hg hg.1,
         mono cSQ_Lo_R dcSQ_Lo_R hd_cSQ_Lo_R (fun _ ht => cert_R_dcSQ_Lo_inc ht) sl s hlo hsm hsm.1,
         mono cSQ_Hi_R dcSQ_Hi_R hd_cSQ_Hi_R (fun _ ht => cert_R_dcSQ_Hi_inc ht) s sh hsm hhi hsm.2,
         mono_s oxLo_R doxLo_R hd_oxLo_R (fun _ ht => cert_R_oxLo_inc ht) gl g ⟨le_rfl, hg.1.trans hg.2⟩ hg hg.1,
         mono_s oxHi_R doxHi_R hd_oxHi_R (fun _ ht => cert_R_oxHi_inc ht) g gh hg ⟨hg.1.trans hg.2, le_rfl⟩ hg.2,
         anti_s oyLo_R doyLo_R hd_oyLo_R (fun _ ht => cert_R_neg_oyLo_dec ht) g gh hg ⟨hg.1.trans hg.2, le_rfl⟩ hg.2,
         anti_s oyHi_R doyHi_R hd_oyHi_R (fun _ ht => cert_R_neg_oyHi_dec ht) gl g ⟨le_rfl, hg.1.trans hg.2⟩ hg hg.1,
         mono cLo_R dcLo_R hd_cLo_R (fun _ ht => cert_R_dcLo_inc ht) sl s hlo hsm hsm.1,
         mono cHi_R dcHi_R hd_cHi_R (fun _ ht => cert_R_dcHi_inc ht) s sh hsm hhi hsm.2,
         mono sLo_R dsLo_R hd_sLo_R (fun _ ht => cert_R_dsLo_inc ht) sl s hlo hsm hsm.1,
         mono sHi_R dsHi_R hd_sHi_R (fun _ ht => cert_R_dsHi_inc ht) s sh hsm hhi hsm.2⟩

private theorem rail_coord_top (S : StripData) (g : ℝ) (hx : S.x g ∈ Icc (-1 : ℝ) 1) :
    S.rail 1 g 0 = S.O g 0 + S.r g * (Real.cos g * Real.sqrt (1 - S.x g ^ 2) - Real.sin g * S.x g) ∧
    S.rail 1 g 1 = S.O g 1 + S.r g * (Real.sin g * Real.sqrt (1 - S.x g ^ 2) + Real.cos g * S.x g) := by
  rw [S.rail_top_eq_stripTop]; constructor
  · simp only [stripTop, unitVec, vec2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.cos_add, Real.cos_arcsin, Real.sin_arcsin hx.1 hx.2]; norm_num
  · simp only [stripTop, unitVec, vec2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.sin_add, Real.cos_arcsin, Real.sin_arcsin hx.1 hx.2]; norm_num

private theorem rail_coord_bot (S : StripData) (g : ℝ) (hx : S.x g ∈ Icc (-1 : ℝ) 1) :
    S.rail (-1) g 0 = S.O g 0 + S.r g * (Real.cos g * Real.sqrt (1 - S.x g ^ 2) + Real.sin g * S.x g) ∧
    S.rail (-1) g 1 = S.O g 1 + S.r g * (Real.sin g * Real.sqrt (1 - S.x g ^ 2) - Real.cos g * S.x g) := by
  rw [S.rail_bot_eq_stripBot]; constructor
  · simp only [stripBot, unitVec, vec2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.cos_sub, Real.cos_arcsin, Real.sin_arcsin hx.1 hx.2]; norm_num
  · simp only [stripBot, unitVec, vec2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.sin_sub, Real.cos_arcsin, Real.sin_arcsin hx.1 hx.2]; norm_num

private theorem diagS0_p_mem (S : StripData) {g : ℝ}
    (hg : g ∈ Icc (-39898727 / 100000000 : ℝ) (-19949363 / 50000000))
    (he : qEval xLo_R ((g - aR) / hR) ≤ S.x g ∧ S.x g ≤ qEval xHi_R ((g - aR) / hR) ∧
          qEval rLo_R ((g - aR) / hR) ≤ S.r g ∧ S.r g ≤ qEval rHi_R ((g - aR) / hR) ∧
          qEval oxLo_R ((g - aR) / hR) ≤ S.O g 0 ∧ S.O g 0 ≤ qEval oxHi_R ((g - aR) / hR) ∧
          qEval oyLo_R ((g - aR) / hR) ≤ S.O g 1 ∧ S.O g 1 ≤ qEval oyHi_R ((g - aR) / hR)) :
    diagS0_p.Mem (S.rail (-1) g) := by
  have hgl : aR ≤ (-39898727 / 100000000 : ℝ) := by unfold aR; norm_num
  have hgh : (-19949363 / 50000000 : ℝ) ≤ bR := by unfold bR; norm_num
  have hm := seg_R_mono_iv hgl hgh hg
  have hh : 0 < hR := by unfold hR bR aR; norm_num
  have hs01 : (g - aR) / hR ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith [hg.1]) hh.le, (div_le_one hh).mpr (by unfold hR; linarith [hg.2])⟩
  have ht := trig_bounds_R ⟨hgl.trans hg.1, hg.2.trans hgh⟩
  have hsq_lo : qEval cSQ_Lo_R ((g - aR) / hR) ≤ Real.sqrt (1 - S.x g ^ 2) := by
    have hc := cert_R_cLo_sq hs01; rw [qEval_sub (dp_sub (dp_int 1) (dp_mul dp_xHi_R dp_xHi_R)) (dp_mul dp_cSQ_Lo_R dp_cSQ_Lo_R), qEval_sub (dp_int 1) (dp_mul dp_xHi_R dp_xHi_R), qEval_int, qEval_mul, qEval_mul] at hc; push_cast at hc
    have hxpos : 0 < S.x g := by have := cert_R_xLo_gt hs01; rw [qEval_sub dp_xLo_R (dp_rat _ _ (by norm_num)), qEval_rat] at this; push_cast at this; linarith [he.1]
    exact Real.le_sqrt_of_sq_le (by nlinarith [he.2.1, hxpos, hc])
  have hsq_hi : Real.sqrt (1 - S.x g ^ 2) ≤ qEval cSQ_Hi_R ((g - aR) / hR) := by
    have hc := cert_R_cHi_sq hs01; rw [qEval_sub (dp_mul dp_cSQ_Hi_R dp_cSQ_Hi_R) (dp_sub (dp_int 1) (dp_mul dp_xLo_R dp_xLo_R)), qEval_sub (dp_int 1) (dp_mul dp_xLo_R dp_xLo_R), qEval_int, qEval_mul, qEval_mul] at hc; push_cast at hc
    have hx_lo_p : 0 < qEval xLo_R ((g - aR) / hR) := by have := cert_R_xLo_gt hs01; rw [qEval_sub dp_xLo_R (dp_rat _ _ (by norm_num)), qEval_rat] at this; push_cast at this; linarith
    have hc_hi_p : 0 ≤ qEval cSQ_Hi_R ((g - aR) / hR) := by
      have hcg : qEval cSQ_Hi_R ((g - aR) / hR) - qEval cSQ_Lo_R ((g - aR) / hR) = 2 * (2 * qEval dx_R ((g - aR) / hR) + 4e-7) := by unfold qEval cSQ_Hi_R cSQ_Lo_R dx_R; simp only [polyEval]; norm_num; ring
      linarith [cert_R_cLo_pos_sq hs01, cert_R_dx_pos hs01, hcg]
    exact Real.sqrt_le_iff.mpr ⟨hc_hi_p, by nlinarith [he.1, hx_lo_p, hc]⟩
  have hxI : ({ lo := (772879895797599597493998192803710964251878357867876371321 : ℚ) / 1216685228885853497046482862435268360320704000000000000000, hi := (559155865701427148135062224231305707231852851 : ℚ) / 880234056157388059535303186432000000000000000 } : QInterval).Mem (S.x g) := ⟨by linarith [he.1, hm.1, (show (772879895797599597493998192803710964251878357867876371321 / 1216685228885853497046482862435268360320704000000000000000 : ℝ) = qEval xLo_R (((-19949363 / 50000000) - aR) / hR) by unfold qEval xLo_R hR aR bR; simp only [polyEval]; norm_num)], by linarith [he.2.1, hm.2.1, (show (559155865701427148135062224231305707231852851 / 880234056157388059535303186432000000000000000 : ℝ) = qEval xHi_R (((-39898727 / 100000000) - aR) / hR) by unfold qEval xHi_R hR aR bR; simp only [polyEval]; norm_num)]⟩
  have hrI : ({ lo := (3161828280319933490904453391800359045703800002054601 : ℚ) / 4286132794882976258285994114942704768000000000000000, hi := (81434924196728551914610667087195677728609 : ℚ) / 110391479060340248883562086400000000000000 } : QInterval).Mem (S.r g) := ⟨by linarith [he.2.2.1, hm.2.2.1, (show (3161828280319933490904453391800359045703800002054601 / 4286132794882976258285994114942704768000000000000000 : ℝ) = qEval rLo_R (((-19949363 / 50000000) - aR) / hR) by unfold qEval rLo_R hR aR bR; simp only [polyEval]; norm_num)], by linarith [he.2.2.2.1, hm.2.2.2.1, (show (81434924196728551914610667087195677728609 / 110391479060340248883562086400000000000000 : ℝ) = qEval rHi_R (((-39898727 / 100000000) - aR) / hR) by unfold qEval rHi_R hR aR bR; simp only [polyEval]; norm_num)]⟩
  have hcI : ({ lo := (54385601988909731088944178764288849032844419127 : ℚ) / 70418724492591044762824254914560000000000000000, hi := (18793428382462153912817523620391926226711061122511852999187 : ℚ) / 24333704577717069940929657248705367206414080000000000000000 } : QInterval).Mem (Real.sqrt (1 - S.x g ^ 2)) := ⟨by linarith [hsq_lo, hm.2.2.2.2.1, (show (54385601988909731088944178764288849032844419127 / 70418724492591044762824254914560000000000000000 : ℝ) = qEval cSQ_Lo_R (((-39898727 / 100000000) - aR) / hR) by unfold qEval cSQ_Lo_R hR aR bR; simp only [polyEval]; norm_num)], by linarith [hsq_hi, hm.2.2.2.2.2.1, (show (18793428382462153912817523620391926226711061122511852999187 / 24333704577717069940929657248705367206414080000000000000000 : ℝ) = qEval cSQ_Hi_R (((-19949363 / 50000000) - aR) / hR) by unfold qEval cSQ_Hi_R hR aR bR; simp only [polyEval]; norm_num)]⟩
  have hoxI : ({ lo := (56426776458548796217680183983184276728581690333771782359 : ℚ) / 169004938782218507430778211794944000000000000000000000000, hi := (3249882482842803627261990590933803729910246300206667300620192211557 : ℚ) / 9733481831086827976371862899482146882565632000000000000000000000000 } : QInterval).Mem (S.O g 0) := ⟨by linarith [he.2.2.2.2.1, hm.2.2.2.2.2.2.1, (show (56426776458548796217680183983184276728581690333771782359 / 169004938782218507430778211794944000000000000000000000000 : ℝ) = qEval oxLo_R (((-39898727 / 100000000) - aR) / hR) by unfold qEval oxLo_R hR aR bR; simp only [polyEval]; norm_num)], by linarith [he.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1, (show (3249882482842803627261990590933803729910246300206667300620192211557 / 9733481831086827976371862899482146882565632000000000000000000000000 : ℝ) = qEval oxHi_R (((-19949363 / 50000000) - aR) / hR) by unfold qEval oxHi_R hR aR bR; simp only [polyEval]; norm_num)]⟩
  have hoyI : ({ lo := (-2596374584553872559261709893704576362204981338585751449986677834719 : ℚ) / 9733481831086827976371862899482146882565632000000000000000000000000, hi := (-105187419876678334454351779561381411223970677108563272657 : ℚ) / 394344857158509850671815827521536000000000000000000000000 } : QInterval).Mem (S.O g 1) := ⟨by linarith [he.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.1, (show (-2596374584553872559261709893704576362204981338585751449986677834719 / 9733481831086827976371862899482146882565632000000000000000000000000 : ℝ) = qEval oyLo_R (((-19949363 / 50000000) - aR) / hR) by unfold qEval oyLo_R hR aR bR; simp only [polyEval]; norm_num)], by linarith [he.2.2.2.2.2.2.2, hm.2.2.2.2.2.2.2.2.2.1, (show (-105187419876678334454351779561381411223970677108563272657 / 394344857158509850671815827521536000000000000000000000000 : ℝ) = qEval oyHi_R (((-39898727 / 100000000) - aR) / hR) by unfold qEval oyHi_R hR aR bR; simp only [polyEval]; norm_num)]⟩
  have hcgI : ({ lo := (442298350580833833553683661468225034385781942889288579047799147 : ℚ) / 480000000000000000000000000000000000000000000000000000000000000, hi := (6910911759961930053937521581354235680470425157529700883309027 : ℚ) / 7500000000000000000000000000000000000000000000000000000000000 } : QInterval).Mem (Real.cos g) := ⟨by linarith [ht.1, hm.2.2.2.2.2.2.2.2.2.2.1, (show (442298350580833833553683661468225034385781942889288579047799147 / 480000000000000000000000000000000000000000000000000000000000000 : ℝ) = qEval cLo_R (((-39898727 / 100000000) - aR) / hR) by unfold qEval cLo_R hR aR bR; simp only [polyEval]; norm_num)], by linarith [ht.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.1, (show (6910911759961930053937521581354235680470425157529700883309027 / 7500000000000000000000000000000000000000000000000000000000000 : ℝ) = qEval cHi_R (((-19949363 / 50000000) - aR) / hR) by unfold qEval cHi_R hR aR bR; simp only [polyEval]; norm_num)]⟩
  have hsgI : ({ lo := (-559418913891970585387623639931510687694965343611351428128420059 : ℚ) / 1440000000000000000000000000000000000000000000000000000000000000, hi := (-8740920313234688079869737094247799006451904494684612154590419 : ℚ) / 22500000000000000000000000000000000000000000000000000000000000 } : QInterval).Mem (Real.sin g) := ⟨by linarith [ht.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.1, (show (-559418913891970585387623639931510687694965343611351428128420059 / 1440000000000000000000000000000000000000000000000000000000000000 : ℝ) = qEval sLo_R (((-39898727 / 100000000) - aR) / hR) by unfold qEval sLo_R hR aR bR; simp only [polyEval]; norm_num)], by linarith [ht.2.2.2, hm.2.2.2.2.2.2.2.2.2.2.2.2.2, (show (-8740920313234688079869737094247799006451904494684612154590419 / 22500000000000000000000000000000000000000000000000000000000000 : ℝ) = qEval sHi_R (((-19949363 / 50000000) - aR) / hR) by unfold qEval sHi_R hR aR bR; simp only [polyEval]; norm_num)]⟩
  have hpx := mem_qAdd hoxI (mem_qMul hrI (mem_qAdd (mem_qMul hcgI hcI) (mem_qMul hsgI hxI)))
  have hpy := mem_qAdd hoyI (mem_qMul hrI (mem_qSub (mem_qMul hsgI hcI) (mem_qMul hcgI hxI)))
  have hrc := rail_coord_bot S g ⟨by linarith [hxI.1, (show (-1 : ℝ) ≤ (772879895797599597493998192803710964251878357867876371321 : ℝ) / 1216685228885853497046482862435268360320704000000000000000 by norm_num)], by linarith [hxI.2, (show (559155865701427148135062224231305707231852851 : ℝ) / 880234056157388059535303186432000000000000000 ≤ 1 by norm_num)]⟩
  exact ⟨⟨by rw [hrc.1]; exact le_trans (by norm_num [diagS0_p, Lean17Q.qAdd, Lean17Q.qSub, Lean17Q.qMul]) hpx.1, by rw [hrc.1]; exact le_trans hpx.2 (by norm_num [diagS0_p, Lean17Q.qAdd, Lean17Q.qSub, Lean17Q.qMul])⟩,
         ⟨by rw [hrc.2]; exact le_trans (by norm_num [diagS0_p, Lean17Q.qAdd, Lean17Q.qSub, Lean17Q.qMul]) hpy.1, by rw [hrc.2]; exact le_trans hpy.2 (by norm_num [diagS0_p, Lean17Q.qAdd, Lean17Q.qSub, Lean17Q.qMul])⟩⟩

private theorem diagS0_q_mem (S : StripData) {g : ℝ}
    (hg : g ∈ Icc (-28390763 / 100000000 : ℝ) (-14195381 / 50000000))
    (he : qEval xLo_R ((g - aR) / hR) ≤ S.x g ∧ S.x g ≤ qEval xHi_R ((g - aR) / hR) ∧
          qEval rLo_R ((g - aR) / hR) ≤ S.r g ∧ S.r g ≤ qEval rHi_R ((g - aR) / hR) ∧
          qEval oxLo_R ((g - aR) / hR) ≤ S.O g 0 ∧ S.O g 0 ≤ qEval oxHi_R ((g - aR) / hR) ∧
          qEval oyLo_R ((g - aR) / hR) ≤ S.O g 1 ∧ S.O g 1 ≤ qEval oyHi_R ((g - aR) / hR)) :
    diagS0_q.Mem (S.rail 1 g) := by
  have hgl : aR ≤ (-28390763 / 100000000 : ℝ) := by unfold aR; norm_num
  have hgh : (-14195381 / 50000000 : ℝ) ≤ bR := by unfold bR; norm_num
  have hm := seg_R_mono_iv hgl hgh hg
  have hh : 0 < hR := by unfold hR bR aR; norm_num
  have hs01 : (g - aR) / hR ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith [hg.1]) hh.le, (div_le_one hh).mpr (by unfold hR; linarith [hg.2])⟩
  have ht := trig_bounds_R ⟨hgl.trans hg.1, hg.2.trans hgh⟩
  have hsq_lo : qEval cSQ_Lo_R ((g - aR) / hR) ≤ Real.sqrt (1 - S.x g ^ 2) := by
    have hc := cert_R_cLo_sq hs01; rw [qEval_sub (dp_sub (dp_int 1) (dp_mul dp_xHi_R dp_xHi_R)) (dp_mul dp_cSQ_Lo_R dp_cSQ_Lo_R), qEval_sub (dp_int 1) (dp_mul dp_xHi_R dp_xHi_R), qEval_int, qEval_mul, qEval_mul] at hc; push_cast at hc
    have hxpos : 0 < S.x g := by have := cert_R_xLo_gt hs01; rw [qEval_sub dp_xLo_R (dp_rat _ _ (by norm_num)), qEval_rat] at this; push_cast at this; linarith [he.1]
    exact Real.le_sqrt_of_sq_le (by nlinarith [he.2.1, hxpos, hc])
  have hsq_hi : Real.sqrt (1 - S.x g ^ 2) ≤ qEval cSQ_Hi_R ((g - aR) / hR) := by
    have hc := cert_R_cHi_sq hs01; rw [qEval_sub (dp_mul dp_cSQ_Hi_R dp_cSQ_Hi_R) (dp_sub (dp_int 1) (dp_mul dp_xLo_R dp_xLo_R)), qEval_sub (dp_int 1) (dp_mul dp_xLo_R dp_xLo_R), qEval_int, qEval_mul, qEval_mul] at hc; push_cast at hc
    have hx_lo_p : 0 < qEval xLo_R ((g - aR) / hR) := by have := cert_R_xLo_gt hs01; rw [qEval_sub dp_xLo_R (dp_rat _ _ (by norm_num)), qEval_rat] at this; push_cast at this; linarith
    have hc_hi_p : 0 ≤ qEval cSQ_Hi_R ((g - aR) / hR) := by
      have hcg : qEval cSQ_Hi_R ((g - aR) / hR) - qEval cSQ_Lo_R ((g - aR) / hR) = 2 * (2 * qEval dx_R ((g - aR) / hR) + 4e-7) := by unfold qEval cSQ_Hi_R cSQ_Lo_R dx_R; simp only [polyEval]; norm_num; ring
      linarith [cert_R_cLo_pos_sq hs01, cert_R_dx_pos hs01, hcg]
    exact Real.sqrt_le_iff.mpr ⟨hc_hi_p, by nlinarith [he.1, hx_lo_p, hc]⟩
  have hxI : ({ lo := (682754572149007023118947398334754401767720198223825455597 : ℚ) / 1216685228885853497046482862435268360320704000000000000000, hi := (21848254634512222425688406809862383993220034623260281503901 : ℚ) / 38933927324347311905487451597928587530262528000000000000000 } : QInterval).Mem (S.x g) := ⟨by linarith [he.1, hm.1, (show (682754572149007023118947398334754401767720198223825455597 / 1216685228885853497046482862435268360320704000000000000000 : ℝ) = qEval xLo_R (((-14195381 / 50000000) - aR) / hR) by unfold qEval xLo_R hR aR bR; simp only [polyEval]; norm_num)], by linarith [he.2.1, hm.2.1, (show (21848254634512222425688406809862383993220034623260281503901 / 38933927324347311905487451597928587530262528000000000000000 : ℝ) = qEval xHi_R (((-28390763 / 100000000) - aR) / hR) by unfold qEval xHi_R hR aR bR; simp only [polyEval]; norm_num)]⟩
  have hrI : ({ lo := (590364236177796475477758353165033883665750293214077 : ℚ) / 857226558976595251657198822988540953600000000000000, hi := (188918868180224876118762609754728819587520715998416013 : ℚ) / 274312498872510480530303623356333105152000000000000000 } : QInterval).Mem (S.r g) := ⟨by linarith [he.2.2.1, hm.2.2.1, (show (590364236177796475477758353165033883665750293214077 / 857226558976595251657198822988540953600000000000000 : ℝ) = qEval rLo_R (((-14195381 / 50000000) - aR) / hR) by unfold qEval rLo_R hR aR bR; simp only [polyEval]; norm_num)], by linarith [he.2.2.2.1, hm.2.2.2.1, (show (188918868180224876118762609754728819587520715998416013 / 274312498872510480530303623356333105152000000000000000 : ℝ) = qEval rHi_R (((-28390763 / 100000000) - aR) / hR) by unfold qEval rHi_R hR aR bR; simp only [polyEval]; norm_num)]⟩
  have hcI : ({ lo := (2578059868069693843082819711331053614632104542184073174110587 : ℚ) / 3114714185947784952438996127834287002421002240000000000000000, hi := (20141247390855932442756489543749179169244438667351770503621 : ℚ) / 24333704577717069940929657248705367206414080000000000000000 } : QInterval).Mem (Real.sqrt (1 - S.x g ^ 2)) := ⟨by linarith [hsq_lo, hm.2.2.2.2.1, (show (2578059868069693843082819711331053614632104542184073174110587 / 3114714185947784952438996127834287002421002240000000000000000 : ℝ) = qEval cSQ_Lo_R (((-28390763 / 100000000) - aR) / hR) by unfold qEval cSQ_Lo_R hR aR bR; simp only [polyEval]; norm_num)], by linarith [hsq_hi, hm.2.2.2.2.2.1, (show (20141247390855932442756489543749179169244438667351770503621 / 24333704577717069940929657248705367206414080000000000000000 : ℝ) = qEval cSQ_Hi_R (((-14195381 / 50000000) - aR) / hR) by unfold qEval cSQ_Hi_R hR aR bR; simp only [polyEval]; norm_num)]⟩
  have hoxI : ({ lo := (2926281762090889365616466409042145239402578361788658994081136952076111 : ℚ) / 7475314046274683885853590706802288805810405376000000000000000000000000, hi := (3810452643093650382708116971509811340607000764779561070088431104357 : ℚ) / 9733481831086827976371862899482146882565632000000000000000000000000 } : QInterval).Mem (S.O g 0) := ⟨by linarith [he.2.2.2.2.1, hm.2.2.2.2.2.2.1, (show (2926281762090889365616466409042145239402578361788658994081136952076111 / 7475314046274683885853590706802288805810405376000000000000000000000000 : ℝ) = qEval oxLo_R (((-28390763 / 100000000) - aR) / hR) by unfold qEval oxLo_R hR aR bR; simp only [polyEval]; norm_num)], by linarith [he.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1, (show (3810452643093650382708116971509811340607000764779561070088431104357 / 9733481831086827976371862899482146882565632000000000000000000000000 : ℝ) = qEval oxHi_R (((-14195381 / 50000000) - aR) / hR) by unfold qEval oxHi_R hR aR bR; simp only [polyEval]; norm_num)]⟩
  have hoyI : ({ lo := (-19566286372799443634369810840171277602821275952790670487651111270233 : ℚ) / 68134372817607795834603040296375028177959424000000000000000000000000, hi := (-5008783139341197110048886860423532820032044216955544483456445852332953 : ℚ) / 17442399441307595733658378315872007213557612544000000000000000000000000 } : QInterval).Mem (S.O g 1) := ⟨by linarith [he.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.1, (show (-19566286372799443634369810840171277602821275952790670487651111270233 / 68134372817607795834603040296375028177959424000000000000000000000000 : ℝ) = qEval oyLo_R (((-14195381 / 50000000) - aR) / hR) by unfold qEval oyLo_R hR aR bR; simp only [polyEval]; norm_num)], by linarith [he.2.2.2.2.2.2.2, hm.2.2.2.2.2.2.2.2.2.1, (show (-5008783139341197110048886860423532820032044216955544483456445852332953 / 17442399441307595733658378315872007213557612544000000000000000000000000 : ℝ) = qEval oyHi_R (((-28390763 / 100000000) - aR) / hR) by unfold qEval oyHi_R hR aR bR; simp only [polyEval]; norm_num)]⟩
  have hcgI : ({ lo := (460784739749280019651200781234219576092223324481734695405125267 : ℚ) / 480000000000000000000000000000000000000000000000000000000000000, hi := (7199761582590673391763019022543338184540420213330025127264363 : ℚ) / 7500000000000000000000000000000000000000000000000000000000000 } : QInterval).Mem (Real.cos g) := ⟨by linarith [ht.1, hm.2.2.2.2.2.2.2.2.2.2.1, (show (460784739749280019651200781234219576092223324481734695405125267 / 480000000000000000000000000000000000000000000000000000000000000 : ℝ) = qEval cLo_R (((-28390763 / 100000000) - aR) / hR) by unfold qEval cLo_R hR aR bR; simp only [polyEval]; norm_num)], by linarith [ht.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.1, (show (7199761582590673391763019022543338184540420213330025127264363 / 7500000000000000000000000000000000000000000000000000000000000 : ℝ) = qEval cHi_R (((-14195381 / 50000000) - aR) / hR) by unfold qEval cHi_R hR aR bR; simp only [polyEval]; norm_num)]⟩
  have hsgI : ({ lo := (-403356928767221580648203824482048096017358203903915926813741699 : ℚ) / 1440000000000000000000000000000000000000000000000000000000000000, hi := (-6302451786994989462527207281674126213453831595613807658664411 : ℚ) / 22500000000000000000000000000000000000000000000000000000000000 } : QInterval).Mem (Real.sin g) := ⟨by linarith [ht.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.1, (show (-403356928767221580648203824482048096017358203903915926813741699 / 1440000000000000000000000000000000000000000000000000000000000000 : ℝ) = qEval sLo_R (((-28390763 / 100000000) - aR) / hR) by unfold qEval sLo_R hR aR bR; simp only [polyEval]; norm_num)], by linarith [ht.2.2.2, hm.2.2.2.2.2.2.2.2.2.2.2.2.2, (show (-6302451786994989462527207281674126213453831595613807658664411 / 22500000000000000000000000000000000000000000000000000000000000 : ℝ) = qEval sHi_R (((-14195381 / 50000000) - aR) / hR) by unfold qEval sHi_R hR aR bR; simp only [polyEval]; norm_num)]⟩
  have hpx := mem_qAdd hoxI (mem_qMul hrI (mem_qSub (mem_qMul hcgI hcI) (mem_qMul hsgI hxI)))
  have hpy := mem_qAdd hoyI (mem_qMul hrI (mem_qAdd (mem_qMul hsgI hcI) (mem_qMul hcgI hxI)))
  have hrc := rail_coord_top S g ⟨by linarith [hxI.1, (show (-1 : ℝ) ≤ (682754572149007023118947398334754401767720198223825455597 : ℝ) / 1216685228885853497046482862435268360320704000000000000000 by norm_num)], by linarith [hxI.2, (show (21848254634512222425688406809862383993220034623260281503901 : ℝ) / 38933927324347311905487451597928587530262528000000000000000 ≤ 1 by norm_num)]⟩
  exact ⟨⟨by rw [hrc.1]; exact le_trans (by norm_num [diagS0_q, Lean17Q.qAdd, Lean17Q.qSub, Lean17Q.qMul]) hpx.1, by rw [hrc.1]; exact le_trans hpx.2 (by norm_num [diagS0_q, Lean17Q.qAdd, Lean17Q.qSub, Lean17Q.qMul])⟩,
         ⟨by rw [hrc.2]; exact le_trans (by norm_num [diagS0_q, Lean17Q.qAdd, Lean17Q.qSub, Lean17Q.qMul]) hpy.1, by rw [hrc.2]; exact le_trans hpy.2 (by norm_num [diagS0_q, Lean17Q.qAdd, Lean17Q.qSub, Lean17Q.qMul])⟩⟩

private theorem diagS0_a_mem (S : StripData) {g : ℝ}
    (hg : g ∈ Icc (-6828949 / 20000000 : ℝ) (-4268093 / 12500000))
    (he : qEval xLo_R ((g - aR) / hR) ≤ S.x g ∧ S.x g ≤ qEval xHi_R ((g - aR) / hR) ∧
          qEval rLo_R ((g - aR) / hR) ≤ S.r g ∧ S.r g ≤ qEval rHi_R ((g - aR) / hR) ∧
          qEval oxLo_R ((g - aR) / hR) ≤ S.O g 0 ∧ S.O g 0 ≤ qEval oxHi_R ((g - aR) / hR) ∧
          qEval oyLo_R ((g - aR) / hR) ≤ S.O g 1 ∧ S.O g 1 ≤ qEval oyHi_R ((g - aR) / hR)) :
    diagS0_a.Mem (S.rail 1 g) := by
  have hgl : aR ≤ (-6828949 / 20000000 : ℝ) := by unfold aR; norm_num
  have hgh : (-4268093 / 12500000 : ℝ) ≤ bR := by unfold bR; norm_num
  have hm := seg_R_mono_iv hgl hgh hg
  have hh : 0 < hR := by unfold hR bR aR; norm_num
  have hs01 : (g - aR) / hR ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith [hg.1]) hh.le, (div_le_one hh).mpr (by unfold hR; linarith [hg.2])⟩
  have ht := trig_bounds_R ⟨hgl.trans hg.1, hg.2.trans hgh⟩
  have hsq_lo : qEval cSQ_Lo_R ((g - aR) / hR) ≤ Real.sqrt (1 - S.x g ^ 2) := by
    have hc := cert_R_cLo_sq hs01; rw [qEval_sub (dp_sub (dp_int 1) (dp_mul dp_xHi_R dp_xHi_R)) (dp_mul dp_cSQ_Lo_R dp_cSQ_Lo_R), qEval_sub (dp_int 1) (dp_mul dp_xHi_R dp_xHi_R), qEval_int, qEval_mul, qEval_mul] at hc; push_cast at hc
    have hxpos : 0 < S.x g := by have := cert_R_xLo_gt hs01; rw [qEval_sub dp_xLo_R (dp_rat _ _ (by norm_num)), qEval_rat] at this; push_cast at this; linarith [he.1]
    exact Real.le_sqrt_of_sq_le (by nlinarith [he.2.1, hxpos, hc])
  have hsq_hi : Real.sqrt (1 - S.x g ^ 2) ≤ qEval cSQ_Hi_R ((g - aR) / hR) := by
    have hc := cert_R_cHi_sq hs01; rw [qEval_sub (dp_mul dp_cSQ_Hi_R dp_cSQ_Hi_R) (dp_sub (dp_int 1) (dp_mul dp_xLo_R dp_xLo_R)), qEval_sub (dp_int 1) (dp_mul dp_xLo_R dp_xLo_R), qEval_int, qEval_mul, qEval_mul] at hc; push_cast at hc
    have hx_lo_p : 0 < qEval xLo_R ((g - aR) / hR) := by have := cert_R_xLo_gt hs01; rw [qEval_sub dp_xLo_R (dp_rat _ _ (by norm_num)), qEval_rat] at this; push_cast at this; linarith
    have hc_hi_p : 0 ≤ qEval cSQ_Hi_R ((g - aR) / hR) := by
      have hcg : qEval cSQ_Hi_R ((g - aR) / hR) - qEval cSQ_Lo_R ((g - aR) / hR) = 2 * (2 * qEval dx_R ((g - aR) / hR) + 4e-7) := by unfold qEval cSQ_Hi_R cSQ_Lo_R dx_R; simp only [polyEval]; norm_num; ring
      linarith [cert_R_cLo_pos_sq hs01, cert_R_dx_pos hs01, hcg]
    exact Real.sqrt_le_iff.mpr ⟨hc_hi_p, by nlinarith [he.1, hx_lo_p, hc]⟩
  have hxI : ({ lo := (355136158900006784953079662237963202148527192649983533 : ℚ) / 594084584416920652854727960173470879062843750000000000, hi := (930971210272723891387581413297705405064583267155801501 : ℚ) / 1557357092973892476219498063917143501210501120000000000 } : QInterval).Mem (S.x g) := ⟨by linarith [he.1, hm.1, (show (355136158900006784953079662237963202148527192649983533 / 594084584416920652854727960173470879062843750000000000 : ℝ) = qEval xLo_R (((-4268093 / 12500000) - aR) / hR) by unfold qEval xLo_R hR aR bR; simp only [polyEval]; norm_num)], by linarith [he.2.1, hm.2.1, (show (930971210272723891387581413297705405064583267155801501 / 1557357092973892476219498063917143501210501120000000000 : ℝ) = qEval xHi_R (((-6828949 / 20000000) - aR) / hR) by unfold qEval xHi_R hR aR bR; simp only [polyEval]; norm_num)]⟩
  have hrI : ({ lo := (747161152251057928531100397996299009373549049907 : ℚ) / 1046419139375726625558104031968433781250000000000, hi := (62676948655420142145266714204194724688945883471569 : ℚ) / 87779999639203353769697159474026593648640000000000 } : QInterval).Mem (S.r g) := ⟨by linarith [he.2.2.1, hm.2.2.1, (show (747161152251057928531100397996299009373549049907 / 1046419139375726625558104031968433781250000000000 : ℝ) = qEval rLo_R (((-4268093 / 12500000) - aR) / hR) by unfold qEval rLo_R hR aR bR; simp only [polyEval]; norm_num)], by linarith [he.2.2.2.1, hm.2.2.2.1, (show (62676948655420142145266714204194724688945883471569 / 87779999639203353769697159474026593648640000000000 : ℝ) = qEval rHi_R (((-6828949 / 20000000) - aR) / hR) by unfold qEval rHi_R hR aR bR; simp only [polyEval]; norm_num)]⟩
  have hcI : ({ lo := (31960524586968090802556285208663274732518958258995654917 : ℚ) / 39868341580131647391219150436278873630988828672000000000, hi := (297657342139565523658706395630035257558783852382532163 : ℚ) / 371302865260575408034204975108419299414277343750000000 } : QInterval).Mem (Real.sqrt (1 - S.x g ^ 2)) := ⟨by linarith [hsq_lo, hm.2.2.2.2.1, (show (31960524586968090802556285208663274732518958258995654917 / 39868341580131647391219150436278873630988828672000000000 : ℝ) = qEval cSQ_Lo_R (((-6828949 / 20000000) - aR) / hR) by unfold qEval cSQ_Lo_R hR aR bR; simp only [polyEval]; norm_num)], by linarith [hsq_hi, hm.2.2.2.2.2.1, (show (297657342139565523658706395630035257558783852382532163 / 371302865260575408034204975108419299414277343750000000 : ℝ) = qEval cSQ_Hi_R (((-4268093 / 12500000) - aR) / hR) by unfold qEval cSQ_Hi_R hR aR bR; simp only [polyEval]; norm_num)]⟩
  have hoxI : ({ lo := (34627848506679819050928667848667668851396905298958109688875837451 : ℚ) / 95684019792315953738925961047069296714373188812800000000000000000, hi := (53751625533454181059273660428396103710610259490279640873856107 : ℚ) / 148521146104230163213681990043367719765710937500000000000000000 } : QInterval).Mem (S.O g 0) := ⟨by linarith [he.2.2.2.2.1, hm.2.2.2.2.2.2.1, (show (34627848506679819050928667848667668851396905298958109688875837451 / 95684019792315953738925961047069296714373188812800000000000000000 : ℝ) = qEval oxLo_R (((-6828949 / 20000000) - aR) / hR) by unfold qEval oxLo_R hR aR bR; simp only [polyEval]; norm_num)], by linarith [he.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1, (show (53751625533454181059273660428396103710610259490279640873856107 / 148521146104230163213681990043367719765710937500000000000000000 : ℝ) = qEval oxHi_R (((-4268093 / 12500000) - aR) / hR) by unfold qEval oxHi_R hR aR bR; simp only [polyEval]; norm_num)]⟩
  have hoyI : ({ lo := (-288625772373000590321982219135980940906526911296720303476572633 : ℚ) / 1039648022729611142495773930303574038359976562500000000000000000, hi := (-61979953290954856669065824360310966588295780814317325652231373821 : ℚ) / 223262712848737225390827242443161692333537440563200000000000000000 } : QInterval).Mem (S.O g 1) := ⟨by linarith [he.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.1, (show (-288625772373000590321982219135980940906526911296720303476572633 / 1039648022729611142495773930303574038359976562500000000000000000 : ℝ) = qEval oyLo_R (((-4268093 / 12500000) - aR) / hR) by unfold qEval oyLo_R hR aR bR; simp only [polyEval]; norm_num)], by linarith [he.2.2.2.2.2.2.2, hm.2.2.2.2.2.2.2.2.2.1, (show (-61979953290954856669065824360310966588295780814317325652231373821 / 223262712848737225390827242443161692333537440563200000000000000000 : ℝ) = qEval oyHi_R (((-6828949 / 20000000) - aR) / hR) by unfold qEval oyHi_R hR aR bR; simp only [polyEval]; norm_num)]⟩
  have hcgI : ({ lo := (28946564260390447684445808623587860141475618182038836569827 : ℚ) / 30720000000000000000000000000000000000000000000000000000000, hi := (110422379972628691116605773598654624487292752413631668966563 : ℚ) / 117187500000000000000000000000000000000000000000000000000000 } : QInterval).Mem (Real.cos g) := ⟨by linarith [ht.1, hm.2.2.2.2.2.2.2.2.2.2.1, (show (28946564260390447684445808623587860141475618182038836569827 / 30720000000000000000000000000000000000000000000000000000000 : ℝ) = qEval cLo_R (((-6828949 / 20000000) - aR) / hR) by unfold qEval cLo_R hR aR bR; simp only [polyEval]; norm_num)], by linarith [ht.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.1, (show (110422379972628691116605773598654624487292752413631668966563 / 117187500000000000000000000000000000000000000000000000000000 : ℝ) = qEval cHi_R (((-4268093 / 12500000) - aR) / hR) by unfold qEval cHi_R hR aR bR; simp only [polyEval]; norm_num)]⟩
  have hsgI : ({ lo := (-30859898826989109899636396938482134538124635925537646808019 : ℚ) / 92160000000000000000000000000000000000000000000000000000000, hi := (-117721168219483109757171643102448671382195075675585259057811 : ℚ) / 351562500000000000000000000000000000000000000000000000000000 } : QInterval).Mem (Real.sin g) := ⟨by linarith [ht.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.1, (show (-30859898826989109899636396938482134538124635925537646808019 / 92160000000000000000000000000000000000000000000000000000000 : ℝ) = qEval sLo_R (((-6828949 / 20000000) - aR) / hR) by unfold qEval sLo_R hR aR bR; simp only [polyEval]; norm_num)], by linarith [ht.2.2.2, hm.2.2.2.2.2.2.2.2.2.2.2.2.2, (show (-117721168219483109757171643102448671382195075675585259057811 / 351562500000000000000000000000000000000000000000000000000000 : ℝ) = qEval sHi_R (((-4268093 / 12500000) - aR) / hR) by unfold qEval sHi_R hR aR bR; simp only [polyEval]; norm_num)]⟩
  have hpx := mem_qAdd hoxI (mem_qMul hrI (mem_qSub (mem_qMul hcgI hcI) (mem_qMul hsgI hxI)))
  have hpy := mem_qAdd hoyI (mem_qMul hrI (mem_qAdd (mem_qMul hsgI hcI) (mem_qMul hcgI hxI)))
  have hrc := rail_coord_top S g ⟨by linarith [hxI.1, (show (-1 : ℝ) ≤ (355136158900006784953079662237963202148527192649983533 : ℝ) / 594084584416920652854727960173470879062843750000000000 by norm_num)], by linarith [hxI.2, (show (930971210272723891387581413297705405064583267155801501 : ℝ) / 1557357092973892476219498063917143501210501120000000000 ≤ 1 by norm_num)]⟩
  exact ⟨⟨by rw [hrc.1]; exact le_trans (by norm_num [diagS0_a, Lean17Q.qAdd, Lean17Q.qSub, Lean17Q.qMul]) hpx.1, by rw [hrc.1]; exact le_trans hpx.2 (by norm_num [diagS0_a, Lean17Q.qAdd, Lean17Q.qSub, Lean17Q.qMul])⟩,
         ⟨by rw [hrc.2]; exact le_trans (by norm_num [diagS0_a, Lean17Q.qAdd, Lean17Q.qSub, Lean17Q.qMul]) hpy.1, by rw [hrc.2]; exact le_trans hpy.2 (by norm_num [diagS0_a, Lean17Q.qAdd, Lean17Q.qSub, Lean17Q.qMul])⟩⟩

private theorem diagS0_b_mem (S : StripData) {g : ℝ}
    (hg : g ∈ Icc (-6828949 / 20000000 : ℝ) (-4268093 / 12500000))
    (he : qEval xLo_R ((g - aR) / hR) ≤ S.x g ∧ S.x g ≤ qEval xHi_R ((g - aR) / hR) ∧
          qEval rLo_R ((g - aR) / hR) ≤ S.r g ∧ S.r g ≤ qEval rHi_R ((g - aR) / hR) ∧
          qEval oxLo_R ((g - aR) / hR) ≤ S.O g 0 ∧ S.O g 0 ≤ qEval oxHi_R ((g - aR) / hR) ∧
          qEval oyLo_R ((g - aR) / hR) ≤ S.O g 1 ∧ S.O g 1 ≤ qEval oyHi_R ((g - aR) / hR)) :
    diagS0_b.Mem (S.rail (-1) g) := by
  have hgl : aR ≤ (-6828949 / 20000000 : ℝ) := by unfold aR; norm_num
  have hgh : (-4268093 / 12500000 : ℝ) ≤ bR := by unfold bR; norm_num
  have hm := seg_R_mono_iv hgl hgh hg
  have hh : 0 < hR := by unfold hR bR aR; norm_num
  have hs01 : (g - aR) / hR ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith [hg.1]) hh.le, (div_le_one hh).mpr (by unfold hR; linarith [hg.2])⟩
  have ht := trig_bounds_R ⟨hgl.trans hg.1, hg.2.trans hgh⟩
  have hsq_lo : qEval cSQ_Lo_R ((g - aR) / hR) ≤ Real.sqrt (1 - S.x g ^ 2) := by
    have hc := cert_R_cLo_sq hs01; rw [qEval_sub (dp_sub (dp_int 1) (dp_mul dp_xHi_R dp_xHi_R)) (dp_mul dp_cSQ_Lo_R dp_cSQ_Lo_R), qEval_sub (dp_int 1) (dp_mul dp_xHi_R dp_xHi_R), qEval_int, qEval_mul, qEval_mul] at hc; push_cast at hc
    have hxpos : 0 < S.x g := by have := cert_R_xLo_gt hs01; rw [qEval_sub dp_xLo_R (dp_rat _ _ (by norm_num)), qEval_rat] at this; push_cast at this; linarith [he.1]
    exact Real.le_sqrt_of_sq_le (by nlinarith [he.2.1, hxpos, hc])
  have hsq_hi : Real.sqrt (1 - S.x g ^ 2) ≤ qEval cSQ_Hi_R ((g - aR) / hR) := by
    have hc := cert_R_cHi_sq hs01; rw [qEval_sub (dp_mul dp_cSQ_Hi_R dp_cSQ_Hi_R) (dp_sub (dp_int 1) (dp_mul dp_xLo_R dp_xLo_R)), qEval_sub (dp_int 1) (dp_mul dp_xLo_R dp_xLo_R), qEval_int, qEval_mul, qEval_mul] at hc; push_cast at hc
    have hx_lo_p : 0 < qEval xLo_R ((g - aR) / hR) := by have := cert_R_xLo_gt hs01; rw [qEval_sub dp_xLo_R (dp_rat _ _ (by norm_num)), qEval_rat] at this; push_cast at this; linarith
    have hc_hi_p : 0 ≤ qEval cSQ_Hi_R ((g - aR) / hR) := by
      have hcg : qEval cSQ_Hi_R ((g - aR) / hR) - qEval cSQ_Lo_R ((g - aR) / hR) = 2 * (2 * qEval dx_R ((g - aR) / hR) + 4e-7) := by unfold qEval cSQ_Hi_R cSQ_Lo_R dx_R; simp only [polyEval]; norm_num; ring
      linarith [cert_R_cLo_pos_sq hs01, cert_R_dx_pos hs01, hcg]
    exact Real.sqrt_le_iff.mpr ⟨hc_hi_p, by nlinarith [he.1, hx_lo_p, hc]⟩
  have hxI : ({ lo := (355136158900006784953079662237963202148527192649983533 : ℚ) / 594084584416920652854727960173470879062843750000000000, hi := (930971210272723891387581413297705405064583267155801501 : ℚ) / 1557357092973892476219498063917143501210501120000000000 } : QInterval).Mem (S.x g) := ⟨by linarith [he.1, hm.1, (show (355136158900006784953079662237963202148527192649983533 / 594084584416920652854727960173470879062843750000000000 : ℝ) = qEval xLo_R (((-4268093 / 12500000) - aR) / hR) by unfold qEval xLo_R hR aR bR; simp only [polyEval]; norm_num)], by linarith [he.2.1, hm.2.1, (show (930971210272723891387581413297705405064583267155801501 / 1557357092973892476219498063917143501210501120000000000 : ℝ) = qEval xHi_R (((-6828949 / 20000000) - aR) / hR) by unfold qEval xHi_R hR aR bR; simp only [polyEval]; norm_num)]⟩
  have hrI : ({ lo := (747161152251057928531100397996299009373549049907 : ℚ) / 1046419139375726625558104031968433781250000000000, hi := (62676948655420142145266714204194724688945883471569 : ℚ) / 87779999639203353769697159474026593648640000000000 } : QInterval).Mem (S.r g) := ⟨by linarith [he.2.2.1, hm.2.2.1, (show (747161152251057928531100397996299009373549049907 / 1046419139375726625558104031968433781250000000000 : ℝ) = qEval rLo_R (((-4268093 / 12500000) - aR) / hR) by unfold qEval rLo_R hR aR bR; simp only [polyEval]; norm_num)], by linarith [he.2.2.2.1, hm.2.2.2.1, (show (62676948655420142145266714204194724688945883471569 / 87779999639203353769697159474026593648640000000000 : ℝ) = qEval rHi_R (((-6828949 / 20000000) - aR) / hR) by unfold qEval rHi_R hR aR bR; simp only [polyEval]; norm_num)]⟩
  have hcI : ({ lo := (31960524586968090802556285208663274732518958258995654917 : ℚ) / 39868341580131647391219150436278873630988828672000000000, hi := (297657342139565523658706395630035257558783852382532163 : ℚ) / 371302865260575408034204975108419299414277343750000000 } : QInterval).Mem (Real.sqrt (1 - S.x g ^ 2)) := ⟨by linarith [hsq_lo, hm.2.2.2.2.1, (show (31960524586968090802556285208663274732518958258995654917 / 39868341580131647391219150436278873630988828672000000000 : ℝ) = qEval cSQ_Lo_R (((-6828949 / 20000000) - aR) / hR) by unfold qEval cSQ_Lo_R hR aR bR; simp only [polyEval]; norm_num)], by linarith [hsq_hi, hm.2.2.2.2.2.1, (show (297657342139565523658706395630035257558783852382532163 / 371302865260575408034204975108419299414277343750000000 : ℝ) = qEval cSQ_Hi_R (((-4268093 / 12500000) - aR) / hR) by unfold qEval cSQ_Hi_R hR aR bR; simp only [polyEval]; norm_num)]⟩
  have hoxI : ({ lo := (34627848506679819050928667848667668851396905298958109688875837451 : ℚ) / 95684019792315953738925961047069296714373188812800000000000000000, hi := (53751625533454181059273660428396103710610259490279640873856107 : ℚ) / 148521146104230163213681990043367719765710937500000000000000000 } : QInterval).Mem (S.O g 0) := ⟨by linarith [he.2.2.2.2.1, hm.2.2.2.2.2.2.1, (show (34627848506679819050928667848667668851396905298958109688875837451 / 95684019792315953738925961047069296714373188812800000000000000000 : ℝ) = qEval oxLo_R (((-6828949 / 20000000) - aR) / hR) by unfold qEval oxLo_R hR aR bR; simp only [polyEval]; norm_num)], by linarith [he.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1, (show (53751625533454181059273660428396103710610259490279640873856107 / 148521146104230163213681990043367719765710937500000000000000000 : ℝ) = qEval oxHi_R (((-4268093 / 12500000) - aR) / hR) by unfold qEval oxHi_R hR aR bR; simp only [polyEval]; norm_num)]⟩
  have hoyI : ({ lo := (-288625772373000590321982219135980940906526911296720303476572633 : ℚ) / 1039648022729611142495773930303574038359976562500000000000000000, hi := (-61979953290954856669065824360310966588295780814317325652231373821 : ℚ) / 223262712848737225390827242443161692333537440563200000000000000000 } : QInterval).Mem (S.O g 1) := ⟨by linarith [he.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.1, (show (-288625772373000590321982219135980940906526911296720303476572633 / 1039648022729611142495773930303574038359976562500000000000000000 : ℝ) = qEval oyLo_R (((-4268093 / 12500000) - aR) / hR) by unfold qEval oyLo_R hR aR bR; simp only [polyEval]; norm_num)], by linarith [he.2.2.2.2.2.2.2, hm.2.2.2.2.2.2.2.2.2.1, (show (-61979953290954856669065824360310966588295780814317325652231373821 / 223262712848737225390827242443161692333537440563200000000000000000 : ℝ) = qEval oyHi_R (((-6828949 / 20000000) - aR) / hR) by unfold qEval oyHi_R hR aR bR; simp only [polyEval]; norm_num)]⟩
  have hcgI : ({ lo := (28946564260390447684445808623587860141475618182038836569827 : ℚ) / 30720000000000000000000000000000000000000000000000000000000, hi := (110422379972628691116605773598654624487292752413631668966563 : ℚ) / 117187500000000000000000000000000000000000000000000000000000 } : QInterval).Mem (Real.cos g) := ⟨by linarith [ht.1, hm.2.2.2.2.2.2.2.2.2.2.1, (show (28946564260390447684445808623587860141475618182038836569827 / 30720000000000000000000000000000000000000000000000000000000 : ℝ) = qEval cLo_R (((-6828949 / 20000000) - aR) / hR) by unfold qEval cLo_R hR aR bR; simp only [polyEval]; norm_num)], by linarith [ht.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.1, (show (110422379972628691116605773598654624487292752413631668966563 / 117187500000000000000000000000000000000000000000000000000000 : ℝ) = qEval cHi_R (((-4268093 / 12500000) - aR) / hR) by unfold qEval cHi_R hR aR bR; simp only [polyEval]; norm_num)]⟩
  have hsgI : ({ lo := (-30859898826989109899636396938482134538124635925537646808019 : ℚ) / 92160000000000000000000000000000000000000000000000000000000, hi := (-117721168219483109757171643102448671382195075675585259057811 : ℚ) / 351562500000000000000000000000000000000000000000000000000000 } : QInterval).Mem (Real.sin g) := ⟨by linarith [ht.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.1, (show (-30859898826989109899636396938482134538124635925537646808019 / 92160000000000000000000000000000000000000000000000000000000 : ℝ) = qEval sLo_R (((-6828949 / 20000000) - aR) / hR) by unfold qEval sLo_R hR aR bR; simp only [polyEval]; norm_num)], by linarith [ht.2.2.2, hm.2.2.2.2.2.2.2.2.2.2.2.2.2, (show (-117721168219483109757171643102448671382195075675585259057811 / 351562500000000000000000000000000000000000000000000000000000 : ℝ) = qEval sHi_R (((-4268093 / 12500000) - aR) / hR) by unfold qEval sHi_R hR aR bR; simp only [polyEval]; norm_num)]⟩
  have hpx := mem_qAdd hoxI (mem_qMul hrI (mem_qAdd (mem_qMul hcgI hcI) (mem_qMul hsgI hxI)))
  have hpy := mem_qAdd hoyI (mem_qMul hrI (mem_qSub (mem_qMul hsgI hcI) (mem_qMul hcgI hxI)))
  have hrc := rail_coord_bot S g ⟨by linarith [hxI.1, (show (-1 : ℝ) ≤ (355136158900006784953079662237963202148527192649983533 : ℝ) / 594084584416920652854727960173470879062843750000000000 by norm_num)], by linarith [hxI.2, (show (930971210272723891387581413297705405064583267155801501 : ℝ) / 1557357092973892476219498063917143501210501120000000000 ≤ 1 by norm_num)]⟩
  exact ⟨⟨by rw [hrc.1]; exact le_trans (by norm_num [diagS0_b, Lean17Q.qAdd, Lean17Q.qSub, Lean17Q.qMul]) hpx.1, by rw [hrc.1]; exact le_trans hpx.2 (by norm_num [diagS0_b, Lean17Q.qAdd, Lean17Q.qSub, Lean17Q.qMul])⟩,
         ⟨by rw [hrc.2]; exact le_trans (by norm_num [diagS0_b, Lean17Q.qAdd, Lean17Q.qSub, Lean17Q.qMul]) hpy.1, by rw [hrc.2]; exact le_trans hpy.2 (by norm_num [diagS0_b, Lean17Q.qAdd, Lean17Q.qSub, Lean17Q.qMul])⟩⟩

/-! ## 8. 端到端单证书闭合主定理（对接 `BarrierCert` 与 `DT.Lean17Q` / `DT.Lean16H`） -/

/-- **主定理 1（#348 `diagS0` 四枚有理包围盒内核无条件闭合）**：
    消除 `Lean17Q.md` 所列全部 4 个外部 Arb 盒成员前提 `diagS0_{p,q,a,b}.Mem`。 -/
theorem diagS0_boxes_mem_of_stripData {U X x₀ G H : ℝ} (S : StripData)
    (hU : U ∈ Icc ((15934986018 : ℝ) / 10 ^ 10) ((15934986019 : ℝ) / 10 ^ 10))
    (hX : X ∈ Ioo (0 : ℝ) 1) (hcosX : Real.cos X = X)
    (hx₀ : x₀ ∈ Ioo (0.875 : ℝ) 0.879)
    (hx₀_eq : odeK0 U (-X) x₀ = U * Real.sin X - 1)
    (hG : G ∈ Icc ((-28390763 : ℝ) / 10 ^ 8) ((-28390762 : ℝ) / 10 ^ 8))
    (hH : H ∈ Icc ((-39898727 : ℝ) / 10 ^ 8) ((-39898726 : ℝ) / 10 ^ 8))
    (hlo : S.lo ≤ -X) (hhi : bR ≤ S.hi)
    (hx_init_eq : S.x (-X) = x₀)
    (hxp_ode : ∀ g ∈ Icc S.lo S.hi, S.x' g = odeR U g (S.x g))
    (htop_init : S.rail 1 (-X) = centralC X)
    (hbot_init : S.rail (-1) (-X) = centralZ) :
    diagS0_p.Mem (S.rail (-1) H) ∧
    diagS0_q.Mem (S.rail 1 G) ∧
    diagS0_a.Mem (S.rail 1 ((H + G) / 2)) ∧
    diagS0_b.Mem (S.rail (-1) ((H + G) / 2)) := by
  have hE := tight_strip_enclosure_R S hU hX hcosX hx₀ hx₀_eq hG hlo hhi hx_init_eq hxp_ode htop_init hbot_init
  have hmid : (H + G) / 2 ∈ Icc ((-68289490 : ℝ) / 200000000) ((-68289488 : ℝ) / 200000000) := ⟨by linarith [hH.1, hG.1], by linarith [hH.2, hG.2]⟩
  exact ⟨diagS0_p_mem S ⟨by linarith [hH.1], by linarith [hH.2]⟩ (hE H ⟨by unfold aR; linarith [hH.1], by linarith [hH.2, hG.1]⟩),
         diagS0_q_mem S ⟨by linarith [hG.1], by linarith [hG.2]⟩ (hE G ⟨by unfold aR; linarith [hG.1], le_rfl⟩),
         diagS0_a_mem S ⟨by linarith [hmid.1], by linarith [hmid.2]⟩ (hE ((H + G) / 2) ⟨by unfold aR; linarith [hmid.1], by linarith [hmid.2, hG.1]⟩),
         diagS0_b_mem S ⟨by linarith [hmid.1], by linarith [hmid.2]⟩ (hE ((H + G) / 2) ⟨by unfold aR; linarith [hmid.1], by linarith [hmid.2, hG.1]⟩)⟩

/-- **主定理 2（直接串联 `BarrierCert.global_central_stripData_wide` 与 `DT.Lean17Q.diagS0_to_L2_four_rightPool`）**：
    从 `(U, X, x₀, G, H)` 出发，在 Lean 4 内核无条件产出真实全局 `S : StripData`、
    紧定量 `x` 包络（宽 `≤ 2.3e-6`，较 `BarrierCert` 的 `0.28` 收紧 > 120,000×）、
    四枚 `diagS0` 盒成员条件，并直接导出 `Four (rightPool D) (D.g.f^[2] (S.rail (-1) H)) (D.g.f^[2] (S.rail 1 G))`！ -/
theorem exists_global_stripData_diagS0_four_closed (D : RealConfigJointData) {U X x₀ G H : ℝ}
    (hU : U ∈ Icc ((15934986018 : ℝ) / 10 ^ 10) ((15934986019 : ℝ) / 10 ^ 10))
    (hX : X ∈ Ioo (0 : ℝ) 1) (hcosX : Real.cos X = X)
    (hx₀ : x₀ ∈ Ioo (0.875 : ℝ) 0.879)
    (hx₀_eq : odeK0 U (-X) x₀ = U * Real.sin X - 1)
    (hG : G ∈ Icc ((-28390763 : ℝ) / 10 ^ 8) ((-28390762 : ℝ) / 10 ^ 8))
    (hH : H ∈ Icc ((-39898727 : ℝ) / 10 ^ 8) ((-39898726 : ℝ) / 10 ^ 8))
    (ha_pool : ∀ S : StripData, S.lo = -X - 0.001 → S.hi = G + 0.001 → S.x (-X) = x₀ →
      (∀ g ∈ Icc S.lo S.hi, S.x' g = odeR U g (S.x g)) →
      D.g.f^[2] (S.rail 1 ((H + G) / 2)) ∈ rightPool D ∧ D.g.f^[2] (S.rail (-1) ((H + G) / 2)) ∈ rightPool D) :
    ∃ S : StripData,
      S.lo = -X - 0.001 ∧ S.hi = G + 0.001 ∧ S.x (-X) = x₀ ∧
      (∀ g ∈ Icc aR G, qEval xLo_R ((g - aR) / hR) ≤ S.x g ∧ S.x g ≤ qEval xHi_R ((g - aR) / hR)) ∧
      diagS0_p.Mem (S.rail (-1) H) ∧ diagS0_q.Mem (S.rail 1 G) ∧
      diagS0_a.Mem (S.rail 1 ((H + G) / 2)) ∧ diagS0_b.Mem (S.rail (-1) ((H + G) / 2)) ∧
      Four (rightPool D) (D.g.f^[2] (S.rail (-1) H)) (D.g.f^[2] (S.rail 1 G)) := by
  have hXb := dottie_X_sharp8 hX hcosX
  have hx₀b := x0_sharp8 hU hX hcosX hx₀ hx₀_eq
  obtain ⟨S, hlo, hhi, hx0S, hode, _, htop, hbot⟩ := global_central_stripData_wide (U := U) (X := X) (x₀ := x₀) (G := G)
    ⟨by linarith [hU.1], by linarith [hU.2]⟩ hX hcosX
    ⟨by linarith [hx₀b.1], by linarith [hx₀b.2]⟩
    (by linarith [hXb.1, hG.1]) (by linarith [hG.2])
  have hlo' : S.lo ≤ -X := by rw [hlo]; linarith
  have hhi' : bR ≤ S.hi := by rw [hhi]; unfold bR; linarith [hG.1]
  have hE := tight_strip_enclosure_R S hU hX hcosX hx₀ hx₀_eq hG hlo' hhi' hx0S hode htop hbot
  have hB := diagS0_boxes_mem_of_stripData S hU hX hcosX hx₀ hx₀_eq hG hH hlo' hhi' hx0S hode htop hbot
  obtain ⟨ha, hb⟩ := ha_pool S hlo hhi hx0S hode
  exact ⟨S, hlo, hhi, hx0S, fun g hg => ⟨(hE g hg).1, (hE g hg).2.1⟩, hB.1, hB.2.1, hB.2.2.1, hB.2.2.2,
    diagS0_to_L2_four_rightPool D hB.1 hB.2.1 hB.2.2.1 hB.2.2.2 ha hb⟩

/-- **主定理 3（直接对接 `DT.Lean17Q.cellOK_pair348_1d_edge_of_diagS0_boxes` / `DT.Lean16H`）**。 -/
theorem cellOK_pair348_1d_edge_closed (D : RealConfigJointData)
    {U X x₀ G H : ℝ} {h : P → ℝ} {S_copy S : StripData} {γ₁ : ℝ → P} {u_lo u_hi : ℝ}
    (hU : U ∈ Icc ((15934986018 : ℝ) / 10 ^ 10) ((15934986019 : ℝ) / 10 ^ 10))
    (hX : X ∈ Ioo (0 : ℝ) 1) (hcosX : Real.cos X = X)
    (hx₀ : x₀ ∈ Ioo (0.875 : ℝ) 0.879)
    (hx₀_eq : odeK0 U (-X) x₀ = U * Real.sin X - 1)
    (hG : G ∈ Icc ((-28390763 : ℝ) / 10 ^ 8) ((-28390762 : ℝ) / 10 ^ 8))
    (hH : H ∈ Icc ((-39898727 : ℝ) / 10 ^ 8) ((-39898726 : ℝ) / 10 ^ 8))
    (hlo : S_copy.lo ≤ -X) (hhi : bR ≤ S_copy.hi)
    (hx_init_eq : S_copy.x (-X) = x₀)
    (hxp_ode : ∀ g ∈ Icc S_copy.lo S_copy.hi, S_copy.x' g = odeR U g (S_copy.x g))
    (htop_init : S_copy.rail 1 (-X) = centralC X)
    (hbot_init : S_copy.rail (-1) (-X) = centralZ)
    (hcoinc : γ₁ u_hi = S.rail (-1) S.lo)
    (hp_eq : S.rail (-1) S.lo = D.g.f^[2] (S_copy.rail (-1) H))
    (hq_eq : S.rail 1 S.hi = D.g.f^[2] (S_copy.rail 1 G))
    (htop_mem : ∀ v ∈ Icc S.lo S.hi, S.rail 1 v ∈ rightPool D)
    (hbot_mem : ∀ v ∈ Ioo S.lo S.hi, S.rail (-1) v ∈ rightPool D)
    (hdiff_neg : ∀ v ∈ Ioo S.lo S.hi, ⟪S.normal 1 v, S.rail (-1) S.lo - S.rail 1 v⟫ < 0)
    (hgate : |h (S.rail 1 S.lo) - h (S.rail (-1) S.lo)| ≤ dist (S.rail (-1) S.lo) (S.rail 1 S.lo))
    (ha_pool : D.g.f^[2] (S_copy.rail 1 ((H + G) / 2)) ∈ rightPool D)
    (hb_pool : D.g.f^[2] (S_copy.rail (-1) ((H + G) / 2)) ∈ rightPool D)
    (h2d_open : ∀ u ∈ Ico u_lo u_hi, ∀ v ∈ Icc S.lo S.hi,
      Passed (rightPool D) (rightTag D) h (γ₁ u) (S.rail 1 v)) :
    CellOK (rightPool D) (rightTag D) h (γ₁ '' Icc u_lo u_hi) (S.rail 1 '' Icc S.lo S.hi) := by
  obtain ⟨hp, hq, ha, hb⟩ := diagS0_boxes_mem_of_stripData S_copy hU hX hcosX hx₀ hx₀_eq hG hH hlo hhi hx_init_eq hxp_ode htop_init hbot_init
  exact cellOK_pair348_1d_edge_of_diagS0_boxes D hcoinc hp_eq hq_eq htop_mem hbot_mem hdiff_neg hgate hp hq ha hb ha_pool hb_pool h2d_open

/-! ## 9. `#print axioms` 全量审计 -/

#print axioms cos_bounds_12
#print axioms sin_bounds_11_nn
#print axioms sin_bounds_11_np
#print axioms cosLo6_err
#print axioms sinHi5_err
#print axioms trig_midpoint_err
#print axioms dottie_X_sharp8
#print axioms sin_X_sharp
#print axioms x0_sharp8
#print axioms central_init_from_rails
#print axioms le_of_strict_super
#print axioms ge_of_strict_sub
#print axioms integral_encl_seg
#print axioms one_add_odeR_div_x
#print axioms r0_mvt_bound
#print axioms hasDerivAt_qComp
#print axioms qEval_pos_of_scaled_cert
#print axioms tight_strip_enclosure_R
#print axioms diagS0_boxes_mem_of_stripData
#print axioms exists_global_stripData_diagS0_four_closed
#print axioms cellOK_pair348_1d_edge_closed

end
end Lean18N
end DT
