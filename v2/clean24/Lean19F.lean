import PathBase

/-!
# Lean19F：钝角入门与中央小窗（论文 §6）的独立形式化核查

本文件对照《精确上界证明.md》§6（式 (12) 及之后）与 `seam.py` 的 `central_small`，
仅依赖 `PathBase`（含 `Lean17J`、`WideGate`、`ExactUpper`），在命名空间 `DT.Path19` 下
完成钝角换号比较（含 `b = π / 2` 的严格边界处理）的完整 Lean 4 证明：

1. **接触几何与参数变换**：
   - `windowD`, `windowR`, `windowP`, `inCentralWindow`（精确对应式 (12)）；
   - 从 `Touching` + `b ≤ π / 2 + X` + `cos X = X` 严格推出 `0 < α ≤ π / 2 - X < π / 2`；
   - `a = π - b`, `t = 0.16 * d`, `q = g + sin b - t` 下的精确恒等式：
     `a = A + d`, `g - q = t - sin a`, `h + q = -t - sin α`, `Z_inv a g (-y) = Z_inv α h v`；
   - 式 (7) 的 `lambda` 等价表达，以及由 (7) + (12) 直接推出 `-y` 和 `v` 的显式下界；
   - `windowR` 的对称恒等式 `windowR b α h = 1 - windowR b α g`。
2. **严格处理直角端点 `b = π / 2`**：
   - `right_angle_not_in_window`：由 `dottie_X_bounds` 严格证出 `b = π / 2` 必在中央小窗 (12) 之外；
   - `K_pw_eq_B_at_pi_div_two`：由 `Seam` 与 `DT.Turn.outside` 证出对任意 `g : ℝ`, `y ∈ [-1, 1]`，
     `K_pw U K0 (π / 2) g y = B_prof U (π / 2) g y`；
   - `F_K_pw_reflect_full`：基于 `DT.Turn.reflect_full` 覆盖整个闭区间 `0 ≤ a ≤ π`（含 `a = π / 2`）。
3. **分段势函数 `K_pw` 的单侧界**：
   - `K_pw_le_B_acute` / `F_K_pw_le_F_B_acute`（覆盖 `0 ≤ u ≤ π / 2`，含端点 `π / 2`）；
   - `K_pw_le_Dq_of_enabled` / `F_K_pw_le_F_Dq_of_enabled`（使用 `Cts` 与 `Dmin_le_Dq`，含端点 `π / 2`）；
   - `F_K_pw_ge_F_B_obtuse` 与 `F_K_pw_ge_neg_pi_sub_F_Dq`（使用 `DT.Turn.reflect_full` 与 `Seam`，含 `b = π / 2`）。
4. **纯 Lean 证明两项正部归零条件**：
   - `central_z_in_ge_kink` 与 `central_z_out_ge_kink`：仅由 `Touching`、`b ≤ π / 2 + X`、
     `d ≤ 0.037`、`cos X = X`、`dottie_X_bounds` 与 `Lean17J` 的三角函数界，
     直接证出 `-0.763 ≤ t - sin a` 与 `-0.763 ≤ -t - sin α`，无需作为数值假设。
5. **主定理（零 `F_Dq` / `F_K` / `Dmin` / `K_pw` 结论假设）**：
   - `CentralChecked`：按论文 §6 式 (12) 之后逐项显式列出已检数字条件；
   - `Property3`：精确对应论文 §3 性质三式 (2)；
   - `obtuse_central_window_FK`：由 `Touching`、`π / 2 ≤ b ≤ π / 2 + X`、`Seam`、`Cts`、
     `Property3`、`CentralChecked` 经 `DT.Turn.reflect_full` 与 `DelaunayLean.ExactUpper.obtuse_central_window`
     导出最终 `F_K U (K_pw U K0) α h v ≤ F_K U (K_pw U K0) b g y`；
   - `obtuse_central_window_FK_reduced`：进一步消去 `z_in_ge_kink`、`z_out_ge_kink` 两个假设；
   - `obtuse_outside_window_FK`、`obtuse_right_angle_FK`、`obtuse_switch_FK`：覆盖完整钝角区间
     `π / 2 ≤ b ≤ π / 2 + X`（含窗外与直角端点 `b = π / 2`）。

零 `sorry`、零 `admit`、零 `native_decide`、零自定义公理。
-/

open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper

namespace DT.Path19
noncomputable section

/-! ## 1. 中央小窗参数、性质三与论文 (12) 之后的逐项已检数字条件 -/

/-- 式 (12) 参数 `d = π / 2 + X - b`。 -/
def windowD (X b : ℝ) : ℝ := π / 2 + X - b

/-- 式 (12) 参数 `r = 1 / 2 + (g + Δ / 2) / (π - Δ)`，其中 `Δ = b - α`。 -/
def windowR (b α g : ℝ) : ℝ := 1 / 2 + (g + (b - α) / 2) / (π - (b - α))

/-- 式 (12) 参数 `p = λ / (2 min(w C, x H))`，其中 `λ = sin b * cos g * (1 - y)`。 -/
def windowP (b α g h y : ℝ) : ℝ :=
  (sin b * cos g * (1 - y)) / (2 * min (sin b * cos g) (sin α * cos h))

/-- 式 (12) 的钝角中央小窗条件。 -/
def inCentralWindow (X b α g h y : ℝ) : Prop :=
  windowD X b ≤ 37 / 1000 ∧
  |windowR b α g - 1 / 2| ≤ 125 / 10000 ∧
  745 / 1000 ≤ windowP b α g h y

/-- 论文 §3 性质三式 (2)：对 `A ≤ a ≤ A + 0.037` 且 `α + sin α = π - a - sin a`，
    `t = 0.16 (a - A)` 时有 `π + F_0(a, t - sin a) + F_0(α, -t - sin α) ≤ 0`。 -/
def Property3 (U X : ℝ) (K0 : ℝ → ℝ) : Prop :=
  let A := π / 2 - X
  ∀ a α : ℝ, A ≤ a → a ≤ A + 37 / 1000 →
    0 < α → α < π →
    α + sin α = π - a - sin a →
    let t := (16 / 100 : ℝ) * (a - A)
    π + F_0 U K0 a (t - sin a) + F_0 U K0 α (-t - sin α) ≤ 0

/-- 论文 §6 式 (12) 之后（对应 `seam.py` 的 `central_small`）逐项列出的已检数字条件。
    仅包含启用、参数范围与陡度不等式，不含任何 `F_Dq`、`F_K`、`Dmin` 或 `K_pw` 结论。 -/
structure CentralChecked (U X b α g h y v : ℝ) : Prop where
  in_enabled : enableRegion (π - b) g (-y)
  out_enabled : enableRegion α h v
  q_bound : |g + sin b - (16 / 100 : ℝ) * (π / 2 + X - b)| ≤ qMax
  z_in_ge_kink : kinkZ ≤ (16 / 100 : ℝ) * (π / 2 + X - b) - sin (π - b)
  z_out_ge_kink : kinkZ ≤ -sin α - (16 / 100 : ℝ) * (π / 2 + X - b)
  g_steep : 1 < -(U * sin g)
  h_steep : 1 < -(U * sin h)

/-- 去掉两项正部归零条件后的精简假设集（两项可由 `Touching` + `X` 界纯 Lean 推出）。 -/
structure CentralCheckedReduced (U X b α g h y v : ℝ) : Prop where
  in_enabled : enableRegion (π - b) g (-y)
  out_enabled : enableRegion α h v
  q_bound : |g + sin b - (16 / 100 : ℝ) * (π / 2 + X - b)| ≤ qMax
  g_steep : 1 < -(U * sin g)
  h_steep : 1 < -(U * sin h)

/-! ## 2. 接触几何、严格递增性与反射 `Z_inv` 等式 -/

/-- `u ↦ u + sin u` 在 `[0, π]` 上严格递增。 -/
theorem add_sin_strictMonoOn : StrictMonoOn (fun u : ℝ => u + sin u) (Icc 0 π) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 π)
  · exact (continuous_id.add continuous_sin).continuousOn
  · intro u hu
    rw [interior_Icc] at hu
    have hd : HasDerivAt (fun x : ℝ => x + sin x) (1 + cos u) u :=
      (hasDerivAt_id u).add (hasDerivAt_sin u)
    rw [hd.deriv]
    have hlt : cos u > -1 := by
      have h1 : cos u > cos π :=
        strictAntiOn_cos ⟨hu.1.le, hu.2.le⟩ ⟨pi_pos.le, le_rfl⟩ hu.2
      rw [cos_pi] at h1
      exact h1
    linarith

/-- 由 `Touching`、`b ≤ π / 2 + X` 与 Dottie 方程 `cos X = X`，严格推出
    `α ≤ π / 2 - X < π / 2`（从而出门半角必为严格急角）。 -/
theorem alpha_le_A_of_touching {X b α g h y v : ℝ}
    (ht : Touching b α g h y v)
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hb_hi : b ≤ π / 2 + X) :
    α ≤ π / 2 - X := by
  have hpi : 3 < π := Real.pi_gt_three
  have hA_mem : π / 2 - X ∈ Icc (0 : ℝ) π := ⟨by linarith, by linarith⟩
  have hα_mem : α ∈ Icc (0 : ℝ) π := ⟨ht.right.1.le, ht.right.2.1.le⟩
  have hpsi_mono : MonotoneOn (fun u : ℝ => u - sin u) (Icc 0 π) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 π)
    · exact (continuous_id.sub continuous_sin).continuousOn
    · exact (differentiable_id.sub differentiable_sin).differentiableOn
    · intro u _
      have hd : HasDerivAt (fun x : ℝ => x - sin x) (1 - cos u) u :=
        (hasDerivAt_id u).sub (hasDerivAt_sin u)
      rw [hd.deriv]
      linarith [cos_le_one u]
  have hb_mem : b ∈ Icc (0 : ℝ) π := ⟨ht.left.1.le, ht.left.2.1.le⟩
  have hup_mem : π / 2 + X ∈ Icc (0 : ℝ) π := ⟨by linarith, by linarith⟩
  have hle_psi : b - sin b ≤ (π / 2 + X) - sin (π / 2 + X) :=
    hpsi_mono hb_mem hup_mem hb_hi
  have hsin_up : sin (π / 2 + X) = cos X := by
    rw [show π / 2 + X = X + π / 2 by ring, sin_add_pi_div_two]
  have hsin_A : sin (π / 2 - X) = cos X := by
    rw [sin_pi_div_two_sub]
  have hle_phi : α + sin α ≤ (π / 2 - X) + sin (π / 2 - X) := by
    rw [ht.root, hsin_A]
    rw [hsin_up] at hle_psi
    linarith
  by_contra hgt
  push Not at hgt
  have := add_sin_strictMonoOn hA_mem hα_mem hgt
  linarith

theorem alpha_le_pi_div_two_of_touching {X b α g h y v : ℝ}
    (ht : Touching b α g h y v)
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hb_hi : b ≤ π / 2 + X) :
    α ≤ π / 2 := by
  have := alpha_le_A_of_touching ht hX0 hX1 hdot hb_hi
  linarith

/-- 中央小窗的精确代数恒等式：`a = A + d`, `g - q = t - sin a`, `h + q = -t - sin α`。 -/
theorem central_shift_identities {X b α g h y v : ℝ}
    (ht : Touching b α g h y v) :
    let d := windowD X b
    let a := π - b
    let t := (16 / 100 : ℝ) * d
    let q := g + sin b - t
    a = (π / 2 - X) + d ∧
    g - q = t - sin a ∧
    h + q = -t - sin α := by
  dsimp only [windowD]
  refine ⟨by ring, ?_, ?_⟩
  · rw [sin_pi_sub]; ring
  · have hh := ht.angle
    have hr := ht.root
    linarith

/-- 反射后入门与出门的 `Z_inv` 严格相等：`Z_inv (π - b) g (-y) = Z_inv α h v`。 -/
theorem Z_inv_reflect_eq_of_touching {b α g h y v : ℝ}
    (ht : Touching b α g h y v) :
    Z_inv (π - b) g (-y) = Z_inv α h v := by
  unfold Z_inv
  rw [cos_pi_sub, sin_pi_sub]
  have hinv := ht.inv
  unfold Z_inv at hinv
  linarith

/-- 由 `Touching.inv` 与 `Touching.angle` 导出式 (7)：`w C (1 - y) = x H (1 + v)`。 -/
theorem lambda_eq_of_touching {b α g h y v : ℝ}
    (ht : Touching b α g h y v) :
    sin b * cos g * (1 - y) = sin α * cos h * (1 + v) := by
  have heq : h - α = -(g + b) := by linarith [ht.angle]
  have hsin : sin (h - α) = -sin (g + b) := by rw [heq, sin_neg]
  rw [sin_sub, sin_add] at hsin
  have hinv := ht.inv
  unfold Z_inv at hinv
  linarith

/-- 式 (7) 的严格正性：在 `Admissible` 下共享上端高度 `λ > 0`。 -/
theorem lambda_pos_of_touching {b α g h y v : ℝ}
    (ht : Touching b α g h y v) :
    0 < sin b * cos g * (1 - y) := by
  have hsb : 0 < sin b := sin_pos_of_pos_of_lt_pi ht.left.1 ht.left.2.1
  have hcg : 0 < cos g := cos_pos_of_mem_Ioo ⟨ht.left.2.2.1, ht.left.2.2.2.1⟩
  have hy1 : 0 < 1 - y := by linarith [(abs_lt.mp ht.left.2.2.2.2).2]
  positivity

/-- 式 (12) 区间参数 `r` 的对称性：`windowR b α h = 1 - windowR b α g`。 -/
theorem windowR_symm {b α g h : ℝ} (hh : h = -g - (b - α)) :
    windowR b α h = 1 - windowR b α g := by
  unfold windowR
  have : h + (b - α) / 2 = -(g + (b - α) / 2) := by linarith
  rw [this, neg_div]
  ring

/-- 由 (7) 与 `p ≥ 0.745`（即式 (12) 的第三项）直接推出 `seam.py` 中使用的 `-y` 与 `v` 下界。 -/
theorem height_bounds_of_windowP {b α g h y v : ℝ}
    (ht : Touching b α g h y v)
    (hp : 745 / 1000 ≤ windowP b α g h y) :
    -1 + (149 / 100 : ℝ) * min 1 (sin α * cos h / (sin b * cos g)) ≤ -y ∧
    -1 + (149 / 100 : ℝ) * min 1 (sin b * cos g / (sin α * cos h)) ≤ v := by
  have hsb : 0 < sin b := sin_pos_of_pos_of_lt_pi ht.left.1 ht.left.2.1
  have hcg : 0 < cos g := cos_pos_of_mem_Ioo ⟨ht.left.2.2.1, ht.left.2.2.2.1⟩
  have hsα : 0 < sin α := sin_pos_of_pos_of_lt_pi ht.right.1 ht.right.2.1
  have hch : 0 < cos h := cos_pos_of_mem_Ioo ⟨ht.right.2.2.1, ht.right.2.2.2.1⟩
  have hwC : 0 < sin b * cos g := mul_pos hsb hcg
  have hxH : 0 < sin α * cos h := mul_pos hsα hch
  have hmpos : 0 < 2 * min (sin b * cos g) (sin α * cos h) := by
    have : 0 < min (sin b * cos g) (sin α * cos h) := lt_min hwC hxH
    linarith
  unfold windowP at hp
  rw [le_div_iff₀ hmpos] at hp
  have hlam : (149 / 100 : ℝ) * min (sin b * cos g) (sin α * cos h) ≤
      sin b * cos g * (1 - y) := by linarith
  have hlam_eq := lambda_eq_of_touching ht
  constructor
  · have hmin_eq : min (sin b * cos g) (sin α * cos h) =
        sin b * cos g * min 1 (sin α * cos h / (sin b * cos g)) := by
      rw [mul_min_of_nonneg _ _ hwC.le, mul_one, mul_div_cancel₀ _ hwC.ne']
    rw [hmin_eq] at hlam
    have h1 : (149 / 100 : ℝ) * min 1 (sin α * cos h / (sin b * cos g)) ≤ 1 - y := by
      nlinarith
    linarith
  · rw [hlam_eq] at hlam
    have hmin_eq : min (sin b * cos g) (sin α * cos h) =
        sin α * cos h * min 1 (sin b * cos g / (sin α * cos h)) := by
      rw [mul_min_of_nonneg _ _ hxH.le, mul_one, mul_div_cancel₀ _ hxH.ne', min_comm]
    rw [hmin_eq] at hlam
    have h1 : (149 / 100 : ℝ) * min 1 (sin b * cos g / (sin α * cos h)) ≤ 1 + v := by
      nlinarith
    linarith

/-! ## 3. 两项正部归零条件的纯 Lean 证明 -/

/-- 由 `d ≤ 0.037`、`cos X = X` 与 `dottie_X_bounds` 推出 `a = π - b < π / 2`（严格钝角 `b > π / 2`）。 -/
theorem obtuse_strict_of_windowD {X b : ℝ}
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hd_hi : windowD X b ≤ 37 / 1000) :
    π / 2 < b ∧ π - b < π / 2 := by
  have ⟨hXlo, _⟩ := DT.Lean17J.dottie_X_bounds hX0 hX1 hdot
  unfold windowD at hd_hi
  constructor <;> linarith

/-- 纯 Lean 证毕左移位角下界：在 `b ≤ π / 2 + X` 且 `d ≤ 0.037` 时，
    `kinkZ = -0.763 ≤ 0.16 * d - sin (π - b)`。 -/
theorem central_z_in_ge_kink {X b : ℝ}
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hb_hi : b ≤ π / 2 + X) (hd_hi : windowD X b ≤ 37 / 1000) :
    kinkZ ≤ (16 / 100 : ℝ) * windowD X b - sin (π - b) := by
  set d := windowD X b with hd_def
  have hd0 : 0 ≤ d := by unfold windowD at hd_def; linarith
  have ⟨hXlo, hXhi⟩ := DT.Lean17J.dottie_X_bounds hX0 hX1 hdot
  have harg_eq : sin (π - b) = cos (X - d) := by
    have : π - b = π / 2 - (X - d) := by unfold windowD at hd_def; linarith
    rw [this, sin_pi_div_two_sub]
  rw [harg_eq]
  -- 证明 `d ↦ 0.16 * d - cos (X - d)` 在 `[0, 0.037]` 上递减，并在 `d = 0.037` 处 > -0.763
  have hmono : AntitoneOn (fun u : ℝ => (16 / 100 : ℝ) * u - cos (X - u)) (Icc 0 (37 / 1000)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (37 / 1000))
    · exact ((continuous_const.mul continuous_id).sub
        (continuous_cos.comp (continuous_const.sub continuous_id))).continuousOn
    · exact ((differentiable_id.const_mul (16 / 100 : ℝ)).sub
        (differentiable_cos.comp (differentiable_const X |>.sub differentiable_id))).differentiableOn
    · intro u hu
      rw [interior_Icc] at hu
      have hd_sub : HasDerivAt (fun x : ℝ => X - x) (0 - 1) u :=
        (hasDerivAt_const u X).sub (hasDerivAt_id u)
      have hd_cos : HasDerivAt (fun x : ℝ => cos (X - x)) (-sin (X - u) * (0 - 1)) u :=
        (hasDerivAt_cos (X - u)).comp u hd_sub
      have hd_lin : HasDerivAt (fun x : ℝ => (16 / 100 : ℝ) * x) ((16 / 100 : ℝ) * 1) u :=
        (hasDerivAt_id u).const_mul (16 / 100 : ℝ)
      have hd : HasDerivAt (fun x : ℝ => (16 / 100 : ℝ) * x - cos (X - x))
          ((16 / 100 : ℝ) - sin (X - u)) u :=
        (hd_lin.sub hd_cos).congr_deriv (by ring)
      rw [hd.deriv]
      have hxu_lo : (7 / 10 : ℝ) ≤ X - u := by linarith [hXlo, hu.2]
      have hxu_hi : X - u ≤ π / 2 := by linarith [hXhi, hu.1, Real.pi_gt_three]
      have hsin_mono : sin (7 / 10 : ℝ) ≤ sin (X - u) :=
        sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_gt_three]) hxu_hi hxu_lo
      have hsin_lo : (16 / 100 : ℝ) ≤ sin (7 / 10 : ℝ) := by
        have h := sinHi7_le_sin_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 10)
        unfold sinHi7 at h
        linarith
      linarith
  have hval := hmono ⟨hd0, hd_hi⟩ ⟨by norm_num, le_rfl⟩ hd_hi
  have hcos_hi : cos (X - 37 / 1000) ≤ cos (702 / 1000 : ℝ) := by
    apply cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [hXhi, Real.pi_gt_three])
    linarith [hXlo]
  have hcos_num : cos (702 / 1000 : ℝ) ≤ (764 / 1000 : ℝ) := by
    have h := cos_le_cosHi8 (702 / 1000 : ℝ)
    unfold cosHi8 cosLo6 at h
    linarith
  unfold kinkZ
  linarith

/-- 纯 Lean 证毕右移位角下界：在 `Touching`、`b ≤ π / 2 + X` 且 `d ≤ 0.037` 时，
    `kinkZ = -0.763 ≤ -sin α - 0.16 * d`。 -/
theorem central_z_out_ge_kink {X b α g h y v : ℝ}
    (ht : Touching b α g h y v)
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hb_hi : b ≤ π / 2 + X) (hd_hi : windowD X b ≤ 37 / 1000) :
    kinkZ ≤ -sin α - (16 / 100 : ℝ) * windowD X b := by
  have hα_le : α ≤ π / 2 - X := alpha_le_A_of_touching ht hX0 hX1 hdot hb_hi
  have ⟨_, hXhi⟩ := DT.Lean17J.dottie_X_bounds hX0 hX1 hdot
  have hsin_α_le : sin α ≤ X := by
    have h1 : sin α ≤ sin (π / 2 - X) :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht.right.1, Real.pi_gt_three])
        (by linarith) hα_le
    rw [sin_pi_div_two_sub, hdot] at h1
    exact h1
  unfold kinkZ
  linarith

/-! ## 4. 直角端点 `b = π / 2` 的严格处理与分段势单侧界 -/

/-- `b = π / 2` 严格位于式 (12) 中央小窗之外（因 `windowD X (π / 2) = X > 0.739085 > 0.037`）。 -/
theorem right_angle_not_in_window {X α g h y : ℝ}
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X) :
    ¬ inCentralWindow X (π / 2) α g h y := by
  intro hw
  have hd : windowD X (π / 2) = X := by unfold windowD; ring
  have ⟨hXlo, _⟩ := DT.Lean17J.dottie_X_bounds hX0 hX1 hdot
  linarith [hw.1]

/-- 在直角 `a = π / 2` 处，由 `Seam` 与 `DT.Turn.outside` 得全域退化 `K_pw = B_prof`
    （不限 `g ∈ GDom`，覆盖整个 `y ∈ [-1, 1]`）。 -/
theorem K_pw_eq_B_at_pi_div_two {U g y : ℝ} {K0 : ℝ → ℝ}
    (hs : Seam U K0) (hy : y ∈ Icc (-1 : ℝ) 1) :
    K_pw U K0 (π / 2) g y = B_prof U (π / 2) g y := by
  by_cases hg : g ∈ GDom
  · by_cases hyL : yLo ≤ y
    · exact K_pw_eq_B_at_right_angle (hs g hg y ⟨hyL, hy.2⟩)
    · unfold K_pw enableRegion; simp [hyL]
  · exact DT.Turn.outside hg

/-- 全域反射恒等式 `F_K(K_pw)(π - a, g, -y) = -π - F_K(K_pw)(a, g, y)`，
    基于 `DT.Turn.reflect_full`，覆盖整个闭区间 `0 ≤ a ≤ π`（严格含 `a = π / 2`）。 -/
theorem F_K_pw_reflect_full {U a g y : ℝ} {K0 : ℝ → ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ π) (hy : y ∈ Icc (-1 : ℝ) 1) (hs : Seam U K0) :
    F_K U (K_pw U K0) (π - a) g (-y) = -π - F_K U (K_pw U K0) a g y :=
  F_K_reflect (DT.Turn.reflect_full ha0 ha1 hy hs)

/-- 急角闭区间 `0 ≤ u ≤ π / 2`（含 `u = π / 2`）上恒有 `K_pw ≤ B_prof`。 -/
theorem K_pw_le_B_acute {U u g y : ℝ} {K0 : ℝ → ℝ} (hu : u ≤ π / 2) :
    K_pw U K0 u g y ≤ B_prof U u g y := by
  unfold K_pw
  simp only [hu, ↓reduceIte]
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

/-- 急角闭区间 `0 ≤ u ≤ π / 2`（含 `u = π / 2`）上恒有 `F_K(K_pw) ≤ F_K(B_prof)`。 -/
theorem F_K_pw_le_F_B_acute {U u g y : ℝ} {K0 : ℝ → ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ π / 2) :
    F_K U (K_pw U K0) u g y ≤ F_K U (B_prof U) u g y := by
  unfold F_K
  have hs : 0 ≤ sin u := sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [Real.pi_pos])
  have hK : K_pw U K0 u g y ≤ B_prof U u g y := K_pw_le_B_acute hu1
  nlinarith

/-- 急角闭区间 `0 ≤ u ≤ π / 2`（含 `u = π / 2`）启用时，由 `Cts` 与 `Dmin_le_Dq` 得 `K_pw ≤ D_q`。 -/
theorem K_pw_le_Dq_of_enabled {U u g y q : ℝ} {K0 : ℝ → ℝ}
    (hu : u ≤ π / 2) (hen : enableRegion u g y)
    (cts : Cts K0) (hq : q ∈ QDom) :
    K_pw U K0 u g y ≤ D_q U K0 q g y := by
  unfold K_pw
  simp only [hu, hen, ↓reduceIte]
  have hg : g ∈ GDom := ⟨hen.1, hen.2.1⟩
  exact (min_le_right _ _).trans (Dmin_le_Dq (cts g hg) hq)

/-- 急角闭区间 `0 ≤ u ≤ π / 2`（含 `u = π / 2`）启用时，`F_K(K_pw) ≤ F_K(D_q)`。 -/
theorem F_K_pw_le_F_Dq_of_enabled {U u g y q : ℝ} {K0 : ℝ → ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ π / 2) (hen : enableRegion u g y)
    (cts : Cts K0) (hq : q ∈ QDom) :
    F_K U (K_pw U K0) u g y ≤ F_K U (fun _ g' y' => D_q U K0 q g' y') u g y := by
  unfold F_K
  have hs : 0 ≤ sin u := sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [Real.pi_pos])
  have hK : K_pw U K0 u g y ≤ D_q U K0 q g y := K_pw_le_Dq_of_enabled hu1 hen cts hq
  nlinarith

/-- 钝角闭区间 `π / 2 ≤ b ≤ π`（含 `b = π / 2`）上，由反射得 `F_K(B_prof) ≤ F_K(K_pw)`。 -/
theorem F_K_pw_ge_F_B_obtuse {U b g y : ℝ} {K0 : ℝ → ℝ}
    (hb0 : π / 2 ≤ b) (hb1 : b ≤ π) (hy : y ∈ Icc (-1 : ℝ) 1) (hs : Seam U K0) :
    F_K U (B_prof U) b g y ≤ F_K U (K_pw U K0) b g y := by
  have hny : -y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have h1 : F_K U (K_pw U K0) b g y = -π - F_K U (K_pw U K0) (π - b) g (-y) := by
    have := F_K_pw_reflect_full (U := U) (a := π - b) (g := g) (y := -y) (K0 := K0)
      (by linarith) (by linarith) hny hs
    simpa [show π - (π - b) = b by ring, neg_neg] using this
  have h2 : F_K U (B_prof U) b g y = -π - F_K U (B_prof U) (π - b) g (-y) := by
    have := F_K_reflect (U := U) (a := π - b) (g := g) (y := -y)
      (B_prof_reflect U (π - b) g (-y))
    simpa [show π - (π - b) = b by ring, neg_neg] using this
  rw [h1, h2]
  have := F_K_pw_le_F_B_acute (U := U) (u := π - b) (g := g) (y := -y) (K0 := K0)
    (by linarith) (by linarith)
  linarith

/-- 钝角闭区间 `π / 2 ≤ b ≤ π`（含 `b = π / 2`）上，若反射点 `(π - b, g, -y)` 启用，
    则由 `DT.Turn.reflect_full`、`Seam`、`Cts` 与 `Dmin_le_Dq` 得
    `-π - F_K(D_q)(π - b, g, -y) ≤ F_K(K_pw)(b, g, y)`。 -/
theorem F_K_pw_ge_neg_pi_sub_F_Dq {U b g y q : ℝ} {K0 : ℝ → ℝ}
    (hb0 : π / 2 ≤ b) (hb1 : b ≤ π) (hy : y ∈ Icc (-1 : ℝ) 1)
    (hs : Seam U K0) (cts : Cts K0)
    (hen : enableRegion (π - b) g (-y)) (hq : q ∈ QDom) :
    -π - F_K U (fun _ g' y' => D_q U K0 q g' y') (π - b) g (-y) ≤
      F_K U (K_pw U K0) b g y := by
  have hny : -y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hrefl : F_K U (K_pw U K0) b g y = -π - F_K U (K_pw U K0) (π - b) g (-y) := by
    have := F_K_pw_reflect_full (U := U) (a := π - b) (g := g) (y := -y) (K0 := K0)
      (by linarith) (by linarith) hny hs
    simpa [show π - (π - b) = b by ring, neg_neg] using this
  rw [hrefl]
  have hle := F_K_pw_le_F_Dq_of_enabled (U := U) (u := π - b) (g := g) (y := -y) (q := q)
    (K0 := K0) (by linarith) (by linarith) hen cts hq
  linarith

/-! ## 5. 最终 `F_K` 比较主定理（窗内、窗外、直角端点与合并定理） -/

/-- **主定理 1（钝角中央小窗，完整显式条件版）**：
    按论文 §6 式 (12) 之后列出的逐项已检数字条件（`CentralChecked`）作为显式假设，
    结合 `Touching`、`π / 2 ≤ b ≤ π / 2 + X`、`Seam`、`Cts` 与性质三式 (2)，
    使用 `DT.Turn.reflect_full` 与 `DelaunayLean.ExactUpper.obtuse_central_window`，
    导出最终势函数比较 `F_K(K_pw)(α, h, v) ≤ F_K(K_pw)(b, g, y)`。 -/
theorem obtuse_central_window_FK {U X b α g h y v : ℝ} {K0 : ℝ → ℝ}
    (ht : Touching b α g h y v)
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hb_lo : π / 2 ≤ b) (hb_hi : b ≤ π / 2 + X)
    (hd_hi : windowD X b ≤ 37 / 1000)
    (hs : Seam U K0) (cts : Cts K0)
    (hprop3 : Property3 U X K0)
    (hchk : CentralChecked U X b α g h y v) :
    F_K U (K_pw U K0) α h v ≤ F_K U (K_pw U K0) b g y := by
  set d := windowD X b
  set a := π - b
  set t := (16 / 100 : ℝ) * d
  set q := g + sin b - t
  have ⟨ha_eq, hgq, hhq⟩ := central_shift_identities (X := X) ht
  have hα_le : α ≤ π / 2 := alpha_le_pi_div_two_of_touching ht hX0 hX1 hdot hb_hi
  have hy_mem : y ∈ Icc (-1 : ℝ) 1 := ⟨(abs_lt.mp ht.left.2.2.2.2).1.le, (abs_lt.mp ht.left.2.2.2.2).2.le⟩
  have hq_mem : q ∈ QDom := by
    unfold QDom
    exact abs_le.mp hchk.q_bound
  have hnq_mem : -q ∈ QDom := by
    unfold QDom at hq_mem ⊢
    exact ⟨by linarith [hq_mem.2], by linarith [hq_mem.1]⟩
  -- 1. 反射与 `K_pw ≤ D_q`：钝角入门侧下界
  have hin_lb : -π - F_K U (fun _ g' y' => D_q U K0 q g' y') a g (-y) ≤
      F_K U (K_pw U K0) b g y :=
    F_K_pw_ge_neg_pi_sub_F_Dq hb_lo ht.left.2.1.le hy_mem hs cts hchk.in_enabled hq_mem
  -- 2. `K_pw ≤ D_{-q}`：急角出门侧上界
  have hout_ub : F_K U (K_pw U K0) α h v ≤
      F_K U (fun _ g' y' => D_q U K0 (-q) g' y') α h v :=
    F_K_pw_le_F_Dq_of_enabled ht.right.1.le hα_le hchk.out_enabled cts hnq_mem
  -- 3. 调用性质三 (2)
  have hd0 : 0 ≤ d := by dsimp only [d, windowD]; linarith
  have hA_lo : π / 2 - X ≤ a := by linarith [ha_eq]
  have hA_hi : a ≤ (π / 2 - X) + 37 / 1000 := by linarith [ha_eq]
  have hroot_a : α + sin α = π - a - sin a := by
    have ha_sub : π - a = b := by dsimp only [a]; ring
    have hsin_a : sin a = sin b := by dsimp only [a]; exact sin_pi_sub b
    rw [ha_sub, hsin_a]
    exact ht.root
  have hp3 := hprop3 a α hA_lo hA_hi ht.right.1 ht.right.2.1 hroot_a
  have hdt : (16 / 100 : ℝ) * (a - (π / 2 - X)) = t := by
    dsimp only [t]; linarith [ha_eq]
  have hp3' : π + F_0 U K0 a (g - q) + F_0 U K0 α (h + q) ≤ 0 := by
    dsimp only at hp3
    rw [hdt, ← hgq, ← hhq] at hp3
    exact hp3
  -- 4. 核对两项正部为零及反射 `Z_inv` 相等
  have hpos_in : -763 / 1000 - (g - q) ≤ 0 := by
    have hk := hchk.z_in_ge_kink
    unfold kinkZ at hk
    linarith [hgq]
  have hpos_out : -763 / 1000 - (h + q) ≤ 0 := by
    have hk := hchk.z_out_ge_kink
    unfold kinkZ at hk
    linarith [hhq]
  have hZ_eq : Z_inv a g (-y) = Z_inv α h v := Z_inv_reflect_eq_of_touching ht
  -- 5. 调用 `DelaunayLean.ExactUpper.obtuse_central_window`
  have hmid : F_K U (fun _ g' y' => D_q U K0 (-q) g' y') α h v ≤
      -π - F_K U (fun _ g' y' => D_q U K0 q g' y') a g (-y) :=
    obtuse_central_window (U := U) (a := a) (b := b) (α := α) (g := g) (h := h) (y := y) (v := v)
      (q := q) (K0 := K0) rfl ht.angle ht.left.1.le ht.left.2.1.le ht.right.1.le ht.right.2.1.le
      hZ_eq hpos_in hpos_out hchk.g_steep hchk.h_steep hp3'
  exact (hout_ub.trans hmid).trans hin_lb

/-- **主定理 2（精简假设版）**：将 `z_in_ge_kink` 与 `z_out_ge_kink` 改由纯 Lean 实数证明提供。 -/
theorem obtuse_central_window_FK_reduced {U X b α g h y v : ℝ} {K0 : ℝ → ℝ}
    (ht : Touching b α g h y v)
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hb_lo : π / 2 ≤ b) (hb_hi : b ≤ π / 2 + X)
    (hd_hi : windowD X b ≤ 37 / 1000)
    (hs : Seam U K0) (cts : Cts K0)
    (hprop3 : Property3 U X K0)
    (hchk : CentralCheckedReduced U X b α g h y v) :
    F_K U (K_pw U K0) α h v ≤ F_K U (K_pw U K0) b g y :=
  obtuse_central_window_FK ht hX0 hX1 hdot hb_lo hb_hi hd_hi hs cts hprop3
    { in_enabled := hchk.in_enabled
      out_enabled := hchk.out_enabled
      q_bound := hchk.q_bound
      z_in_ge_kink := central_z_in_ge_kink hX0 hX1 hdot hb_hi hd_hi
      z_out_ge_kink := central_z_out_ge_kink ht hX0 hX1 hdot hb_hi hd_hi
      g_steep := hchk.g_steep
      h_steep := hchk.h_steep }

/-- **主定理 3（中央小窗外）**：由反射和外层比较 `F_B(α) ≤ F_B(b)` 立即得到 `F_K(K_pw)(α) ≤ F_K(K_pw)(b)`。 -/
theorem obtuse_outside_window_FK {U X b α g h y v : ℝ} {K0 : ℝ → ℝ}
    (ht : Touching b α g h y v)
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hb_lo : π / 2 ≤ b) (hb_hi : b ≤ π / 2 + X)
    (hs : Seam U K0)
    (hB : F_K U (B_prof U) α h v ≤ F_K U (B_prof U) b g y) :
    F_K U (K_pw U K0) α h v ≤ F_K U (K_pw U K0) b g y := by
  have hα_le : α ≤ π / 2 := alpha_le_pi_div_two_of_touching ht hX0 hX1 hdot hb_hi
  have hy_mem : y ∈ Icc (-1 : ℝ) 1 := ⟨(abs_lt.mp ht.left.2.2.2.2).1.le, (abs_lt.mp ht.left.2.2.2.2).2.le⟩
  have hleft : F_K U (K_pw U K0) α h v ≤ F_K U (B_prof U) α h v :=
    F_K_pw_le_F_B_acute ht.right.1.le hα_le
  have hright : F_K U (B_prof U) b g y ≤ F_K U (K_pw U K0) b g y :=
    F_K_pw_ge_F_B_obtuse hb_lo ht.left.2.1.le hy_mem hs
  exact (hleft.trans hB).trans hright

/-- **主定理 4（严格处理 `b = π / 2`）**：
    `b = π / 2` 不在中央小窗 (12) 内，且由 `Seam` 左端严格退化为 `F_K(B_prof)`，
    结合急角出门 `K_pw ≤ B_prof` 与外层比较即得最终不等式。 -/
theorem obtuse_right_angle_FK {U X α g h y v : ℝ} {K0 : ℝ → ℝ}
    (ht : Touching (π / 2) α g h y v)
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hs : Seam U K0)
    (hB_out : ¬ inCentralWindow X (π / 2) α g h y →
      F_K U (B_prof U) α h v ≤ F_K U (B_prof U) (π / 2) g y) :
    F_K U (K_pw U K0) α h v ≤ F_K U (K_pw U K0) (π / 2) g y := by
  have hnot : ¬ inCentralWindow X (π / 2) α g h y := right_angle_not_in_window hX0 hX1 hdot
  have hy_mem : y ∈ Icc (-1 : ℝ) 1 := ⟨(abs_lt.mp ht.left.2.2.2.2).1.le, (abs_lt.mp ht.left.2.2.2.2).2.le⟩
  have hα_le : α ≤ π / 2 := alpha_le_pi_div_two_of_touching ht hX0 hX1 hdot (by linarith)
  have hK_eq : F_K U (K_pw U K0) (π / 2) g y = F_K U (B_prof U) (π / 2) g y := by
    unfold F_K
    rw [K_pw_eq_B_at_pi_div_two hs hy_mem]
  rw [hK_eq]
  exact (F_K_pw_le_F_B_acute ht.right.1.le hα_le).trans (hB_out hnot)

/-- **合并主定理（完整钝角区间 `π / 2 ≤ b ≤ π / 2 + X`，含 `b = π / 2`）**。 -/
theorem obtuse_switch_FK {U X b α g h y v : ℝ} {K0 : ℝ → ℝ}
    (ht : Touching b α g h y v)
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hb_lo : π / 2 ≤ b) (hb_hi : b ≤ π / 2 + X)
    (hs : Seam U K0) (cts : Cts K0)
    (hprop3 : Property3 U X K0)
    (hB_out : ¬ inCentralWindow X b α g h y →
      F_K U (B_prof U) α h v ≤ F_K U (B_prof U) b g y)
    (hwin_chk : inCentralWindow X b α g h y →
      CentralCheckedReduced U X b α g h y v) :
    F_K U (K_pw U K0) α h v ≤ F_K U (K_pw U K0) b g y := by
  by_cases hw : inCentralWindow X b α g h y
  · exact obtuse_central_window_FK_reduced ht hX0 hX1 hdot hb_lo hb_hi hw.1 hs cts hprop3 (hwin_chk hw)
  · exact obtuse_outside_window_FK ht hX0 hX1 hdot hb_lo hb_hi hs (hB_out hw)

end

/-! ## 6. 公理审计 -/

#print axioms add_sin_strictMonoOn
#print axioms alpha_le_A_of_touching
#print axioms alpha_le_pi_div_two_of_touching
#print axioms central_shift_identities
#print axioms Z_inv_reflect_eq_of_touching
#print axioms lambda_eq_of_touching
#print axioms lambda_pos_of_touching
#print axioms windowR_symm
#print axioms height_bounds_of_windowP
#print axioms obtuse_strict_of_windowD
#print axioms central_z_in_ge_kink
#print axioms central_z_out_ge_kink
#print axioms right_angle_not_in_window
#print axioms K_pw_eq_B_at_pi_div_two
#print axioms F_K_pw_reflect_full
#print axioms K_pw_le_B_acute
#print axioms F_K_pw_le_F_B_acute
#print axioms K_pw_le_Dq_of_enabled
#print axioms F_K_pw_le_F_Dq_of_enabled
#print axioms F_K_pw_ge_F_B_obtuse
#print axioms F_K_pw_ge_neg_pi_sub_F_Dq
#print axioms obtuse_central_window_FK
#print axioms obtuse_central_window_FK_reduced
#print axioms obtuse_outside_window_FK
#print axioms obtuse_right_angle_FK
#print axioms obtuse_switch_FK

end DT.Path19
