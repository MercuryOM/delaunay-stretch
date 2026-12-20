import TrigFit23
import Half22

open DT.Safe23 DT.Lean17J DT.Turn DT.Path19 DT.Lean18J DelaunayLean.ExactUpper Real Set

/-!
# Lean23D：独立检查 `Lean19D`、`Switch19`、`ShortSwitch` 的 `BaseSwitch` 缺口与无除法降维接口

经逐文件核查 `outputs/Lean22/clean22/`：
1. `Lean19D.lean` 中的 `F_Dq_ge_F_B_iff_eq11` 仅处理急角混合情形 `F_B(α, h, v) ≤ F_{D_q}(b, g, y)`；
   `acute_mixed_K_pw_le` 将 `F_K U (B_prof U) α h v ≤ F_K U (B_prof U) b g y` 作为外部假设。
2. `Switch19.lean` 定义了 `BaseSwitch U X`，并在 `acute` 与 `contact_main` 中将其作为假设接收。
3. `ShortSwitch.lean` 仅证明曲线层面的 `Prop2`（`F_0` 比较），不涉及 `B_prof` 与 `BaseSwitch`。
4. `Calibrated19.lean` 提供 `switch_slope` 与 `base_mono`；`Direction19.lean` 的 `M` 是曲线层 `KF` 差值。
5. 上游 `clean22` 中**不存在**将 `F_K U (B_prof U) α h v ≤ F_K U (B_prof U) b g y` 等价于
   `switch23.py` / `BASE-SWITCH.md` 中 `M ≥ 0` 的通用 Lean 定理。

本文件独立完成：
1. 无分母等价定理：`F_B_sub_mul_cos_eq`、`F_B_le_iff_switchM_nonneg`、`F_B_le_iff_switchMNorm_nonneg`、
   `F_B_le_iff_switchMLag_nonneg`（对应 `switch23.py` 与 `BASE-SWITCH.md`）。
2. 无除法多项式约束的降维域 `PolyConstraint`：从 `Touching b α g h y v`、`b ≤ π/2 + X`、
   `cos X = X`、`0 < X < 1` 严格证明 `0 < d ≤ X`、`0 < r ≤ 1`、
   `(1 - r)^2 * d^2 * cos^2 d = (1 + r)^2 * (1 - cos^2 d) * (cos^2 d - d^2)`、
   `h = -g - 2*d`、`C * (1 - y) = r * H * (1 + v)`（复用 `Half22.trig_halves` 与 `Touching` 引理）。
3. 严格化简中央小窗条件 `inCentralWindowReduced` 并证明等价性，以及前两个窗条件内
   `p < 0.745` 推出 `y > -0.49 ∧ v < 0.49`。
4. 从降维参数域及 `M ≥ 0` 严格推出 `BaseSwitch U X` 的接口定理 `baseSwitch_of_reduced`
   与分段截断版本 `baseSwitch_of_reduced_split`（以及拉格朗日分离形式 `baseSwitch_of_lagrangian`）。

零 `sorry`、零 `admit`、零 `native_decide`、零自定义公理。
-/

namespace DT.Lean23D
noncomputable section

/-! ## 1. `F_K U (B_prof U)` 不等式与 `M ≥ 0` 的通用等价定理 -/

/-- 与 `switch23.py`（`normalize=False`）一致的无分母换号目标函数 `M`。 -/
def switchM (U b α g h y v : ℝ) : ℝ :=
  cos h * ((1 + y) * P_prof b g y - 1) -
    cos g * ((1 - v) * P_prof α h v + 1) +
    U * sin (b - α)

/-- 显式使用降维记号 `d = (b - α) / 2`、`C = cos g`、`H = cos h` 的换号目标函数。 -/
def switchMD (U b α g h y v d C H : ℝ) : ℝ :=
  H * ((1 + y) * P_prof b g y - 1) -
    C * ((1 - v) * P_prof α h v + 1) +
    U * sin (2 * d)

/-- 与 `switch23.py`（`normalize=True`）一致的归一化换号目标函数 `M / (H + C)`。 -/
def switchMNorm (U b α g h y v : ℝ) : ℝ :=
  switchM U b α g h y v / (cos h + cos g)

/-- 与 `BASE-SWITCH.md` 一致的拉格朗日分离形式（在 `C(1-y) = rH(1+v)` 下与 `lam` 无关）。 -/
def switchMLag (U lam b α g h y v d r C H : ℝ) : ℝ :=
  H * (1 + y) * P_prof b g y + lam * C * (1 - y) -
    C * (1 - v) * P_prof α h v - lam * r * H * (1 + v) -
    C - H + U * sin (2 * d)

lemma switchMD_eq_switchM {U b α g h y v d C H : ℝ}
    (hd : d = (b - α) / 2) (hC : C = cos g) (hH : H = cos h) :
    switchMD U b α g h y v d C H = switchM U b α g h y v := by
  unfold switchMD switchM
  rw [hC, hH, show 2 * d = b - α by linarith]

lemma switchMLag_eq_switchMD {U lam b α g h y v d r C H : ℝ}
    (hheight : C * (1 - y) = r * H * (1 + v)) :
    switchMLag U lam b α g h y v d r C H = switchMD U b α g h y v d C H := by
  unfold switchMLag switchMD
  linear_combination lam * hheight

/-- 核心无分母恒等式：在 `Touching` 下，
`cos g * cos h * (F_B(b, g, y) - F_B(α, h, v)) = sin b * cos g * (1 - y) * switchM U b α g h y v`。 -/
theorem F_B_sub_mul_cos_eq {U b α g h y v : ℝ} (ht : Touching b α g h y v) :
    cos g * cos h * (F_K U (B_prof U) b g y - F_K U (B_prof U) α h v) =
      sin b * cos g * (1 - y) * switchM U b α g h y v := by
  have hcos := switch_cos_diff_identity ht.angle
  have hΔ := ht.delta_eq_sum_sin
  have h7 := touching_eq7 ht
  have hsin_gh : sin g * cos h + cos g * sin h = -sin (b - α) := by
    rw [← sin_add, show g + h = -(b - α) by linarith [ht.angle], sin_neg]
  have hdiff : F_K U (B_prof U) b g y - F_K U (B_prof U) α h v =
      sin b * (1 - y) * (-1 - U * sin g + (1 + y) * P_prof b g y) -
        sin α * (1 + v) * (1 + U * sin h + (1 - v) * P_prof α h v) := by
    unfold F_K B_prof
    calc
      (-b - U * cos b * cos g +
          sin b * (y * (1 + U * sin g) + (1 - y ^ 2) * P_prof b g y)) -
        (-α - U * cos α * cos h +
          sin α * (v * (1 + U * sin h) + (1 - v ^ 2) * P_prof α h v))
          = -(b - α) + U * (cos α * cos h - cos b * cos g) +
              sin b * (y * (1 + U * sin g) + (1 - y ^ 2) * P_prof b g y) -
              sin α * (v * (1 + U * sin h) + (1 - v ^ 2) * P_prof α h v) := by ring
      _ = -(sin b + sin α) + U * (-(sin b * sin g + sin α * sin h)) +
              sin b * (y * (1 + U * sin g) + (1 - y ^ 2) * P_prof b g y) -
              sin α * (v * (1 + U * sin h) + (1 - v ^ 2) * P_prof α h v) := by
          rw [hΔ, hcos]
      _ = sin b * (1 - y) * (-1 - U * sin g + (1 + y) * P_prof b g y) -
              sin α * (1 + v) * (1 + U * sin h + (1 - v) * P_prof α h v) := by ring
  rw [hdiff]
  unfold switchM
  calc
    cos g * cos h *
        (sin b * (1 - y) * (-1 - U * sin g + (1 + y) * P_prof b g y) -
          sin α * (1 + v) * (1 + U * sin h + (1 - v) * P_prof α h v))
        = (sin b * cos g * (1 - y)) *
            (cos h * (-1 - U * sin g + (1 + y) * P_prof b g y)) -
          (sin α * cos h * (1 + v)) *
            (cos g * (1 + U * sin h + (1 - v) * P_prof α h v)) := by ring
    _ = (sin b * cos g * (1 - y)) *
          (cos h * (-1 - U * sin g + (1 + y) * P_prof b g y) -
            cos g * (1 + U * sin h + (1 - v) * P_prof α h v)) := by
        rw [← h7]; ring
    _ = (sin b * cos g * (1 - y)) *
          (cos h * ((1 + y) * P_prof b g y - 1) -
            cos g * ((1 - v) * P_prof α h v + 1) -
            U * (sin g * cos h + cos g * sin h)) := by ring
    _ = sin b * cos g * (1 - y) *
          (cos h * ((1 + y) * P_prof b g y - 1) -
            cos g * ((1 - v) * P_prof α h v + 1) +
            U * sin (b - α)) := by
        rw [hsin_gh]; ring

/-- 通用充要等价定理：在 `Touching` 下，
`F_K U (B_prof U) α h v ≤ F_K U (B_prof U) b g y ↔ 0 ≤ switchM U b α g h y v`。 -/
theorem F_B_le_iff_switchM_nonneg {U b α g h y v : ℝ} (ht : Touching b α g h y v) :
    F_K U (B_prof U) α h v ≤ F_K U (B_prof U) b g y ↔ 0 ≤ switchM U b α g h y v := by
  have hCH : 0 < cos g * cos h := mul_pos ht.cos_left_pos ht.cos_right_pos
  have hlam : 0 < sin b * cos g * (1 - y) := (touching_eq7_pos ht).1
  have hid := F_B_sub_mul_cos_eq (U := U) ht
  rw [← sub_nonneg]
  constructor
  · intro hle
    have hmul : 0 ≤ cos g * cos h * (F_K U (B_prof U) b g y - F_K U (B_prof U) α h v) :=
      mul_nonneg hCH.le hle
    rw [hid] at hmul
    exact nonneg_of_mul_nonneg_right hmul hlam
  · intro hle
    have hmul : 0 ≤ sin b * cos g * (1 - y) * switchM U b α g h y v :=
      mul_nonneg hlam.le hle
    rw [← hid] at hmul
    exact nonneg_of_mul_nonneg_right hmul hCH

/-- 与归一化版本 `switchMNorm = switchM / (cos h + cos g)` 的充要等价。 -/
theorem F_B_le_iff_switchMNorm_nonneg {U b α g h y v : ℝ} (ht : Touching b α g h y v) :
    F_K U (B_prof U) α h v ≤ F_K U (B_prof U) b g y ↔ 0 ≤ switchMNorm U b α g h y v := by
  have hden : 0 < cos h + cos g := add_pos ht.cos_right_pos ht.cos_left_pos
  rw [F_B_le_iff_switchM_nonneg ht]
  unfold switchMNorm
  exact (div_nonneg_iff.trans (by
    constructor
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · exact h1
      · linarith
    · intro h
      exact Or.inl ⟨h, hden.le⟩)).symm

/-- 与 `BASE-SWITCH.md` 拉格朗日分离形式的充要等价（对任意 `lam : ℝ` 成立）。 -/
theorem F_B_le_iff_switchMLag_nonneg {U lam b α g h y v d r C H : ℝ}
    (ht : Touching b α g h y v)
    (hd : d = (b - α) / 2) (hC : C = cos g) (hH : H = cos h)
    (hheight : C * (1 - y) = r * H * (1 + v)) :
    F_K U (B_prof U) α h v ≤ F_K U (B_prof U) b g y ↔
      0 ≤ switchMLag U lam b α g h y v d r C H := by
  rw [switchMLag_eq_switchMD hheight, switchMD_eq_switchM hd hC hH]
  exact F_B_le_iff_switchM_nonneg ht

/-! ## 2. 无除法多项式约束的降维参数域 -/

/-- 仅包含无除法多项式/线性约束的降维参数条件。 -/
structure PolyConstraint (X g h y v d r C H : ℝ) : Prop where
  hd_pos : 0 < d
  hd_le_X : d ≤ X
  hr_pos : 0 < r
  hr_le_one : r ≤ 1
  poly_eq : (1 - r) ^ 2 * d ^ 2 * cos d ^ 2 =
    (1 + r) ^ 2 * (1 - cos d ^ 2) * (cos d ^ 2 - d ^ 2)
  hh_eq : h = -g - 2 * d
  hC_eq : C = cos g
  hH_eq : H = cos h
  hC_pos : 0 < C
  hH_pos : 0 < H
  hheight : C * (1 - y) = r * H * (1 + v)

/-- 严格证明 `0 < d ≤ X`，其中 `d = (b - α) / 2`。 -/
theorem touching_d_mem {X b α g h y v : ℝ}
    (ht : Touching b α g h y v)
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hb_hi : b ≤ π / 2 + X) :
    0 < (b - α) / 2 ∧ (b - α) / 2 ≤ X := by
  refine ⟨by linarith [ht.lt], ?_⟩
  by_cases hsmall : b ≤ 2 * X
  · linarith [ht.right.1]
  · push Not at hsmall
    have hpi : 3 < π := Real.pi_gt_three
    have hlo_mem : b - 2 * X ∈ Icc (0 : ℝ) π := ⟨by linarith, by linarith⟩
    have hα_mem : α ∈ Icc (0 : ℝ) π := ⟨ht.right.1.le, ht.right.2.1.le⟩
    have hsum_sin : sin b + sin (b - 2 * X) = 2 * sin (b - X) * cos X := by
      have := Real.sin_add_sin b (b - 2 * X)
      have h1 : (b + (b - 2 * X)) / 2 = b - X := by ring
      have h2 : (b - (b - 2 * X)) / 2 = X := by ring
      rw [h1, h2] at this
      exact this
    have hsin_le : sin b + sin (b - 2 * X) ≤ 2 * X := by
      rw [hsum_sin, hdot]
      nlinarith [Real.sin_le_one (b - X)]
    have hphi_le : (b - 2 * X) + sin (b - 2 * X) ≤ α + sin α := by
      rw [ht.root]
      linarith
    have hb_minus_le_α : b - 2 * X ≤ α := by
      by_contra hgt
      push Not at hgt
      have hlt := add_sin_strictMonoOn hα_mem hlo_mem hgt
      linarith
    linarith

/-- 严格证明 `0 < r ≤ 1`，其中 `r = sin α / sin b`。 -/
theorem touching_r_mem {X b α g h y v : ℝ}
    (ht : Touching b α g h y v)
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hb_hi : b ≤ π / 2 + X) :
    0 < sin α / sin b ∧ sin α / sin b ≤ 1 := by
  refine ⟨ht.ratio_pos, ?_⟩
  rw [div_le_one ht.sin_left_pos]
  rcases le_total b (π / 2) with hac | hob
  · exact (sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [ht.right.1, Real.pi_pos]) hac ht.lt).le
  · have hα_le_A : α ≤ π / 2 - X := alpha_le_A_of_touching ht hX0 hX1 hdot hb_hi
    have hα_le_pib : α ≤ π - b := by linarith
    have hpib_le : π - b ≤ π / 2 := by linarith
    have hsin := sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [ht.right.1, Real.pi_pos]) hpib_le hα_le_pib
    rwa [sin_pi_sub] at hsin

/-- 复用 `DT.Half22.trig_halves` 证明无除法多项式等式：
`(1 - r)^2 * d^2 * cos^2 d = (1 + r)^2 * (1 - cos^2 d) * (cos^2 d - d^2)`。 -/
theorem touching_poly_eq {b α g h y v d r : ℝ}
    (ht : Touching b α g h y v)
    (hd : d = (b - α) / 2)
    (hr : r * sin b = sin α) :
    (1 - r) ^ 2 * d ^ 2 * cos d ^ 2 =
      (1 + r) ^ 2 * (1 - cos d ^ 2) * (cos d ^ 2 - d ^ 2) := by
  have hhalf := DT.Half22.trig_halves (a := α) (b := b) (t := d) ht.root hd
  have hsum : sin b + sin α = 2 * d := by
    have := ht.delta_eq_sum_sin
    linarith
  have hsub_eq : sin b * (1 - r) = sin b - sin α := by linarith
  have hadd_eq : sin b * (1 + r) = 2 * d := by linarith
  have hsb_sq_pos : 0 < sin b ^ 2 := sq_pos_of_pos ht.sin_left_pos
  apply mul_left_cancel₀ hsb_sq_pos.ne'
  calc
    sin b ^ 2 * ((1 - r) ^ 2 * d ^ 2 * cos d ^ 2)
        = (sin b * (1 - r)) ^ 2 * d ^ 2 * cos d ^ 2 := by ring
    _ = (sin b - sin α) ^ 2 * d ^ 2 * cos d ^ 2 := by rw [hsub_eq]
    _ = (4 * d ^ 2) * (((sin b - sin α) / 2) ^ 2 * cos d ^ 2) := by ring
    _ = (4 * d ^ 2) * ((1 - cos d ^ 2) * (cos d ^ 2 - d ^ 2)) := by rw [hhalf]
    _ = (2 * d) ^ 2 * (1 - cos d ^ 2) * (cos d ^ 2 - d ^ 2) := by ring
    _ = (sin b * (1 + r)) ^ 2 * (1 - cos d ^ 2) * (cos d ^ 2 - d ^ 2) := by rw [hadd_eq]
    _ = sin b ^ 2 * ((1 + r) ^ 2 * (1 - cos d ^ 2) * (cos d ^ 2 - d ^ 2)) := by ring

/-- 辅助：由 `0 < d ≤ X`、`cos X = X`、`0 < X < 1` 推得 `0 ≤ cos d ^ 2 - d ^ 2`。 -/
theorem cos_sq_sub_sq_nonneg_of_le_X {X d : ℝ}
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hd0 : 0 < d) (hdX : d ≤ X) :
    0 ≤ cos d ^ 2 - d ^ 2 := by
  have hpi : 3 < π := Real.pi_gt_three
  have hcos_ge : X ≤ cos d := by
    rw [← hdot]
    exact cos_le_cos_of_nonneg_of_le_pi hd0.le (by linarith) hdX
  have hd_le_cos : d ≤ cos d := hdX.trans hcos_ge
  nlinarith

/-- 无除法高度约束：`C * (1 - y) = r * H * (1 + v)`。 -/
theorem touching_height_ratio {b α g h y v r C H : ℝ}
    (ht : Touching b α g h y v)
    (hr : r * sin b = sin α)
    (hC : C = cos g) (hH : H = cos h) :
    C * (1 - y) = r * H * (1 + v) := by
  have h7 := touching_eq7 ht
  rw [hC, hH]
  apply mul_left_cancel₀ ht.sin_left_pos.ne'
  calc
    sin b * (cos g * (1 - y)) = sin b * cos g * (1 - y) := by ring
    _ = sin α * cos h * (1 + v) := h7
    _ = (r * sin b) * cos h * (1 + v) := by rw [← hr]
    _ = sin b * (r * cos h * (1 + v)) := by ring

/-- 无除法版 `sin b` / `sin α` 反表达（配合 `s = (b + α) / 2`）：
`(1 + r) * sin b = 2 * d` 且 `(1 + r) * sin α = 2 * r * d`。 -/
theorem touching_sin_identities_reduced {b α g h y v d r : ℝ}
    (ht : Touching b α g h y v)
    (hd : d = (b - α) / 2)
    (hr : r * sin b = sin α) :
    (1 + r) * sin b = 2 * d ∧
    (1 + r) * sin α = 2 * r * d ∧
    d = sin ((b + α) / 2) * cos d := by
  have hsum : sin b + sin α = 2 * d := by linarith [ht.delta_eq_sum_sin]
  have h1 : (1 + r) * sin b = 2 * d := by linarith
  refine ⟨h1, ?_, ?_⟩
  · calc
      (1 + r) * sin α = (1 + r) * (r * sin b) := by rw [← hr]
      _ = r * ((1 + r) * sin b) := by ring
      _ = r * (2 * d) := by rw [h1]
      _ = 2 * r * d := by ring
  · set s := (b + α) / 2
    have hb : sin b = sin s * cos d + cos s * sin d := by
      have := sin_add s d
      rw [show s + d = b by dsimp only [s]; linarith] at this
      exact this
    have hα : sin α = sin s * cos d - cos s * sin d := by
      have := sin_sub s d
      rw [show s - d = α by dsimp only [s]; linarith] at this
      exact this
    linarith

/-- 从 `Touching`、`b ≤ π/2 + X`、`cos X = X`、`0 < X < 1` 完整导出 `PolyConstraint`。 -/
theorem touching_to_polyConstraint {X b α g h y v : ℝ}
    (ht : Touching b α g h y v)
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hb_hi : b ≤ π / 2 + X) :
    let d := (b - α) / 2
    let r := sin α / sin b
    let C := cos g
    let H := cos h
    PolyConstraint X g h y v d r C H := by
  dsimp only
  have hd_mem := touching_d_mem ht hX0 hX1 hdot hb_hi
  have hr_mem := touching_r_mem ht hX0 hX1 hdot hb_hi
  have hr_mul : (sin α / sin b) * sin b = sin α :=
    div_mul_cancel₀ (sin α) ht.sin_left_pos.ne'
  exact
    { hd_pos := hd_mem.1
      hd_le_X := hd_mem.2
      hr_pos := hr_mem.1
      hr_le_one := hr_mem.2
      poly_eq := touching_poly_eq ht rfl hr_mul
      hh_eq := by linarith [ht.angle]
      hC_eq := rfl
      hH_eq := rfl
      hC_pos := ht.cos_left_pos
      hH_pos := ht.cos_right_pos
      hheight := touching_height_ratio ht hr_mul rfl rfl }

/-! ## 3. 中央小窗的无除法降维刻画与高度截断界 -/

/-- 使用 `(b, d, r, g, y, C, H)` 表达的无除法中央小窗条件（完全等价于 `inCentralWindow`）。 -/
def inCentralWindowReduced (X b d r g y C H : ℝ) : Prop :=
  π / 2 + X - b ≤ 37 / 1000 ∧
  80 * |g + d| ≤ π - 2 * d ∧
  (149 / 100 : ℝ) * min C (r * H) ≤ C * (1 - y)

/-- `inCentralWindow` 与无除法形式 `inCentralWindowReduced` 的精确充要等价。 -/
theorem inCentralWindow_iff_reduced {X b α g h y v d r C H : ℝ}
    (ht : Touching b α g h y v)
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hb_hi : b ≤ π / 2 + X)
    (hd : d = (b - α) / 2)
    (hr : r * sin b = sin α)
    (hC : C = cos g) (hH : H = cos h) :
    inCentralWindow X b α g h y ↔ inCentralWindowReduced X b d r g y C H := by
  have hd_mem := touching_d_mem ht hX0 hX1 hdot hb_hi
  have hden_pos : 0 < π - 2 * d := by linarith [Real.pi_gt_three, hd_mem.2, hX1]
  have hR_iff : |windowR b α g - 1 / 2| ≤ 125 / 10000 ↔ 80 * |g + d| ≤ π - 2 * d := by
    have hR_eq : windowR b α g - 1 / 2 = (g + d) / (π - 2 * d) := by
      unfold windowR
      rw [show (b - α) / 2 = d by linarith, show b - α = 2 * d by linarith]
      ring
    rw [hR_eq, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    constructor <;> intro h <;> linarith
  have hP_iff : 745 / 1000 ≤ windowP b α g h y ↔
      (149 / 100 : ℝ) * min C (r * H) ≤ C * (1 - y) := by
    have hsb : 0 < sin b := ht.sin_left_pos
    have hC_pos : 0 < C := by rw [hC]; exact ht.cos_left_pos
    have hr_pos : 0 < r := by
      have : 0 < r * sin b := by rw [hr]; exact ht.sin_right_pos
      exact pos_of_mul_pos_left this hsb.le
    have hH_pos : 0 < H := by rw [hH]; exact ht.cos_right_pos
    have hmin_pos : 0 < min C (r * H) := lt_min hC_pos (mul_pos hr_pos hH_pos)
    have hmin_eq : min (sin b * cos g) (sin α * cos h) = sin b * min C (r * H) := by
      rw [hC, hH, ← hr, mul_min_of_nonneg _ _ hsb.le]
      congr 1; ring
    have hP_eq : windowP b α g h y = C * (1 - y) / (2 * min C (r * H)) := by
      unfold windowP
      rw [hmin_eq, ← hC]
      have hsb_ne : sin b ≠ 0 := hsb.ne'
      have hmin_ne : min C (r * H) ≠ 0 := hmin_pos.ne'
      field_simp [hsb_ne, hmin_ne]
    rw [hP_eq, le_div_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  unfold inCentralWindow inCentralWindowReduced windowD
  exact and_congr_right (fun _ => and_congr hR_iff hP_iff)

/-- 急角 `b ≤ π / 2` 必不在中央小窗内（因为 `X > 0.739 > 0.037`）。 -/
theorem not_inCentralWindow_of_acute {X b α g h y : ℝ}
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hb : b ≤ π / 2) :
    ¬ inCentralWindow X b α g h y := by
  have hXlo := (DT.Lean17J.dottie_X_bounds hX0 hX1 hdot).1
  intro hw
  have hd := hw.1
  unfold windowD at hd
  linarith

/-- 若 `windowP b α g h y < 745 / 1000`（如落在前两个窗条件内但不落在中央小窗），
则同时有 `y > -0.49` 且 `v < 0.49`（即 `1 - y < 1.49` 且 `1 + v < 1.49`）。 -/
theorem height_truncation_of_lt_windowP {b α g h y v r C H : ℝ}
    (ht : Touching b α g h y v)
    (hr : r * sin b = sin α)
    (hC : C = cos g) (hH : H = cos h)
    (hnotP : ¬ ((149 / 100 : ℝ) * min C (r * H) ≤ C * (1 - y))) :
    -(49 / 100 : ℝ) < y ∧ v < 49 / 100 := by
  have hlt : C * (1 - y) < (149 / 100 : ℝ) * min C (r * H) := lt_of_not_ge hnotP
  have hC_pos : 0 < C := by rw [hC]; exact ht.cos_left_pos
  have hH_pos : 0 < H := by rw [hH]; exact ht.cos_right_pos
  have hr_pos : 0 < r := by
    have : 0 < r * sin b := by rw [hr]; exact ht.sin_right_pos
    exact pos_of_mul_pos_left this ht.sin_left_pos.le
  have hheight := touching_height_ratio ht hr hC hH
  constructor
  · have h1 : C * (1 - y) < (149 / 100 : ℝ) * C :=
      hlt.trans_le (mul_le_mul_of_nonneg_left (min_le_left C (r * H)) (by norm_num))
    have h2 : 1 - y < 149 / 100 := by nlinarith
    linarith
  · have h1 : r * H * (1 + v) < (149 / 100 : ℝ) * (r * H) := by
      rw [← hheight]
      exact hlt.trans_le (mul_le_mul_of_nonneg_left (min_le_right C (r * H)) (by norm_num))
    have hrH_pos : 0 < r * H := mul_pos hr_pos hH_pos
    have h2 : 1 + v < 149 / 100 := by nlinarith
    linarith

/-! ## 4. 从降维参数域及 `M ≥ 0` 严格推出 `BaseSwitch U X` 的接口定理 -/

/-- 主接口定理：从无除法多项式约束域上的 `switchMD ≥ 0`（保留中央小窗排除条件）
严格推出 `Switch19.BaseSwitch U X`。 -/
theorem baseSwitch_of_reduced {U X : ℝ}
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hM : ∀ b α g h y v d r C H : ℝ,
      Touching b α g h y v →
      b ≤ π / 2 + X →
      d = (b - α) / 2 →
      r * sin b = sin α →
      C = cos g →
      H = cos h →
      PolyConstraint X g h y v d r C H →
      ¬ inCentralWindowReduced X b d r g y C H →
      0 ≤ switchMD U b α g h y v d C H) :
    BaseSwitch U X := by
  intro b α g h y v ht hb_hi hcond
  have hnot_win : ¬ inCentralWindow X b α g h y := by
    rcases hcond with hac | hnot
    · exact not_inCentralWindow_of_acute hX0 hX1 hdot hac
    · exact hnot
  set d := (b - α) / 2
  set r := sin α / sin b
  set C := cos g
  set H := cos h
  have hr_mul : r * sin b = sin α := div_mul_cancel₀ (sin α) ht.sin_left_pos.ne'
  have hpc : PolyConstraint X g h y v d r C H :=
    touching_to_polyConstraint ht hX0 hX1 hdot hb_hi
  have hnot_red : ¬ inCentralWindowReduced X b d r g y C H := by
    rwa [← inCentralWindow_iff_reduced ht hX0 hX1 hdot hb_hi rfl hr_mul rfl rfl]
  have hnonneg : 0 ≤ switchMD U b α g h y v d C H :=
    hM b α g h y v d r C H ht hb_hi rfl hr_mul rfl rfl hpc hnot_red
  rw [switchMD_eq_switchM rfl rfl rfl] at hnonneg
  exact (F_B_le_iff_switchM_nonneg ht).mpr hnonneg

/-- 分段接口定理（对应 `BASE-SWITCH.md`）：
将窗外区域拆为（1）前两个窗条件外；（2）前两个窗条件内且自动带高度截断 `-0.49 < y`、`v < 0.49`。 -/
theorem baseSwitch_of_reduced_split {U X : ℝ}
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hOuter : ∀ b α g h y v d r C H : ℝ,
      Touching b α g h y v →
      b ≤ π / 2 + X →
      d = (b - α) / 2 →
      r * sin b = sin α →
      C = cos g →
      H = cos h →
      PolyConstraint X g h y v d r C H →
      ¬ (π / 2 + X - b ≤ 37 / 1000 ∧ 80 * |g + d| ≤ π - 2 * d) →
      0 ≤ switchMD U b α g h y v d C H)
    (hHeightSlice : ∀ b α g h y v d r C H : ℝ,
      Touching b α g h y v →
      b ≤ π / 2 + X →
      d = (b - α) / 2 →
      r * sin b = sin α →
      C = cos g →
      H = cos h →
      PolyConstraint X g h y v d r C H →
      π / 2 + X - b ≤ 37 / 1000 →
      80 * |g + d| ≤ π - 2 * d →
      -(49 / 100 : ℝ) < y →
      v < 49 / 100 →
      0 ≤ switchMD U b α g h y v d C H) :
    BaseSwitch U X := by
  refine baseSwitch_of_reduced hX0 hX1 hdot ?_
  intro b α g h y v d r C H ht hb_hi hd hr hC hH hpc hnot_red
  by_cases h12 : π / 2 + X - b ≤ 37 / 1000 ∧ 80 * |g + d| ≤ π - 2 * d
  · have hnotP : ¬ ((149 / 100 : ℝ) * min C (r * H) ≤ C * (1 - y)) := fun hp =>
      hnot_red ⟨h12.1, h12.2, hp⟩
    obtain ⟨hy, hv⟩ := height_truncation_of_lt_windowP ht hr hC hH hnotP
    exact hHeightSlice b α g h y v d r C H ht hb_hi hd hr hC hH hpc h12.1 h12.2 hy hv
  · exact hOuter b α g h y v d r C H ht hb_hi hd hr hC hH hpc h12

/-- 拉格朗日分离接口定理（对应 `BASE-SWITCH.md` 与 `dual23.py`）：
只要对每个降维窗外点存在某个 `lam : ℝ` 使 `0 ≤ switchMLag U lam ...`，即可推出 `BaseSwitch U X`。 -/
theorem baseSwitch_of_lagrangian {U X : ℝ}
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hLag : ∀ b α g h y v d r C H : ℝ,
      Touching b α g h y v →
      b ≤ π / 2 + X →
      d = (b - α) / 2 →
      r * sin b = sin α →
      C = cos g →
      H = cos h →
      PolyConstraint X g h y v d r C H →
      ¬ inCentralWindowReduced X b d r g y C H →
      ∃ lam : ℝ, 0 ≤ switchMLag U lam b α g h y v d r C H) :
    BaseSwitch U X := by
  refine baseSwitch_of_reduced hX0 hX1 hdot ?_
  intro b α g h y v d r C H ht hb_hi hd hr hC hH hpc hnot_red
  obtain ⟨lam, hlam⟩ := hLag b α g h y v d r C H ht hb_hi hd hr hC hH hpc hnot_red
  rwa [switchMLag_eq_switchMD hpc.hheight] at hlam

/-! ## 5. 公理审计 -/

#print axioms switchMD_eq_switchM
#print axioms switchMLag_eq_switchMD
#print axioms F_B_sub_mul_cos_eq
#print axioms F_B_le_iff_switchM_nonneg
#print axioms F_B_le_iff_switchMNorm_nonneg
#print axioms F_B_le_iff_switchMLag_nonneg
#print axioms touching_d_mem
#print axioms touching_r_mem
#print axioms touching_poly_eq
#print axioms cos_sq_sub_sq_nonneg_of_le_X
#print axioms touching_height_ratio
#print axioms touching_sin_identities_reduced
#print axioms touching_to_polyConstraint
#print axioms inCentralWindow_iff_reduced
#print axioms not_inCentralWindow_of_acute
#print axioms height_truncation_of_lt_windowP
#print axioms baseSwitch_of_reduced
#print axioms baseSwitch_of_reduced_split
#print axioms baseSwitch_of_lagrangian

end
end DT.Lean23D
