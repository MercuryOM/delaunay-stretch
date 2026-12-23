import PathBase

/-!
# Lean19D：急角混合情况（《精确上界证明.md》§5 式 (7)、(11) 及启用域范围条件）

本模块在 `DT.Path19` 命名空间下，基于 `PathBase`、`DT.Lean17J`（真实 `P_prof`、`B_prof`、`Dmin`、
`K_pw`、`enableRegion`、`GDom`、`YDom`、`QDom`、`ZDom`）与 `DelaunayLean.ExactUpper`（真实 `Kbar`、
`D_q`、`F_K`、`Z_inv`、`switch_cos_diff_identity`），独立形式化第 5 节“其余混合情形”：

1. 由 `Touching` 推出基本正性、接触角差恒等式与论文式 (7)
   `sin b * cos g * (1 - y) = sin α * cos h * (1 + v) > 0` 及 `y` 的消元公式；
   并顺带验证 `seam.cpp` 第 255–256 行去除 `0/0` 的 `sinc` 比值恒等式。
2. 给出使用真实 `Kbar` 与 `P_prof` 定义的论文式 (11) 表达式 `mixedLHS`，证明精确恒等式
   `F_{D_q}(b, g, y) - F_B(α, h, v) = sin b * mixedLHS`，并推出在 `Touching` 下
   `F_B(α, h, v) ≤ F_{D_q}(b, g, y) ↔ 0 ≤ mixedLHS`。
3. 证明 `Touching` 下 `yLo ≤ y`（即 `0.24 ≤ y`）与 `(sin α / sin b) * (1 + v) * cos h ≤ 0.76 * cos g`
   的充要等价，并推出启用区域 `enableRegion b g y`、`b ≤ π / 2`、`q ∈ QDom` 时式 (11) 检验所需的
   全部范围条件（含 `.76 C` 不被跳过条件、`g - q ∈ ZDom`、`0 < sin α / sin b < 1`、`α ∈ (0, π / 2)` 等）。
4. 给出与 `seam.cpp` 第 5 项跳过规则（§5 条件 (9) 外）以及 `K_pw`（经 `Dmin_attained`）的衔接定理。

本文件零 `sorry`、零 `admit`、零 `native_decide`、零自定义公理。
-/

open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper

namespace DT.Path19

noncomputable section

/-! ## 1. `Touching` 的基本性质与论文式 (7) -/

theorem Touching.sin_left_pos {b α g h y v : ℝ} (ht : Touching b α g h y v) :
    0 < sin b :=
  sin_pos_of_pos_of_lt_pi ht.left.1 ht.left.2.1

theorem Touching.sin_right_pos {b α g h y v : ℝ} (ht : Touching b α g h y v) :
    0 < sin α :=
  sin_pos_of_pos_of_lt_pi ht.right.1 ht.right.2.1

theorem Touching.cos_left_pos {b α g h y v : ℝ} (ht : Touching b α g h y v) :
    0 < cos g :=
  cos_pos_of_mem_Ioo ⟨ht.left.2.2.1, ht.left.2.2.2.1⟩

theorem Touching.cos_right_pos {b α g h y v : ℝ} (ht : Touching b α g h y v) :
    0 < cos h :=
  cos_pos_of_mem_Ioo ⟨ht.right.2.2.1, ht.right.2.2.2.1⟩

theorem Touching.one_sub_y_pos {b α g h y v : ℝ} (ht : Touching b α g h y v) :
    0 < 1 - y := by
  linarith [(abs_lt.mp ht.left.2.2.2.2).2]

theorem Touching.one_add_v_pos {b α g h y v : ℝ} (ht : Touching b α g h y v) :
    0 < 1 + v := by
  linarith [(abs_lt.mp ht.right.2.2.2.2).1]

theorem Touching.delta_eq_sum_sin {b α g h y v : ℝ} (ht : Touching b α g h y v) :
    b - α = sin b + sin α := by
  linarith [ht.root]

theorem Touching.angle_eq_sum_sin {b α g h y v : ℝ} (ht : Touching b α g h y v) :
    h = -g - (sin b + sin α) := by
  linarith [ht.angle, ht.root]

theorem Touching.sin_sub_eq_neg_sin_add {b α g h y v : ℝ} (ht : Touching b α g h y v) :
    sin (h - α) = -sin (g + b) := by
  have hsub : h - α = -(g + b) := by linarith [ht.angle]
  rw [hsub, sin_neg]

theorem Touching.ratio_pos {b α g h y v : ℝ} (ht : Touching b α g h y v) :
    0 < sin α / sin b :=
  div_pos ht.sin_right_pos ht.sin_left_pos

theorem Touching.ratio_lt_one_of_acute {b α g h y v : ℝ} (ht : Touching b α g h y v)
    (hb : b ≤ π / 2) :
    sin α / sin b < 1 := by
  rw [div_lt_one ht.sin_left_pos]
  exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [ht.right.1, Real.pi_pos]) hb ht.lt

/-- 论文 §8.4 及 `seam.cpp` 第 255–256 行去除 `0/0` 的 `sinc` 比值等价式。 -/
theorem Touching.ratio_eq_sinc {b α g h y v : ℝ} (ht : Touching b α g h y v) :
    sin α / sin b =
      (1 - sin b / b) * (sin α / α) / ((1 + sin α / α) * (sin b / b)) := by
  have hα : α ≠ 0 := ht.right.1.ne'
  have hb : b ≠ 0 := ht.left.1.ne'
  have hsum : α + sin α ≠ 0 := by linarith [ht.right.1, ht.sin_right_pos]
  have h1 : (1 - sin b / b) * b = b - sin b := by field_simp [hb]
  have h2 : (1 + sin α / α) * α = α + sin α := by field_simp [hα]
  have hstep : (1 - sin b / b) * (sin α / α) / ((1 + sin α / α) * (sin b / b)) =
      (b - sin b) * sin α / ((α + sin α) * sin b) := by
    calc (1 - sin b / b) * (sin α / α) / ((1 + sin α / α) * (sin b / b))
        = ((1 - sin b / b) * (sin α / α) * (b * α)) /
            (((1 + sin α / α) * (sin b / b)) * (b * α)) := by
          rw [mul_div_mul_right _ _ (mul_ne_zero hb hα)]
      _ = ((1 - sin b / b) * b * ((sin α / α) * α)) /
            (((1 + sin α / α) * α) * ((sin b / b) * b)) := by ring
      _ = (b - sin b) * sin α / ((α + sin α) * sin b) := by
          rw [h1, h2, div_mul_cancel₀ (sin α) hα, div_mul_cancel₀ (sin b) hb]
  rw [hstep, ← ht.root, mul_div_mul_left _ _ hsum]

/-- **论文式 (7)**：由 `Touching` 推出共享上端到横轴距离恒等式
`sin b * cos g * (1 - y) = sin α * cos h * (1 + v)`。 -/
theorem touching_eq7 {b α g h y v : ℝ} (ht : Touching b α g h y v) :
    sin b * cos g * (1 - y) = sin α * cos h * (1 + v) := by
  have hsin := ht.sin_sub_eq_neg_sin_add
  rw [sin_sub, sin_add] at hsin
  have hinv : cos b * sin g + sin b * cos g * y + (cos α * sin h + sin α * cos h * v) = 0 := by
    simpa [Z_inv] using ht.inv
  linear_combination hsin - hinv

/-- **论文式 (7) 严格正性**：共享上端距横轴距离严格为正。 -/
theorem touching_eq7_pos {b α g h y v : ℝ} (ht : Touching b α g h y v) :
    0 < sin b * cos g * (1 - y) ∧ 0 < sin α * cos h * (1 + v) := by
  constructor
  · exact mul_pos (mul_pos ht.sin_left_pos ht.cos_left_pos) ht.one_sub_y_pos
  · exact mul_pos (mul_pos ht.sin_right_pos ht.cos_right_pos) ht.one_add_v_pos

/-- 由式 (7) 解出 `sin b * cos g * y`。 -/
theorem touching_sin_cos_y_eq {b α g h y v : ℝ} (ht : Touching b α g h y v) :
    sin b * cos g * y = sin b * cos g - sin α * cos h * (1 + v) := by
  linarith [touching_eq7 ht]

/-- 由式 (7) 消去 `y` 的精确表达式。 -/
theorem touching_y_eq {b α g h y v : ℝ} (ht : Touching b α g h y v) :
    y = 1 - sin α * cos h * (1 + v) / (sin b * cos g) := by
  have hden : sin b * cos g ≠ 0 := (mul_pos ht.sin_left_pos ht.cos_left_pos).ne'
  have h7 := touching_eq7 ht
  have hdiv : sin α * cos h * (1 + v) / (sin b * cos g) = 1 - y := by
    rw [div_eq_iff hden]
    linarith
  linarith

/-! ## 2. 论文式 (11) 与 `F_{D_q}` 入门 ≥ `F_B` 出门的等价式 -/

/-- **论文式 (11) 左侧**（使用真实 `Kbar` 与 `P_prof` 定义）：
`Kbar K0 (g - q) - cos q + U * (cos g * sin q - sin g) - (sin α / sin b) * (1 + v) * (1 + U * (sin h + cos h * sin q) + (1 - v) * P_prof α h v)`。 -/
def mixedLHS (U : ℝ) (K0 : ℝ → ℝ) (q b α g h v : ℝ) : ℝ :=
  Kbar K0 (g - q) - cos q + U * (cos g * sin q - sin g) -
    (sin α / sin b) * (1 + v) *
      (1 + U * (sin h + cos h * sin q) + (1 - v) * P_prof α h v)

/-- **核心代数差值恒等式**：在 `Touching` 下，
`F_{D_q}(b, g, y) - F_B(α, h, v) = sin b * mixedLHS U K0 q b α g h v`。 -/
theorem F_Dq_sub_F_B_eq {U b α g h y v q : ℝ} {K0 : ℝ → ℝ}
    (ht : Touching b α g h y v) :
    F_K U (fun _ g' y' => D_q U K0 q g' y') b g y - F_K U (B_prof U) α h v =
      sin b * mixedLHS U K0 q b α g h v := by
  have hsb : sin b ≠ 0 := ht.sin_left_pos.ne'
  have hcos := switch_cos_diff_identity ht.angle
  have hΔ := ht.delta_eq_sum_sin
  have hy := touching_sin_cos_y_eq ht
  unfold F_K D_q B_prof mixedLHS
  have hmul_ratio : sin b * (sin α / sin b) = sin α := mul_div_cancel₀ (sin α) hsb
  calc
    (-b - U * cos b * cos g +
        sin b * (Kbar K0 (g - q) + U * cos g * y * sin q + (1 - cos q))) -
      (-α - U * cos α * cos h +
        sin α * (v * (1 + U * sin h) + (1 - v ^ 2) * P_prof α h v))
        = -(b - α) + U * (cos α * cos h - cos b * cos g) +
            sin b * Kbar K0 (g - q) + U * sin q * (sin b * cos g * y) +
            sin b * (1 - cos q) -
            sin α * (v * (1 + U * sin h) + (1 - v ^ 2) * P_prof α h v) := by ring
    _ = -(sin b + sin α) + U * (-(sin b * sin g + sin α * sin h)) +
          sin b * Kbar K0 (g - q) +
          U * sin q * (sin b * cos g - sin α * cos h * (1 + v)) +
          sin b * (1 - cos q) -
          sin α * (v * (1 + U * sin h) + (1 - v ^ 2) * P_prof α h v) := by
        rw [hΔ, hcos, hy]
    _ = sin b * (Kbar K0 (g - q) - cos q + U * (cos g * sin q - sin g)) -
          sin α * (1 + v) *
            (1 + U * (sin h + cos h * sin q) + (1 - v) * P_prof α h v) := by ring
    _ = sin b * (Kbar K0 (g - q) - cos q + U * (cos g * sin q - sin g) -
          (sin α / sin b) * (1 + v) *
            (1 + U * (sin h + cos h * sin q) + (1 - v) * P_prof α h v)) := by
        have hstep : sin b * ((sin α / sin b) * (1 + v) *
            (1 + U * (sin h + cos h * sin q) + (1 - v) * P_prof α h v)) =
            sin α * (1 + v) *
              (1 + U * (sin h + cos h * sin q) + (1 - v) * P_prof α h v) := by
          calc sin b * ((sin α / sin b) * (1 + v) *
                (1 + U * (sin h + cos h * sin q) + (1 - v) * P_prof α h v))
              = (sin b * (sin α / sin b)) * (1 + v) *
                  (1 + U * (sin h + cos h * sin q) + (1 - v) * P_prof α h v) := by ring
            _ = sin α * (1 + v) *
                  (1 + U * (sin h + cos h * sin q) + (1 - v) * P_prof α h v) := by
                rw [hmul_ratio]
        linarith

/-- **论文式 (11) 等价式**：在 `Touching` 下，
`F_B(α, h, v) ≤ F_{D_q}(b, g, y) ↔ 0 ≤ mixedLHS U K0 q b α g h v`。 -/
theorem F_Dq_ge_F_B_iff_eq11 {U b α g h y v q : ℝ} {K0 : ℝ → ℝ}
    (ht : Touching b α g h y v) :
    F_K U (B_prof U) α h v ≤ F_K U (fun _ g' y' => D_q U K0 q g' y') b g y ↔
      0 ≤ mixedLHS U K0 q b α g h v := by
  rw [← sub_nonneg, F_Dq_sub_F_B_eq ht]
  constructor
  · intro h
    exact nonneg_of_mul_nonneg_right h ht.sin_left_pos
  · intro h
    exact mul_nonneg ht.sin_left_pos.le h

/-- 显式展开真实 `Kbar` 与 `P_prof` 的等价式（直接对照论文式 (11)）。 -/
theorem F_Dq_ge_F_B_iff_explicit {U b α g h y v q : ℝ} {K0 : ℝ → ℝ}
    (ht : Touching b α g h y v) :
    F_K U (B_prof U) α h v ≤ F_K U (fun _ g' y' => D_q U K0 q g' y') b g y ↔
      0 ≤ Kbar K0 (g - q) - cos q + U * (cos g * sin q - sin g) -
        (sin α / sin b) * (1 + v) *
          (1 + U * (sin h + cos h * sin q) + (1 - v) * P_prof α h v) :=
  F_Dq_ge_F_B_iff_eq11 ht

/-! ## 3. 启用时式 (11) 所需的 `.76 C` 与全部范围条件 -/

/-- 无分母形式：`yLo ≤ y`（即 `0.24 ≤ y`）与 `sin α * (1 + v) * cos h ≤ 0.76 * sin b * cos g` 充要等价。 -/
theorem touching_y_ge_yLo_iff_mul {b α g h y v : ℝ} (ht : Touching b α g h y v) :
    yLo ≤ y ↔ sin α * (1 + v) * cos h ≤ (76 / 100 : ℝ) * sin b * cos g := by
  have h7 := touching_eq7 ht
  have hsc : 0 < sin b * cos g := mul_pos ht.sin_left_pos ht.cos_left_pos
  unfold yLo
  constructor
  · intro hy
    have hmul : (sin b * cos g) * (1 - y) ≤ (sin b * cos g) * (76 / 100 : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) hsc.le
    linarith
  · intro hle
    have hmul : (sin b * cos g) * (1 - y) ≤ (sin b * cos g) * (76 / 100 : ℝ) := by linarith
    have h1y : 1 - y ≤ (76 / 100 : ℝ) := le_of_mul_le_mul_left hmul hsc
    linarith

/-- 带分母形式（直接对照论文 §5 与 `seam.cpp` 第 259 行）：
`yLo ≤ y ↔ (sin α / sin b) * (1 + v) * cos h ≤ 0.76 * cos g`。 -/
theorem touching_y_ge_yLo_iff {b α g h y v : ℝ} (ht : Touching b α g h y v) :
    yLo ≤ y ↔ (sin α / sin b) * (1 + v) * cos h ≤ (76 / 100 : ℝ) * cos g := by
  rw [touching_y_ge_yLo_iff_mul ht]
  have hsb : 0 < sin b := ht.sin_left_pos
  have heq : sin b * ((sin α / sin b) * (1 + v) * cos h) = sin α * (1 + v) * cos h := by
    field_simp [hsb.ne']
  constructor
  · intro hle
    apply le_of_mul_le_mul_left _ hsb
    rw [heq]; linarith
  · intro hle
    have hmul : sin b * ((sin α / sin b) * (1 + v) * cos h) ≤
        sin b * ((76 / 100 : ℝ) * cos g) := mul_le_mul_of_nonneg_left hle hsb.le
    rw [heq] at hmul; linarith

/-- 启用时必满足式 (11) 的 `.76 C` 范围条件。 -/
theorem touching_ratio_le_76C_of_enabled {b α g h y v : ℝ}
    (ht : Touching b α g h y v) (hen : enableRegion b g y) :
    (sin α / sin b) * (1 + v) * cos h ≤ (76 / 100 : ℝ) * cos g :=
  (touching_y_ge_yLo_iff ht).mp hen.2.2.1

/-- 启用时不会被 `seam.cpp` 第 259 行的 `(x/w)(1+v)H > .76 C` 规则跳过。 -/
theorem touching_not_skip_76C_of_enabled {b α g h y v : ℝ}
    (ht : Touching b α g h y v) (hen : enableRegion b g y) :
    ¬ ((76 / 100 : ℝ) * cos g < (sin α / sin b) * (1 + v) * cos h) :=
  not_lt.mpr (touching_ratio_le_76C_of_enabled ht hen)

/-- **启用时式 (11) 所需全部范围条件**：
由 `Touching`、急角 `b ≤ π / 2`、启用 `enableRegion b g y` 与 `q ∈ QDom`，推出 `seam.cpp`
第 5 项（论文式 (11)）所需的全部盒范围及非跳过条件。 -/
theorem touching_seam_domain_of_enabled {b α g h y v q : ℝ}
    (ht : Touching b α g h y v) (hb : b ≤ π / 2)
    (hen : enableRegion b g y) (hq : q ∈ QDom) :
    g ∈ GDom ∧
    q ∈ QDom ∧
    v ∈ Icc (-1 : ℝ) 1 ∧
    b ∈ Icc 0 (π / 2) ∧
    g - q ∈ ZDom ∧
    y ∈ YDom ∧
    θLo ≤ g + sin b ∧
    -(π / 2) < h ∧
    (sin α / sin b) * (1 + v) * cos h ≤ (76 / 100 : ℝ) * cos g ∧
    0 < sin α / sin b ∧
    sin α / sin b < 1 ∧
    α ∈ Ioo 0 (π / 2) := by
  have hg : g ∈ GDom := ⟨hen.1, hen.2.1⟩
  have hy_abs := abs_lt.mp ht.left.2.2.2.2
  have hv_abs := abs_lt.mp ht.right.2.2.2.2
  exact ⟨hg, hq, ⟨hv_abs.1.le, hv_abs.2.le⟩, ⟨ht.left.1.le, hb⟩,
    sub_mem_ZDom hg hq, ⟨hen.2.2.1, hy_abs.2.le⟩, hen.2.2.2, ht.right.2.2.1,
    touching_ratio_le_76C_of_enabled ht hen, ht.ratio_pos,
    ht.ratio_lt_one_of_acute hb, ⟨ht.right.1, ht.lt.trans_le hb⟩⟩

/-! ## 4. 与 `seam.cpp` 第 5 项及 `K_pw` 急角混合情形的衔接 -/

/-- `seam.cpp` 第 5 项跳过规则（非 `(9)` 区域）直接推出 `F_B(α, h, v) ≤ F_{D_q}(b, g, y)`。 -/
theorem F_B_le_F_Dq_of_seam_mixed {U b α g h y v q : ℝ} {K0 : ℝ → ℝ}
    (ht : Touching b α g h y v) (hb : b ≤ π / 2)
    (hen : enableRegion b g y) (hq : q ∈ QDom)
    (hnot9 : ¬ (g + sin b ≤ 46 / 100 ∧ -72 / 100 ≤ h ∧ 24 / 100 ≤ v))
    (hseam : ∀ b' α' g' h' v' q',
      g' ∈ GDom → q' ∈ QDom → v' ∈ Icc (-1 : ℝ) 1 → b' ∈ Icc 0 (π / 2) →
      θLo ≤ g' + sin b' → -(π / 2) < h' →
      (sin α' / sin b') * (1 + v') * cos h' ≤ (76 / 100 : ℝ) * cos g' →
      ¬ (g' + sin b' ≤ 46 / 100 ∧ -72 / 100 ≤ h' ∧ 24 / 100 ≤ v') →
      0 ≤ mixedLHS U K0 q' b' α' g' h' v') :
    F_K U (B_prof U) α h v ≤ F_K U (fun _ g' y' => D_q U K0 q g' y') b g y := by
  have hd := touching_seam_domain_of_enabled ht hb hen hq
  rw [F_Dq_ge_F_B_iff_eq11 ht]
  exact hseam b α g h v q hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1
    hd.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2.1 hnot9

/-- **与 `K_pw` 的急角混合情形衔接**：
在 `Touching`、`b ≤ π / 2`、启用 `enableRegion b g y`、外层换号 `F_B(α, h, v) ≤ F_B(b, g, y)`、
以及对所有 `q ∈ QDom` 式 (11) 非负时，由 `Dmin_attained` 推出 `F_K(K_pw)(α, h, v) ≤ F_K(K_pw)(b, g, y)`。 -/
theorem acute_mixed_K_pw_le {U b α g h y v : ℝ} {K0 : ℝ → ℝ}
    (ht : Touching b α g h y v) (hb : b ≤ π / 2)
    (hen : enableRegion b g y)
    (hK0 : ContinuousOn K0 (Icc (g - qMax) (g + qMax)))
    (hFB : F_K U (B_prof U) α h v ≤ F_K U (B_prof U) b g y)
    (hmixed : ∀ q ∈ QDom, 0 ≤ mixedLHS U K0 q b α g h v) :
    F_K U (K_pw U K0) α h v ≤ F_K U (K_pw U K0) b g y := by
  have hα_le : α ≤ π / 2 := ht.lt.le.trans hb
  have hK_right_le : K_pw U K0 α h v ≤ B_prof U α h v := by
    unfold K_pw
    simp only [hα_le, ↓reduceIte]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hF_right_le : F_K U (K_pw U K0) α h v ≤ F_K U (B_prof U) α h v := by
    unfold F_K
    have := mul_le_mul_of_nonneg_left hK_right_le ht.sin_right_pos.le
    linarith
  have hK_left : K_pw U K0 b g y = min (B_prof U b g y) (Dmin U K0 g y) := by
    unfold K_pw
    simp only [hb, hen, ↓reduceIte]
  refine hF_right_le.trans ?_
  unfold F_K at hFB ⊢
  rw [hK_left]
  rcases min_choice (B_prof U b g y) (Dmin U K0 g y) with hB | hD
  · rw [hB]; exact hFB
  · rw [hD]
    obtain ⟨q, hq, hDq⟩ := Dmin_attained (U := U) (g := g) (y := y) hK0
    rw [← hDq]
    have := (F_Dq_ge_F_B_iff_eq11 (U := U) (K0 := K0) (q := q) ht).mpr (hmixed q hq)
    simpa [F_K] using this

/-! ## 5. 公理审计 -/

#print axioms Touching.sin_left_pos
#print axioms Touching.sin_right_pos
#print axioms Touching.cos_left_pos
#print axioms Touching.cos_right_pos
#print axioms Touching.one_sub_y_pos
#print axioms Touching.one_add_v_pos
#print axioms Touching.delta_eq_sum_sin
#print axioms Touching.angle_eq_sum_sin
#print axioms Touching.sin_sub_eq_neg_sin_add
#print axioms Touching.ratio_pos
#print axioms Touching.ratio_lt_one_of_acute
#print axioms Touching.ratio_eq_sinc
#print axioms touching_eq7
#print axioms touching_eq7_pos
#print axioms touching_sin_cos_y_eq
#print axioms touching_y_eq
#print axioms F_Dq_sub_F_B_eq
#print axioms F_Dq_ge_F_B_iff_eq11
#print axioms F_Dq_ge_F_B_iff_explicit
#print axioms touching_y_ge_yLo_iff_mul
#print axioms touching_y_ge_yLo_iff
#print axioms touching_ratio_le_76C_of_enabled
#print axioms touching_not_skip_76C_of_enabled
#print axioms touching_seam_domain_of_enabled
#print axioms F_B_le_F_Dq_of_seam_mixed
#print axioms acute_mixed_K_pw_le

end
end DT.Path19
