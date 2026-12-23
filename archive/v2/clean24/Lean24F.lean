import Lean23D

open DT.Safe23 DT.Lean17J DT.Turn DT.Path19 DT.Lean18J DelaunayLean.ExactUpper Real Set

/-!
# Lean24F：对偶比较代数接口（无分母形式）

本模块给出 `DT.Lean23D.switchM` 与 `F_K U (B_prof U)` 比较的无分母对偶分离接口。
记 `L = π / 2`，`U` 为任意实数（实际常数为 `DT.Lean17J.UOut`，注：并非 `DT.Path19.UOut`）。

在 `Touching b α g h y v` 下，共用坐标为：
- `t = (b - sin b) / L = (α + sin α) / L`
- `w = (b + g) / L = (α - h) / L`

对任意函数 `D F N : ℝ → ℝ → ℝ`，定义无分母单侧表达式：
```
side U s a g y D F N :=
  D t w * (s * (1 + s * y) * P_prof a g y - 1 - U * sin g)
    - s * cos g * F t w
    + s * N t w * sin a * (cos g) ^ 2 * (1 - s * y)
```
其中 `t = (a - s * sin a) / L`、`w = (a + s * g) / L`。

核心恒等式：将 `s = 1` 侧乘 `cos h`、`s = -1` 侧乘 `cos g` 相加，
等高条件 `touching_eq7` 精确消去 `N`，`F` 项自动抵消，得到：
`cos h * side U 1 b g y D F N + cos g * side U (-1) α h v D F N = D t w * switchM U b α g h y v`。

从而只要 `0 < D t w` 且两侧 `side ≥ 0`，即由 `DT.Lean23D.F_B_le_iff_switchM_nonneg`
推出 `F_K U (B_prof U) α h v ≤ F_K U (B_prof U) b g y`。

零 `sorry`、零 `admit`、零 `native_decide`、零自定义公理。
-/

namespace DT.Lean24F
noncomputable section

/-- 归一化角度常数 `L = π / 2`。 -/
abbrev L : ℝ := π / 2

/-- 无分母单侧对偶分离表达式。
在 `t = (a - s * sin a) / L`、`w = (a + s * g) / L` 处取值。 -/
def side (U s a g y : ℝ) (D F N : ℝ → ℝ → ℝ) : ℝ :=
  let t := (a - s * sin a) / L
  let w := (a + s * g) / L
  D t w * (s * (1 + s * y) * P_prof a g y - 1 - U * sin g) -
    s * cos g * F t w +
    s * N t w * sin a * (cos g) ^ 2 * (1 - s * y)

/-- `D, F, N` 取实数常量时的简洁单侧表达式。 -/
def sideConst (U s a g y d f n : ℝ) : ℝ :=
  d * (s * (1 + s * y) * P_prof a g y - 1 - U * sin g) -
    s * cos g * f +
    s * n * sin a * (cos g) ^ 2 * (1 - s * y)

lemma sideConst_eq_side (U s a g y d f n : ℝ) :
    sideConst U s a g y d f n =
      side U s a g y (fun _ _ => d) (fun _ _ => f) (fun _ _ => n) := rfl

/-! ## 1. 共享坐标恒等式 -/

lemma t_eq_of_root {b α : ℝ} (hroot : α + sin α = b - sin b) :
    (α - (-1 : ℝ) * sin α) / L = (b - (1 : ℝ) * sin b) / L := by
  congr 1
  linarith

lemma w_eq_of_angle {b α g h : ℝ} (hangle : h = -g - (b - α)) :
    (α + (-1 : ℝ) * h) / L = (b + (1 : ℝ) * g) / L := by
  congr 1
  linarith

lemma touching_t_eq {b α g h y v : ℝ} (ht : Touching b α g h y v) :
    (α + sin α) / L = (b - sin b) / L := by
  congr 1
  exact ht.root

lemma touching_w_eq {b α g h y v : ℝ} (ht : Touching b α g h y v) :
    (α - h) / L = (b + g) / L := by
  congr 1
  linarith [ht.angle]

/-! ## 2. 核心代数恒等式与对偶比较定理（函数版） -/

/-- 仅依赖三条代数等式（根、角度、等高）的原始无分母恒等式。 -/
theorem cos_mul_side_add_eq_mul_switchM_raw
    {U b α g h y v : ℝ} {D F N : ℝ → ℝ → ℝ}
    (hroot : α + sin α = b - sin b)
    (hangle : h = -g - (b - α))
    (heq7 : sin b * cos g * (1 - y) = sin α * cos h * (1 + v)) :
    cos h * side U 1 b g y D F N + cos g * side U (-1) α h v D F N =
      D ((b - sin b) / L) ((b + g) / L) * DT.Lean23D.switchM U b α g h y v := by
  have ht_eq := t_eq_of_root hroot
  have hw_eq := w_eq_of_angle hangle
  have ht1 : (b - (1 : ℝ) * sin b) / L = (b - sin b) / L := by ring
  have hw1 : (b + (1 : ℝ) * g) / L = (b + g) / L := by ring
  have hsin_gh : sin g * cos h + cos g * sin h = -sin (b - α) := by
    rw [← sin_add, show g + h = -(b - α) by linarith, sin_neg]
  unfold side DT.Lean23D.switchM
  rw [ht_eq, hw_eq, ht1, hw1]
  set t := (b - sin b) / L
  set w := (b + g) / L
  linear_combination
    N t w * cos g * cos h * heq7 - D t w * U * hsin_gh

/-- 在 `Touching` 下，`cos h * side(1) + cos g * side(-1) = D(t,w) * switchM`。 -/
theorem cos_mul_side_add_eq_mul_switchM
    {U b α g h y v : ℝ} {D F N : ℝ → ℝ → ℝ}
    (ht : Touching b α g h y v) :
    cos h * side U 1 b g y D F N + cos g * side U (-1) α h v D F N =
      D ((b - sin b) / L) ((b + g) / L) * DT.Lean23D.switchM U b α g h y v :=
  cos_mul_side_add_eq_mul_switchM_raw ht.root ht.angle (touching_eq7 ht)

/-- 函数版对偶比较：推出 `0 ≤ DT.Lean23D.switchM U b α g h y v`。 -/
theorem switchM_nonneg_of_side_nonneg
    {U b α g h y v : ℝ} {D F N : ℝ → ℝ → ℝ}
    (ht : Touching b α g h y v)
    (hD : 0 < D ((b - sin b) / L) ((b + g) / L))
    (hb : 0 ≤ side U 1 b g y D F N)
    (hα : 0 ≤ side U (-1) α h v D F N) :
    0 ≤ DT.Lean23D.switchM U b α g h y v := by
  have hsum : 0 ≤ cos h * side U 1 b g y D F N + cos g * side U (-1) α h v D F N :=
    add_nonneg (mul_nonneg ht.cos_right_pos.le hb) (mul_nonneg ht.cos_left_pos.le hα)
  rw [cos_mul_side_add_eq_mul_switchM ht] at hsum
  exact nonneg_of_mul_nonneg_right hsum hD

/-- 主定理（函数版）：在 `Touching`、`0 < D(t,w)` 与两侧 `side ≥ 0` 下，
推出 `F_K U (B_prof U) α h v ≤ F_K U (B_prof U) b g y`。 -/
theorem F_B_le_of_side_nonneg
    {U b α g h y v : ℝ} {D F N : ℝ → ℝ → ℝ}
    (ht : Touching b α g h y v)
    (hD : 0 < D ((b - sin b) / L) ((b + g) / L))
    (hb : 0 ≤ side U 1 b g y D F N)
    (hα : 0 ≤ side U (-1) α h v D F N) :
    F_K U (B_prof U) α h v ≤ F_K U (B_prof U) b g y :=
  (DT.Lean23D.F_B_le_iff_switchM_nonneg ht).mpr
    (switchM_nonneg_of_side_nonneg ht hD hb hα)

/-- `D = 1, N = 0`、单分离函数 `S : ℝ → ℝ → ℝ` 的特化推论。 -/
theorem F_B_le_of_separator_nonneg
    {U b α g h y v : ℝ} {S : ℝ → ℝ → ℝ}
    (ht : Touching b α g h y v)
    (hb : 0 ≤ side U 1 b g y (fun _ _ => 1) S (fun _ _ => 0))
    (hα : 0 ≤ side U (-1) α h v (fun _ _ => 1) S (fun _ _ => 0)) :
    F_K U (B_prof U) α h v ≤ F_K U (B_prof U) b g y :=
  F_B_le_of_side_nonneg ht zero_lt_one hb hα

/-- 对 `U = DT.Lean17J.UOut` 的直接实例化推论。 -/
theorem F_B_le_UOut_of_side_nonneg
    {b α g h y v : ℝ} {D F N : ℝ → ℝ → ℝ}
    (ht : Touching b α g h y v)
    (hD : 0 < D ((b - sin b) / L) ((b + g) / L))
    (hb : 0 ≤ side DT.Lean17J.UOut 1 b g y D F N)
    (hα : 0 ≤ side DT.Lean17J.UOut (-1) α h v D F N) :
    F_K DT.Lean17J.UOut (B_prof DT.Lean17J.UOut) α h v ≤
      F_K DT.Lean17J.UOut (B_prof DT.Lean17J.UOut) b g y :=
  F_B_le_of_side_nonneg ht hD hb hα

/-! ## 3. 常量版简洁引理（`d, f, n : ℝ`） -/

/-- 常量版核心恒等式。 -/
theorem cos_mul_sideConst_add_eq_mul_switchM
    {U b α g h y v d f n : ℝ}
    (ht : Touching b α g h y v) :
    cos h * sideConst U 1 b g y d f n + cos g * sideConst U (-1) α h v d f n =
      d * DT.Lean23D.switchM U b α g h y v :=
  cos_mul_side_add_eq_mul_switchM (D := fun _ _ => d) (F := fun _ _ => f) (N := fun _ _ => n) ht

/-- 常量版对偶比较：推出 `0 ≤ DT.Lean23D.switchM U b α g h y v`。 -/
theorem switchM_nonneg_of_sideConst_nonneg
    {U b α g h y v d f n : ℝ}
    (ht : Touching b α g h y v)
    (hd : 0 < d)
    (hb : 0 ≤ sideConst U 1 b g y d f n)
    (hα : 0 ≤ sideConst U (-1) α h v d f n) :
    0 ≤ DT.Lean23D.switchM U b α g h y v :=
  switchM_nonneg_of_side_nonneg (D := fun _ _ => d) (F := fun _ _ => f) (N := fun _ _ => n)
    ht hd hb hα

/-- 简洁常量版主定理：给定实数常量 `d > 0` 与 `f, n : ℝ`，
若两侧 `sideConst ≥ 0`，则 `F_K U (B_prof U) α h v ≤ F_K U (B_prof U) b g y`。 -/
theorem F_B_le_of_sideConst_nonneg
    {U b α g h y v d f n : ℝ}
    (ht : Touching b α g h y v)
    (hd : 0 < d)
    (hb : 0 ≤ sideConst U 1 b g y d f n)
    (hα : 0 ≤ sideConst U (-1) α h v d f n) :
    F_K U (B_prof U) α h v ≤ F_K U (B_prof U) b g y :=
  F_B_le_of_side_nonneg (D := fun _ _ => d) (F := fun _ _ => f) (N := fun _ _ => n)
    ht hd hb hα

/-- 逐点存在常量版：只要每个接触点存在 `d > 0` 与 `f, n : ℝ` 使两侧非负即可。 -/
theorem F_B_le_of_exists_sideConst
    {U b α g h y v : ℝ}
    (ht : Touching b α g h y v)
    (hex : ∃ d f n : ℝ, 0 < d ∧
      0 ≤ sideConst U 1 b g y d f n ∧ 0 ≤ sideConst U (-1) α h v d f n) :
    F_K U (B_prof U) α h v ≤ F_K U (B_prof U) b g y := by
  obtain ⟨d, f, n, hd, hb, hα⟩ := hex
  exact F_B_le_of_sideConst_nonneg ht hd hb hα

/-! ## 4. 与 `Switch19.BaseSwitch` 的直接接口 -/

/-- 从全局（或窗外）对偶函数条件直接推出 `BaseSwitch U X`。 -/
theorem baseSwitch_of_side_nonneg
    {U X : ℝ} {D F N : ℝ → ℝ → ℝ}
    (hside : ∀ b α g h y v : ℝ,
      Touching b α g h y v →
      b ≤ π / 2 + X →
      (b ≤ π / 2 ∨ ¬ inCentralWindow X b α g h y) →
      0 < D ((b - sin b) / L) ((b + g) / L) ∧
        0 ≤ side U 1 b g y D F N ∧
        0 ≤ side U (-1) α h v D F N) :
    BaseSwitch U X := by
  intro b α g h y v ht hb_hi hcond
  obtain ⟨hD, hb, hα⟩ := hside b α g h y v ht hb_hi hcond
  exact F_B_le_of_side_nonneg ht hD hb hα

/-- 逐点存在常量对偶条件推出 `BaseSwitch U X`。 -/
theorem baseSwitch_of_exists_sideConst
    {U X : ℝ}
    (hside : ∀ b α g h y v : ℝ,
      Touching b α g h y v →
      b ≤ π / 2 + X →
      (b ≤ π / 2 ∨ ¬ inCentralWindow X b α g h y) →
      ∃ d f n : ℝ, 0 < d ∧
        0 ≤ sideConst U 1 b g y d f n ∧
        0 ≤ sideConst U (-1) α h v d f n) :
    BaseSwitch U X := by
  intro b α g h y v ht hb_hi hcond
  exact F_B_le_of_exists_sideConst ht (hside b α g h y v ht hb_hi hcond)

/-! ## 5. 公理审计 -/

#print axioms sideConst_eq_side
#print axioms t_eq_of_root
#print axioms w_eq_of_angle
#print axioms touching_t_eq
#print axioms touching_w_eq
#print axioms cos_mul_side_add_eq_mul_switchM_raw
#print axioms cos_mul_side_add_eq_mul_switchM
#print axioms switchM_nonneg_of_side_nonneg
#print axioms F_B_le_of_side_nonneg
#print axioms F_B_le_of_separator_nonneg
#print axioms F_B_le_UOut_of_side_nonneg
#print axioms cos_mul_sideConst_add_eq_mul_switchM
#print axioms switchM_nonneg_of_sideConst_nonneg
#print axioms F_B_le_of_sideConst_nonneg
#print axioms F_B_le_of_exists_sideConst
#print axioms baseSwitch_of_side_nonneg
#print axioms baseSwitch_of_exists_sideConst

end
end DT.Lean24F
