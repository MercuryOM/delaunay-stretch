import Strict
import UpperRedTeam

/-!
# Lean15C：半径界后半——穿轴圆幂恒等式、`ab ≤ H₀²`、虚拟门与 `DiskData`/`Tile`/`StrictRun` 对接

本模块在独立命名空间 `DT.Lean15C` 下形式化 `Delaunay-revised.tex` 第 3.2 节 L110–114
半径先验界证明的后半部分（不重复峰值选取与入出法向异号）：

1. **核心欧氏几何恒等式（`AxisCrossing` 统一涵盖严格门、虚拟点门、单端触轴门、水平门）**：
   - 若圆心 `O` 距门两端点 `g true, g false` 均为 `r`，且轴交点 `C = xy c 0` 落在闭弦段
     `along (g true) (g false) t`（`t ∈ [0, 1]`）上，令 `a = dist C (g true)`, `b = dist C (g false)`，则：
     - `0 ≤ a`, `0 ≤ b`, `a + b = toll g`, `a * b = t * (1 - t) * (toll g) ^ 2`；
     - `r ^ 2 = (c - O 0) ^ 2 + (O 1) ^ 2 + a * b`；
     - `a * b ≤ (toll g / 2) ^ 2`（且等号成立当且仅当 `toll g = 0 ∨ t = 1/2`，即交点为弦中点）；
     - 若半门长 `toll g / 2 ≤ H₀`，则 `a * b ≤ H₀ ^ 2`。
   - 对 `SplitGate g`，`AxisCrossing g c` 唯一锁定 `c = atX g` 且 `0 < a, 0 < b`；
   - 对虚拟门 `pole u`，`AxisCrossing (pole u) u` 成立且 `a = b = 0, toll = 0`；
   - 对任意满足 `0 ≤ g true 1 ∧ g false 1 ≤ 0` 的门（包含全部 `DiskData` 的门），自动存在 `AxisCrossing`；
   - 给出显式反例说明 `t ∈ [0, 1]` 不可省略（弦外共线点处为 `r² = dx² + v² - ab < dx² + v² + ab`）。

2. **直接对接 `DT.Ladder.DiskData` 与 `DT.Ladder.Tile`**：
   - 证明任意 `DiskData p q` 的起止门天然满足 `0 ≤ g true 1 ∧ g false 1 ≤ 0`；
   - 由圆幂恒等式直接推出任何穿轴交点 `c` 必落于圆盘轴向截面 `[d.leftX, d.rightX]`（即便 `d.a > π/2`）；
   - 分别处理 `d.resetLeft`（左虚拟门 `pole d.leftX`）、`d.resetRight`（右虚拟门 `pole d.rightX`）
     与内部严格门/触轴门/水平门，给出紧的虚拟门半径界 `d.r ≤ D + p` 及通用非峰圆半径界
     `d.r ≤ D + p + H₀` 与 `2 * d.r ≤ 4 * D + 6 * H₀ + M₀`（直接调用 `DT.UpperRedTeam.radius_bound_any`）；
   - 提供 `Tile` 与 `Tape` 层面的直接封装定理。

3. **同步对接 `StrictRun L ss R`（逐项绑定实际 `Step` 与 `DiskData`）**：
   - 由归纳提取与 `ss` 逐项同步的 `StrictDiskEntry` 列表（`ds.map StrictDiskEntry.step = ss`），
     自动证明所有圆心严格落于 `(L, R)`、所有门交点（含首尾虚拟门 `L, R`）严格递增且落于 `[L, R]`，
     从而无需额外假设即可推出 `|c - d.x| < R - L`；
   - 对该同步链中的每个圆盘（含首末虚拟门盘与全部内部盘），导出双侧门圆幂恒等式、`ab ≤ H₀²`
     以及在峰值界前提下的统一半径界 `2 * r ≤ 4 * D + 6 * H₀ + M₀`。
-/

namespace DT.Lean15C

open Real
open scoped RealInnerProductSpace
open DT.Ladder

noncomputable section

/-! ## 第一部分：穿轴交点、圆幂恒等式与 `ab ≤ h² ≤ H₀²` -/

/-- 门 `g : Sites` 的闭弦段与横轴在 `(c, 0)` 相交（统一覆盖严格门、虚拟点门、单触轴门与水平门）。 -/
def AxisCrossing (g : Sites) (c : ℝ) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ along (g true) (g false) t = xy c 0

/-- 严格门（`SplitGate`）在 `atX g` 处存在严格内点穿轴交点。 -/
theorem axisCrossing_of_splitGate {g : Sites} (hg : SplitGate g) :
    AxisCrossing g (atX g) := by
  obtain ⟨t, ht0, ht1, heq⟩ := param (inside_axis hg)
  exact ⟨t, ht0.le, ht1.le, heq.symm⟩

/-- 严格门的穿轴交点唯一等于 `atX g`。 -/
theorem axisCrossing_unique_of_splitGate {g : Sites} {c : ℝ}
    (hg : SplitGate g) (hc : AxisCrossing g c) :
    c = atX g := by
  obtain ⟨t, _, _, heq⟩ := hc
  have hy := congrArg (fun p : P => p 1) heq
  have hx := congrArg (fun p : P => p 0) heq
  simp only [along, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, xy0, xy1] at hx hy
  have hden : g true 1 - g false 1 ≠ 0 := (sub_pos.mpr (hg.2.trans hg.1)).ne'
  unfold atX
  rw [eq_div_iff hden]
  linarith [congrArg (fun z : ℝ => (g true 0 - g false 0) * z) hy,
    congrArg (fun z : ℝ => (g true 1 - g false 1) * z) hx]

/-- 虚拟门 `pole u` 在 `u` 处存在穿轴交点（`t = 0`）。 -/
theorem axisCrossing_pole (u : ℝ) : AxisCrossing (pole u) u := by
  refine ⟨0, le_rfl, zero_le_one, ?_⟩
  apply PiLp.ext; intro i; fin_cases i <;> simp [along, pole, xy]

/-- 上端点触轴门在 `g true 0` 处存在穿轴交点（`t = 0`）。 -/
theorem axisCrossing_of_touch_top {g : Sites} (h : g true 1 = 0) :
    AxisCrossing g (g true 0) := by
  refine ⟨0, le_rfl, zero_le_one, ?_⟩
  apply PiLp.ext; intro i; fin_cases i <;> simp [along, h, xy]

/-- 下端点触轴门在 `g false 0` 处存在穿轴交点（`t = 1`）。 -/
theorem axisCrossing_of_touch_bot {g : Sites} (h : g false 1 = 0) :
    AxisCrossing g (g false 0) := by
  refine ⟨1, zero_le_one, le_rfl, ?_⟩
  apply PiLp.ext; intro i; fin_cases i <;> simp [along, h, xy]

/-- 水平门（两端点都在横轴上）上任意插值参数 `t ∈ [0, 1]` 都给出穿轴交点。 -/
theorem axisCrossing_of_horizontal {g : Sites} {t : ℝ}
    (ht : g true 1 = 0) (hb : g false 1 = 0) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    AxisCrossing g ((1 - t) * g true 0 + t * g false 0) := by
  refine ⟨t, h0, h1, ?_⟩
  apply PiLp.ext; intro i; fin_cases i <;> simp [along, ht, hb, xy]

/-- 只要 `0 ≤ g true 1 ∧ g false 1 ≤ 0`，门 `g` 必存在闭弦内穿轴交点。 -/
theorem axisCrossing_of_nonneg_nonpos {g : Sites}
    (ht : 0 ≤ g true 1) (hb : g false 1 ≤ 0) :
    ∃ c : ℝ, AxisCrossing g c := by
  rcases ht.eq_or_lt with h0 | hpos
  · exact ⟨g true 0, axisCrossing_of_touch_top h0.symm⟩
  · rcases hb.eq_or_lt with h0 | hneg
    · exact ⟨g false 0, axisCrossing_of_touch_bot h0⟩
    · exact ⟨atX g, axisCrossing_of_splitGate ⟨hpos, hneg⟩⟩

/-- 闭弦段分点长度分解：`a = t L`, `b = (1 - t) L`, `a + b = L`, `ab = t(1 - t) L²`。 -/
theorem along_chord_split (p₁ p₂ : P) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    let C := along p₁ p₂ t
    let a := dist C p₁
    let b := dist C p₂
    0 ≤ a ∧ 0 ≤ b ∧
    a = t * dist p₁ p₂ ∧
    b = (1 - t) * dist p₁ p₂ ∧
    a + b = dist p₁ p₂ ∧
    a * b = t * (1 - t) * dist p₁ p₂ ^ 2 := by
  have hdiff₁ : along p₁ p₂ t - p₁ = t • (p₂ - p₁) := by
    apply PiLp.ext; intro i; simp [along]; ring
  have hdiff₂ : along p₁ p₂ t - p₂ = (1 - t) • (p₁ - p₂) := by
    apply PiLp.ext; intro i; simp [along]; ring
  have ha_eq : dist (along p₁ p₂ t) p₁ = t * dist p₁ p₂ := by
    rw [dist_eq_norm, hdiff₁, norm_smul, Real.norm_of_nonneg h0, ← dist_eq_norm, dist_comm]
  have hb_eq : dist (along p₁ p₂ t) p₂ = (1 - t) * dist p₁ p₂ := by
    rw [dist_eq_norm, hdiff₂, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr h1), ← dist_eq_norm]
  refine ⟨dist_nonneg, dist_nonneg, ha_eq, hb_eq, ?_, ?_⟩
  · linarith
  · rw [ha_eq, hb_eq]; ring

/-- 算几不等式：`a + b = L` 给出 `a * b ≤ (L / 2) ^ 2`。 -/
theorem mul_le_half_sq_of_add {a b L : ℝ} (hsum : a + b = L) :
    a * b ≤ (L / 2) ^ 2 := by
  subst L; nlinarith [sq_nonneg (a - b)]

/-- `a * b = (L / 2) ^ 2` 当且仅当 `a = b`（即交点为弦中点）。 -/
theorem mul_eq_half_sq_iff {a b L : ℝ} (hsum : a + b = L) :
    a * b = (L / 2) ^ 2 ↔ a = b := by
  subst L
  constructor
  · intro h
    have hsq : (a - b) ^ 2 = 0 := by nlinarith
    linarith [sq_eq_zero_iff.mp hsq]
  · intro h
    nlinarith

/-- 弦分点 `ab ≤ (dist p₁ p₂ / 2)²` 取等条件：`dist p₁ p₂ = 0 ∨ t = 1/2`。 -/
theorem along_chord_mul_eq_iff (p₁ p₂ : P) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    let C := along p₁ p₂ t
    dist C p₁ * dist C p₂ = (dist p₁ p₂ / 2) ^ 2 ↔ dist p₁ p₂ = 0 ∨ t = 1 / 2 := by
  obtain ⟨_, _, ha, hb, hsum, _⟩ := along_chord_split p₁ p₂ h0 h1
  dsimp only
  rw [mul_eq_half_sq_iff hsum, ha, hb]
  constructor
  · intro h
    have hmul : (2 * t - 1) * dist p₁ p₂ = 0 := by linarith
    rcases mul_eq_zero.mp hmul with ht | hd
    · exact .inr (by linarith)
    · exact .inl hd
  · rintro (hd | ht)
    · rw [hd]; ring
    · rw [ht]; ring

/-- 核心方差恒等式：若 `O` 到 `p₁, p₂` 等距为 `r`，则任意参数 `t ∈ ℝ` 都满足
    `‖O - along p₁ p₂ t‖² = r² - t(1 - t) dist p₁ p₂²`。 -/
theorem dist_along_sq_of_equidist {O p₁ p₂ : P} {r t : ℝ}
    (h1 : dist O p₁ = r) (h2 : dist O p₂ = r) :
    dist O (along p₁ p₂ t) ^ 2 = r ^ 2 - t * (1 - t) * dist p₁ p₂ ^ 2 := by
  have hvar := variance p₁ p₂ O t
  rw [h1, h2] at hvar
  linarith

/-- 穿轴圆幂恒等式（显式参数版）：两门端点同圆且轴交点在闭弦段内，推出
    `r² = (c - O 0)² + (O 1)² + a * b`、`a + b = toll g`、`a * b ≤ (toll g / 2)²`。 -/
theorem power_identity_of_along {O : P} {g : Sites} {r c t : ℝ}
    (h1 : dist O (g true) = r) (h2 : dist O (g false) = r)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (haxis : along (g true) (g false) t = xy c 0) :
    let a := dist (xy c 0) (g true)
    let b := dist (xy c 0) (g false)
    0 ≤ a ∧ 0 ≤ b ∧
    a = t * toll g ∧
    b = (1 - t) * toll g ∧
    a + b = toll g ∧
    r ^ 2 = (c - O 0) ^ 2 + (O 1) ^ 2 + a * b ∧
    a * b ≤ (toll g / 2) ^ 2 := by
  obtain ⟨ha0, hb0, ha_eq, hb_eq, hsum, hprod⟩ := along_chord_split (g true) (g false) ht0 ht1
  have hvar := dist_along_sq_of_equidist (t := t) h1 h2
  rw [haxis] at hvar
  have hnorm : dist O (xy c 0) ^ 2 = (c - O 0) ^ 2 + (O 1) ^ 2 := by
    rw [dist_eq_norm, norm2]
    simp only [PiLp.sub_apply, xy0, xy1]
    ring
  rw [haxis] at ha0 hb0 ha_eq hb_eq hsum hprod
  refine ⟨ha0, hb0, ha_eq, hb_eq, hsum, ?_, mul_le_half_sq_of_add hsum⟩
  change dist (xy c 0) (g true) * dist (xy c 0) (g false) = t * (1 - t) * toll g ^ 2 at hprod
  change dist O (xy c 0) ^ 2 = r ^ 2 - t * (1 - t) * toll g ^ 2 at hvar
  linarith

/-- 穿轴圆幂恒等式（`AxisCrossing` 版）：直接给出 `a, b` 与 `|c - O 0|`、`|O 1|` 形式。 -/
theorem power_identity_of_axisCrossing {O : P} {g : Sites} {r c : ℝ}
    (h1 : dist O (g true) = r) (h2 : dist O (g false) = r)
    (hc : AxisCrossing g c) :
    ∃ a b : ℝ,
      0 ≤ a ∧ 0 ≤ b ∧
      a + b = toll g ∧
      r ^ 2 = |c - O 0| ^ 2 + |O 1| ^ 2 + a * b ∧
      a * b ≤ (toll g / 2) ^ 2 := by
  obtain ⟨t, ht0, ht1, haxis⟩ := hc
  obtain ⟨ha0, hb0, _, _, hsum, hpow, hle⟩ := power_identity_of_along h1 h2 ht0 ht1 haxis
  refine ⟨dist (xy c 0) (g true), dist (xy c 0) (g false), ha0, hb0, hsum, ?_, hle⟩
  rwa [sq_abs, sq_abs]

/-- 严格门（`SplitGate`）特化版：穿轴交点必为 `atX g`，且 `0 < a, 0 < b`。 -/
theorem power_identity_of_splitGate {O : P} {g : Sites} {r : ℝ}
    (h1 : dist O (g true) = r) (h2 : dist O (g false) = r)
    (hg : SplitGate g) :
    let a := dist (xy (atX g) 0) (g true)
    let b := dist (xy (atX g) 0) (g false)
    0 < a ∧ 0 < b ∧
    a + b = toll g ∧
    r ^ 2 = |atX g - O 0| ^ 2 + |O 1| ^ 2 + a * b ∧
    a * b ≤ (toll g / 2) ^ 2 := by
  obtain ⟨t, ht0, ht1, heq⟩ := param (inside_axis hg)
  have hne : 0 < toll g := by
    apply dist_pos.mpr
    intro h
    have := hg.1
    rw [h] at this
    linarith [hg.2]
  obtain ⟨_, _, ha_eq, hb_eq, hsum, hpow, hle⟩ :=
    power_identity_of_along h1 h2 ht0.le ht1.le heq.symm
  refine ⟨?_, ?_, hsum, ?_, hle⟩
  · rw [ha_eq]; exact mul_pos ht0 hne
  · rw [hb_eq]; exact mul_pos (sub_pos.mpr ht1) hne
  · rwa [sq_abs, sq_abs]

/-- 虚拟点门（`pole u`）特化版：`a = b = 0, toll = 0, r² = |u - O 0|² + |O 1|² + 0`。 -/
theorem power_identity_virtual_pole {O : P} {r u : ℝ}
    (h : dist O (xy u 0) = r) :
    toll (pole u) = 0 ∧
    (0 : ℝ) + 0 = toll (pole u) ∧
    r ^ 2 = |u - O 0| ^ 2 + |O 1| ^ 2 + 0 * 0 ∧
    (0 : ℝ) * 0 ≤ (toll (pole u) / 2) ^ 2 := by
  have htoll : toll (pole u) = 0 := by simp [toll, pole]
  have hsq : dist O (xy u 0) ^ 2 = (u - O 0) ^ 2 + (O 1) ^ 2 := by
    rw [dist_eq_norm, norm2]; simp [PiLp.sub_apply]; ring
  rw [h] at hsq
  refine ⟨htoll, by linarith, ?_, by simp [htoll]⟩
  rw [sq_abs, sq_abs]
  linarith

/-- 单端触轴门（上端在轴上）特化版：`a = 0, b = toll g, a * b = 0`。 -/
theorem power_identity_touch_top {O : P} {g : Sites} {r : ℝ}
    (h1 : dist O (g true) = r) (h2 : dist O (g false) = r)
    (htop : g true 1 = 0) :
    (0 : ℝ) + toll g = toll g ∧
    r ^ 2 = |g true 0 - O 0| ^ 2 + |O 1| ^ 2 + 0 * toll g ∧
    (0 : ℝ) * toll g ≤ (toll g / 2) ^ 2 := by
  have hc := axisCrossing_of_touch_top htop
  obtain ⟨t, ht0, ht1, haxis⟩ := hc
  have := power_identity_of_along h1 h2 ht0 ht1 haxis
  have hpt : xy (g true 0) 0 = g true := by
    apply PiLp.ext; intro i; fin_cases i <;> simp [htop, xy]
  have ha0 : dist (xy (g true 0) 0) (g true) = 0 := by rw [hpt, dist_self]
  have hb : dist (xy (g true 0) 0) (g false) = toll g := by rw [hpt]; rfl
  refine ⟨by ring, ?_, by rw [zero_mul]; exact sq_nonneg _⟩
  rw [sq_abs, sq_abs]
  have hpow := this.2.2.2.2.2.1
  rw [ha0, hb] at hpow
  exact hpow

/-- 单端触轴门（下端在轴上）特化版：`a = toll g, b = 0, a * b = 0`。 -/
theorem power_identity_touch_bot {O : P} {g : Sites} {r : ℝ}
    (h1 : dist O (g true) = r) (h2 : dist O (g false) = r)
    (hbot : g false 1 = 0) :
    toll g + (0 : ℝ) = toll g ∧
    r ^ 2 = |g false 0 - O 0| ^ 2 + |O 1| ^ 2 + toll g * 0 ∧
    toll g * (0 : ℝ) ≤ (toll g / 2) ^ 2 := by
  have hc := axisCrossing_of_touch_bot hbot
  obtain ⟨t, ht0, ht1, haxis⟩ := hc
  have := power_identity_of_along h1 h2 ht0 ht1 haxis
  have hpt : xy (g false 0) 0 = g false := by
    apply PiLp.ext; intro i; fin_cases i <;> simp [hbot, xy]
  have hb0 : dist (xy (g false 0) 0) (g false) = 0 := by rw [hpt, dist_self]
  have ha : dist (xy (g false 0) 0) (g true) = toll g := by rw [hpt, dist_comm]; rfl
  refine ⟨by ring, ?_, by rw [mul_zero]; exact sq_nonneg _⟩
  rw [sq_abs, sq_abs]
  have hpow := this.2.2.2.2.2.1
  rw [ha, hb0] at hpow
  exact hpow

/-- 水平门（两端点都在轴上）中点特化：`t = 1/2` 时 `a = b = toll g / 2` 且 `ab = (toll g / 2)²` 取等。 -/
theorem power_identity_horizontal_mid {O : P} {g : Sites} {r : ℝ}
    (h1 : dist O (g true) = r) (h2 : dist O (g false) = r)
    (htop : g true 1 = 0) (hbot : g false 1 = 0) :
    let c := (g true 0 + g false 0) / 2
    let h := toll g / 2
    h + h = toll g ∧
    r ^ 2 = |c - O 0| ^ 2 + |O 1| ^ 2 + h * h ∧
    h * h = (toll g / 2) ^ 2 := by
  have haxis : along (g true) (g false) (1 / 2) = xy ((g true 0 + g false 0) / 2) 0 := by
    apply PiLp.ext; intro i; fin_cases i <;> simp [along, htop, hbot, xy]; ring
  have hP := power_identity_of_along h1 h2 (by norm_num) (by norm_num) haxis
  have ha : dist (xy ((g true 0 + g false 0) / 2) 0) (g true) = toll g / 2 := by
    linarith [hP.2.2.1]
  have hb : dist (xy ((g true 0 + g false 0) / 2) 0) (g false) = toll g / 2 := by
    linarith [hP.2.2.2.1]
  refine ⟨by ring, ?_, by ring⟩
  rw [sq_abs, sq_abs]
  have hpow := hP.2.2.2.2.2.1
  rw [ha, hb] at hpow
  exact hpow

/-- 任意非峰圆半径界（对接 `DT.UpperRedTeam.radius_bound_any`）：
    由 `AxisCrossing g c`、`|c - O 0| ≤ D`、`|O 1| ≤ p`、`toll g / 2 ≤ H₀`
    与峰值界 `2p ≤ 2D + 4H₀ + M₀`，导出 `r ≤ D + p + H₀` 与 `2r ≤ 4D + 6H₀ + M₀`。 -/
theorem nonpeak_radius_bound_of_axisCrossing {D H₀ M₀ p r c : ℝ} {O : P} {g : Sites}
    (hD : 0 ≤ D) (hH : 0 ≤ H₀) (hp : 0 ≤ p)
    (hpeak : 2 * p ≤ 2 * D + 4 * H₀ + M₀)
    (h1 : dist O (g true) = r) (h2 : dist O (g false) = r)
    (hc : AxisCrossing g c)
    (hdx : |c - O 0| ≤ D)
    (hv : |O 1| ≤ p)
    (hh : toll g / 2 ≤ H₀) :
    r ≤ D + p + H₀ ∧ 2 * r ≤ 4 * D + 6 * H₀ + M₀ := by
  obtain ⟨a, b, ha, hb, hsum, hpow, hle⟩ := power_identity_of_axisCrossing h1 h2 hc
  have h2r : 2 * r ≤ 4 * D + 6 * H₀ + M₀ :=
    DT.UpperRedTeam.radius_bound_any hD hH hp hpeak
      (abs_nonneg _) hdx (abs_nonneg _) hv ha hb (by linarith) hpow
  have hsq : r ^ 2 ≤ (D + p + H₀) ^ 2 := by
    have hab_le : a * b ≤ H₀ ^ 2 := le_trans hle (by nlinarith)
    have hdx_sq : |c - O 0| ^ 2 ≤ D ^ 2 := by nlinarith [abs_nonneg (c - O 0)]
    have hv_sq : |O 1| ^ 2 ≤ p ^ 2 := by nlinarith [abs_nonneg (O 1)]
    nlinarith
  exact ⟨by nlinarith, h2r⟩

/-- 虚拟门（`a = b = 0`）处更紧的半径界：`r ≤ D + p`。 -/
theorem radius_le_of_virtual_pole {D p r u : ℝ} {O : P}
    (hD : 0 ≤ D) (hp : 0 ≤ p)
    (h : dist O (xy u 0) = r)
    (hdx : |u - O 0| ≤ D)
    (hv : |O 1| ≤ p) :
    r ≤ D + p := by
  obtain ⟨_, _, hpow, _⟩ := power_identity_virtual_pole h
  have hsq : r ^ 2 ≤ (D + p) ^ 2 := by
    have hdx_sq : |u - O 0| ^ 2 ≤ D ^ 2 := by nlinarith [abs_nonneg (u - O 0)]
    have hv_sq : |O 1| ^ 2 ≤ p ^ 2 := by nlinarith [abs_nonneg (O 1)]
    nlinarith
  nlinarith

/-! ## 第二部分：对接实际 `DT.Ladder.DiskData`、`Tile` 与 `Tape` -/

/-- 任何 `DiskData` 的圆弧端点纵坐标恒满足上弧非负、下弧非正。 -/
theorem xyArc_y_sign {x r a t : ℝ} {i : Bool}
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : a ≤ π)
    (hlo : -radian a i ≤ t) (hhi : t ≤ radian a i) :
    if i then 0 ≤ xyArc x r a i t 1 else xyArc x r a i t 1 ≤ 0 := by
  have hw : radian a i ≤ π := by cases i <;> simp [radian] <;> linarith
  have hcos : 0 ≤ cos t - cos (radian a i) := by
    rw [← cos_abs t]
    exact sub_nonneg.mpr (cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hw (abs_le.mpr ⟨hlo, hhi⟩))
  cases i
  · simp only [Bool.false_eq_true, ↓reduceIte, xyArc, xy1]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hcos
  · simp only [↓reduceIte, xyArc, xy1, one_mul]
    exact mul_nonneg hr hcos

/-- 任意 `DiskData p q` 的起止门天然满足 `0 ≤ g true 1 ∧ g false 1 ≤ 0`（无须 `SplitGate`）。 -/
theorem diskData_gate_signs {p q : Sites} (d : DiskData p q) :
    (0 ≤ p true 1 ∧ p false 1 ≤ 0) ∧ (0 ≤ q true 1 ∧ q false 1 ≤ 0) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [d.start true]
    exact xyArc_y_sign d.hr d.ha d.bound (d.lo true) ((d.order true).trans (d.hi true))
  · rw [d.start false]
    exact xyArc_y_sign d.hr d.ha d.bound (d.lo false) ((d.order false).trans (d.hi false))
  · rw [d.stop true]
    exact xyArc_y_sign d.hr d.ha d.bound ((d.lo true).trans (d.order true)) (d.hi true)
  · rw [d.stop false]
    exact xyArc_y_sign d.hr d.ha d.bound ((d.lo false).trans (d.order false)) (d.hi false)

/-- 任意 `DiskData` 的入口门必存在闭弦内穿轴交点。 -/
theorem diskData_axisCrossing_start {p q : Sites} (d : DiskData p q) :
    ∃ c : ℝ, AxisCrossing p c :=
  axisCrossing_of_nonneg_nonpos (diskData_gate_signs d).1.1 (diskData_gate_signs d).1.2

/-- 任意 `DiskData` 的出口门必存在闭弦内穿轴交点。 -/
theorem diskData_axisCrossing_stop {p q : Sites} (d : DiskData p q) :
    ∃ c : ℝ, AxisCrossing q c :=
  axisCrossing_of_nonneg_nonpos (diskData_gate_signs d).2.1 (diskData_gate_signs d).2.2

/-- 由圆幂恒等式直接推出：任何同圆门弦的轴交点 `c` 必落于轴向截面 `[d.leftX, d.rightX]`
    （即使 `d.a > π/2` 或 `d.r = 0, d.a ∈ {0, π}` 仍成立！）。 -/
theorem diskData_crossing_in_section {p q g : Sites} (d : DiskData p q) {c : ℝ}
    (h1 : dist d.ctr (g true) = d.r) (h2 : dist d.ctr (g false) = d.r)
    (hc : AxisCrossing g c) :
    d.leftX ≤ c ∧ c ≤ d.rightX := by
  obtain ⟨a, b, ha, hb, _, hpow, _⟩ := power_identity_of_axisCrossing h1 h2 hc
  have hctr0 : d.ctr 0 = d.x := rfl
  have hctr1 : d.ctr 1 = -d.r * cos d.a := rfl
  rw [hctr0, hctr1, sq_abs, sq_abs] at hpow
  have hsq : |c - d.x| ^ 2 ≤ (d.r * sin d.a) ^ 2 := by
    rw [sq_abs]
    nlinarith [mul_nonneg ha hb, sin_sq_add_cos_sq d.a]
  have hsin_nn : 0 ≤ d.r * sin d.a :=
    mul_nonneg d.hr (sin_nonneg_of_nonneg_of_le_pi d.ha d.bound)
  have habs : |c - d.x| ≤ d.r * sin d.a := by nlinarith [abs_nonneg (c - d.x)]
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs
  exact ⟨by unfold DiskData.leftX; linarith, by unfold DiskData.rightX; linarith⟩

/-- 任意 `DiskData p q` 入口门的圆幂恒等式、`ab ≤ (toll p / 2)²` 与截面归属。 -/
theorem diskData_power_start {p q : Sites} (d : DiskData p q) {c : ℝ}
    (hc : AxisCrossing p c) :
    ∃ a b : ℝ,
      0 ≤ a ∧ 0 ≤ b ∧
      a + b = toll p ∧
      d.r ^ 2 = |c - d.x| ^ 2 + |d.ctr 1| ^ 2 + a * b ∧
      a * b ≤ (toll p / 2) ^ 2 ∧
      d.leftX ≤ c ∧ c ≤ d.rightX := by
  obtain ⟨a, b, ha, hb, hsum, hpow, hle⟩ :=
    power_identity_of_axisCrossing (d.center_start true) (d.center_start false) hc
  have hsec := diskData_crossing_in_section d (d.center_start true) (d.center_start false) hc
  exact ⟨a, b, ha, hb, hsum, hpow, hle, hsec.1, hsec.2⟩

/-- 任意 `DiskData p q` 出口门的圆幂恒等式、`ab ≤ (toll q / 2)²` 与截面归属。 -/
theorem diskData_power_stop {p q : Sites} (d : DiskData p q) {c : ℝ}
    (hc : AxisCrossing q c) :
    ∃ a b : ℝ,
      0 ≤ a ∧ 0 ≤ b ∧
      a + b = toll q ∧
      d.r ^ 2 = |c - d.x| ^ 2 + |d.ctr 1| ^ 2 + a * b ∧
      a * b ≤ (toll q / 2) ^ 2 ∧
      d.leftX ≤ c ∧ c ≤ d.rightX := by
  obtain ⟨a, b, ha, hb, hsum, hpow, hle⟩ :=
    power_identity_of_axisCrossing (d.center_stop true) (d.center_stop false) hc
  have hsec := diskData_crossing_in_section d (d.center_stop true) (d.center_stop false) hc
  exact ⟨a, b, ha, hb, hsum, hpow, hle, hsec.1, hsec.2⟩

/-- `DiskData` 在严格入口门（`SplitGate p`）下的精确圆幂恒等式。 -/
theorem diskData_power_start_split {p q : Sites} (d : DiskData p q) (hp : SplitGate p) :
    let a := dist (xy (atX p) 0) (p true)
    let b := dist (xy (atX p) 0) (p false)
    0 < a ∧ 0 < b ∧
    a + b = toll p ∧
    d.r ^ 2 = |atX p - d.x| ^ 2 + |d.ctr 1| ^ 2 + a * b ∧
    a * b ≤ (toll p / 2) ^ 2 ∧
    d.leftX < atX p ∧ atX p < d.rightX := by
  have hP := power_identity_of_splitGate (d.center_start true) (d.center_start false) hp
  have hb := inside_circle d.x d.r d.a d.hr d.ha d.bound hp d.center_start
  exact ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2, hb.1, hb.2⟩

/-- `DiskData` 在严格出口门（`SplitGate q`）下的精确圆幂恒等式。 -/
theorem diskData_power_stop_split {p q : Sites} (d : DiskData p q) (hq : SplitGate q) :
    let a := dist (xy (atX q) 0) (q true)
    let b := dist (xy (atX q) 0) (q false)
    0 < a ∧ 0 < b ∧
    a + b = toll q ∧
    d.r ^ 2 = |atX q - d.x| ^ 2 + |d.ctr 1| ^ 2 + a * b ∧
    a * b ≤ (toll q / 2) ^ 2 ∧
    d.leftX < atX q ∧ atX q < d.rightX := by
  have hP := power_identity_of_splitGate (d.center_stop true) (d.center_stop false) hq
  have hb := inside_circle d.x d.r d.a d.hr d.ha d.bound hq d.center_stop
  exact ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2, hb.1, hb.2⟩

/-- `resetLeft` 保持圆心、半径、半角及左右轴交点完全不变。 -/
theorem diskData_resetLeft_geom {p q : Sites} (d : DiskData p q) :
    d.resetLeft.x = d.x ∧ d.resetLeft.r = d.r ∧ d.resetLeft.a = d.a ∧
    d.resetLeft.ctr = d.ctr ∧ d.resetLeft.leftX = d.leftX ∧ d.resetLeft.rightX = d.rightX := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `resetRight` 保持圆心、半径、半角及左右轴交点完全不变。 -/
theorem diskData_resetRight_geom {p q : Sites} (d : DiskData p q) :
    d.resetRight.x = d.x ∧ d.resetRight.r = d.r ∧ d.resetRight.a = d.a ∧
    d.resetRight.ctr = d.ctr ∧ d.resetRight.leftX = d.leftX ∧ d.resetRight.rightX = d.rightX := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 左虚拟门（`d.resetLeft` 入口门 `pole d.leftX`）的圆幂恒等式与 `ab = 0`。 -/
theorem diskData_power_resetLeft_virtual {p q : Sites} (d : DiskData p q) :
    AxisCrossing (pole d.leftX) d.leftX ∧
    toll (pole d.leftX) = 0 ∧
    d.resetLeft.r ^ 2 = |d.leftX - d.resetLeft.x| ^ 2 + |d.resetLeft.ctr 1| ^ 2 + 0 * 0 ∧
    (0 : ℝ) * 0 ≤ (toll (pole d.leftX) / 2) ^ 2 := by
  have h := power_identity_virtual_pole (d.resetLeft.center_start true)
  exact ⟨axisCrossing_pole d.leftX, h.1, h.2.2.1, h.2.2.2⟩

/-- 右虚拟门（`d.resetRight` 出口门 `pole d.rightX`）的圆幂恒等式与 `ab = 0`。 -/
theorem diskData_power_resetRight_virtual {p q : Sites} (d : DiskData p q) :
    AxisCrossing (pole d.rightX) d.rightX ∧
    toll (pole d.rightX) = 0 ∧
    d.resetRight.r ^ 2 = |d.rightX - d.resetRight.x| ^ 2 + |d.resetRight.ctr 1| ^ 2 + 0 * 0 ∧
    (0 : ℝ) * 0 ≤ (toll (pole d.rightX) / 2) ^ 2 := by
  have h := power_identity_virtual_pole (d.resetRight.center_stop true)
  exact ⟨axisCrossing_pole d.rightX, h.1, h.2.2.1, h.2.2.2⟩

/-- 左虚拟门紧半径界：`d.r ≤ D + p`。 -/
theorem diskData_radius_le_of_virtual_left {p q : Sites} (d : DiskData p q) {D hp_bd : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ hp_bd) (hdx : |d.leftX - d.x| ≤ D) (hv : |d.ctr 1| ≤ hp_bd) :
    d.r ≤ D + hp_bd :=
  radius_le_of_virtual_pole hD hp (d.resetLeft.center_start true) hdx hv

/-- 右虚拟门紧半径界：`d.r ≤ D + p`。 -/
theorem diskData_radius_le_of_virtual_right {p q : Sites} (d : DiskData p q) {D hp_bd : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ hp_bd) (hdx : |d.rightX - d.x| ≤ D) (hv : |d.ctr 1| ≤ hp_bd) :
    d.r ≤ D + hp_bd :=
  radius_le_of_virtual_pole hD hp (d.resetRight.center_stop true) hdx hv

/-- 任意 `DiskData` 由入口门穿轴交点导出非峰圆半径界。 -/
theorem diskData_radius_bound_of_start {p q : Sites} (d : DiskData p q)
    {D H₀ M₀ hp_bd c : ℝ}
    (hD : 0 ≤ D) (hH : 0 ≤ H₀) (hp : 0 ≤ hp_bd)
    (hpeak : 2 * hp_bd ≤ 2 * D + 4 * H₀ + M₀)
    (hc : AxisCrossing p c)
    (hdx : |c - d.x| ≤ D)
    (hv : |d.ctr 1| ≤ hp_bd)
    (hh : toll p / 2 ≤ H₀) :
    d.r ≤ D + hp_bd + H₀ ∧ 2 * d.r ≤ 4 * D + 6 * H₀ + M₀ :=
  nonpeak_radius_bound_of_axisCrossing hD hH hp hpeak
    (d.center_start true) (d.center_start false) hc hdx hv hh

/-- 任意 `DiskData` 由出口门穿轴交点导出非峰圆半径界。 -/
theorem diskData_radius_bound_of_stop {p q : Sites} (d : DiskData p q)
    {D H₀ M₀ hp_bd c : ℝ}
    (hD : 0 ≤ D) (hH : 0 ≤ H₀) (hp : 0 ≤ hp_bd)
    (hpeak : 2 * hp_bd ≤ 2 * D + 4 * H₀ + M₀)
    (hc : AxisCrossing q c)
    (hdx : |c - d.x| ≤ D)
    (hv : |d.ctr 1| ≤ hp_bd)
    (hh : toll q / 2 ≤ H₀) :
    d.r ≤ D + hp_bd + H₀ ∧ 2 * d.r ≤ 4 * D + 6 * H₀ + M₀ :=
  nonpeak_radius_bound_of_axisCrossing hD hH hp hpeak
    (d.center_stop true) (d.center_stop false) hc hdx hv hh

/-- 对接 `DT.Ladder.Tile`：入口门圆幂恒等式与截面归属。 -/
theorem tile_power_src (t : Tile) {c : ℝ} (hc : AxisCrossing t.src.pt c) :
    ∃ a b : ℝ,
      0 ≤ a ∧ 0 ≤ b ∧
      a + b = toll t.src.pt ∧
      t.d.r ^ 2 = |c - t.d.x| ^ 2 + |t.d.ctr 1| ^ 2 + a * b ∧
      a * b ≤ (toll t.src.pt / 2) ^ 2 ∧
      t.d.leftX ≤ c ∧ c ≤ t.d.rightX :=
  diskData_power_start t.d hc

/-- 对接 `DT.Ladder.Tile`：出口门圆幂恒等式与截面归属。 -/
theorem tile_power_dst (t : Tile) {c : ℝ} (hc : AxisCrossing t.dst.pt c) :
    ∃ a b : ℝ,
      0 ≤ a ∧ 0 ≤ b ∧
      a + b = toll t.dst.pt ∧
      t.d.r ^ 2 = |c - t.d.x| ^ 2 + |t.d.ctr 1| ^ 2 + a * b ∧
      a * b ≤ (toll t.dst.pt / 2) ^ 2 ∧
      t.d.leftX ≤ c ∧ c ≤ t.d.rightX :=
  diskData_power_stop t.d hc

/-- 对接 `DT.Ladder.Tile`：由入口门导出非峰圆半径界。 -/
theorem tile_radius_bound_of_src (t : Tile) {D H₀ M₀ hp_bd c : ℝ}
    (hD : 0 ≤ D) (hH : 0 ≤ H₀) (hp : 0 ≤ hp_bd)
    (hpeak : 2 * hp_bd ≤ 2 * D + 4 * H₀ + M₀)
    (hc : AxisCrossing t.src.pt c)
    (hdx : |c - t.d.x| ≤ D) (hv : |t.d.ctr 1| ≤ hp_bd)
    (hh : toll t.src.pt / 2 ≤ H₀) :
    t.d.r ≤ D + hp_bd + H₀ ∧ 2 * t.d.r ≤ 4 * D + 6 * H₀ + M₀ :=
  diskData_radius_bound_of_start t.d hD hH hp hpeak hc hdx hv hh

/-- 对接 `DT.Ladder.Tile`：由出口门导出非峰圆半径界。 -/
theorem tile_radius_bound_of_dst (t : Tile) {D H₀ M₀ hp_bd c : ℝ}
    (hD : 0 ≤ D) (hH : 0 ≤ H₀) (hp : 0 ≤ hp_bd)
    (hpeak : 2 * hp_bd ≤ 2 * D + 4 * H₀ + M₀)
    (hc : AxisCrossing t.dst.pt c)
    (hdx : |c - t.d.x| ≤ D) (hv : |t.d.ctr 1| ≤ hp_bd)
    (hh : toll t.dst.pt / 2 ≤ H₀) :
    t.d.r ≤ D + hp_bd + H₀ ∧ 2 * t.d.r ≤ 4 * D + 6 * H₀ + M₀ :=
  diskData_radius_bound_of_stop t.d hD hH hp hpeak hc hdx hv hh

/-- 整条 `DT.Ladder.Tape` 上每个 `Tile` 的统一非峰圆半径界：
    只要每个圆心与某个入射门穿轴交点落于 `[L, R]`、中心高度 `≤ hp_bd`、该门半弦长 `≤ H₀`，
    即得所有盘满足 `r ≤ (R - L) + hp_bd + H₀` 且 `2r ≤ 4(R - L) + 6H₀ + M₀`。 -/
theorem tape_radius_bound {mode : Bool} {xs : List Tile} {u v : Port}
    {L R H₀ M₀ hp_bd : ℝ}
    (_hTape : Tape mode xs u v)
    (hLR : L ≤ R) (hH : 0 ≤ H₀) (hp : 0 ≤ hp_bd)
    (hpeak : 2 * hp_bd ≤ 2 * (R - L) + 4 * H₀ + M₀)
    (hcenter : ∀ t ∈ xs, L ≤ t.d.x ∧ t.d.x ≤ R)
    (hheight : ∀ t ∈ xs, |t.d.ctr 1| ≤ hp_bd)
    (hgate : ∀ t ∈ xs,
      (∃ c, L ≤ c ∧ c ≤ R ∧ AxisCrossing t.src.pt c ∧ toll t.src.pt / 2 ≤ H₀) ∨
      (∃ c, L ≤ c ∧ c ≤ R ∧ AxisCrossing t.dst.pt c ∧ toll t.dst.pt / 2 ≤ H₀)) :
    ∀ t ∈ xs,
      t.d.r ≤ (R - L) + hp_bd + H₀ ∧ 2 * t.d.r ≤ 4 * (R - L) + 6 * H₀ + M₀ := by
  intro t ht
  obtain ⟨hLx, hxR⟩ := hcenter t ht
  have hv := hheight t ht
  have hdx_bound {c : ℝ} (hLc : L ≤ c) (hcR : c ≤ R) : |c - t.d.x| ≤ R - L :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rcases hgate t ht with ⟨c, hLc, hcR, hc, hh⟩ | ⟨c, hLc, hcR, hc, hh⟩
  · exact tile_radius_bound_of_src t (sub_nonneg.mpr hLR) hH hp hpeak hc (hdx_bound hLc hcR) hv hh
  · exact tile_radius_bound_of_dst t (sub_nonneg.mpr hLR) hH hp hpeak hc (hdx_bound hLc hcR) hv hh

/-! ## 第三部分：同步对接 `StrictRun L ss R`（含首尾虚拟门自动放电） -/

/-- 与 `StrictRun` / `StrictTail` 的实际 `Step` 逐项绑定的圆盘记录。 -/
structure StrictDiskEntry where
  p : Sites
  q : Sites
  d : DiskData p q
  step : Step
  c_in : ℝ
  c_out : ℝ
  virtL : Bool
  virtR : Bool
  hstep : step = d.cost
  hcross_in : AxisCrossing p c_in
  hcross_out : AxisCrossing q c_out
  hvirtL : virtL = true → p = pole d.leftX ∧ c_in = d.leftX
  hvirtR : virtR = true → q = pole d.rightX ∧ c_out = d.rightX
  hstrictL : virtL = false → SplitGate p ∧ c_in = atX p
  hstrictR : virtR = false → SplitGate q ∧ c_out = atX q

/-- 严格出口门蕴含 `0 < r` 与 `0 < a < π`，故 `d.leftX < d.x`。 -/
theorem leftX_lt_x_of_split {p q : Sites} (d : DiskData p q) (hq : SplitGate q) :
    d.leftX < d.x := by
  have hr : 0 < d.r := by
    rcases d.hr.eq_or_lt with h0 | hlt
    · have hy := hq.1; rw [d.stop true] at hy; simp [xyArc, ← h0] at hy
    · exact hlt
  have ha : 0 < d.a := by
    rcases d.ha.eq_or_lt with h0 | hlt
    · have hv_lo := (d.lo true).trans (d.order true)
      have hv_hi := d.hi true
      simp [radian, ← h0] at hv_lo hv_hi
      have hv : d.v true = 0 := le_antisymm hv_hi hv_lo
      have hy := hq.1; rw [d.stop true] at hy; simp [xyArc, radian, ← h0, hv] at hy
    · exact hlt
  have hapi : d.a < π := by
    rcases d.bound.eq_or_lt with hpi | hlt
    · have hv_lo := (d.lo false).trans (d.order false)
      have hv_hi := d.hi false
      simp [radian, hpi] at hv_lo hv_hi
      have hv : d.v false = 0 := le_antisymm hv_hi hv_lo
      have hy := hq.2; rw [d.stop false] at hy; simp [xyArc, radian, hpi, hv] at hy
    · exact hlt
  unfold DiskData.leftX
  linarith [mul_pos hr (sin_pos_of_pos_of_lt_pi ha hapi)]

/-- 严格入口门蕴含 `0 < r` 与 `0 < a < π`，故 `d.x < d.rightX`。 -/
theorem x_lt_rightX_of_split {p q : Sites} (d : DiskData p q) (hp : SplitGate p) :
    d.x < d.rightX := by
  have hr : 0 < d.r := by
    rcases d.hr.eq_or_lt with h0 | hlt
    · have hy := hp.1; rw [d.start true] at hy; simp [xyArc, ← h0] at hy
    · exact hlt
  have ha : 0 < d.a := by
    rcases d.ha.eq_or_lt with h0 | hlt
    · have hu_lo := d.lo true
      have hu_hi := (d.order true).trans (d.hi true)
      simp [radian, ← h0] at hu_lo hu_hi
      have hu : d.u true = 0 := le_antisymm hu_hi hu_lo
      have hy := hp.1; rw [d.start true] at hy; simp [xyArc, radian, ← h0, hu] at hy
    · exact hlt
  have hapi : d.a < π := by
    rcases d.bound.eq_or_lt with hpi | hlt
    · have hu_lo := d.lo false
      have hu_hi := (d.order false).trans (d.hi false)
      simp [radian, hpi] at hu_lo hu_hi
      have hu : d.u false = 0 := le_antisymm hu_hi hu_lo
      have hy := hp.2; rw [d.start false] at hy; simp [xyArc, radian, hpi, hu] at hy
    · exact hlt
  unfold DiskData.rightX
  linarith [mul_pos hr (sin_pos_of_pos_of_lt_pi ha hapi)]

/-- 从 `StrictTail x p ss R`（`SplitGate p`）提取与 `ss` 逐项同步的圆盘记录列表，
    并同时证出所有圆心落在 `(x, R)`、所有穿轴交点落在 `[atX p, R]`。 -/
theorem strictTail_extract_entries {x R : ℝ} {p : Sites} {ss : List Step}
    (hp : SplitGate p) (ht : StrictTail x p ss R) :
    ∃ (ds : List StrictDiskEntry) (hlen : 1 ≤ ds.length),
      ds.map StrictDiskEntry.step = ss ∧
      (∀ e ∈ ds, x < e.d.x ∧ e.d.x < R) ∧
      (∀ e ∈ ds, atX p ≤ e.c_in ∧ e.c_in < e.c_out ∧ e.c_out ≤ R) ∧
      (∀ e ∈ ds, e.virtL = false) ∧
      (ds[ds.length - 1]'(by omega)).virtR = true := by
  induction ht with
  | @last x' p' q' d hxd hpx =>
    have hxR : d.x < d.rightX := x_lt_rightX_of_split d hp
    let e : StrictDiskEntry := {
      p := p'
      q := pole d.rightX
      d := d.resetRight
      step := d.resetRight.cost
      c_in := atX p'
      c_out := d.rightX
      virtL := false
      virtR := true
      hstep := rfl
      hcross_in := axisCrossing_of_splitGate hp
      hcross_out := axisCrossing_pole d.rightX
      hvirtL := by simp
      hvirtR := fun _ => ⟨rfl, rfl⟩
      hstrictL := fun _ => ⟨hp, rfl⟩
      hstrictR := by simp
    }
    refine ⟨[e], by simp, rfl, ?_, ?_, ?_, rfl⟩
    · intro z hz; rw [List.mem_singleton.mp hz]; exact ⟨hxd, hxR⟩
    · intro z hz; rw [List.mem_singleton.mp hz]; exact ⟨le_rfl, hpx, le_rfl⟩
    · intro z hz; rw [List.mem_singleton.mp hz]
  | @next x' v p' q' ss' d hxd hq hpq _ ih =>
    obtain ⟨ds, hlen, hmap, hxs, hcs, hvL, hvR⟩ := ih hq
    have hx_lt_v : d.x < v := by
      have h0 := hxs (ds[0]'(by omega)) (List.getElem_mem (by omega))
      exact h0.1.trans h0.2
    have hq_le_v : atX q' ≤ v := by
      have h0 := hcs (ds[0]'(by omega)) (List.getElem_mem (by omega))
      exact h0.1.trans (h0.2.1.le.trans h0.2.2)
    let e : StrictDiskEntry := {
      p := p'
      q := q'
      d := d
      step := d.cost
      c_in := atX p'
      c_out := atX q'
      virtL := false
      virtR := false
      hstep := rfl
      hcross_in := axisCrossing_of_splitGate hp
      hcross_out := axisCrossing_of_splitGate hq
      hvirtL := by simp
      hvirtR := by simp
      hstrictL := fun _ => ⟨hp, rfl⟩
      hstrictR := fun _ => ⟨hq, rfl⟩
    }
    refine ⟨e :: ds, by simp, by simp [e, hmap], ?_, ?_, ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨hxd, hx_lt_v⟩
      · obtain ⟨h1, h2⟩ := hxs z hmem
        exact ⟨hxd.trans h1, h2⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨le_rfl, hpq, hq_le_v⟩
      · obtain ⟨h1, h2, h3⟩ := hcs z hmem
        exact ⟨hpq.le.trans h1, h2, h3⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hmem
      · rfl
      · exact hvL z hmem
    · have hlast : (e :: ds)[(e :: ds).length - 1]'(by simp) = ds[ds.length - 1]'(by omega) := by
        cases ds with
        | nil => simp at hlen
        | cons _ _ => simp
      rw [hlast]; exact hvR

/-- 主同步提取定理：从任意 `StrictRun L ss R` 提取逐项绑定 `ss` 的圆盘记录列表 `ds`，
    首盘左门为左虚拟门 `pole L`、末盘右门为右虚拟门 `pole R`、全部内部门均为 `SplitGate`，
    且自动证得每个圆心 `d.x ∈ (L, R)`、每个门交点 `c_in < c_out` 且落在 `[L, R]`。 -/
theorem strictRun_extract_entries {L R : ℝ} {ss : List Step} (h : StrictRun L ss R) :
    ∃ (ds : List StrictDiskEntry) (hlen : 2 ≤ ds.length),
      ds.map StrictDiskEntry.step = ss ∧
      (∀ e ∈ ds, L < e.d.x ∧ e.d.x < R) ∧
      (∀ e ∈ ds, L ≤ e.c_in ∧ e.c_in < e.c_out ∧ e.c_out ≤ R) ∧
      (ds[0]'(by omega)).virtL = true ∧
      (ds[ds.length - 1]'(by omega)).virtR = true := by
  cases h with
  | @first _ p q ss' d hq hlx htail =>
    obtain ⟨ds, hlen, hmap, hxs, hcs, _, hvR⟩ := strictTail_extract_entries hq htail
    have hL_lt_x : d.leftX < d.x := leftX_lt_x_of_split d hq
    have hx_lt_R : d.x < R := by
      have h0 := hxs (ds[0]'(by omega)) (List.getElem_mem (by omega))
      exact h0.1.trans h0.2
    have hq_le_R : atX q ≤ R := by
      have h0 := hcs (ds[0]'(by omega)) (List.getElem_mem (by omega))
      exact h0.1.trans (h0.2.1.le.trans h0.2.2)
    let e0 : StrictDiskEntry := {
      p := pole d.leftX
      q := q
      d := d.resetLeft
      step := d.resetLeft.cost
      c_in := d.leftX
      c_out := atX q
      virtL := true
      virtR := false
      hstep := rfl
      hcross_in := axisCrossing_pole d.leftX
      hcross_out := axisCrossing_of_splitGate hq
      hvirtL := fun _ => ⟨rfl, rfl⟩
      hvirtR := by simp
      hstrictL := by simp
      hstrictR := fun _ => ⟨hq, rfl⟩
    }
    refine ⟨e0 :: ds, by simp; omega, by simp [e0, hmap], ?_, ?_, rfl, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨hL_lt_x, hx_lt_R⟩
      · obtain ⟨h1, h2⟩ := hxs z hmem
        exact ⟨hL_lt_x.trans h1, h2⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨le_rfl, hlx, hq_le_R⟩
      · obtain ⟨h1, h2, h3⟩ := hcs z hmem
        exact ⟨hlx.le.trans h1, h2, h3⟩
    · have hlast : (e0 :: ds)[(e0 :: ds).length - 1]'(by simp) = ds[ds.length - 1]'(by omega) := by
        cases ds with
        | nil => simp at hlen
        | cons _ _ => simp
      rw [hlast]; exact hvR

/-- 主定理（`StrictRun` 半径界后半，逐项绑定实际圆盘与 `ss`）：
    对任意 `StrictRun L ss R`，令 `D = R - L`。提取的同步圆盘链 `ds` 满足：
    1. `ds.map StrictDiskEntry.step = ss` 且 `2 ≤ ds.length`；
    2. 对每个圆盘 `e ∈ ds`，左右两门均满足圆幂恒等式
       `e.d.r² = |c - e.d.x|² + |e.d.ctr 1|² + a * b`，`a + b = toll g`，`a * b ≤ (toll g / 2)²`，
       `e.d.leftX ≤ c ≤ e.d.rightX`，且自动有 `|c - e.d.x| < D`；
    3. 首盘左虚拟门与末盘右虚拟门处 `a = b = 0`、`toll = 0` 且 `e.d.r ≤ D + hp_bd`；
    4. 若每个圆心满足 `|e.d.ctr 1| ≤ hp_bd`、半门长 `≤ H₀` 且峰值界 `2 * hp_bd ≤ 2 * D + 4 * H₀ + M₀`，
       则每个圆盘（含所有非峰圆）满足 `e.d.r ≤ D + hp_bd + H₀` 与 `2 * e.d.r ≤ 4 * D + 6 * H₀ + M₀`。 -/
theorem strictRun_nonpeak_power_and_bound {L R H₀ M₀ hp_bd : ℝ} {ss : List Step}
    (h : StrictRun L ss R)
    (hH : 0 ≤ H₀) (hp : 0 ≤ hp_bd)
    (hpeak : 2 * hp_bd ≤ 2 * (R - L) + 4 * H₀ + M₀) :
    ∃ (ds : List StrictDiskEntry) (hlen : 2 ≤ ds.length),
      ds.map StrictDiskEntry.step = ss ∧
      (∀ e ∈ ds,
        (|e.c_in - e.d.x| < R - L ∧ |e.c_out - e.d.x| < R - L) ∧
        (∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ a + b = toll e.p ∧
          e.d.r ^ 2 = |e.c_in - e.d.x| ^ 2 + |e.d.ctr 1| ^ 2 + a * b ∧
          a * b ≤ (toll e.p / 2) ^ 2 ∧
          e.d.leftX ≤ e.c_in ∧ e.c_in ≤ e.d.rightX) ∧
        (∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ a + b = toll e.q ∧
          e.d.r ^ 2 = |e.c_out - e.d.x| ^ 2 + |e.d.ctr 1| ^ 2 + a * b ∧
          a * b ≤ (toll e.q / 2) ^ 2 ∧
          e.d.leftX ≤ e.c_out ∧ e.c_out ≤ e.d.rightX)) ∧
      ((ds[0]'(by omega)).virtL = true ∧
        toll (ds[0]'(by omega)).p = 0 ∧
        (|(ds[0]'(by omega)).d.ctr 1| ≤ hp_bd → (ds[0]'(by omega)).d.r ≤ (R - L) + hp_bd)) ∧
      ((ds[ds.length - 1]'(by omega)).virtR = true ∧
        toll (ds[ds.length - 1]'(by omega)).q = 0 ∧
        (|(ds[ds.length - 1]'(by omega)).d.ctr 1| ≤ hp_bd →
          (ds[ds.length - 1]'(by omega)).d.r ≤ (R - L) + hp_bd)) ∧
      (∀ e ∈ ds, |e.d.ctr 1| ≤ hp_bd → toll e.p / 2 ≤ H₀ →
        e.d.r ≤ (R - L) + hp_bd + H₀ ∧ 2 * e.d.r ≤ 4 * (R - L) + 6 * H₀ + M₀) := by
  obtain ⟨ds, hlen, hmap, hxs, hcs, hvL0, hvRn⟩ := strictRun_extract_entries h
  have hD_pos : 0 < R - L := by
    obtain ⟨h1, h2⟩ := hxs (ds[0]'(by omega)) (List.getElem_mem (by omega))
    linarith
  have hdx_lt (e : StrictDiskEntry) (he : e ∈ ds) :
      |e.c_in - e.d.x| < R - L ∧ |e.c_out - e.d.x| < R - L := by
    obtain ⟨hLx, hxR⟩ := hxs e he
    obtain ⟨hLc, _, hcR⟩ := hcs e he
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  refine ⟨ds, hlen, hmap, ?_, ?_, ?_, ?_⟩
  · intro e he
    exact ⟨hdx_lt e he, diskData_power_start e.d e.hcross_in, diskData_power_stop e.d e.hcross_out⟩
  · let e0 := ds[0]'(by omega)
    have hmem0 : e0 ∈ ds := List.getElem_mem (by omega)
    obtain ⟨hp_eq, hc_eq⟩ := e0.hvirtL hvL0
    have htoll0 : toll e0.p = 0 := by rw [hp_eq]; simp [toll, pole]
    refine ⟨hvL0, htoll0, fun hv => ?_⟩
    have hdx0 : |e0.d.leftX - e0.d.x| ≤ R - L := by
      have := (hdx_lt e0 hmem0).1; rw [hc_eq] at this; exact this.le
    exact diskData_radius_le_of_virtual_left e0.d hD_pos.le hp hdx0 hv
  · let en := ds[ds.length - 1]'(by omega)
    have hmemn : en ∈ ds := List.getElem_mem (by omega)
    obtain ⟨hq_eq, hc_eq⟩ := en.hvirtR hvRn
    have htolln : toll en.q = 0 := by rw [hq_eq]; simp [toll, pole]
    refine ⟨hvRn, htolln, fun hv => ?_⟩
    have hdxn : |en.d.rightX - en.d.x| ≤ R - L := by
      have := (hdx_lt en hmemn).2; rw [hc_eq] at this; exact this.le
    exact diskData_radius_le_of_virtual_right en.d hD_pos.le hp hdxn hv
  · intro e he hv hh
    exact diskData_radius_bound_of_start e.d hD_pos.le hH hp hpeak
      e.hcross_in (hdx_lt e he).1.le hv hh

/-! ## 第四部分：必要性反例（弦外交点 & 缺 `dx ≤ D`） -/

/-- 反例 1：若轴交点 `C` 落在门弦的延长线上（`t = 5 > 1`，不在闭弦内），
    即使两端点同圆，圆幂等式也变为 `r² = dx² + v² - ab < dx² + v² + ab`（`+ ab` 不再成立）。 -/
theorem counterexample_outside_chord_breaks_plus_ab :
    ∃ (O : P) (g : Sites) (r c t : ℝ),
      dist O (g true) = r ∧ dist O (g false) = r ∧
      1 < t ∧ along (g true) (g false) t = xy c 0 ∧
      let a := dist (xy c 0) (g true)
      let b := dist (xy c 0) (g false)
      r ^ 2 < (c - O 0) ^ 2 + (O 1) ^ 2 + a * b := by
  -- 圆心 O = (0, 0), r = 1, g true = (0, 1), g false = (3/5, 4/5)，延长至 y=0 得 t = 5, c = 3
  let O' : P := xy 0 0
  let g' : Sites := fun i => if i then xy 0 1 else xy (3 / 5) (4 / 5)
  have h1' : dist O' (g' true) = 1 := by
    have : dist O' (g' true) ^ 2 = 1 ^ 2 := by
      rw [dist_eq_norm, norm2]; simp [O', g', PiLp.sub_apply]
    exact (sq_eq_sq₀ dist_nonneg zero_le_one).mp this
  have h2' : dist O' (g' false) = 1 := by
    have : dist O' (g' false) ^ 2 = 1 ^ 2 := by
      rw [dist_eq_norm, norm2]; simp [O', g', PiLp.sub_apply]; norm_num
    exact (sq_eq_sq₀ dist_nonneg zero_le_one).mp this
  have haxis : along (g' true) (g' false) 5 = xy 3 0 := by
    apply PiLp.ext; intro i; fin_cases i <;> simp [along, g', xy] <;> norm_num
  have ha_sq : dist (xy 3 0) (g' true) ^ 2 = 10 := by
    rw [dist_eq_norm, norm2]; simp [g', PiLp.sub_apply]; norm_num
  have hb_sq : dist (xy 3 0) (g' false) ^ 2 = 16 / 25 * 10 := by
    rw [dist_eq_norm, norm2]; simp [g', PiLp.sub_apply]; norm_num
  have hprod_pos : 0 < dist (xy 3 0) (g' true) * dist (xy 3 0) (g' false) := by
    have ha_pos : 0 < dist (xy 3 0) (g' true) := by
      by_contra h; push Not at h
      have hz : dist (xy 3 0) (g' true) = 0 := le_antisymm h dist_nonneg
      rw [hz] at ha_sq; norm_num at ha_sq
    have hb_pos : 0 < dist (xy 3 0) (g' false) := by
      by_contra h; push Not at h
      have hz : dist (xy 3 0) (g' false) = 0 := le_antisymm h dist_nonneg
      rw [hz] at hb_sq; norm_num at hb_sq
    exact mul_pos ha_pos hb_pos
  refine ⟨O', g', 1, 3, 5, h1', h2', by norm_num, haxis, ?_⟩
  simp only [O', xy0, xy1]
  nlinarith

/-- 反例 2：若缺失 `|c - O 0| ≤ D`（即便圆幂恒等式、`v = 0 ≤ p`、`toll = 0 ≤ 2H₀`、
    以及峰值界 `2p ≤ 2D + 4H₀ + M₀` 全部成立），半径仍可任意超过 `4D + 6H₀ + M₀`。 -/
theorem counterexample_missing_dx_bound (D H₀ M₀ p : ℝ)
    (hD : 0 ≤ D) (hH : 0 ≤ H₀) (hM : 0 ≤ M₀) (hp : 0 ≤ p) :
    ∃ (O : P) (g : Sites) (r c : ℝ),
      dist O (g true) = r ∧ dist O (g false) = r ∧
      AxisCrossing g c ∧
      |O 1| ≤ p ∧ toll g / 2 ≤ H₀ ∧
      r ^ 2 = |c - O 0| ^ 2 + |O 1| ^ 2 + 0 * 0 ∧
      4 * D + 6 * H₀ + M₀ < 2 * r := by
  let r : ℝ := 2 * D + 3 * H₀ + M₀ + 1
  have hr_pos : 0 < r := by linarith
  let O : P := xy r 0
  let g : Sites := pole 0
  have hd : dist O (xy 0 0) = r := by
    have : dist O (xy 0 0) ^ 2 = r ^ 2 := by
      rw [dist_eq_norm, norm2]; simp [O, PiLp.sub_apply]; ring
    exact (sq_eq_sq₀ dist_nonneg hr_pos.le).mp this
  refine ⟨O, g, r, 0, hd, hd, axisCrossing_pole 0, ?_, ?_, ?_, ?_⟩
  · simp [O, hp]
  · simp [g, toll, pole, hH]
  · simp [O]
  · linarith

#print axioms axisCrossing_of_splitGate
#print axioms axisCrossing_unique_of_splitGate
#print axioms axisCrossing_pole
#print axioms axisCrossing_of_nonneg_nonpos
#print axioms along_chord_split
#print axioms along_chord_mul_eq_iff
#print axioms power_identity_of_along
#print axioms power_identity_of_axisCrossing
#print axioms power_identity_of_splitGate
#print axioms power_identity_virtual_pole
#print axioms power_identity_touch_top
#print axioms power_identity_touch_bot
#print axioms power_identity_horizontal_mid
#print axioms nonpeak_radius_bound_of_axisCrossing
#print axioms radius_le_of_virtual_pole
#print axioms diskData_gate_signs
#print axioms diskData_crossing_in_section
#print axioms diskData_power_start
#print axioms diskData_power_stop
#print axioms diskData_power_start_split
#print axioms diskData_power_stop_split
#print axioms diskData_power_resetLeft_virtual
#print axioms diskData_power_resetRight_virtual
#print axioms diskData_radius_le_of_virtual_left
#print axioms diskData_radius_le_of_virtual_right
#print axioms diskData_radius_bound_of_start
#print axioms diskData_radius_bound_of_stop
#print axioms tile_power_src
#print axioms tile_power_dst
#print axioms tile_radius_bound_of_src
#print axioms tile_radius_bound_of_dst
#print axioms tape_radius_bound
#print axioms strictTail_extract_entries
#print axioms strictRun_extract_entries
#print axioms strictRun_nonpeak_power_and_bound
#print axioms counterexample_outside_chord_breaks_plus_ab
#print axioms counterexample_missing_dx_bound

end
end DT.Lean15C
