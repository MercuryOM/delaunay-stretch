import Lean15A

/-!
# Lean17N：结构稿 §2 粗界——上下异号相邻圆心换轨门弦界

本模块在独立命名空间 `DT.Lean17N` 下形式化结构稿（`结构定理修订稿.md`）§2 粗界中的换轨门弦估计：

> 换轨时相邻圆心分居轴两侧（允许在轴上），门的上端位于下圆的短弧，下端位于上圆的短弧。
> 故两端横坐标在 `[L, R]` 内，离轴距离分别不超过 `(R - L) / 2`，因为短弧矢高不超过半弦长。
> 每次换轨花费 `≤ √2 * (R - L) ≤ 2 * (R - L) ≤ 4 * (R - L)`。

主要内容：
1. **短弧坐标界（纯三角 + `xyArc`）**：
   - `one_sub_cos_le_sin`：对 `t ∈ [0, π / 2]` 有 `1 - cos t ≤ sin t`（短弧矢高 `≤` 半弦长）。
   - `xyArc_bounds_of_le_pi_div_two`：任意 `radian a i ≤ π / 2` 的短弧上点都落在
     横坐标区间 `[x - r * sin a, x + r * sin a]` 内，且离轴距离不超过 `r * sin a`（同侧符号确定）。
2. **实际 `DiskData` 的对侧短弧门端点界（含圆心在轴上与零半径退化情形）**：
   - 圆心 `d.ctr 1 = -d.r * cos d.a ≤ 0` 时，上端 `p true`、`q true` 横坐标落在 `[d.leftX, d.rightX]`，
     纵坐标落在 `[0, (d.rightX - d.leftX) / 2]`；
   - 圆心 `0 ≤ d.ctr 1` 时，下端 `p false`、`q false` 横坐标落在 `[d.leftX, d.rightX]`，
     纵坐标落在 `[-(d.rightX - d.leftX) / 2, 0]`；
   - **不假设任何门端点横/纵坐标有界**，端点界完全由 `DiskData` 与圆盘轴截范围推出。
3. **相邻异号圆心换轨门弦界**：
   - `gate_toll_le_sqrt_two_of_opp_ctr`：两盘 `d₁ : DiskData p q`、`d₂ : DiskData q z`
     满足轴截 `[dᵢ.leftX, dᵢ.rightX] ⊆ [L, R]` 且 `d₁.ctr 1 * d₂.ctr 1 ≤ 0` 时，
     `toll q ≤ √2 * (R - L)`；
   - 推论：`gate_toll_le_two_of_opp_ctr`（`≤ 2 * (R - L)`）与 `gate_toll_le_four_of_opp_ctr`（`≤ 4 * (R - L)`）。
4. **整链轴截范围自动导出（消除轴截范围假设）**：
   - 利用轴上圆幂恒等式 `P_d(t) = (t - d.leftX) * (t - d.rightX)` 与共享严格门处的等幂性，
     证明 `axis_interval_strict_mono`：`d₁.x < d₂.x` 推出 `d₁.leftX < d₂.leftX ∧ d₁.rightX < d₂.rightX`；
   - 归纳得出 `strictRunSync_axis_interval_in_LR`：对任意 `StrictRunSync L ss R bs` 及任意 `b ∈ bs`，
     有 `L ≤ b.leftX ∧ b.rightX ≤ R`；
   - 从而直接得到无需任何端点界、无需任何轴截假设的
     `strictRunSync_switch_gate_toll_le_sqrt_two` / `_two` / `_four` 以及 `StrictRun` 版本。
5. **非空洞性与必要性检验**：
   - `same_side_ctr_unbounded`：构造两盘真实 `DiskData` 共享门 `q`（圆心同在轴上方、
     轴截区间均包含于 `[0, 1]`），证明 `4 * (1 - 0) < toll q`，说明上下异号条件不可省略。
   - `opp_ctr_axis_example`：构造圆心在轴上/异号的可实现 `DiskData` 实例检验前提非空洞。
-/

namespace DT.Lean17N

open Real
open scoped RealInnerProductSpace
open DT.Ladder
open DT.Ladder.Lean15A

noncomputable section

/-! ## 1. 短弧矢高界与 `xyArc` 坐标范围 -/

/-- 短弧矢高不超过半弦长：对 `0 ≤ t ≤ π / 2`，有 `1 - cos t ≤ sin t`。 -/
theorem one_sub_cos_le_sin {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ π / 2) :
    1 - cos t ≤ sin t := by
  have hs : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hc : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1⟩
  have h1c : 0 ≤ 1 - cos t := by linarith [cos_le_one t]
  have hsq : (1 - cos t) ^ 2 ≤ sin t ^ 2 := by
    have hid := sin_sq_add_cos_sq t
    nlinarith
  exact (sq_le_sq₀ h1c hs).mp hsq

/-- 短弧上任意点的横坐标落在 `[x - r * sin a, x + r * sin a]`，
    纵坐标同号且离轴距离不超过半弦长 `r * sin a`。 -/
theorem xyArc_bounds_of_le_pi_div_two {x r a t : ℝ} {i : Bool}
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hapi : a ≤ π)
    (hshort : radian a i ≤ π / 2)
    (hlo : -radian a i ≤ t) (hhi : t ≤ radian a i) :
    x - r * sin a ≤ xyArc x r a i t 0 ∧
    xyArc x r a i t 0 ≤ x + r * sin a ∧
    0 ≤ (if i then (1 : ℝ) else -1) * xyArc x r a i t 1 ∧
    (if i then (1 : ℝ) else -1) * xyArc x r a i t 1 ≤ r * sin a := by
  have hrad0 : 0 ≤ radian a i := by
    cases i <;> simp [radian] <;> linarith
  have hsin_rad : sin (radian a i) = sin a := by
    cases i <;> simp [radian, sin_pi_sub]
  have hsin_lo : -sin (radian a i) ≤ sin t := by
    rw [← sin_neg]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hlo
  have hsin_hi : sin t ≤ sin (radian a i) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith) hshort hhi
  rw [hsin_rad] at hsin_lo hsin_hi
  have hcos_ge : cos (radian a i) ≤ cos t := by
    rw [← cos_abs t]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) (by linarith [Real.pi_pos])
      (abs_le.mpr ⟨hlo, hhi⟩)
  have hcos_le : cos t - cos (radian a i) ≤ sin a := by
    calc cos t - cos (radian a i)
        ≤ 1 - cos (radian a i) := by linarith [cos_le_one t]
      _ ≤ sin (radian a i) := one_sub_cos_le_sin hrad0 hshort
      _ = sin a := hsin_rad
  have hsign : (if i then (1 : ℝ) else -1) * xyArc x r a i t 1 =
      r * (cos t - cos (radian a i)) := by
    cases i <;> simp [xyArc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [xyArc, xy0]
    nlinarith
  · simp only [xyArc, xy0]
    nlinarith
  · rw [hsign]
    exact mul_nonneg hr (sub_nonneg.mpr hcos_ge)
  · rw [hsign]
    exact mul_le_mul_of_nonneg_left hcos_le hr

/-! ## 2. 实际 `DiskData` 的圆心符号与对侧短弧门端点界 -/

/-- 圆心在轴下方（或轴上）且半径为正时，上弧半角 `radian d.a true = d.a ≤ π / 2`。 -/
theorem radian_true_le_pi_div_two_of_ctr_nonpos {p q : Sites} (d : DiskData p q)
    (hr : 0 < d.r) (hctr : d.ctr 1 ≤ 0) :
    radian d.a true ≤ π / 2 := by
  have hc : 0 ≤ cos d.a := by
    have h : -d.r * cos d.a ≤ 0 := by simpa [DiskData.ctr] using hctr
    nlinarith
  by_contra hgt
  push Not at hgt
  change π / 2 < d.a at hgt
  rcases d.bound.eq_or_lt with heq | hlt
  · rw [heq, cos_pi] at hc
    linarith
  · have hneg : cos d.a < 0 := cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [Real.pi_pos])
    linarith

/-- 圆心在轴上方（或轴上）且半径为正时，下弧半角 `radian d.a false = π - d.a ≤ π / 2`。 -/
theorem radian_false_le_pi_div_two_of_ctr_nonneg {p q : Sites} (d : DiskData p q)
    (hr : 0 < d.r) (hctr : 0 ≤ d.ctr 1) :
    radian d.a false ≤ π / 2 := by
  have hc : cos d.a ≤ 0 := by
    have h : 0 ≤ -d.r * cos d.a := by simpa [DiskData.ctr] using hctr
    nlinarith
  by_contra hgt
  push Not at hgt
  change π / 2 < π - d.a at hgt
  have hpos : 0 < cos d.a := cos_pos_of_mem_Ioo ⟨by linarith [d.ha, Real.pi_pos], by linarith⟩
  linarith

/-- 辅助：圆心在轴下方（含轴上）时，`DiskData` 上弧任意角 `t ∈ [-radian a true, radian a true]` 的坐标界
    （含 `r = 0` 退化情形）。 -/
theorem arc_true_bounds_of_ctr_nonpos {p q : Sites} (d : DiskData p q) {t : ℝ}
    (hctr : d.ctr 1 ≤ 0)
    (hlo : -radian d.a true ≤ t) (hhi : t ≤ radian d.a true) :
    d.leftX ≤ xyArc d.x d.r d.a true t 0 ∧
    xyArc d.x d.r d.a true t 0 ≤ d.rightX ∧
    0 ≤ xyArc d.x d.r d.a true t 1 ∧
    xyArc d.x d.r d.a true t 1 ≤ (d.rightX - d.leftX) / 2 := by
  have hhalf : (d.rightX - d.leftX) / 2 = d.r * sin d.a := by
    unfold DiskData.leftX DiskData.rightX
    ring
  rw [hhalf]
  rcases d.hr.eq_or_lt with h0 | hpos
  · simp [xyArc, DiskData.leftX, DiskData.rightX, ← h0]
  · have hshort := radian_true_le_pi_div_two_of_ctr_nonpos d hpos hctr
    have hb := xyArc_bounds_of_le_pi_div_two (x := d.x) d.hr d.ha d.bound hshort hlo hhi
    simpa [DiskData.leftX, DiskData.rightX] using hb

/-- 辅助：圆心在轴上方（含轴上）时，`DiskData` 下弧任意角 `t ∈ [-radian a false, radian a false]` 的坐标界
    （含 `r = 0` 退化情形）。 -/
theorem arc_false_bounds_of_ctr_nonneg {p q : Sites} (d : DiskData p q) {t : ℝ}
    (hctr : 0 ≤ d.ctr 1)
    (hlo : -radian d.a false ≤ t) (hhi : t ≤ radian d.a false) :
    d.leftX ≤ xyArc d.x d.r d.a false t 0 ∧
    xyArc d.x d.r d.a false t 0 ≤ d.rightX ∧
    -((d.rightX - d.leftX) / 2) ≤ xyArc d.x d.r d.a false t 1 ∧
    xyArc d.x d.r d.a false t 1 ≤ 0 := by
  have hhalf : (d.rightX - d.leftX) / 2 = d.r * sin d.a := by
    unfold DiskData.leftX DiskData.rightX
    ring
  rw [hhalf]
  rcases d.hr.eq_or_lt with h0 | hpos
  · simp [xyArc, DiskData.leftX, DiskData.rightX, ← h0]
  · have hshort := radian_false_le_pi_div_two_of_ctr_nonneg d hpos hctr
    obtain ⟨h1, h2, h3, h4⟩ := xyArc_bounds_of_le_pi_div_two d.hr d.ha d.bound hshort hlo hhi
    refine ⟨h1, h2, ?_, ?_⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul] at h3 h4 <;> linarith

/-- 圆心在轴下方（含轴上）时，入门上端点落在圆盘轴截 `[leftX, rightX]` 和高 `[0, (rightX-leftX)/2]` 内。 -/
theorem start_true_bounds_of_ctr_nonpos {p q : Sites} (d : DiskData p q) (hctr : d.ctr 1 ≤ 0) :
    d.leftX ≤ p true 0 ∧ p true 0 ≤ d.rightX ∧
    0 ≤ p true 1 ∧ p true 1 ≤ (d.rightX - d.leftX) / 2 := by
  rw [d.start true]
  exact arc_true_bounds_of_ctr_nonpos d hctr (d.lo true) ((d.order true).trans (d.hi true))

/-- 圆心在轴下方（含轴上）时，出门上端点落在圆盘轴截 `[leftX, rightX]` 和高 `[0, (rightX-leftX)/2]` 内。 -/
theorem stop_true_bounds_of_ctr_nonpos {p q : Sites} (d : DiskData p q) (hctr : d.ctr 1 ≤ 0) :
    d.leftX ≤ q true 0 ∧ q true 0 ≤ d.rightX ∧
    0 ≤ q true 1 ∧ q true 1 ≤ (d.rightX - d.leftX) / 2 := by
  rw [d.stop true]
  exact arc_true_bounds_of_ctr_nonpos d hctr ((d.lo true).trans (d.order true)) (d.hi true)

/-- 圆心在轴上方（含轴上）时，入门下端点落在圆盘轴截 `[leftX, rightX]` 和高 `[-(rightX-leftX)/2, 0]` 内。 -/
theorem start_false_bounds_of_ctr_nonneg {p q : Sites} (d : DiskData p q) (hctr : 0 ≤ d.ctr 1) :
    d.leftX ≤ p false 0 ∧ p false 0 ≤ d.rightX ∧
    -((d.rightX - d.leftX) / 2) ≤ p false 1 ∧ p false 1 ≤ 0 := by
  rw [d.start false]
  exact arc_false_bounds_of_ctr_nonneg d hctr (d.lo false) ((d.order false).trans (d.hi false))

/-- 圆心在轴上方（含轴上）时，出门下端点落在圆盘轴截 `[leftX, rightX]` 和高 `[-(rightX-leftX)/2, 0]` 内。 -/
theorem stop_false_bounds_of_ctr_nonneg {p q : Sites} (d : DiskData p q) (hctr : 0 ≤ d.ctr 1) :
    d.leftX ≤ q false 0 ∧ q false 0 ≤ d.rightX ∧
    -((d.rightX - d.leftX) / 2) ≤ q false 1 ∧ q false 1 ≤ 0 := by
  rw [d.stop false]
  exact arc_false_bounds_of_ctr_nonneg d hctr ((d.lo false).trans (d.order false)) (d.hi false)

/-! ## 3. 相邻异号圆心换轨门弦界（紧界 `√2 * (R - L)` 及 `2`、`4` 倍推论） -/

/-- 若 `A` 在上半盒 `[L, R] × [0, (R - L)/2]`、`B` 在下半盒 `[L, R] × [-(R - L)/2, 0]`，
    则 `dist A B ≤ √2 * (R - L)`。 -/
theorem dist_le_sqrt_two_mul_of_box {A B : P} {L R : ℝ}
    (hAx0 : L ≤ A 0) (hAx1 : A 0 ≤ R)
    (hBx0 : L ≤ B 0) (hBx1 : B 0 ≤ R)
    (hAy0 : 0 ≤ A 1) (hAy1 : A 1 ≤ (R - L) / 2)
    (hBy0 : -((R - L) / 2) ≤ B 1) (hBy1 : B 1 ≤ 0) :
    dist A B ≤ √2 * (R - L) := by
  have hRL : 0 ≤ R - L := by linarith
  have hdx : (A 0 - B 0) ^ 2 ≤ (R - L) ^ 2 := by nlinarith
  have hdy : (A 1 - B 1) ^ 2 ≤ (R - L) ^ 2 := by nlinarith
  have hsq : dist A B ^ 2 ≤ (√2 * (R - L)) ^ 2 := by
    rw [dist_eq_norm, norm2]
    simp only [PiLp.sub_apply]
    have h2 : (√2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
    nlinarith
  exact (sq_le_sq₀ dist_nonneg (mul_nonneg (sqrt_nonneg 2) hRL)).mp hsq

/-- 相邻圆盘换轨紧界：若 `d₁ : DiskData p q`、`d₂ : DiskData q z` 轴截均在 `[L, R]` 内，
    且圆心纵坐标异号（允许在轴上），则门弦 `toll q ≤ √2 * (R - L)`。 -/
theorem gate_toll_le_sqrt_two_of_opp_ctr {p q z : Sites} {L R : ℝ}
    (d₁ : DiskData p q) (d₂ : DiskData q z)
    (hL₁ : L ≤ d₁.leftX) (hR₁ : d₁.rightX ≤ R)
    (hL₂ : L ≤ d₂.leftX) (hR₂ : d₂.rightX ≤ R)
    (hopp : d₁.ctr 1 * d₂.ctr 1 ≤ 0) :
    toll q ≤ √2 * (R - L) := by
  have hsign : (d₁.ctr 1 ≤ 0 ∧ 0 ≤ d₂.ctr 1) ∨ (0 ≤ d₁.ctr 1 ∧ d₂.ctr 1 ≤ 0) := by
    rcases le_total (d₁.ctr 1) 0 with h1 | h1
    · rcases le_total 0 (d₂.ctr 1) with h2 | h2
      · exact Or.inl ⟨h1, h2⟩
      · rcases h1.eq_or_lt with h1e | h1lt
        · exact Or.inr ⟨h1e.ge, h2⟩
        · have : d₂.ctr 1 = 0 := by nlinarith
          exact Or.inl ⟨h1, this.ge⟩
    · rcases le_total (d₂.ctr 1) 0 with h2 | h2
      · exact Or.inr ⟨h1, h2⟩
      · rcases h1.eq_or_lt with h1e | h1gt
        · exact Or.inl ⟨h1e.symm.le, h2⟩
        · have : d₂.ctr 1 = 0 := by nlinarith
          exact Or.inr ⟨h1, this.le⟩
  unfold toll
  rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨hx0, hx1, hy0, hy1⟩ := stop_true_bounds_of_ctr_nonpos d₁ h1
    obtain ⟨kx0, kx1, ky0, ky1⟩ := start_false_bounds_of_ctr_nonneg d₂ h2
    exact dist_le_sqrt_two_mul_of_box
      (hL₁.trans hx0) (hx1.trans hR₁)
      (hL₂.trans kx0) (kx1.trans hR₂)
      hy0 (by linarith) (by linarith) ky1
  · obtain ⟨hx0, hx1, hy0, hy1⟩ := stop_false_bounds_of_ctr_nonneg d₁ h1
    obtain ⟨kx0, kx1, ky0, ky1⟩ := start_true_bounds_of_ctr_nonpos d₂ h2
    exact dist_le_sqrt_two_mul_of_box
      (hL₂.trans kx0) (kx1.trans hR₂)
      (hL₁.trans hx0) (hx1.trans hR₁)
      ky0 (by linarith) (by linarith) hy1

/-- 相邻圆盘换轨门弦界：`toll q ≤ 2 * (R - L)`（不假设端点有界）。 -/
theorem gate_toll_le_two_of_opp_ctr {p q z : Sites} {L R : ℝ}
    (d₁ : DiskData p q) (d₂ : DiskData q z)
    (hL₁ : L ≤ d₁.leftX) (hR₁ : d₁.rightX ≤ R)
    (hL₂ : L ≤ d₂.leftX) (hR₂ : d₂.rightX ≤ R)
    (hopp : d₁.ctr 1 * d₂.ctr 1 ≤ 0) :
    toll q ≤ 2 * (R - L) := by
  have hRL : 0 ≤ R - L := by
    have h1 : d₁.leftX ≤ d₁.rightX := by
      unfold DiskData.leftX DiskData.rightX
      linarith [mul_nonneg d₁.hr (sin_nonneg_of_nonneg_of_le_pi d₁.ha d₁.bound)]
    linarith
  have hsq2 : (√2 : ℝ) ≤ 2 := by
    exact (sq_le_sq₀ (sqrt_nonneg 2) (by norm_num)).mp (by rw [sq_sqrt (by norm_num)]; norm_num)
  exact (gate_toll_le_sqrt_two_of_opp_ctr d₁ d₂ hL₁ hR₁ hL₂ hR₂ hopp).trans
    (mul_le_mul_of_nonneg_right hsq2 hRL)

/-- 相邻圆盘换轨门弦放宽界：`toll q ≤ 4 * (R - L)`。 -/
theorem gate_toll_le_four_of_opp_ctr {p q z : Sites} {L R : ℝ}
    (d₁ : DiskData p q) (d₂ : DiskData q z)
    (hL₁ : L ≤ d₁.leftX) (hR₁ : d₁.rightX ≤ R)
    (hL₂ : L ≤ d₂.leftX) (hR₂ : d₂.rightX ≤ R)
    (hopp : d₁.ctr 1 * d₂.ctr 1 ≤ 0) :
    toll q ≤ 4 * (R - L) := by
  have hRL : 0 ≤ R - L := by
    have h1 : d₁.leftX ≤ d₁.rightX := by
      unfold DiskData.leftX DiskData.rightX
      linarith [mul_nonneg d₁.hr (sin_nonneg_of_nonneg_of_le_pi d₁.ha d₁.bound)]
    linarith
  linarith [gate_toll_le_two_of_opp_ctr d₁ d₂ hL₁ hR₁ hL₂ hR₂ hopp]

/-! ## 4. 从 `StrictRunSync` 自动导出全链轴截范围 `[L, R]` 与换轨门弦界 -/

/-- 圆盘在横轴 `(t, 0)` 处的圆幂等于 `(t - leftX) * (t - rightX)`。 -/
theorem power_at_axis {p q : Sites} (d : DiskData p q) (t : ℝ) :
    dist d.ctr (xy t 0) ^ 2 - d.r ^ 2 = (t - d.leftX) * (t - d.rightX) := by
  rw [dist_eq_norm, norm2]
  simp only [DiskData.ctr, DiskData.leftX, DiskData.rightX, PiLp.sub_apply, xy0, xy1]
  have hid := sin_sq_add_cos_sq d.a
  nlinarith

/-- 两共享严格门圆盘在门轴交点 `atX q` 处圆幂相等。 -/
theorem power_eq_at_crossing {p q z : Sites}
    (d₁ : DiskData p q) (d₂ : DiskData q z) (hq : SplitGate q) :
    dist d₁.ctr (xy (atX q) 0) ^ 2 - d₁.r ^ 2 =
    dist d₂.ctr (xy (atX q) 0) ^ 2 - d₂.r ^ 2 := by
  obtain ⟨t, _, _, hline⟩ := param (inside_axis hq)
  rw [hline, variance, variance,
      d₁.center_stop true, d₁.center_stop false,
      d₂.center_start true, d₂.center_start false]
  ring

/-- 相邻共享严格门圆盘：若 `d₁.x < d₂.x`，则其轴截区间两端分别严格递增：
    `d₁.leftX < d₂.leftX ∧ d₁.rightX < d₂.rightX`。 -/
theorem axis_interval_strict_mono {p q z : Sites}
    (d₁ : DiskData p q) (d₂ : DiskData q z) (hq : SplitGate q) (hx : d₁.x < d₂.x) :
    d₁.leftX < d₂.leftX ∧ d₁.rightX < d₂.rightX := by
  set c := atX q
  have h1 := inside_circle d₁.x d₁.r d₁.a d₁.hr d₁.ha d₁.bound hq d₁.center_stop
  have h2 := inside_circle d₂.x d₂.r d₂.a d₂.hr d₂.ha d₂.bound hq d₂.center_start
  change d₁.leftX < c ∧ c < d₁.rightX at h1
  change d₂.leftX < c ∧ c < d₂.rightX at h2
  have heq_c : (c - d₂.leftX) * (c - d₂.rightX) - (c - d₁.leftX) * (c - d₁.rightX) = 0 := by
    have hpow := power_eq_at_crossing d₁ d₂ hq
    rw [power_at_axis d₁ c, power_at_axis d₂ c] at hpow
    linarith
  have hdiff (t : ℝ) :
      (t - d₂.leftX) * (t - d₂.rightX) - (t - d₁.leftX) * (t - d₁.rightX) =
      -2 * (d₂.x - d₁.x) * (t - c) := by
    have hsum1 : d₁.leftX + d₁.rightX = 2 * d₁.x := by unfold DiskData.leftX DiskData.rightX; ring
    have hsum2 : d₂.leftX + d₂.rightX = 2 * d₂.x := by unfold DiskData.leftX DiskData.rightX; ring
    have hconst : d₂.leftX * d₂.rightX - d₁.leftX * d₁.rightX = 2 * (d₂.x - d₁.x) * c := by
      have h1c : (c - d₁.leftX) * (c - d₁.rightX) = c ^ 2 - 2 * d₁.x * c + d₁.leftX * d₁.rightX := by
        rw [← hsum1]; ring
      have h2c : (c - d₂.leftX) * (c - d₂.rightX) = c ^ 2 - 2 * d₂.x * c + d₂.leftX * d₂.rightX := by
        rw [← hsum2]; ring
      linarith
    have h1t : (t - d₁.leftX) * (t - d₁.rightX) = t ^ 2 - 2 * d₁.x * t + d₁.leftX * d₁.rightX := by
      rw [← hsum1]; ring
    have h2t : (t - d₂.leftX) * (t - d₂.rightX) = t ^ 2 - 2 * d₂.x * t + d₂.leftX * d₂.rightX := by
      rw [← hsum2]; ring
    linarith
  have hL : d₁.leftX < d₂.leftX := by
    have hd := hdiff d₁.leftX
    have hpos : 0 < (d₁.leftX - d₂.leftX) * (d₁.leftX - d₂.rightX) := by
      have : (d₁.leftX - d₁.leftX) * (d₁.leftX - d₁.rightX) = 0 := by ring
      rw [this, sub_zero] at hd
      nlinarith
    have hneg : d₁.leftX - d₂.rightX < 0 := by linarith
    nlinarith
  have hR : d₁.rightX < d₂.rightX := by
    have hd := hdiff d₁.rightX
    have hneg : (d₁.rightX - d₂.leftX) * (d₁.rightX - d₂.rightX) < 0 := by
      have : (d₁.rightX - d₁.leftX) * (d₁.rightX - d₁.rightX) = 0 := by ring
      rw [this, sub_zero] at hd
      nlinarith
    have hpos : 0 < d₁.rightX - d₂.leftX := by linarith
    nlinarith
  exact ⟨hL, hR⟩

private theorem axis_interval_strict_mono_of_eq {p₁ q₁ p₂ q₂ : Sites}
    (d₁ : DiskData p₁ q₁) (d₂ : DiskData p₂ q₂) (hgate : q₁ = p₂)
    (hq : SplitGate q₁) (hx : d₁.x < d₂.x) :
    d₁.leftX < d₂.leftX ∧ d₁.rightX < d₂.rightX := by
  subst hgate
  exact axis_interval_strict_mono d₁ d₂ hq hx

private theorem gate_toll_le_sqrt_two_of_opp_ctr_of_eq {p₁ q₁ p₂ q₂ : Sites} {L R : ℝ}
    (d₁ : DiskData p₁ q₁) (d₂ : DiskData p₂ q₂) (hgate : q₁ = p₂)
    (hL₁ : L ≤ d₁.leftX) (hR₁ : d₁.rightX ≤ R)
    (hL₂ : L ≤ d₂.leftX) (hR₂ : d₂.rightX ≤ R)
    (hopp : d₁.ctr 1 * d₂.ctr 1 ≤ 0) :
    toll q₁ ≤ √2 * (R - L) := by
  subst hgate
  exact gate_toll_le_sqrt_two_of_opp_ctr d₁ d₂ hL₁ hR₁ hL₂ hR₂ hopp

/-- 整链轴截单调性：在 `StrictRunSync L ss R bs` 中，相邻盘轴截区间严格递增。 -/
theorem strictRunSync_axis_interval_mono {L R : ℝ} {ss : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync L ss R bs) {j : ℕ} (hj : j + 1 < bs.length) :
    bs[j].leftX < bs[j + 1].leftX ∧ bs[j].rightX < bs[j + 1].rightX := by
  obtain ⟨_, _, _, _, _, _, _, _, hadj, _⟩ := hs.geom_props
  obtain ⟨hgate, hsplit, hdx, _, _, _⟩ := hadj j hj
  exact axis_interval_strict_mono_of_eq bs[j].d bs[j + 1].d hgate hsplit hdx

/-- 整链轴截范围：在 `StrictRunSync L ss R bs` 中，每盘的轴截区间 `[bs[j].leftX, bs[j].rightX]`
    都满足 `L ≤ bs[j].leftX ∧ bs[j].rightX ≤ R`。 -/
theorem strictRunSync_axis_interval_in_LR {L R : ℝ} {ss : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync L ss R bs) :
    ∀ (j : ℕ) (hj : j < bs.length), L ≤ bs[j].leftX ∧ bs[j].rightX ≤ R := by
  obtain ⟨h2, _, _, hL0, _, _, hRn, _, _, _⟩ := hs.geom_props
  have hleft : ∀ (j : ℕ) (hj : j < bs.length), L ≤ bs[j].leftX := by
    intro j
    induction j with
    | zero => intro hj; exact hL0.symm.le
    | succ k ih =>
      intro hj
      have hk : k < bs.length := by omega
      exact (ih hk).trans (strictRunSync_axis_interval_mono hs hj).1.le
  have hright : ∀ (m : ℕ) (hm : m < bs.length), bs[bs.length - 1 - m].rightX ≤ R := by
    intro m
    induction m with
    | zero =>
      intro hm
      have heq : bs.length - 1 - 0 = bs.length - 1 := by omega
      simpa [heq] using hRn.le
    | succ k ih =>
      intro hm
      have hidx : bs.length - 1 - (k + 1) + 1 < bs.length := by omega
      have hstep := (strictRunSync_axis_interval_mono hs hidx).2.le
      have heq : bs.length - 1 - (k + 1) + 1 = bs.length - 1 - k := by omega
      simp only [heq] at hstep
      exact hstep.trans (ih (by omega))
  intro j hj
  refine ⟨hleft j hj, ?_⟩
  have heq : bs.length - 1 - (bs.length - 1 - j) = j := by omega
  simpa [heq] using hright (bs.length - 1 - j) (by omega)

/-- 整链换轨门弦紧界（无任何额外端点界或轴截假设）：
    在 `StrictRunSync L ss R bs` 中，任意圆心纵坐标异号（允许在轴上）的相邻两盘共享门
    满足 `toll bs[j].outGate ≤ √2 * (R - L)`。 -/
theorem strictRunSync_switch_gate_toll_le_sqrt_two {L R : ℝ} {ss : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync L ss R bs) {j : ℕ} (hj : j + 1 < bs.length)
    (hopp : bs[j].ctr 1 * bs[j + 1].ctr 1 ≤ 0) :
    toll bs[j].outGate ≤ √2 * (R - L) := by
  obtain ⟨_, _, _, _, _, _, _, _, hadj, _⟩ := hs.geom_props
  obtain ⟨hgate, _, _, _, _, _⟩ := hadj j hj
  obtain ⟨hL₁, hR₁⟩ := strictRunSync_axis_interval_in_LR hs j (by omega)
  obtain ⟨hL₂, hR₂⟩ := strictRunSync_axis_interval_in_LR hs (j + 1) hj
  exact gate_toll_le_sqrt_two_of_opp_ctr_of_eq bs[j].d bs[j + 1].d hgate hL₁ hR₁ hL₂ hR₂ hopp

/-- 整链换轨门弦界：`toll bs[j].outGate ≤ 2 * (R - L)`（无任何额外端点界或轴截假设）。 -/
theorem strictRunSync_switch_gate_toll_le_two {L R : ℝ} {ss : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync L ss R bs) {j : ℕ} (hj : j + 1 < bs.length)
    (hopp : bs[j].ctr 1 * bs[j + 1].ctr 1 ≤ 0) :
    toll bs[j].outGate ≤ 2 * (R - L) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := hs.geom_props
  obtain ⟨hL₁, hR₁⟩ := strictRunSync_axis_interval_in_LR hs j (by omega)
  have hRL : 0 ≤ R - L := by
    have h1 : bs[j].leftX ≤ bs[j].rightX := by
      unfold BoundDisk.leftX BoundDisk.rightX DiskData.leftX DiskData.rightX
      linarith [mul_nonneg bs[j].d.hr (sin_nonneg_of_nonneg_of_le_pi bs[j].d.ha bs[j].d.bound)]
    linarith
  have hsq2 : (√2 : ℝ) ≤ 2 :=
    (sq_le_sq₀ (sqrt_nonneg 2) (by norm_num)).mp (by rw [sq_sqrt (by norm_num)]; norm_num)
  exact (strictRunSync_switch_gate_toll_le_sqrt_two hs hj hopp).trans
    (mul_le_mul_of_nonneg_right hsq2 hRL)

/-- 整链换轨门弦放宽界：`toll bs[j].outGate ≤ 4 * (R - L)`。 -/
theorem strictRunSync_switch_gate_toll_le_four {L R : ℝ} {ss : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync L ss R bs) {j : ℕ} (hj : j + 1 < bs.length)
    (hopp : bs[j].ctr 1 * bs[j + 1].ctr 1 ≤ 0) :
    toll bs[j].outGate ≤ 4 * (R - L) := by
  obtain ⟨hL₁, hR₁⟩ := strictRunSync_axis_interval_in_LR hs j (by omega)
  have hRL : 0 ≤ R - L := by
    have h1 : bs[j].leftX ≤ bs[j].rightX := by
      unfold BoundDisk.leftX BoundDisk.rightX DiskData.leftX DiskData.rightX
      linarith [mul_nonneg bs[j].d.hr (sin_nonneg_of_nonneg_of_le_pi bs[j].d.ha bs[j].d.bound)]
    linarith
  linarith [strictRunSync_switch_gate_toll_le_two hs hj hopp]

/-- 直接从 `StrictRun L ss R` 出发的换轨门弦界：存在逐项同步 `bs`，
    满足对所有异号相邻圆盘 `j` 均有 `toll bs[j].outGate ≤ 2 * (R - L)`。 -/
theorem strictRun_exists_sync_switch_gate_toll_le_two {L R : ℝ} {ss : List Step}
    (h : StrictRun L ss R) :
    ∃ bs : List BoundDisk, StrictRunSync L ss R bs ∧
      ∀ (j : ℕ) (hj : j + 1 < bs.length),
        bs[j].ctr 1 * bs[j + 1].ctr 1 ≤ 0 →
        toll bs[j].outGate ≤ 2 * (R - L) := by
  obtain ⟨bs, hsync⟩ := strictRunSync_of_strictRun h
  exact ⟨bs, hsync, fun j hj hopp => strictRunSync_switch_gate_toll_le_two hsync hj hopp⟩

/-- 直接从 `StrictRun L ss R` 出发，用 `ss[j].gate` 表述的换轨门弦界。 -/
theorem strictRunSync_switch_step_gate_le_two {L R : ℝ} {ss : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync L ss R bs) {j : ℕ} (hj : j + 1 < bs.length)
    (hopp : bs[j].ctr 1 * bs[j + 1].ctr 1 ≤ 0) :
    (ss[j]'(by rw [← hs.length_eq]; omega)).gate ≤ 2 * (R - L) := by
  have heq := hs.step_getElem j (by omega)
  rw [heq]
  exact strictRunSync_switch_gate_toll_le_two hs hj hopp

/-! ## 5. 非空洞性与必要性检验 -/

/-- 必要性反例：若取消上下异号假设 `hopp`，即便两盘真实 `DiskData` 共享门 `q`
    且轴截区间均严格在 `[0, 1]` 内，门弦 `toll q` 仍可严格大于 `4 * (1 - 0)`。
    构造：取 `a = 5 * π / 6`（`sin a = 1/2`, `cos a = -√3/2 < 0`），`r = 5` 的重合圆心附近；
    取上端 `t = 0`（高 `5 * (1 + √3/2) > 5`），下端 `t = π / 6`（在轴上，高 `0`），
    两圆 `x = 1/2` 附近（实际上轴截 `[1/2 - 5/2, 1/2 + 5/2] = [-2, 3]`，
    改取 `r = 10` 使得 `sin a = 1/20`、`a` 接近 `π` 即可让轴截精确为 `[0, 1]`！）。 -/
theorem same_side_ctr_unbounded :
    ∃ (p q z : Sites) (d₁ : DiskData p q) (d₂ : DiskData q z),
      0 ≤ d₁.leftX ∧ d₁.rightX ≤ 1 ∧
      0 ≤ d₂.leftX ∧ d₂.rightX ≤ 1 ∧
      0 < d₁.ctr 1 ∧ 0 < d₂.ctr 1 ∧
      4 * (1 - 0) < toll q := by
  let r : ℝ := 5
  let s : ℝ := 1 / 10
  let a : ℝ := π - arcsin s
  have hs0 : 0 < s := by norm_num
  have hs1 : s ≤ 1 := by norm_num
  have hsin_arcsin : sin (arcsin s) = s := sin_arcsin (by linarith) hs1
  have harcsin_pos : 0 < arcsin s := arcsin_pos.mpr hs0
  have harcsin_le : arcsin s < π / 2 := arcsin_lt_pi_div_two.mpr (by norm_num)
  have ha0 : 0 ≤ a := by dsimp [a]; linarith [Real.pi_pos]
  have hapi : a ≤ π := by dsimp [a]; linarith
  have hsin_a : sin a = s := by
    dsimp [a]
    rw [sin_pi_sub, hsin_arcsin]
  have hcos_a : cos a < 0 := by
    dsimp [a]
    rw [cos_pi_sub]
    have hcp : 0 < cos (arcsin s) := cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], harcsin_le⟩
    linarith
  have hrad_true : radian a true = a := rfl
  have hrad_false : radian a false = arcsin s := by
    dsimp [radian, a]; ring
  let q : Sites := fun i => xyArc (1 / 2) r a i 0
  let d : DiskData q q := {
    x := 1 / 2
    r := r
    a := a
    hr := by norm_num
    ha := ha0
    bound := hapi
    u := fun _ => 0
    v := fun _ => 0
    lo := fun i => by cases i <;> simp [radian] <;> linarith
    order := fun _ => le_rfl
    hi := fun i => by cases i <;> simp [radian] <;> linarith
    start := fun _ => rfl
    stop := fun _ => rfl
  }
  refine ⟨q, q, q, d, d, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show 0 ≤ 1 / 2 - r * sin a; rw [hsin_a]; norm_num [r, s]
  · show 1 / 2 + r * sin a ≤ 1; rw [hsin_a]; norm_num [r, s]
  · show 0 ≤ 1 / 2 - r * sin a; rw [hsin_a]; norm_num [r, s]
  · show 1 / 2 + r * sin a ≤ 1; rw [hsin_a]; norm_num [r, s]
  · show 0 < -r * cos a; nlinarith
  · show 0 < -r * cos a; nlinarith
  · have hqtop : 5 < q true 1 := by
      simp only [q, xyArc, xy1, ↓reduceIte, one_mul, cos_zero, hrad_true]
      nlinarith
    have hqbot : q false 1 ≤ 0 := by
      simp only [q, xyArc, xy1, Bool.false_eq_true, ↓reduceIte, neg_one_mul, cos_zero, hrad_false]
      have hc1 : cos (arcsin s) ≤ 1 := cos_le_one _
      nlinarith
    have hdiff : 5 < q true 1 - q false 1 := by linarith
    have hle : q true 1 - q false 1 ≤ dist (q true) (q false) := by
      have hsq : (q true 1 - q false 1) ^ 2 ≤ dist (q true) (q false) ^ 2 := by
        rw [dist_eq_norm, norm2]
        simp only [PiLp.sub_apply]
        nlinarith
      exact (sq_le_sq₀ (by linarith) dist_nonneg).mp hsq
    change 4 * (1 - 0) < dist (q true) (q false)
    linarith

/-- 非空洞性正例：圆心位于轴上的半圆盘共享垂直直径门时，
    `d₁.ctr 1 * d₂.ctr 1 = 0 ≤ 0` 且轴截在 `[0, 1]` 内，满足 `gate_toll_le_sqrt_two_of_opp_ctr`。 -/
theorem opp_ctr_nonvacuous_example :
    ∃ (p q z : Sites) (d₁ : DiskData p q) (d₂ : DiskData q z),
      0 ≤ d₁.leftX ∧ d₁.rightX ≤ 1 ∧
      0 ≤ d₂.leftX ∧ d₂.rightX ≤ 1 ∧
      d₁.ctr 1 * d₂.ctr 1 ≤ 0 ∧
      toll q ≤ √2 * (1 - 0) := by
  let q : Sites := fun i => xyArc (1 / 2) (1 / 2) (π / 2) i 0
  let d : DiskData q q := {
    x := 1 / 2
    r := 1 / 2
    a := π / 2
    hr := by norm_num
    ha := by linarith [Real.pi_pos]
    bound := by linarith [Real.pi_pos]
    u := fun _ => 0
    v := fun _ => 0
    lo := fun i => by cases i <;> simp [radian] <;> linarith [Real.pi_pos]
    order := fun _ => le_rfl
    hi := fun i => by cases i <;> simp [radian] <;> linarith [Real.pi_pos]
    start := fun _ => rfl
    stop := fun _ => rfl
  }
  have hL : 0 ≤ d.leftX := by simp [d, DiskData.leftX]
  have hR : d.rightX ≤ 1 := by simp [d, DiskData.rightX]; norm_num
  have hctr : d.ctr 1 * d.ctr 1 ≤ 0 := by simp [d, DiskData.ctr]
  exact ⟨q, q, q, d, d, hL, hR, hL, hR, hctr,
    gate_toll_le_sqrt_two_of_opp_ctr d d hL hR hL hR hctr⟩

#print axioms one_sub_cos_le_sin
#print axioms xyArc_bounds_of_le_pi_div_two
#print axioms start_true_bounds_of_ctr_nonpos
#print axioms stop_true_bounds_of_ctr_nonpos
#print axioms start_false_bounds_of_ctr_nonneg
#print axioms stop_false_bounds_of_ctr_nonneg
#print axioms gate_toll_le_sqrt_two_of_opp_ctr
#print axioms gate_toll_le_two_of_opp_ctr
#print axioms gate_toll_le_four_of_opp_ctr
#print axioms axis_interval_strict_mono
#print axioms strictRunSync_axis_interval_in_LR
#print axioms strictRunSync_switch_gate_toll_le_sqrt_two
#print axioms strictRunSync_switch_gate_toll_le_two
#print axioms strictRunSync_switch_gate_toll_le_four
#print axioms strictRun_exists_sync_switch_gate_toll_le_two
#print axioms strictRunSync_switch_step_gate_le_two
#print axioms same_side_ctr_unbounded
#print axioms opp_ctr_nonvacuous_example

end
end DT.Lean17N
