import Joint19

/-!
# Lean20D：从 `G, H` 处的 `s.x, s.r, s.O`、角、`k` 有理小盒导出几何量、无相消宽度 `m` 与尾界前提

命名空间：`DT.Lean20D`
唯一写入目录：`scratch/Lean20D`

## 核心结构

1. **精确几何恒等式（零数值假设，直接接 `DT.Path19.Ideal`、`DT.Turn`、`DT`、`DT.Lean13E`）**：
   - 不动点 `E = glueFixedPoint T pbH k` 的无冗余标量闭式及误差收缩增量式：
     `E 0 = (T 0 - k * pbH 0) / (1 - k) = T 0 + (k / (1 - k)) * (T 0 - pbH 0)`，
     `E 1 = (T 1 + k * pbH 1) / (1 + k) = T 1 - (k / (1 + k)) * (T 1 - pbH 1)`。
   - 真实几何量对应：`simIter E k 1 pbH = T`、`simIter E k 1 ptH = W`（复用 `first_copy_glue_top`），
     并导出消除 `1.06` 级相消的核心宽度恒等式：
     `m := dist (simIter E k 1 T) W = k * dist (s.rail 1 G) (s.rail 1 H)`。
   - 换向圆心 `O* = switchCenter T r* G B`、出口 `W = switchExit O* r* H α` 的精确坐标式，
     以及消除 `r*²` 相消的精确差值恒等式：
     `dist E O* ^ 2 - r* ^ 2 = 2 * r* * ((E 0 - T 0) * cos (G + B) + (E 1 - T 1) * sin (G + B)) + ((E 0 - T 0) ^ 2 + (E 1 - T 1) ^ 2)`。
   - 直接从 `Ideal` 提取 `gTIv, bTIv, aTIv, hTIv, xgTIv, xhTIv` 紧包围及全部正性/区间归属。

2. **有理闭区间算术（`QBox`）与 `Lean18N` 高阶 Maclaurin 三角包围**：
   - 纯 `ℚ` 区间组合子 `QBox.add, sub, mulNN, mulNPNN, divPos, sqNN, sqNP, scalePos, mem_sqrt_of_sq`
     及对应实数可靠性引理，避免 `ℝ` 上 `nlinarith` 的重复展开开销。
   - 复用 `DT.Lean18N.cos_bounds_12`、`sin_bounds_11_nn`、`sin_bounds_11_np`，结合 `cos`/`sin` 在 `[-π/2, 0]`、`[0, π/2]` 上的单调性，
     从 `Ideal` 自带的 `gTIv, bTIv, aTIv, hTIv, xgTIv, xhTIv` 无需任何外部假设推出 `1e-9` 级精确三角与 `sqrt(1 - x²)` 有理包围。

3. **具体输入精度实例与尾界全闭合**：
   - 主实例 `r, O, k` 采用半宽 `1e-7` 的具体有理小盒（`k` 可独立输入，也可由 `scale_box_from_ideal_and_r` 直接从 `Ideal` + `rG, rH` 推出），
     严格导出 `T, ptH, pbH, E, ‖E‖, m, r*, O*, W, dist E O* - r*, dist E O* + r*, dist O* (mirrorX E) - r*` 的 `1e-8` 级包围，以及：
     - `1.06 < E 0`、`1.066 < ‖E‖`、`0.000758 < m ∧ m < 0.000759`
     - `0.036 < k ∧ k < 0.038`、`0 < O* 0`
     - `1.80 * m < dist E O* - r*`、`dist E O* + r* < 1562 * m`、`0.99 < dist O* (mirrorX E) - r*`
     - 直接串联 `DT.concrete_param_tail_ineqs` 闭合全部 7 条尾界/半平面不等式！
   - 另给出宽松对比定理 `basic_bounds_from_ideal_and_rO_k_1e6`：证明仅针对 `1.06 < E 0`、`1.066 < ‖E‖`、
     `0.000758 < m < 0.000759`、`dist E O* + r* < 1562 * m`、`0.99 < dist O* (mirrorX E) - r*`、`0 < O* 0`，
     输入 `r, O, k` 半宽放宽至 `1e-6` 亦足以闭合。

零 `sorry`、零 `admit`、零 `native_decide`、零自定义公理、不做 ODE 积分。
-/

open Real Set Filter Topology Metric DT.Lean17J DT.Turn DelaunayLean.ExactUpper

namespace DT.Lean20D

noncomputable section

open DT DT.Anchored19 DT.Transfer19 DT.Path19 DT.Lean13E

/-! ## 第一部分：精确几何恒等式（零数值假设） -/

/-- `glueFixedPoint` 第 0 分量的无冗余标量闭式（消去 `1 - k²`）：
    `E 0 = (T 0 - k * pbH 0) / (1 - k)`。 -/
theorem glueFixedPoint_coord_zero {T pbH : P} {k : ℝ} (hk1 : k ≠ 1) (hkm1 : k ≠ -1) :
    glueFixedPoint T pbH k 0 = (T 0 - k * pbH 0) / (1 - k) := by
  have h1 : 1 - k ≠ 0 := sub_ne_zero.mpr hk1.symm
  have h2 : 1 + k ≠ 0 := by intro h; apply hkm1; linarith
  have h1k2 : 1 - k ^ 2 ≠ 0 := by
    have : 1 - k ^ 2 = (1 - k) * (1 + k) := by ring
    rw [this]; exact mul_ne_zero h1 h2
  unfold glueFixedPoint
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, flip, smul_eq_mul,
    one_mul, neg_mul, ↓reduceIte, one_ne_zero]
  field_simp [h1, h2, h1k2]
  ring

/-- `glueFixedPoint` 第 1 分量的无冗余标量闭式（消去 `1 - k²`）：
    `E 1 = (T 1 + k * pbH 1) / (1 + k)`。 -/
theorem glueFixedPoint_coord_one {T pbH : P} {k : ℝ} (hk1 : k ≠ 1) (hkm1 : k ≠ -1) :
    glueFixedPoint T pbH k 1 = (T 1 + k * pbH 1) / (1 + k) := by
  have h1 : 1 - k ≠ 0 := sub_ne_zero.mpr hk1.symm
  have h2 : 1 + k ≠ 0 := by intro h; apply hkm1; linarith
  have h1k2 : 1 - k ^ 2 ≠ 0 := by
    have : 1 - k ^ 2 = (1 - k) * (1 + k) := by ring
    rw [this]; exact mul_ne_zero h1 h2
  unfold glueFixedPoint
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, flip, smul_eq_mul,
    one_mul, neg_mul, ↓reduceIte, one_ne_zero]
  field_simp [h1, h2, h1k2]
  ring

/-- `glueFixedPoint` 第 0 分量增量形式（将输入差误差乘以 `k / (1 - k)`）。 -/
theorem glueFixedPoint_delta_zero {T pbH : P} {k : ℝ} (hk1 : k ≠ 1) (hkm1 : k ≠ -1) :
    glueFixedPoint T pbH k 0 = T 0 + (k / (1 - k)) * (T 0 - pbH 0) := by
  have h1 : 1 - k ≠ 0 := sub_ne_zero.mpr hk1.symm
  rw [glueFixedPoint_coord_zero hk1 hkm1]
  field_simp [h1]
  ring

/-- `glueFixedPoint` 第 1 分量增量形式（将输入差误差乘以 `k / (1 + k)`）。 -/
theorem glueFixedPoint_delta_one {T pbH : P} {k : ℝ} (hk1 : k ≠ 1) (hkm1 : k ≠ -1) :
    glueFixedPoint T pbH k 1 = T 1 - (k / (1 + k)) * (T 1 - pbH 1) := by
  have h2 : 1 + k ≠ 0 := by intro h; apply hkm1; linarith
  rw [glueFixedPoint_coord_one hk1 hkm1]
  field_simp [h2]
  ring

/-- `simIter E k 1 z` 与 `glueMap T pbH k z` 逐点相等。 -/
theorem simIter_one_eq_glueMap {T pbH : P} {k : ℝ} (hk : 0 < k) (hk1 : k < 1) (z : P) :
    simIter (glueFixedPoint T pbH k) k 1 z = glueMap T pbH k z := by
  rw [← glueSimilar_iterate_eq_simIter hk hk1 1 z]
  simp only [Function.iterate_one]
  exact glueSimilar_f_eq T pbH k hk z

/-- 从 `DT.Path19.Ideal` 提取全部已有紧根盒、区间归属与正性。 -/
theorem ideal_domains {U X G B : ℝ} {s : StripData} (a : Ideal U X G B s) :
    gTIv.mem G ∧ bTIv.mem B ∧ aTIv.mem (switchA B) ∧ hTIv.mem (hOf G B) ∧
    xgTIv.mem (s.x G) ∧ xhTIv.mem (s.x (hOf G B)) ∧
    hOf G B = -G - B + switchA B ∧
    s.lo < -X ∧ -X ≤ hOf G B ∧ hOf G B ≤ G ∧ G < s.hi ∧
    G ∈ Icc s.lo s.hi ∧ hOf G B ∈ Icc s.lo s.hi ∧
    0 < s.r G ∧ 0 < s.r (hOf G B) ∧
    0 < s.x G ∧ s.x G < 1 ∧ 0 < s.x (hOf G B) ∧ s.x (hOf G B) < 1 ∧
    0 < sin (switchA B) ∧ sin (switchA B) < sin B ∧
    0 < switchRadius (s.r G) (s.x G) B ∧
    scale s G B ∈ Ioo (0 : ℝ) 1 := by
  have e := a.sel
  have hgT : gTIv.mem G := by
    have h1 := abs_le.mp e.stat.2.2.2.2.2.1
    unfold gTIv Iv.mem; unfold GGR RTIGHTR at h1
    exact ⟨by push_cast; rw [sub_div]; linarith [h1.1], by push_cast; rw [add_div]; linarith [h1.2]⟩
  have hbT : bTIv.mem B := by
    have h1 := abs_le.mp e.stat.2.2.2.2.2.2.1
    unfold bTIv Iv.mem; unfold BBR RTIGHTR at h1
    exact ⟨by push_cast; rw [sub_div]; linarith [h1.1], by push_cast; rw [add_div]; linarith [h1.2]⟩
  have haT : aTIv.mem (switchA B) := e.stat.2.2.2.2.2.2.2.2.1
  have hhT : hTIv.mem (hOf G B) := e.stat.2.2.2.2.2.2.2.2.2.1
  have hxgT : xgTIv.mem (s.x G) := e.stat.2.2.2.2.2.2.2.2.2.2.1
  have hxhT : xhTIv.mem (s.x (hOf G B)) := e.stat.2.2.2.2.2.2.2.2.2.2.2
  have hXlo := (DT.dottie_X_bounds e.a.hx e.a.eq).1
  have hG_lo : (-0.284 : ℝ) ≤ G := le_trans (by unfold gTIv GGZ RTIGHTZ SR S; norm_num) hgT.1
  have hG_hi : G ≤ (-0.283 : ℝ) := le_trans hgT.2 (by unfold gTIv GGZ RTIGHTZ SR S; norm_num)
  have hH_lo : (-0.40 : ℝ) ≤ hOf G B := le_trans (by unfold hTIv SR S; norm_num) hhT.1
  have hH_hi : hOf G B ≤ (-0.39 : ℝ) := le_trans hhT.2 (by unfold hTIv SR S; norm_num)
  have hlo : s.lo < -X := by linarith [a.lo]
  have hXH : -X ≤ hOf G B := by linarith [hXlo, hH_lo]
  have hHG : hOf G B ≤ G := by linarith [hH_hi, hG_lo]
  have hhi : G < s.hi := by linarith [a.hi, hG_hi]
  have hG_in : G ∈ Icc s.lo s.hi := ⟨by linarith, by linarith⟩
  have hH_in : hOf G B ∈ Icc s.lo s.hi := ⟨by linarith, by linarith⟩
  have hxG_pos : 0 < s.x G := lt_of_lt_of_le (by unfold xgTIv SR S; norm_num) hxgT.1
  have hxG_lt1 : s.x G < 1 := lt_of_le_of_lt hxgT.2 (by unfold xgTIv SR S; norm_num)
  have hxH_pos : 0 < s.x (hOf G B) := lt_of_lt_of_le (by unfold xhTIv SR S; norm_num) hxhT.1
  have hxH_lt1 : s.x (hOf G B) < 1 := lt_of_le_of_lt hxhT.2 (by unfold xhTIv SR S; norm_num)
  have ha_pos : 0 < switchA B := lt_of_lt_of_le (by unfold aTIv SR S; norm_num) haT.1
  have ha_lt_B : switchA B < B := lt_of_le_of_lt haT.2
    (lt_of_lt_of_le (by unfold aTIv bTIv BBZ RTIGHTZ SR S; norm_num) hbT.1)
  have hB_le : B ≤ π / 2 := le_trans hbT.2 (by unfold bTIv BBZ RTIGHTZ SR S; linarith [pi_gt_three])
  have hsinA_pos : 0 < sin (switchA B) := sin_pos_of_pos_of_lt_pi ha_pos (by linarith [ha_lt_B, hB_le, pi_pos])
  have hsinA_lt : sin (switchA B) < sin B :=
    sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) hB_le ha_lt_B
  have hrG_pos : 0 < s.r G := s.hr_pos G hG_in
  have hrH_pos : 0 < s.r (hOf G B) := s.hr_pos (hOf G B) hH_in
  have hrS_pos : 0 < switchRadius (s.r G) (s.x G) B := by
    unfold switchRadius
    exact div_pos (mul_pos hrG_pos hxG_pos) (hsinA_pos.trans hsinA_lt)
  exact ⟨hgT, hbT, haT, hhT, hxgT, hxhT, rfl, hlo, hXH, hHG, hhi, hG_in, hH_in,
    hrG_pos, hrH_pos, hxG_pos, hxG_lt1, hxH_pos, hxH_lt1, hsinA_pos, hsinA_lt, hrS_pos, a.k⟩

/-- 上轨两分量展开公式（使用 `s.rail_top_eq_stripTop`，无需 `arcsin`）。 -/
theorem rail_top_coords (s : StripData) (g : ℝ) (hx : s.x g ∈ Icc (-1 : ℝ) 1) :
    s.rail 1 g 0 = s.O g 0 + s.r g * (cos g * sqrt (1 - s.x g ^ 2) - sin g * s.x g) ∧
    s.rail 1 g 1 = s.O g 1 + s.r g * (sin g * sqrt (1 - s.x g ^ 2) + cos g * s.x g) := by
  rw [s.rail_top_eq_stripTop]
  constructor
  · simp only [stripTop, unitVec, vec2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Real.cos_add, Real.cos_arcsin, Real.sin_arcsin hx.1 hx.2]
    norm_num
  · simp only [stripTop, unitVec, vec2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Real.sin_add, Real.cos_arcsin, Real.sin_arcsin hx.1 hx.2]
    norm_num

/-- 下轨两分量展开公式（使用 `s.rail_bot_eq_stripBot`，无需 `arcsin`）。 -/
theorem rail_bot_coords (s : StripData) (g : ℝ) (hx : s.x g ∈ Icc (-1 : ℝ) 1) :
    s.rail (-1) g 0 = s.O g 0 + s.r g * (cos g * sqrt (1 - s.x g ^ 2) + sin g * s.x g) ∧
    s.rail (-1) g 1 = s.O g 1 + s.r g * (sin g * sqrt (1 - s.x g ^ 2) - cos g * s.x g) := by
  rw [s.rail_bot_eq_stripBot]
  constructor
  · simp only [stripBot, unitVec, vec2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Real.cos_sub, Real.cos_arcsin, Real.sin_arcsin hx.1 hx.2]
    norm_num
  · simp only [stripBot, unitVec, vec2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Real.sin_sub, Real.cos_arcsin, Real.sin_arcsin hx.1 hx.2]
    norm_num

/-- 换向圆心 `O* = switchCenter T r* G B` 的两分量精确公式。 -/
theorem switchCenter_coords (T : P) (rStar G B : ℝ) :
    switchCenter T rStar G B 0 = T 0 - rStar * cos (G + B) ∧
    switchCenter T rStar G B 1 = T 1 - rStar * sin (G + B) := by
  constructor <;> simp [switchCenter, unitVec, vec2]

/-- 换向出口 `W = switchExit (switchCenter T r* G B) r* H α` 的两分量精确公式。 -/
theorem switchExit_coords {T : P} {rStar G B α H : ℝ} (hH : H = -G - B + α) :
    switchExit (switchCenter T rStar G B) rStar H α 0 =
      T 0 - 2 * rStar * sin α * sin H ∧
    switchExit (switchCenter T rStar G B) rStar H α 1 =
      T 1 - 2 * rStar * sin α * cos H := by
  have hv := switch_exit_vec (T := T) (r_star := rStar) hH
  have h0 := congrArg (fun p : P => p 0) hv
  have h1 := congrArg (fun p : P => p 1) hv
  simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
    normalVec, vec2, Real.sin_neg, Real.cos_neg, ↓reduceIte, one_ne_zero] at h0 h1
  exact ⟨by linarith, by linarith⟩

/-- 缩放因子 `scale s G B` 的显式分式形式。 -/
theorem scale_explicit (s : StripData) (G B : ℝ) :
    scale s G B =
      s.r G * s.x G * sin (switchA B) / (sin B * s.r (hOf G B) * s.x (hOf G B)) := by
  unfold scale glueScale switchRadius
  ring

/-- `point s G B` 两分量的无冗余闭式与误差收缩增量式。 -/
theorem point_coords_of_ideal {U X G B : ℝ} {s : StripData} (a : Ideal U X G B s) :
    let k := scale s G B
    let T := s.rail 1 G
    let pbH := s.rail (-1) (hOf G B)
    point s G B 0 = (T 0 - k * pbH 0) / (1 - k) ∧
    point s G B 1 = (T 1 + k * pbH 1) / (1 + k) ∧
    point s G B 0 = T 0 + (k / (1 - k)) * (T 0 - pbH 0) ∧
    point s G B 1 = T 1 - (k / (1 + k)) * (T 1 - pbH 1) := by
  have hk1 : scale s G B ≠ 1 := a.k.2.ne
  have hkm1 : scale s G B ≠ -1 := by linarith [a.k.1]
  exact ⟨glueFixedPoint_coord_zero hk1 hkm1, glueFixedPoint_coord_one hk1 hkm1,
    glueFixedPoint_delta_zero hk1 hkm1, glueFixedPoint_delta_one hk1 hkm1⟩

/-- **真实几何量对应与无相消宽度恒等式**：
    在 `DT.Path19.Ideal` 下，`simIter E k 1` 在 `p_b(H), p_t(H)` 上分别精确落在 `T, W`，
    且 `m = dist (simIter E k 1 T) W = k * dist (s.rail 1 G) (s.rail 1 H)`（消除 `1.06` 级相消！）。 -/
theorem ideal_glue_and_width_eq {U X G B : ℝ} {s : StripData} (a : Ideal U X G B s) :
    let H := hOf G B
    let α := switchA B
    let k := scale s G B
    let E := point s G B
    let T := s.rail 1 G
    let ptH := s.rail 1 H
    let pbH := s.rail (-1) H
    let rStar := switchRadius (s.r G) (s.x G) B
    let OStar := switchCenter T rStar G B
    let W := switchExit OStar rStar H α
    simIter E k 1 pbH = T ∧
    simIter E k 1 ptH = W ∧
    simIter E k 1 T - W = k • conjY (T - ptH) ∧
    dist (simIter E k 1 T) W = k * dist T ptH := by
  have d := ideal_domains a
  intro H α k E T ptH pbH rStar OStar W
  have hk0 : 0 < k := a.k.1
  have hk1 : k < 1 := a.k.2
  have hξH : s.x H ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
     le_of_lt d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hrH_ne : s.r H ≠ 0 := d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.ne'
  have hxH_ne : s.x H ≠ 0 := d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.ne'
  have hE_eq : E = glueFixedPoint T pbH k := rfl
  have hpb : simIter E k 1 pbH = T := by
    rw [hE_eq, simIter_one_eq_glueMap hk0 hk1]
    exact first_copy_glue_bot T pbH k
  have hpt : simIter E k 1 ptH = W := by
    rw [hE_eq, simIter_one_eq_glueMap hk0 hk1]
    have htop := first_copy_glue_top (O := s.O) (r := s.r) (ξ := s.x) (T := T)
      (r_star := rStar) (G := G) (D := B) (α := α) (H := H)
      rfl hξH hrH_ne hxH_ne
    rw [← s.rail_top_eq_stripTop, ← s.rail_bot_eq_stripBot] at htop
    exact htop
  have hvec : simIter E k 1 T - W = k • conjY (T - ptH) := by
    rw [← hpt]
    unfold simIter simStep
    simp only [Function.iterate_one]
    rw [add_sub_add_left_eq_sub, ← smul_sub, ← conjY_sub]
    congr 2; abel
  have hdist : dist (simIter E k 1 T) W = k * dist T ptH := by
    rw [← hpt, simIter_dist hk0.le 1 T ptH, pow_one]
  exact ⟨hpb, hpt, hvec, hdist⟩

/-- `‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2`。 -/
private lemma norm_sq_eq (v : P) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [norm2]; ring

/-- `dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2`。 -/
private lemma dist_sq_eq (u v : P) : dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_eq]
  simp only [PiLp.sub_apply]

/-- **消去 `r*²` 相消的精确圆外距恒等式**：
    对 `O* = switchCenter T r* G B`，恒有
    `dist E O* ^ 2 - r* ^ 2 = 2 * r* * ((E 0 - T 0) * cos (G + B) + (E 1 - T 1) * sin (G + B)) + ((E 0 - T 0) ^ 2 + (E 1 - T 1) ^ 2)`。 -/
theorem dist_switchCenter_sq_sub_r_sq (E T : P) (rStar G B : ℝ) :
    let OStar := switchCenter T rStar G B
    dist E OStar ^ 2 - rStar ^ 2 =
      2 * rStar * ((E 0 - T 0) * cos (G + B) + (E 1 - T 1) * sin (G + B)) +
      ((E 0 - T 0) ^ 2 + (E 1 - T 1) ^ 2) := by
  intro OStar
  have hO := switchCenter_coords T rStar G B
  rw [dist_sq_eq, hO.1, hO.2]
  have hcs : cos (G + B) ^ 2 + sin (G + B) ^ 2 = 1 := Real.cos_sq_add_sin_sq (G + B)
  linear_combination rStar ^ 2 * hcs

/-- **无 `r*²` 相消的精确 `dist E O* - r*` 表达式**（当 `r* > 0`）。 -/
theorem dist_switchCenter_sub_r_eq (E T : P) {rStar G B : ℝ} (hr : 0 < rStar) :
    let OStar := switchCenter T rStar G B
    dist E OStar - rStar =
      (2 * rStar * ((E 0 - T 0) * cos (G + B) + (E 1 - T 1) * sin (G + B)) +
        ((E 0 - T 0) ^ 2 + (E 1 - T 1) ^ 2)) / (dist E OStar + rStar) := by
  intro OStar
  have hden : dist E OStar + rStar ≠ 0 := by linarith [dist_nonneg (x := E) (y := OStar)]
  rw [eq_div_iff hden]
  linarith [dist_switchCenter_sq_sub_r_sq E T rStar G B]

/-- 左右端点距离恒等式：`dist (mirrorX E) E = 2 * E 0`。 -/
theorem dist_mirrorX_point_of_ideal {U X G B : ℝ} {s : StripData} (a : Ideal U X G B s) :
    dist (mirrorX (point s G B)) (point s G B) = 2 * point s G B 0 :=
  dist_mirrorX_self a.positive.le

/-! ## 第二部分：纯 `ℚ` 有理闭区间算术（`QBox`）与 `Lean18N` 三角 Maclaurin 包围 -/

/-- 有理闭区间 `[lo, hi]`。 -/
structure QBox where
  lo : ℚ
  hi : ℚ

def QBox.mem (b : QBox) (x : ℝ) : Prop := (b.lo : ℝ) ≤ x ∧ x ≤ (b.hi : ℝ)

def QBox.add (a b : QBox) : QBox := ⟨a.lo + b.lo, a.hi + b.hi⟩
def QBox.sub (a b : QBox) : QBox := ⟨a.lo - b.hi, a.hi - b.lo⟩
def QBox.mulNN (a b : QBox) : QBox := ⟨a.lo * b.lo, a.hi * b.hi⟩
def QBox.mulNPNN (a b : QBox) : QBox := ⟨a.lo * b.hi, a.hi * b.lo⟩
def QBox.divPos (a b : QBox) : QBox := ⟨a.lo / b.hi, a.hi / b.lo⟩
def QBox.sqNN (a : QBox) : QBox := ⟨a.lo ^ 2, a.hi ^ 2⟩
def QBox.sqNP (a : QBox) : QBox := ⟨a.hi ^ 2, a.lo ^ 2⟩
def QBox.scalePos (c : ℚ) (a : QBox) : QBox := ⟨c * a.lo, c * a.hi⟩
def QBox.oneSub (a : QBox) : QBox := ⟨1 - a.hi, 1 - a.lo⟩
def QBox.oneAdd (a : QBox) : QBox := ⟨1 + a.lo, 1 + a.hi⟩

def QBox.mulGen (a b : QBox) : QBox :=
  ⟨min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)),
   max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))⟩

lemma QBox.mem_mono {a b : QBox} {x : ℝ} (hx : a.mem x)
    (hlo : b.lo ≤ a.lo) (hhi : a.hi ≤ b.hi) : b.mem x :=
  ⟨(by exact_mod_cast hlo : (b.lo : ℝ) ≤ (a.lo : ℝ)).trans hx.1,
   hx.2.trans (by exact_mod_cast hhi : (a.hi : ℝ) ≤ (b.hi : ℝ))⟩

lemma QBox.mem_add {a b : QBox} {x y : ℝ} (hx : a.mem x) (hy : b.mem y) :
    (a.add b).mem (x + y) := by
  unfold QBox.mem QBox.add; constructor <;> push_cast <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma QBox.mem_sub {a b : QBox} {x y : ℝ} (hx : a.mem x) (hy : b.mem y) :
    (a.sub b).mem (x - y) := by
  unfold QBox.mem QBox.sub; constructor <;> push_cast <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma QBox.mem_mulNN {a b : QBox} {x y : ℝ} (hx : a.mem x) (hy : b.mem y)
    (ha : 0 ≤ a.lo) (hb : 0 ≤ b.lo) :
    (a.mulNN b).mem (x * y) := by
  have haR : (0 : ℝ) ≤ a.lo := by exact_mod_cast ha
  have hbR : (0 : ℝ) ≤ b.lo := by exact_mod_cast hb
  unfold QBox.mem QBox.mulNN
  constructor
  · push_cast; exact mul_le_mul hx.1 hy.1 hbR (haR.trans hx.1)
  · push_cast; exact mul_le_mul hx.2 hy.2 (hbR.trans hy.1) (haR.trans (hx.1.trans hx.2))

lemma QBox.mem_mulNPNN {a b : QBox} {x y : ℝ} (hx : a.mem x) (hy : b.mem y)
    (ha : a.hi ≤ 0) (hb : 0 ≤ b.lo) :
    (a.mulNPNN b).mem (x * y) := by
  have haR : (a.hi : ℝ) ≤ 0 := by exact_mod_cast ha
  have hbR : (0 : ℝ) ≤ b.lo := by exact_mod_cast hb
  unfold QBox.mem QBox.mulNPNN
  constructor <;> push_cast <;> nlinarith [hx.1, hx.2, hy.1, hy.2]

lemma QBox.mem_mulGen {a b : QBox} {x y : ℝ} (hx : a.mem x) (hy : b.mem y) :
    (a.mulGen b).mem (x * y) := by
  unfold QBox.mem QBox.mulGen
  constructor
  · push_cast
    by_cases hy0 : 0 ≤ y
    · have h : (a.lo : ℝ) * y ≤ x * y := mul_le_mul_of_nonneg_right hx.1 hy0
      by_cases ha0 : (0 : ℝ) ≤ a.lo
      · exact ((min_le_left _ _).trans (min_le_left _ _)).trans
          ((mul_le_mul_of_nonneg_left hy.1 ha0).trans h)
      · exact ((min_le_left _ _).trans (min_le_right _ _)).trans
          ((mul_le_mul_of_nonpos_left hy.2 (le_of_not_ge ha0)).trans h)
    · have h : (a.hi : ℝ) * y ≤ x * y := mul_le_mul_of_nonpos_right hx.2 (le_of_not_ge hy0)
      by_cases ha0 : (0 : ℝ) ≤ a.hi
      · exact ((min_le_right _ _).trans (min_le_left _ _)).trans
          ((mul_le_mul_of_nonneg_left hy.1 ha0).trans h)
      · exact ((min_le_right _ _).trans (min_le_right _ _)).trans
          ((mul_le_mul_of_nonpos_left hy.2 (le_of_not_ge ha0)).trans h)
  · push_cast
    by_cases hy0 : 0 ≤ y
    · have h : x * y ≤ (a.hi : ℝ) * y := mul_le_mul_of_nonneg_right hx.2 hy0
      by_cases ha0 : (0 : ℝ) ≤ a.hi
      · exact h.trans ((mul_le_mul_of_nonneg_left hy.2 ha0).trans
          ((le_max_right _ _).trans (le_max_right _ _)))
      · exact h.trans ((mul_le_mul_of_nonpos_left hy.1 (le_of_not_ge ha0)).trans
          ((le_max_left _ _).trans (le_max_right _ _)))
    · have h : x * y ≤ (a.lo : ℝ) * y := mul_le_mul_of_nonpos_right hx.1 (le_of_not_ge hy0)
      by_cases ha0 : (0 : ℝ) ≤ a.lo
      · exact h.trans ((mul_le_mul_of_nonneg_left hy.2 ha0).trans
          ((le_max_right _ _).trans (le_max_left _ _)))
      · exact h.trans ((mul_le_mul_of_nonpos_left hy.1 (le_of_not_ge ha0)).trans
          ((le_max_left _ _).trans (le_max_left _ _)))

lemma QBox.mem_divPos {a b : QBox} {x y : ℝ} (hx : a.mem x) (hy : b.mem y)
    (ha : 0 ≤ a.lo) (hb : 0 < b.lo) :
    (a.divPos b).mem (x / y) := by
  have haR : (0 : ℝ) ≤ a.lo := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b.lo := by exact_mod_cast hb
  unfold QBox.mem QBox.divPos
  constructor
  · push_cast; exact div_le_div₀ (haR.trans hx.1) hx.1 (hbR.trans_le hy.1) hy.2
  · push_cast; exact div_le_div₀ (haR.trans (hx.1.trans hx.2)) hx.2 hbR hy.1

lemma QBox.mem_sqNN {a : QBox} {x : ℝ} (hx : a.mem x) (ha : 0 ≤ a.lo) :
    a.sqNN.mem (x ^ 2) := by
  have haR : (0 : ℝ) ≤ a.lo := by exact_mod_cast ha
  unfold QBox.mem QBox.sqNN
  constructor <;> push_cast <;> nlinarith [hx.1, hx.2]

lemma QBox.mem_sqNP {a : QBox} {x : ℝ} (hx : a.mem x) (ha : a.hi ≤ 0) :
    a.sqNP.mem (x ^ 2) := by
  have haR : (a.hi : ℝ) ≤ 0 := by exact_mod_cast ha
  unfold QBox.mem QBox.sqNP
  constructor <;> push_cast <;> nlinarith [hx.1, hx.2]

lemma QBox.mem_scalePos {c : ℚ} {a : QBox} {x : ℝ} (hc : 0 ≤ c) (hx : a.mem x) :
    (a.scalePos c).mem ((c : ℝ) * x) := by
  have hcR : (0 : ℝ) ≤ c := by exact_mod_cast hc
  unfold QBox.mem QBox.scalePos
  constructor <;> push_cast <;> nlinarith [hx.1, hx.2]

lemma QBox.mem_oneSub {a : QBox} {x : ℝ} (hx : a.mem x) : a.oneSub.mem (1 - x) := by
  unfold QBox.mem QBox.oneSub
  constructor <;> push_cast <;> linarith [hx.1, hx.2]

lemma QBox.mem_oneAdd {a : QBox} {x : ℝ} (hx : a.mem x) : a.oneAdd.mem (1 + x) := by
  unfold QBox.mem QBox.oneAdd
  constructor <;> push_cast <;> linarith [hx.1, hx.2]

lemma QBox.mem_sqrt_of_sq {s : ℝ} {b : QBox} {lo hi : ℚ}
    (hs : 0 ≤ s) (hb : b.mem s) (hl : 0 ≤ lo) (hu : 0 ≤ hi)
    (hlo : lo ^ 2 ≤ b.lo) (hhi : b.hi ≤ hi ^ 2) :
    QBox.mem ⟨lo, hi⟩ (sqrt s) := by
  have hlR : (0 : ℝ) ≤ lo := by exact_mod_cast hl
  have huR : (0 : ℝ) ≤ hi := by exact_mod_cast hu
  have hloR : (lo : ℝ) ^ 2 ≤ s := (by exact_mod_cast hlo : (lo : ℝ) ^ 2 ≤ b.lo).trans hb.1
  have hhiR : s ≤ (hi : ℝ) ^ 2 := hb.2.trans (by exact_mod_cast hhi : (b.hi : ℝ) ≤ (hi : ℝ) ^ 2)
  exact ⟨(Real.le_sqrt hlR hs).mpr hloR, (Real.sqrt_le_iff).mpr ⟨huR, hhiR⟩⟩

lemma QBox.mem_of_sq_mem {x : ℝ} {b : QBox} {lo hi : ℚ}
    (hx : 0 ≤ x) (hb : b.mem (x ^ 2)) (hl : 0 ≤ lo) (hu : 0 ≤ hi)
    (hlo : lo ^ 2 ≤ b.lo) (hhi : b.hi ≤ hi ^ 2) :
    QBox.mem ⟨lo, hi⟩ x := by
  have h := QBox.mem_sqrt_of_sq (sq_nonneg x) hb hl hu hlo hhi
  rwa [Real.sqrt_sq hx] at h

/-- `[l, u] ⊆ [-π/2, 0]` 上 `cos` 递增，配 `Lean18N.cos_bounds_12` 得严格有理包围。 -/
lemma cos_mem_of_neg_Icc {t l u : ℝ} {lo hi : ℚ}
    (ht : l ≤ t ∧ t ≤ u) (hl : -(π / 2) ≤ l) (hu : u ≤ 0)
    (hlo : (lo : ℝ) ≤ DT.Lean18N.cosLo10' l)
    (hhi : DT.Lean18N.cosHi12' u ≤ (hi : ℝ)) :
    QBox.mem ⟨lo, hi⟩ (cos t) := by
  have h1 : cos l ≤ cos t := by
    have := Real.strictAntiOn_cos.antitoneOn
      (⟨by linarith, by linarith [pi_pos]⟩ : -t ∈ Icc 0 π)
      (⟨by linarith, by linarith [pi_pos]⟩ : -l ∈ Icc 0 π) (by linarith)
    simpa [Real.cos_neg] using this
  have h2 : cos t ≤ cos u := by
    have := Real.strictAntiOn_cos.antitoneOn
      (⟨by linarith, by linarith [pi_pos]⟩ : -u ∈ Icc 0 π)
      (⟨by linarith, by linarith [pi_pos]⟩ : -t ∈ Icc 0 π) (by linarith)
    simpa [Real.cos_neg] using this
  exact ⟨hlo.trans ((DT.Lean18N.cos_bounds_12 l).1.trans h1),
    h2.trans ((DT.Lean18N.cos_bounds_12 u).2.trans hhi)⟩

/-- `[l, u] ⊆ [0, π/2]` 上 `cos` 递减，配 `Lean18N.cos_bounds_12` 得严格有理包围。 -/
lemma cos_mem_of_pos_Icc {t l u : ℝ} {lo hi : ℚ}
    (ht : l ≤ t ∧ t ≤ u) (hl : 0 ≤ l) (hu : u ≤ π / 2)
    (hlo : (lo : ℝ) ≤ DT.Lean18N.cosLo10' u)
    (hhi : DT.Lean18N.cosHi12' l ≤ (hi : ℝ)) :
    QBox.mem ⟨lo, hi⟩ (cos t) := by
  have h1 : cos u ≤ cos t := Real.strictAntiOn_cos.antitoneOn
    ⟨by linarith, by linarith [pi_pos]⟩ ⟨by linarith, by linarith [pi_pos]⟩ ht.2
  have h2 : cos t ≤ cos l := Real.strictAntiOn_cos.antitoneOn
    ⟨hl, by linarith [pi_pos]⟩ ⟨by linarith, by linarith [pi_pos]⟩ ht.1
  exact ⟨hlo.trans ((DT.Lean18N.cos_bounds_12 u).1.trans h1),
    h2.trans ((DT.Lean18N.cos_bounds_12 l).2.trans hhi)⟩

/-- `[l, u] ⊆ [-π/2, 0]` 上 `sin` 递增，配 `Lean18N.sin_bounds_11_np` 得严格有理包围。 -/
lemma sin_mem_of_neg_Icc {t l u : ℝ} {lo hi : ℚ}
    (ht : l ≤ t ∧ t ≤ u) (hl : -(π / 2) ≤ l) (hu : u ≤ 0)
    (hlo : (lo : ℝ) ≤ DT.Lean18N.sinLo11' l)
    (hhi : DT.Lean18N.sinHi11' u ≤ (hi : ℝ)) :
    QBox.mem ⟨lo, hi⟩ (sin t) := by
  have h1 : sin l ≤ sin t := Real.strictMonoOn_sin.monotoneOn
    ⟨hl, by linarith [pi_pos]⟩ ⟨by linarith, by linarith [pi_pos]⟩ ht.1
  have h2 : sin t ≤ sin u := Real.strictMonoOn_sin.monotoneOn
    ⟨by linarith, by linarith [pi_pos]⟩ ⟨by linarith, by linarith [pi_pos]⟩ ht.2
  exact ⟨hlo.trans ((DT.Lean18N.sin_bounds_11_np (by linarith)).1.trans h1),
    h2.trans ((DT.Lean18N.sin_bounds_11_np hu).2.trans hhi)⟩

/-- `[l, u] ⊆ [0, π/2]` 上 `sin` 递增，配 `Lean18N.sin_bounds_11_nn` 得严格有理包围。 -/
lemma sin_mem_of_pos_Icc {t l u : ℝ} {lo hi : ℚ}
    (ht : l ≤ t ∧ t ≤ u) (hl : 0 ≤ l) (hu : u ≤ π / 2)
    (hlo : (lo : ℝ) ≤ DT.Lean18N.sinHi11' l)
    (hhi : DT.Lean18N.sinLo11' u ≤ (hi : ℝ)) :
    QBox.mem ⟨lo, hi⟩ (sin t) := by
  have h1 : sin l ≤ sin t := Real.strictMonoOn_sin.monotoneOn
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ ht.1
  have h2 : sin t ≤ sin u := Real.strictMonoOn_sin.monotoneOn
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ ht.2
  exact ⟨hlo.trans ((DT.Lean18N.sin_bounds_11_nn hl).1.trans h1),
    h2.trans ((DT.Lean18N.sin_bounds_11_nn (by linarith)).2.trans hhi)⟩

/-! ## 第三部分：从 `Ideal` 自动推导 `1e-9` 级三角与 `sqrt(1 - x²)` 有理包围 -/

def cosGBox : QBox := ⟨959968205 / 10 ^ 9, 959968214 / 10 ^ 9⟩
def sinGBox : QBox := ⟨-280108986 / 10 ^ 9, -280108960 / 10 ^ 9⟩
def cosHBox : QBox := ⟨921454888 / 10 ^ 9, 921454910 / 10 ^ 9⟩
def sinHBox : QBox := ⟨-388485377 / 10 ^ 9, -388485327 / 10 ^ 9⟩
def sinBBox : QBox := ⟨653540820 / 10 ^ 9, 653540841 / 10 ^ 9⟩
def sinABox : QBox := ⟨29354056 / 10 ^ 9, 29354062 / 10 ^ 9⟩
def cosGBBox : QBox := ⟨909654190 / 10 ^ 9, 909654212 / 10 ^ 9⟩
def sinGBBox : QBox := ⟨415366362 / 10 ^ 9, 415366410 / 10 ^ 9⟩
def xGBox : QBox := ⟨561160963 / 10 ^ 9, 561160979 / 10 ^ 9⟩
def xHBox : QBox := ⟨635234730 / 10 ^ 9, 635234766 / 10 ^ 9⟩
def cGBox : QBox := ⟨827706684 / 10 ^ 9, 827706696 / 10 ^ 9⟩
def cHBox : QBox := ⟨772319099 / 10 ^ 9, 772319130 / 10 ^ 9⟩

/-- 从 `DT.Path19.Ideal` 无任何额外假设直接导出 `G, B, α, H, G+B` 的三角函数以及
    `s.x G, s.x H, √(1 - s.x G²), √(1 - s.x H²)` 的 `1e-9` 级严格有理包围。 -/
theorem ideal_trig_and_x_boxes {U X G B : ℝ} {s : StripData} (a : Ideal U X G B s) :
    let H := hOf G B
    let α := switchA B
    cosGBox.mem (cos G) ∧ sinGBox.mem (sin G) ∧
    cosHBox.mem (cos H) ∧ sinHBox.mem (sin H) ∧
    sinBBox.mem (sin B) ∧ sinABox.mem (sin α) ∧
    cosGBBox.mem (cos (G + B)) ∧ sinGBBox.mem (sin (G + B)) ∧
    xGBox.mem (s.x G) ∧ xHBox.mem (s.x H) ∧
    cGBox.mem (sqrt (1 - s.x G ^ 2)) ∧ cHBox.mem (sqrt (1 - s.x H ^ 2)) := by
  have d := ideal_domains a
  intro H α
  have hG : (-283907638 : ℝ) / 10 ^ 9 ≤ G ∧ G ≤ (-283907612 : ℝ) / 10 ^ 9 := by
    have h := d.1; unfold gTIv Iv.mem GGZ RTIGHTZ SR S at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hB : (712253153 : ℝ) / 10 ^ 9 ≤ B ∧ B ≤ (712253179 : ℝ) / 10 ^ 9 := by
    have h := d.2.1; unfold bTIv Iv.mem BBZ RTIGHTZ SR S at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hα : (29358274 : ℝ) / 10 ^ 9 ≤ α ∧ α ≤ (29358279 : ℝ) / 10 ^ 9 := by
    have h := d.2.2.1; unfold aTIv Iv.mem SR S at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hH : (-398987292 : ℝ) / 10 ^ 9 ≤ H ∧ H ≤ (-398987238 : ℝ) / 10 ^ 9 := by
    have h := d.2.2.2.1; unfold hTIv Iv.mem SR S at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hGB : (428345515 : ℝ) / 10 ^ 9 ≤ G + B ∧ G + B ≤ (428345567 : ℝ) / 10 ^ 9 :=
    ⟨by linarith [hG.1, hB.1], by linarith [hG.2, hB.2]⟩
  have hxG : xGBox.mem (s.x G) := by
    have h := d.2.2.2.2.1; unfold xgTIv Iv.mem SR S at h
    exact ⟨by unfold xGBox; push_cast; linarith [h.1], by unfold xGBox; push_cast; linarith [h.2]⟩
  have hxH : xHBox.mem (s.x H) := by
    have h := d.2.2.2.2.2.1; unfold xhTIv Iv.mem SR S at h
    exact ⟨by unfold xHBox; push_cast; linarith [h.1], by unfold xHBox; push_cast; linarith [h.2]⟩
  have hcosG : cosGBox.mem (cos G) :=
    cos_mem_of_neg_Icc hG (by linarith [pi_gt_three]) (by norm_num)
      (by unfold DT.Lean18N.cosLo10'; norm_num)
      (by unfold DT.Lean18N.cosHi12' DT.Lean18N.cosLo10'; norm_num)
  have hsinG : sinGBox.mem (sin G) :=
    sin_mem_of_neg_Icc hG (by linarith [pi_gt_three]) (by norm_num)
      (by unfold DT.Lean18N.sinLo11'; norm_num)
      (by unfold DT.Lean18N.sinHi11'; norm_num)
  have hcosH : cosHBox.mem (cos H) :=
    cos_mem_of_neg_Icc hH (by linarith [pi_gt_three]) (by norm_num)
      (by unfold DT.Lean18N.cosLo10'; norm_num)
      (by unfold DT.Lean18N.cosHi12' DT.Lean18N.cosLo10'; norm_num)
  have hsinH : sinHBox.mem (sin H) :=
    sin_mem_of_neg_Icc hH (by linarith [pi_gt_three]) (by norm_num)
      (by unfold DT.Lean18N.sinLo11'; norm_num)
      (by unfold DT.Lean18N.sinHi11'; norm_num)
  have hsinB : sinBBox.mem (sin B) :=
    sin_mem_of_pos_Icc hB (by norm_num) (by linarith [pi_gt_three])
      (by unfold DT.Lean18N.sinHi11'; norm_num)
      (by unfold DT.Lean18N.sinLo11'; norm_num)
  have hsinA : sinABox.mem (sin α) :=
    sin_mem_of_pos_Icc hα (by norm_num) (by linarith [pi_gt_three])
      (by unfold DT.Lean18N.sinHi11'; norm_num)
      (by unfold DT.Lean18N.sinLo11'; norm_num)
  have hcosGB : cosGBBox.mem (cos (G + B)) :=
    cos_mem_of_pos_Icc hGB (by norm_num) (by linarith [pi_gt_three])
      (by unfold DT.Lean18N.cosLo10'; norm_num)
      (by unfold DT.Lean18N.cosHi12' DT.Lean18N.cosLo10'; norm_num)
  have hsinGB : sinGBBox.mem (sin (G + B)) :=
    sin_mem_of_pos_Icc hGB (by norm_num) (by linarith [pi_gt_three])
      (by unfold DT.Lean18N.sinHi11'; norm_num)
      (by unfold DT.Lean18N.sinLo11'; norm_num)
  have hcG : cGBox.mem (sqrt (1 - s.x G ^ 2)) := by
    have h1 := QBox.mem_oneSub (QBox.mem_sqNN hxG (by unfold xGBox; norm_num))
    have hnn : 0 ≤ 1 - s.x G ^ 2 := by
      have : (0 : ℝ) ≤ (xGBox.sqNN.oneSub.lo : ℚ) := by unfold xGBox QBox.oneSub QBox.sqNN; norm_num
      linarith [h1.1]
    exact QBox.mem_sqrt_of_sq hnn h1 (by norm_num) (by norm_num)
      (by unfold xGBox QBox.oneSub QBox.sqNN; norm_num)
      (by unfold xGBox QBox.oneSub QBox.sqNN; norm_num)
  have hcH : cHBox.mem (sqrt (1 - s.x H ^ 2)) := by
    have h1 := QBox.mem_oneSub (QBox.mem_sqNN hxH (by unfold xHBox; norm_num))
    have hnn : 0 ≤ 1 - s.x H ^ 2 := by
      have : (0 : ℝ) ≤ (xHBox.sqNN.oneSub.lo : ℚ) := by unfold xHBox QBox.oneSub QBox.sqNN; norm_num
      linarith [h1.1]
    exact QBox.mem_sqrt_of_sq hnn h1 (by norm_num) (by norm_num)
      (by unfold xHBox QBox.oneSub QBox.sqNN; norm_num)
      (by unfold xHBox QBox.oneSub QBox.sqNN; norm_num)
  exact ⟨hcosG, hsinG, hcosH, hsinH, hsinB, hsinA, hcosGB, hsinGB, hxG, hxH, hcG, hcH⟩

/-! ## 第四部分：从具体 `r, O, k` 有理小盒导出全部几何量与尾界前提 -/

/-- `r(G), r(H), O(G), O(H)` 的具体输入小盒（半宽 `1e-7`，中心按 `1e-8` 四舍五入）。 -/
def rGBox : QBox := ⟨68869514 / 10 ^ 8, 68869534 / 10 ^ 8⟩
def rHBox : QBox := ⟨73768991 / 10 ^ 8, 73769011 / 10 ^ 8⟩
def OG0Box : QBox := ⟨39146903 / 10 ^ 8, 39146923 / 10 ^ 8⟩
def OG1Box : QBox := ⟨-28716680 / 10 ^ 8, -28716660 / 10 ^ 8⟩
def OH0Box : QBox := ⟨33388162 / 10 ^ 8, 33388182 / 10 ^ 8⟩
def OH1Box : QBox := ⟨-26674331 / 10 ^ 8, -26674311 / 10 ^ 8⟩
/-- `k = scale s G B` 的具体输入小盒（半宽 `1e-7`）。 -/
def kBox : QBox := ⟨3704253 / 10 ^ 8, 3704273 / 10 ^ 8⟩

/-- 导出的 `1e-8` 级紧有理包围盒。 -/
def T0Box : QBox := ⟨104694035 / 10 ^ 8, 104694078 / 10 ^ 8⟩
def T1Box : QBox := ⟨-7584167 / 10 ^ 8, -7584136 / 10 ^ 8⟩
def ptH0Box : QBox := ⟨104091061 / 10 ^ 8, 104091108 / 10 ^ 8⟩
def ptH1Box : QBox := ⟨-5627636 / 10 ^ 8, -5627602 / 10 ^ 8⟩
def pbH0Box : QBox := ⟨67681727 / 10 ^ 8, 67681764 / 10 ^ 8⟩
def pbH1Box : QBox := ⟨-91987561 / 10 ^ 8, -91987515 / 10 ^ 8⟩
def E0Box : QBox := ⟨106117803 / 10 ^ 8, 106117858 / 10 ^ 8⟩
def E1Box : QBox := ⟨-10599023 / 10 ^ 8, -10598971 / 10 ^ 8⟩
def EnormBox : QBox := ⟨106645798 / 10 ^ 8, 106645859 / 10 ^ 8⟩
def mBox : QBox := ⟨75836 / 10 ^ 8, 75841 / 10 ^ 8⟩
def rStarBox : QBox := ⟨59134610 / 10 ^ 8, 59134631 / 10 ^ 8⟩
def OStar0Box : QBox := ⟨50901968 / 10 ^ 8, 50902033 / 10 ^ 8⟩
def OStar1Box : QBox := ⟨-32146707 / 10 ^ 8, -32146663 / 10 ^ 8⟩
def W0Box : QBox := ⟨106042732 / 10 ^ 8, 106042777 / 10 ^ 8⟩
def W1Box : QBox := ⟨-10783167 / 10 ^ 8, -10783133 / 10 ^ 8⟩
def dEOBox : QBox := ⟨59271259 / 10 ^ 8, 59271404 / 10 ^ 8⟩
def diffCFBox : QBox := ⟨136645 / 10 ^ 8, 136777 / 10 ^ 8⟩
def sumBox : QBox := ⟨118405869 / 10 ^ 8, 118406035 / 10 ^ 8⟩
def mirrorDiffBox : QBox := ⟨99356719 / 10 ^ 8, 99356880 / 10 ^ 8⟩

/-- 宽松对比用 `±1e-6` 输入小盒。 -/
def rGBox6 : QBox := ⟨688694 / 10 ^ 6, 688696 / 10 ^ 6⟩
def rHBox6 : QBox := ⟨737689 / 10 ^ 6, 737691 / 10 ^ 6⟩
def OG0Box6 : QBox := ⟨391468 / 10 ^ 6, 391470 / 10 ^ 6⟩
def OG1Box6 : QBox := ⟨-287168 / 10 ^ 6, -287166 / 10 ^ 6⟩
def OH0Box6 : QBox := ⟨333881 / 10 ^ 6, 333883 / 10 ^ 6⟩
def OH1Box6 : QBox := ⟨-266744 / 10 ^ 6, -266742 / 10 ^ 6⟩
def kBox6 : QBox := ⟨37042 / 10 ^ 6, 37044 / 10 ^ 6⟩

local syntax "qok" : tactic
macro_rules
  | `(tactic| qok) =>
    `(tactic| ((try simp only [QBox.add, QBox.sub, QBox.mulNN, QBox.mulNPNN, QBox.divPos,
        QBox.sqNN, QBox.sqNP, QBox.scalePos, QBox.oneSub, QBox.oneAdd,
        cosGBox, sinGBox, cosHBox, sinHBox, sinBBox, sinABox, cosGBBox, sinGBBox,
        xGBox, xHBox, cGBox, cHBox, rGBox, rHBox, OG0Box, OG1Box, OH0Box, OH1Box, kBox,
        T0Box, T1Box, ptH0Box, ptH1Box, pbH0Box, pbH1Box, E0Box, E1Box, EnormBox,
        mBox, rStarBox, OStar0Box, OStar1Box, W0Box, W1Box, dEOBox, diffCFBox, sumBox,
        mirrorDiffBox, rGBox6, rHBox6, OG0Box6, OG1Box6, OH0Box6, OH1Box6, kBox6]) <;>
      norm_num))

/-- **通用轨点包围引理**：从任意 `r, O, x, c, cos, sin` 有理盒导出上/下轨点坐标包围盒（无额外符号假设）。 -/
theorem rail_boxes_of_input {s : StripData} {g : ℝ}
    {rB O0B O1B xB cB cosB sinB : QBox}
    (hr : rB.mem (s.r g)) (hO0 : O0B.mem (s.O g 0)) (hO1 : O1B.mem (s.O g 1))
    (hx : xB.mem (s.x g)) (hc : cB.mem (sqrt (1 - s.x g ^ 2)))
    (hcos : cosB.mem (cos g)) (hsin : sinB.mem (sin g))
    (hx_in : s.x g ∈ Icc (-1 : ℝ) 1) :
    (O0B.add (rB.mulGen ((cosB.mulGen cB).sub (sinB.mulGen xB)))).mem (s.rail 1 g 0) ∧
    (O1B.add (rB.mulGen ((sinB.mulGen cB).add (cosB.mulGen xB)))).mem (s.rail 1 g 1) ∧
    (O0B.add (rB.mulGen ((cosB.mulGen cB).add (sinB.mulGen xB)))).mem (s.rail (-1) g 0) ∧
    (O1B.add (rB.mulGen ((sinB.mulGen cB).sub (cosB.mulGen xB)))).mem (s.rail (-1) g 1) := by
  have ht := rail_top_coords s g hx_in
  have hb := rail_bot_coords s g hx_in
  have hcc := QBox.mem_mulGen hcos hc
  have hsx := QBox.mem_mulGen hsin hx
  have hsc := QBox.mem_mulGen hsin hc
  have hcx := QBox.mem_mulGen hcos hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ht.1]; exact QBox.mem_add hO0 (QBox.mem_mulGen hr (QBox.mem_sub hcc hsx))
  · rw [ht.2]; exact QBox.mem_add hO1 (QBox.mem_mulGen hr (QBox.mem_add hsc hcx))
  · rw [hb.1]; exact QBox.mem_add hO0 (QBox.mem_mulGen hr (QBox.mem_add hcc hsx))
  · rw [hb.2]; exact QBox.mem_add hO1 (QBox.mem_mulGen hr (QBox.mem_sub hsc hcx))

/-- **核心通用传播定理**：从 `Ideal` 与任意落入 `rGBox, rHBox, OG0Box, OG1Box, OH0Box, OH1Box, kBox`
    （以及任意更紧子盒）的轨道量，严格导出 `T, ptH, pbH, E, ‖E‖, m, r*, O*, W` 的 `1e-8` 级有理包围盒，
    以及 `1.06 < E 0`、`1.066 < ‖E‖`、`0.000758 < m < 0.000759` 与全部 7 条尾界前置不等式。 -/
theorem geom_bounds_from_ideal_and_rO_k {U X G B : ℝ} {s : StripData}
    (a : Ideal U X G B s)
    (hrG : rGBox.mem (s.r G)) (hrH : rHBox.mem (s.r (hOf G B)))
    (hOG0 : OG0Box.mem (s.O G 0)) (hOG1 : OG1Box.mem (s.O G 1))
    (hOH0 : OH0Box.mem (s.O (hOf G B) 0)) (hOH1 : OH1Box.mem (s.O (hOf G B) 1))
    (hk : kBox.mem (scale s G B)) :
    let H := hOf G B
    let α := switchA B
    let k := scale s G B
    let T := s.rail 1 G
    let ptH := s.rail 1 H
    let pbH := s.rail (-1) H
    let E := point s G B
    let rStar := switchRadius (s.r G) (s.x G) B
    let OStar := switchCenter T rStar G B
    let W := switchExit OStar rStar H α
    let m := dist (simIter E k 1 T) W
    T0Box.mem (T 0) ∧ T1Box.mem (T 1) ∧
    ptH0Box.mem (ptH 0) ∧ ptH1Box.mem (ptH 1) ∧
    pbH0Box.mem (pbH 0) ∧ pbH1Box.mem (pbH 1) ∧
    E0Box.mem (E 0) ∧ E1Box.mem (E 1) ∧ EnormBox.mem ‖E‖ ∧
    mBox.mem m ∧
    rStarBox.mem rStar ∧ OStar0Box.mem (OStar 0) ∧ OStar1Box.mem (OStar 1) ∧
    W0Box.mem (W 0) ∧ W1Box.mem (W 1) ∧
    diffCFBox.mem (dist E OStar - rStar) ∧
    sumBox.mem (dist E OStar + rStar) ∧
    mirrorDiffBox.mem (dist OStar (mirrorX E) - rStar) ∧
    (0.036 : ℝ) < k ∧ k < 0.038 ∧
    (0.000758 : ℝ) < m ∧ m < 0.000759 ∧
    (1.06 : ℝ) < E 0 ∧ (1.066 : ℝ) < ‖E‖ ∧
    (1.80 : ℝ) * m < dist E OStar - rStar ∧
    dist E OStar + rStar < 1562 * m ∧
    (0.99 : ℝ) < dist OStar (mirrorX E) - rStar ∧
    0 < OStar 0 := by
  have d := ideal_domains a
  have tr := ideal_trig_and_x_boxes a
  have pc := point_coords_of_ideal a
  have gw := ideal_glue_and_width_eq a
  intro H α k T ptH pbH E rStar OStar W m
  rcases tr with ⟨hcosG, hsinG, hcosH, hsinH, hsinB, hsinA, hcosGB, hsinGB, hxG, hxH, hcG, hcH⟩
  have hxG_in : s.x G ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
     le_of_lt d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hxH_in : s.x H ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
     le_of_lt d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  -- 1. Rail coordinates T, ptH, pbH
  have hT_raw := rail_top_coords s G hxG_in
  have hptH_raw := rail_top_coords s H hxH_in
  have hpbH_raw := rail_bot_coords s H hxH_in
  have hT0 : T0Box.mem (T 0) := by
    change T0Box.mem (s.rail 1 G 0); rw [hT_raw.1]
    have hm := QBox.mem_mulNN hrG
      (QBox.mem_sub (QBox.mem_mulNN hcosG hcG (by qok) (by qok))
                    (QBox.mem_mulNPNN hsinG hxG (by qok) (by qok)))
      (by qok) (by qok)
    exact QBox.mem_mono (QBox.mem_add hOG0 hm) (by qok) (by qok)
  have hT1 : T1Box.mem (T 1) := by
    change T1Box.mem (s.rail 1 G 1); rw [hT_raw.2]
    have hm := QBox.mem_mulNN hrG
      (QBox.mem_add (QBox.mem_mulNPNN hsinG hcG (by qok) (by qok))
                    (QBox.mem_mulNN hcosG hxG (by qok) (by qok)))
      (by qok) (by qok)
    exact QBox.mem_mono (QBox.mem_add hOG1 hm) (by qok) (by qok)
  have hptH0 : ptH0Box.mem (ptH 0) := by
    change ptH0Box.mem (s.rail 1 H 0); rw [hptH_raw.1]
    have hm := QBox.mem_mulNN hrH
      (QBox.mem_sub (QBox.mem_mulNN hcosH hcH (by qok) (by qok))
                    (QBox.mem_mulNPNN hsinH hxH (by qok) (by qok)))
      (by qok) (by qok)
    exact QBox.mem_mono (QBox.mem_add hOH0 hm) (by qok) (by qok)
  have hptH1 : ptH1Box.mem (ptH 1) := by
    change ptH1Box.mem (s.rail 1 H 1); rw [hptH_raw.2]
    have hm := QBox.mem_mulNN hrH
      (QBox.mem_add (QBox.mem_mulNPNN hsinH hcH (by qok) (by qok))
                    (QBox.mem_mulNN hcosH hxH (by qok) (by qok)))
      (by qok) (by qok)
    exact QBox.mem_mono (QBox.mem_add hOH1 hm) (by qok) (by qok)
  have hpbH0 : pbH0Box.mem (pbH 0) := by
    change pbH0Box.mem (s.rail (-1) H 0); rw [hpbH_raw.1]
    have hm := QBox.mem_mulNN hrH
      (QBox.mem_add (QBox.mem_mulNN hcosH hcH (by qok) (by qok))
                    (QBox.mem_mulNPNN hsinH hxH (by qok) (by qok)))
      (by qok) (by qok)
    exact QBox.mem_mono (QBox.mem_add hOH0 hm) (by qok) (by qok)
  have hpbH1 : pbH1Box.mem (pbH 1) := by
    change pbH1Box.mem (s.rail (-1) H 1); rw [hpbH_raw.2]
    have hd := QBox.mem_sub (QBox.mem_mulNPNN hsinH hcH (by qok) (by qok))
                            (QBox.mem_mulNN hcosH hxH (by qok) (by qok))
    have hm := QBox.mem_mulNPNN hd hrH (by qok) (by qok)
    rw [mul_comm] at hm
    exact QBox.mem_mono (QBox.mem_add hOH1 hm) (by qok) (by qok)
  -- 2. Fixed point E via cancellation-free delta formulas
  have hk_div_m := QBox.mem_divPos hk (QBox.mem_oneSub hk) (by qok) (by qok)
  have hk_div_p := QBox.mem_divPos hk (QBox.mem_oneAdd hk) (by qok) (by qok)
  have hd0 := QBox.mem_sub hT0 hpbH0
  have hd1 := QBox.mem_sub hT1 hpbH1
  have hE0 : E0Box.mem (E 0) := by
    change E0Box.mem (point s G B 0); rw [pc.2.2.1]
    exact QBox.mem_mono (QBox.mem_add hT0 (QBox.mem_mulNN hk_div_m hd0 (by qok) (by qok)))
      (by qok) (by qok)
  have hE1 : E1Box.mem (E 1) := by
    change E1Box.mem (point s G B 1); rw [pc.2.2.2]
    exact QBox.mem_mono (QBox.mem_sub hT1 (QBox.mem_mulNN hk_div_p hd1 (by qok) (by qok)))
      (by qok) (by qok)
  -- 3. ‖E‖
  have hEnorm : EnormBox.mem ‖E‖ := by
    have hsq := QBox.mem_add (QBox.mem_sqNN hE0 (by qok)) (QBox.mem_sqNP hE1 (by qok))
    rw [← norm_sq_eq E] at hsq
    exact QBox.mem_of_sq_mem (norm_nonneg E) hsq (by qok) (by qok) (by qok) (by qok)
  -- 4. m = dist (simIter E k 1 T) W = k * dist T ptH
  have hm_box : mBox.mem m := by
    change mBox.mem (dist (simIter E k 1 T) W); rw [gw.2.2.2]
    have hsq := QBox.mem_add (QBox.mem_sqNN (QBox.mem_sub hT0 hptH0) (by qok))
                             (QBox.mem_sqNP (QBox.mem_sub hT1 hptH1) (by qok))
    rw [← dist_sq_eq T ptH] at hsq
    have hdB : QBox.mem ⟨204729 / 10 ^ 7, 204739 / 10 ^ 7⟩ (dist T ptH) :=
      QBox.mem_of_sq_mem dist_nonneg hsq (by qok) (by qok) (by qok) (by qok)
    exact QBox.mem_mono (QBox.mem_mulNN hk hdB (by qok) (by qok)) (by qok) (by qok)
  -- 5. Switching circle r*, O*, W
  have hrStar : rStarBox.mem rStar := by
    change rStarBox.mem (s.r G * s.x G / sin B)
    exact QBox.mem_mono
      (QBox.mem_divPos (QBox.mem_mulNN hrG hxG (by qok) (by qok)) hsinB (by qok) (by qok))
      (by qok) (by qok)
  have hO_raw := switchCenter_coords T rStar G B
  have hrc := QBox.mem_mulNN hrStar hcosGB (by qok) (by qok)
  have hrs := QBox.mem_mulNN hrStar hsinGB (by qok) (by qok)
  have hOStar0 : OStar0Box.mem (OStar 0) := by
    change OStar0Box.mem (switchCenter T rStar G B 0); rw [hO_raw.1]
    exact QBox.mem_mono (QBox.mem_sub hT0 hrc) (by qok) (by qok)
  have hOStar1 : OStar1Box.mem (OStar 1) := by
    change OStar1Box.mem (switchCenter T rStar G B 1); rw [hO_raw.2]
    exact QBox.mem_mono (QBox.mem_sub hT1 hrs) (by qok) (by qok)
  have hW_raw := switchExit_coords (T := T) (rStar := rStar) (G := G) (B := B) (α := α) (H := H) rfl
  have h2rsA : ((rStarBox.mulNN sinABox).scalePos 2).mem (2 * rStar * sin α) := by
    have h := QBox.mem_scalePos (c := 2) (by qok) (QBox.mem_mulNN hrStar hsinA (by qok) (by qok))
    rwa [show ((2 : ℚ) : ℝ) * (rStar * sin α) = 2 * rStar * sin α by norm_num; ring] at h
  have hW0 : W0Box.mem (W 0) := by
    change W0Box.mem (switchExit (switchCenter T rStar G B) rStar H α 0); rw [hW_raw.1]
    have hm := QBox.mem_mulNPNN hsinH h2rsA (by qok) (by qok)
    rw [mul_comm] at hm
    exact QBox.mem_mono (QBox.mem_sub hT0 hm) (by qok) (by qok)
  have hW1 : W1Box.mem (W 1) := by
    change W1Box.mem (switchExit (switchCenter T rStar G B) rStar H α 1); rw [hW_raw.2]
    exact QBox.mem_mono (QBox.mem_sub hT1 (QBox.mem_mulNN h2rsA hcosH (by qok) (by qok)))
      (by qok) (by qok)
  -- 6. dist E O* and cancellation-free dist E O* - r*
  have hv0 := QBox.mem_sub hE0 hT0
  have hv1 := QBox.mem_sub hE1 hT1
  have hdEO : dEOBox.mem (dist E OStar) := by
    have dx := QBox.mem_add hv0 hrc
    have dy := QBox.mem_add hv1 hrs
    have hdx_eq : (E 0 - T 0) + rStar * cos (G + B) = E 0 - OStar 0 := by
      change _ = E 0 - switchCenter T rStar G B 0; rw [hO_raw.1]; ring
    have hdy_eq : (E 1 - T 1) + rStar * sin (G + B) = E 1 - OStar 1 := by
      change _ = E 1 - switchCenter T rStar G B 1; rw [hO_raw.2]; ring
    rw [hdx_eq] at dx; rw [hdy_eq] at dy
    have hsq := QBox.mem_add (QBox.mem_sqNN dx (by qok)) (QBox.mem_sqNN dy (by qok))
    rw [← dist_sq_eq E OStar] at hsq
    exact QBox.mem_of_sq_mem dist_nonneg hsq (by qok) (by qok) (by qok) (by qok)
  have hsum : sumBox.mem (dist E OStar + rStar) :=
    QBox.mem_mono (QBox.mem_add hdEO hrStar) (by qok) (by qok)
  have hdiffCF : diffCFBox.mem (dist E OStar - rStar) := by
    rw [dist_switchCenter_sub_r_eq E T d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    have hdot := QBox.mem_add (QBox.mem_mulNN hv0 hcosGB (by qok) (by qok))
                              (QBox.mem_mulNPNN hv1 hsinGB (by qok) (by qok))
    have h2r : (rStarBox.scalePos 2).mem (2 * rStar) := by
      have h := QBox.mem_scalePos (c := 2) (by qok) hrStar
      rwa [show ((2 : ℚ) : ℝ) * rStar = 2 * rStar by norm_num] at h
    have hnum := QBox.mem_add (QBox.mem_mulNN h2r hdot (by qok) (by qok))
                              (QBox.mem_add (QBox.mem_sqNN hv0 (by qok))
                                            (QBox.mem_sqNP hv1 (by qok)))
    exact QBox.mem_mono (QBox.mem_divPos hnum hsum (by qok) (by qok))
      (by qok) (by qok)
  -- 7. dist O* (mirrorX E) - r*
  have hmirDiff : mirrorDiffBox.mem (dist OStar (mirrorX E) - rStar) := by
    have hdx : (OStar0Box.add E0Box).mem (OStar 0 - mirrorX E 0) := by
      rw [mirrorX_apply_zero, sub_neg_eq_add]; exact QBox.mem_add hOStar0 hE0
    have hdy : (OStar1Box.sub E1Box).mem (OStar 1 - mirrorX E 1) := by
      rw [mirrorX_apply_one]; exact QBox.mem_sub hOStar1 hE1
    have hsq := QBox.mem_add (QBox.mem_sqNN hdx (by qok)) (QBox.mem_sqNP hdy (by qok))
    rw [← dist_sq_eq OStar (mirrorX E)] at hsq
    have hdOmE : QBox.mem ⟨15849135 / 10 ^ 7, 15849149 / 10 ^ 7⟩ (dist OStar (mirrorX E)) :=
      QBox.mem_of_sq_mem dist_nonneg hsq (by qok) (by qok) (by qok) (by qok)
    exact QBox.mem_mono (QBox.mem_sub hdOmE hrStar) (by qok) (by qok)
  refine ⟨hT0, hT1, hptH0, hptH1, hpbH0, hpbH1, hE0, hE1, hEnorm, hm_box,
    hrStar, hOStar0, hOStar1, hW0, hW1, hdiffCF, hsum, hmirDiff, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le (by unfold kBox; norm_num) hk.1
  · exact lt_of_le_of_lt hk.2 (by unfold kBox; norm_num)
  · exact lt_of_lt_of_le (by unfold mBox; norm_num) hm_box.1
  · exact lt_of_le_of_lt hm_box.2 (by unfold mBox; norm_num)
  · exact lt_of_lt_of_le (by unfold E0Box; norm_num) hE0.1
  · exact lt_of_lt_of_le (by unfold EnormBox; norm_num) hEnorm.1
  · have h1 : m ≤ (75841 : ℝ) / 10 ^ 8 := hm_box.2 |> fun h => by simpa [mBox] using h
    have h2 : (136645 : ℝ) / 10 ^ 8 ≤ dist E OStar - rStar := hdiffCF.1 |> fun h => by simpa [diffCFBox] using h
    linarith
  · have h1 : (75836 : ℝ) / 10 ^ 8 ≤ m := hm_box.1 |> fun h => by simpa [mBox] using h
    have h2 : dist E OStar + rStar ≤ (118406035 : ℝ) / 10 ^ 8 := hsum.2 |> fun h => by simpa [sumBox] using h
    linarith
  · exact lt_of_lt_of_le (by unfold mirrorDiffBox; norm_num) hmirDiff.1
  · exact lt_of_lt_of_le (by unfold OStar0Box; norm_num) hOStar0.1

/-- 仅由 `Ideal` 与 `r(G), r(H)` 的 `±1e-7` 小盒自动推出 `k = scale s G B ∈ kBox`
    （宽仅 `3.1e-8`，无需将 `k` 作为独立输入！）。 -/
theorem scale_box_from_ideal_and_r {U X G B : ℝ} {s : StripData}
    (a : Ideal U X G B s)
    (hrG : rGBox.mem (s.r G)) (hrH : rHBox.mem (s.r (hOf G B))) :
    QBox.mem ⟨37042614 / 10 ^ 9, 37042648 / 10 ^ 9⟩ (scale s G B) ∧
    kBox.mem (scale s G B) := by
  rcases ideal_trig_and_x_boxes a with ⟨_, _, _, _, hsinB, hsinA, _, _, hxG, hxH, _, _⟩
  rw [scale_explicit]
  have hnum := QBox.mem_mulNN (QBox.mem_mulNN hrG hxG (by qok) (by qok)) hsinA (by qok) (by qok)
  have hden := QBox.mem_mulNN (QBox.mem_mulNN hsinB hrH (by qok) (by qok)) hxH (by qok) (by qok)
  have hq := QBox.mem_divPos hnum hden (by qok) (by qok)
  have htight : QBox.mem ⟨37042614 / 10 ^ 9, 37042648 / 10 ^ 9⟩
      (s.r G * s.x G * sin (switchA B) / (sin B * s.r (hOf G B) * s.x (hOf G B))) :=
    QBox.mem_mono hq (by qok) (by qok)
  exact ⟨htight, QBox.mem_mono htight (by qok) (by qok)⟩

/-- **端到端衔接 `DT.concrete_param_tail_ineqs`**：
    从 `Ideal` 与 `rG, rH, OG, OH, k` 小盒一次性闭合 `RealConfigJointData` 的全部 7 条尾界/半平面不等式。 -/
theorem tail_ineqs_from_ideal_and_rO_k {U X G B : ℝ} {s : StripData}
    (a : Ideal U X G B s)
    (hrG : rGBox.mem (s.r G)) (hrH : rHBox.mem (s.r (hOf G B)))
    (hOG0 : OG0Box.mem (s.O G 0)) (hOG1 : OG1Box.mem (s.O G 1))
    (hOH0 : OH0Box.mem (s.O (hOf G B) 0)) (hOH1 : OH1Box.mem (s.O (hOf G B) 1))
    (hk : kBox.mem (scale s G B)) :
    let H := hOf G B
    let α := switchA B
    let k := scale s G B
    let T := s.rail 1 G
    let E := point s G B
    let r0 := switchRadius (s.r G) (s.x G) B
    let O0 := switchCenter T r0 G B
    let W := switchExit O0 r0 H α
    let m := dist (simIter E k 1 T) W
    (987 : ℝ) * m * k ^ 2 < dist E O0 - r0 ∧
    (dist E O0 + r0) * k ^ 3 < (1.35 : ℝ) * m ∧
    (dist E O0 + r0) * k ^ 2 < (33.4 : ℝ) * m ∧
    (987 : ℝ) * m * k < ‖E‖ - 1 ∧
    k * (dist E O0 + r0) < E 0 ∧
    (987 : ℝ) * m < dist O0 (mirrorX E) - r0 ∧
    (987 : ℝ) * m * k < E 0 := by
  have g := geom_bounds_from_ideal_and_rO_k a hrG hrH hOG0 hOG1 hOH0 hOH1 hk
  exact DT.concrete_param_tail_ineqs
    g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- **零 `k` 输入版**：仅需 `Ideal` 与 `s.r, s.O` 在 `G, H` 处的 `±1e-7` 有理小盒，
    自动推导 `k` 并闭合全部 7 条尾界前置不等式。 -/
theorem tail_ineqs_from_ideal_and_rO {U X G B : ℝ} {s : StripData}
    (a : Ideal U X G B s)
    (hrG : rGBox.mem (s.r G)) (hrH : rHBox.mem (s.r (hOf G B)))
    (hOG0 : OG0Box.mem (s.O G 0)) (hOG1 : OG1Box.mem (s.O G 1))
    (hOH0 : OH0Box.mem (s.O (hOf G B) 0)) (hOH1 : OH1Box.mem (s.O (hOf G B) 1)) :
    let H := hOf G B
    let α := switchA B
    let k := scale s G B
    let T := s.rail 1 G
    let E := point s G B
    let r0 := switchRadius (s.r G) (s.x G) B
    let O0 := switchCenter T r0 G B
    let W := switchExit O0 r0 H α
    let m := dist (simIter E k 1 T) W
    (987 : ℝ) * m * k ^ 2 < dist E O0 - r0 ∧
    (dist E O0 + r0) * k ^ 3 < (1.35 : ℝ) * m ∧
    (dist E O0 + r0) * k ^ 2 < (33.4 : ℝ) * m ∧
    (987 : ℝ) * m * k < ‖E‖ - 1 ∧
    k * (dist E O0 + r0) < E 0 ∧
    (987 : ℝ) * m < dist O0 (mirrorX E) - r0 ∧
    (987 : ℝ) * m * k < E 0 :=
  tail_ineqs_from_ideal_and_rO_k a hrG hrH hOG0 hOG1 hOH0 hOH1 (scale_box_from_ideal_and_r a hrG hrH).2

/-- **输入精度敏感度对比定理（`±1e-6` 宽松盒）**：
    若不要求最紧的 `hdiff : 1.80 * m < dist E O* - r*`（该条余量仅 `2.0e-6`，故需 `±1e-7` 级输入），
    则仅需半宽 `1e-6` 的 `r, O, k` 小盒即可严格推出
    `1.06 < E 0`、`1.066 < ‖E‖`、`0.000758 < m < 0.000759`、`dist E O* + r* < 1562 * m`、`0.99 < dist O* (mirrorX E) - r*`、`0 < O* 0`。 -/
theorem basic_bounds_from_ideal_and_rO_k_1e6 {U X G B : ℝ} {s : StripData}
    (a : Ideal U X G B s)
    (hrG : rGBox6.mem (s.r G)) (hrH : rHBox6.mem (s.r (hOf G B)))
    (hOG0 : OG0Box6.mem (s.O G 0)) (hOG1 : OG1Box6.mem (s.O G 1))
    (hOH0 : OH0Box6.mem (s.O (hOf G B) 0)) (hOH1 : OH1Box6.mem (s.O (hOf G B) 1))
    (hk : kBox6.mem (scale s G B)) :
    let H := hOf G B
    let α := switchA B
    let k := scale s G B
    let T := s.rail 1 G
    let E := point s G B
    let rStar := switchRadius (s.r G) (s.x G) B
    let OStar := switchCenter T rStar G B
    let W := switchExit OStar rStar H α
    let m := dist (simIter E k 1 T) W
    (1.06 : ℝ) < E 0 ∧ (1.066 : ℝ) < ‖E‖ ∧
    (0.000758 : ℝ) < m ∧ m < 0.000759 ∧
    dist E OStar + rStar < 1562 * m ∧
    (0.99 : ℝ) < dist OStar (mirrorX E) - rStar ∧
    0 < OStar 0 := by
  have d := ideal_domains a
  have tr := ideal_trig_and_x_boxes a
  have pc := point_coords_of_ideal a
  have gw := ideal_glue_and_width_eq a
  intro H α k T E rStar OStar W m
  rcases tr with ⟨hcosG, hsinG, hcosH, hsinH, hsinB, _, hcosGB, hsinGB, hxG, hxH, hcG, hcH⟩
  have hxG_in : s.x G ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
     le_of_lt d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hxH_in : s.x H ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
     le_of_lt d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hT_raw := rail_top_coords s G hxG_in
  have hptH_raw := rail_top_coords s H hxH_in
  have hpbH_raw := rail_bot_coords s H hxH_in
  have hT0 : QBox.mem ⟨1046938 / 10 ^ 6, 1046943 / 10 ^ 6⟩ (T 0) := by
    change QBox.mem _ (s.rail 1 G 0); rw [hT_raw.1]
    have hm := QBox.mem_mulNN hrG
      (QBox.mem_sub (QBox.mem_mulNN hcosG hcG (by qok) (by qok))
                    (QBox.mem_mulNPNN hsinG hxG (by qok) (by qok)))
      (by qok) (by qok)
    exact QBox.mem_mono (QBox.mem_add hOG0 hm) (by qok) (by qok)
  have hT1 : QBox.mem ⟨-75844 / 10 ^ 6, -75840 / 10 ^ 6⟩ (T 1) := by
    change QBox.mem _ (s.rail 1 G 1); rw [hT_raw.2]
    have hm := QBox.mem_mulNN hrG
      (QBox.mem_add (QBox.mem_mulNPNN hsinG hcG (by qok) (by qok))
                    (QBox.mem_mulNN hcosG hxG (by qok) (by qok)))
      (by qok) (by qok)
    exact QBox.mem_mono (QBox.mem_add hOG1 hm) (by qok) (by qok)
  have hptH0 : QBox.mem ⟨1040909 / 10 ^ 6, 1040914 / 10 ^ 6⟩ (s.rail 1 H 0) := by
    rw [hptH_raw.1]
    have hm := QBox.mem_mulNN hrH
      (QBox.mem_sub (QBox.mem_mulNN hcosH hcH (by qok) (by qok))
                    (QBox.mem_mulNPNN hsinH hxH (by qok) (by qok)))
      (by qok) (by qok)
    exact QBox.mem_mono (QBox.mem_add hOH0 hm) (by qok) (by qok)
  have hptH1 : QBox.mem ⟨-56279 / 10 ^ 6, -56274 / 10 ^ 6⟩ (s.rail 1 H 1) := by
    rw [hptH_raw.2]
    have hm := QBox.mem_mulNN hrH
      (QBox.mem_add (QBox.mem_mulNPNN hsinH hcH (by qok) (by qok))
                    (QBox.mem_mulNN hcosH hxH (by qok) (by qok)))
      (by qok) (by qok)
    exact QBox.mem_mono (QBox.mem_add hOH1 hm) (by qok) (by qok)
  have hpbH0 : QBox.mem ⟨676815 / 10 ^ 6, 676820 / 10 ^ 6⟩ (s.rail (-1) H 0) := by
    rw [hpbH_raw.1]
    have hm := QBox.mem_mulNN hrH
      (QBox.mem_add (QBox.mem_mulNN hcosH hcH (by qok) (by qok))
                    (QBox.mem_mulNPNN hsinH hxH (by qok) (by qok)))
      (by qok) (by qok)
    exact QBox.mem_mono (QBox.mem_add hOH0 hm) (by qok) (by qok)
  have hpbH1 : QBox.mem ⟨-919878 / 10 ^ 6, -919873 / 10 ^ 6⟩ (s.rail (-1) H 1) := by
    rw [hpbH_raw.2]
    have hd := QBox.mem_sub (QBox.mem_mulNPNN hsinH hcH (by qok) (by qok))
                            (QBox.mem_mulNN hcosH hxH (by qok) (by qok))
    have hm := QBox.mem_mulNPNN hd hrH (by qok) (by qok)
    rw [mul_comm] at hm
    exact QBox.mem_mono (QBox.mem_add hOH1 hm) (by qok) (by qok)
  have hE0 : QBox.mem ⟨106117 / 10 ^ 5, 106119 / 10 ^ 5⟩ (E 0) := by
    change QBox.mem _ (point s G B 0); rw [pc.2.2.1]
    have hm := QBox.mem_mulNN (QBox.mem_divPos hk (QBox.mem_oneSub hk) (by qok) (by qok))
      (QBox.mem_sub hT0 hpbH0) (by qok) (by qok)
    exact QBox.mem_mono (QBox.mem_add hT0 hm) (by qok) (by qok)
  have hE1 : QBox.mem ⟨-10600 / 10 ^ 5, -10598 / 10 ^ 5⟩ (E 1) := by
    change QBox.mem _ (point s G B 1); rw [pc.2.2.2]
    have hm := QBox.mem_mulNN (QBox.mem_divPos hk (QBox.mem_oneAdd hk) (by qok) (by qok))
      (QBox.mem_sub hT1 hpbH1) (by qok) (by qok)
    exact QBox.mem_mono (QBox.mem_sub hT1 hm) (by qok) (by qok)
  have hEnorm_gt : (1.066 : ℝ) < ‖E‖ := by
    have hsq := QBox.mem_add (QBox.mem_sqNN hE0 (by qok)) (QBox.mem_sqNP hE1 (by qok))
    rw [← norm_sq_eq E] at hsq
    have hb := QBox.mem_of_sq_mem (norm_nonneg E) hsq (lo := 10664 / 10 ^ 4) (hi := 10666 / 10 ^ 4)
      (by qok) (by qok) (by qok) (by qok)
    exact lt_of_lt_of_le (by norm_num) hb.1
  have hm_box : QBox.mem ⟨75813 / 10 ^ 8, 75867 / 10 ^ 8⟩ m := by
    change QBox.mem _ (dist (simIter E k 1 T) W); rw [gw.2.2.2]
    have hsq := QBox.mem_add (QBox.mem_sqNN (QBox.mem_sub hT0 hptH0) (by qok))
                             (QBox.mem_sqNP (QBox.mem_sub hT1 hptH1) (by qok))
    rw [← dist_sq_eq T (s.rail 1 H)] at hsq
    have hdB := QBox.mem_of_sq_mem dist_nonneg hsq (lo := 20467 / 10 ^ 6) (hi := 20480 / 10 ^ 6)
      (by qok) (by qok) (by qok) (by qok)
    exact QBox.mem_mono (QBox.mem_mulNN hk hdB (by qok) (by qok)) (by qok) (by qok)
  have hrStar : QBox.mem ⟨59134 / 10 ^ 5, 59135 / 10 ^ 5⟩ rStar := by
    change QBox.mem _ (s.r G * s.x G / sin B)
    exact QBox.mem_mono
      (QBox.mem_divPos (QBox.mem_mulNN hrG hxG (by qok) (by qok)) hsinB (by qok) (by qok))
      (by qok) (by qok)
  have hO_raw := switchCenter_coords T rStar G B
  have hOStar0 : QBox.mem ⟨50901 / 10 ^ 5, 50903 / 10 ^ 5⟩ (OStar 0) := by
    change QBox.mem _ (switchCenter T rStar G B 0); rw [hO_raw.1]
    exact QBox.mem_mono (QBox.mem_sub hT0 (QBox.mem_mulNN hrStar hcosGB (by qok) (by qok)))
      (by qok) (by qok)
  have hOStar1 : QBox.mem ⟨-32148 / 10 ^ 5, -32146 / 10 ^ 5⟩ (OStar 1) := by
    change QBox.mem _ (switchCenter T rStar G B 1); rw [hO_raw.2]
    exact QBox.mem_mono (QBox.mem_sub hT1 (QBox.mem_mulNN hrStar hsinGB (by qok) (by qok)))
      (by qok) (by qok)
  have hsum : dist E OStar + rStar < 1562 * m := by
    have hsq := QBox.mem_add (QBox.mem_sqNN (QBox.mem_sub hE0 hOStar0) (by qok))
                             (QBox.mem_sqNN (QBox.mem_sub hE1 hOStar1) (by qok))
    rw [← dist_sq_eq E OStar] at hsq
    have hdB := QBox.mem_of_sq_mem dist_nonneg hsq (lo := 59268 / 10 ^ 5) (hi := 59275 / 10 ^ 5)
      (by qok) (by qok) (by qok) (by qok)
    have h1 := hdB.2; have h2 := hrStar.2; have h3 := hm_box.1
    push_cast at h1 h2 h3; linarith
  have hmir : (0.99 : ℝ) < dist OStar (mirrorX E) - rStar := by
    have hdx : (QBox.add ⟨50901 / 10 ^ 5, 50903 / 10 ^ 5⟩ ⟨106117 / 10 ^ 5, 106119 / 10 ^ 5⟩).mem
        (OStar 0 - mirrorX E 0) := by
      rw [mirrorX_apply_zero, sub_neg_eq_add]; exact QBox.mem_add hOStar0 hE0
    have hdy : (QBox.sub ⟨-32148 / 10 ^ 5, -32146 / 10 ^ 5⟩ ⟨-10600 / 10 ^ 5, -10598 / 10 ^ 5⟩).mem
        (OStar 1 - mirrorX E 1) := by
      rw [mirrorX_apply_one]; exact QBox.mem_sub hOStar1 hE1
    have hsq := QBox.mem_add (QBox.mem_sqNN hdx (by qok)) (QBox.mem_sqNP hdy (by qok))
    rw [← dist_sq_eq OStar (mirrorX E)] at hsq
    have hdB := QBox.mem_of_sq_mem dist_nonneg hsq (lo := 1584 / 10 ^ 3) (hi := 1586 / 10 ^ 3)
      (by qok) (by qok) (by qok) (by qok)
    have h1 := hdB.1; have h2 := hrStar.2; push_cast at h1 h2; linarith
  exact ⟨lt_of_lt_of_le (by norm_num) hE0.1, hEnorm_gt,
    lt_of_lt_of_le (by norm_num) hm_box.1, lt_of_le_of_lt hm_box.2 (by norm_num),
    hsum, hmir, lt_of_lt_of_le (by norm_num) hOStar0.1⟩

/-! ## 第五部分：公理审计 -/

#print axioms glueFixedPoint_coord_zero
#print axioms glueFixedPoint_coord_one
#print axioms glueFixedPoint_delta_zero
#print axioms glueFixedPoint_delta_one
#print axioms simIter_one_eq_glueMap
#print axioms ideal_domains
#print axioms rail_top_coords
#print axioms rail_bot_coords
#print axioms switchCenter_coords
#print axioms switchExit_coords
#print axioms scale_explicit
#print axioms point_coords_of_ideal
#print axioms ideal_glue_and_width_eq
#print axioms dist_switchCenter_sq_sub_r_sq
#print axioms dist_switchCenter_sub_r_eq
#print axioms dist_mirrorX_point_of_ideal
#print axioms ideal_trig_and_x_boxes
#print axioms rail_boxes_of_input
#print axioms geom_bounds_from_ideal_and_rO_k
#print axioms scale_box_from_ideal_and_r
#print axioms tail_ineqs_from_ideal_and_rO_k
#print axioms tail_ineqs_from_ideal_and_rO
#print axioms basic_bounds_from_ideal_and_rO_k_1e6

end

end DT.Lean20D
