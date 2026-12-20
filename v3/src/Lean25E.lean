import Lean23P
import Lean23M
import Arcs25

/-!
# Lean25E：`p.turn` 严格内点 × `p.lower (-p.X)`（含两端点）完整闭合

命名空间：`DT.Lean25E`
交付目录：`scratch/Lean25E`

## 主要结论

对任意 `p : DT.Layer20.Plan`，无任何额外假设地证明：
- `turn_interior_lower_tiles : Tiles p.built p.built.K (turnInterior p) (p.lower (-p.X))`
  其中 `turnInterior p := p.turn \ {p.botSite, p.exitSite}`，并同时证明
  `turnInterior_eq_Ioo` 确认其精确等于 `Ioo p.low p.high` 上的参数像。
- `turn_Ioo_lower_tiles`：直接按 `θ ∈ Ioo p.low p.high` 与 `g ∈ Icc (-p.X) p.G` 表述的等价定理。

## 证明结构（完全无二分证书树）

1. **常数与区间包围**（`by decide`）：
   - 利用 `ode_x_tight_enclosure` 与 `evalZIv` 导出：
     - `∀ g ∈ [-p.X, p.G], 0.56 ≤ p.s.x g`
     - `∀ g ∈ [-0.42549, -0.31145], 0.5785 ≤ p.s.x g`
     - `∀ g ∈ [-0.31145, p.G], 0.56 ≤ p.s.x g ∧ p.s.x g ≤ 0.5786`
     - `∀ g ∈ [-0.42549, p.G], 0.56 ≤ p.s.x g ∧ p.s.x g ≤ 0.6528`
   - 利用 `Lean23M.lowerIv` / `RIv` / `vGIv`、`Lean24H.botG0Iv`/`botG1Iv`、`Tiles25.lowIv`/`highIv`
     导出 `p.O`、`p.low`、`p.high`、`p.R`、`q(-0.42549)`、`q(-0.31145)`、`p.v p.G - p.v (-0.31145)` 的精确有理界，
     并用 `Iv.mem_sinMacPos` 一次性验证所需的 5 个 `Real.sin` 有理数值界。
   - 利用 `Lean23M.lowerIv` 在全部 16 个窗口上证得 `∀ g ∈ [-p.X, p.G], -0.02 ≤ q_x ∧ q_y ≤ -0.80`。
2. **`θ` 方向全局单调性**：
   对任意 `g ∈ [-p.X, p.G]`，`θ ↦ ⟪unitVec θ, p.s.rail (-1) g - p.O⟫` 在 `[p.low, p.high]` 上单调递减
   （导数为 `⟪rot90 (unitVec θ), q - p.O⟫ ≤ 0`，由 `θ = p.low`、`θ = 0`、`θ = p.high` 三处非正性经三角凸组合推出）。
3. **非角落区域（严格法向负，`Lean23P.turn_interior_stop_rail_of_dot_neg`）**：
   - `g ∈ [-p.X, -0.42549], θ ∈ (p.low, p.high)`：`f_low` 递增且 `f_low(-0.42549) < 0`。
   - `g ∈ [-0.42549, -0.31145], θ ∈ [p.low + 0.07, p.high)`：`f_{low+0.07}` 递增且 `f_{low+0.07}(-0.31145) < 0`。
   - `g ∈ [-0.31145, p.G), θ ∈ [p.low + 0.07, p.high)`：窗口 15 上 `f'_{low+0.07} ≤ 0.004 * v'`，
     故 `f_{low+0.07}(g) ≤ f_{low+0.07}(-0.31145) + 0.004 * (p.v p.G - p.v (-0.31145)) < 0`。
4. **解析角落（`g ∈ [-0.42549, p.G), θ ∈ (p.low, p.low + 0.07]`，涵盖任意小尺度与 `s = 0`）**：
   - 由窗口 11..15 得 `|g - arcsin(p.s.x g) - p.low| ≤ 0.20`，积分单调性给出
     `0 ≤ ⟪-t_low, d⟫` 与 `|⟪n_low, d⟫| ≤ 0.25 * ⟪-t_low, d⟫`（其中 `d = q - p.bot`）。
   - 取 `l : ℕ` 使 `0.8 * p.R * δ ≤ 0.04 * (1.18)^(-l) ≤ 1.18 * 0.8 * p.R * δ`（`δ = θ - p.low`），
     令 `w = guard p.botSite (-0.938) 0.04 coeffB l ∈ p.built.K`。
   - 通过 `0.35 * ‖w - p_θ‖² ≤ p.R * δ * ⟪n_θ, w - p_θ⟫`、`0 < ⟪n_θ, w - p_θ⟫` 与
     AM-GM 不等式 `δ * ⟪n_θ, q - p_θ⟫ < (0.35 / p.R) * ‖q - p_θ‖²`，
     经圆幂恒等式抵消后调用 `turn_interior_stop_rail_of_dot_nonpos` / `turn_interior_stop_rail_of_ratio`。
5. **端点 `g = p.G`**：直接复用 `Lean23P.turn_ne_botSite_botSite_tiles`。

零 `sorry`、零 `admit`、零 `native_decide`、零自定义公理。
-/

open Real Set Filter Topology DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23M DT.Lean23P DT.Tiles25
open scoped RealInnerProductSpace Classical

namespace DT.Lean25E

/-! ## 第一部分：可计算常数检查（内核 `decide`） -/

private def winU : Iv := ⟨-1425500000000000000, 1425500000000000000⟩
private def winZ (i : ℕ) : Iv :=
  ⟨(readSeg i).m - 1425500000000000000, (readSeg i).m + 1425500000000000000⟩
private def xIvOf (i : ℕ) : Iv :=
  ⟨(evalZIv (readSeg i).pLo winU).lo, (evalZIv (readSeg i).pHi winU).hi⟩

private def sc100 (q : ℤ) : ℤ := q * 1000000000000000000
private def sc10000 (q : ℤ) : ℤ := q * 10000000000000000

private def checkWinBounds (i : ℕ) : Bool :=
  let xI := xIvOf i
  let qI := lowerIv i (winZ i)
  decide (sc10000 5600 ≤ xI.lo) &&
  decide (sc100 (-2) ≤ qI.1.lo) &&
  decide (qI.2.1.hi ≤ sc100 (-80)) &&
  (if 11 ≤ i then decide (xI.hi ≤ sc10000 6528) else true) &&
  (if 11 ≤ i && i ≤ 14 then decide (sc10000 5785 ≤ xI.lo) else true) &&
  (if i = 15 then decide (xI.hi ≤ sc10000 5786) else true)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private lemma checkWinBounds_ok {i : ℕ} (hi : i < 16) : checkWinBounds i = true := by
  interval_cases i <;> rfl

-- 两个精确分割点：窗口 10 右界 -0.42549，窗口 14 右界 -0.31145
private def gCutZ : ℤ := -42549000000000000000
private def gMidZ : ℤ := -31145000000000000000
private def gCutIv : Iv := Iv.ofIntScaled gCutZ
private def gMidIv : Iv := Iv.ofIntScaled gMidZ

private def O0Raw : Iv := Lean24H.botG0Iv.sub (RIv.mul lowIv.cosMac)
private def O1Raw : Iv := Lean24H.botG1Iv.sub (RIv.mul (sine lowIv))
private def qCutIv : Iv × Iv × Iv := lowerIv 10 gCutIv
private def qMidIv : Iv × Iv × Iv := lowerIv 14 gMidIv
private def thMidIv : Iv := lowIv.add (Iv.ofIntScaled 7000000000000000000)

private def dotOIv (thI : Iv) (q : Iv × Iv × Iv) : Iv :=
  let dx := q.1.sub O0Raw
  let dy := q.2.1.sub O1Raw
  ((thI.cosMac.mul dx).add ((sine thI).mul dy)).sub RIv

private def checkConstants : Bool :=
  -- 全局参数
  decide (-100000000000000000000 ≤ lowIv.lo) &&
  decide (lowIv.hi ≤ -99000000000000000000) &&
  decide (-99616100000000000000 ≤ lowIv.lo) &&
  decide (lowIv.hi ≤ -99616000000000000000) &&
  decide (0 ≤ highIv.lo) &&
  decide (highIv.hi ≤ 38000000000000000000) &&
  decide (50900000000000000000 ≤ O0Raw.lo) &&
  decide (O0Raw.hi ≤ 50910000000000000000) &&
  decide (-32200000000000000000 ≤ O1Raw.lo) &&
  decide (O1Raw.hi ≤ -32100000000000000000) &&
  decide (59134000000000000000 ≤ RIv.lo) &&
  decide (RIv.hi ≤ 59135000000000000000) &&
  -- 两点严格法向负与弧长差
  decide ((dotOIv lowIv qCutIv).hi < 0) &&
  decide ((dotOIv thMidIv qMidIv).hi ≤ -50000000000000000) &&
  decide (vGIv.hi - qMidIv.2.2.lo ≤ 4300000000000000000) &&
  -- 5 个 sin 有理数值界（经 sinMacPos）
  decide ((Iv.ofIntScaled 58000000000000000000).sinMacPos.hi ≤ 56000000000000000000) &&
  decide ((Iv.ofIntScaled 61600000000000000000).sinMacPos.hi ≤ 57850000000000000000) &&
  decide (57860000000000000000 ≤ (Iv.ofIntScaled 61800000000000000000).sinMacPos.lo) &&
  decide ((Iv.ofIntScaled 59000000000000000000).sinMacPos.hi ≤ 56000000000000000000) &&
  decide (65280000000000000000 ≤ (Iv.ofIntScaled 72000000000000000000).sinMacPos.lo) &&
  -- cos/sin(0.20) 界用于 |tan(ψ)| ≤ 0.25 与 cos > 0
  decide ((Iv.ofIntScaled 20000000000000000000).sinMacPos.hi ≤ 20000000000000000000) &&
  decide (98000000000000000000 ≤ (Iv.ofIntScaled 20000000000000000000).cosMac.lo) &&
  -- sin/cos(0.38) 界用于 θ = high
  decide ((Iv.ofIntScaled 38000000000000000000).sinMacPos.hi ≤ 38000000000000000000) &&
  decide (92000000000000000000 ≤ (Iv.ofIntScaled 38000000000000000000).cosMac.lo)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private lemma checkConstants_ok : checkConstants = true := by rfl

private lemma mem_of_scaled {z : ℤ} {x : ℝ} (h : (z : ℝ) / SR = x) :
    (Iv.ofIntScaled z).mem x := by
  simpa only [h] using Iv.mem_ofIntScaled z

private lemma rot90_0 (v : P) : rot90 v 0 = -v 1 := by simp [rot90]
private lemma rot90_1 (v : P) : rot90 v 1 = v 0 := by simp [rot90]
private lemma eVec_0 (θ : ℝ) : eVec θ 0 = Real.cos θ := by simp [eVec]
private lemma eVec_1 (θ : ℝ) : eVec θ 1 = Real.sin θ := by simp [eVec]

private lemma sc100_div_SR (q : ℤ) : ((sc100 q : ℤ) : ℝ) / SR = (q : ℝ) / 100 := by
  unfold sc100 SR S; push_cast; ring

private lemma sc10000_div_SR (q : ℤ) : ((sc10000 q : ℤ) : ℝ) / SR = (q : ℝ) / 10000 := by
  unfold sc10000 SR S; push_cast; ring

private lemma iv_hi_le {a : Iv} {x : ℝ} {z : ℤ} (h : a.mem x) (hle : a.hi ≤ z) :
    x ≤ (z : ℝ) / SR :=
  h.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hle) SR_pos.le)

private lemma iv_le_lo {a : Iv} {x : ℝ} {z : ℤ} (h : a.mem x) (hle : z ≤ a.lo) :
    (z : ℝ) / SR ≤ x :=
  (div_le_div_of_nonneg_right (by exact_mod_cast hle) SR_pos.le).trans h.1

private lemma sin_le_of_mac {a b : ℝ} (ha : 0 ≤ a) (z : ℤ) (zb : ℤ)
    (hza : a = (z : ℝ) / SR) (hzb : b = (zb : ℝ) / SR)
    (hchk : (Iv.ofIntScaled z).sinMacPos.hi ≤ zb) : Real.sin a ≤ b := by
  have hm : (Iv.ofIntScaled z).mem a := by rw [hza]; exact Iv.mem_ofIntScaled z
  have hs := Iv.mem_sinMacPos ha hm
  rw [hzb]; exact iv_hi_le hs hchk

private lemma le_sin_of_mac {a b : ℝ} (ha : 0 ≤ a) (z : ℤ) (zb : ℤ)
    (hza : a = (z : ℝ) / SR) (hzb : b = (zb : ℝ) / SR)
    (hchk : zb ≤ (Iv.ofIntScaled z).sinMacPos.lo) : b ≤ Real.sin a := by
  have hm : (Iv.ofIntScaled z).mem a := by rw [hza]; exact Iv.mem_ofIntScaled z
  have hs := Iv.mem_sinMacPos ha hm
  rw [hzb]; exact iv_le_lo hs hchk

private lemma le_arcsin_of_sin_le {x a : ℝ} (ha : a ∈ Icc (-(π / 2)) (π / 2))
    (_hx : x ≤ 1) (h : Real.sin a ≤ x) : a ≤ Real.arcsin x := by
  have h1 : Real.arcsin (Real.sin a) ≤ Real.arcsin x := Real.arcsin_le_arcsin h
  rwa [Real.arcsin_sin ha.1 ha.2] at h1

private lemma arcsin_le_of_le_sin {x a : ℝ} (ha : a ∈ Icc (-(π / 2)) (π / 2))
    (_hx : -1 ≤ x) (h : x ≤ Real.sin a) : Real.arcsin x ≤ a := by
  have h1 : Real.arcsin x ≤ Real.arcsin (Real.sin a) := Real.arcsin_le_arcsin h
  rwa [Real.arcsin_sin ha.1 ha.2] at h1

/-! ## 第二部分：从 `checkWinBounds` 与 `checkConstants` 导出真实实数界 -/

noncomputable section

private lemma const_facts (p : Plan) :
    (-0.996161 : ℝ) ≤ p.low ∧ p.low ≤ -0.996160 ∧
    (0 : ℝ) ≤ p.high ∧ p.high ≤ 0.38 ∧
    (0.5090 : ℝ) ≤ p.O 0 ∧ p.O 0 ≤ 0.5091 ∧
    (-0.3220 : ℝ) ≤ p.O 1 ∧ p.O 1 ≤ -0.3210 ∧
    (0.59134 : ℝ) ≤ p.R ∧ p.R ≤ 0.59135 := by
  have hc := checkConstants_ok
  simp only [checkConstants, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩,
    _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hl := low_ok p
  have hh := high_ok p
  have hR := R_mem p
  obtain ⟨hb0, hb1⟩ := Lean24H.botG_mem p
  have hO0_eq : p.O 0 = p.bot 0 - p.R * cos p.low := by
    have : p.bot = p.O + p.R • unitVec p.low := p.low_eq.symm
    have h0 := congrArg (fun v : P => v 0) this
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitVec_zero] at h0
    linarith
  have hO1_eq : p.O 1 = p.bot 1 - p.R * sin p.low := by
    have : p.bot = p.O + p.R • unitVec p.low := p.low_eq.symm
    have h1 := congrArg (fun v : P => v 1) this
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitVec_one] at h1
    linarith
  have hO0m : O0Raw.mem (p.O 0) := by
    rw [hO0_eq]; exact Iv.mem_sub hb0 (Iv.mem_mul hR (Iv.mem_cosMac hl))
  have hO1m : O1Raw.mem (p.O 1) := by
    rw [hO1_eq]; exact Iv.mem_sub hb1 (Iv.mem_mul hR (sine_ok hl))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := iv_le_lo hl h3; norm_num [SR, S] at this; linarith
  · have := iv_hi_le hl h4; norm_num [SR, S] at this; linarith
  · have := iv_le_lo hh h5; norm_num [SR, S] at this; linarith
  · have := iv_hi_le hh h6; norm_num [SR, S] at this; linarith
  · have := iv_le_lo hO0m h7; norm_num [SR, S] at this; linarith
  · have := iv_hi_le hO0m h8; norm_num [SR, S] at this; linarith
  · have := iv_le_lo hO1m h9; norm_num [SR, S] at this; linarith
  · have := iv_hi_le hO1m h10; norm_num [SR, S] at this; linarith
  · have := iv_le_lo hR h11; norm_num [SR, S] at this; linarith
  · have := iv_hi_le hR h12; norm_num [SR, S] at this; linarith

private lemma O_raw_mem (p : Plan) : O0Raw.mem (p.O 0) ∧ O1Raw.mem (p.O 1) := by
  have hl := low_ok p
  have hR := R_mem p
  obtain ⟨hb0, hb1⟩ := Lean24H.botG_mem p
  have hO0_eq : p.O 0 = p.bot 0 - p.R * cos p.low := by
    have : p.bot = p.O + p.R • unitVec p.low := p.low_eq.symm
    have h0 := congrArg (fun v : P => v 0) this
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitVec_zero] at h0
    linarith
  have hO1_eq : p.O 1 = p.bot 1 - p.R * sin p.low := by
    have : p.bot = p.O + p.R • unitVec p.low := p.low_eq.symm
    have h1 := congrArg (fun v : P => v 1) this
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitVec_one] at h1
    linarith
  exact ⟨hO0_eq ▸ Iv.mem_sub hb0 (Iv.mem_mul hR (Iv.mem_cosMac hl)),
         hO1_eq ▸ Iv.mem_sub hb1 (Iv.mem_mul hR (sine_ok hl))⟩

private lemma win_facts (p : Plan) {z : ℝ} (hzI : z ∈ Icc (-p.X) p.G) :
    (0.56 : ℝ) ≤ p.s.x z ∧
    (-0.02 : ℝ) ≤ p.s.rail (-1) z 0 ∧
    p.s.rail (-1) z 1 ≤ -0.80 ∧
    ((-0.42549 : ℝ) ≤ z → p.s.x z ≤ 0.6528) ∧
    ((-0.42549 : ℝ) ≤ z → z ≤ -0.31145 → (0.5785 : ℝ) ≤ p.s.x z) ∧
    ((-0.31145 : ℝ) ≤ z → p.s.x z ≤ 0.5786) := by
  have hz : z ∈ times p.X := Road.times_main p hzI
  have x_of_win : ∀ i : ℕ, i < 16 → DT.Radial21.Window i z →
      (xIvOf i).mem (p.s.x z) ∧ (lowerIv i (winZ i)).1.mem (p.s.rail (-1) z 0) ∧
      (lowerIv i (winZ i)).2.1.mem (p.s.rail (-1) z 1) := by
    intro i hi hw
    have hmem_z : (winZ i).mem z := by
      have j := abs_le.mp hw
      unfold ctr mid W segWZ at j
      simp only [Iv.mem, winZ, Int.cast_sub, Int.cast_add, sub_div, add_div]
      norm_num [SR, S] at j ⊢
      exact ⟨by linarith, by linarith⟩
    have hmem_u : winU.mem (z - ctr i) := by
      have j := abs_le.mp hw
      unfold W segWZ at j
      simp only [Iv.mem, winU, Int.cast_neg, neg_div]
      norm_num [SR, S] at j ⊢
      exact j
    have ha := p.ideal.sel.a
    have hx_bound : evalZ (readSeg i).pLo (z - ctr i) ≤ p.s.x z ∧
        p.s.x z ≤ evalZ (readSeg i).pHi (z - ctr i) := by
      apply ode_x_tight_enclosure ha.u ha.hx ha.eq ha.ix ha.init rfl ha.ode i (readSeg i)
        (series hi) z
      have j := abs_le.mp hw
      unfold ctr mid W at j
      rw [mem_Icc, max_le_iff, le_min_iff]
      push_cast
      exact ⟨⟨hz.1, by rw [sub_div]; linarith⟩, hz.2, by rw [add_div]; linarith⟩
    have hxI : (xIvOf i).mem (p.s.x z) := by
      have hl := mem_evalZIv (readSeg i).pLo winU hmem_u
      have hh := mem_evalZIv (readSeg i).pHi winU hmem_u
      exact ⟨hl.1.trans hx_bound.1, hx_bound.2.trans hh.2⟩
    have hq := lowerIv_mem hi hz hw hmem_z
    exact ⟨hxI, hq.1, hq.2.1⟩
  have chk_of_win : ∀ i : ℕ, i < 16 → DT.Radial21.Window i z →
      (0.56 : ℝ) ≤ p.s.x z ∧
      (-0.02 : ℝ) ≤ p.s.rail (-1) z 0 ∧
      p.s.rail (-1) z 1 ≤ -0.80 ∧
      (11 ≤ i → p.s.x z ≤ 0.6528) ∧
      (11 ≤ i → i ≤ 14 → (0.5785 : ℝ) ≤ p.s.x z) ∧
      (i = 15 → p.s.x z ≤ 0.5786) := by
    intro i hi hw
    obtain ⟨hxI, hq0, hq1⟩ := x_of_win i hi hw
    have hc := checkWinBounds_ok hi
    simp only [checkWinBounds, Bool.and_eq_true] at hc
    rcases hc with ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := iv_le_lo hxI (decide_eq_true_eq.mp c1); rw [sc10000_div_SR] at this; norm_num at this; linarith
    · have := iv_le_lo hq0 (decide_eq_true_eq.mp c2); rw [sc100_div_SR] at this; norm_num at this; linarith
    · have := iv_hi_le hq1 (decide_eq_true_eq.mp c3); rw [sc100_div_SR] at this; norm_num at this; linarith
    · intro h11; simp only [h11, ↓reduceIte, decide_eq_true_eq] at c4
      have := iv_hi_le hxI c4; rw [sc10000_div_SR] at this; norm_num at this; linarith
    · intro h11 h14; simp only [h11, h14, decide_true, and_self, ↓reduceIte, decide_eq_true_eq] at c5
      have := iv_le_lo hxI c5; rw [sc10000_div_SR] at this; norm_num at this; linarith
    · intro h15; subst h15; simp only [↓reduceIte, decide_eq_true_eq] at c6
      have := iv_hi_le hxI c6; rw [sc10000_div_SR] at this; norm_num at this; linarith
  have win_of_range : ∀ i : ℕ, i < 16 →
      -0.7391 + (i : ℝ) * 0.02851 ≤ z → z ≤ -0.7391 + ((i : ℝ) + 1) * 0.02851 →
      DT.Radial21.Window i z := by
    intro i hi hlo hhi
    rw [DT.Radial21.Window, w_eq, ctr_eq hi, abs_le]
    constructor <;> linarith
  have hzG : z ≤ -0.28294 := by
    have hg := (Lean20A.ideal_root_tight p.ideal).2.2.2.1
    linarith [hzI.2, hg.2]
  obtain ⟨i₀, hi₀, hw₀⟩ := coverage hz
  obtain ⟨hx56, hqx, hqy, _, _, _⟩ := chk_of_win i₀ hi₀ hw₀
  have h11_15 : (-0.42549 : ℝ) ≤ z →
      p.s.x z ≤ 0.6528 ∧
      (z ≤ -0.31145 → (0.5785 : ℝ) ≤ p.s.x z) ∧
      ((-0.31145 : ℝ) ≤ z → p.s.x z ≤ 0.5786) := by
    intro hz1
    by_cases h1 : z ≤ -0.39698
    · have hw := win_of_range 11 (by decide) (by norm_num; linarith) (by norm_num; linarith)
      obtain ⟨_, _, _, a, b, _⟩ := chk_of_win 11 (by decide) hw
      exact ⟨a (by decide), fun _ => b (by decide) (by decide), fun h => by
        exfalso; linarith⟩
    by_cases h2 : z ≤ -0.36847
    · have hw := win_of_range 12 (by decide) (by norm_num; linarith) (by norm_num; linarith)
      obtain ⟨_, _, _, a, b, _⟩ := chk_of_win 12 (by decide) hw
      exact ⟨a (by decide), fun _ => b (by decide) (by decide), fun h => by
        exfalso; linarith⟩
    by_cases h3 : z ≤ -0.33996
    · have hw := win_of_range 13 (by decide) (by norm_num; linarith) (by norm_num; linarith)
      obtain ⟨_, _, _, a, b, _⟩ := chk_of_win 13 (by decide) hw
      exact ⟨a (by decide), fun _ => b (by decide) (by decide), fun h => by
        exfalso; linarith⟩
    by_cases h4 : z ≤ -0.31145
    · have hw := win_of_range 14 (by decide) (by norm_num; linarith) (by norm_num; linarith)
      obtain ⟨_, _, _, a, b, _⟩ := chk_of_win 14 (by decide) hw
      exact ⟨a (by decide), fun _ => b (by decide) (by decide), fun h => by
        have hw15 := win_of_range 15 (by decide) (by norm_num; linarith) (by norm_num; linarith)
        exact (chk_of_win 15 (by decide) hw15).2.2.2.2.2 rfl⟩
    · have hw15 := win_of_range 15 (by decide) (by norm_num; linarith) (by norm_num; linarith)
      obtain ⟨_, _, _, a, _, c⟩ := chk_of_win 15 (by decide) hw15
      exact ⟨a (by decide), fun h => by exfalso; linarith, fun _ => c rfl⟩
  exact ⟨hx56, hqx, hqy, fun h => (h11_15 h).1, fun h1 h2 => (h11_15 h1).2.1 h2,
    fun h => (h11_15 (by linarith)).2.2 h⟩

/-! ## 第三部分：导数与 `g`、`θ` 单调性 -/

private lemma lower_hasDerivAt_v (p : Plan) {g : ℝ} (hg : g ∈ Ioo p.s.lo p.s.hi) :
    HasDerivAt p.v (p.s.speed (-1) g) g := by
  have h0 : -p.X ∈ Icc p.s.lo p.s.hi := Ioo_subset_Icc_self (valid (entry p))
  exact p.s.hasDerivAt_arcLen (σ := -1) h0 hg

private lemma inner_unit_railTangent_bot (θ g x : ℝ) :
    ⟪unitVec θ, railTangent (-1) g x⟫ = -Real.sin (g - Real.arcsin x - θ) := by
  unfold railTangent
  have h1 : -(-1 : ℝ) = 1 := by ring
  rw [h1, one_smul]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    rot90_0, rot90_1, eVec_0, eVec_1, unitVec_zero, unitVec_one, star_trivial, neg_mul]
  rw [Real.sin_sub]
  ring

private lemma inner_rot90_railTangent_bot (θ g x : ℝ) :
    ⟪rot90 (unitVec θ), railTangent (-1) g x⟫ = Real.cos (g - Real.arcsin x - θ) := by
  unfold railTangent
  have h1 : -(-1 : ℝ) = 1 := by ring
  rw [h1, one_smul]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    rot90_0, rot90_1, eVec_0, eVec_1, unitVec_zero, unitVec_one, star_trivial, neg_mul]
  rw [Real.cos_sub]
  ring

private lemma hasDerivAt_dot_lower (p : Plan) (e : P) {g : ℝ} (hg : g ∈ times p.X) :
    HasDerivAt (fun t => ⟪e, p.s.rail (-1) t⟫)
      (p.s.speed (-1) g * ⟪e, railTangent (-1) g (p.s.x g)⟫) g := by
  have hd := (hasDerivAt_const g e).inner ℝ
    (p.s.hasDerivAt_rail (σ := -1) (by norm_num) (Ioo_subset_Icc_self (valid hg)))
  convert hd using 1
  simp only [inner_zero_left, add_zero, StripData.tangent, real_inner_smul_right]

private lemma rail_bot_eq_lower (p : Plan) {g : ℝ} :
    p.s.rail (-1) g = p.s.rail (-1) g := rfl

/-- 对任意 `g ∈ [-p.X, p.G]` 与 `θ ∈ [p.low, p.high]`，`⟪rot90 (unitVec θ), q(g) - p.O⟫ ≤ 0`。 -/
private lemma lower_dot_tangent_nonpos (p : Plan) {g θ : ℝ}
    (hg : g ∈ Icc (-p.X) p.G) (hθ : θ ∈ Icc p.low p.high) :
    ⟪rot90 (unitVec θ), p.s.rail (-1) g - p.O⟫ ≤ 0 := by
  have hgT : g ∈ times p.X := Road.times_main p hg
  obtain ⟨hl_lo, hl_hi, hh_lo, hh_hi, hO0_lo, hO0_hi, hO1_lo, hO1_hi, hR_lo, hR_hi⟩ := const_facts p
  obtain ⟨hx56, hqx, hqy, _, _, _⟩ := win_facts p hg
  -- θ = 0 处：⟪rot90 (unitVec 0), q - O⟫ = q_y - O_y < 0
  have h0_neg : ⟪rot90 (unitVec 0), p.s.rail (-1) g - p.O⟫ ≤ 0 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      rot90_0, rot90_1, unitVec_zero, unitVec_one, PiLp.sub_apply,
      Real.sin_zero, Real.cos_zero, neg_zero, star_trivial]
    linarith
  -- θ = p.low 处：g ↦ ⟪rot90 (unitVec p.low), q(g) - O⟫ 在 [-X, G] 上单调递增且在 G 处为 0
  have hlow_np : ⟪rot90 (unitVec p.low), p.s.rail (-1) g - p.O⟫ ≤ 0 := by
    let φ : ℝ → ℝ := fun t => ⟪rot90 (unitVec p.low), p.s.rail (-1) t - p.O⟫
    have hmono : MonotoneOn φ (Icc (-p.X) p.G) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · intro t ht
        have hd := (hasDerivAt_dot_lower p (rot90 (unitVec p.low)) (Road.times_main p ht)).sub_const
          ⟪rot90 (unitVec p.low), p.O⟫
        have heq : φ = fun u => ⟪rot90 (unitVec p.low), p.s.rail (-1) u⟫ -
            ⟪rot90 (unitVec p.low), p.O⟫ := by funext u; simp [φ, inner_sub_right]
        rw [heq]; exact hd.continuousAt.continuousWithinAt
      · intro t ht
        have htI : t ∈ Icc (-p.X) p.G := interior_subset ht
        have hd := (hasDerivAt_dot_lower p (rot90 (unitVec p.low)) (Road.times_main p htI)).sub_const
          ⟪rot90 (unitVec p.low), p.O⟫
        have heq : φ = fun u => ⟪rot90 (unitVec p.low), p.s.rail (-1) u⟫ -
            ⟪rot90 (unitVec p.low), p.O⟫ := by funext u; simp [φ, inner_sub_right]
        rw [heq]; exact hd.differentiableAt.differentiableWithinAt
      · intro t ht
        have htI : t ∈ Icc (-p.X) p.G := interior_subset ht
        have htT : t ∈ times p.X := Road.times_main p htI
        have hd := (hasDerivAt_dot_lower p (rot90 (unitVec p.low)) htT).sub_const
          ⟪rot90 (unitVec p.low), p.O⟫
        have heq : φ = fun u => ⟪rot90 (unitVec p.low), p.s.rail (-1) u⟫ -
            ⟪rot90 (unitVec p.low), p.O⟫ := by funext u; simp [φ, inner_sub_right]
        rw [heq, hd.deriv, inner_rot90_railTangent_bot]
        have hspd : 0 ≤ p.s.speed (-1) t :=
          (p.s.speed_pos (by norm_num) (Ioo_subset_Icc_self (valid htT))).le
        have hX := dottie_X_bounds p.ideal.sel.a.hx p.ideal.sel.a.eq
        have harc_le : Real.arcsin (p.s.x t) ≤ π / 2 := Real.arcsin_le_pi_div_two _
        have harc_nn : 0 ≤ Real.arcsin (p.s.x t) :=
          Real.arcsin_nonneg.mpr (p.s.x_pos (Ioo_subset_Icc_self (valid htT))).le
        have hG := (Lean20A.ideal_root_tight p.ideal).2.2.2.1
        have hcos : 0 ≤ Real.cos (t - Real.arcsin (p.s.x t) - p.low) :=
          Real.cos_nonneg_of_mem_Icc
            ⟨by linarith [htI.1, hX.2, harc_le, hl_lo],
             by linarith [htI.2, hG.2, harc_nn, hl_lo, Real.pi_gt_three]⟩
        exact mul_nonneg hspd hcos
    have hG_zero : φ p.G = 0 := by
      have hb : p.s.rail (-1) p.G - p.O = p.R • unitVec p.low := by
        have := p.low_eq.symm
        change p.bot = p.O + p.R • unitVec p.low at this
        change p.bot - p.O = p.R • unitVec p.low
        rw [this]; abel
      simp only [φ, hb, real_inner_smul_right]
      have hperp : ⟪rot90 (unitVec p.low), unitVec p.low⟫ = 0 := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
          rot90_0, rot90_1, unitVec_zero, unitVec_one, star_trivial]
        ring
      rw [hperp, mul_zero]
    exact (hmono hg ⟨(goodG p).1.1, le_rfl⟩ hg.2).trans hG_zero.le
  -- 分 [p.low, 0] 与 [0, p.high] 做非负线性组合
  rcases le_total θ 0 with hle0 | hge0
  · -- θ ∈ [p.low, 0]：rot90 (unitVec θ) = a • rot90 (unitVec p.low) + b • rot90 (unitVec 0)
    have hsd : 0 < Real.sin (-p.low) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_gt_three])
    have ha : 0 ≤ Real.sin (-θ) / Real.sin (-p.low) :=
      div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hθ.1, hl_lo, Real.pi_gt_three])) hsd.le
    have hb : 0 ≤ Real.sin (θ - p.low) / Real.sin (-p.low) :=
      div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hl_lo, Real.pi_gt_three])) hsd.le
    have hcomb : rot90 (unitVec θ) =
        (Real.sin (-θ) / Real.sin (-p.low)) • rot90 (unitVec p.low) +
        (Real.sin (θ - p.low) / Real.sin (-p.low)) • rot90 (unitVec 0) := by
      ext i; fin_cases i
      · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rot90_0,
          unitVec_one, Real.sin_zero, neg_zero, mul_zero, add_zero]
        field_simp [hsd.ne']
        rw [Real.sin_neg, Real.sin_neg]; ring
      · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rot90_1,
          unitVec_zero, Real.cos_zero, mul_one]
        field_simp [hsd.ne']
        rw [Real.sin_neg, Real.sin_neg, Real.sin_sub]; ring
    rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hlow_np) (mul_nonpos_of_nonneg_of_nonpos hb h0_neg)
  · -- θ ∈ [0, p.high]：直接由 q_x ≥ -0.02, q_y ≤ -0.80 证负
    have hc := checkConstants_ok
    simp only [checkConstants, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨⟨_, _⟩, hs38⟩, hc38⟩
    have hsin_le : Real.sin θ ≤ 0.38 := by
      have h1 : Real.sin θ ≤ Real.sin (0.38 : ℝ) :=
        Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [Real.pi_gt_three], by linarith [hθ.2, hh_hi, Real.pi_gt_three]⟩
          ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
          (hθ.2.trans hh_hi)
      have h2 : Real.sin (0.38 : ℝ) ≤ 0.38 :=
        sin_le_of_mac (a := (0.38 : ℝ)) (b := (0.38 : ℝ)) (by norm_num) 38000000000000000000 38000000000000000000
          (by norm_num [SR, S]) (by norm_num [SR, S]) hs38
      exact h1.trans h2
    have hsin_nn : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hge0 (by linarith [hθ.2, hh_hi, Real.pi_gt_three])
    have hcos_ge : 0.92 ≤ Real.cos θ := by
      have h1 : Real.cos 0.38 ≤ Real.cos θ :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨hge0, by linarith [hθ.2, hh_hi, Real.pi_gt_three]⟩
          ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
          (hθ.2.trans hh_hi)
      have h2 : (Iv.ofIntScaled 38000000000000000000).cosMac.mem (Real.cos 0.38) :=
        Iv.mem_cosMac (mem_of_scaled (by norm_num [SR, S]))
      have h3 := iv_le_lo h2 hc38
      norm_num [SR, S] at h3
      linarith
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      rot90_0, rot90_1, unitVec_zero, unitVec_one, PiLp.sub_apply, star_trivial]
    nlinarith only [hsin_nn, hsin_le, hcos_ge, hqx, hqy, hO0_hi, hO1_lo]

/-- 对任意 `g ∈ [-p.X, p.G]` 和 `p.low ≤ θ₁ ≤ θ₂ ≤ p.high`，
    `⟪unitVec θ₂, q - p_θ₂⟫ ≤ ⟪unitVec θ₁, q - p_θ₁⟫`。 -/
private lemma dot_turn_antitone_theta (p : Plan) {g θ₁ θ₂ : ℝ}
    (hg : g ∈ Icc (-p.X) p.G) (h1 : θ₁ ∈ Icc p.low p.high) (h2 : θ₂ ∈ Icc p.low p.high)
    (hle : θ₁ ≤ θ₂) :
    ⟪unitVec θ₂, p.s.rail (-1) g - p.face.atAngle θ₂⟫ ≤
    ⟪unitVec θ₁, p.s.rail (-1) g - p.face.atAngle θ₁⟫ := by
  have heq : ∀ θ : ℝ, ⟪unitVec θ, p.s.rail (-1) g - p.face.atAngle θ⟫ =
      ⟪unitVec θ, p.s.rail (-1) g - p.O⟫ - p.R := by
    intro θ
    have hsub : p.s.rail (-1) g - p.face.atAngle θ = (p.s.rail (-1) g - p.O) - p.R • unitVec θ := by
      change p.s.rail (-1) g - (p.O + p.R • unitVec θ) = _; abel
    rw [hsub, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_unitVec]
    ring
  rw [heq θ₂, heq θ₁]
  apply sub_le_sub_right _ p.R
  have hanti : AntitoneOn (fun θ => ⟪unitVec θ, p.s.rail (-1) g - p.O⟫) (Icc p.low p.high) := by
    let c := p.s.rail (-1) g - p.O
    have hd_all : ∀ θ : ℝ, HasDerivAt (fun t => ⟪unitVec t, c⟫) ⟪rot90 (unitVec θ), c⟫ θ := by
      intro θ
      have hu : ∀ t, unitVec t = eVec t := fun t => by ext i; fin_cases i <;> simp [unitVec, eVec]
      simp only [hu]
      have hd := (hasDerivAt_eVec θ).inner ℝ (hasDerivAt_const θ c)
      convert hd using 1
      rw [inner_zero_right, zero_add]
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun θ _ => (hd_all θ).continuousAt.continuousWithinAt)
      (fun θ _ => (hd_all θ).differentiableAt.differentiableWithinAt)
      (fun θ hθ => by
        rw [(hd_all θ).deriv]
        exact lower_dot_tangent_nonpos p hg (interior_subset hθ))
  exact hanti h1 h2 hle

/-! ## 第四部分：非角落区域严格法向负（零二分树） -/

private lemma gCut_mem_times (p : Plan) : (-0.42549 : ℝ) ∈ Icc (-p.X) p.G ∧ DT.Radial21.Window 10 (-0.42549) := by
  have hX := dottie_X_bounds p.ideal.sel.a.hx p.ideal.sel.a.eq
  have hG := (Lean20A.ideal_root_tight p.ideal).2.2.2.1
  refine ⟨⟨by linarith [hX.1], by linarith [hG.1]⟩, ?_⟩
  rw [DT.Radial21.Window, w_eq, ctr_eq (by decide), abs_le]; norm_num

private lemma gMid_mem_times (p : Plan) : (-0.31145 : ℝ) ∈ Icc (-p.X) p.G ∧ DT.Radial21.Window 14 (-0.31145) := by
  have hX := dottie_X_bounds p.ideal.sel.a.hx p.ideal.sel.a.eq
  have hG := (Lean20A.ideal_root_tight p.ideal).2.2.2.1
  refine ⟨⟨by linarith [hX.1], by linarith [hG.1]⟩, ?_⟩
  rw [DT.Radial21.Window, w_eq, ctr_eq (by decide), abs_le]; norm_num

private lemma dotO_at_gCut_neg (p : Plan) :
    ⟪unitVec p.low, p.s.rail (-1) (-0.42549) - p.face.atAngle p.low⟫ < 0 := by
  obtain ⟨hmem, hw⟩ := gCut_mem_times p
  obtain ⟨hO0, hO1⟩ := O_raw_mem p
  have hq := lowerIv_mem (by decide : 10 < 16) (Road.times_main p hmem) hw
    (mem_of_scaled (z := gCutZ) (by norm_num [gCutZ, SR, S]))
  have hc := checkConstants_ok
  simp only [checkConstants, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hchk : (dotOIv lowIv qCutIv).hi < 0 := hc.1.1.1.1.1.1.1.1.1.1.1.2
  have hl := low_ok p
  have hR := R_mem p
  have hdm : (dotOIv lowIv qCutIv).mem
      (cos p.low * (p.s.rail (-1) (-0.42549) 0 - p.O 0) +
       sin p.low * (p.s.rail (-1) (-0.42549) 1 - p.O 1) - p.R) :=
    Iv.mem_sub (Iv.mem_add (Iv.mem_mul (Iv.mem_cosMac hl) (Iv.mem_sub hq.1 hO0))
      (Iv.mem_mul (sine_ok hl) (Iv.mem_sub hq.2.1 hO1))) hR
  have hsub : p.s.rail (-1) (-0.42549) - p.face.atAngle p.low =
      (p.s.rail (-1) (-0.42549) - p.O) - p.R • unitVec p.low := by
    change p.s.rail (-1) (-0.42549) - (p.O + p.R • unitVec p.low) = _; abel
  rw [hsub, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_unitVec]
  have hlt : cos p.low * (p.s.rail (-1) (-0.42549) 0 - p.O 0) +
      sin p.low * (p.s.rail (-1) (-0.42549) 1 - p.O 1) - p.R < 0 :=
    lt_of_le_of_lt hdm.2 (div_neg_of_neg_of_pos (by exact_mod_cast hchk) SR_pos)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    unitVec_zero, unitVec_one, PiLp.sub_apply, star_trivial]
  linarith

private lemma dotO_at_gMid_le (p : Plan) :
    ⟪unitVec (p.low + 0.07), p.s.rail (-1) (-0.31145) - p.face.atAngle (p.low + 0.07)⟫ ≤ -0.0005 ∧
    p.v p.G - p.v (-0.31145) ≤ 0.043 := by
  obtain ⟨hmem, hw⟩ := gMid_mem_times p
  obtain ⟨hO0, hO1⟩ := O_raw_mem p
  have hq := lowerIv_mem (by decide : 14 < 16) (Road.times_main p hmem) hw
    (mem_of_scaled (z := gMidZ) (by norm_num [gMidZ, SR, S]))
  have hc := checkConstants_ok
  simp only [checkConstants, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hchk : (dotOIv thMidIv qMidIv).hi ≤ -50000000000000000 := hc.1.1.1.1.1.1.1.1.1.1.2
  have hvchk : vGIv.hi - qMidIv.2.2.lo ≤ 4300000000000000000 := hc.1.1.1.1.1.1.1.1.1.2
  have ht : thMidIv.mem (p.low + 0.07) :=
    Iv.mem_add (low_ok p) (mem_of_scaled (z := 7000000000000000000) (by norm_num [SR, S]))
  have hR := R_mem p
  have hdm : (dotOIv thMidIv qMidIv).mem
      (cos (p.low + 0.07) * (p.s.rail (-1) (-0.31145) 0 - p.O 0) +
       sin (p.low + 0.07) * (p.s.rail (-1) (-0.31145) 1 - p.O 1) - p.R) :=
    Iv.mem_sub (Iv.mem_add (Iv.mem_mul (Iv.mem_cosMac ht) (Iv.mem_sub hq.1 hO0))
      (Iv.mem_mul (sine_ok ht) (Iv.mem_sub hq.2.1 hO1))) hR
  have hsub : p.s.rail (-1) (-0.31145) - p.face.atAngle (p.low + 0.07) =
      (p.s.rail (-1) (-0.31145) - p.O) - p.R • unitVec (p.low + 0.07) := by
    change p.s.rail (-1) (-0.31145) - (p.O + p.R • unitVec (p.low + 0.07)) = _; abel
  constructor
  · rw [hsub, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_unitVec]
    have hle := iv_hi_le hdm hchk
    norm_num [SR, S] at hle
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      unitVec_zero, unitVec_one, PiLp.sub_apply, star_trivial]
    linarith
  · have hvG := vG_mem p
    have hv := iv_hi_le (Iv.mem_sub hvG hq.2.2) hvchk
    norm_num [SR, S] at hv
    linarith

private lemma sin_mac_checks :
    Real.sin 0.58 ≤ 0.56 ∧
    Real.sin 0.616 ≤ 0.5785 ∧
    (0.5786 : ℝ) ≤ Real.sin 0.618 ∧
    Real.sin 0.59 ≤ 0.56 ∧
    (0.6528 : ℝ) ≤ Real.sin 0.72 ∧
    Real.sin 0.20 ≤ 0.20 ∧
    (0.98 : ℝ) ≤ Real.cos 0.20 := by
  have hc := checkConstants_ok
  simp only [checkConstants, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hs58⟩, hs616⟩, hs618⟩, hs59⟩, hs72⟩, hs20⟩, hc20⟩, _⟩, _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact sin_le_of_mac (by norm_num) 58000000000000000000 56000000000000000000
      (by norm_num [SR, S]) (by norm_num [SR, S]) hs58
  · exact sin_le_of_mac (by norm_num) 61600000000000000000 57850000000000000000
      (by norm_num [SR, S]) (by norm_num [SR, S]) hs616
  · exact le_sin_of_mac (by norm_num) 61800000000000000000 57860000000000000000
      (by norm_num [SR, S]) (by norm_num [SR, S]) hs618
  · exact sin_le_of_mac (by norm_num) 59000000000000000000 56000000000000000000
      (by norm_num [SR, S]) (by norm_num [SR, S]) hs59
  · exact le_sin_of_mac (by norm_num) 72000000000000000000 65280000000000000000
      (by norm_num [SR, S]) (by norm_num [SR, S]) hs72
  · exact sin_le_of_mac (by norm_num) 20000000000000000000 20000000000000000000
      (by norm_num [SR, S]) (by norm_num [SR, S]) hs20
  · have hm : (Iv.ofIntScaled 20000000000000000000).cosMac.mem (Real.cos 0.20) :=
      Iv.mem_cosMac (mem_of_scaled (by norm_num [SR, S]))
    have := iv_le_lo hm hc20; norm_num [SR, S] at this; linarith

/-- 左段 `g ∈ [-p.X, -0.42549], θ ∈ (p.low, p.high)` 严格法向负。 -/
private lemma dot_neg_left (p : Plan) {g θ : ℝ}
    (hg : g ∈ Icc (-p.X) (-0.42549)) (hθ : θ ∈ Ioo p.low p.high) :
    ⟪unitVec θ, p.s.rail (-1) g - p.face.atAngle θ⟫ < 0 := by
  have hgCut := (gCut_mem_times p).1
  have hgI : g ∈ Icc (-p.X) p.G := ⟨hg.1, hg.2.trans hgCut.2⟩
  have h1 := dot_turn_antitone_theta p hgI ⟨le_rfl, p.corners.1.le⟩ (Ioo_subset_Icc_self hθ) hθ.1.le
  obtain ⟨hl_lo, hl_hi, _, _, _, _, _, _, _, _⟩ := const_facts p
  have hs58 := sin_mac_checks.1
  let f : ℝ → ℝ := fun t => ⟪unitVec p.low, p.s.rail (-1) t - p.face.atAngle p.low⟫
  have hmono : MonotoneOn f (Icc (-p.X) (-0.42549)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro t ht
      have hd := (hasDerivAt_dot_lower p (unitVec p.low) (Road.times_main p ⟨ht.1, ht.2.trans hgCut.2⟩)).sub_const
        ⟪unitVec p.low, p.face.atAngle p.low⟫
      have heq : f = fun u => ⟪unitVec p.low, p.s.rail (-1) u⟫ - ⟪unitVec p.low, p.face.atAngle p.low⟫ := by
        funext u; simp [f, inner_sub_right]
      rw [heq]; exact hd.continuousAt.continuousWithinAt
    · intro t ht
      have htI : t ∈ Icc (-p.X) (-0.42549) := interior_subset ht
      have hd := (hasDerivAt_dot_lower p (unitVec p.low) (Road.times_main p ⟨htI.1, htI.2.trans hgCut.2⟩)).sub_const
        ⟪unitVec p.low, p.face.atAngle p.low⟫
      have heq : f = fun u => ⟪unitVec p.low, p.s.rail (-1) u⟫ - ⟪unitVec p.low, p.face.atAngle p.low⟫ := by
        funext u; simp [f, inner_sub_right]
      rw [heq]; exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      have htI : t ∈ Icc (-p.X) (-0.42549) := interior_subset ht
      have htG : t ∈ Icc (-p.X) p.G := ⟨htI.1, htI.2.trans hgCut.2⟩
      have htT : t ∈ times p.X := Road.times_main p htG
      have hd := (hasDerivAt_dot_lower p (unitVec p.low) htT).sub_const
        ⟪unitVec p.low, p.face.atAngle p.low⟫
      have heq : f = fun u => ⟪unitVec p.low, p.s.rail (-1) u⟫ - ⟪unitVec p.low, p.face.atAngle p.low⟫ := by
        funext u; simp [f, inner_sub_right]
      rw [heq, hd.deriv, inner_unit_railTangent_bot]
      have hspd : 0 ≤ p.s.speed (-1) t :=
        (p.s.speed_pos (by norm_num) (Ioo_subset_Icc_self (valid htT))).le
      have hx56 := (win_facts p htG).1
      have harc_ge : (0.58 : ℝ) ≤ Real.arcsin (p.s.x t) :=
        le_arcsin_of_sin_le ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
          (by linarith [p.s.hx_hi t (Ioo_subset_Icc_self (valid htT))]) (hs58.trans hx56)
      have hX := dottie_X_bounds p.ideal.sel.a.hx p.ideal.sel.a.eq
      have harc_le : Real.arcsin (p.s.x t) ≤ π / 2 := Real.arcsin_le_pi_div_two _
      have hsin_np : Real.sin (t - Real.arcsin (p.s.x t) - p.low) ≤ 0 := by
        have hpos : 0 ≤ -(t - Real.arcsin (p.s.x t) - p.low) := by linarith [htI.2, hl_lo]
        have hle_pi : -(t - Real.arcsin (p.s.x t) - p.low) ≤ π := by
          linarith [htI.1, hX.2, harc_le, hl_hi, Real.pi_gt_three]
        have := Real.sin_nonneg_of_nonneg_of_le_pi hpos hle_pi
        rw [Real.sin_neg] at this; linarith
      nlinarith
  have h2 : f g ≤ f (-0.42549) := hmono hg ⟨hgCut.1, le_rfl⟩ hg.2
  exact lt_of_le_of_lt (h1.trans h2) (dotO_at_gCut_neg p)

/-- 中右段 `g ∈ [-0.42549, p.G], θ ∈ [p.low + 0.07, p.high)` 严格法向负。 -/
private lemma dot_neg_ge_delta0 (p : Plan) {g θ : ℝ}
    (hg : g ∈ Icc (-0.42549) p.G) (hθ : θ ∈ Ioo p.low p.high) (hd : p.low + 0.07 ≤ θ) :
    ⟪unitVec θ, p.s.rail (-1) g - p.face.atAngle θ⟫ < 0 := by
  have hgCut := (gCut_mem_times p).1
  have hgMid := (gMid_mem_times p).1
  have hgI : g ∈ Icc (-p.X) p.G := ⟨hgCut.1.trans hg.1, hg.2⟩
  have hmid_in : p.low + 0.07 ∈ Icc p.low p.high := ⟨by linarith, hd.trans hθ.2.le⟩
  have h1 := dot_turn_antitone_theta p hgI hmid_in (Ioo_subset_Icc_self hθ) hd
  obtain ⟨hl_lo, hl_hi, _, _, _, _, _, _, _, _⟩ := const_facts p
  obtain ⟨_, hs616, hs618, hs59, _, _, _⟩ := sin_mac_checks
  obtain ⟨hf_mid, hv_diff⟩ := dotO_at_gMid_le p
  let f : ℝ → ℝ := fun t => ⟪unitVec (p.low + 0.07), p.s.rail (-1) t - p.face.atAngle (p.low + 0.07)⟫
  rcases le_total g (-0.31145) with hle | hge
  · -- 中段 [-0.42549, -0.31145]：f 单调递增
    have hmono : MonotoneOn f (Icc (-0.42549) (-0.31145)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · intro t ht
        have hd' := (hasDerivAt_dot_lower p (unitVec (p.low + 0.07))
          (Road.times_main p ⟨hgCut.1.trans ht.1, ht.2.trans hgMid.2⟩)).sub_const
          ⟪unitVec (p.low + 0.07), p.face.atAngle (p.low + 0.07)⟫
        have heq : f = fun u => ⟪unitVec (p.low + 0.07), p.s.rail (-1) u⟫ -
            ⟪unitVec (p.low + 0.07), p.face.atAngle (p.low + 0.07)⟫ := by
          funext u; simp [f, inner_sub_right]
        rw [heq]; exact hd'.continuousAt.continuousWithinAt
      · intro t ht
        have htI : t ∈ Icc (-0.42549) (-0.31145) := interior_subset ht
        have hd' := (hasDerivAt_dot_lower p (unitVec (p.low + 0.07))
          (Road.times_main p ⟨hgCut.1.trans htI.1, htI.2.trans hgMid.2⟩)).sub_const
          ⟪unitVec (p.low + 0.07), p.face.atAngle (p.low + 0.07)⟫
        have heq : f = fun u => ⟪unitVec (p.low + 0.07), p.s.rail (-1) u⟫ -
            ⟪unitVec (p.low + 0.07), p.face.atAngle (p.low + 0.07)⟫ := by
          funext u; simp [f, inner_sub_right]
        rw [heq]; exact hd'.differentiableAt.differentiableWithinAt
      · intro t ht
        have htI : t ∈ Icc (-0.42549) (-0.31145) := interior_subset ht
        have htG : t ∈ Icc (-p.X) p.G := ⟨hgCut.1.trans htI.1, htI.2.trans hgMid.2⟩
        have htT : t ∈ times p.X := Road.times_main p htG
        have hd' := (hasDerivAt_dot_lower p (unitVec (p.low + 0.07)) htT).sub_const
          ⟪unitVec (p.low + 0.07), p.face.atAngle (p.low + 0.07)⟫
        have heq : f = fun u => ⟪unitVec (p.low + 0.07), p.s.rail (-1) u⟫ -
            ⟪unitVec (p.low + 0.07), p.face.atAngle (p.low + 0.07)⟫ := by
          funext u; simp [f, inner_sub_right]
        rw [heq, hd'.deriv, inner_unit_railTangent_bot]
        have hspd : 0 ≤ p.s.speed (-1) t :=
          (p.s.speed_pos (by norm_num) (Ioo_subset_Icc_self (valid htT))).le
        have hx57 := (win_facts p htG).2.2.2.2.1 htI.1 htI.2
        have harc_ge : (0.616 : ℝ) ≤ Real.arcsin (p.s.x t) :=
          le_arcsin_of_sin_le ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
            (by linarith [p.s.hx_hi t (Ioo_subset_Icc_self (valid htT))]) (hs616.trans hx57)
        have harc_le : Real.arcsin (p.s.x t) ≤ π / 2 := Real.arcsin_le_pi_div_two _
        have hsin_np : Real.sin (t - Real.arcsin (p.s.x t) - (p.low + 0.07)) ≤ 0 := by
          have hpos : 0 ≤ -(t - Real.arcsin (p.s.x t) - (p.low + 0.07)) := by
            linarith [htI.2, hl_lo]
          have hle_pi : -(t - Real.arcsin (p.s.x t) - (p.low + 0.07)) ≤ π := by
            linarith [htI.1, harc_le, hl_hi, Real.pi_gt_three]
          have := Real.sin_nonneg_of_nonneg_of_le_pi hpos hle_pi
          rw [Real.sin_neg] at this; linarith
        nlinarith
    have h2 : f g ≤ f (-0.31145) := hmono ⟨hg.1, hle⟩ ⟨by norm_num, le_rfl⟩ hle
    exact lt_of_le_of_lt (h1.trans h2) (lt_of_le_of_lt hf_mid (by norm_num))
  · -- 右段 [-0.31145, p.G]：f - 0.004 * p.v 单调递减
    let φ : ℝ → ℝ := fun t => f t - 0.004 * p.v t
    have hφ_hd : ∀ t ∈ Icc (-0.31145) p.G,
        HasDerivAt φ (p.s.speed (-1) t * ⟪unitVec (p.low + 0.07), railTangent (-1) t (p.s.x t)⟫ -
          0.004 * p.s.speed (-1) t) t := by
      intro t ht
      have htT : t ∈ times p.X := Road.times_main p ⟨hgMid.1.trans ht.1, ht.2⟩
      have hd1 := (hasDerivAt_dot_lower p (unitVec (p.low + 0.07)) htT).sub_const
        ⟪unitVec (p.low + 0.07), p.face.atAngle (p.low + 0.07)⟫
      have hd2 := (lower_hasDerivAt_v p (valid htT)).const_mul (0.004 : ℝ)
      have heq : φ = (fun u => ⟪unitVec (p.low + 0.07), p.s.rail (-1) u⟫ -
          ⟪unitVec (p.low + 0.07), p.face.atAngle (p.low + 0.07)⟫) - (fun u => 0.004 * p.v u) := by
        funext u; simp [φ, f, inner_sub_right]
      rw [heq]; exact hd1.sub hd2
    have hanti : AntitoneOn φ (Icc (-0.31145) p.G) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun t ht => (hφ_hd t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hφ_hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      · intro t ht
        have htI : t ∈ Icc (-0.31145) p.G := interior_subset ht
        have htG : t ∈ Icc (-p.X) p.G := ⟨hgMid.1.trans htI.1, htI.2⟩
        have htT : t ∈ times p.X := Road.times_main p htG
        rw [(hφ_hd t htI).deriv, inner_unit_railTangent_bot]
        have hspd : 0 ≤ p.s.speed (-1) t :=
          (p.s.speed_pos (by norm_num) (Ioo_subset_Icc_self (valid htT))).le
        have hx_hi := (win_facts p htG).2.2.2.2.2 htI.1
        have harc_le : Real.arcsin (p.s.x t) ≤ 0.618 :=
          arcsin_le_of_le_sin ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
            (by linarith [p.s.hx_lo t (Ioo_subset_Icc_self (valid htT))]) (hx_hi.trans hs618)
        set u := t - Real.arcsin (p.s.x t) - (p.low + 0.07)
        have hu_lo : (-0.004 : ℝ) ≤ u := by
          change (-0.004 : ℝ) ≤ t - Real.arcsin (p.s.x t) - (p.low + 0.07)
          linarith only [htI.1, harc_le, hl_hi]
        have hsin_ge : (-0.004 : ℝ) ≤ Real.sin u := by
          rcases le_total 0 u with hu0 | hu0
          · have hG := (Lean20A.ideal_root_tight p.ideal).2.2.2.1
            have harc_nn : 0 ≤ Real.arcsin (p.s.x t) :=
              Real.arcsin_nonneg.mpr (p.s.x_pos (Ioo_subset_Icc_self (valid htT))).le
            have hu_le : u ≤ π := by
              change t - Real.arcsin (p.s.x t) - (p.low + 0.07) ≤ π
              have hG2 : p.G ≤ -0.28 := by norm_num at hG; linarith only [hG.2]
              linarith only [htI.2, hG2, harc_nn, hl_lo, Real.pi_gt_three]
            linarith only [Real.sin_nonneg_of_nonneg_of_le_pi hu0 hu_le]
          · have := Real.sin_le (by linarith only [hu0] : 0 ≤ -u)
            rw [Real.sin_neg] at this; linarith only [this, hu_lo]
        nlinarith only [hspd, hsin_ge]
    have h2 : φ g ≤ φ (-0.31145) := hanti ⟨le_rfl, hgMid.2⟩ ⟨hge, hg.2⟩ hge
    have hv_mono : p.v g ≤ p.v p.G := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc (-0.31145) p.G)
        (fun t ht => (lower_hasDerivAt_v p (valid (Road.times_main p ⟨hgMid.1.trans ht.1, ht.2⟩))).continuousAt.continuousWithinAt)
        (fun t ht => (lower_hasDerivAt_v p (valid (Road.times_main p ⟨hgMid.1.trans (interior_subset ht).1, (interior_subset ht).2⟩))).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have htT := Road.times_main p ⟨hgMid.1.trans (interior_subset ht).1, (interior_subset ht).2⟩
          rw [(lower_hasDerivAt_v p (valid htT)).deriv]
          exact (p.s.speed_pos (by norm_num) (Ioo_subset_Icc_self (valid htT))).le)
        ⟨hge, hg.2⟩ ⟨hgMid.2, le_rfl⟩ hg.2
    dsimp only [φ] at h2
    have hfin : f g ≤ -0.0005 + 0.004 * 0.043 := by
      have hm1 : 0.004 * (p.v g - p.v (-0.31145)) ≤ 0.004 * 0.043 := by
        linarith only [hv_mono, hv_diff]
      have hf' : f (-0.31145) ≤ -0.0005 := hf_mid
      linarith only [h2, hf', hm1]
    exact lt_of_le_of_lt (h1.trans hfin) (by norm_num)

/-! ## 第五部分：解析角落（`g ∈ [-0.42549, p.G), θ ∈ (p.low, p.low + 0.07]`，涵盖任意小尺度与 `s = 0`） -/

/-- 对任意 `0 < a ≤ w`，存在 `l : ℕ` 使 `a ≤ w * (1.18 ^ l)⁻¹ ≤ 1.18 * a`。 -/
private lemma exists_guard_step {a w : ℝ} (ha : 0 < a) (haw : a ≤ w) :
    ∃ l : ℕ, a ≤ w * ((1.18 : ℝ) ^ l)⁻¹ ∧ w * ((1.18 : ℝ) ^ l)⁻¹ ≤ 1.18 * a := by
  have hratio : (1 : ℝ) < 1.18 := by norm_num
  have hpos : 0 < w / a := div_pos (ha.trans_le haw) ha
  have hex : ∃ n : ℕ, w / a < (1.18 : ℝ) ^ n := pow_unbounded_of_one_lt (w / a) hratio
  let n := Nat.find hex
  have hn_lt : w / a < (1.18 : ℝ) ^ n := Nat.find_spec hex
  have hn_pos : 0 < n := by
    by_contra h0
    have heq : n = 0 := by omega
    rw [heq, pow_zero] at hn_lt
    have : 1 ≤ w / a := (one_le_div ha).mpr haw
    linarith
  refine ⟨n - 1, ?_, ?_⟩
  · have hmin : ¬ (w / a < (1.18 : ℝ) ^ (n - 1)) := Nat.find_min hex (by omega)
    push Not at hmin
    have hpow_pos : (0 : ℝ) < (1.18 : ℝ) ^ (n - 1) := by positivity
    rw [le_mul_inv_iff₀ hpow_pos]
    have h := (le_div_iff₀ ha).mp hmin
    linarith only [h]
  · have hpow_pos : (0 : ℝ) < (1.18 : ℝ) ^ (n - 1) := by positivity
    have hpow_eq : (1.18 : ℝ) ^ n = 1.18 * (1.18 : ℝ) ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    rw [hpow_eq] at hn_lt
    have := (div_lt_iff₀ ha).mp hn_lt
    rw [mul_inv_le_iff₀ hpow_pos]
    linarith

set_option maxHeartbeats 800000 in
/-- 解析角落：对任意 `g ∈ [-0.42549, p.G)`、`θ ∈ (p.low, p.low + 0.07]`，无任何支撑（含 `s = 0`）。 -/
private lemma turn_corner_stop (p : Plan) {g θ s : ℝ} {v : P}
    (hg : g ∈ Ico (-0.42549) p.G) (hθ : θ ∈ Ioo p.low p.high) (hδ_hi : θ - p.low ≤ 0.07)
    (hsupp : Support p.built.K (p.face.atAngle θ) (p.s.rail (-1) g) s v) : False := by
  have hgCut := (gCut_mem_times p).1
  have hgG : g ∈ Icc (-p.X) p.G := ⟨hgCut.1.trans hg.1, hg.2.le⟩
  obtain ⟨hl_lo, hl_hi, _, _, _, _, _, _, hR_lo, hR_hi⟩ := const_facts p
  obtain ⟨hs58, _, _, hs59, hs72, hs20, hc20⟩ := sin_mac_checks
  set δ := θ - p.low
  have hδ_pos : 0 < δ := sub_pos.mpr hθ.1
  -- 1. 下轨切角界 |g - arcsin(x(g)) - p.low| ≤ 0.20 在 [-0.42549, p.G] 上成立
  have hpsi : ∀ t ∈ Icc (-0.42549) p.G,
      |t - Real.arcsin (p.s.x t) - p.low| ≤ 0.20 := by
    intro t ht
    have htG : t ∈ Icc (-p.X) p.G := ⟨hgCut.1.trans ht.1, ht.2⟩
    have htT : t ∈ times p.X := Road.times_main p htG
    have hx_lo := (win_facts p htG).1
    have hx_hi := (win_facts p htG).2.2.2.1 ht.1
    have harc_ge : (0.59 : ℝ) ≤ Real.arcsin (p.s.x t) :=
      le_arcsin_of_sin_le ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
        (by linarith [p.s.hx_hi t (Ioo_subset_Icc_self (valid htT))]) (hs59.trans hx_lo)
    have harc_le : Real.arcsin (p.s.x t) ≤ 0.72 :=
      arcsin_le_of_le_sin ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
        (by linarith [p.s.hx_lo t (Ioo_subset_Icc_self (valid htT))]) (hx_hi.trans hs72)
    have hG := (Lean20A.ideal_root_tight p.ideal).2.2.2.1
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2, hG.2, hl_lo, hl_hi]
  have hsin_abs_le : ∀ t ∈ Icc (-0.42549) p.G,
      |Real.sin (t - Real.arcsin (p.s.x t) - p.low)| ≤ 0.25 * Real.cos (t - Real.arcsin (p.s.x t) - p.low) ∧
      0 ≤ Real.cos (t - Real.arcsin (p.s.x t) - p.low) := by
    intro t ht
    have hab := abs_le.mp (hpsi t ht)
    have hcos : 0.98 ≤ Real.cos (t - Real.arcsin (p.s.x t) - p.low) := by
      have h1 : Real.cos 0.20 ≤ Real.cos |t - Real.arcsin (p.s.x t) - p.low| :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨abs_nonneg _, by linarith [hpsi t ht, Real.pi_gt_three]⟩
          ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ (hpsi t ht)
      rw [Real.cos_abs] at h1
      exact hc20.trans h1
    have hsin : |Real.sin (t - Real.arcsin (p.s.x t) - p.low)| ≤ 0.20 := by
      have hab_sin : |Real.sin (t - Real.arcsin (p.s.x t) - p.low)| =
          Real.sin |t - Real.arcsin (p.s.x t) - p.low| := by
        rcases le_total 0 (t - Real.arcsin (p.s.x t) - p.low) with hu | hu
        · rw [abs_of_nonneg hu, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu
            (by linarith [hab.2, Real.pi_gt_three]))]
        · rw [abs_of_nonpos hu, Real.sin_neg, abs_of_nonpos
            (by have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -(t - Real.arcsin (p.s.x t) - p.low))
                  (by linarith [hab.1, Real.pi_gt_three]); rw [Real.sin_neg] at this; linarith)]
      rw [hab_sin]
      have h1 : Real.sin |t - Real.arcsin (p.s.x t) - p.low| ≤ Real.sin 0.20 :=
        Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [abs_nonneg (t - Real.arcsin (p.s.x t) - p.low), Real.pi_gt_three],
           by linarith [hpsi t ht, Real.pi_gt_three]⟩
          ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ (hpsi t ht)
      exact h1.trans hs20
    exact ⟨by linarith, by linarith⟩
  -- 2. 单调性给出 0 ≤ u := ⟪-rot90(n_low), d⟫ 及 |⟪n_low, d⟫| ≤ 0.25 * u
  let d : P := p.s.rail (-1) g - p.bot
  let nl : P := unitVec p.low
  let tl : P := rot90 (unitVec p.low)
  have hmono_lin : ∀ e : P,
      (∀ t ∈ Icc (-0.42549) p.G, 0 ≤ ⟪e, railTangent (-1) t (p.s.x t)⟫) →
      ⟪e, p.s.rail (-1) g⟫ ≤ ⟪e, p.bot⟫ := by
    intro e he
    apply monotoneOn_of_deriv_nonneg (convex_Icc (-0.42549) p.G)
      (fun t ht => (hasDerivAt_dot_lower p e (Road.times_main p ⟨hgCut.1.trans ht.1, ht.2⟩)).continuousAt.continuousWithinAt)
      (fun t ht => (hasDerivAt_dot_lower p e (Road.times_main p ⟨hgCut.1.trans (interior_subset ht).1, (interior_subset ht).2⟩)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have htI := interior_subset ht
        have htT := Road.times_main p ⟨hgCut.1.trans htI.1, htI.2⟩
        rw [(hasDerivAt_dot_lower p e htT).deriv]
        exact mul_nonneg (p.s.speed_pos (by norm_num) (Ioo_subset_Icc_self (valid htT))).le (he t htI))
      ⟨hg.1, hg.2.le⟩ ⟨hgCut.2, le_rfl⟩ hg.2.le
  have htl_pos : 0 ≤ ⟪-tl, d⟫ := by
    have h := hmono_lin tl (fun t ht => by
      rw [inner_rot90_railTangent_bot]; exact (hsin_abs_le t ht).2)
    have : ⟪-tl, d⟫ = ⟪tl, p.bot⟫ - ⟪tl, p.s.rail (-1) g⟫ := by
      simp only [d, inner_neg_left, inner_sub_right]; ring
    linarith
  have hnl_upper : ⟪nl, d⟫ ≤ 0.25 * ⟪-tl, d⟫ := by
    have h := hmono_lin (nl + (0.25 : ℝ) • tl) (fun t ht => by
      rw [inner_add_left, real_inner_smul_left, inner_unit_railTangent_bot, inner_rot90_railTangent_bot]
      linarith [(abs_le.mp (hsin_abs_le t ht).1).2])
    simp only [inner_add_left, real_inner_smul_left] at h
    have hd_nl : ⟪nl, d⟫ = ⟪nl, p.s.rail (-1) g⟫ - ⟪nl, p.bot⟫ := by simp [d, inner_sub_right]
    have hd_tl : ⟪-tl, d⟫ = ⟪tl, p.bot⟫ - ⟪tl, p.s.rail (-1) g⟫ := by
      simp only [d, inner_neg_left, inner_sub_right]; ring
    linarith
  have hnl_lower : -0.25 * ⟪-tl, d⟫ ≤ ⟪nl, d⟫ := by
    have h := hmono_lin (-nl + (0.25 : ℝ) • tl) (fun t ht => by
      rw [inner_add_left, inner_neg_left, real_inner_smul_left, inner_unit_railTangent_bot, inner_rot90_railTangent_bot]
      linarith [(abs_le.mp (hsin_abs_le t ht).1).1])
    simp only [inner_add_left, inner_neg_left, real_inner_smul_left] at h
    have hd_nl : ⟪nl, d⟫ = ⟪nl, p.s.rail (-1) g⟫ - ⟪nl, p.bot⟫ := by simp [d, inner_sub_right]
    have hd_tl : ⟪-tl, d⟫ = ⟪tl, p.bot⟫ - ⟪tl, p.s.rail (-1) g⟫ := by
      simp only [d, inner_neg_left, inner_sub_right]; ring
    linarith
  set u := ⟪-tl, d⟫
  -- 3. 选取守卫点 w = rb[l] 使 0.8 * R * δ ≤ t ≤ 1.18 * 0.8 * R * δ
  have ha_pos : 0 < 0.8 * p.R * δ := by positivity
  have ha_le : 0.8 * p.R * δ ≤ 0.04 := by nlinarith [hR_hi, hδ_hi]
  obtain ⟨l, ht_lo, ht_hi⟩ := exists_guard_step ha_pos ha_le
  set t : ℝ := 0.04 * ((1.18 : ℝ) ^ l)⁻¹
  set w : P := (guard p.botSite (-0.938) 0.04 coeffB l).1
  have hwK : w ∈ p.built.K := rb_guard_mem_K p l
  set q : P := p.s.rail (-1) g
  set pt : P := p.face.atAngle θ
  set n : P := unitVec θ
  -- 4. 对见证点 w 证 0 < ⟪n, w - pt⟫ 及 0.35 * ‖w - pt‖² ≤ p.R * δ * ⟪n, w - pt⟫
  set Δ : ℝ := -0.938 - p.low
  have hΔ_lo : (0.058 : ℝ) ≤ Δ := by change (0.058 : ℝ) ≤ -0.938 - p.low; linarith only [hl_hi]
  have hΔ_hi : Δ ≤ 0.059 := by change -0.938 - p.low ≤ 0.059; linarith only [hl_lo]
  have hw_sub : w - pt = p.R • (nl - n) + t • unitVec (-0.938) := by
    have hb : p.bot = p.O + p.R • nl := p.low_eq.symm
    change (p.bot + t • unitVec (-0.938)) - (p.O + p.R • n) = _
    rw [hb]; module
  have hdot_unit : ∀ a b : ℝ, ⟪unitVec a, unitVec b⟫ = Real.cos (a - b) := by
    intro a b
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      unitVec_zero, unitVec_one, star_trivial]
    rw [Real.cos_sub]; ring
  have hw_inner : ⟪n, w - pt⟫ = -p.R * (1 - Real.cos δ) + t * Real.cos (Δ - δ) := by
    rw [hw_sub, inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_sub_right,
      hdot_unit θ p.low, hdot_unit θ θ, hdot_unit θ (-0.938), sub_self, Real.cos_zero]
    have h1 : Real.cos (θ - (-0.938)) = Real.cos (Δ - δ) := by
      rw [show θ - (-0.938) = -(Δ - δ) by dsimp [Δ, δ]; ring, Real.cos_neg]
    rw [h1]; ring
  have hw_norm_sq : ‖w - pt‖ ^ 2 =
      2 * p.R ^ 2 * (1 - Real.cos δ) + t ^ 2 +
      2 * p.R * t * (Real.cos Δ - Real.cos (Δ - δ)) := by
    rw [hw_sub, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos p.rpos, abs_of_pos (lt_of_lt_of_le ha_pos ht_lo), norm_unitVec, mul_one,
      mul_pow, norm_sub_sq_real, norm_unitVec, norm_unitVec, hdot_unit p.low θ,
      real_inner_smul_left, real_inner_smul_right, inner_sub_left,
      hdot_unit p.low (-0.938), hdot_unit θ (-0.938)]
    have h1 : Real.cos (p.low - θ) = Real.cos δ := by
      rw [show p.low - θ = -δ by dsimp [δ]; ring, Real.cos_neg]
    have h2 : Real.cos (p.low - (-0.938)) = Real.cos Δ := by
      rw [show p.low - (-0.938) = -Δ by dsimp [Δ]; ring, Real.cos_neg]
    have h3 : Real.cos (θ - (-0.938)) = Real.cos (Δ - δ) := by
      rw [show θ - (-0.938) = -(Δ - δ) by dsimp [Δ, δ]; ring, Real.cos_neg]
    rw [h1, h2, h3]; ring
  have hcos_delta_lb : 1 - δ ^ 2 / 2 ≤ Real.cos δ := Real.one_sub_sq_div_two_le_cos
  have h1m_cos_ub : 1 - Real.cos δ ≤ δ ^ 2 / 2 := by linarith
  have h1m_cos_lb : 0.99 * δ ^ 2 / 2 ≤ 1 - Real.cos δ := by
    have h : 1 - Real.cos δ = 2 * Real.sin (δ / 2) ^ 2 := by
      have := Real.cos_two_mul' (δ / 2)
      rw [show 2 * (δ / 2) = δ by ring] at this
      linarith [Real.sin_sq_add_cos_sq (δ / 2)]
    rw [h]
    have hs : δ / 2 - (δ / 2) ^ 3 / 6 ≤ Real.sin (δ / 2) :=
      (Real.sin_gt_sub_cube (by linarith : 0 < δ / 2)).le
    have hsin_lb : 0.995 * (δ / 2) ≤ Real.sin (δ / 2) := by
      have hsq : (δ / 2) ^ 2 ≤ 0.002 := by nlinarith only [hδ_pos, hδ_hi]
      have hcube : (δ / 2) ^ 3 ≤ 0.002 * (δ / 2) := by
        calc (δ / 2) ^ 3 = (δ / 2) ^ 2 * (δ / 2) := by ring
          _ ≤ 0.002 * (δ / 2) := mul_le_mul_of_nonneg_right hsq (by linarith)
      linarith only [hs, hcube, hδ_pos]
    have hsq_s : (0.995 * (δ / 2)) ^ 2 ≤ Real.sin (δ / 2) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hsin_lb 2
    nlinarith only [h, hsq_s]
  have hcos_Dd_lb : (0.99 : ℝ) ≤ Real.cos (Δ - δ) := by
    have h := Real.one_sub_sq_div_two_le_cos (x := Δ - δ)
    have hsq : (Δ - δ) ^ 2 ≤ (0.06 : ℝ) ^ 2 := by nlinarith only [hΔ_lo, hΔ_hi, hδ_pos, hδ_hi]
    linarith only [h, hsq]
  have hcos_diff_ub : Real.cos Δ - Real.cos (Δ - δ) ≤ 0.06 * δ := by
    have heq : Real.cos Δ - Real.cos (Δ - δ) =
        -2 * Real.sin (Δ - δ / 2) * Real.sin (δ / 2) := by
      have h := Real.cos_sub_cos Δ (Δ - δ)
      rw [h]
      rw [show (Δ + (Δ - δ)) / 2 = Δ - δ / 2 by ring,
          show (Δ - (Δ - δ)) / 2 = δ / 2 by ring]
    rw [heq]
    have hsin_b_nn : 0 ≤ Real.sin (δ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
    have hsin_b_le : Real.sin (δ / 2) ≤ δ / 2 := Real.sin_le (by linarith)
    have hsin_a_ge : -0.06 ≤ Real.sin (Δ - δ / 2) := by
      have h := Real.abs_sin_le_abs (x := Δ - δ / 2)
      have ha : |Δ - δ / 2| ≤ 0.06 := abs_le.mpr ⟨by linarith only [hΔ_lo, hδ_hi], by linarith only [hΔ_hi, hδ_pos]⟩
      linarith only [(abs_le.mp (h.trans ha)).1]
    have hm1 : -0.06 * Real.sin (δ / 2) ≤ Real.sin (Δ - δ / 2) * Real.sin (δ / 2) :=
      mul_le_mul_of_nonneg_right hsin_a_ge hsin_b_nn
    linarith only [hm1, hsin_b_le]
  have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht_lo
  have hRδ_pos : 0 < p.R * δ := mul_pos p.rpos hδ_pos
  have hin_lb : 0.75 * p.R * δ ≤ -p.R * (1 - Real.cos δ) + t * Real.cos (Δ - δ) := by
    have h0 : 0.792 * (p.R * δ) ≤ 0.99 * t := by linarith only [ht_lo]
    have h1 : 0.99 * t ≤ t * Real.cos (Δ - δ) := by
      nlinarith only [mul_le_mul_of_nonneg_left hcos_Dd_lb ht_pos.le]
    have h2 : p.R * (1 - Real.cos δ) ≤ p.R * (δ ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left h1m_cos_ub p.rpos.le
    have h3 : p.R * (δ ^ 2 / 2) ≤ 0.035 * (p.R * δ) := by
      nlinarith only [mul_le_mul_of_nonneg_left hδ_hi hRδ_pos.le]
    linarith only [h0, h1, h2, h3, hRδ_pos]
  have hw_pos : 0 < ⟪n, w - pt⟫ := by
    rw [hw_inner]; linarith only [hin_lb, hRδ_pos]
  have hw_ratio : 0.35 * ‖w - pt‖ ^ 2 ≤ p.R * δ * ⟪n, w - pt⟫ := by
    rw [hw_inner]
    have ht_ub : t ≤ 0.944 * p.R * δ := by linarith only [ht_hi]
    have hnorm_ub : ‖w - pt‖ ^ 2 ≤ 2.01 * (p.R * δ) ^ 2 := by
      rw [hw_norm_sq]
      have h1 : 2 * p.R ^ 2 * (1 - Real.cos δ) ≤ (p.R * δ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left h1m_cos_ub (show 0 ≤ 2 * p.R ^ 2 by positivity)
        linarith only [this]
      have h2 : t ^ 2 ≤ (0.944 * (p.R * δ)) ^ 2 :=
        pow_le_pow_left₀ ht_pos.le (by linarith only [ht_ub]) 2
      have h3 : 2 * p.R * t * (Real.cos Δ - Real.cos (Δ - δ)) ≤ 2 * p.R * t * (0.06 * δ) :=
        mul_le_mul_of_nonneg_left hcos_diff_ub (by positivity)
      have h4 : 2 * p.R * t * (0.06 * δ) ≤ 0.12 * (0.944 * (p.R * δ) ^ 2) := by
        have := mul_le_mul_of_nonneg_left (show t ≤ 0.944 * (p.R * δ) by linarith only [ht_ub])
          (show 0 ≤ 0.12 * (p.R * δ) by positivity)
        linarith only [this]
      nlinarith only [h1, h2, h3, h4, sq_nonneg (p.R * δ)]
    have hlhs : 0.35 * ‖w - pt‖ ^ 2 ≤ 0.35 * 2.01 * (p.R * δ) ^ 2 := by linarith only [hnorm_ub]
    have hrhs : 0.75 * (p.R * δ) ^ 2 ≤ p.R * δ * (-p.R * (1 - Real.cos δ) + t * Real.cos (Δ - δ)) := by
      have := mul_le_mul_of_nonneg_left hin_lb hRδ_pos.le
      linarith only [this]
    nlinarith only [hlhs, hrhs, sq_nonneg (p.R * δ)]
  -- 5. 对下轨点 q 证 δ * ⟪n, q - pt⟫ < (0.35 / p.R) * ‖q - pt‖²
  have hn_decomp : n = Real.cos δ • nl + Real.sin δ • tl := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, n, nl, tl, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        unitVec_zero, rot90_0, unitVec_one]
      rw [show θ = p.low + δ by dsimp [δ]; ring, Real.cos_add]; ring
    · simp only [Fin.mk_one, n, nl, tl, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        unitVec_zero, rot90_1, unitVec_one]
      rw [show θ = p.low + δ by dsimp [δ]; ring, Real.sin_add]; ring
  have hq_sub : q - pt = p.R • (nl - n) + d := by
    have hb : p.bot = p.O + p.R • nl := p.low_eq.symm
    change q - (p.O + p.R • n) = p.R • (nl - n) + (q - p.bot)
    rw [hb]; module
  have hsin_d_nn : 0 ≤ Real.sin δ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hδ_pos.le (by linarith [Real.pi_gt_three])
  have hcos_d_nn : 0 ≤ Real.cos δ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hsin_d_ge : 0.9 * δ ≤ Real.sin δ := by
    have hs' := Real.sin_gt_sub_cube hδ_pos
    have hsq : δ ^ 2 ≤ 0.005 := by nlinarith only [hδ_pos, hδ_hi]
    have hcube : δ ^ 3 ≤ 0.005 * δ := by
      calc δ ^ 3 = δ ^ 2 * δ := by ring
        _ ≤ 0.005 * δ := mul_le_mul_of_nonneg_right hsq hδ_pos.le
    linarith only [hs', hcube, hδ_pos]
  have hq_inner_ub : ⟪n, q - pt⟫ ≤ 0.25 * u := by
    rw [hq_sub, inner_add_right, real_inner_smul_right, inner_sub_right,
      hdot_unit θ p.low, hdot_unit θ θ, sub_self, Real.cos_zero]
    have h1 : Real.cos (θ - p.low) ≤ 1 := Real.cos_le_one _
    have hd_in : ⟪n, d⟫ = Real.cos δ * ⟪nl, d⟫ - Real.sin δ * u := by
      rw [hn_decomp, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have : ⟪tl, d⟫ = -u := by simp [u, inner_neg_left]
      rw [this]; ring
    rw [hd_in]
    have hcos_le : Real.cos δ ≤ 1 := Real.cos_le_one _
    have hterm1 : p.R * (Real.cos (θ - p.low) - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos p.rpos.le (by linarith only [h1])
    have hterm2 : Real.cos δ * ⟪nl, d⟫ ≤ 0.25 * u := by
      have hm := mul_le_mul_of_nonneg_left hnl_upper hcos_d_nn
      have hm2 := mul_le_mul_of_nonneg_right hcos_le (show 0 ≤ 0.25 * u by linarith only [htl_pos])
      linarith only [hm, hm2]
    have hterm3 : 0 ≤ Real.sin δ * u := mul_nonneg hsin_d_nn htl_pos
    linarith only [hterm1, hterm2, hterm3]
  have hbot_d_nn : 0 ≤ ⟪p.R • (nl - n), d⟫ := by
    rw [real_inner_smul_left, inner_sub_left, hn_decomp, inner_add_left,
      real_inner_smul_left, real_inner_smul_left]
    have : ⟪tl, d⟫ = -u := by simp [u, inner_neg_left]
    rw [this]
    have heq : ⟪nl, d⟫ - (Real.cos δ * ⟪nl, d⟫ + Real.sin δ * -u) =
        (1 - Real.cos δ) * ⟪nl, d⟫ + Real.sin δ * u := by ring
    rw [heq]
    apply mul_nonneg p.rpos.le
    have h1mc_nn : 0 ≤ 1 - Real.cos δ := by linarith only [Real.cos_le_one δ]
    have h1 : -0.25 * (1 - Real.cos δ) * u ≤ (1 - Real.cos δ) * ⟪nl, d⟫ := by
      have := mul_le_mul_of_nonneg_left hnl_lower h1mc_nn
      linarith only [this]
    have h2 : 0.25 * (1 - Real.cos δ) ≤ Real.sin δ := by
      nlinarith only [h1m_cos_ub, hsin_d_ge, hδ_pos, hδ_hi]
    have h3 : 0.25 * (1 - Real.cos δ) * u ≤ Real.sin δ * u :=
      mul_le_mul_of_nonneg_right h2 htl_pos
    linarith only [h1, h3]
  have hu_le_d : u ≤ ‖d‖ := by
    have htl_norm : ‖-tl‖ = 1 := by
      rw [norm_neg]; change ‖rot90 (unitVec p.low)‖ = 1
      have : ‖rot90 (unitVec p.low)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two,
          unitVec_zero, unitVec_one, Real.sin_sq_add_cos_sq]
      nlinarith only [this, norm_nonneg (rot90 (unitVec p.low))]
    have := real_inner_le_norm (-tl) d
    rwa [htl_norm, one_mul] at this
  have hq_norm_sq_lb : 0.99 * (p.R * δ) ^ 2 + u ^ 2 ≤ ‖q - pt‖ ^ 2 := by
    rw [hq_sub, norm_add_sq_real]
    have hbp : ‖p.R • (nl - n)‖ ^ 2 = 2 * p.R ^ 2 * (1 - Real.cos δ) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos p.rpos, mul_pow, norm_sub_sq_real,
        norm_unitVec, norm_unitVec, hdot_unit p.low θ]
      have : Real.cos (p.low - θ) = Real.cos δ := by
        rw [show p.low - θ = -δ by dsimp [δ]; ring, Real.cos_neg]
      rw [this]; ring
    have hu2 : u ^ 2 ≤ ‖d‖ ^ 2 := pow_le_pow_left₀ htl_pos hu_le_d 2
    have hbp_lb : 0.99 * (p.R * δ) ^ 2 ≤ 2 * p.R ^ 2 * (1 - Real.cos δ) := by
      have hmul := mul_le_mul_of_nonneg_left h1m_cos_lb (show 0 ≤ 2 * p.R ^ 2 by positivity)
      have heq : 2 * p.R ^ 2 * (0.99 * δ ^ 2 / 2) = 0.99 * (p.R * δ) ^ 2 := by ring
      linarith only [hmul, heq]
    rw [hbp]
    linarith only [hbp_lb, hbot_d_nn, hu2]
  have hq_amgm : p.R * δ * ⟪n, q - pt⟫ < 0.35 * ‖q - pt‖ ^ 2 := by
    have h1 : p.R * δ * ⟪n, q - pt⟫ ≤ 0.25 * (p.R * δ) * u := by
      have hmul := mul_le_mul_of_nonneg_left hq_inner_ub hRδ_pos.le
      linarith only [hmul]
    have h2 : 0.25 * (p.R * δ) * u < 0.35 * (0.99 * (p.R * δ) ^ 2 + u ^ 2) := by
      have hsq1 : 0 ≤ (p.R * δ - u) ^ 2 := sq_nonneg _
      have hsq2 : 0 < (p.R * δ) ^ 2 := sq_pos_of_pos hRδ_pos
      have hsq3 : 0 ≤ u ^ 2 := sq_nonneg _
      have hid : 0.35 * (0.99 * (p.R * δ) ^ 2 + u ^ 2) - 0.25 * (p.R * δ) * u =
          0.2215 * (p.R * δ) ^ 2 + 0.125 * (p.R * δ - u) ^ 2 + 0.225 * u ^ 2 := by ring
      linarith only [hsq1, hsq2, hsq3, hid]
    linarith only [h1, h2, hq_norm_sq_lb]
  -- 6. 合并并经圆幂恒等式调用 Lean23P
  rcases le_or_gt ⟪n, q - pt⟫ 0 with hnp | hpos
  · exact turn_interior_stop_rail_of_dot_nonpos p hθ (by norm_num) ⟨hgG.1, hg.2⟩
      hnp hwK hw_pos hsupp
  · have hpow : ∀ z : P, ‖z - p.O‖ ^ 2 - p.R ^ 2 = ‖z - pt‖ ^ 2 + 2 * p.R * ⟪n, z - pt⟫ := by
      intro z
      have hsub : z - p.O = (z - pt) + p.R • n := by
        change z - p.O = (z - (p.O + p.R • n)) + p.R • n; abel
      rw [hsub, norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos p.rpos, norm_unitVec,
        mul_one, real_inner_smul_right, real_inner_comm (z - pt) n]
      ring
    have hcore : ‖w - pt‖ ^ 2 * ⟪n, q - pt⟫ < ‖q - pt‖ ^ 2 * ⟪n, w - pt⟫ := by
      have hm1 : 0.35 * ‖w - pt‖ ^ 2 * ⟪n, q - pt⟫ ≤ p.R * δ * ⟪n, w - pt⟫ * ⟪n, q - pt⟫ :=
        mul_le_mul_of_nonneg_right hw_ratio hpos.le
      have hm2 : p.R * δ * ⟪n, q - pt⟫ * ⟪n, w - pt⟫ < 0.35 * ‖q - pt‖ ^ 2 * ⟪n, w - pt⟫ :=
        mul_lt_mul_of_pos_right hq_amgm hw_pos
      have hm1' : 0.35 * (‖w - pt‖ ^ 2 * ⟪n, q - pt⟫) ≤
          p.R * δ * ⟪n, q - pt⟫ * ⟪n, w - pt⟫ := by linarith only [hm1]
      have hm2' : p.R * δ * ⟪n, q - pt⟫ * ⟪n, w - pt⟫ <
          0.35 * (‖q - pt‖ ^ 2 * ⟪n, w - pt⟫) := by linarith only [hm2]
      linarith only [hm1', hm2']
    have hratio : (‖w - p.O‖ ^ 2 - p.R ^ 2) * ⟪n, q - pt⟫ <
        (‖q - p.O‖ ^ 2 - p.R ^ 2) * ⟪n, w - pt⟫ := by
      rw [hpow w, hpow q]
      have hcross : (‖w - pt‖ ^ 2 + 2 * p.R * ⟪n, w - pt⟫) * ⟪n, q - pt⟫ -
          (‖q - pt‖ ^ 2 + 2 * p.R * ⟪n, q - pt⟫) * ⟪n, w - pt⟫ =
          ‖w - pt‖ ^ 2 * ⟪n, q - pt⟫ - ‖q - pt‖ ^ 2 * ⟪n, w - pt⟫ := by ring
      linarith only [hcross, hcore]
    exact turn_interior_stop_rail_of_ratio p hθ hpos hwK hw_pos hratio hsupp

/-! ## 第六部分：主定理与等价表述 -/

/-- `p.turn` 的严格内点（去掉两端点 `p.botSite` 与 `p.exitSite`）。 -/
def turnInterior (p : Plan) : Part := p.turn \ {p.botSite, p.exitSite}

/-- 确认 `turnInterior p` 精确等于参数开区间 `Ioo p.low p.high` 上的像。 -/
theorem turnInterior_eq_Ioo (p : Plan) :
    turnInterior p =
      (fun θ => (switchArcPt p.O p.R θ, switchArcLabel (p.v p.G) p.R p.G p.B θ)) ''
        Ioo p.low p.high := by
  ext x
  simp only [turnInterior, Set.mem_sdiff, mem_insert_iff, mem_singleton_iff, mem_image, mem_Ioo]
  constructor
  · rintro ⟨⟨θ, hθ, rfl⟩, hne⟩
    refine ⟨θ, ⟨lt_of_le_of_ne hθ.1 ?_, lt_of_le_of_ne hθ.2 ?_⟩, rfl⟩
    · intro heq; apply hne; left; subst heq
      apply Prod.ext
      · exact p.low_eq
      · change switchArcLabel (p.v p.G) p.R p.G p.B p.low = p.v p.G
        unfold switchArcLabel Plan.low; ring
    · intro heq; apply hne; right; subst heq
      exact Lean23L.turn_high_eq_exitSite p
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨⟨θ, Ioo_subset_Icc_self hθ, rfl⟩, ?_⟩
    rintro (heq | heq)
    · have hpt : switchArcPt p.O p.R θ = switchArcPt p.O p.R p.low := by
        have h1 : switchArcPt p.O p.R θ = p.bot := congrArg Prod.fst heq
        exact h1.trans p.low_eq.symm
      exact hθ.1.ne' (switchArcPt_injOn p.rpos (by linarith [p.corners.2.1, p.corners.2.2])
        (Ioo_subset_Icc_self hθ) ⟨le_rfl, p.corners.1.le⟩ hpt)
    · have hpt : switchArcPt p.O p.R θ = switchArcPt p.O p.R p.high := by
        have h1 : switchArcPt p.O p.R θ = p.W := congrArg Prod.fst heq
        exact h1.trans p.high_eq.symm
      exact hθ.2.ne (switchArcPt_injOn p.rpos (by linarith [p.corners.2.1, p.corners.2.2])
        (Ioo_subset_Icc_self hθ) ⟨p.corners.1.le, le_rfl⟩ hpt)

/-- **E 组主定理**：`p.turn` 严格内点 × `p.lower (-p.X)`（含两端点 `-p.X` 与 `p.G`）。 -/
theorem turn_interior_lower_tiles (p : Plan) :
    Tiles p.built p.built.K (turnInterior p) (p.lower (-p.X)) := by
  rw [turnInterior_eq_Ioo]
  rintro _ ⟨θ, hθ, rfl⟩ _ ⟨g, hg, rfl⟩
  rcases eq_or_lt_of_le hg.2 with rfl | hlt
  · -- 右端点 g = p.G：复用 Lean23P.turn_ne_botSite_botSite_tiles
    have hx_mem : (switchArcPt p.O p.R θ, switchArcLabel (p.v p.G) p.R p.G p.B θ) ∈
        turnInterior p := by
      rw [turnInterior_eq_Ioo]; exact ⟨θ, hθ, rfl⟩
    exact turn_ne_botSite_botSite_tiles p p.built.K _ ⟨hx_mem.1, fun heq => hx_mem.2 (Or.inl heq)⟩
      p.botSite (mem_singleton _)
  · -- g ∈ Ico (-p.X) p.G：无任何支撑（含 s = 0）
    apply agrees_of_no_support
    intro s v hsupp
    by_cases hgl : g ≤ -0.42549
    · exact turn_interior_stop_rail_of_dot_neg p hθ (by norm_num) ⟨hg.1, hlt⟩
        (dot_neg_left p ⟨hg.1, hgl⟩ hθ) hsupp
    · push Not at hgl
      by_cases hd : p.low + 0.07 ≤ θ
      · exact turn_interior_stop_rail_of_dot_neg p hθ (by norm_num) ⟨hg.1, hlt⟩
          (dot_neg_ge_delta0 p ⟨hgl.le, hlt.le⟩ hθ hd) hsupp
      · push Not at hd
        exact turn_corner_stop p ⟨hgl.le, hlt⟩ hθ (by linarith) hsupp

/-- 等价表述：按 `θ ∈ Ioo p.low p.high` 与 `g ∈ Icc (-p.X) p.G` 逐点给出 `Agrees`。 -/
theorem turn_Ioo_lower_tiles (p : Plan) {θ g : ℝ}
    (hθ : θ ∈ Ioo p.low p.high) (hg : g ∈ Icc (-p.X) p.G) :
    Agrees p.built p.built.K
      (switchArcPt p.O p.R θ, switchArcLabel (p.v p.G) p.R p.G p.B θ)
      (p.s.rail (-1) g, p.v g) :=
  turn_interior_lower_tiles p _ (by rw [turnInterior_eq_Ioo]; exact ⟨θ, hθ, rfl⟩) _ ⟨g, hg, rfl⟩

#print axioms turnInterior_eq_Ioo
#print axioms turn_interior_lower_tiles
#print axioms turn_Ioo_lower_tiles

end

end DT.Lean25E
