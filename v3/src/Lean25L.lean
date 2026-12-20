import Lean23H
import Lean23J
import Lean23M
import Lean23P

/-!
# Lean25L：共角点 `B` 的下轨与换向圆弧近端楔形接缝模板与多层复用

独立命名空间：`DT.Lean25L`
工作目录：`scratch/Lean25L`

## 核心结构（零 `sorry`、零 `admit`、零 `native_decide`、零外加公理）

1. **通用可迁移的楔形 `Four` 模板（`Wide` 同款 `0.22..0.30` 频带，任意尺度比）**：
   - `det2`、`turn_smul_add`、`four_symm`、`four_mono`；
   - `pick_wide`：对任意 `m > 0` 与 `0.22 * m ≤ w`，存在 `i : ℕ` 使 `w * (1/1.18)^i ∈ [0.22*m, 0.30*m]`；
   - `wide_wedge` / `corner_wedge_four`：共角点 `o ∈ K` 与单位方向保护射线 `e`（`‖e‖ = 1`）在任意 `s, t > 0`（比例任意）下给出 `Four K (o + s • U) (o + t • V)`。
2. **交替反射收缩 `simStep` / `simIter` 下的 `Four` 不变性**：
   - `turn_conjY`、`inc_conjY`、`four_conjY`；
   - `turn_simStep`、`inc_simStep`、`four_simStep`、`four_simIter`；
   - `simStep_guardRayPt`、`simIter_two_guardRayPt`：精确恒等式将 `p.rb` 方向 `-0.938` 映至 `p.ru` 方向 `+0.938`（一层）及 `p.rr0` 方向 `-0.938`（二层）。
3. **共角点 `B = p.bot` 近端曲线几何包围（无 `Real.pi` 依赖）**：
   - 下轨区间 `Icc (-0.313) p.G` 严格含于 `Icc p.H p.G ⊆ Icc (-p.X) p.G`；
   - 换向圆弧区间 `Icc p.low (p.low + 0.075)` 严格含于 `Icc p.low p.high`；
   - 由 `Lean23H.plan_x'_neg_on_Icc` 得 `g ↦ g - p.s.angle g` 在 `Icc (-0.313) p.G` 上严格递增；
   - 由 `Anchored19.ode_x_tight_enclosure`（`segs[14]`、`segs[15]`）与 `Lean18N.sin_bounds_11_nn` 得 `p.s.angle (-0.313) < 0.62`、`0.59 < p.s.angle p.G`，从而全段满足 `-0.933 ≤ g - p.s.angle g ≤ -0.873`；
   - 由 `Lean23M.lowerIv 14` 与 `Lean23M.vGIv` 得弧长 `p.v p.G - p.v (-0.313) ≤ 0.045`；
   - 由 `Lean23M.RIv` 得圆弧长 `p.R * 0.075 ≤ 0.045`；
   - 全部 4 条楔形不等式通过沿下轨的一维单调函数 `ψ(u)`（因子 `p.s.speed (-1) u > 0` 自动消去）与圆弧闭式弦公式（`sin x / x ≥ 1 - x²/6`）无奇点证出，覆盖任意尺度比 `(g, θ) ∈ Ico (-0.313) p.G × Ioc p.low (p.low + 0.075)`。
4. **通用可迁移模板与多层实例化**：
   - `lower_turn_near_four_of_ray`：任意挡点集 `W0` 含 `p.bot` 与沿 `-0.938` 的收缩射线（首半径 `≥ 0.0099`）即得全开近端 `Four`；
   - `lower_turn_near_four_shift_of_ray`：任意层 `j : ℕ`、任意挡点集 `W` 若含平移后的 `p.pt j p.bot` 与对应保护射线即得 `Four`；
   - **第 0 层**（`p.lower (-p.X)` × `p.turn`，`W = p.built.K`，用 `p.rb`）；
   - **第 1 层**（`p.rep 1 '' p.lower p.H` × `p.rep 1 '' p.turn`，`W = p.built.K`，用 `p.ru`）；
   - **第 `j ≥ 2` 层**（`p.rep j '' p.lower p.H` × `p.rep j '' p.turn`，`W = p.pool` 及 `W = p.built.K`，用平移后的 `p.rr0` 射线）；
   - **一侧为锚点**（含 `p.botSite` 对整段 `p.turn`、`p.lower (-p.X)` 对 `{p.botSite}` 及任意层 `j` 的转移版本）；
   - 合并输出闭合近端邻域 `lowerNear p × turnNear p` 及其第 1 层、第 `j ≥ 2` 层的完整 `Tiles` 定理。
-/

open Real Set Filter Topology DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open scoped RealInnerProductSpace Classical

namespace DT.Lean25L
noncomputable section

set_option maxRecDepth 4096

/-! ## 第一部分：通用可迁移的楔形模板（与 `Wide.lean` 一致，不依赖 `Cxt0Corner.olean`） -/

/-- 二维向量叉积（行列式）。 -/
def det2 (x y : P) : ℝ :=
  x 0 * y 1 - x 1 * y 0

/-- `turn` 在原点偏移与标量乘法下的双线性放缩。 -/
lemma turn_smul_add (o u w : P) (s t : ℝ) :
    turn o (o + s • u) (o + t • w) = s * t * det2 u w := by
  unfold turn det2
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- `Four` 关于点对 `(p, q)` 对称（交换见证点 `(a, b)`）。 -/
theorem four_symm {K : Set P} {p q : P} (h : Four K q p) : Four K p q := by
  rcases h with ⟨a, ha, b, hb, h1, h2, h3⟩
  refine ⟨b, hb, a, ha, ?_, ?_, ?_⟩
  · have : turn p q b = -turn q p b := by unfold turn; ring
    linarith
  · have : turn p q a = -turn q p a := by unfold turn; ring
    linarith
  · have hinc : inc p q b a = inc q p a b := by
      unfold inc turn
      rw [norm2, norm2, norm2, norm2]
      ring
    linarith

/-- `Four` 对挡点集 `K` 单调。 -/
theorem four_mono {K K' : Set P} {p q : P} (hsub : K ⊆ K') (h : Four K p q) : Four K' p q := by
  rcases h with ⟨a, ha, b, hb, h1, h2, h3⟩
  exact ⟨a, hsub ha, b, hsub hb, h1, h2, h3⟩

/-- `Wide.wide_wedge`：带比值 `0.22 * max s t ≤ r ≤ 0.30 * max s t` 的广角楔形阻挡引理。 -/
theorem wide_wedge {K : Set P} {p q o w : P} {s t r : ℝ}
    (ho : o ∈ K) (hw : w ∈ K) (hs : 0 < s) (ht : 0 < t)
    (lo : 0.22 * max s t ≤ r) (hi : r ≤ 0.30 * max s t)
    (pq : 0 < turn o p q) (angle : turn o p q ≤ 0.2 * s * t)
    (pw : 0.9 * s * r ≤ turn o p w) (wq : 0.9 * t * r ≤ turn o w q)
    (np : 0.9 * s ^ 2 ≤ ‖p - o‖ ^ 2) (nq : 0.9 * t ^ 2 ≤ ‖q - o‖ ^ 2)
    (nw : ‖w - o‖ ^ 2 = r ^ 2) : Four K p q := by
  have rs := (mul_le_mul_of_nonneg_left (le_max_left s t) (by norm_num : (0 : ℝ) ≤ 0.22)).trans lo
  have rt := (mul_le_mul_of_nonneg_left (le_max_right s t) (by norm_num : (0 : ℝ) ≤ 0.22)).trans lo
  have hr : 0 < r := by linarith
  have sum := hi.trans (mul_le_mul_of_nonneg_left
    (max_le (by linarith : s ≤ s + t) (by linarith : t ≤ s + t)) (by norm_num))
  have tri : turn p q w = turn o p q - turn o p w - turn o w q := by unfold turn; ring
  refine ⟨o, ho, w, hw, by rwa [show turn p q o = turn o p q by unfold turn; ring], ?_, ?_⟩
  · linarith only [tri, angle, pw, wq, mul_le_mul_of_nonneg_left rs ht.le,
      mul_le_mul_of_nonneg_left rt hs.le, mul_pos hs ht]
  · have cyc : inc p q o w = inc o p q w := by unfold inc turn; ring
    rw [cyc, translated_inc, nw, show turn o q w = -turn o w q by unfold turn; ring]
    have A := mul_le_mul pw nq (by positivity) (by linarith [show 0 < 0.9 * s * r by positivity])
    have B := mul_le_mul wq np (by positivity) (by linarith [show 0 < 0.9 * t * r by positivity])
    have h := mul_le_mul_of_nonneg_right sum (show 0 ≤ s * t * r by positivity)
    linarith only [A, B, h, mul_le_mul_of_nonneg_right angle (sq_nonneg r),
      show 0 < s * t * r * (s + t) by positivity]

/-- `Wide.pick_wide`：从几何收缩保护射线中选取落在 `[0.22 * m, 0.30 * m]` 内的守卫点。 -/
theorem pick_wide {w m : ℝ} (pos : 0 < m) (first : 0.22 * m ≤ w) :
    ∃ i : ℕ, 0.22 * m ≤ w * (1 / 1.18 : ℝ) ^ i ∧ w * (1 / 1.18 : ℝ) ^ i ≤ 0.30 * m := by
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 1.18) (by norm_num)
  have conv : Tendsto (fun i : ℕ => w * (1 / 1.18 : ℝ) ^ i) atTop (𝓝 0) := by
    simpa using lim.const_mul w
  have ex : ∃ i : ℕ, w * (1 / 1.18 : ℝ) ^ i ≤ 0.30 * m :=
    (conv.eventually_le_const (by linarith : 0 < 0.30 * m)).exists
  refine ⟨Nat.find ex, ?_, Nat.find_spec ex⟩
  cases h : Nat.find ex with
  | zero => simpa using first
  | succ i =>
    have b : 0.30 * m < w * (1 / 1.18 : ℝ) ^ i :=
      lt_of_not_ge (Nat.find_min ex (show i < Nat.find ex by omega))
    rw [pow_succ]; linarith

/-- 通用共角点楔形模板：对任意挡点集 `K`、角点 `o ∈ K`、单位保护射线方向 `e`，
    以及任意正尺度 `s, t`（任意比例 `s / t`）满足 `0.22 * max s t ≤ w0`，均得 `Four K p q`。 -/
theorem corner_wedge_four {K : Set P} {o p q e : P} {s t w0 : ℝ}
    (ho : o ∈ K)
    (hray : ∀ i : ℕ, o + (w0 * ((1.18 : ℝ) ^ i)⁻¹) • e ∈ K)
    (hs : 0 < s) (ht : 0 < t)
    (hfirst : 0.22 * max s t ≤ w0)
    (he : ‖e‖ = 1)
    (hpq_pos : 0 < turn o p q)
    (hpq_hi : turn o p q ≤ 0.2 * s * t)
    (hpe : 0.9 * s ≤ det2 (p - o) e)
    (heq : 0.9 * t ≤ det2 e (q - o))
    (np : 0.9 * s ^ 2 ≤ ‖p - o‖ ^ 2)
    (nq : 0.9 * t ^ 2 ≤ ‖q - o‖ ^ 2) : Four K p q := by
  have hm : 0 < max s t := lt_of_lt_of_le hs (le_max_left s t)
  obtain ⟨i, hr_lo, hr_hi⟩ := pick_wide hm hfirst
  set r : ℝ := w0 * (1 / 1.18 : ℝ) ^ i
  have hr_eq : r = w0 * ((1.18 : ℝ) ^ i)⁻¹ := by
    simp only [r, one_div, inv_pow]
  have hr_pos : 0 < r := by linarith [show 0 < 0.22 * max s t by positivity]
  let w : P := o + r • e
  have hwK : w ∈ K := by
    change o + r • e ∈ K
    rw [hr_eq]; exact hray i
  have hpw : turn o p w = r * det2 (p - o) e := by
    unfold turn det2
    simp only [w, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  have hwq : turn o w q = r * det2 e (q - o) := by
    unfold turn det2
    simp only [w, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  have hnw : ‖w - o‖ ^ 2 = r ^ 2 := by
    simp only [w, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr_pos.le,
      he, mul_one]
  refine wide_wedge ho hwK hs ht hr_lo hr_hi hpq_pos hpq_hi ?_ ?_ np nq hnw
  · rw [hpw]; nlinarith
  · rw [hwq]; nlinarith

/-! ## 第二部分：交替反射收缩 `simStep` / `simIter` 下的 `Four` 与保护射线不变性 -/

lemma turn_conjY (a b c : P) :
    turn (conjY a) (conjY b) (conjY c) = -turn a b c := by
  unfold turn
  simp only [conjY_apply_zero, conjY_apply_one]
  ring

lemma inc_conjY (a b c d : P) :
    inc (conjY a) (conjY b) (conjY c) (conjY d) = -inc a b c d := by
  unfold inc
  simp only [turn_conjY, conjY_norm]
  ring

theorem four_conjY {K : Set P} {p q : P} (h : Four K p q) :
    Four (conjY '' K) (conjY p) (conjY q) := by
  apply four_symm
  rcases h with ⟨a, ha, b, hb, h1, h2, h3⟩
  refine ⟨conjY a, ⟨a, ha, rfl⟩, conjY b, ⟨b, hb, rfl⟩, ?_, ?_, ?_⟩
  · rw [turn_conjY]
    have : turn q p a = -turn p q a := by unfold turn; ring
    linarith
  · rw [turn_conjY]
    have : turn q p b = -turn p q b := by unfold turn; ring
    linarith
  · rw [inc_conjY]
    have : inc q p a b = -inc p q a b := by
      unfold inc turn
      rw [norm2, norm2, norm2, norm2]
      ring
    linarith

lemma turn_simStep (E : P) (k : ℝ) (a b c : P) :
    turn (simStep E k a) (simStep E k b) (simStep E k c) = -(k ^ 2) * turn a b c := by
  unfold simStep turn
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, conjY_apply_zero, conjY_apply_one,
    PiLp.sub_apply]
  ring

lemma inc_simStep (E : P) (k : ℝ) (a b c d : P) :
    inc (simStep E k a) (simStep E k b) (simStep E k c) (simStep E k d) =
      -(k ^ 4) * inc a b c d := by
  unfold inc
  simp only [turn_simStep]
  have hsq : ∀ z : P, ‖simStep E k z‖ ^ 2 =
      ‖E‖ ^ 2 + 2 * k * (E 0 * (z 0 - E 0) - E 1 * (z 1 - E 1)) + k ^ 2 * ‖z - E‖ ^ 2 := by
    intro z
    rw [norm2, norm2, norm2]
    unfold simStep
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, conjY_apply_zero, conjY_apply_one,
      PiLp.sub_apply]
    ring
  simp only [hsq]
  have hsub : ∀ z : P, ‖z - E‖ ^ 2 = ‖z‖ ^ 2 - 2 * (E 0 * z 0 + E 1 * z 1) + ‖E‖ ^ 2 := by
    intro z
    rw [norm2, norm2, norm2]
    simp only [PiLp.sub_apply]
    ring
  simp only [hsub]
  have ht : ∀ x y z : P,
      turn x y z = (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0) :=
    fun _ _ _ => rfl
  simp only [ht]
  ring

theorem four_simStep {K : Set P} {E p q : P} {k : ℝ} (hk : 0 < k)
    (h : Four K p q) : Four (simStep E k '' K) (simStep E k p) (simStep E k q) := by
  apply four_symm
  rcases h with ⟨a, ha, b, hb, h1, h2, h3⟩
  have hk2 : 0 < k ^ 2 := sq_pos_of_pos hk
  have hk4 : 0 < k ^ 4 := by positivity
  refine ⟨simStep E k a, ⟨a, ha, rfl⟩, simStep E k b, ⟨b, hb, rfl⟩, ?_, ?_, ?_⟩
  · rw [turn_simStep]
    have : turn q p a = -turn p q a := by unfold turn; ring
    rw [this]; nlinarith
  · rw [turn_simStep]
    have : turn q p b = -turn p q b := by unfold turn; ring
    rw [this]; nlinarith
  · rw [inc_simStep]
    have : inc q p a b = -inc p q a b := by
      unfold inc turn
      rw [norm2, norm2, norm2, norm2]
      ring
    rw [this]; nlinarith

theorem four_simIter {K : Set P} {E p q : P} {k : ℝ} (hk : 0 < k) (j : ℕ)
    (h : Four K p q) : Four (simIter E k j '' K) (simIter E k j p) (simIter E k j q) := by
  induction j with
  | zero =>
    have heq : simIter E k 0 = id := by funext z; rfl
    rw [heq, image_id]
    exact h
  | succ n ih =>
    have himg : simIter E k (n + 1) '' K = simStep E k '' (simIter E k n '' K) := by
      ext z; simp [simIter_succ]
    rw [himg, simIter_succ, simIter_succ]
    exact four_simStep hk ih

lemma conjY_unitVec (θ : ℝ) : conjY (unitVec θ) = unitVec (-θ) := by
  ext i; fin_cases i <;> simp [conjY, unitVec, vec2, Real.cos_neg, Real.sin_neg]

lemma simStep_add_smul_unitVec (E q : P) (k r θ : ℝ) :
    simStep E k (q + r • unitVec θ) = simStep E k q + (k * r) • unitVec (-θ) := by
  ext i; fin_cases i
  · simp [simStep, conjY, unitVec, vec2, Real.cos_neg]; ring
  · simp [simStep, conjY, unitVec, vec2, Real.sin_neg]; ring

lemma simStep_guardRayPt (E q : P) (k w θ : ℝ) (i : ℕ) :
    simStep E k (guardRayPt q θ w 1.18 i) = guardRayPt (simStep E k q) (-θ) (k * w) 1.18 i := by
  unfold guardRayPt
  rw [simStep_add_smul_unitVec]
  congr 2; ring

lemma simIter_two_guardRayPt (E q : P) (k w θ : ℝ) (i : ℕ) :
    simIter E k 2 (guardRayPt q θ w 1.18 i) =
      guardRayPt (simIter E k 2 q) θ (k ^ 2 * w) 1.18 i := by
  have h2 : ∀ z : P, simIter E k 2 z = simStep E k (simStep E k z) := fun z => rfl
  rw [h2, h2, simStep_guardRayPt, simStep_guardRayPt, neg_neg, ← mul_assoc, ← sq]

lemma norm_unitVec_eq_one (θ : ℝ) : ‖unitVec θ‖ = 1 := by
  have hsq : ‖unitVec θ‖ ^ 2 = 1 := by
    rw [norm2]
    simp [unitVec, vec2]
    linarith [Real.sin_sq_add_cos_sq θ]
  nlinarith [norm_nonneg (unitVec θ)]

/-! ## 第三部分：共角点 `B` 近端显式范围、单调性及区间包围（无 `π` 依赖） -/

/-- 下轨近端参数左端点：`g₀ = -0.313`（位于第 14 号窗口 `[-0.33996, -0.31145]` 内）。 -/
def gNear : ℝ := -0.313

/-- 换向圆弧近端参数增量：`δθ = 0.075`。 -/
def dθNear : ℝ := 0.075

/-- 下轨近端闭合片段。 -/
def lowerNear (p : Plan) : Part :=
  graphPart (Icc gNear p.G) (p.s.rail (-1)) p.v

/-- 换向圆弧近端闭合片段。 -/
def turnNear (p : Plan) : Part :=
  graphPart (Icc p.low (p.low + dθNear)) (switchArcPt p.O p.R)
    (switchArcLabel (p.v p.G) p.R p.G p.B)

/-- 通用初等下界：`1 - x² / 2 ≤ cos x`（全实轴）。 -/
lemma one_sub_sq_div_two_le_cos (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.cos t - 1 + t ^ 2 / 2 := by
    intro t ht
    let g : ℝ → ℝ := fun u => Real.cos u - 1 + u ^ 2 / 2
    have hg : ∀ u : ℝ, HasDerivAt g (u - Real.sin u) u := fun u => by
      have h1 := (Real.hasDerivAt_cos u).sub_const 1
      have h2 : HasDerivAt (fun z : ℝ => z ^ 2 / 2) u u := by
        convert (hasDerivAt_pow 2 u).div_const 2 using 1; ring
      convert h1.add h2 using 1; ring
    have hm : MonotoneOn g (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ => (hg u).continuousAt.continuousWithinAt)
        (fun u _ => (hg u).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [(hg u).deriv]
          have h0 : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
          linarith [Real.sin_le h0])
    have := hm (le_rfl : (0 : ℝ) ≤ 0) ht ht
    simp [g] at this
    exact this
  rcases le_total 0 x with hx | hx
  · linarith [hnn x hx]
  · have := hnn (-x) (by linarith)
    rw [Real.cos_neg, neg_sq] at this
    linarith

/-- 通用初等下界：`1 - x² / 6 ≤ sin x / x ≤ 1`（`x > 0`）。 -/
lemma sin_div_bounds {x : ℝ} (hx : 0 < x) :
    1 - x ^ 2 / 6 ≤ Real.sin x / x ∧ Real.sin x / x ≤ 1 := by
  constructor
  · have hnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.sin t - t + t ^ 3 / 6 := by
      intro t ht
      let g : ℝ → ℝ := fun u => Real.sin u - u + u ^ 3 / 6
      have hg : ∀ u : ℝ, HasDerivAt g (Real.cos u - 1 + u ^ 2 / 2) u := fun u => by
        have h1 : HasDerivAt (fun z : ℝ => Real.sin z - z) (Real.cos u - 1) u :=
          (Real.hasDerivAt_sin u).sub (hasDerivAt_id u)
        have h2 : HasDerivAt (fun z : ℝ => z ^ 3 / 6) (u ^ 2 / 2) u := by
          convert (hasDerivAt_pow 3 u).div_const 6 using 1; ring
        have h3 : HasDerivAt g (Real.cos u - 1 + u ^ 2 / 2) u := by
          convert h1.add h2 using 1
        exact h3
      have hm : MonotoneOn g (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun u _ => (hg u).continuousAt.continuousWithinAt)
          (fun u _ => (hg u).differentiableAt.differentiableWithinAt)
          (fun u _ => by rw [(hg u).deriv]; linarith [one_sub_sq_div_two_le_cos u])
      have := hm (le_rfl : (0 : ℝ) ≤ 0) ht ht
      simp [g] at this
      exact this
    have h1 := hnn x hx.le
    rw [le_div_iff₀ hx]
    linarith
  · rw [div_le_one hx]
    exact Real.sin_le hx.le

lemma sin_pos_of_pos_of_le_one {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) : 0 < Real.sin x := by
  have h := (sin_div_bounds hx0).1
  have hpos : 0 < 1 - x ^ 2 / 6 := by nlinarith
  have := hpos.trans_le h
  exact (div_pos_iff_of_pos_right hx0).mp this

lemma gNear_in_window14 : DT.Radial21.Window 14 gNear := by
  rw [DT.Radial21.Window, ctr_eq (by decide), w_eq, abs_le]
  unfold gNear; norm_num

lemma gNear_mem_times (p : Plan) : gNear ∈ times p.X := by
  have hX := p.pars.hX_bounds
  unfold gNear
  exact ⟨by linarith [hX.1], by norm_num⟩

lemma gNear_gt_H (p : Plan) : p.H < gNear := by
  have hH := (DT.Radial21.goodH p).2.2
  have hd : intervalH.hi ≤ (-39000000000000000000 : ℤ) := by decide
  have hle : (intervalH.hi : ℝ) / SR ≤ (-39 : ℝ) / 100 := by
    calc (intervalH.hi : ℝ) / SR
        ≤ ((-39000000000000000000 : ℤ) : ℝ) / SR :=
          div_le_div_of_nonneg_right (by exact_mod_cast hd) SR_pos.le
      _ = (-39 : ℝ) / 100 := by norm_num [SR, S]
  have h1 : p.H ≤ (-39 : ℝ) / 100 := hH.2.trans hle
  unfold gNear; linarith

lemma gNear_lt_G (p : Plan) : gNear < p.G := by
  have hG := (DT.Radial21.goodG p).2.2
  have hd : (-28400000000000000000 : ℤ) ≤ intervalG.lo := by decide
  have hlo : (-284 : ℝ) / 1000 ≤ (intervalG.lo : ℝ) / SR := by
    calc (-284 : ℝ) / 1000
        = ((-28400000000000000000 : ℤ) : ℝ) / SR := by norm_num [SR, S]
      _ ≤ (intervalG.lo : ℝ) / SR :=
          div_le_div_of_nonneg_right (by exact_mod_cast hd) SR_pos.le
  unfold gNear; linarith [hG.1, hlo]

lemma low_add_dθNear_le_high (p : Plan) : p.low + dθNear ≤ p.high := by
  have hG := (DT.Radial21.goodG p).2.2
  have hB := DT.Lean23M.b_tight_mem p
  have hH := (DT.Radial21.goodH p).2.2
  have hα := p.pars.hα_icc
  have hd1 : intervalG.hi ≤ (-28380000000000000000 : ℤ) := by decide
  have hd2 : (71200000000000000000 : ℤ) ≤ DT.Lean23M.intervalB.lo := by decide
  have hd3 : intervalH.hi ≤ (-39800000000000000000 : ℤ) := by decide
  have hGhi : p.G ≤ -0.2838 := by
    refine hG.2.trans ?_
    calc (intervalG.hi : ℝ) / SR ≤ ((-28380000000000000000 : ℤ) : ℝ) / SR :=
          div_le_div_of_nonneg_right (by exact_mod_cast hd1) SR_pos.le
      _ = -0.2838 := by norm_num [SR, S]
  have hBlo : 0.712 ≤ p.B := by
    refine le_trans ?_ hB.1
    calc (0.712 : ℝ) = ((71200000000000000000 : ℤ) : ℝ) / SR := by norm_num [SR, S]
      _ ≤ (DT.Lean23M.intervalB.lo : ℝ) / SR :=
          div_le_div_of_nonneg_right (by exact_mod_cast hd2) SR_pos.le
  have hHhi : p.H ≤ -0.398 := by
    refine hH.2.trans ?_
    calc (intervalH.hi : ℝ) / SR ≤ ((-39800000000000000000 : ℤ) : ℝ) / SR :=
          div_le_div_of_nonneg_right (by exact_mod_cast hd3) SR_pos.le
      _ = -0.398 := by norm_num [SR, S]
  have hα_hi : p.α ≤ 0.5 := hα.2
  unfold Plan.low Plan.high dθNear
  linarith [hGhi, hBlo, hHhi, hα_hi]

lemma lowerNear_subset_short (p : Plan) : lowerNear p ⊆ p.lower p.H :=
  image_mono (fun _ hg => ⟨(gNear_gt_H p).le.trans hg.1, hg.2⟩)

lemma lowerNear_subset_primary (p : Plan) : lowerNear p ⊆ p.lower (-p.X) :=
  image_mono (fun _ hg => ⟨p.pars.hXH.trans ((gNear_gt_H p).le.trans hg.1), hg.2⟩)

lemma turnNear_subset_turn (p : Plan) : turnNear p ⊆ p.turn :=
  image_mono (fun _ hθ => ⟨hθ.1, hθ.2.trans (low_add_dθNear_le_high p)⟩)

/-- `gNear = -0.313` 处下轨 `Iv` 包围。 -/
def gNearIv : Iv := ⟨-31300000000000000000, -31300000000000000000⟩

lemma gNearIv_mem : gNearIv.mem gNear := by
  simp [Iv.mem, gNearIv, gNear, SR, S]; norm_num

lemma v_gNear_ge (p : Plan) : (0.8362 : ℝ) ≤ p.v gNear := by
  have hv := (DT.Lean23M.lowerIv_mem (p := p) (i := 14) (z := gNear) (iv := gNearIv)
    (by decide) (gNear_mem_times p) gNear_in_window14 gNearIv_mem).2.2
  have hd : (83620000000000000000 : ℤ) ≤ (DT.Lean23M.lowerIv 14 gNearIv).2.2.lo := by decide
  refine le_trans ?_ hv.1
  calc (0.8362 : ℝ) = ((83620000000000000000 : ℤ) : ℝ) / SR := by norm_num [SR, S]
    _ ≤ ((DT.Lean23M.lowerIv 14 gNearIv).2.2.lo : ℝ) / SR :=
        div_le_div_of_nonneg_right (by exact_mod_cast hd) SR_pos.le

lemma v_G_le (p : Plan) : p.v p.G ≤ (0.88121 : ℝ) := by
  have hv := DT.Lean23M.vG_mem p
  have hd : DT.Lean23M.vGIv.hi ≤ (88121000000000000000 : ℤ) := by decide
  refine hv.2.trans ?_
  calc (DT.Lean23M.vGIv.hi : ℝ) / SR
      ≤ ((88121000000000000000 : ℤ) : ℝ) / SR :=
        div_le_div_of_nonneg_right (by exact_mod_cast hd) SR_pos.le
    _ = 0.88121 := by norm_num [SR, S]

lemma lowerNear_arc_le (p : Plan) : p.v p.G - p.v gNear ≤ (0.04501 : ℝ) := by
  linarith [v_G_le p, v_gNear_ge p]

lemma turnNear_arc_le (p : Plan) : p.R * dθNear ≤ (0.045 : ℝ) := by
  have hR := DT.Lean23M.R_mem p
  have hd : DT.Lean23M.RIv.hi ≤ (59140000000000000000 : ℤ) := by decide
  have hRhi : p.R ≤ 0.5914 := by
    refine hR.2.trans ?_
    calc (DT.Lean23M.RIv.hi : ℝ) / SR
        ≤ ((59140000000000000000 : ℤ) : ℝ) / SR :=
          div_le_div_of_nonneg_right (by exact_mod_cast hd) SR_pos.le
      _ = 0.5914 := by norm_num [SR, S]
  unfold dθNear; linarith

/-- `p.s.x gNear ≤ 0.581`（由 `Anchored19.ode_x_tight_enclosure` 的第 14 段导出）。 -/
lemma x_gNear_le (p : Plan) : p.s.x gNear ≤ (0.581 : ℝ) := by
  have a := p.ideal.sel.a
  have henc := DT.Anchored19.ode_x_tight_enclosure a.u a.hx a.eq a.ix a.init rfl a.ode 14
    (readSeg 14) (series (by decide)) gNear
  have hg_in : gNear ∈ Icc (max (-p.X) ((((readSeg 14).m - segWZ : ℤ) : ℝ) / SR))
      (min (-0.283 : ℝ) ((((readSeg 14).m + segWZ : ℤ) : ℝ) / SR)) := by
    have hw := abs_le.mp gNear_in_window14
    unfold ctr mid W at hw
    rw [mem_Icc, max_le_iff, le_min_iff]
    push_cast
    exact ⟨⟨(gNear_mem_times p).1, by rw [sub_div]; linarith [hw.1]⟩,
      ⟨(gNear_mem_times p).2, by rw [add_div]; linarith [hw.2]⟩⟩
  have hhi := (henc hg_in).2
  have hu : (gNearIv.sub (Iv.ofIntScaled (readSeg 14).m)).mem (gNear - ((readSeg 14).m : ℝ) / SR) :=
    Iv.mem_sub gNearIv_mem (Iv.mem_ofIntScaled (readSeg 14).m)
  have hev := (mem_evalZIv (readSeg 14).pHi _ hu).2
  have hd : (evalZIv (readSeg 14).pHi (gNearIv.sub (Iv.ofIntScaled (readSeg 14).m))).hi ≤
      (58100000000000000000 : ℤ) := by decide
  refine (hhi.trans hev).trans ?_
  calc ((evalZIv (readSeg 14).pHi (gNearIv.sub (Iv.ofIntScaled (readSeg 14).m))).hi : ℝ) / SR
      ≤ ((58100000000000000000 : ℤ) : ℝ) / SR :=
        div_le_div_of_nonneg_right (by exact_mod_cast hd) SR_pos.le
    _ = 0.581 := by norm_num [SR, S]

/-- `0.557 ≤ p.s.x p.G`（由 `Anchored19.ode_x_tight_enclosure` 的第 15 段导出）。 -/
lemma x_G_ge (p : Plan) : (0.557 : ℝ) ≤ p.s.x p.G := by
  have a := p.ideal.sel.a
  have hgood := DT.Radial21.goodG p
  have henc := DT.Anchored19.ode_x_tight_enclosure a.u a.hx a.eq a.ix a.init rfl a.ode 15
    (readSeg 15) (series (by decide)) p.G
  have hg_in : p.G ∈ Icc (max (-p.X) ((((readSeg 15).m - segWZ : ℤ) : ℝ) / SR))
      (min (-0.283 : ℝ) ((((readSeg 15).m + segWZ : ℤ) : ℝ) / SR)) := by
    have hw := abs_le.mp hgood.2.1
    unfold ctr mid W at hw
    rw [mem_Icc, max_le_iff, le_min_iff]
    push_cast
    exact ⟨⟨hgood.1.1, by rw [sub_div]; linarith [hw.1]⟩,
      ⟨hgood.1.2, by rw [add_div]; linarith [hw.2]⟩⟩
  have hlo := (henc hg_in).1
  have hu : (intervalG.sub (Iv.ofIntScaled (readSeg 15).m)).mem (p.G - ((readSeg 15).m : ℝ) / SR) :=
    Iv.mem_sub hgood.2.2 (Iv.mem_ofIntScaled (readSeg 15).m)
  have hev := (mem_evalZIv (readSeg 15).pLo _ hu).1
  have hd : (55700000000000000000 : ℤ) ≤
      (evalZIv (readSeg 15).pLo (intervalG.sub (Iv.ofIntScaled (readSeg 15).m))).lo := by decide
  refine le_trans ?_ (hev.trans hlo)
  calc (0.557 : ℝ) = ((55700000000000000000 : ℤ) : ℝ) / SR := by norm_num [SR, S]
    _ ≤ ((evalZIv (readSeg 15).pLo (intervalG.sub (Iv.ofIntScaled (readSeg 15).m))).lo : ℝ) / SR :=
        div_le_div_of_nonneg_right (by exact_mod_cast hd) SR_pos.le

lemma sin_hi11_062 : (0.581 : ℝ) < DT.Lean18N.sinHi11' (0.62 : ℝ) := by
  unfold DT.Lean18N.sinHi11'; norm_num

lemma sin_lo11_059 : DT.Lean18N.sinLo11' (0.59 : ℝ) < (0.557 : ℝ) := by
  unfold DT.Lean18N.sinLo11'; norm_num

/-- 下轨法向角 `θ_b(g) = g - arcsin (p.s.x g)` 在 `Icc gNear p.G` 上的统一包围 `[-0.933, -0.873]`。 -/
lemma lowerNear_angle_bounds (p : Plan) {g : ℝ} (hg : g ∈ Icc gNear p.G) :
    (-0.933 : ℝ) ≤ g - Real.arcsin (p.s.x g) ∧ g - Real.arcsin (p.s.x g) ≤ (-0.873 : ℝ) := by
  have hsub_times : ∀ t ∈ Icc gNear p.G, t ∈ Icc (-p.X) p.G := fun t ht =>
    ⟨(gNear_mem_times p).1.trans ht.1, ht.2⟩
  have hsub_strip : ∀ t ∈ Icc gNear p.G, t ∈ Icc p.s.lo p.s.hi := fun t ht =>
    Ioo_subset_Icc_self (valid ⟨(gNear_mem_times p).1.trans ht.1, ht.2.trans (DT.Radial21.goodG p).1.2⟩)
  -- `p.s.x` 在 `Icc gNear p.G` 上严格递减（由 `Lean23H.plan_x'_neg_on_Icc`）
  have hx_anti : AntitoneOn p.s.x (Icc gNear p.G) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc gNear p.G)
      (fun t ht => (p.s.hd_x t (hsub_strip t ht)).continuousAt.continuousWithinAt)
      (fun t ht => (p.s.hd_x t (hsub_strip t (interior_subset ht))).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have htm := interior_subset ht
    rw [(p.s.hd_x t (hsub_strip t htm)).deriv]
    exact (DT.Lean23H.plan_x'_neg_on_Icc p (hsub_times t htm)).le
  have hx_le : p.s.x g ≤ p.s.x gNear := hx_anti ⟨le_rfl, (gNear_lt_G p).le⟩ hg hg.1
  have hx_ge : p.s.x p.G ≤ p.s.x g := hx_anti hg ⟨(gNear_lt_G p).le, le_rfl⟩ hg.2
  have hsin_062 : (0.581 : ℝ) < Real.sin 0.62 :=
    sin_hi11_062.trans_le (DT.Lean18N.sin_bounds_11_nn (t := (0.62 : ℝ)) (by norm_num)).1
  have hsin_059 : Real.sin 0.59 < (0.557 : ℝ) :=
    (DT.Lean18N.sin_bounds_11_nn (t := (0.59 : ℝ)) (by norm_num)).2.trans_lt sin_lo11_059
  have ha_hi : Real.arcsin (p.s.x g) ≤ 0.62 := by
    have h1 : p.s.x g ≤ Real.sin 0.62 := (hx_le.trans (x_gNear_le p)).trans hsin_062.le
    calc Real.arcsin (p.s.x g)
        ≤ Real.arcsin (Real.sin 0.62) := Real.arcsin_le_arcsin h1
      _ = 0.62 := Real.arcsin_sin (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])
  have ha_lo : (0.59 : ℝ) ≤ Real.arcsin (p.s.x g) := by
    have h1 : Real.sin 0.59 ≤ p.s.x g := hsin_059.le.trans ((x_G_ge p).trans hx_ge)
    calc (0.59 : ℝ)
        = Real.arcsin (Real.sin 0.59) :=
          (Real.arcsin_sin (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])).symm
      _ ≤ Real.arcsin (p.s.x g) := Real.arcsin_le_arcsin h1
  have hGhi : p.G ≤ -0.283 := (DT.Radial21.goodG p).1.2
  constructor
  · unfold gNear at hg; linarith [hg.1, ha_hi]
  · linarith [hg.2, ha_lo, hGhi]

/-- `p.low` 与中点角 `θ_m = p.low + (θ - p.low) / 2` 的统一包围（`θ ∈ Ioc p.low (p.low + dθNear)`）。 -/
lemma turnNear_low_bounds (p : Plan) : (-0.997 : ℝ) ≤ p.low ∧ p.low ≤ (-0.995 : ℝ) := by
  have hG := (DT.Radial21.goodG p).2.2
  have hB := DT.Lean23M.b_tight_mem p
  have hd1 : (-28400000000000000000 : ℤ) ≤ intervalG.lo := by decide
  have hd2 : intervalG.hi ≤ (-28380000000000000000 : ℤ) := by decide
  have hd3 : (71200000000000000000 : ℤ) ≤ DT.Lean23M.intervalB.lo := by decide
  have hd4 : DT.Lean23M.intervalB.hi ≤ (71250000000000000000 : ℤ) := by decide
  have hGlo : -0.284 ≤ p.G := by
    refine le_trans ?_ hG.1
    calc (-0.284 : ℝ) = ((-28400000000000000000 : ℤ) : ℝ) / SR := by norm_num [SR, S]
      _ ≤ (intervalG.lo : ℝ) / SR := div_le_div_of_nonneg_right (by exact_mod_cast hd1) SR_pos.le
  have hGhi : p.G ≤ -0.2838 := by
    refine hG.2.trans ?_
    calc (intervalG.hi : ℝ) / SR ≤ ((-28380000000000000000 : ℤ) : ℝ) / SR :=
          div_le_div_of_nonneg_right (by exact_mod_cast hd2) SR_pos.le
      _ = -0.2838 := by norm_num [SR, S]
  have hBlo : 0.712 ≤ p.B := by
    refine le_trans ?_ hB.1
    calc (0.712 : ℝ) = ((71200000000000000000 : ℤ) : ℝ) / SR := by norm_num [SR, S]
      _ ≤ (DT.Lean23M.intervalB.lo : ℝ) / SR :=
          div_le_div_of_nonneg_right (by exact_mod_cast hd3) SR_pos.le
  have hBhi : p.B ≤ 0.7125 := by
    refine hB.2.trans ?_
    calc (DT.Lean23M.intervalB.hi : ℝ) / SR ≤ ((71250000000000000000 : ℤ) : ℝ) / SR :=
          div_le_div_of_nonneg_right (by exact_mod_cast hd4) SR_pos.le
      _ = 0.7125 := by norm_num [SR, S]
  unfold Plan.low
  constructor <;> linarith

/-! ## 第四部分：沿下轨单调性导出全部楔形条件（零奇点，任意尺度比） -/

/-- 中点单位切向 `(-sin θ, cos θ)`。 -/
def midTan (θ : ℝ) : P :=
  vec2 (-Real.sin θ) (Real.cos θ)

lemma norm_midTan (θ : ℝ) : ‖midTan θ‖ = 1 := by
  have hsq : ‖midTan θ‖ ^ 2 = 1 := by
    rw [norm2]
    simp [midTan, vec2]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  nlinarith [norm_nonneg (midTan θ)]

/-- 换向圆弧闭式弦公式（相对于角点 `p.bot`）。 -/
lemma switchArc_sub_bot_eq (p : Plan) (θ : ℝ) :
    switchArcPt p.O p.R θ - p.bot =
      (2 * p.R * Real.sin ((θ - p.low) / 2)) • midTan (p.low + (θ - p.low) / 2) := by
  have hbot : p.bot = switchArcPt p.O p.R p.low := p.low_eq.symm
  set δ := (θ - p.low) / 2
  have h1 : θ = (p.low + δ) + δ := by dsimp [δ]; ring
  have h2 : p.low = (p.low + δ) - δ := by dsimp [δ]; ring
  rw [hbot]
  unfold switchArcPt midTan
  ext i; fin_cases i
  · change (p.O 0 + p.R * Real.cos θ) - (p.O 0 + p.R * Real.cos p.low) =
        (2 * p.R * Real.sin δ) * (-Real.sin (p.low + δ))
    rw [h1, h2, Real.cos_add, Real.cos_sub]
    ring
  · change (p.O 1 + p.R * Real.sin θ) - (p.O 1 + p.R * Real.sin p.low) =
        (2 * p.R * Real.sin δ) * Real.cos (p.low + δ)
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring

/-- 反向单位切向 `-p.s.tangent (-1) u` 的精确坐标。 -/
lemma lower_back_tangent_coords (p : Plan) (u : ℝ) :
    (-p.s.tangent (-1) u) 0 = Real.sin (u - Real.arcsin (p.s.x u)) ∧
    (-p.s.tangent (-1) u) 1 = -Real.cos (u - Real.arcsin (p.s.x u)) := by
  have harg : u + (-1) * Real.arcsin (p.s.x u) = u - Real.arcsin (p.s.x u) := by ring
  unfold StripData.tangent railTangent
  rw [harg]
  constructor
  · simp [rot90, eVec, linVec2, e0, e1]
  · simp [rot90, eVec, linVec2, e0, e1]

lemma det2_back_midTan (p : Plan) (u θm : ℝ) :
    det2 (-p.s.tangent (-1) u) (midTan θm) =
      Real.sin ((u - Real.arcsin (p.s.x u)) - θm) := by
  obtain ⟨h0, h1⟩ := lower_back_tangent_coords p u
  change (-p.s.tangent (-1) u) 0 * Real.cos θm -
      (-p.s.tangent (-1) u) 1 * (-Real.sin θm) =
      Real.sin ((u - Real.arcsin (p.s.x u)) - θm)
  rw [h0, h1, Real.sin_sub (u - Real.arcsin (p.s.x u)) θm]
  ring

lemma det2_back_unitVec (p : Plan) (u φ : ℝ) :
    det2 (-p.s.tangent (-1) u) (unitVec φ) =
      Real.cos ((u - Real.arcsin (p.s.x u)) - φ) := by
  obtain ⟨h0, h1⟩ := lower_back_tangent_coords p u
  change (-p.s.tangent (-1) u) 0 * Real.sin φ -
      (-p.s.tangent (-1) u) 1 * Real.cos φ =
      Real.cos ((u - Real.arcsin (p.s.x u)) - φ)
  rw [h0, h1, Real.cos_sub (u - Real.arcsin (p.s.x u)) φ]
  ring

lemma det2_unitVec_midTan (φ θm : ℝ) :
    det2 (unitVec φ) (midTan θm) = Real.cos (θm - φ) := by
  change Real.cos φ * Real.cos θm - Real.sin φ * (-Real.sin θm) = Real.cos (θm - φ)
  rw [Real.cos_sub θm φ]
  ring

lemma inner_back_back (p : Plan) (u φ : ℝ) :
    ⟪-p.s.tangent (-1) u, unitVec (φ - Real.pi / 2)⟫ =
      Real.cos ((u - Real.arcsin (p.s.x u)) - φ) := by
  obtain ⟨h0, h1⟩ := lower_back_tangent_coords p u
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial]
  change Real.cos (φ - Real.pi / 2) * (-p.s.tangent (-1) u) 0 +
      Real.sin (φ - Real.pi / 2) * (-p.s.tangent (-1) u) 1 =
      Real.cos ((u - Real.arcsin (p.s.x u)) - φ)
  rw [h0, h1, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two,
    Real.cos_sub (u - Real.arcsin (p.s.x u)) φ]
  ring

/-- 辅助：沿下轨单调性导出 `det2 (p.s.rail (-1) g - p.bot) v` 的上下界（无需 `speed` 估计）。 -/
lemma lower_det2_bounds_of_tangent (p : Plan) {g : ℝ} {v : P} {lo hi : ℝ}
    (hg : g ∈ Ico gNear p.G)
    (htan : ∀ u ∈ Icc gNear p.G,
      lo ≤ det2 (-p.s.tangent (-1) u) v ∧ det2 (-p.s.tangent (-1) u) v ≤ hi) :
    lo * (p.v p.G - p.v g) ≤ det2 (p.s.rail (-1) g - p.bot) v ∧
    det2 (p.s.rail (-1) g - p.bot) v ≤ hi * (p.v p.G - p.v g) := by
  have hsub_s : ∀ u ∈ Icc gNear p.G, u ∈ Ioo p.s.lo p.s.hi := fun u hu =>
    valid ⟨(gNear_mem_times p).1.trans hu.1, hu.2.trans (DT.Radial21.goodG p).1.2⟩
  have hg₀ : -p.X ∈ Icc p.s.lo p.s.hi := Ioo_subset_Icc_self (valid (entry p))
  have hdet_deriv : ∀ u ∈ Icc gNear p.G,
      HasDerivAt (fun t => det2 (p.s.rail (-1) t - p.bot) v)
        (-(p.s.speed (-1) u * det2 (-p.s.tangent (-1) u) v)) u := by
    intro u hu
    have hr := (p.s.hasDerivAt_rail (σ := -1) (by norm_num) (Ioo_subset_Icc_self (hsub_s u hu))).sub_const p.bot
    have heq : (fun t => det2 (p.s.rail (-1) t - p.bot) v) =
        fun t => ⟪p.s.rail (-1) t - p.bot, vec2 (v 1) (-(v 0))⟫ := by
      funext t
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [det2, vec2]; ring
    rw [heq]
    convert hr.inner ℝ (hasDerivAt_const u (vec2 (v 1) (-(v 0)))) using 1
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, det2, vec2]
    ring
  have hv_deriv : ∀ u ∈ Icc gNear p.G,
      HasDerivAt (fun t => p.v p.G - p.v t) (-(p.s.speed (-1) u)) u := fun u hu => by
    have hv : HasDerivAt p.v (p.s.speed (-1) u) u := by
      unfold Plan.v labelBot
      exact p.s.hasDerivAt_arcLen (σ := -1) hg₀ (hsub_s u hu)
    simpa [sub_eq_add_neg] using hv.neg.const_add (p.v p.G)
  have hspd : ∀ u ∈ Icc gNear p.G, 0 < p.s.speed (-1) u := fun u hu =>
    p.s.speed_pos (by norm_num) (Ioo_subset_Icc_self (hsub_s u hu))
  have hg_sub : Icc g p.G ⊆ Icc gNear p.G := Icc_subset_Icc hg.1 le_rfl
  constructor
  · let ψ : ℝ → ℝ := fun t => det2 (p.s.rail (-1) t - p.bot) v - lo * (p.v p.G - p.v t)
    have hψ : ∀ u ∈ Icc g p.G,
        HasDerivAt ψ (-(p.s.speed (-1) u * (det2 (-p.s.tangent (-1) u) v - lo))) u := fun u hu => by
      convert (hdet_deriv u (hg_sub hu)).sub ((hv_deriv u (hg_sub hu)).const_mul lo) using 1; ring
    have hanti : AntitoneOn ψ (Icc g p.G) :=
      antitoneOn_of_deriv_nonpos (convex_Icc g p.G)
        (fun u hu => (hψ u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hψ u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          have hm := hg_sub (interior_subset hu)
          rw [(hψ u (interior_subset hu)).deriv]
          have := mul_nonneg (hspd u hm).le (sub_nonneg.mpr (htan u hm).1)
          linarith)
    have hle := hanti ⟨le_rfl, hg.2.le⟩ ⟨hg.2.le, le_rfl⟩ hg.2.le
    change det2 (p.s.rail (-1) p.G - p.bot) v - lo * (p.v p.G - p.v p.G) ≤
        det2 (p.s.rail (-1) g - p.bot) v - lo * (p.v p.G - p.v g) at hle
    have hzero : det2 (p.s.rail (-1) p.G - p.bot) v = 0 := by
      unfold Plan.bot det2; simp
    rw [hzero, sub_self, mul_zero, sub_zero] at hle
    linarith
  · let ψ : ℝ → ℝ := fun t => hi * (p.v p.G - p.v t) - det2 (p.s.rail (-1) t - p.bot) v
    have hψ : ∀ u ∈ Icc g p.G,
        HasDerivAt ψ (-(p.s.speed (-1) u * (hi - det2 (-p.s.tangent (-1) u) v))) u := fun u hu => by
      convert ((hv_deriv u (hg_sub hu)).const_mul hi).sub (hdet_deriv u (hg_sub hu)) using 1; ring
    have hanti : AntitoneOn ψ (Icc g p.G) :=
      antitoneOn_of_deriv_nonpos (convex_Icc g p.G)
        (fun u hu => (hψ u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hψ u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          have hm := hg_sub (interior_subset hu)
          rw [(hψ u (interior_subset hu)).deriv]
          have := mul_nonneg (hspd u hm).le (sub_nonneg.mpr (htan u hm).2)
          linarith)
    have hle := hanti ⟨le_rfl, hg.2.le⟩ ⟨hg.2.le, le_rfl⟩ hg.2.le
    change hi * (p.v p.G - p.v p.G) - det2 (p.s.rail (-1) p.G - p.bot) v ≤
        hi * (p.v p.G - p.v g) - det2 (p.s.rail (-1) g - p.bot) v at hle
    have hzero : det2 (p.s.rail (-1) p.G - p.bot) v = 0 := by
      unfold Plan.bot det2; simp
    rw [hzero, sub_self, mul_zero, sub_zero] at hle
    linarith

/-- 辅助：沿下轨单调性导出弦长下界 `0.95 * (p.v p.G - p.v g) ≤ ‖p.s.rail (-1) g - p.bot‖`。 -/
lemma lower_chord_ge_095_arc (p : Plan) {g : ℝ} (hg : g ∈ Ico gNear p.G) :
    0.95 * (p.v p.G - p.v g) ≤ ‖p.s.rail (-1) g - p.bot‖ := by
  have hsub_s : ∀ u ∈ Icc gNear p.G, u ∈ Ioo p.s.lo p.s.hi := fun u hu =>
    valid ⟨(gNear_mem_times p).1.trans hu.1, hu.2.trans (DT.Radial21.goodG p).1.2⟩
  have hg₀ : -p.X ∈ Icc p.s.lo p.s.hi := Ioo_subset_Icc_self (valid (entry p))
  let dir : P := unitVec (-0.903 - Real.pi / 2)
  have hdir_norm : ‖dir‖ = 1 := norm_unitVec_eq_one _
  let ψ : ℝ → ℝ := fun t => ⟪p.s.rail (-1) t - p.bot, dir⟫ - 0.95 * (p.v p.G - p.v t)
  have hg_sub : Icc g p.G ⊆ Icc gNear p.G := Icc_subset_Icc hg.1 le_rfl
  have hψ : ∀ u ∈ Icc g p.G,
      HasDerivAt ψ (-(p.s.speed (-1) u * (⟪-p.s.tangent (-1) u, dir⟫ - 0.95))) u := by
    intro u hu
    have hm := hg_sub hu
    have hr := (p.s.hasDerivAt_rail (σ := -1) (by norm_num) (Ioo_subset_Icc_self (hsub_s u hm))).sub_const p.bot
    have h1 := hr.inner ℝ (hasDerivAt_const u dir)
    have h2 : HasDerivAt (fun t => 0.95 * (p.v p.G - p.v t)) (-(0.95 * p.s.speed (-1) u)) u := by
      have hv : HasDerivAt p.v (p.s.speed (-1) u) u := by
        unfold Plan.v labelBot
        exact p.s.hasDerivAt_arcLen (σ := -1) hg₀ (hsub_s u hm)
      have hv' : HasDerivAt (fun t => p.v p.G - p.v t) (-(p.s.speed (-1) u)) u := by
        simpa [sub_eq_add_neg] using hv.neg.const_add (p.v p.G)
      convert hv'.const_mul (0.95 : ℝ) using 1; ring
    convert h1.sub h2 using 1
    simp only [inner_zero_right, real_inner_smul_left, inner_neg_left]
    ring
  have hanti : AntitoneOn ψ (Icc g p.G) :=
    antitoneOn_of_deriv_nonpos (convex_Icc g p.G)
      (fun u hu => (hψ u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hψ u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        have hm := hg_sub (interior_subset hu)
        rw [(hψ u (interior_subset hu)).deriv]
        have hspd : 0 < p.s.speed (-1) u := p.s.speed_pos (by norm_num) (Ioo_subset_Icc_self (hsub_s u hm))
        have hdot : 0.95 ≤ ⟪-p.s.tangent (-1) u, dir⟫ := by
          rw [inner_back_back]
          have hang := lowerNear_angle_bounds p hm
          have hcos := one_sub_sq_div_two_le_cos ((u - Real.arcsin (p.s.x u)) - (-0.903))
          nlinarith [hang.1, hang.2]
        have := mul_nonneg hspd.le (sub_nonneg.mpr hdot)
        linarith)
  have hle := hanti ⟨le_rfl, hg.2.le⟩ ⟨hg.2.le, le_rfl⟩ hg.2.le
  change ⟪p.s.rail (-1) p.G - p.bot, dir⟫ - 0.95 * (p.v p.G - p.v p.G) ≤
      ⟪p.s.rail (-1) g - p.bot, dir⟫ - 0.95 * (p.v p.G - p.v g) at hle
  have hz : p.s.rail (-1) p.G - p.bot = 0 := by unfold Plan.bot; simp
  rw [hz, inner_zero_left, sub_self, mul_zero, sub_zero] at hle
  have hcs : ⟪p.s.rail (-1) g - p.bot, dir⟫ ≤ ‖p.s.rail (-1) g - p.bot‖ := by
    calc ⟪p.s.rail (-1) g - p.bot, dir⟫
        ≤ ‖p.s.rail (-1) g - p.bot‖ * ‖dir‖ := real_inner_le_norm _ _
      _ = ‖p.s.rail (-1) g - p.bot‖ := by rw [hdir_norm, mul_one]
  linarith

/-- 核心可迁移模板（第 0 层坐标）：任意挡点集 `W0` 包含角点 `p.bot` 与沿 `-0.938` 收缩的保护射线
    （首半径 `w0 ≥ 0.0099`），则在全部 `Ico gNear p.G × Ioc p.low (p.low + dθNear)`（任意尺度比）
    上严格给出 `Four W0 (p.s.rail (-1) g) (switchArcPt p.O p.R θ)`。 -/
theorem lower_turn_near_four_of_ray (p : Plan) {W0 : Set P} {w0 g θ : ℝ}
    (hB : p.bot ∈ W0)
    (hray : ∀ i : ℕ, guardRayPt p.bot (-0.938) w0 1.18 i ∈ W0)
    (hw0 : (0.00991 : ℝ) ≤ w0)
    (hg : g ∈ Ico gNear p.G)
    (hθ : θ ∈ Ioc p.low (p.low + dθNear)) :
    Four W0 (p.s.rail (-1) g) (switchArcPt p.O p.R θ) := by
  have hg_icc : g ∈ Icc gNear p.G := ⟨hg.1, hg.2.le⟩
  have hsub_s : ∀ u ∈ Icc gNear p.G, u ∈ Ioo p.s.lo p.s.hi := fun u hu =>
    valid ⟨(gNear_mem_times p).1.trans hu.1, hu.2.trans (DT.Radial21.goodG p).1.2⟩
  have hg₀ : -p.X ∈ Icc p.s.lo p.s.hi := Ioo_subset_Icc_self (valid (entry p))
  -- 弧长参数 `s = v(G) - v(g) > 0`, `t = R * (θ - low) > 0`
  set s : ℝ := p.v p.G - p.v g
  set t : ℝ := p.R * (θ - p.low)
  have hv_hd : ∀ u ∈ Icc gNear p.G, HasDerivAt p.v (p.s.speed (-1) u) u := fun u hu => by
    unfold Plan.v labelBot
    exact p.s.hasDerivAt_arcLen (σ := -1) hg₀ (hsub_s u hu)
  have hs_pos : 0 < s := by
    have hsm : StrictMonoOn p.v (Icc g p.G) :=
      strictMonoOn_of_deriv_pos (convex_Icc g p.G)
        (fun u hu => (hv_hd u (Icc_subset_Icc hg.1 le_rfl hu)).continuousAt.continuousWithinAt)
        (fun u hu => by
          have hm := Icc_subset_Icc hg.1 le_rfl (interior_subset hu)
          rw [(hv_hd u hm).deriv]
          exact p.s.speed_pos (by norm_num) (Ioo_subset_Icc_self (hsub_s u hm)))
    exact sub_pos.mpr (hsm ⟨le_rfl, hg.2.le⟩ ⟨hg.2.le, le_rfl⟩ hg.2)
  have hδ_pos : 0 < θ - p.low := sub_pos.mpr hθ.1
  have hδ_hi : θ - p.low ≤ dθNear := by linarith [hθ.2]
  have ht_pos : 0 < t := mul_pos p.rpos hδ_pos
  have hs_le : s ≤ 0.04501 := by
    have hmono : MonotoneOn p.v (Icc gNear p.G) :=
      monotoneOn_of_deriv_nonneg (convex_Icc gNear p.G)
        (fun u hu => (hv_hd u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hv_hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          have hm := interior_subset hu
          rw [(hv_hd u hm).deriv]
          exact (p.s.speed_pos (by norm_num) (Ioo_subset_Icc_self (hsub_s u hm))).le)
    have hvg := hmono ⟨le_rfl, (gNear_lt_G p).le⟩ hg_icc hg.1
    linarith [lowerNear_arc_le p]
  have ht_le : t ≤ 0.045 := by
    have : t ≤ p.R * dθNear := mul_le_mul_of_nonneg_left hδ_hi p.rpos.le
    exact this.trans (turnNear_arc_le p)
  have hfirst : 0.22 * max s t ≤ w0 := by
    have hm : max s t ≤ 0.04501 := max_le hs_le (by linarith)
    linarith
  -- 中点角与弦长因子
  set θm : ℝ := p.low + (θ - p.low) / 2
  set c_arc : ℝ := 2 * p.R * Real.sin ((θ - p.low) / 2)
  have hx_pos : 0 < (θ - p.low) / 2 := by linarith
  have hx_hi : (θ - p.low) / 2 ≤ 0.0375 := by unfold dθNear at hδ_hi; linarith
  obtain ⟨hsinc_lo, hsinc_hi⟩ := sin_div_bounds hx_pos
  have hc_eq : c_arc = (Real.sin ((θ - p.low) / 2) / ((θ - p.low) / 2)) * t := by
    dsimp [c_arc, t]; field_simp [hx_pos.ne']
  have hc_pos : 0 < c_arc := by
    rw [hc_eq]
    exact mul_pos (by nlinarith) ht_pos
  have hc_le_t : c_arc ≤ t := by
    rw [hc_eq]
    exact mul_le_of_le_one_left ht_pos.le hsinc_hi
  have hlow_b := turnNear_low_bounds p
  have hθm_lo : (-0.997 : ℝ) ≤ θm := by dsimp [θm]; linarith [hlow_b.1]
  have hθm_hi : θm ≤ (-0.9575 : ℝ) := by dsimp [θm]; linarith [hlow_b.2, hx_hi]
  -- 验证 `det2 (-tangent u) (midTan θm) ∈ (0, 0.2]`
  have hdet_tan : ∀ u ∈ Icc gNear p.G,
      0.02 ≤ det2 (-p.s.tangent (-1) u) (midTan θm) ∧
      det2 (-p.s.tangent (-1) u) (midTan θm) ≤ 0.2 := by
    intro u hu
    rw [det2_back_midTan]
    have hang := lowerNear_angle_bounds p hu
    set d := (u - Real.arcsin (p.s.x u)) - θm
    have hd_lo : 0.0245 ≤ d := by dsimp [d]; linarith [hang.1, hθm_hi]
    have hd_hi : d ≤ 0.124 := by dsimp [d]; linarith [hang.2, hθm_lo]
    have hd_pos : 0 < d := by linarith
    constructor
    · have h1 := (sin_div_bounds hd_pos).1
      have : 0.99 * d ≤ Real.sin d := by
        rw [le_div_iff₀ hd_pos] at h1
        nlinarith
      linarith
    · exact (Real.sin_le hd_pos.le).trans (by linarith)
  obtain ⟨hdet_lo, hdet_hi⟩ := lower_det2_bounds_of_tangent p hg hdet_tan
  -- 验证 `0.9 * s ≤ det2 (rail (-1) g - bot) (unitVec (-0.938))`
  have hpe : 0.9 * s ≤ det2 (p.s.rail (-1) g - p.bot) (unitVec (-0.938)) := by
    have htan_e : ∀ u ∈ Icc gNear p.G,
        0.9 ≤ det2 (-p.s.tangent (-1) u) (unitVec (-0.938)) ∧
        det2 (-p.s.tangent (-1) u) (unitVec (-0.938)) ≤ 1 := by
      intro u hu
      rw [det2_back_unitVec]
      have hang := lowerNear_angle_bounds p hu
      have hcos := one_sub_sq_div_two_le_cos ((u - Real.arcsin (p.s.x u)) - (-0.938))
      exact ⟨by nlinarith [hang.1, hang.2], Real.cos_le_one _⟩
    exact (lower_det2_bounds_of_tangent p hg htan_e).1
  -- 验证 `0.9 * t ≤ det2 (unitVec (-0.938)) (switchArcPt O R θ - bot)`
  have heq : 0.9 * t ≤ det2 (unitVec (-0.938)) (switchArcPt p.O p.R θ - p.bot) := by
    rw [switchArc_sub_bot_eq]
    have hlin : det2 (unitVec (-0.938)) (c_arc • midTan θm) =
        c_arc * det2 (unitVec (-0.938)) (midTan θm) := by
      unfold det2; simp only [PiLp.smul_apply, smul_eq_mul]; ring
    rw [hlin, det2_unitVec_midTan, hc_eq]
    have hcos : 0.99 ≤ Real.cos (θm - (-0.938)) := by
      have := one_sub_sq_div_two_le_cos (θm - (-0.938))
      nlinarith [hθm_lo, hθm_hi]
    have hsinc_ge : 0.99 ≤ Real.sin ((θ - p.low) / 2) / ((θ - p.low) / 2) := by
      nlinarith [hx_pos, hx_hi]
    have : 0.9 * t ≤ (Real.sin ((θ - p.low) / 2) / ((θ - p.low) / 2)) * t *
        Real.cos (θm - (-0.938)) := by
      nlinarith [ht_pos, hsinc_ge, hcos]
    exact this
  -- `turn p.bot p q = det2 (p - bot) (q - bot)`
  have hturn_eq : turn p.bot (p.s.rail (-1) g) (switchArcPt p.O p.R θ) =
      c_arc * det2 (p.s.rail (-1) g - p.bot) (midTan θm) := by
    have ht0 : turn p.bot (p.s.rail (-1) g) (switchArcPt p.O p.R θ) =
        det2 (p.s.rail (-1) g - p.bot) (switchArcPt p.O p.R θ - p.bot) := by
      unfold turn det2; simp only [PiLp.sub_apply]
    rw [ht0, switchArc_sub_bot_eq]
    unfold det2; simp only [PiLp.smul_apply, smul_eq_mul]; ring
  have hpq_pos : 0 < turn p.bot (p.s.rail (-1) g) (switchArcPt p.O p.R θ) := by
    rw [hturn_eq]
    exact mul_pos hc_pos (lt_of_lt_of_le (by positivity) hdet_lo)
  have hpq_hi : turn p.bot (p.s.rail (-1) g) (switchArcPt p.O p.R θ) ≤ 0.2 * s * t := by
    rw [hturn_eq]
    have h1 : det2 (p.s.rail (-1) g - p.bot) (midTan θm) ≤ 0.2 * s := hdet_hi
    have h2 : 0 ≤ det2 (p.s.rail (-1) g - p.bot) (midTan θm) :=
      le_trans (by positivity) hdet_lo
    nlinarith [hc_pos, hc_le_t, h1, h2]
  -- 弦长平方下界
  have np : 0.9 * s ^ 2 ≤ ‖p.s.rail (-1) g - p.bot‖ ^ 2 := by
    have hch := lower_chord_ge_095_arc p hg
    nlinarith [hs_pos]
  have nq : 0.9 * t ^ 2 ≤ ‖switchArcPt p.O p.R θ - p.bot‖ ^ 2 := by
    rw [switchArc_sub_bot_eq, norm_smul, Real.norm_of_nonneg hc_pos.le,
      norm_midTan, mul_one, hc_eq]
    have hsinc_ge : 0.99 ≤ Real.sin ((θ - p.low) / 2) / ((θ - p.low) / 2) := by
      nlinarith [hx_pos, hx_hi]
    nlinarith [ht_pos]
  exact corner_wedge_four hB hray hs_pos ht_pos hfirst (norm_unitVec_eq_one _)
    hpq_pos hpq_hi hpe heq np nq

/-- 多层可迁移模板：若第 `j` 层挡点集 `W` 含 `p.pt j p.bot` 与映射后的保护射线，
    则在全部 `Ico gNear p.G × Ioc p.low (p.low + dθNear)` 上得第 `j` 层 `Four`。 -/
theorem lower_turn_near_four_shift_of_ray (p : Plan) (j : ℕ) {W : Set P} {w0 g θ : ℝ}
    (hB : p.pt j p.bot ∈ W)
    (hray : ∀ i : ℕ, p.pt j (guardRayPt p.bot (-0.938) w0 1.18 i) ∈ W)
    (hw0 : (0.00991 : ℝ) ≤ w0)
    (hg : g ∈ Ico gNear p.G)
    (hθ : θ ∈ Ioc p.low (p.low + dθNear)) :
    Four W (p.pt j (p.s.rail (-1) g)) (p.pt j (switchArcPt p.O p.R θ)) := by
  let W0 : Set P := (simIter p.E p.k j) ⁻¹' W
  have h4 := lower_turn_near_four_of_ray p (W0 := W0) hB hray hw0 hg hθ
  have hshift := four_simIter (E := p.E) p.pars.hk_pos j h4
  exact four_mono (image_preimage_subset _ _) hshift

/-! ## 第五部分：基础守卫射线成员关系与 `0.00991 ≤ 0.02 * p.m / p.k^2` -/

lemma ru_guard_mem_K (p : Plan) (i : ℕ) :
    (guard (p.rep 1 p.botSite) 0.938 (0.02 * p.m / p.k) coeffU i).1 ∈ p.built.K :=
  DT.Lean23P.mem_built_K_of_head p
    (DT.Lean23P.outer_subset_head p (Or.inr (Or.inr ⟨i, rfl⟩)))

lemma rep1_bot_mem_K (p : Plan) : p.pt 1 p.bot ∈ p.built.K :=
  DT.Lean23P.mem_built_K_of_head p
    (DT.Lean23P.outer_subset_head p (Or.inr (Or.inl rfl)))

lemma rr0_mem_pool (p : Plan) {x : Site} (hx : x ∈ p.rr0) : x.1 ∈ p.pool := by
  left
  refine mem_iUnion.mpr ⟨0, ?_⟩
  exact ⟨x.1, ⟨x, Or.inr (Or.inl (Or.inr hx)), rfl⟩, rfl⟩

lemma rep_rr0_mem_pool (p : Plan) (n : ℕ) {x : Site} (hx : x ∈ p.rr0) :
    p.pt n x.1 ∈ p.pool :=
  DT.Lean23J.pt_mem_pool p n (rr0_mem_pool p hx)

lemma w_base_ge (p : Plan) : (0.00991 : ℝ) ≤ 0.02 * p.m / p.k ^ 2 := by
  have hm := (p.bounds (realized p)).ml
  have hk := p.width
  have hk_pos : 0 < p.k := p.pars.hk_pos
  rw [le_div_iff₀ (sq_pos_of_pos hk_pos)]
  nlinarith [hk.2, hk_pos]

/-! ## 第六部分：双非锚点近端 `Four` 实例化（第 0 层 `rb`、第 1 层 `ru`、第 `j ≥ 2` 层 `rr0`） -/

/-- 第 0 层（`W = p.built.K`，用 `p.rb`）：双非锚点开近端 `Four`。 -/
theorem lower_turn_near_four_K (p : Plan) {g θ : ℝ}
    (hg : g ∈ Ico gNear p.G) (hθ : θ ∈ Ioc p.low (p.low + dθNear)) :
    Four p.built.K (p.s.rail (-1) g) (switchArcPt p.O p.R θ) :=
  lower_turn_near_four_of_ray p
    (DT.Lean23P.bot_mem_K p)
    (fun i => DT.Lean23P.rb_guard_mem_K p i)
    (by norm_num) hg hθ

/-- 第 1 层（`W = p.built.K`，用 `p.ru`）：双非锚点开近端 `Four`。 -/
theorem rep1_lower_turn_near_four_K (p : Plan) {g θ : ℝ}
    (hg : g ∈ Ico gNear p.G) (hθ : θ ∈ Ioc p.low (p.low + dθNear)) :
    Four p.built.K (p.pt 1 (p.s.rail (-1) g)) (p.pt 1 (switchArcPt p.O p.R θ)) := by
  refine lower_turn_near_four_shift_of_ray p 1 (w0 := 0.02 * p.m / p.k ^ 2)
    (rep1_bot_mem_K p) ?_ (w_base_ge p) hg hθ
  intro i
  change simStep p.E p.k (guardRayPt p.bot (-0.938) (0.02 * p.m / p.k ^ 2) 1.18 i) ∈ p.built.K
  rw [simStep_guardRayPt, neg_neg]
  have hk_ne : p.k ≠ 0 := p.pars.hk_pos.ne'
  have hrad : p.k * (0.02 * p.m / p.k ^ 2) = 0.02 * p.m / p.k := by field_simp [hk_ne]
  rw [hrad]
  exact ru_guard_mem_K p i

/-- 第 `j ≥ 2` 层（`W = p.pool`，用平移后的 `p.rr0` 射线）：双非锚点开近端 `Four`。 -/
theorem rep_lower_turn_near_four_pool (p : Plan) {j : ℕ} (hj : 2 ≤ j) {g θ : ℝ}
    (hg : g ∈ Ico gNear p.G) (hθ : θ ∈ Ioc p.low (p.low + dθNear)) :
    Four p.pool (p.pt j (p.s.rail (-1) g)) (p.pt j (switchArcPt p.O p.R θ)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
  refine lower_turn_near_four_shift_of_ray p (n + 2) (w0 := 0.02 * p.m / p.k ^ 2) ?_ ?_ (w_base_ge p) hg hθ
  · change simIter p.E p.k (n + 2) p.bot ∈ p.pool
    rw [simIter_add]
    exact rep_rr0_mem_pool p n (Or.inl rfl)
  · intro i
    change simIter p.E p.k (n + 2) (guardRayPt p.bot (-0.938) (0.02 * p.m / p.k ^ 2) 1.18 i) ∈ p.pool
    rw [simIter_add, simIter_two_guardRayPt]
    have hk_ne : p.k ≠ 0 := p.pars.hk_pos.ne'
    have hrad : p.k ^ 2 * (0.02 * p.m / p.k ^ 2) = 0.02 * p.m := by field_simp [hk_ne]
    rw [hrad]
    exact rep_rr0_mem_pool p n (Or.inr ⟨i, rfl⟩)

/-- 第 `j ≥ 2` 层（`W = p.built.K` 推论）：双非锚点开近端 `Four`。 -/
theorem rep_lower_turn_near_four_K (p : Plan) {j : ℕ} (hj : 2 ≤ j) {g θ : ℝ}
    (hg : g ∈ Ico gNear p.G) (hθ : θ ∈ Ioc p.low (p.low + dθNear)) :
    Four p.built.K (p.pt j (p.s.rail (-1) g)) (p.pt j (switchArcPt p.O p.R θ)) :=
  four_mono (DT.Lean23J.pool_subset_K p) (rep_lower_turn_near_four_pool p hj hg hθ)

/-! ## 第七部分：一侧为锚点 + 完整闭合近端邻域 `Tiles` -/

lemma agrees_of_four' {D : RealConfigJointData} {W : Set P} {x y : Site}
    (h : Four W x.1 y.1) : Agrees D W x y :=
  DT.Lean23P.agrees_of_no_support (fun _ _ hs => excludes_four hs h)

lemma agrees_symm' {D : RealConfigJointData} {W : Set P} {x y : Site}
    (h : Agrees D W y x) : Agrees D W x y := by
  intro s v hsupp hlt
  have hlt' : |x.2 - y.2| > dist y.1 x.1 := by
    rw [abs_sub_comm, dist_comm]; exact hlt
  obtain ⟨hne, htag⟩ := h s v (DT.Lean23P.support_symm hsupp) hlt'
  exact ⟨hne.symm, rightTag_symm D y.1 x.1 htag⟩

lemma agrees_of_eq' {D : RealConfigJointData} {W : Set P} {x y : Site} (h : x = y) :
    Agrees D W x y := by
  subst h; exact DT.Lean23P.agrees_of_dist_ge (by simp)

/-- 一侧为锚点 `p.botSite` × 整段 `p.turn`（任意 `W`）。 -/
theorem tiles_botSite_turn_any (p : Plan) (W : Set P) :
    Tiles p.built W {p.botSite} p.turn := by
  intro x hx y hy
  rw [mem_singleton_iff] at hx; subst hx
  by_cases heq : y = p.botSite
  · exact agrees_of_eq' heq.symm
  · exact agrees_symm' (DT.Lean23P.turn_ne_botSite_botSite_tiles p W y ⟨hy, heq⟩ p.botSite rfl)

/-- 一侧为锚点：整段主下轨 `p.lower (-p.X)` × `{p.botSite}`（`W = p.built.K`）。 -/
theorem tiles_lower_primary_botSite_K (p : Plan) :
    Tiles p.built p.built.K (p.lower (-p.X)) {p.botSite} :=
  fun x hx y hy => agrees_symm' (DT.Lean23P.botSite_lower_tiles p y hy x hx)

lemma botSite_mem_pool (p : Plan) : p.bot ∈ p.pool := by
  left
  refine mem_iUnion.mpr ⟨0, ?_⟩
  exact ⟨p.bot, ⟨p.botSite, Or.inl (Or.inl (Or.inl (DT.Lean23P.botSite_mem_turn p))), rfl⟩, rfl⟩

lemma ground_turn_subset_pool (p : Plan) : ground p.turn ⊆ p.pool := by
  rintro _ ⟨x, hx, rfl⟩
  left
  refine mem_iUnion.mpr ⟨0, ?_⟩
  exact ⟨x.1, ⟨x, Or.inl (Or.inl (Or.inl hx)), rfl⟩, rfl⟩

/-- 任意层 `j : ℕ`：`{p.rep j p.botSite}` × `p.rep j '' p.turn`（`W = p.pool`）。 -/
theorem tiles_rep_botSite_turn_pool (p : Plan) (j : ℕ) :
    Tiles p.built p.pool {p.rep j p.botSite} (p.rep j '' p.turn) := by
  have h0 : Tiles p.built p.pool {p.botSite} p.turn := tiles_botSite_turn_any p p.pool
  have h := DT.Lean23J.tiles_rep_transfer_pool p j h0
    (by rintro _ ⟨x, hx, rfl⟩; rw [mem_singleton_iff] at hx; subst hx; exact botSite_mem_pool p)
    (ground_turn_subset_pool p)
  simpa [image_singleton] using h

/-- 任意层 `j ≥ 1`：`p.rep j '' p.lower p.H` × `{p.rep j p.botSite}`（`W = p.pool`）。 -/
theorem tiles_rep_lower_short_botSite_pool (p : Plan) {j : ℕ} (hj : 1 ≤ j) :
    Tiles p.built p.pool (p.rep j '' p.lower p.H) {p.rep j p.botSite} := by
  have hmem : p.botSite ∈ p.lower p.H := ⟨p.G, ⟨p.pars.hHG, le_rfl⟩, rfl⟩
  intro x hx y hy
  rw [mem_singleton_iff] at hy; subst hy
  exact DT.Lean23H.tiles_rep_lower_short_pool p hj x hx (p.rep j p.botSite) ⟨p.botSite, hmem, rfl⟩

/-- 主定理 1（第 0 层，`W = p.built.K`）：闭合近端 `lowerNear p × turnNear p` 完整 `Tiles`。 -/
theorem tiles_lower_turn_near_K (p : Plan) :
    Tiles p.built p.built.K (lowerNear p) (turnNear p) := by
  rintro _ ⟨g, hg, rfl⟩ _ ⟨θ, hθ, rfl⟩
  dsimp only
  by_cases hgG : g = p.G
  · subst hgG
    exact tiles_botSite_turn_any p p.built.K p.botSite rfl _
      (turnNear_subset_turn p ⟨θ, hθ, rfl⟩)
  · by_cases hθL : θ = p.low
    · subst hθL
      have hb : (switchArcPt p.O p.R p.low, switchArcLabel (p.v p.G) p.R p.G p.B p.low) = p.botSite := by
        apply Prod.ext
        · exact p.low_eq
        · change switchArcLabel (p.v p.G) p.R p.G p.B p.low = p.v p.G
          unfold switchArcLabel Plan.low; ring
      rw [hb]
      exact tiles_lower_primary_botSite_K p _ (lowerNear_subset_primary p ⟨g, hg, rfl⟩) p.botSite rfl
    · exact agrees_of_four'
        (lower_turn_near_four_K p ⟨hg.1, lt_of_le_of_ne hg.2 hgG⟩ ⟨lt_of_le_of_ne hθ.1 (Ne.symm hθL), hθ.2⟩)

/-- 主定理 2（第 1 层，`W = p.built.K`，用 `p.ru`）：闭合近端完整 `Tiles`。 -/
theorem tiles_rep1_lower_turn_near_K (p : Plan) :
    Tiles p.built p.built.K (p.rep 1 '' lowerNear p) (p.rep 1 '' turnNear p) := by
  rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩ _ ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
  dsimp only
  by_cases hgG : g = p.G
  · subst hgG
    exact DT.Lean23J.tiles_mono_W p (DT.Lean23J.pool_subset_K p)
      (tiles_rep_botSite_turn_pool p 1)
      (p.rep 1 p.botSite) rfl _ ⟨_, turnNear_subset_turn p ⟨θ, hθ, rfl⟩, rfl⟩
  · by_cases hθL : θ = p.low
    · subst hθL
      have hb : (switchArcPt p.O p.R p.low, switchArcLabel (p.v p.G) p.R p.G p.B p.low) = p.botSite := by
        apply Prod.ext
        · exact p.low_eq
        · change switchArcLabel (p.v p.G) p.R p.G p.B p.low = p.v p.G
          unfold switchArcLabel Plan.low; ring
      rw [hb]
      exact DT.Lean23J.tiles_mono_W p (DT.Lean23J.pool_subset_K p)
        (tiles_rep_lower_short_botSite_pool p (by decide))
        _ ⟨_, lowerNear_subset_short p ⟨g, hg, rfl⟩, rfl⟩ (p.rep 1 p.botSite) rfl
    · exact agrees_of_four'
        (rep1_lower_turn_near_four_K p ⟨hg.1, lt_of_le_of_ne hg.2 hgG⟩ ⟨lt_of_le_of_ne hθ.1 (Ne.symm hθL), hθ.2⟩)

/-- 主定理 3（任意第 `j ≥ 2` 层，`W = p.pool`，用平移后的 `p.rr0` 射线）：闭合近端完整 `Tiles`。 -/
theorem tiles_rep_lower_turn_near_pool (p : Plan) {j : ℕ} (hj : 2 ≤ j) :
    Tiles p.built p.pool (p.rep j '' lowerNear p) (p.rep j '' turnNear p) := by
  rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩ _ ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
  dsimp only
  by_cases hgG : g = p.G
  · subst hgG
    exact tiles_rep_botSite_turn_pool p j
      (p.rep j p.botSite) rfl _ ⟨_, turnNear_subset_turn p ⟨θ, hθ, rfl⟩, rfl⟩
  · by_cases hθL : θ = p.low
    · subst hθL
      have hb : (switchArcPt p.O p.R p.low, switchArcLabel (p.v p.G) p.R p.G p.B p.low) = p.botSite := by
        apply Prod.ext
        · exact p.low_eq
        · change switchArcLabel (p.v p.G) p.R p.G p.B p.low = p.v p.G
          unfold switchArcLabel Plan.low; ring
      rw [hb]
      exact tiles_rep_lower_short_botSite_pool p (by omega)
        _ ⟨_, lowerNear_subset_short p ⟨g, hg, rfl⟩, rfl⟩ (p.rep j p.botSite) rfl
    · exact agrees_of_four'
        (rep_lower_turn_near_four_pool p hj ⟨hg.1, lt_of_le_of_ne hg.2 hgG⟩ ⟨lt_of_le_of_ne hθ.1 (Ne.symm hθL), hθ.2⟩)

/-- 主定理 4（任意第 `j ≥ 2` 层，`W = p.built.K`）：闭合近端完整 `Tiles`。 -/
theorem tiles_rep_lower_turn_near_K (p : Plan) {j : ℕ} (hj : 2 ≤ j) :
    Tiles p.built p.built.K (p.rep j '' lowerNear p) (p.rep j '' turnNear p) :=
  DT.Lean23J.tiles_mono_W p (DT.Lean23J.pool_subset_K p) (tiles_rep_lower_turn_near_pool p hj)

/-! ## 公理核验 -/

#print axioms corner_wedge_four
#print axioms four_simStep
#print axioms four_simIter
#print axioms lower_turn_near_four_of_ray
#print axioms lower_turn_near_four_shift_of_ray
#print axioms lower_turn_near_four_K
#print axioms rep1_lower_turn_near_four_K
#print axioms rep_lower_turn_near_four_pool
#print axioms rep_lower_turn_near_four_K
#print axioms tiles_botSite_turn_any
#print axioms tiles_lower_primary_botSite_K
#print axioms tiles_rep_botSite_turn_pool
#print axioms tiles_rep_lower_short_botSite_pool
#print axioms tiles_lower_turn_near_K
#print axioms tiles_rep1_lower_turn_near_K
#print axioms tiles_rep_lower_turn_near_pool
#print axioms tiles_rep_lower_turn_near_K

end
end DT.Lean25L
