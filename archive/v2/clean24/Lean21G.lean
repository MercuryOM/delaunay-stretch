import Bounds20

/-!
# Lean21G：`p.poolBand (ground p.inner)` 的完整形式化证明

命名空间：`DT.Lean21G`
依赖：`import Bounds20`（导入 `Plan20`、`Lean20D`、`Lean20C`、`Lean20N`、`Lean20O`、`Joint19` 等）

## 证明思路

对于 `p : DT.Layer20.Plan` 与 `b : p.Bounds`，目标 `p.poolBand (ground p.inner)` 要求对
`p.inner = p.rw0 ∪ p.rp0 ∪ p.rr0 ∪ range p.extra` 的每个投影点 `z` 证明：
1. `1.35 * p.m ≤ dist p.E z`
2. `dist p.E z ≤ 987 * p.m`
3. `0 < z 0`
4. `1 < dist (0 : P) z`

核心技巧：
- 若 `1 < z 0`，则直接同时得到 `0 < z 0` 与 `1 < dist (0 : P) z`；
- 对任意保护射线 `ray q θ w σ`（`0 ≤ w`），所有点具有形式 `q.1 + t • unitVec θ`，`t ∈ [0, w]`：
  - `rw0`（基点 `W`，`θ = -0.054`）与 `rp0`（基点 `Y = S(T)`，`θ = -0.971`）：
    利用 `cos θ > 0`、`sin θ < 0`，通过纵坐标差直接给出下界（无需内积）！
    其中 `Y - E = k • conjY (T - E)` 消除相消。
  - `rr0`（基点 `S²(bot)`，`θ = -0.938`）：
    利用 `S²(bot) - E = k² • (bot - E)` 与第 0 换向圆精确关系
    `bot = O + R • unitVec (G - B)`（来自 `switch_entry_B_eq`），
    直接由 `b.ox, b.oy, b.rr` 与 `p.ideal` 导出的 `cos(G-B), sin(G-B)` 盒得到 `bot` 的 `1e-6` 级包围；
    再配合 `Lean20C.scale_tight_of_ideal` 的紧 `k` 界与 `⟪bot - E, unitVec(-0.938)⟫ ≥ 0`
    闭合最紧的 `1.35 * p.m ≤ dist p.E z`（实际约 `1.3539 * p.m`）。
- 对 6 个散点 `extra i = W + m • extraZ i`：直接由 `b.wx, b.wy, b.ex, b.ey, b.mm` 逐项验证。

全部定理**零 `sorry`、零 `admit`、零 `native_decide`、零额外公理**，且仅需 `b : p.Bounds`（无需 `a : p.Data`）。
-/

open Real Set Filter Topology Metric
open scoped RealInnerProductSpace Classical

namespace DT.Lean21G

noncomputable section

open DT DT.Layer20 DT.Path19 DT.Lean20M DT.Anchored19 DT.Lean13E DT.Lean20D DT.Turn

/-! ## 第一部分：通用几何与射线 `poolBand` 判别引理 -/

private lemma norm_sq_eq (v : P) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [norm2]; ring

private lemma dist_sq_eq (u v : P) : dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_eq]
  simp only [PiLp.sub_apply]

/-- 若 `1 < z 0`，则自动有 `0 < z 0` 且 `1 < dist (0 : P) z`。 -/
private lemma x_gt_one_imp_halfplane_and_out {z : P} (hz : 1 < z 0) :
    0 < z 0 ∧ 1 < dist (0 : P) z := by
  refine ⟨by linarith, ?_⟩
  rw [dist_zero_left]
  have hsq : 1 < ‖z‖ ^ 2 := by
    rw [norm_sq_eq]
    nlinarith [sq_nonneg (z 1)]
  nlinarith [norm_nonneg z]

/-- 射线 `ray q θ w σ` 的任意投影点均可写成 `q.1 + t • unitVec θ`，且 `0 ≤ t ≤ w`。 -/
private lemma mem_ground_ray_exists {q : Site} {θ w : ℝ} {σ : ℕ → ℝ}
    (hw : 0 ≤ w) {z : P} (hz : z ∈ ground (ray q θ w σ)) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ w ∧ z = q.1 + t • unitVec θ := by
  rcases hz with ⟨s, hs, rfl⟩
  rcases hs with rfl | ⟨i, rfl⟩
  · exact ⟨0, le_rfl, hw, by simp⟩
  · refine ⟨w * ((1.18 : ℝ) ^ i)⁻¹, ?_, ?_, rfl⟩
    · positivity
    · have hpow : (1 : ℝ) ≤ (1.18 : ℝ) ^ i := one_le_pow₀ (by norm_num)
      have hinv : ((1.18 : ℝ) ^ i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpow
      nlinarith

/-- 若 `0 ≤ w`、`cos θ > 0`、`sin θ < 0`，则验证射线满足 `poolBand` 仅需检查基点纵坐标下界、
    基点加 `w` 的距离上界，以及基点横坐标 `> 1`。 -/
private lemma poolBand_ray_of_y_lower (p : Plan) {q : Site} {θ w : ℝ} {σ : ℕ → ℝ}
    (hw : 0 ≤ w) (hcos : 0 < cos θ) (hsin : sin θ < 0)
    (hx : 1 < q.1 0)
    (hlo : 1.35 * p.m ≤ p.E 1 - q.1 1)
    (hhi : dist p.E q.1 + w ≤ 987 * p.m) :
    p.poolBand (ground (ray q θ w σ)) := by
  intro z hz
  obtain ⟨t, ht0, htw, rfl⟩ := mem_ground_ray_exists hw hz
  have hxz : 1 < (q.1 + t • unitVec θ) 0 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitVec_zero]
    nlinarith
  have hdist_lo : 1.35 * p.m ≤ dist p.E (q.1 + t • unitVec θ) := by
    have hdiff : 1.35 * p.m ≤ p.E 1 - (q.1 + t • unitVec θ) 1 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitVec_one]
      nlinarith
    have hsq : (1.35 * p.m) ^ 2 ≤ dist p.E (q.1 + t • unitVec θ) ^ 2 := by
      rw [dist_sq_eq]
      have hm_nn : 0 ≤ 1.35 * p.m := by
        change 0 ≤ 1.35 * dist p.Y p.W; positivity
      nlinarith [sq_nonneg (p.E 0 - (q.1 + t • unitVec θ) 0), hdiff]
    have hm_nn : 0 ≤ 1.35 * p.m := by
      change 0 ≤ 1.35 * dist p.Y p.W; positivity
    nlinarith [dist_nonneg (x := p.E) (y := q.1 + t • unitVec θ)]
  have hdist_hi : dist p.E (q.1 + t • unitVec θ) ≤ 987 * p.m := by
    have htri := dist_triangle p.E q.1 (q.1 + t • unitVec θ)
    have hstep : dist q.1 (q.1 + t • unitVec θ) = t := by
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_unitVec, mul_one,
        Real.norm_eq_abs, abs_of_nonneg ht0]
    linarith
  exact ⟨hdist_lo, hdist_hi, (x_gt_one_imp_halfplane_and_out hxz).1,
    (x_gt_one_imp_halfplane_and_out hxz).2⟩

/-- 若 `0 ≤ w`、`cos θ > 0`、`0 ≤ (q.1 0 - p.E 0) * cos θ + (q.1 1 - p.E 1) * sin θ`，
    则射线距 `p.E` 在基点处取最小，验证 `poolBand` 仅需检查基点 `dist p.E q.1` 下界、
    `dist p.E q.1 + w` 上界，以及 `1 < q.1 0`。 -/
private lemma poolBand_ray_of_dot_nonneg (p : Plan) {q : Site} {θ w : ℝ} {σ : ℕ → ℝ}
    (hw : 0 ≤ w) (hcos : 0 < cos θ)
    (hdot : 0 ≤ (q.1 0 - p.E 0) * cos θ + (q.1 1 - p.E 1) * sin θ)
    (hx : 1 < q.1 0)
    (hlo : 1.35 * p.m ≤ dist p.E q.1)
    (hhi : dist p.E q.1 + w ≤ 987 * p.m) :
    p.poolBand (ground (ray q θ w σ)) := by
  intro z hz
  obtain ⟨t, ht0, htw, rfl⟩ := mem_ground_ray_exists hw hz
  have hxz : 1 < (q.1 + t • unitVec θ) 0 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitVec_zero]
    nlinarith
  have hdist_lo : 1.35 * p.m ≤ dist p.E (q.1 + t • unitVec θ) := by
    have hsq_eq : dist p.E (q.1 + t • unitVec θ) ^ 2 =
        dist p.E q.1 ^ 2 +
        2 * t * ((q.1 0 - p.E 0) * cos θ + (q.1 1 - p.E 1) * sin θ) +
        t ^ 2 * (cos θ ^ 2 + sin θ ^ 2) := by
      rw [dist_sq_eq, dist_sq_eq]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitVec_zero, unitVec_one]
      ring
    have hcs : cos θ ^ 2 + sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hsq : dist p.E q.1 ^ 2 ≤ dist p.E (q.1 + t • unitVec θ) ^ 2 := by
      rw [hsq_eq, hcs]
      nlinarith
    have hm_nn : 0 ≤ 1.35 * p.m := by linarith [dist_nonneg (x := p.Y) (y := p.W)]
    nlinarith [dist_nonneg (x := p.E) (y := q.1 + t • unitVec θ),
               dist_nonneg (x := p.E) (y := q.1)]
  have hdist_hi : dist p.E (q.1 + t • unitVec θ) ≤ 987 * p.m := by
    have htri := dist_triangle p.E q.1 (q.1 + t • unitVec θ)
    have hstep : dist q.1 (q.1 + t • unitVec θ) = t := by
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_unitVec, mul_one,
        Real.norm_eq_abs, abs_of_nonneg ht0]
    linarith
  exact ⟨hdist_lo, hdist_hi, (x_gt_one_imp_halfplane_and_out hxz).1,
    (x_gt_one_imp_halfplane_and_out hxz).2⟩

/-! ## 第二部分：精确粘合关系与 `p.bot` 有理包围盒 -/

variable (p : Plan)

/-- 精确粘合关系：`p.Y - p.E = p.k • conjY (p.T - p.E)`。 -/
theorem Y_sub_E_eq : p.Y - p.E = p.k • conjY (p.T - p.E) := by
  unfold Plan.Y simStep
  abel

/-- 精确二次粘合关系：`p.pt 2 p.bot - p.E = p.k ^ 2 • (p.bot - p.E)`。 -/
theorem rep2_bot_sub_E_eq : p.pt 2 p.bot - p.E = p.k ^ 2 • (p.bot - p.E) := by
  unfold Plan.pt simIter
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, simStep]
  have hconj : ∀ v : P, conjY (conjY v) = v := by
    intro v; apply PiLp.ext; intro i; fin_cases i <;> simp [conjY]
  have hsmul : ∀ (c : ℝ) (v : P), conjY (c • v) = c • conjY v := by
    intro c v; apply PiLp.ext; intro i; fin_cases i <;> simp [conjY]
  rw [add_sub_cancel_left, add_sub_cancel_left, hsmul, hconj, smul_smul, ← sq]

/-- 精确换向圆入点公式：`p.bot = p.O + p.R • unitVec (p.G - p.B)`。 -/
theorem bot_eq_O_add_R_unitVec : p.bot = p.O + p.R • unitVec (p.G - p.B) := by
  have d := ideal_domains p.ideal
  have hξG : p.s.x p.G ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
     le_of_lt d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hsinB : sin p.B ≠ 0 := p.pars.hsinB_pos.ne'
  unfold Plan.bot Plan.O Plan.R swO swR
  rw [p.s.rail_bot_eq_stripBot, p.s.rail_top_eq_stripTop]
  exact (switch_entry_B_eq hsinB hξG).symm

/-- `cos (G - B)`、`sin (G - B)` 与 `p.bot` 的精确有理包围盒。 -/
def cosGmBBox : QBox := ⟨543528875 / 10 ^ 9, 543528921 / 10 ^ 9⟩
def sinGmBBox : QBox := ⟨-839390493 / 10 ^ 9, -839390440 / 10 ^ 9⟩
def bot0Box : QBox := ⟨83043336 / 10 ^ 8, 83043416 / 10 ^ 8⟩
def bot1Box : QBox := ⟨-81783755 / 10 ^ 8, -81783689 / 10 ^ 8⟩

/-- 仅从 `b : p.Bounds`（结合 `p.ideal` 自带的 `G, B` 紧盒）导出 `p.bot` 两分量的 `1e-6` 级包围盒。 -/
theorem bot_boxes_of_bounds (b : p.Bounds) :
    bot0Box.mem (p.bot 0) ∧ bot1Box.mem (p.bot 1) := by
  have d := ideal_domains p.ideal
  have hG : (-283907638 : ℝ) / 10 ^ 9 ≤ p.G ∧ p.G ≤ (-283907612 : ℝ) / 10 ^ 9 := by
    have h := d.1; unfold gTIv Iv.mem GGZ RTIGHTZ SR S at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hB : (712253153 : ℝ) / 10 ^ 9 ≤ p.B ∧ p.B ≤ (712253179 : ℝ) / 10 ^ 9 := by
    have h := d.2.1; unfold bTIv Iv.mem BBZ RTIGHTZ SR S at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hGmB : (-996160817 : ℝ) / 10 ^ 9 ≤ p.G - p.B ∧
      p.G - p.B ≤ (-996160765 : ℝ) / 10 ^ 9 :=
    ⟨by linarith [hG.1, hB.2], by linarith [hG.2, hB.1]⟩
  have hcGmB : cosGmBBox.mem (cos (p.G - p.B)) :=
    cos_mem_of_neg_Icc hGmB (by linarith [pi_gt_three]) (by norm_num)
      (by unfold DT.Lean18N.cosLo10'; norm_num)
      (by unfold DT.Lean18N.cosHi12' DT.Lean18N.cosLo10'; norm_num)
  have hsGmB : sinGmBBox.mem (sin (p.G - p.B)) :=
    sin_mem_of_neg_Icc hGmB (by linarith [pi_gt_three]) (by norm_num)
      (by unfold DT.Lean18N.sinLo11'; norm_num)
      (by unfold DT.Lean18N.sinHi11'; norm_num)
  have hbot := bot_eq_O_add_R_unitVec p
  have hbot0 : p.bot 0 = p.O 0 + p.R * cos (p.G - p.B) := by
    rw [hbot]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitVec_zero]
  have hbot1 : p.bot 1 = p.O 1 + p.R * sin (p.G - p.B) := by
    rw [hbot]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitVec_one]
  refine ⟨?_, ?_⟩
  · rw [hbot0]
    have hm := QBox.mem_mulNN b.rr hcGmB
      (by unfold rStarBox; norm_num) (by unfold cosGmBBox; norm_num)
    exact QBox.mem_mono (QBox.mem_add b.ox hm)
      (by unfold bot0Box QBox.add QBox.mulNN OStar0Box rStarBox cosGmBBox; norm_num)
      (by unfold bot0Box QBox.add QBox.mulNN OStar0Box rStarBox cosGmBBox; norm_num)
  · rw [hbot1]
    have hm := QBox.mem_mulNPNN hsGmB b.rr
      (by unfold sinGmBBox; norm_num) (by unfold rStarBox; norm_num)
    rw [mul_comm] at hm
    exact QBox.mem_mono (QBox.mem_add b.oy hm)
      (by unfold bot1Box QBox.add QBox.mulNPNN OStar1Box rStarBox sinGmBBox; norm_num)
      (by unfold bot1Box QBox.add QBox.mulNPNN OStar1Box rStarBox sinGmBBox; norm_num)

/-- `cos (-0.938) ∈ [0, 0.6]`。 -/
private lemma cos_neg_0938_mem : QBox.mem ⟨0, 6 / 10⟩ (cos (-0.938 : ℝ)) := by
  have hb := DT.Lean18N.cos_bounds_12 ((-938 : ℝ) / 1000)
  have heq : (-0.938 : ℝ) = (-938 : ℝ) / 1000 := by norm_num
  rw [heq]
  constructor
  · have h : (0 : ℝ) ≤ DT.Lean18N.cosLo10' ((-938 : ℝ) / 1000) := by
      unfold DT.Lean18N.cosLo10'; norm_num
    push_cast; linarith [hb.1]
  · have h : DT.Lean18N.cosHi12' ((-938 : ℝ) / 1000) ≤ (6 / 10 : ℝ) := by
      unfold DT.Lean18N.cosHi12' DT.Lean18N.cosLo10'; norm_num
    push_cast; linarith [hb.2]

/-- `sin (-0.938) ≤ -0.8`。 -/
private lemma sin_neg_0938_le : sin (-0.938 : ℝ) ≤ (-0.8 : ℝ) := by
  have hb := DT.Lean18N.sin_bounds_11_np (t := (-938 : ℝ) / 1000) (by norm_num)
  have heq : (-0.938 : ℝ) = (-938 : ℝ) / 1000 := by norm_num
  rw [heq]
  have h : DT.Lean18N.sinHi11' ((-938 : ℝ) / 1000) ≤ (-0.8 : ℝ) := by
    unfold DT.Lean18N.sinHi11'; norm_num
  linarith [hb.2]

/-! ## 第三部分：`rw0`、`rp0`、`rr0` 与 6 个散点 `extra` 的 `poolBand` 证明 -/

/-- `rw0`（含基点 `W` 的整条保护射线）满足 `p.poolBand`。 -/
theorem rw0_poolBand (b : p.Bounds) : p.poolBand (ground p.rw0) := by
  have hm_pos : 0 < p.m := lt_trans (by norm_num) b.ml
  have hcos : 0 < cos (-0.054 : ℝ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
  have hsin : sin (-0.054 : ℝ) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (by norm_num) (by linarith [pi_gt_three])
  have hW0 : (1.06042732 : ℝ) ≤ p.W 0 := by
    have h := b.wx.1; unfold W0Box at h; push_cast at h; linarith
  have hW0_hi : p.W 0 ≤ (1.06042777 : ℝ) := by
    have h := b.wx.2; unfold W0Box at h; push_cast at h; linarith
  have hW1_lo : (-0.10783167 : ℝ) ≤ p.W 1 := by
    have h := b.wy.1; unfold W1Box at h; push_cast at h; linarith
  have hW1_hi : p.W 1 ≤ (-0.10783133 : ℝ) := by
    have h := b.wy.2; unfold W1Box at h; push_cast at h; linarith
  have hE0_lo : (1.06117803 : ℝ) ≤ p.E 0 := by
    have h := b.ex.1; unfold E0Box at h; push_cast at h; linarith
  have hE0_hi : p.E 0 ≤ (1.06117858 : ℝ) := by
    have h := b.ex.2; unfold E0Box at h; push_cast at h; linarith
  have hE1_lo : (-0.10599023 : ℝ) ≤ p.E 1 := by
    have h := b.ey.1; unfold E1Box at h; push_cast at h; linarith
  have hE1_hi : p.E 1 ≤ (-0.10598971 : ℝ) := by
    have h := b.ey.2; unfold E1Box at h; push_cast at h; linarith
  have hm_lo : (0.00075836 : ℝ) ≤ p.m := by
    have h := b.mm.1; unfold mBox at h; push_cast at h; linarith
  have hm_hi : p.m ≤ (0.00075841 : ℝ) := by
    have h := b.mm.2; unfold mBox at h; push_cast at h; linarith
  have hlo : 1.35 * p.m ≤ p.E 1 - p.W 1 := by linarith
  have hdist_le : dist p.E p.W ≤ 3 * p.m := by
    have hsq : dist p.E p.W ^ 2 ≤ (3 * p.m) ^ 2 := by
      rw [dist_sq_eq]; nlinarith
    nlinarith [dist_nonneg (x := p.E) (y := p.W)]
  have hhi : dist p.E p.W + 0.381308 * p.m ≤ 987 * p.m := by linarith
  change p.poolBand (ground (ray p.exitSite (-0.054) (0.381308 * p.m) coeffW0))
  exact poolBand_ray_of_y_lower p (by linarith) hcos hsin
    (show 1 < p.W 0 by linarith) hlo hhi

/-- `rp0`（含基点 `Y = S(T)` 的整条保护射线）满足 `p.poolBand`。 -/
theorem rp0_poolBand (b : p.Bounds) : p.poolBand (ground p.rp0) := by
  have hm_pos : 0 < p.m := lt_trans (by norm_num) b.ml
  have hk_tight := DT.Lean20C.scale_tight_of_ideal p.ideal
  have hk_lo : (0.037042626 : ℝ) < p.k := hk_tight.1
  have hk_hi : p.k < (0.037042637 : ℝ) := hk_tight.2
  have hcos : 0 < cos (-0.971 : ℝ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
  have hsin : sin (-0.971 : ℝ) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (by norm_num) (by linarith [pi_gt_three])
  have hT0_lo : (1.04694035 : ℝ) ≤ p.T 0 := by
    have h := b.tx.1; unfold T0Box at h; push_cast at h; linarith
  have hT0_hi : p.T 0 ≤ (1.04694078 : ℝ) := by
    have h := b.tx.2; unfold T0Box at h; push_cast at h; linarith
  have hT1_lo : (-0.07584167 : ℝ) ≤ p.T 1 := by
    have h := b.ty.1; unfold T1Box at h; push_cast at h; linarith
  have hT1_hi : p.T 1 ≤ (-0.07584136 : ℝ) := by
    have h := b.ty.2; unfold T1Box at h; push_cast at h; linarith
  have hE0_lo : (1.06117803 : ℝ) ≤ p.E 0 := by
    have h := b.ex.1; unfold E0Box at h; push_cast at h; linarith
  have hE0_hi : p.E 0 ≤ (1.06117858 : ℝ) := by
    have h := b.ex.2; unfold E0Box at h; push_cast at h; linarith
  have hE1_lo : (-0.10599023 : ℝ) ≤ p.E 1 := by
    have h := b.ey.1; unfold E1Box at h; push_cast at h; linarith
  have hE1_hi : p.E 1 ≤ (-0.10598971 : ℝ) := by
    have h := b.ey.2; unfold E1Box at h; push_cast at h; linarith
  have hm_lo : (0.00075836 : ℝ) ≤ p.m := by
    have h := b.mm.1; unfold mBox at h; push_cast at h; linarith
  have hm_hi : p.m ≤ (0.00075841 : ℝ) := by
    have h := b.mm.2; unfold mBox at h; push_cast at h; linarith
  have hbase : (p.rep 1 p.topSite).1 = p.Y := rfl
  have hYE := Y_sub_E_eq p
  have hYE0 : p.Y 0 - p.E 0 = p.k * (p.T 0 - p.E 0) := by
    have h := congrArg (fun v : P => v 0) hYE
    simpa [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, conjY_apply_zero] using h
  have hYE1 : p.Y 1 - p.E 1 = -p.k * (p.T 1 - p.E 1) := by
    have h := congrArg (fun v : P => v 1) hYE
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, conjY_apply_one] at h
    linarith
  have hx : 1 < p.Y 0 := by nlinarith
  have hlo : 1.35 * p.m ≤ p.E 1 - p.Y 1 := by nlinarith
  have hdist_le : dist p.E p.Y ≤ 3 * p.m := by
    have hsq_TE : (p.T 0 - p.E 0) ^ 2 + (p.T 1 - p.E 1) ^ 2 ≤ (0.04 : ℝ) ^ 2 := by
      have h0 : (p.T 0 - p.E 0) ^ 2 ≤ (0.02 : ℝ) ^ 2 := by nlinarith only [hT0_lo, hT0_hi, hE0_lo, hE0_hi]
      have h1 : (p.T 1 - p.E 1) ^ 2 ≤ (0.032 : ℝ) ^ 2 := by nlinarith only [hT1_lo, hT1_hi, hE1_lo, hE1_hi]
      linarith
    have hk_sq : p.k ^ 2 ≤ (0.038 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hsq : dist p.E p.Y ^ 2 ≤ (3 * p.m) ^ 2 := by
      rw [dist_sq_eq,
        show p.E 0 - p.Y 0 = -(p.Y 0 - p.E 0) by ring,
        show p.E 1 - p.Y 1 = -(p.Y 1 - p.E 1) by ring,
        hYE0, hYE1]
      have hfac : (-(p.k * (p.T 0 - p.E 0))) ^ 2 + (-(-p.k * (p.T 1 - p.E 1))) ^ 2 =
          p.k ^ 2 * ((p.T 0 - p.E 0) ^ 2 + (p.T 1 - p.E 1) ^ 2) := by ring
      rw [hfac]
      have hprod : p.k ^ 2 * ((p.T 0 - p.E 0) ^ 2 + (p.T 1 - p.E 1) ^ 2) ≤
          (0.038 : ℝ) ^ 2 * (0.04 : ℝ) ^ 2 :=
        mul_le_mul hk_sq hsq_TE (by positivity) (by positivity)
      have hnum : (0.038 : ℝ) ^ 2 * (0.04 : ℝ) ^ 2 ≤ (3 * p.m) ^ 2 := by
        nlinarith only [hm_lo]
      exact hprod.trans hnum
    exact le_of_sq_le_sq hsq (by linarith)
  have hhi : dist p.E p.Y + 0.329266 * p.m ≤ 987 * p.m := by linarith
  change p.poolBand (ground (ray (p.rep 1 p.topSite) (-0.971) (0.329266 * p.m) coeffP0))
  exact poolBand_ray_of_y_lower p (by linarith) hcos hsin (by rwa [hbase])
    (by rwa [hbase]) (by rwa [hbase])

/-- `rr0`（含最紧基点 `S²(bot)` 的整条保护射线）满足 `p.poolBand`。
    基点距离 `E` 约为 `1.3539 * m`，用精确关系 `S²(bot) - E = k² • (bot - E)` 与
    `bot = O + R • unitVec (G - B)` 闭合。 -/
theorem rr0_poolBand (b : p.Bounds) : p.poolBand (ground p.rr0) := by
  have hm_pos : 0 < p.m := lt_trans (by norm_num) b.ml
  have hk_tight := DT.Lean20C.scale_tight_of_ideal p.ideal
  have hk_lo : (0.037042626 : ℝ) < p.k := hk_tight.1
  have hk_hi : p.k < (0.037042637 : ℝ) := hk_tight.2
  have hk_pos : 0 < p.k := by linarith
  have ⟨hbot0_mem, hbot1_mem⟩ := bot_boxes_of_bounds p b
  have hbot0_lo : (0.83043336 : ℝ) ≤ p.bot 0 := by
    have h := hbot0_mem.1; unfold bot0Box at h; push_cast at h; linarith
  have hbot0_hi : p.bot 0 ≤ (0.83043416 : ℝ) := by
    have h := hbot0_mem.2; unfold bot0Box at h; push_cast at h; linarith
  have hbot1_lo : (-0.81783755 : ℝ) ≤ p.bot 1 := by
    have h := hbot1_mem.1; unfold bot1Box at h; push_cast at h; linarith
  have hbot1_hi : p.bot 1 ≤ (-0.81783689 : ℝ) := by
    have h := hbot1_mem.2; unfold bot1Box at h; push_cast at h; linarith
  have hE0_lo : (1.06117803 : ℝ) ≤ p.E 0 := by
    have h := b.ex.1; unfold E0Box at h; push_cast at h; linarith
  have hE0_hi : p.E 0 ≤ (1.06117858 : ℝ) := by
    have h := b.ex.2; unfold E0Box at h; push_cast at h; linarith
  have hE1_lo : (-0.10599023 : ℝ) ≤ p.E 1 := by
    have h := b.ey.1; unfold E1Box at h; push_cast at h; linarith
  have hE1_hi : p.E 1 ≤ (-0.10598971 : ℝ) := by
    have h := b.ey.2; unfold E1Box at h; push_cast at h; linarith
  have hm_lo : (0.00075836 : ℝ) ≤ p.m := by
    have h := b.mm.1; unfold mBox at h; push_cast at h; linarith
  have hm_hi : p.m ≤ (0.00075841 : ℝ) := by
    have h := b.mm.2; unfold mBox at h; push_cast at h; linarith
  have hcos : 0 < cos (-0.938 : ℝ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
  have hcos_hi : cos (-0.938 : ℝ) ≤ (0.6 : ℝ) := by
    have h := cos_neg_0938_mem.2; push_cast at h; linarith
  have hsin_hi : sin (-0.938 : ℝ) ≤ (-0.8 : ℝ) := sin_neg_0938_le
  set Rpt : P := p.pt 2 p.bot
  have hbase : (p.rep 2 p.botSite).1 = Rpt := rfl
  have hRE := rep2_bot_sub_E_eq p
  have hRE0 : Rpt 0 - p.E 0 = p.k ^ 2 * (p.bot 0 - p.E 0) := by
    have h := congrArg (fun v : P => v 0) hRE
    simpa [Rpt, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using h
  have hRE1 : Rpt 1 - p.E 1 = p.k ^ 2 * (p.bot 1 - p.E 1) := by
    have h := congrArg (fun v : P => v 1) hRE
    simpa [Rpt, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using h
  have hdot_bot : 0 ≤ (p.bot 0 - p.E 0) * cos (-0.938 : ℝ) +
      (p.bot 1 - p.E 1) * sin (-0.938 : ℝ) := by
    have hdx_lo : (-0.24 : ℝ) ≤ p.bot 0 - p.E 0 := by linarith
    have hdy_hi : p.bot 1 - p.E 1 ≤ (-0.7 : ℝ) := by linarith
    have h1 : (-0.24 : ℝ) * (0.6 : ℝ) ≤ (p.bot 0 - p.E 0) * cos (-0.938 : ℝ) := by
      nlinarith
    have h2 : (-0.7 : ℝ) * (-0.8 : ℝ) ≤ (p.bot 1 - p.E 1) * sin (-0.938 : ℝ) := by
      nlinarith
    linarith
  have hdot : 0 ≤ (Rpt 0 - p.E 0) * cos (-0.938 : ℝ) +
      (Rpt 1 - p.E 1) * sin (-0.938 : ℝ) := by
    rw [hRE0, hRE1]
    have : p.k ^ 2 * (p.bot 0 - p.E 0) * cos (-0.938 : ℝ) +
        p.k ^ 2 * (p.bot 1 - p.E 1) * sin (-0.938 : ℝ) =
        p.k ^ 2 * ((p.bot 0 - p.E 0) * cos (-0.938 : ℝ) +
                   (p.bot 1 - p.E 1) * sin (-0.938 : ℝ)) := by ring
    rw [this]
    exact mul_nonneg (sq_nonneg p.k) hdot_bot
  have hk2_lo : (0.037042626 : ℝ) ^ 2 ≤ p.k ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hk_lo.le 2
  have hk2_hi : p.k ^ 2 ≤ (0.037042637 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hk_pos.le hk_hi.le 2
  have hx : 1 < Rpt 0 := by
    have hdx : (-0.24 : ℝ) ≤ p.bot 0 - p.E 0 := by linarith
    have hterm : p.k ^ 2 * (-0.24 : ℝ) ≤ p.k ^ 2 * (p.bot 0 - p.E 0) :=
      mul_le_mul_of_nonneg_left hdx (sq_nonneg p.k)
    have h1 : (0.037042637 : ℝ) ^ 2 * (-0.24 : ℝ) ≤ p.k ^ 2 * (-0.24 : ℝ) := by
      linarith
    linarith
  have hlo : 1.35 * p.m ≤ dist p.E Rpt := by
    have hdx_hi : p.bot 0 - p.E 0 ≤ (-0.230743 : ℝ) := by linarith
    have hdy_hi : p.bot 1 - p.E 1 ≤ (-0.711846 : ℝ) := by linarith
    have hsq_bot : (0.230743 : ℝ) ^ 2 + (0.711846 : ℝ) ^ 2 ≤
        (p.bot 0 - p.E 0) ^ 2 + (p.bot 1 - p.E 1) ^ 2 := by
      have h0 : (0.230743 : ℝ) ^ 2 ≤ (p.bot 0 - p.E 0) ^ 2 := by nlinarith
      have h1 : (0.711846 : ℝ) ^ 2 ≤ (p.bot 1 - p.E 1) ^ 2 := by nlinarith
      linarith
    have hk4_lo : (0.037042626 : ℝ) ^ 4 ≤ (p.k ^ 2) ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ (0.037042626 : ℝ) ^ 2) hk2_lo 2
      linarith [show ((0.037042626 : ℝ) ^ 2) ^ 2 = (0.037042626 : ℝ) ^ 4 by ring]
    have hsq_k : (1.35 * p.m) ^ 2 ≤
        (p.k ^ 2) ^ 2 * ((0.230743 : ℝ) ^ 2 + (0.711846 : ℝ) ^ 2) := by
      have h1 : (1.35 * p.m) ^ 2 ≤ (1.35 * (0.00075841 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h2 : (1.35 * (0.00075841 : ℝ)) ^ 2 ≤
          (0.037042626 : ℝ) ^ 4 * ((0.230743 : ℝ) ^ 2 + (0.711846 : ℝ) ^ 2) := by norm_num
      have h3 : (0.037042626 : ℝ) ^ 4 * ((0.230743 : ℝ) ^ 2 + (0.711846 : ℝ) ^ 2) ≤
          (p.k ^ 2) ^ 2 * ((0.230743 : ℝ) ^ 2 + (0.711846 : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hk4_lo (by norm_num)
      exact h1.trans (h2.trans h3)
    have hsq : (1.35 * p.m) ^ 2 ≤ dist p.E Rpt ^ 2 := by
      rw [dist_sq_eq,
        show p.E 0 - Rpt 0 = -(Rpt 0 - p.E 0) by ring,
        show p.E 1 - Rpt 1 = -(Rpt 1 - p.E 1) by ring,
        hRE0, hRE1]
      have hfac : (-(p.k ^ 2 * (p.bot 0 - p.E 0))) ^ 2 +
          (-(p.k ^ 2 * (p.bot 1 - p.E 1))) ^ 2 =
          (p.k ^ 2) ^ 2 * ((p.bot 0 - p.E 0) ^ 2 + (p.bot 1 - p.E 1) ^ 2) := by ring
      rw [hfac]
      exact hsq_k.trans (mul_le_mul_of_nonneg_left hsq_bot (sq_nonneg _))
    exact le_of_sq_le_sq hsq (dist_nonneg)
  have hdist_le : dist p.E Rpt ≤ 2 * p.m := by
    have hsq_bot : (p.bot 0 - p.E 0) ^ 2 + (p.bot 1 - p.E 1) ^ 2 ≤ 1 := by
      have h0 : (p.bot 0 - p.E 0) ^ 2 ≤ (0.24 : ℝ) ^ 2 := by nlinarith only [hbot0_lo, hbot0_hi, hE0_lo, hE0_hi]
      have h1 : (p.bot 1 - p.E 1) ^ 2 ≤ (0.72 : ℝ) ^ 2 := by nlinarith only [hbot1_lo, hbot1_hi, hE1_lo, hE1_hi]
      linarith
    have hk4_hi : (p.k ^ 2) ^ 2 ≤ (0.037042637 : ℝ) ^ 4 := by
      have := pow_le_pow_left₀ (sq_nonneg p.k) hk2_hi 2
      linarith [show ((0.037042637 : ℝ) ^ 2) ^ 2 = (0.037042637 : ℝ) ^ 4 by ring]
    have hsq : dist p.E Rpt ^ 2 ≤ (2 * p.m) ^ 2 := by
      rw [dist_sq_eq,
        show p.E 0 - Rpt 0 = -(Rpt 0 - p.E 0) by ring,
        show p.E 1 - Rpt 1 = -(Rpt 1 - p.E 1) by ring,
        hRE0, hRE1]
      have hfac : (-(p.k ^ 2 * (p.bot 0 - p.E 0))) ^ 2 +
          (-(p.k ^ 2 * (p.bot 1 - p.E 1))) ^ 2 =
          (p.k ^ 2) ^ 2 * ((p.bot 0 - p.E 0) ^ 2 + (p.bot 1 - p.E 1) ^ 2) := by ring
      rw [hfac]
      have h1 : (p.k ^ 2) ^ 2 * ((p.bot 0 - p.E 0) ^ 2 + (p.bot 1 - p.E 1) ^ 2) ≤
          (0.037042637 : ℝ) ^ 4 * 1 :=
        mul_le_mul hk4_hi hsq_bot (by positivity) (by norm_num)
      have h2 : (0.037042637 : ℝ) ^ 4 * 1 ≤ (2 * (0.00075836 : ℝ)) ^ 2 := by norm_num
      have h3 : (2 * (0.00075836 : ℝ)) ^ 2 ≤ (2 * p.m) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 2
      exact h1.trans (h2.trans h3)
    exact le_of_sq_le_sq hsq (by linarith)
  have hhi : dist p.E Rpt + 0.02 * p.m ≤ 987 * p.m := by linarith
  change p.poolBand (ground (ray (p.rep 2 p.botSite) (-0.938) (0.02 * p.m) coeffR0))
  exact poolBand_ray_of_dot_nonneg p (by linarith) hcos
    (by rwa [hbase]) (by rwa [hbase]) (by rwa [hbase]) (by rwa [hbase])

/-- 6 个辅助散点 `D00..D05`（`range p.extra`）满足 `p.poolBand`。 -/
theorem extra_poolBand (b : p.Bounds) : p.poolBand (ground (range p.extra)) := by
  have hm_pos : 0 < p.m := lt_trans (by norm_num) b.ml
  have hW0_lo : (1.06042732 : ℝ) ≤ p.W 0 := by
    have h := b.wx.1; unfold W0Box at h; push_cast at h; linarith
  have hW0_hi : p.W 0 ≤ (1.06042777 : ℝ) := by
    have h := b.wx.2; unfold W0Box at h; push_cast at h; linarith
  have hW1_lo : (-0.10783167 : ℝ) ≤ p.W 1 := by
    have h := b.wy.1; unfold W1Box at h; push_cast at h; linarith
  have hW1_hi : p.W 1 ≤ (-0.10783133 : ℝ) := by
    have h := b.wy.2; unfold W1Box at h; push_cast at h; linarith
  have hE0_lo : (1.06117803 : ℝ) ≤ p.E 0 := by
    have h := b.ex.1; unfold E0Box at h; push_cast at h; linarith
  have hE0_hi : p.E 0 ≤ (1.06117858 : ℝ) := by
    have h := b.ex.2; unfold E0Box at h; push_cast at h; linarith
  have hE1_lo : (-0.10599023 : ℝ) ≤ p.E 1 := by
    have h := b.ey.1; unfold E1Box at h; push_cast at h; linarith
  have hE1_hi : p.E 1 ≤ (-0.10598971 : ℝ) := by
    have h := b.ey.2; unfold E1Box at h; push_cast at h; linarith
  have hm_lo : (0.00075836 : ℝ) ≤ p.m := by
    have h := b.mm.1; unfold mBox at h; push_cast at h; linarith
  have hm_hi : p.m ≤ (0.00075841 : ℝ) := by
    have h := b.mm.2; unfold mBox at h; push_cast at h; linarith
  intro z hz
  rcases hz with ⟨s, ⟨i, rfl⟩, rfl⟩
  change 1.35 * p.m ≤ dist p.E (p.W + p.m • extraZ i) ∧
    dist p.E (p.W + p.m • extraZ i) ≤ 987 * p.m ∧
    0 < (p.W + p.m • extraZ i) 0 ∧ 1 < dist (0 : P) (p.W + p.m • extraZ i)
  have hx : 1 < (p.W + p.m • extraZ i) 0 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases i <;> simp [extraZ, vec2] <;> nlinarith
  have hlo : 1.35 * p.m ≤ dist p.E (p.W + p.m • extraZ i) := by
    have hsq : (1.35 * p.m) ^ 2 ≤ dist p.E (p.W + p.m • extraZ i) ^ 2 := by
      rw [dist_sq_eq]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      fin_cases i <;> simp [extraZ, vec2] <;> nlinarith
    nlinarith [dist_nonneg (x := p.E) (y := p.W + p.m • extraZ i)]
  have hhi : dist p.E (p.W + p.m • extraZ i) ≤ 987 * p.m := by
    have hsq : dist p.E (p.W + p.m • extraZ i) ^ 2 ≤ (987 * p.m) ^ 2 := by
      rw [dist_sq_eq]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      fin_cases i <;> simp [extraZ, vec2] <;> nlinarith
    nlinarith [dist_nonneg (x := p.E) (y := p.W + p.m • extraZ i)]
  exact ⟨hlo, hhi, (x_gt_one_imp_halfplane_and_out hx).1,
    (x_gt_one_imp_halfplane_and_out hx).2⟩

/-! ## 第四部分：主定理 `inner_poolBand` 与 `inner_poolBand_of_data` -/

/-- **G 组主定理**：仅需 `b : p.Bounds`，证明 `p.poolBand (ground p.inner)`。 -/
theorem inner_poolBand (b : p.Bounds) : p.poolBand (ground p.inner) := by
  intro z hz
  rcases hz with ⟨s, hs, rfl⟩
  rcases hs with ((hs | hs) | hs) | hs
  · exact rw0_poolBand p b s.1 ⟨s, hs, rfl⟩
  · exact rp0_poolBand p b s.1 ⟨s, hs, rfl⟩
  · exact rr0_poolBand p b s.1 ⟨s, hs, rfl⟩
  · exact extra_poolBand p b s.1 ⟨s, hs, rfl⟩

/-- 便捷版本：从 `a : p.Data` 推出 `p.poolBand (ground p.inner)`。 -/
theorem inner_poolBand_of_data (a : p.Data) : p.poolBand (ground p.inner) :=
  inner_poolBand p (p.bounds a)

/-! ## 第五部分：公理审计 -/

#print axioms Y_sub_E_eq
#print axioms rep2_bot_sub_E_eq
#print axioms bot_eq_O_add_R_unitVec
#print axioms bot_boxes_of_bounds
#print axioms rw0_poolBand
#print axioms rp0_poolBand
#print axioms rr0_poolBand
#print axioms extra_poolBand
#print axioms inner_poolBand
#print axioms inner_poolBand_of_data

end

end DT.Lean21G
