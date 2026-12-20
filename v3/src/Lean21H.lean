import Bounds20

/-!
# Lean21H：`FourGuards p.pool p.E p.m` 的无额外假设证明

命名空间：`DT.Lean21H`
输出目录：`scratch/Lean21H`

## 核心思路

`FourGuards p.pool p.E p.m` 要求四个半径与 `±0.0001 * m` 坐标盒（`m ≈ 0.0007584`，
容差约 `7.58e-8`）。直接相减 `W0Box - E0Box` 会引入约 `5e-7` 的误差（超出容差 6 倍以上）。
本模块利用精确相似关系与消去重写，仅从 `a : p.Data`（无需任何额外假设、无需 `p.Bounds`）
完整闭合全部四个守卫：

1. **北守卫 `north = p.pt 1 (W0:0)`**：
   使用 `p.W - p.E = p.k • conjY (p.s.rail 1 p.H - p.E)` 与 `p.m = p.k * dist p.T (p.s.rail 1 p.H)`，
   消去因子 `p.k`，直接得到
   `(p.W - p.E) / p.m = conjY (p.s.rail 1 p.H - p.E) / dist p.T (p.s.rail 1 p.H)`。
2. **东守卫 `east = p.pt 1 (p.extra 5).1`**：
   复用同一 `(p.W - p.E) / p.m` 紧包围与 `D05 = W + m • (6, 0.12)`。
3. **南守卫 `south = R0:0`**：
   利用 `p.pt 2 p.bot - p.E = p.k ^ 2 • (p.bot - p.E)` 与 `p.bot - p.T` 中 `s.O G` 的精确抵消
   `p.bot - p.T = 2 * s.r G * s.x G * (sin G, -cos G)`。
4. **附加守卫 `extra = (p.extra 2).1`**：
   `y/m` 分量的独立区间包围误差略超 `0.0001`（`0.0001071`）；
   记 `dx = T 0 - ptH 0 > 0`、`dy = ptH 1 - T 1 > 0`、`c = (k/(1+k)) * (T 1 - pbH 1) > 0`，
   则 `(W - E) 1 / m = -(dy + c) / sqrt(dx^2 + dy^2)`。
   将目标不等式平方化为二次式 `g(dx, dy, c) = (dy + c)^2 - A^2 (dx^2 + dy^2)`，
   利用区间上 `2 c - (A^2 - 1)(dy + dy₀) < 0` 直接以代数单调性证得
   `-1.6768 ≤ ((p.extra 2).1 - p.E) 1 / p.m ≤ -1.6766`。

零 `sorry`、零 `admit`、零 `native_decide`、零自定义公理。
-/

open Real Set Filter Topology DT DT.Layer20 DT.Path19 DT.Lean20M DT.Anchored19 DT.Lean13E
open scoped RealInnerProductSpace Classical

namespace DT.Lean21H

noncomputable section

open DT.Lean20D

/-! ## 1. `p.pool` 成员证明与 `Box` 通用构造器 -/

private lemma ground_mem {A : Part} {s : Site} (hs : s ∈ A) : s.1 ∈ ground A :=
  ⟨s, hs, rfl⟩

private lemma mem_pool_of_inner {p : Plan} (j : ℕ) {s : Site} (hs : s ∈ p.inner) :
    p.pt j s.1 ∈ p.pool := by
  left
  refine mem_iUnion.mpr ⟨j, ?_⟩
  exact ⟨s.1, ground_mem (Or.inr hs), rfl⟩

private lemma mem_pool_zero_of_inner {p : Plan} {s : Site} (hs : s ∈ p.inner) :
    s.1 ∈ p.pool := by
  simpa [Plan.pt, simIter_zero] using mem_pool_of_inner 0 hs

private lemma mem_guard_zero (q : Site) (θ w : ℝ) (σ : ℕ → ℝ) :
    Layer20.guard q θ w σ 0 ∈ ray q θ w σ :=
  Or.inr ⟨0, rfl⟩

private lemma guard_zero_fst (q : Site) (θ w : ℝ) (σ : ℕ → ℝ) :
    (Layer20.guard q θ w σ 0).1 = q.1 + w • unitVec θ := by
  unfold Layer20.guard guardRayPt
  simp

private lemma mem_pool_north (p : Plan) :
    p.pt 1 (p.W + (0.381308 * p.m) • unitVec (-0.054)) ∈ p.pool := by
  have hs : Layer20.guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 0 ∈ p.inner :=
    Or.inl (Or.inl (Or.inl (mem_guard_zero _ _ _ _)))
  have h := mem_pool_of_inner 1 hs
  rwa [guard_zero_fst] at h

private lemma mem_pool_east (p : Plan) :
    p.pt 1 (p.W + p.m • vec2 6 0.12) ∈ p.pool := by
  have hs : p.extra 5 ∈ p.inner := Or.inr ⟨5, rfl⟩
  have h := mem_pool_of_inner 1 hs
  simpa [Plan.extra, extraZ] using h

private lemma mem_pool_south (p : Plan) :
    p.pt 2 p.bot + (0.02 * p.m) • unitVec (-0.938) ∈ p.pool := by
  have hs : Layer20.guard (p.rep 2 p.botSite) (-0.938) (0.02 * p.m) coeffR0 0 ∈ p.inner :=
    Or.inl (Or.inr (mem_guard_zero _ _ _ _))
  have h := mem_pool_zero_of_inner hs
  rwa [guard_zero_fst] at h

private lemma mem_pool_extra (p : Plan) :
    p.W + p.m • vec2 2.59174 0.751475 ∈ p.pool := by
  have hs : p.extra 2 ∈ p.inner := Or.inr ⟨2, rfl⟩
  have h := mem_pool_zero_of_inner hs
  simpa [Plan.extra, extraZ] using h

private lemma box_of_ratio_bounds {K : Set P} {e z : P} {m tx ty tr xlo xhi ylo yhi : ℝ}
    (hm : 0 < m) (hz : z ∈ K) (hr : 0 ≤ tr)
    (hx : xlo ≤ (z - e) 0 / m ∧ (z - e) 0 / m ≤ xhi)
    (hy : ylo ≤ (z - e) 1 / m ∧ (z - e) 1 / m ≤ yhi)
    (hx_lo : tx - 0.0001 ≤ xlo) (hx_hi : xhi ≤ tx + 0.0001)
    (hy_lo : ty - 0.0001 ≤ ylo) (hy_hi : yhi ≤ ty + 0.0001)
    (hrad : max (xlo ^ 2) (xhi ^ 2) + max (ylo ^ 2) (yhi ^ 2) ≤ tr ^ 2) :
    Box K e m tx ty tr := by
  set ux := (z - e) 0 / m
  set uy := (z - e) 1 / m
  have hzx : (z - e) 0 = ux * m := (div_mul_cancel₀ ((z - e) 0) hm.ne').symm
  have hzy : (z - e) 1 = uy * m := (div_mul_cancel₀ ((z - e) 1) hm.ne').symm
  have hux2 : ux ^ 2 ≤ max (xlo ^ 2) (xhi ^ 2) := by
    by_cases h : 0 ≤ ux
    · exact le_trans (by nlinarith [hx.2]) (le_max_right _ _)
    · exact le_trans (by nlinarith [hx.1]) (le_max_left _ _)
  have huy2 : uy ^ 2 ≤ max (ylo ^ 2) (yhi ^ 2) := by
    by_cases h : 0 ≤ uy
    · exact le_trans (by nlinarith [hy.2]) (le_max_right _ _)
    · exact le_trans (by nlinarith [hy.1]) (le_max_left _ _)
  have hdist : dist z e ≤ tr * m := by
    have hsq : dist z e ^ 2 ≤ (tr * m) ^ 2 := by
      rw [dist_eq_norm, norm2, hzx, hzy]
      have : (ux * m) ^ 2 + (uy * m) ^ 2 = (ux ^ 2 + uy ^ 2) * m ^ 2 := by ring
      nlinarith [sq_nonneg m]
    nlinarith [dist_nonneg (x := z) (y := e), mul_nonneg hr hm.le]
  have habsx : |(z - e) 0 - tx * m| ≤ 0.0001 * m := by
    rw [hzx, abs_le]
    exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have habsy : |(z - e) 1 - ty * m| ≤ 0.0001 * m := by
    rw [hzy, abs_le]
    exact ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
  exact ⟨z, hz, hdist, habsx, habsy⟩

/-! ## 2. 精确消差恒等式与 `extra` 相关二次界 -/

private lemma simStep_sub_fix (E : P) (k : ℝ) (z : P) :
    simStep E k z - E = k • conjY (z - E) := by
  unfold simStep; abel

private lemma simIter_one_sub_fix (E : P) (k : ℝ) (z : P) :
    simIter E k 1 z - E = k • conjY (z - E) := by
  rw [simIter_succ, simIter_zero, simStep_sub_fix]

private lemma simIter_two_sub_fix (E : P) (k : ℝ) (z : P) :
    simIter E k 2 z - E = k ^ 2 • (z - E) := by
  rw [simIter_succ, simStep_sub_fix, simIter_one_sub_fix]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [conjY, pow_two] <;> ring

private lemma bot_sub_top_eq (s : StripData) (g : ℝ) (hx : s.x g ∈ Icc (-1 : ℝ) 1) :
    s.rail (-1) g 0 - s.rail 1 g 0 = 2 * s.r g * s.x g * sin g ∧
    s.rail (-1) g 1 - s.rail 1 g 1 = -2 * s.r g * s.x g * cos g := by
  have ht := rail_top_coords s g hx
  have hb := rail_bot_coords s g hx
  exact ⟨by linarith [ht.1, hb.1], by linarith [ht.2, hb.2]⟩

private lemma plan_m_eq_k_dist (p : Plan) :
    p.m = p.k * dist p.T (p.s.rail 1 p.H) :=
  (ideal_glue_and_width_eq p.ideal).2.2.2

private lemma plan_W_sub_E (p : Plan) :
    p.W - p.E = p.k • conjY (p.s.rail 1 p.H - p.E) := by
  have hpt : p.pt 1 (p.s.rail 1 p.H) = p.W := (ideal_glue_and_width_eq p.ideal).2.1
  rw [← hpt]
  exact simIter_one_sub_fix p.E p.k (p.s.rail 1 p.H)

private lemma plan_W_sub_E_div_m (p : Plan) :
    let d := dist p.T (p.s.rail 1 p.H)
    (p.W - p.E) 0 / p.m = (p.s.rail 1 p.H 0 - p.E 0) / d ∧
    (p.W - p.E) 1 / p.m = (p.E 1 - p.s.rail 1 p.H 1) / d := by
  intro d
  have hk : p.k ≠ 0 := p.pars.hk_pos.ne'
  have hW := plan_W_sub_E p
  have hm := plan_m_eq_k_dist p
  have h0 : (p.W - p.E) 0 = p.k * (p.s.rail 1 p.H 0 - p.E 0) := by
    have := congrArg (fun q : P => q 0) hW
    simpa [conjY] using this
  have h1 : (p.W - p.E) 1 = p.k * (p.E 1 - p.s.rail 1 p.H 1) := by
    have := congrArg (fun q : P => q 1) hW
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, conjY_apply_one] at this ⊢
    linarith
  constructor
  · rw [h0, hm]; change _ / (p.k * d) = _; rw [mul_div_mul_left _ _ hk]
  · rw [h1, hm]; change _ / (p.k * d) = _; rw [mul_div_mul_left _ _ hk]

private lemma extra_y_ratio_bounds {dx dy c d : ℝ}
    (hd_pos : 0 < d) (hd_sq : d ^ 2 = dx ^ 2 + dy ^ 2)
    (hdx_lo : (6029270 : ℝ) / 10 ^ 9 ≤ dx) (hdx_hi : dx ≤ (6030170 : ℝ) / 10 ^ 9)
    (hdy_lo : (19565000 : ℝ) / 10 ^ 9 ≤ dy) (hdy_hi : dy ≤ (19565650 : ℝ) / 10 ^ 9)
    (hc_lo : (30148428 : ℝ) / 10 ^ 9 ≤ c) (hc_hi : c ≤ (30148485 : ℝ) / 10 ^ 9) :
    (-1.6768 : ℝ) ≤ -(dy + c) / d + 0.751475 ∧
    -(dy + c) / d + 0.751475 ≤ (-1.6766 : ℝ) := by
  have hdyc_nn : 0 ≤ dy + c := by linarith
  constructor
  · have hsq : (dy + c) ^ 2 ≤ (2.428275 : ℝ) ^ 2 * (dx ^ 2 + dy ^ 2) := by
      let y0 : ℝ := 19565000 / 10 ^ 9
      let d0 : ℝ := 6029270 / 10 ^ 9
      let c1 : ℝ := 30148485 / 10 ^ 9
      have hdiff : ((dy + c) ^ 2 - (2.428275 : ℝ) ^ 2 * dy ^ 2) -
          ((y0 + c) ^ 2 - (2.428275 : ℝ) ^ 2 * y0 ^ 2) =
          (dy - y0) * (2 * c - ((2.428275 : ℝ) ^ 2 - 1) * (dy + y0)) := by ring
      have hneg : 2 * c - ((2.428275 : ℝ) ^ 2 - 1) * (dy + y0) ≤ 0 := by
        have hy_sum : (2 : ℝ) * y0 ≤ dy + y0 := by dsimp only [y0]; linarith
        have hcoef : (0 : ℝ) ≤ (2.428275 : ℝ) ^ 2 - 1 := by norm_num
        have hmul := mul_le_mul_of_nonneg_left hy_sum hcoef
        have hnum : 2 * c1 ≤ ((2.428275 : ℝ) ^ 2 - 1) * (2 * y0) := by
          dsimp only [y0, c1]; norm_num
        dsimp only [c1] at hnum; linarith
      have h1 : (dy + c) ^ 2 - (2.428275 : ℝ) ^ 2 * dy ^ 2 ≤
          (y0 + c) ^ 2 - (2.428275 : ℝ) ^ 2 * y0 ^ 2 := by
        have hp : (dy - y0) * (2 * c - ((2.428275 : ℝ) ^ 2 - 1) * (dy + y0)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by dsimp only [y0]; linarith) hneg
        linarith
      have h3 : (y0 + c) ^ 2 ≤ (y0 + c1) ^ 2 := by
        dsimp only [y0, c1] at *; nlinarith
      have h4 : d0 ^ 2 ≤ dx ^ 2 := by
        dsimp only [d0] at *; nlinarith
      have h5 : (y0 + c1) ^ 2 ≤ (2.428275 : ℝ) ^ 2 * (d0 ^ 2 + y0 ^ 2) := by
        dsimp only [y0, d0, c1]; norm_num
      have h4m : (2.428275 : ℝ) ^ 2 * d0 ^ 2 ≤ (2.428275 : ℝ) ^ 2 * dx ^ 2 :=
        mul_le_mul_of_nonneg_left h4 (sq_nonneg (2.428275 : ℝ))
      have h5' : (y0 + c1) ^ 2 - (2.428275 : ℝ) ^ 2 * y0 ^ 2 ≤ (2.428275 : ℝ) ^ 2 * d0 ^ 2 := by
        dsimp only [y0, d0, c1]; norm_num
      have hchain : (dy + c) ^ 2 - (2.428275 : ℝ) ^ 2 * dy ^ 2 ≤ (2.428275 : ℝ) ^ 2 * dx ^ 2 :=
        h1.trans ((sub_le_sub_right h3 _).trans (h5'.trans h4m))
      rw [mul_add]
      exact sub_le_iff_le_add.mp hchain
    have hlin : dy + c ≤ 2.428275 * d := by
      rw [← hd_sq] at hsq
      nlinarith [hdyc_nn, hd_pos]
    have hdiv : -2.428275 ≤ -(dy + c) / d := by
      rw [neg_div, neg_le_neg_iff, div_le_iff₀ hd_pos]
      exact hlin
    linarith
  · have hsq : (2.428075 : ℝ) ^ 2 * (dx ^ 2 + dy ^ 2) ≤ (dy + c) ^ 2 := by
      let y1 : ℝ := 19565650 / 10 ^ 9
      let d1 : ℝ := 6030170 / 10 ^ 9
      let c0 : ℝ := 30148428 / 10 ^ 9
      have hdiff : ((y1 + c) ^ 2 - (2.428075 : ℝ) ^ 2 * y1 ^ 2) -
          ((dy + c) ^ 2 - (2.428075 : ℝ) ^ 2 * dy ^ 2) =
          (y1 - dy) * (2 * c - ((2.428075 : ℝ) ^ 2 - 1) * (y1 + dy)) := by ring
      have hneg : 2 * c - ((2.428075 : ℝ) ^ 2 - 1) * (y1 + dy) ≤ 0 := by
        have hy_sum : (2 : ℝ) * (19565000 / 10 ^ 9) ≤ y1 + dy := by dsimp only [y1]; linarith
        have hcoef : (0 : ℝ) ≤ (2.428075 : ℝ) ^ 2 - 1 := by norm_num
        have hmul := mul_le_mul_of_nonneg_left hy_sum hcoef
        have hnum : 2 * ((30148485 : ℝ) / 10 ^ 9) ≤
            ((2.428075 : ℝ) ^ 2 - 1) * (2 * (19565000 / 10 ^ 9)) := by norm_num
        linarith
      have h1 : (y1 + c) ^ 2 - (2.428075 : ℝ) ^ 2 * y1 ^ 2 ≤
          (dy + c) ^ 2 - (2.428075 : ℝ) ^ 2 * dy ^ 2 := by
        have hp : (y1 - dy) * (2 * c - ((2.428075 : ℝ) ^ 2 - 1) * (y1 + dy)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by dsimp only [y1]; linarith) hneg
        linarith
      have h3 : (y1 + c0) ^ 2 ≤ (y1 + c) ^ 2 := by
        dsimp only [y1, c0] at *; nlinarith
      have h4 : dx ^ 2 ≤ d1 ^ 2 := by
        dsimp only [d1] at *; nlinarith
      have h5 : (2.428075 : ℝ) ^ 2 * (d1 ^ 2 + y1 ^ 2) ≤ (y1 + c0) ^ 2 := by
        dsimp only [y1, d1, c0]; norm_num
      have h4m : (2.428075 : ℝ) ^ 2 * dx ^ 2 ≤ (2.428075 : ℝ) ^ 2 * d1 ^ 2 :=
        mul_le_mul_of_nonneg_left h4 (sq_nonneg (2.428075 : ℝ))
      have h5' : (2.428075 : ℝ) ^ 2 * d1 ^ 2 ≤ (y1 + c0) ^ 2 - (2.428075 : ℝ) ^ 2 * y1 ^ 2 := by
        dsimp only [y1, d1, c0]; norm_num
      have hchain : (2.428075 : ℝ) ^ 2 * dx ^ 2 ≤ (dy + c) ^ 2 - (2.428075 : ℝ) ^ 2 * dy ^ 2 :=
        h4m.trans (h5'.trans ((sub_le_sub_right h3 _).trans h1))
      rw [mul_add]
      exact le_sub_iff_add_le.mp hchain
    have hlin : 2.428075 * d ≤ dy + c := by
      rw [← hd_sq] at hsq
      nlinarith [hdyc_nn, hd_pos]
    have hdiv : -(dy + c) / d ≤ -2.428075 := by
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ hd_pos]
      exact hlin
    linarith

/-! ## 3. 守卫射线方向角的有理包围（`Lean18N` Maclaurin） -/

private def cosW0Box : QBox := ⟨998542354 / 10 ^ 9, 998542355 / 10 ^ 9⟩
private def sinW0Box : QBox := ⟨-53973760 / 10 ^ 9, -53973759 / 10 ^ 9⟩
private def cosR0Box : QBox := ⟨591401959 / 10 ^ 9, 591401961 / 10 ^ 9⟩
private def sinR0Box : QBox := ⟨-806376923 / 10 ^ 9, -806376909 / 10 ^ 9⟩

private lemma guard_ray_trig_boxes :
    cosW0Box.mem (cos (-0.054)) ∧
    sinW0Box.mem (sin (-0.054)) ∧
    cosR0Box.mem (cos (-0.938)) ∧
    sinR0Box.mem (sin (-0.938)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := DT.Lean18N.cos_bounds_12 (-0.054)
    unfold DT.Lean18N.cosHi12' DT.Lean18N.cosLo10' at h
    exact ⟨by dsimp [QBox.mem, cosW0Box]; norm_num at h ⊢; linarith [h.1],
           by dsimp [QBox.mem, cosW0Box]; norm_num at h ⊢; linarith [h.2]⟩
  · have h := DT.Lean18N.sin_bounds_11_np (t := -0.054) (by norm_num)
    unfold DT.Lean18N.sinLo11' DT.Lean18N.sinHi11' at h
    exact ⟨by dsimp [QBox.mem, sinW0Box]; norm_num at h ⊢; linarith [h.1],
           by dsimp [QBox.mem, sinW0Box]; norm_num at h ⊢; linarith [h.2]⟩
  · have h := DT.Lean18N.cos_bounds_12 (-0.938)
    unfold DT.Lean18N.cosHi12' DT.Lean18N.cosLo10' at h
    exact ⟨by dsimp [QBox.mem, cosR0Box]; norm_num at h ⊢; linarith [h.1],
           by dsimp [QBox.mem, cosR0Box]; norm_num at h ⊢; linarith [h.2]⟩
  · have h := DT.Lean18N.sin_bounds_11_np (t := -0.938) (by norm_num)
    unfold DT.Lean18N.sinLo11' DT.Lean18N.sinHi11' at h
    exact ⟨by dsimp [QBox.mem, sinR0Box]; norm_num at h ⊢; linarith [h.1],
           by dsimp [QBox.mem, sinR0Box]; norm_num at h ⊢; linarith [h.2]⟩

/-! ## 4. 由 `p.Data` 导出紧中间量包围盒 -/

private def kTightBox : QBox := ⟨37042614 / 10 ^ 9, 37042648 / 10 ^ 9⟩
private def dxBox : QBox := ⟨6029270 / 10 ^ 9, 6030170 / 10 ^ 9⟩
private def dyBox : QBox := ⟨19565000 / 10 ^ 9, 19565650 / 10 ^ 9⟩
private def dBox : QBox := ⟨20472941 / 10 ^ 9, 20473828 / 10 ^ 9⟩
private def cBox : QBox := ⟨30148428 / 10 ^ 9, 30148485 / 10 ^ 9⟩
private def ET0Box : QBox := ⟨14237714 / 10 ^ 9, 14237760 / 10 ^ 9⟩
private def we0mBox : QBox := ⟨-9899863 / 10 ^ 7, -9898971 / 10 ^ 7⟩
private def we1mBox : QBox := ⟨-24282850 / 10 ^ 7, -24281452 / 10 ^ 7⟩
private def botE0Box : QBox := ⟨-230744613 / 10 ^ 9, -230744476 / 10 ^ 9⟩
private def botE1Box : QBox := ⟨-711847390 / 10 ^ 9, -711847089 / 10 ^ 9⟩

private def qNeg (b : QBox) : QBox := ⟨-b.hi, -b.lo⟩

private lemma qNeg_mem {b : QBox} {x : ℝ} (h : b.mem x) : (qNeg b).mem (-x) :=
  ⟨by dsimp [QBox.mem, qNeg]; push_cast; linarith [h.2],
   by dsimp [QBox.mem, qNeg]; push_cast; linarith [h.1]⟩

local syntax "qok" : tactic
macro_rules
  | `(tactic| qok) =>
    `(tactic| ((try simp only [QBox.add, QBox.sub, QBox.mulNN, QBox.mulNPNN, QBox.divPos,
        QBox.sqNN, QBox.sqNP, QBox.scalePos, QBox.oneSub, QBox.oneAdd, qNeg,
        cosGBox, sinGBox, xGBox, rGBox, T0Box, T1Box, ptH0Box, ptH1Box, pbH0Box, pbH1Box,
        cosW0Box, sinW0Box, cosR0Box, sinR0Box, kTightBox, dxBox, dyBox, dBox, cBox,
        ET0Box, we0mBox, we1mBox, botE0Box, botE1Box]) <;>
      norm_num))

private lemma core_boxes_of_data (p : Plan) (a : p.Data) :
    let ptH := p.s.rail 1 p.H
    let dx := p.T 0 - ptH 0
    let dy := ptH 1 - p.T 1
    let d := dist p.T ptH
    let c := (p.k / (1 + p.k)) * (p.T 1 - p.s.rail (-1) p.H 1)
    kTightBox.mem p.k ∧
    dxBox.mem dx ∧
    dyBox.mem dy ∧
    dBox.mem d ∧
    cBox.mem c ∧
    we0mBox.mem ((p.W - p.E) 0 / p.m) ∧
    we1mBox.mem ((p.W - p.E) 1 / p.m) ∧
    botE0Box.mem (p.bot 0 - p.E 0) ∧
    botE1Box.mem (p.bot 1 - p.E 1) ∧
    0 < p.m ∧
    0 < d := by
  have hk_pair := scale_box_from_ideal_and_r p.ideal a.rg a.rh
  have hkT : kTightBox.mem p.k := hk_pair.1
  have gb := geom_bounds_from_ideal_and_rO_k p.ideal a.rg a.rh a.gx a.gy a.hx a.hy hk_pair.2
  rcases gb with ⟨hT0, hT1, hptH0, hptH1, hpbH0, hpbH1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm_pos_lo, _, _, _, _, _, _, _⟩
  have tr := ideal_trig_and_x_boxes p.ideal
  rcases tr with ⟨hcosG, hsinG, _, _, _, _, _, _, hxG, _, _, _⟩
  have dom := ideal_domains p.ideal
  have hxG_in : p.s.x p.G ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [dom.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
     le_of_lt dom.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have pc := point_coords_of_ideal p.ideal
  have hE0_eq : p.E 0 = p.T 0 + (p.k / (1 - p.k)) * (p.T 0 - p.s.rail (-1) p.H 0) := pc.2.2.1
  have hE1_eq : p.E 1 = p.T 1 - (p.k / (1 + p.k)) * (p.T 1 - p.s.rail (-1) p.H 1) := pc.2.2.2
  have hm_pos : 0 < p.m := lt_trans (by norm_num) hm_pos_lo
  -- dx, dy, d
  have hdx : dxBox.mem (p.T 0 - p.s.rail 1 p.H 0) :=
    QBox.mem_mono (QBox.mem_sub hT0 hptH0) (by qok) (by qok)
  have hdy : dyBox.mem (p.s.rail 1 p.H 1 - p.T 1) :=
    QBox.mem_mono (QBox.mem_sub hptH1 hT1) (by qok) (by qok)
  have hd_sq : ((dxBox.sqNN).add (dyBox.sqNN)).mem (dist p.T (p.s.rail 1 p.H) ^ 2) := by
    have h := QBox.mem_add
      (QBox.mem_sqNN hdx (by qok))
      (QBox.mem_sqNN hdy (by qok))
    have heq : (p.T 0 - p.s.rail 1 p.H 0) ^ 2 + (p.s.rail 1 p.H 1 - p.T 1) ^ 2 =
        dist p.T (p.s.rail 1 p.H) ^ 2 := by
      rw [dist_eq_norm, norm2]
      simp only [PiLp.sub_apply]
      ring
    rwa [heq] at h
  have hd : dBox.mem (dist p.T (p.s.rail 1 p.H)) :=
    QBox.mem_of_sq_mem dist_nonneg hd_sq (by qok) (by qok) (by qok) (by qok)
  have hd_pos : 0 < dist p.T (p.s.rail 1 p.H) :=
    lt_of_lt_of_le (by qok) hd.1
  -- ET0, c = -ET1
  have hk_div_m := QBox.mem_divPos hkT (QBox.mem_oneSub hkT) (by qok) (by qok)
  have hk_div_p := QBox.mem_divPos hkT (QBox.mem_oneAdd hkT) (by qok) (by qok)
  have hET0_raw := QBox.mem_mulNN hk_div_m (QBox.mem_sub hT0 hpbH0) (by qok) (by qok)
  have hET0 : ET0Box.mem (p.E 0 - p.T 0) := by
    have heq : p.E 0 - p.T 0 = (p.k / (1 - p.k)) * (p.T 0 - p.s.rail (-1) p.H 0) := by
      linarith [hE0_eq]
    rw [heq]
    exact QBox.mem_mono hET0_raw (by qok) (by qok)
  have hc_raw := QBox.mem_mulNN hk_div_p (QBox.mem_sub hT1 hpbH1) (by qok) (by qok)
  have hc : cBox.mem ((p.k / (1 + p.k)) * (p.T 1 - p.s.rail (-1) p.H 1)) :=
    QBox.mem_mono hc_raw (by qok) (by qok)
  -- (W - E) / m
  have hWE := plan_W_sub_E_div_m p
  have hwe0 : we0mBox.mem ((p.W - p.E) 0 / p.m) := by
    rw [hWE.1]
    have hnum : (dxBox.add ET0Box).mem (p.E 0 - p.s.rail 1 p.H 0) := by
      have heq : (p.T 0 - p.s.rail 1 p.H 0) + (p.E 0 - p.T 0) = p.E 0 - p.s.rail 1 p.H 0 := by ring
      rw [← heq]; exact QBox.mem_add hdx hET0
    have hq := QBox.mem_divPos hnum hd (by qok) (by qok)
    have hneg := qNeg_mem hq
    have heq : -((p.E 0 - p.s.rail 1 p.H 0) / dist p.T (p.s.rail 1 p.H)) =
        (p.s.rail 1 p.H 0 - p.E 0) / dist p.T (p.s.rail 1 p.H) := by ring
    rw [heq] at hneg
    exact QBox.mem_mono hneg (by qok) (by qok)
  have hwe1 : we1mBox.mem ((p.W - p.E) 1 / p.m) := by
    rw [hWE.2]
    have hnum : (dyBox.add cBox).mem (p.s.rail 1 p.H 1 - p.E 1) := by
      have heq : (p.s.rail 1 p.H 1 - p.T 1) +
          (p.k / (1 + p.k)) * (p.T 1 - p.s.rail (-1) p.H 1) = p.s.rail 1 p.H 1 - p.E 1 := by
        linarith [hE1_eq]
      rw [← heq]; exact QBox.mem_add hdy hc
    have hq := QBox.mem_divPos hnum hd (by qok) (by qok)
    have hneg := qNeg_mem hq
    have heq : -((p.s.rail 1 p.H 1 - p.E 1) / dist p.T (p.s.rail 1 p.H)) =
        (p.E 1 - p.s.rail 1 p.H 1) / dist p.T (p.s.rail 1 p.H) := by ring
    rw [heq] at hneg
    exact QBox.mem_mono hneg (by qok) (by qok)
  -- bot - E via bot - T (cancels s.O G)
  have hbt := bot_sub_top_eq p.s p.G hxG_in
  have hrx := QBox.mem_mulNN a.rg hxG (by qok) (by qok)
  have h2rx : ((rGBox.mulNN xGBox).scalePos 2).mem (2 * p.s.r p.G * p.s.x p.G) := by
    have h := QBox.mem_scalePos (c := 2) (by norm_num) hrx
    rwa [show ((2 : ℚ) : ℝ) * (p.s.r p.G * p.s.x p.G) = 2 * p.s.r p.G * p.s.x p.G by norm_num; ring] at h
  have hbt0 : (sinGBox.mulNPNN ((rGBox.mulNN xGBox).scalePos 2)).mem (p.bot 0 - p.T 0) := by
    have h := QBox.mem_mulNPNN hsinG h2rx (by qok) (by qok)
    rw [mul_comm] at h
    exact (hbt.1.symm ▸ h)
  have hbotE0 : botE0Box.mem (p.bot 0 - p.E 0) := by
    have h := QBox.mem_sub hbt0 hET0
    have heq : (p.bot 0 - p.T 0) - (p.E 0 - p.T 0) = p.bot 0 - p.E 0 := by ring
    rw [heq] at h
    exact QBox.mem_mono h (by qok) (by qok)
  have hbt1_pos := QBox.mem_mulNN h2rx hcosG (by qok) (by qok)
  have hbt1 := qNeg_mem hbt1_pos
  have hbt1_eq : -(2 * p.s.r p.G * p.s.x p.G * cos p.G) = p.bot 1 - p.T 1 := by
    have h2 : p.bot 1 - p.T 1 = -2 * p.s.r p.G * p.s.x p.G * cos p.G := hbt.2
    linarith [h2]
  rw [hbt1_eq] at hbt1
  have hbotE1 : botE1Box.mem (p.bot 1 - p.E 1) := by
    have hET1 : (qNeg cBox).mem (p.E 1 - p.T 1) := by
      have h := qNeg_mem hc
      have heq : -((p.k / (1 + p.k)) * (p.T 1 - p.s.rail (-1) p.H 1)) = p.E 1 - p.T 1 := by
        linarith [hE1_eq]
      rwa [heq] at h
    have h := QBox.mem_sub hbt1 hET1
    have heq : (p.bot 1 - p.T 1) - (p.E 1 - p.T 1) = p.bot 1 - p.E 1 := by ring
    rw [heq] at h
    exact QBox.mem_mono h (by qok) (by qok)
  exact ⟨hkT, hdx, hdy, hd, hc, hwe0, hwe1, hbotE0, hbotE1, hm_pos, hd_pos⟩

/-! ## 5. 四个守卫与总定理 `fourGuards` -/

/-- 从 `a : p.Data` 无任何额外假设直接推出 `FourGuards p.pool p.E p.m`。 -/
theorem fourGuards (p : Plan) (a : p.Data) : FourGuards p.pool p.E p.m := by
  have cb := core_boxes_of_data p a
  rcases cb with ⟨hkT, hdx, hdy, hd, hc, hwe0, hwe1, hbotE0, hbotE1, hm_pos, hd_pos⟩
  have tg := guard_ray_trig_boxes
  rcases tg with ⟨hcosW, hsinW, hcosR, hsinR⟩
  have hm_ne : p.m ≠ 0 := hm_pos.ne'
  have hk_ne : p.k ≠ 0 := p.pars.hk_pos.ne'
  have hd_ne : dist p.T (p.s.rail 1 p.H) ≠ 0 := hd_pos.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  -- 1. north = pt 1 (W0:0)
  · set q := p.W + (0.381308 * p.m) • unitVec (-0.054)
    set z := p.pt 1 q
    have hrel : z - p.E = p.k • conjY (q - p.E) := simIter_one_sub_fix p.E p.k q
    have hx_eq : (z - p.E) 0 / p.m =
        p.k * ((p.W - p.E) 0 / p.m + 0.381308 * cos (-0.054)) := by
      have h0 := congrArg (fun v : P => v 0) hrel
      simp only [PiLp.smul_apply, smul_eq_mul, conjY_apply_zero, q,
        PiLp.sub_apply, PiLp.add_apply, unitVec_zero] at h0 ⊢
      rw [h0]
      field_simp [hm_ne]
      ring
    have hy_eq : (z - p.E) 1 / p.m =
        -(p.k * ((p.W - p.E) 1 / p.m + 0.381308 * sin (-0.054))) := by
      have h1 := congrArg (fun v : P => v 1) hrel
      simp only [PiLp.smul_apply, smul_eq_mul, conjY_apply_one, q,
        PiLp.sub_apply, PiLp.add_apply, unitVec_one] at h1 ⊢
      rw [h1]
      field_simp [hm_ne]
      ring
    have hcx : (we0mBox.add (cosW0Box.scalePos (381308 / 10 ^ 6))).mem
        ((p.W - p.E) 0 / p.m + 0.381308 * cos (-0.054)) := by
      have h := QBox.mem_scalePos (c := 381308 / 10 ^ 6) (by norm_num) hcosW
      have heq : ((381308 / 10 ^ 6 : ℚ) : ℝ) * cos (-0.054) = 0.381308 * cos (-0.054) := by norm_num
      rw [heq] at h
      exact QBox.mem_add hwe0 h
    have hcy : (we1mBox.add (sinW0Box.scalePos (381308 / 10 ^ 6))).mem
        ((p.W - p.E) 1 / p.m + 0.381308 * sin (-0.054)) := by
      have h := QBox.mem_scalePos (c := 381308 / 10 ^ 6) (by norm_num) hsinW
      have heq : ((381308 / 10 ^ 6 : ℚ) : ℝ) * sin (-0.054) = 0.381308 * sin (-0.054) := by norm_num
      rw [heq] at h
      exact QBox.mem_add hwe1 h
    have hnx := QBox.mem_mulNPNN hcx hkT (by qok) (by qok)
    rw [mul_comm, ← hx_eq] at hnx
    have hny_raw := QBox.mem_mulNPNN hcy hkT (by qok) (by qok)
    rw [mul_comm] at hny_raw
    have hny := qNeg_mem hny_raw
    rw [← hy_eq] at hny
    exact box_of_ratio_bounds hm_pos (mem_pool_north p) (by norm_num) hnx hny
      (by qok) (by qok) (by qok) (by qok) (by qok)
  -- 2. east = pt 1 D05
  · set q := p.W + p.m • vec2 6 0.12
    set z := p.pt 1 q
    have hrel : z - p.E = p.k • conjY (q - p.E) := simIter_one_sub_fix p.E p.k q
    have hx_eq : (z - p.E) 0 / p.m = p.k * ((p.W - p.E) 0 / p.m + 6) := by
      have h0 := congrArg (fun v : P => v 0) hrel
      simp only [PiLp.smul_apply, smul_eq_mul, conjY_apply_zero, q,
        PiLp.sub_apply, PiLp.add_apply, vec2_apply_zero] at h0 ⊢
      rw [h0]
      field_simp [hm_ne]
      ring
    have hy_eq : (z - p.E) 1 / p.m = -(p.k * ((p.W - p.E) 1 / p.m + 0.12)) := by
      have h1 := congrArg (fun v : P => v 1) hrel
      simp only [PiLp.smul_apply, smul_eq_mul, conjY_apply_one, q,
        PiLp.sub_apply, PiLp.add_apply, vec2_apply_one] at h1 ⊢
      rw [h1]
      field_simp [hm_ne]
      ring
    have hcx : (QBox.mk (we0mBox.lo + 6) (we0mBox.hi + 6)).mem ((p.W - p.E) 0 / p.m + 6) := by
      have := hwe0
      dsimp [QBox.mem, we0mBox] at this ⊢
      push_cast at this ⊢
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    have hcy : (QBox.mk (we1mBox.lo + 12 / 100) (we1mBox.hi + 12 / 100)).mem
        ((p.W - p.E) 1 / p.m + 0.12) := by
      have := hwe1
      dsimp [QBox.mem, we1mBox] at this ⊢
      push_cast at this ⊢
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    have hex := QBox.mem_mulNN hkT hcx (by qok) (by qok)
    rw [← hx_eq] at hex
    have hey_raw := QBox.mem_mulNPNN hcy hkT (by qok) (by qok)
    rw [mul_comm] at hey_raw
    have hey := qNeg_mem hey_raw
    rw [← hy_eq] at hey
    exact box_of_ratio_bounds hm_pos (mem_pool_east p) (by norm_num) hex hey
      (by qok) (by qok) (by qok) (by qok) (by qok)
  -- 3. south = R0:0
  · set z := p.pt 2 p.bot + (0.02 * p.m) • unitVec (-0.938)
    have hrel : p.pt 2 p.bot - p.E = p.k ^ 2 • (p.bot - p.E) :=
      simIter_two_sub_fix p.E p.k p.bot
    have hx_eq : (z - p.E) 0 / p.m =
        p.k * ((p.bot 0 - p.E 0) / dist p.T (p.s.rail 1 p.H)) + 0.02 * cos (-0.938) := by
      have h0 := congrArg (fun v : P => v 0) hrel
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply] at h0
      have hz0 : (z - p.E) 0 = (p.pt 2 p.bot - p.E) 0 + 0.02 * p.m * cos (-0.938) := by
        simp only [z, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitVec_zero]
        ring
      rw [hz0, PiLp.sub_apply, h0, plan_m_eq_k_dist p]
      change (p.k ^ 2 * (p.bot 0 - p.E 0) + 0.02 * (p.k * dist p.T (p.s.rail 1 p.H)) * cos (-0.938)) /
          (p.k * dist p.T (p.s.rail 1 p.H)) = _
      field_simp [hk_ne, hd_ne]
    have hy_eq : (z - p.E) 1 / p.m =
        p.k * ((p.bot 1 - p.E 1) / dist p.T (p.s.rail 1 p.H)) + 0.02 * sin (-0.938) := by
      have h1 := congrArg (fun v : P => v 1) hrel
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply] at h1
      have hz1 : (z - p.E) 1 = (p.pt 2 p.bot - p.E) 1 + 0.02 * p.m * sin (-0.938) := by
        simp only [z, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitVec_one]
        ring
      rw [hz1, PiLp.sub_apply, h1, plan_m_eq_k_dist p]
      change (p.k ^ 2 * (p.bot 1 - p.E 1) + 0.02 * (p.k * dist p.T (p.s.rail 1 p.H)) * sin (-0.938)) /
          (p.k * dist p.T (p.s.rail 1 p.H)) = _
      field_simp [hk_ne, hd_ne]
    have hq0_neg := qNeg_mem hbotE0
    have hq0_div := QBox.mem_divPos hq0_neg hd (by qok) (by qok)
    have hq0 := qNeg_mem hq0_div
    simp only [neg_div, neg_neg] at hq0
    have hp0 := QBox.mem_mulNPNN hq0 hkT (by qok) (by qok)
    rw [mul_comm] at hp0
    have hsc := QBox.mem_scalePos (c := 2 / 100) (by norm_num) hcosR
    rw [show ((2 / 100 : ℚ) : ℝ) * cos (-0.938) = 0.02 * cos (-0.938) by norm_num] at hsc
    have hsx := QBox.mem_add hp0 hsc
    rw [← hx_eq] at hsx
    have hq1_neg := qNeg_mem hbotE1
    have hq1_div := QBox.mem_divPos hq1_neg hd (by qok) (by qok)
    have hq1 := qNeg_mem hq1_div
    simp only [neg_div, neg_neg] at hq1
    have hp1 := QBox.mem_mulNPNN hq1 hkT (by qok) (by qok)
    rw [mul_comm] at hp1
    have hss_neg := qNeg_mem hsinR
    have hss_sc := QBox.mem_scalePos (c := 2 / 100) (by norm_num) hss_neg
    have hss := qNeg_mem hss_sc
    have hss_eq : -(((2 / 100 : ℚ) : ℝ) * -sin (-0.938)) = 0.02 * sin (-0.938) := by ring
    rw [hss_eq] at hss
    have hsy := QBox.mem_add hp1 hss
    rw [← hy_eq] at hsy
    exact box_of_ratio_bounds hm_pos (mem_pool_south p) (by norm_num) hsx hsy
      (by qok) (by qok) (by qok) (by qok) (by qok)
  -- 4. extra = D02 (correlated quadratic bound for y/m)
  · set z := p.W + p.m • vec2 2.59174 0.751475
    have hx_eq : (z - p.E) 0 / p.m = (p.W - p.E) 0 / p.m + 2.59174 := by
      simp only [z, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_apply_zero]
      field_simp [hm_ne]
      ring
    have hy_eq : (z - p.E) 1 / p.m = (p.W - p.E) 1 / p.m + 0.751475 := by
      simp only [z, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_apply_one]
      field_simp [hm_ne]
      ring
    have hex : (QBox.mk (we0mBox.lo + 259174 / 10 ^ 5) (we0mBox.hi + 259174 / 10 ^ 5)).mem
        ((z - p.E) 0 / p.m) := by
      rw [hx_eq]
      have := hwe0
      dsimp [QBox.mem, we0mBox] at this ⊢
      push_cast at this ⊢
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    have hE1_eq : p.E 1 = p.T 1 - (p.k / (1 + p.k)) * (p.T 1 - p.s.rail (-1) p.H 1) :=
      (point_coords_of_ideal p.ideal).2.2.2
    have hWE1 : (p.W - p.E) 1 / p.m =
        -((p.s.rail 1 p.H 1 - p.T 1) + (p.k / (1 + p.k)) * (p.T 1 - p.s.rail (-1) p.H 1)) /
          dist p.T (p.s.rail 1 p.H) := by
      rw [(plan_W_sub_E_div_m p).2]
      congr 1
      linarith [hE1_eq]
    have hd_sq : dist p.T (p.s.rail 1 p.H) ^ 2 =
        (p.T 0 - p.s.rail 1 p.H 0) ^ 2 + (p.s.rail 1 p.H 1 - p.T 1) ^ 2 := by
      rw [dist_eq_norm, norm2]
      simp only [PiLp.sub_apply]
      ring
    have hdx_b : (6029270 : ℝ) / 10 ^ 9 ≤ p.T 0 - p.s.rail 1 p.H 0 ∧
        p.T 0 - p.s.rail 1 p.H 0 ≤ (6030170 : ℝ) / 10 ^ 9 := by
      dsimp [QBox.mem, dxBox] at hdx; push_cast at hdx; exact hdx
    have hdy_b : (19565000 : ℝ) / 10 ^ 9 ≤ p.s.rail 1 p.H 1 - p.T 1 ∧
        p.s.rail 1 p.H 1 - p.T 1 ≤ (19565650 : ℝ) / 10 ^ 9 := by
      dsimp [QBox.mem, dyBox] at hdy; push_cast at hdy; exact hdy
    have hc_b : (30148428 : ℝ) / 10 ^ 9 ≤ (p.k / (1 + p.k)) * (p.T 1 - p.s.rail (-1) p.H 1) ∧
        (p.k / (1 + p.k)) * (p.T 1 - p.s.rail (-1) p.H 1) ≤ (30148485 : ℝ) / 10 ^ 9 := by
      dsimp [QBox.mem, cBox] at hc; push_cast at hc; exact hc
    have hy_b := extra_y_ratio_bounds hd_pos hd_sq hdx_b.1 hdx_b.2 hdy_b.1 hdy_b.2 hc_b.1 hc_b.2
    have hy_final : (-1.6768 : ℝ) ≤ (z - p.E) 1 / p.m ∧ (z - p.E) 1 / p.m ≤ (-1.6766 : ℝ) := by
      rw [hy_eq, hWE1]; exact hy_b
    exact box_of_ratio_bounds (xlo := ((we0mBox.lo + 259174 / 10 ^ 5 : ℚ) : ℝ))
      (xhi := ((we0mBox.hi + 259174 / 10 ^ 5 : ℚ) : ℝ))
      (ylo := (-1.6768 : ℝ)) (yhi := (-1.6766 : ℝ))
      hm_pos (mem_pool_extra p) (by norm_num) hex hy_final
      (by qok) (by qok) (by norm_num) (by norm_num) (by qok)

#print axioms fourGuards

end
end DT.Lean21H
