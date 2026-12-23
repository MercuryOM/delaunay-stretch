import Bounds20

/-!
# Lean21F：外部五条保护射线 `p.outer` 的 `coreBand` 与 `atAxis`

独立命名空间：`DT.Lean21F`
唯一写入目录：`scratch/Lean21F`

在 `p : Plan` 与 `b : p.Bounds`（无需额外 `p.Data`；亦附 `p.Data` 包装定理）下，
严格证明：
1. `outer_coreBand : p.coreBand (ground p.outer)`
2. `outer_atAxis   : atAxis p.outer`

其中 `p.outer = rz ∪ p.rc ∪ p.rb ∪ p.rt ∪ p.ru`。
证明要点：
- 任意保护射线 `ray q θ w σ` 的投影均落在闭线段 `{q.1 + t • unitVec θ | t ∈ [0, w]}` 上。
- 对 `rt`（`θ = 0.688`）与 `ru`（`θ = 0.938`），证明方向向量与 `q - p.E` 内积非负，
  从而最小距离在基点取到；其中 `ru` 利用精确相似关系
  `simStep p.E p.k p.bot - p.E = p.k • conjY (p.bot - p.E)` 消去 `p.E` 相消误差，
  并利用 `⟪conjY v, unitVec 0.938⟫ = ⟪v, unitVec (-0.938)⟫` 直接复用 `rb` 的内积正性。
- `bot = p.O + p.R • unitVec (p.G - p.B)` 由 `switch_entry_B_eq` 直接导出，
  配合 `p.Bounds` 与 `Lean18N` 的 Maclaurin 三角界给出坐标盒。
- `rz` 与 `rc` 的 `atAxis` 甚至不依赖 `p.Bounds`；`rc` 利用 `cos p.X = p.X` 直接展开
  `centralC p.X = (2 * p.X * √(1 - p.X²), 2 * p.X² - 1)`，无需三角数值近似。

零 `sorry`、零 `admit`、零 `native_decide`、零外加公理。
-/

open Real Set Filter Topology DT DT.Layer20 DT.Path19 DT.Lean20M DT.Anchored19 DT.Lean13E
open scoped RealInnerProductSpace Classical

namespace DT.Lean21F

noncomputable section

open DT.Lean20D DT.Turn

/-! ## 1. 通用保护射线与线段几何引理 -/

private lemma ray_param_mem_Icc {w : ℝ} (hw : 0 ≤ w) (i : ℕ) :
    w * ((1.18 : ℝ) ^ i)⁻¹ ∈ Icc (0 : ℝ) w := by
  have h1 : (1 : ℝ) ≤ (1.18 : ℝ) ^ i := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 1.18)
  have hinv_nn : (0 : ℝ) ≤ ((1.18 : ℝ) ^ i)⁻¹ := inv_nonneg.mpr (by linarith)
  have hinv_le : ((1.18 : ℝ) ^ i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  exact ⟨mul_nonneg hw hinv_nn, by nlinarith⟩

/-- 保护射线投影上的任意点都位于闭线段 `[q.1, q.1 + w • unitVec θ]` 上。 -/
lemma mem_ray_segment {q : Site} {θ w : ℝ} {σ : ℕ → ℝ} (hw : 0 ≤ w)
    {z : P} (hz : z ∈ ground (ray q θ w σ)) :
    ∃ t ∈ Icc (0 : ℝ) w, z = q.1 + t • unitVec θ := by
  obtain ⟨⟨p, r⟩, hp, rfl⟩ := hz
  rcases hp with heq | ⟨i, hi⟩
  · have hpq : p = q.1 := congrArg Prod.fst heq
    exact ⟨0, ⟨le_rfl, hw⟩, by simp [hpq]⟩
  · have hpi : p = guardRayPt q.1 θ w 1.18 i := (congrArg Prod.fst hi).symm
    exact ⟨w * ((1.18 : ℝ) ^ i)⁻¹, ray_param_mem_Icc hw i, by rw [hpi]; rfl⟩

/-- 若 `0 ≤ t` 且 `0 ≤ ⟪q - E, unitVec θ⟫`，则线段点 `q + t • unitVec θ` 距 `E` 不近于基点 `q`。 -/
lemma dist_ge_of_dot_nonneg {E q : P} {θ t : ℝ} (ht : 0 ≤ t)
    (hdot : 0 ≤ ⟪q - E, unitVec θ⟫) :
    dist E q ≤ dist E (q + t • unitVec θ) := by
  rw [dist_comm E q, dist_comm E (q + t • unitVec θ), dist_eq_norm, dist_eq_norm]
  have hrew : q + t • unitVec θ - E = (q - E) + t • unitVec θ := by abel
  have hsq : ‖q - E‖ ^ 2 ≤ ‖q + t • unitVec θ - E‖ ^ 2 := by
    rw [hrew, norm_add_sq_real, norm_smul, norm_unitVec, mul_one,
      Real.norm_eq_abs, abs_of_nonneg ht, real_inner_smul_right]
    nlinarith [sq_nonneg t]
  nlinarith [norm_nonneg (q - E), norm_nonneg (q + t • unitVec θ - E)]

/-- 二维内积的坐标展开。 -/
private lemma inner_eq_coords (u v : P) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial]
  ring

/-- `conjY` 关于 `unitVec (-θ) ↦ unitVec θ` 的伴随性质。 -/
private lemma inner_conjY_unitVec (v : P) (θ : ℝ) :
    ⟪conjY v, unitVec θ⟫ = ⟪v, unitVec (-θ)⟫ := by
  rw [inner_eq_coords, inner_eq_coords]
  simp only [conjY_apply_zero, conjY_apply_one, unitVec_zero, unitVec_one,
    Real.cos_neg, Real.sin_neg]
  ring

/-- 精确相似映射保持距离缩放：`dist E (simIter E k 1 z) = k * dist E z`。 -/
private lemma dist_simIter_one (E z : P) {k : ℝ} (hk : 0 ≤ k) :
    dist E (simIter E k 1 z) = k * dist E z := by
  rw [simIter_succ, simIter_zero, simStep, dist_comm E _, dist_eq_norm,
    add_sub_cancel_left, norm_smul, conjY_norm, Real.norm_eq_abs, abs_of_nonneg hk,
    dist_comm E z, dist_eq_norm]

/-- `unitVec` 的坐标形式快捷展开。 -/
private lemma add_smul_unitVec_coords (q : P) (t θ : ℝ) :
    (q + t • unitVec θ) 0 = q 0 + t * Real.cos θ ∧
    (q + t • unitVec θ) 1 = q 1 + t * Real.sin θ := by
  constructor <;> simp [unitVec_zero, unitVec_one]

/-- `coreBand` 关于集合并封闭。 -/
private lemma coreBand_union {p : Plan} {A B : Set P}
    (hA : p.coreBand A) (hB : p.coreBand B) : p.coreBand (A ∪ B) := by
  intro z hz
  rcases hz with h | h
  · exact hA z h
  · exact hB z h

/-- `atAxis` 关于集合并封闭。 -/
private lemma atAxis_union {A B : Part}
    (hA : atAxis A) (hB : atAxis B) : atAxis (A ∪ B) := by
  intro q hq h0
  rcases hq with h | h
  · exact hA q h h0
  · exact hB q h h0

/-! ## 2. 三角常数有理包围（复用 `Lean18N` 高阶 Maclaurin 界） -/

private lemma cos_0938_bounds : 0.5914 < Real.cos 0.938 ∧ Real.cos 0.938 < 0.5915 := by
  have h := DT.Lean18N.cos_bounds_12 0.938
  unfold DT.Lean18N.cosHi12' DT.Lean18N.cosLo10' at h
  exact ⟨by linarith [h.1, show (0.5914 : ℝ) <
      1 - 0.938 ^ 2 / 2 + 0.938 ^ 4 / 24 - 0.938 ^ 6 / 720 + 0.938 ^ 8 / 40320 -
      0.938 ^ 10 / 3628800 by norm_num],
    by linarith [h.2, show
      1 - 0.938 ^ 2 / 2 + 0.938 ^ 4 / 24 - 0.938 ^ 6 / 720 + 0.938 ^ 8 / 40320 -
      0.938 ^ 10 / 3628800 + 0.938 ^ 12 / 479001600 < (0.5915 : ℝ) by norm_num]⟩

private lemma sin_0938_bounds : 0.8063 < Real.sin 0.938 ∧ Real.sin 0.938 < 0.8064 := by
  have h := DT.Lean18N.sin_bounds_11_nn (t := 0.938) (by norm_num)
  unfold DT.Lean18N.sinHi11' DT.Lean18N.sinLo11' at h
  exact ⟨by linarith [h.1, show (0.8063 : ℝ) <
      0.938 - 0.938 ^ 3 / 6 + 0.938 ^ 5 / 120 - 0.938 ^ 7 / 5040 +
      0.938 ^ 9 / 362880 - 0.938 ^ 11 / 39916800 by norm_num],
    by linarith [h.2, show
      0.938 - 0.938 ^ 3 / 6 + 0.938 ^ 5 / 120 - 0.938 ^ 7 / 5040 +
      0.938 ^ 9 / 362880 < (0.8064 : ℝ) by norm_num]⟩

private lemma cos_0688_bounds : 0.7725 < Real.cos 0.688 ∧ Real.cos 0.688 < 0.7726 := by
  have h := DT.Lean18N.cos_bounds_12 0.688
  unfold DT.Lean18N.cosHi12' DT.Lean18N.cosLo10' at h
  exact ⟨by linarith [h.1, show (0.7725 : ℝ) <
      1 - 0.688 ^ 2 / 2 + 0.688 ^ 4 / 24 - 0.688 ^ 6 / 720 + 0.688 ^ 8 / 40320 -
      0.688 ^ 10 / 3628800 by norm_num],
    by linarith [h.2, show
      1 - 0.688 ^ 2 / 2 + 0.688 ^ 4 / 24 - 0.688 ^ 6 / 720 + 0.688 ^ 8 / 40320 -
      0.688 ^ 10 / 3628800 + 0.688 ^ 12 / 479001600 < (0.7726 : ℝ) by norm_num]⟩

private lemma sin_0688_bounds : 0.6349 < Real.sin 0.688 ∧ Real.sin 0.688 < 0.6350 := by
  have h := DT.Lean18N.sin_bounds_11_nn (t := 0.688) (by norm_num)
  unfold DT.Lean18N.sinHi11' DT.Lean18N.sinLo11' at h
  exact ⟨by linarith [h.1, show (0.6349 : ℝ) <
      0.688 - 0.688 ^ 3 / 6 + 0.688 ^ 5 / 120 - 0.688 ^ 7 / 5040 +
      0.688 ^ 9 / 362880 - 0.688 ^ 11 / 39916800 by norm_num],
    by linarith [h.2, show
      0.688 - 0.688 ^ 3 / 6 + 0.688 ^ 5 / 120 - 0.688 ^ 7 / 5040 +
      0.688 ^ 9 / 362880 < (0.6350 : ℝ) by norm_num]⟩

/-! ## 3. `centralC p.X`、`p.bot` 与 `p.Bounds` 坐标包围 -/

/-- `centralC p.X` 的坐标包围（无需 `p.Bounds`，仅由 Dottie 方程 `cos p.X = p.X` 导出）。 -/
lemma centralC_bounds (p : Plan) :
    0.99 < centralC p.X 0 ∧ centralC p.X 0 < 1.01 ∧
    0.09 < centralC p.X 1 ∧ centralC p.X 1 < 0.10 := by
  have hX := p.ideal.sel.a.hx
  have hcosX : Real.cos p.X = p.X := p.ideal.sel.a.eq
  have hXb := DT.dottie_X_bounds hX hcosX
  have h0_eq : centralC p.X 0 = 2 * p.X * Real.sin p.X := by
    simp only [centralC, unitVec_zero, Real.cos_pi_div_two_sub, Real.sin_two_mul, hcosX]
    ring
  have h1_eq : centralC p.X 1 = 2 * p.X ^ 2 - 1 := by
    simp only [centralC, unitVec_one, Real.sin_pi_div_two_sub, Real.cos_two_mul, hcosX]
  have hsin_nn : 0 ≤ Real.sin p.X :=
    Real.sin_nonneg_of_mem_Icc ⟨hX.1.le, by linarith [hX.2, Real.two_le_pi]⟩
  have hsin_sq : Real.sin p.X ^ 2 = 1 - p.X ^ 2 := by
    have := Real.sin_sq_add_cos_sq p.X
    rw [hcosX] at this
    linarith
  have hsin_lo : 0.673 < Real.sin p.X := by
    have hsq : (0.673 : ℝ) ^ 2 < Real.sin p.X ^ 2 := by nlinarith [hX.1, hXb.2, hsin_sq]
    nlinarith [hsin_nn, hsq]
  have hsin_hi : Real.sin p.X < 0.674 := by
    have hsq : Real.sin p.X ^ 2 < (0.674 : ℝ) ^ 2 := by nlinarith [hX.1, hXb.1, hsin_sq]
    nlinarith [hsin_nn, hsq]
  rw [h0_eq, h1_eq]
  exact ⟨by nlinarith [hXb.1, hsin_lo], by nlinarith [hXb.2, hsin_hi],
    by nlinarith [hXb.1], by nlinarith [hXb.2]⟩

/-- 精确几何恒等式：`p.bot = p.O + p.R • unitVec (p.G - p.B)`。 -/
lemma bot_eq_switch_pt (p : Plan) :
    p.bot = p.O + p.R • unitVec (p.G - p.B) := by
  have d := ideal_domains p.ideal
  have hG : p.G ∈ Icc p.s.lo p.s.hi := d.2.2.2.2.2.2.2.2.2.2.2.1
  have hsinB : Real.sin p.B ≠ 0 := p.pars.hsinB_pos.ne'
  have hξG : p.s.x p.G ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [p.s.hx_lo p.G hG], by linarith [p.s.hx_hi p.G hG]⟩
  change p.s.rail (-1) p.G =
    switchCenter (p.s.rail 1 p.G) (switchRadius (p.s.r p.G) (p.s.x p.G) p.B) p.G p.B +
      switchRadius (p.s.r p.G) (p.s.x p.G) p.B • unitVec (p.G - p.B)
  rw [p.s.rail_top_eq_stripTop, p.s.rail_bot_eq_stripBot]
  exact (switch_entry_B_eq hsinB hξG).symm

/-- 由 `p.ideal` 与 `p.Bounds` 导出 `p.bot` 的坐标包围。 -/
lemma bot_bounds (p : Plan) (b : p.Bounds) :
    0.829 < p.bot 0 ∧ p.bot 0 < 0.833 ∧
    -0.820 < p.bot 1 ∧ p.bot 1 < -0.816 := by
  have d := ideal_domains p.ideal
  have hG : (-0.284 : ℝ) ≤ p.G ∧ p.G ≤ -0.283 := by
    have hg := d.1
    exact ⟨le_trans (by norm_num [gTIv, GGZ, RTIGHTZ, SR, S]) hg.1,
           le_trans hg.2 (by norm_num [gTIv, GGZ, RTIGHTZ, SR, S])⟩
  have hB : (0.712 : ℝ) ≤ p.B ∧ p.B ≤ 0.713 := by
    have hb := d.2.1
    exact ⟨le_trans (by norm_num [bTIv, BBZ, RTIGHTZ, SR, S]) hb.1,
           le_trans hb.2 (by norm_num [bTIv, BBZ, RTIGHTZ, SR, S])⟩
  have hGB : (-0.997 : ℝ) ≤ p.G - p.B ∧ p.G - p.B ≤ -0.995 := ⟨by linarith, by linarith⟩
  have hcosGB : (0.542 : ℝ) ≤ Real.cos (p.G - p.B) ∧ Real.cos (p.G - p.B) ≤ 0.545 := by
    have h := cos_mem_of_neg_Icc (t := p.G - p.B) (l := -0.997) (u := -0.995)
      (lo := 542 / 1000) (hi := 545 / 1000) hGB (by linarith [pi_gt_three]) (by norm_num)
      (by unfold DT.Lean18N.cosLo10'; norm_num)
      (by unfold DT.Lean18N.cosHi12' DT.Lean18N.cosLo10'; norm_num)
    norm_num [QBox.mem] at h
    exact ⟨by linarith, by linarith⟩
  have hsinGB : (-0.840 : ℝ) ≤ Real.sin (p.G - p.B) ∧ Real.sin (p.G - p.B) ≤ -0.838 := by
    have h := sin_mem_of_neg_Icc (t := p.G - p.B) (l := -0.997) (u := -0.995)
      (lo := -840 / 1000) (hi := -838 / 1000) hGB (by linarith [pi_gt_three]) (by norm_num)
      (by unfold DT.Lean18N.sinLo11'; norm_num)
      (by unfold DT.Lean18N.sinHi11'; norm_num)
    norm_num [QBox.mem] at h
    exact ⟨by linarith, by linarith⟩
  have hO0 : (0.509 : ℝ) < p.O 0 ∧ p.O 0 < 0.510 := by
    have h := b.ox
    norm_num [QBox.mem, OStar0Box] at h
    exact ⟨by linarith, by linarith⟩
  have hO1 : (-0.322 : ℝ) < p.O 1 ∧ p.O 1 < -0.321 := by
    have h := b.oy
    norm_num [QBox.mem, OStar1Box] at h
    exact ⟨by linarith, by linarith⟩
  have hR : (0.591 : ℝ) < p.R ∧ p.R < 0.592 := by
    have h := b.rr
    norm_num [QBox.mem, rStarBox] at h
    exact ⟨by linarith, by linarith⟩
  have hcoords := add_smul_unitVec_coords p.O p.R (p.G - p.B)
  rw [bot_eq_switch_pt p, hcoords.1, hcoords.2]
  exact ⟨by nlinarith [hO0.1, hR.1, hcosGB.1], by nlinarith [hO0.2, hR.2, hcosGB.2],
    by nlinarith [hO1.1, hR.2, hsinGB.1], by nlinarith [hO1.2, hR.1, hsinGB.2]⟩

private lemma E_coords_loose (p : Plan) (b : p.Bounds) :
    1.061 < p.E 0 ∧ p.E 0 < 1.062 ∧ -0.106 < p.E 1 ∧ p.E 1 < -0.105 := by
  have hx := b.ex
  have hy := b.ey
  norm_num [QBox.mem, E0Box] at hx
  norm_num [QBox.mem, E1Box] at hy
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma T_coords_loose (p : Plan) (b : p.Bounds) :
    1.04694 < p.T 0 ∧ p.T 0 < 1.04695 ∧ -0.07585 < p.T 1 ∧ p.T 1 < -0.07584 := by
  have hx := b.tx
  have hy := b.ty
  norm_num [QBox.mem, T0Box] at hx
  norm_num [QBox.mem, T1Box] at hy
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- `p.bot - p.E` 与 `unitVec (-0.938)` 的内积严格为正（同时用于 `rb` 与 `ru`）。 -/
lemma bot_sub_E_dot_pos (p : Plan) (b : p.Bounds) :
    0 < ⟪p.bot - p.E, unitVec (-0.938)⟫ := by
  have hB := bot_bounds p b
  have hE := E_coords_loose p b
  have hc := cos_0938_bounds
  have hs := sin_0938_bounds
  rw [inner_eq_coords]
  simp only [PiLp.sub_apply, unitVec_zero, unitVec_one, Real.cos_neg, Real.sin_neg]
  nlinarith [hB.1, hB.2.1, hB.2.2.1, hB.2.2.2, hE.1, hE.2.1, hE.2.2.1, hE.2.2.2,
    hc.1, hc.2, hs.1, hs.2]

/-! ## 4. 五条外部射线的 `atAxis` 与 `coreBand` -/

/-- `rz` 上所有点均位于虚轴且标签为 `0`。 -/
theorem rz_atAxis : atAxis Plan.rz := by
  intro q hq _
  rcases hq with rfl | ⟨i, rfl⟩
  · rfl
  · simp [DT.Layer20.guard]

/-- `rz` 满足 `coreBand`（全部点 `z 0 = 0`，且 `dist p.E z ≥ p.E 0 > 1.06 > 33.4 * p.m`）。 -/
theorem rz_coreBand (p : Plan) (b : p.Bounds) : p.coreBand (ground Plan.rz) := by
  intro z hz
  obtain ⟨t, _, rfl⟩ := mem_ray_segment (by norm_num : (0 : ℝ) ≤ 0.18) hz
  have hcoords := add_smul_unitVec_coords centralZ t (-(Real.pi / 2))
  have hz0 : (centralZ + t • unitVec (-(Real.pi / 2))) 0 = 0 := by
    rw [hcoords.1, Real.cos_neg, Real.cos_pi_div_two]
    simp [centralZ]
  have hdist : 33.4 * p.m ≤ dist p.E (centralZ + t • unitVec (-(Real.pi / 2))) := by
    have hcoord_le : |p.E 0 - (centralZ + t • unitVec (-(Real.pi / 2))) 0| ≤
        dist p.E (centralZ + t • unitVec (-(Real.pi / 2))) := by
      rw [dist_eq_norm]
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le (p.E - (centralZ + t • unitVec (-(Real.pi / 2)))) 0
    rw [hz0, sub_zero, abs_of_pos (by linarith [b.east])] at hcoord_le
    linarith [b.east, b.mh, hcoord_le]
  exact ⟨hdist, by rw [hz0], fun hne => absurd hz0 hne⟩

/-- `rc` 上所有点均满足 `0 < z 0`，故 `atAxis` 显然成立（无需 `p.Bounds`）。 -/
theorem rc_atAxis (p : Plan) : atAxis p.rc := by
  intro q hq h0
  have hmem : q.1 ∈ ground p.rc := ⟨q, hq, rfl⟩
  obtain ⟨t, ht, heq⟩ := mem_ray_segment (by norm_num : (0 : ℝ) ≤ 0.04) hmem
  have hC := centralC_bounds p
  have hcos_nn : 0 ≤ Real.cos 0.21 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩).le
  have hz0 : 0 < q.1 0 := by
    rw [heq, (add_smul_unitVec_coords (centralC p.X) t 0.21).1]
    nlinarith [hC.1, ht.1, hcos_nn]
  linarith

/-- `rc` 满足 `coreBand`（无需三角数值近似）。 -/
theorem rc_coreBand (p : Plan) (b : p.Bounds) : p.coreBand (ground p.rc) := by
  intro z hz
  obtain ⟨t, ht, rfl⟩ := mem_ray_segment (by norm_num : (0 : ℝ) ≤ 0.04) hz
  have hC := centralC_bounds p
  have hE := E_coords_loose p b
  have hcos_nn : 0 ≤ Real.cos 0.21 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩).le
  have hsin_nn : 0 ≤ Real.sin 0.21 :=
    (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [pi_gt_three])).le
  have hsin_le : Real.sin 0.21 ≤ 1 := Real.sin_le_one 0.21
  have hcoords := add_smul_unitVec_coords (centralC p.X) t 0.21
  have hz0_gt : 0.99 < (centralC p.X + t • unitVec 0.21) 0 := by
    rw [hcoords.1]; nlinarith [hC.1, ht.1, hcos_nn]
  have hz1_gt : 0.09 < (centralC p.X + t • unitVec 0.21) 1 := by
    rw [hcoords.2]; nlinarith [hC.2.2.1, ht.1, hsin_nn]
  have hz1_lt : (centralC p.X + t • unitVec 0.21) 1 < 0.14 := by
    rw [hcoords.2]; nlinarith [hC.2.2.2, ht.2, hsin_le]
  have hdist : 33.4 * p.m ≤ dist p.E (centralC p.X + t • unitVec 0.21) := by
    have hcoord_le : |p.E 1 - (centralC p.X + t • unitVec 0.21) 1| ≤
        dist p.E (centralC p.X + t • unitVec 0.21) := by
      rw [dist_eq_norm]
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le (p.E - (centralC p.X + t • unitVec 0.21)) 1
    have hdiff : 0.19 < |p.E 1 - (centralC p.X + t • unitVec 0.21) 1| := by
      rw [abs_of_neg (by linarith [hE.2.2.2, hz1_gt])]
      linarith [hE.2.2.2, hz1_gt]
    linarith [b.mh, hcoord_le, hdiff]
  exact ⟨hdist, by linarith, fun _ => ⟨by linarith, by linarith, by linarith⟩⟩

/-- `rb` 上所有点均满足 `0 < z 0`，故 `atAxis` 成立。 -/
theorem rb_atAxis (p : Plan) (b : p.Bounds) : atAxis p.rb := by
  intro q hq h0
  have hmem : q.1 ∈ ground p.rb := ⟨q, hq, rfl⟩
  obtain ⟨t, ht, heq⟩ := mem_ray_segment (by norm_num : (0 : ℝ) ≤ 0.04) hmem
  have hB := bot_bounds p b
  have hc := cos_0938_bounds
  have hz0 : 0 < q.1 0 := by
    rw [heq]
    dsimp only [Plan.botSite]
    rw [(add_smul_unitVec_coords p.bot t (-0.938)).1, Real.cos_neg]
    nlinarith [hB.1, ht.1, hc.1]
  linarith

/-- `rb` 满足 `coreBand`。 -/
theorem rb_coreBand (p : Plan) (b : p.Bounds) : p.coreBand (ground p.rb) := by
  intro z hz
  obtain ⟨t, ht, rfl⟩ := mem_ray_segment (by norm_num : (0 : ℝ) ≤ 0.04) hz
  dsimp only [Plan.botSite]
  have hB := bot_bounds p b
  have hE := E_coords_loose p b
  have hc := cos_0938_bounds
  have hs := sin_0938_bounds
  have hcoords := add_smul_unitVec_coords p.bot t (-0.938)
  have hz0_gt : 0.829 < (p.bot + t • unitVec (-0.938)) 0 := by
    rw [hcoords.1, Real.cos_neg]; nlinarith [hB.1, ht.1, hc.1]
  have hz1_gt : -0.86 < (p.bot + t • unitVec (-0.938)) 1 := by
    rw [hcoords.2, Real.sin_neg]; nlinarith [hB.2.2.1, ht.2, hs.2]
  have hz1_lt : (p.bot + t • unitVec (-0.938)) 1 < -0.816 := by
    rw [hcoords.2, Real.sin_neg]; nlinarith [hB.2.2.2, ht.1, hs.1]
  have hsum : -1 < (p.bot + t • unitVec (-0.938)) 0 + (p.bot + t • unitVec (-0.938)) 1 := by
    rw [hcoords.1, hcoords.2, Real.cos_neg, Real.sin_neg]
    nlinarith [hB.1, hB.2.2.1, ht.1, ht.2, hc.1, hs.2]
  have hdist : 33.4 * p.m ≤ dist p.E (p.bot + t • unitVec (-0.938)) := by
    have hcoord_le : |p.E 1 - (p.bot + t • unitVec (-0.938)) 1| ≤
        dist p.E (p.bot + t • unitVec (-0.938)) := by
      rw [dist_eq_norm]
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le (p.E - (p.bot + t • unitVec (-0.938))) 1
    have hdiff : 0.70 < |p.E 1 - (p.bot + t • unitVec (-0.938)) 1| := by
      rw [abs_of_pos (by linarith [hE.2.2.1, hz1_lt])]
      linarith [hE.2.2.1, hz1_lt]
    linarith [b.mh, hcoord_le, hdiff]
  exact ⟨hdist, by linarith, fun _ => ⟨by linarith, by linarith, by linarith⟩⟩

/-- `rt` 上所有点均满足 `0 < z 0`，故 `atAxis` 成立。 -/
theorem rt_atAxis (p : Plan) (b : p.Bounds) : atAxis p.rt := by
  intro q hq h0
  have hmem : q.1 ∈ ground p.rt := ⟨q, hq, rfl⟩
  obtain ⟨t, ht, heq⟩ := mem_ray_segment (by norm_num : (0 : ℝ) ≤ 0.18) hmem
  have hT := T_coords_loose p b
  have hc := cos_0688_bounds
  have hz0 : 0 < q.1 0 := by
    rw [heq]
    dsimp only [Plan.topSite]
    rw [(add_smul_unitVec_coords p.T t 0.688).1]
    nlinarith [hT.1, ht.1, hc.1]
  linarith

/-- `rt` 满足 `coreBand`（沿射线方向单调远离 `p.E`，距离最小值在基点 `p.T`）。 -/
theorem rt_coreBand (p : Plan) (b : p.Bounds) : p.coreBand (ground p.rt) := by
  intro z hz
  obtain ⟨t, ht, rfl⟩ := mem_ray_segment (by norm_num : (0 : ℝ) ≤ 0.18) hz
  dsimp only [Plan.topSite]
  have hT := T_coords_loose p b
  have hE := E_coords_loose p b
  have hc := cos_0688_bounds
  have hs := sin_0688_bounds
  have hcoords := add_smul_unitVec_coords p.T t 0.688
  have hz0_gt : 1.04 < (p.T + t • unitVec 0.688) 0 := by
    rw [hcoords.1]; nlinarith [hT.1, ht.1, hc.1]
  have hz1_gt : -0.08 < (p.T + t • unitVec 0.688) 1 := by
    rw [hcoords.2]; nlinarith [hT.2.2.1, ht.1, hs.1]
  have hz1_lt : (p.T + t • unitVec 0.688) 1 < 0.04 := by
    rw [hcoords.2]; nlinarith [hT.2.2.2, ht.2, hs.2]
  have hdot : 0 ≤ ⟪p.T - p.E, unitVec 0.688⟫ := by
    rw [inner_eq_coords]
    simp only [PiLp.sub_apply, unitVec_zero, unitVec_one]
    nlinarith [hT.1, hT.2.1, hT.2.2.1, hT.2.2.2, hE.1, hE.2.1, hE.2.2.1, hE.2.2.2,
      hc.1, hc.2, hs.1, hs.2]
  have hdist_base : 33.4 * p.m ≤ dist p.E p.T := by
    have hsq : (33.4 * p.m) ^ 2 ≤ dist p.E p.T ^ 2 := by
      rw [dist_eq_norm, norm2]
      simp only [PiLp.sub_apply]
      nlinarith [b.mh, b.ml, hE.1, hE.2.1, hE.2.2.1, hE.2.2.2,
        hT.1, hT.2.1, hT.2.2.1, hT.2.2.2]
    nlinarith [dist_nonneg (x := p.E) (y := p.T), b.ml, hsq]
  have hdist : 33.4 * p.m ≤ dist p.E (p.T + t • unitVec 0.688) :=
    hdist_base.trans (dist_ge_of_dot_nonneg ht.1 hdot)
  exact ⟨hdist, by linarith, fun _ => ⟨by linarith, by linarith, by linarith⟩⟩

/-- `ru` 的基点坐标包围（利用 `simIter p.E p.k 1 p.bot = p.E + p.k • conjY (p.bot - p.E)`）。 -/
private lemma U_coords_loose (p : Plan) (b : p.Bounds) :
    let U := simIter p.E p.k 1 p.bot
    1.052 < U 0 ∧ U 0 < 1.054 ∧ -0.081 < U 1 ∧ U 1 < -0.077 := by
  intro U
  have hB := bot_bounds p b
  have hE := E_coords_loose p b
  have hk := p.width
  have hU : U = p.E + p.k • conjY (p.bot - p.E) := by
    dsimp [U]; rw [simIter_succ, simIter_zero, simStep]
  have hU0 : U 0 = p.E 0 + p.k * (p.bot 0 - p.E 0) := by
    rw [hU]; simp [conjY_apply_zero]
  have hU1 : U 1 = p.E 1 - p.k * (p.bot 1 - p.E 1) := by
    rw [hU]; simp [conjY_apply_one]; ring
  rw [hU0, hU1]
  exact ⟨by nlinarith [hE.1, hE.2.1, hB.1, hB.2.1, hk.1, hk.2],
    by nlinarith [hE.1, hE.2.1, hB.1, hB.2.1, hk.1, hk.2],
    by nlinarith [hE.2.2.1, hE.2.2.2, hB.2.2.1, hB.2.2.2, hk.1, hk.2],
    by nlinarith [hE.2.2.1, hE.2.2.2, hB.2.2.1, hB.2.2.2, hk.1, hk.2]⟩

/-- `ru` 上所有点均满足 `0 < z 0`，故 `atAxis` 成立。 -/
theorem ru_atAxis (p : Plan) (b : p.Bounds) : atAxis p.ru := by
  intro q hq h0
  have hk0 : 0 < p.k := by linarith [p.width.1]
  have hw_nn : 0 ≤ 0.02 * p.m / p.k :=
    div_nonneg (by linarith [b.ml]) hk0.le
  have hmem : q.1 ∈ ground p.ru := ⟨q, hq, rfl⟩
  obtain ⟨t, ht, heq⟩ := mem_ray_segment hw_nn hmem
  have hU := U_coords_loose p b
  have hc := cos_0938_bounds
  have hz0 : 0 < q.1 0 := by
    have hq0 : q.1 0 = simIter p.E p.k 1 p.bot 0 + t * Real.cos 0.938 := by
      rw [heq]; exact (add_smul_unitVec_coords (simIter p.E p.k 1 p.bot) t 0.938).1
    rw [hq0]; nlinarith [hU.1, ht.1, hc.1]
  linarith

/-- `ru` 满足 `coreBand`（用 `U - E = k • conjY (bot - E)` 消除相消误差）。 -/
theorem ru_coreBand (p : Plan) (b : p.Bounds) : p.coreBand (ground p.ru) := by
  intro z hz
  have hk := p.width
  have hk0 : 0 < p.k := by linarith [hk.1]
  have hw_nn : 0 ≤ 0.02 * p.m / p.k :=
    div_nonneg (by linarith [b.ml]) hk0.le
  have hw_hi : 0.02 * p.m / p.k < 0.001 := by
    rw [div_lt_iff₀ hk0]; nlinarith [b.mh, hk.1]
  obtain ⟨t, ht, rfl⟩ := mem_ray_segment hw_nn hz
  dsimp only [Plan.rep, Plan.botSite]
  set U := simIter p.E p.k 1 p.bot
  have hU_eq : U - p.E = p.k • conjY (p.bot - p.E) := by
    dsimp [U]; rw [simIter_succ, simIter_zero, simStep, add_sub_cancel_left]
  have hU := U_coords_loose p b
  have hc := cos_0938_bounds
  have hs := sin_0938_bounds
  have hcoords := add_smul_unitVec_coords U t 0.938
  have hz0_gt : 1.052 < (U + t • unitVec 0.938) 0 := by
    rw [hcoords.1]; nlinarith [hU.1, ht.1, hc.1]
  have hz1_gt : -0.081 < (U + t • unitVec 0.938) 1 := by
    rw [hcoords.2]; nlinarith [hU.2.2.1, ht.1, hs.1]
  have hz1_lt : (U + t • unitVec 0.938) 1 < -0.076 := by
    rw [hcoords.2]; nlinarith [hU.2.2.2, ht.2, hw_hi, hs.2]
  have hdot : 0 ≤ ⟪U - p.E, unitVec 0.938⟫ := by
    rw [hU_eq, real_inner_smul_left, inner_conjY_unitVec]
    exact mul_nonneg hk0.le (bot_sub_E_dot_pos p b).le
  have hdist_EB : 0.74 < dist p.E p.bot := by
    have hB := bot_bounds p b
    have hE := E_coords_loose p b
    have hsq : (0.74 : ℝ) ^ 2 < dist p.E p.bot ^ 2 := by
      rw [dist_eq_norm, norm2]
      simp only [PiLp.sub_apply]
      nlinarith [hE.1, hE.2.1, hE.2.2.1, hE.2.2.2, hB.1, hB.2.1, hB.2.2.1, hB.2.2.2]
    nlinarith [dist_nonneg (x := p.E) (y := p.bot), hsq]
  have hdist_base : 33.4 * p.m ≤ dist p.E U := by
    rw [show dist p.E U = p.k * dist p.E p.bot from dist_simIter_one p.E p.bot hk0.le]
    nlinarith [b.mh, hk.1, hdist_EB]
  have hdist : 33.4 * p.m ≤ dist p.E (U + t • unitVec 0.938) :=
    hdist_base.trans (dist_ge_of_dot_nonneg ht.1 hdot)
  exact ⟨hdist, by linarith, fun _ => ⟨by linarith, by linarith, by linarith⟩⟩

/-! ## 5. F 组主定理：`p.coreBand (ground p.outer)` 与 `atAxis p.outer` -/

/-- **F 组主定理 1**：在 `p.Bounds` 下，外部五条保护射线整体满足 `p.coreBand`。 -/
theorem outer_coreBand (p : Plan) (b : p.Bounds) : p.coreBand (ground p.outer) := by
  unfold Plan.outer
  simp only [ground, Set.image_union]
  exact coreBand_union
    (coreBand_union
      (coreBand_union
        (coreBand_union (rz_coreBand p b) (rc_coreBand p b))
        (rb_coreBand p b))
      (rt_coreBand p b))
    (ru_coreBand p b)

/-- **F 组主定理 2**：在 `p.Bounds` 下，外部五条保护射线整体满足 `atAxis`。 -/
theorem outer_atAxis (p : Plan) (b : p.Bounds) : atAxis p.outer := by
  unfold Plan.outer
  exact atAxis_union
    (atAxis_union
      (atAxis_union
        (atAxis_union rz_atAxis (rc_atAxis p))
        (rb_atAxis p b))
      (rt_atAxis p b))
    (ru_atAxis p b)

/-- 由 `p.Data` 直接导出的 `p.coreBand (ground p.outer)`。 -/
theorem outer_coreBand_of_data (p : Plan) (a : p.Data) : p.coreBand (ground p.outer) :=
  outer_coreBand p (p.bounds a)

/-- 由 `p.Data` 直接导出的 `atAxis p.outer`。 -/
theorem outer_atAxis_of_data (p : Plan) (a : p.Data) : atAxis p.outer :=
  outer_atAxis p (p.bounds a)

#print axioms outer_coreBand
#print axioms outer_atAxis
#print axioms outer_coreBand_of_data
#print axioms outer_atAxis_of_data

end
end DT.Lean21F
