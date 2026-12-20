import Lean24L

/-!
# Lean25G：主轨道对保护射线 `p.upper (-p.X) × Plan.rz` 与 `p.lower (-p.X) × p.rt`

独立命名空间：`DT.Lean25G`
依赖：`Lean24L`（传递导入 `Lean23G`、`Lean23H`、`Mixed22`、`Plan20`、`Slopes20`、`Radial21`、`Four`、`Normal`）。

本模块在 `W = p.built.K` 上无条件完整闭合以下两个 `Tiles` 目标（含双向对称版本）：
1. **`p.upper (-p.X)` 对 `Plan.rz`**：
   - 基点 `centralZ = p.s.rail (-1) (-p.X)`（标签 `0 = p.v (-p.X)`）：直接调用 `DT.Lean24L.tiles_primary_upper_lower_K`。
   - 上轨起点 `g = -p.X`（`centralC p.X`, 标签 `2 * p.X`）对保护点 `rz(i)`：
     由 `|0 - 2 * p.X| = 2 * p.X = dist (centralC p.X) centralZ < dist (centralC p.X) (centralZ + t • dZ)` 直接排除（无需 `Support`）。
   - 上轨内点 `g ∈ Ioo (-p.X) p.G` 对保护点 `rz(i)`：
     利用通用纯解析定理 `no_support_rail_ray_of_normal_segment`：支撑中心必位于内侧法线段 `[O(g), p_1(g)]` 上，且 `p_1(g)_y, O(g)_y > -1 = Z_y`，故沿 `dZ = (0, -1)` 位移 `t > 0` 必然被 `centralZ` 阻挡。
   - 上轨终点 `g = p.G`（`p.T`）对保护点 `rz(i)`：
     以 `(p.bot, centralZ)` 构造 `Four p.built.K p.T Q`（对全部 `t ∈ (0, 0.18]` 严格成立）。
2. **`p.lower (-p.X)` 对 `p.rt`**：
   - 基点 `p.topSite = (p.T, p.u p.G)`：直接调用 `DT.Lean24L.tiles_primary_lower_upper_K`。
   - 下轨终点 `g = p.G`（`p.bot`, 标签 `p.v p.G`）对保护点 `rt(i)`：
     由精确二次差与 `coeffT i ∈ [-0.26, 0.09]` 证明 `|p.u p.G + t * coeffT i - p.v p.G| < dist p.bot (p.T + t • dT)` 对全部 `i : ℕ` 成立。
   - 下轨内点 `g ∈ Ioo (-p.X) p.G` 对保护点 `rt(i)`：
     同样调用 `no_support_rail_ray_of_normal_segment`：利用 `My(g)` 与 `⟨dT, T - M(g)⟩ > 0`、`cos(0.688 - g) > 0` 得到 `⟨dT, T - O(g)⟩ > 0`，并结合 16 窗口包围证明 `⟨n_{-1}(g), Q - p_{-1}(g)⟩ < 0` 与 `⟨dT, T - p_{-1}(g)⟩ > 0`。
   - 下轨起点 `g = -p.X`（`centralZ`）对保护点 `rt(i)`：
     以 `(p.T, p.bot)` 构造 `Four p.built.K centralZ Q`（对全部 `t > 0` 严格成立）。
-/

open Real Set Filter Topology DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean20D DT.Lean21D DT.Lean23G DT.Lean23H DT.Lean24L
open scoped RealInnerProductSpace Classical

namespace DT.Lean25G
noncomputable section

/-! ## 1. 基础辅助引理与通用法线段阻挡定理 -/

/-- `Agrees` 方向翻转（复用 `support_swap` 与 `rightTag_symm`）。 -/
private lemma agrees_symm {D : RealConfigJointData} {W : Set P} {x y : Site}
    (h : Agrees D W x y) : Agrees D W y x := by
  intro s v hsupp hgap
  have hsupp' : Support W x.1 y.1 s v := support_swap hsupp
  have hgap' : dist x.1 y.1 < |y.2 - x.2| := by
    rw [dist_comm, abs_sub_comm]; exact hgap
  obtain ⟨hne, htag⟩ := h s v hsupp' hgap'
  exact ⟨hne.symm, rightTag_symm D x.1 y.1 htag⟩

/-- `Tiles` 方向翻转。 -/
private lemma tiles_symm {D : RealConfigJointData} {W : Set P} {A B : Part}
    (h : Tiles D W A B) : Tiles D W B A :=
  fun y hy x hx => agrees_symm (h x hx y hy)

/-- `unitVec θ = eVec θ`。 -/
private lemma unitVec_eq_eVec (θ : ℝ) : unitVec θ = eVec θ := by
  apply PiLp.ext; intro i; fin_cases i
  · simp [unitVec_zero, eVec_zero]
  · simp [unitVec_one, eVec_one]

/-- `unitVec (-(π/2)) = (0, -1)`。 -/
private lemma unitVec_neg_pi_div_two :
    unitVec (-(π / 2)) 0 = 0 ∧ unitVec (-(π / 2)) 1 = -1 := by
  simp [unitVec_zero, unitVec_one]

/-- 保护射线步长 `0.18 * (1.18^i)⁻¹` 的统一上下界。 -/
private lemma guard_step_bounds (i : ℕ) :
    0 < (0.18 : ℝ) * ((1.18 : ℝ) ^ i)⁻¹ ∧ (0.18 : ℝ) * ((1.18 : ℝ) ^ i)⁻¹ ≤ 0.18 := by
  have hpow_ge : (1 : ℝ) ≤ (1.18 : ℝ) ^ i := one_le_pow₀ (by norm_num)
  have hpow_pos : (0 : ℝ) < (1.18 : ℝ) ^ i := lt_of_lt_of_le (by norm_num) hpow_ge
  have hinv_pos : 0 < ((1.18 : ℝ) ^ i)⁻¹ := inv_pos.mpr hpow_pos
  have hinv_le : ((1.18 : ℝ) ^ i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpow_ge
  exact ⟨mul_pos (by norm_num) hinv_pos, by nlinarith⟩

/-- 同一参数 `g` 处两条相反轨道点之间的距离平方为 `4 * r(g)^2 * x(g)^2`。 -/
private lemma norm_sq_diff_rail_self (S : StripData) {σ g : ℝ} (hσ : σ ^ 2 = 1)
    (hg : g ∈ Icc S.lo S.hi) :
    ‖S.rail (-σ) g - S.rail σ g‖ ^ 2 = 4 * (S.r g) ^ 2 * (S.x g) ^ 2 := by
  have hdist := S.dist_rail_top_bot hg
  have heq : ‖S.rail (-σ) g - S.rail σ g‖ = dist (S.rail 1 g) (S.rail (-1) g) := by
    rw [← dist_eq_norm]
    rcases mul_eq_zero.mp (show (σ - 1) * (σ + 1) = 0 by nlinarith) with h | h
    · have : σ = 1 := by linarith
      subst this; exact dist_comm _ _
    · have : σ = -1 := by linarith
      subst this; simp
  rw [heq, hdist]; ring

/-- **通用纯解析内点法线段阻挡定理**：
    设 `S : StripData`、`σ^2 = 1`、`g ∈ Ioo S.lo S.hi`，`K` 包含 `g` 附近的同轨邻域、
    同参数配对点 `S.rail (-σ) g` 以及射线锚点 `A`。
    对于射线点 `Q = A + t • d`（`t > 0`、`‖d‖ = 1`），若同时满足：
    1. `⟪S.normal σ g, Q - S.rail σ g⟫ < 0`（`Q` 严格位于切平面内侧），
    2. `0 ≤ ⟪d, A - S.rail σ g⟫`（`p_σ(g)` 不在 `A` 的射线正侧），
    3. `0 ≤ ⟪d, A - S.O g⟫`（轨道圆心 `O(g)` 不在 `A` 的射线正侧），
    则不存在任何 `Support K (S.rail σ g) Q s v`（同时排除 `s > 0` 与 `s = 0`）。 -/
theorem no_support_rail_ray_of_normal_segment (S : StripData) {K : Set P}
    {σ g t s : ℝ} {A d v : P}
    (hσ : σ ^ 2 = 1) (hg : g ∈ Ioo S.lo S.hi)
    (hmem : ∀ᶠ u in 𝓝 g, S.rail σ u ∈ K)
    (hmate : S.rail (-σ) g ∈ K)
    (hA : A ∈ K)
    (ht : 0 < t) (hd : ‖d‖ = 1)
    (hneg : ⟪S.normal σ g, (A + t • d) - S.rail σ g⟫ < 0)
    (hdp : 0 ≤ ⟪d, A - S.rail σ g⟫)
    (hdO : 0 ≤ ⟪d, A - S.O g⟫)
    (hsupp : Support K (S.rail σ g) (A + t • d) s v) : False := by
  set p1 := S.rail σ g
  set n := S.normal σ g
  set Q := A + t • d
  set r := S.r g
  set x := S.x g
  have hgcc : g ∈ Icc S.lo S.hi := Ioo_subset_Icc_self hg
  have hr_pos : 0 < r := S.hr_pos g hgcc
  have hx_pos : 0 < x := S.x_pos hgcc
  have hreg : NormalAt K p1 n := S.normalAt_rail hσ hgcc hmem
  obtain ⟨b, hnz, hform⟩ := normal_form hsupp hreg
  -- 1. 由 `Q` 满足 `val s v Q = val s v p1` 与 `⟪n, Q - p1⟫ < 0` 导出 `b < 0`
  have htie : s * ‖Q - p1‖ ^ 2 - b * ⟪n, Q - p1⟫ = 0 := by
    have h := hform Q
    rw [hsupp.2.2.1, sub_self] at h
    exact h.symm
  have hpQ_ne : Q - p1 ≠ 0 := by
    intro h0
    rw [h0, inner_zero_right] at hneg
    exact lt_irrefl 0 hneg
  have hQsq_pos : 0 < ‖Q - p1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hpQ_ne)
  have hb_neg : b < 0 := by
    by_contra hge
    push Not at hge
    rcases hge.eq_or_lt with rfl | hb_pos
    · have hs_ne : s ≠ 0 := hnz.resolve_right (by norm_num)
      have hs_pos : 0 < s := lt_of_le_of_ne hsupp.1 hs_ne.symm
      nlinarith
    · nlinarith [hsupp.1, hQsq_pos, hneg]
  -- 2. 由同参数配对点 `S.rail (-σ) g ∈ K` 导出 `-b ≤ 2 * r * s`（并自动排除 `s = 0`）
  have hmate_ineq : 0 ≤ s * ‖S.rail (-σ) g - p1‖ ^ 2 - b * ⟪n, S.rail (-σ) g - p1⟫ := by
    have h := hform (S.rail (-σ) g)
    linarith [hsupp.2.2.2 _ hmate]
  rw [norm_sq_diff_rail_self S hσ hgcc, inner_normal_diff_rail_self S hσ hgcc] at hmate_ineq
  have hfactor : 2 * r * x ^ 2 * (2 * r * s + b) =
      s * (4 * r ^ 2 * x ^ 2) - b * (-2 * r * x ^ 2) := by ring
  rw [← hfactor] at hmate_ineq
  have h2rx2_pos : 0 < 2 * r * x ^ 2 := mul_pos (mul_pos (by norm_num) hr_pos) (sq_pos_of_pos hx_pos)
  have hb_lb : 0 ≤ 2 * r * s + b := by nlinarith
  have hs_pos : 0 < s := by nlinarith
  -- 3. `val s v Q - val s v A = s * t^2 + t * (2 * s * ⟪d, A - p1⟫ - b * ⟪n, d⟫) > 0`
  have hdiff_le : val s v Q - val s v A ≤ 0 := by
    rw [← hsupp.2.2.1]; linarith [hsupp.2.2.2 A hA]
  have hdiff_eq : val s v Q - val s v A =
      s * (‖Q - p1‖ ^ 2 - ‖A - p1‖ ^ 2) - b * ⟪n, Q - A⟫ := by
    have h1 := hform Q
    have h2 := hform A
    have hsub : ⟪n, Q - p1⟫ - ⟪n, A - p1⟫ = ⟪n, Q - A⟫ := by
      rw [← inner_sub_right]; congr 1; module
    linear_combination h1 - h2 - b * hsub
  have hnorm_diff : ‖Q - p1‖ ^ 2 - ‖A - p1‖ ^ 2 = t ^ 2 + 2 * t * ⟪d, A - p1⟫ := by
    have hQrew : Q - p1 = (A - p1) + t • d := by dsimp only [Q]; module
    rw [hQrew, norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos ht, hd, mul_one,
      real_inner_smul_right, real_inner_comm (A - p1) d]
    ring
  have hQA_inner : ⟪n, Q - A⟫ = t * ⟪n, d⟫ := by
    have hrew : Q - A = t • d := by dsimp only [Q]; module
    rw [hrew, real_inner_smul_right]
  rw [hnorm_diff, hQA_inner] at hdiff_eq
  -- 由 `p1 - S.O g = r • n` 将 `2 * s * ⟪d, A - p1⟫ - b * ⟪n, d⟫` 写成凸组合
  have hpO : p1 - S.O g = r • n := by
    dsimp only [p1, n]; unfold StripData.rail; module
  have hnd_eq : r * ⟪n, d⟫ = ⟪d, A - S.O g⟫ - ⟪d, A - p1⟫ := by
    have hrew : (A - S.O g) - (A - p1) = p1 - S.O g := by module
    rw [← inner_sub_right, hrew, hpO, real_inner_smul_right, real_inner_comm d n]
  have hlin_nn : 0 ≤ 2 * s * ⟪d, A - p1⟫ - b * ⟪n, d⟫ := by
    have hmul : r * (2 * s * ⟪d, A - p1⟫ - b * ⟪n, d⟫) =
        (2 * r * s + b) * ⟪d, A - p1⟫ + (-b) * ⟪d, A - S.O g⟫ := by
      linear_combination -b * hnd_eq
    have hrhs_nn : 0 ≤ (2 * r * s + b) * ⟪d, A - p1⟫ + (-b) * ⟪d, A - S.O g⟫ :=
      add_nonneg (mul_nonneg hb_lb hdp) (mul_nonneg (by linarith) hdO)
    nlinarith
  have hst2_pos : 0 < s * t ^ 2 := mul_pos hs_pos (sq_pos_of_pos ht)
  nlinarith

/-! ## 2. 精确三角界、`coeffT` 界与端点坐标界 -/

private lemma cos_0688_bounds : (0.772 : ℝ) < Real.cos 0.688 ∧ Real.cos 0.688 < 0.773 := by
  let I : Iv := Iv.ofIntScaled (688 * 10 ^ 17)
  have hmem : I.mem (0.688 : ℝ) := by
    have h := Iv.mem_ofIntScaled (688 * 10 ^ 17 : ℤ)
    have heq : ((688 * 10 ^ 17 : ℤ) : ℝ) / SR = (0.688 : ℝ) := by unfold SR S; norm_num
    rwa [heq] at h
  have hc := Iv.mem_cosMac hmem
  have hlo : (772 * 10 ^ 17 : ℤ) < (Iv.cosMac I).lo := by decide
  have hhi : (Iv.cosMac I).hi < (773 * 10 ^ 17 : ℤ) := by decide
  constructor
  · have h := div_lt_div_of_pos_right
      (by exact_mod_cast hlo : ((772 * 10 ^ 17 : ℤ) : ℝ) < ((Iv.cosMac I).lo : ℝ)) SR_pos
    have heq : ((772 * 10 ^ 17 : ℤ) : ℝ) / SR = (0.772 : ℝ) := by unfold SR S; norm_num
    rw [heq] at h; exact lt_of_lt_of_le h hc.1
  · have h := div_lt_div_of_pos_right
      (by exact_mod_cast hhi : ((Iv.cosMac I).hi : ℝ) < ((773 * 10 ^ 17 : ℤ) : ℝ)) SR_pos
    have heq : ((773 * 10 ^ 17 : ℤ) : ℝ) / SR = (0.773 : ℝ) := by unfold SR S; norm_num
    rw [heq] at h; exact lt_of_le_of_lt hc.2 h

private lemma sin_0688_bounds : (0.634 : ℝ) < Real.sin 0.688 ∧ Real.sin 0.688 < 0.636 := by
  let I : Iv := Iv.ofIntScaled (688 * 10 ^ 17)
  have hmem : I.mem (0.688 : ℝ) := by
    have h := Iv.mem_ofIntScaled (688 * 10 ^ 17 : ℤ)
    have heq : ((688 * 10 ^ 17 : ℤ) : ℝ) / SR = (0.688 : ℝ) := by unfold SR S; norm_num
    rwa [heq] at h
  have hs := Iv.mem_sinMacPos (by norm_num : (0 : ℝ) ≤ 0.688) hmem
  have hlo : (634 * 10 ^ 17 : ℤ) < (Iv.sinMacPos I).lo := by decide
  have hhi : (Iv.sinMacPos I).hi < (636 * 10 ^ 17 : ℤ) := by decide
  constructor
  · have h := div_lt_div_of_pos_right
      (by exact_mod_cast hlo : ((634 * 10 ^ 17 : ℤ) : ℝ) < ((Iv.sinMacPos I).lo : ℝ)) SR_pos
    have heq : ((634 * 10 ^ 17 : ℤ) : ℝ) / SR = (0.634 : ℝ) := by unfold SR S; norm_num
    rw [heq] at h; exact lt_of_lt_of_le h hs.1
  · have h := div_lt_div_of_pos_right
      (by exact_mod_cast hhi : ((Iv.sinMacPos I).hi : ℝ) < ((636 * 10 ^ 17 : ℤ) : ℝ)) SR_pos
    have heq : ((636 * 10 ^ 17 : ℤ) : ℝ) / SR = (0.636 : ℝ) := by unfold SR S; norm_num
    rw [heq] at h; exact lt_of_le_of_lt hs.2 h

private lemma coeffT_bounds (i : ℕ) : (-0.26 : ℝ) ≤ coeffT i ∧ coeffT i ≤ 0.09 := by
  have hm : min i 45 < 46 := Nat.lt_succ_of_le (min_le_right i 45)
  set j := min i 45
  change (-0.26 : ℝ) ≤ coeffT i ∧ coeffT i ≤ 0.09
  unfold coeffT
  have hjeq : min i 45 = j := rfl
  rw [hjeq]
  interval_cases j <;> norm_num

private lemma T_bounds (p : Plan) :
    (1.046 : ℝ) < p.T 0 ∧ p.T 0 < 1.047 ∧ (-0.076 : ℝ) < p.T 1 ∧ p.T 1 < -0.075 := by
  have eb := endpointBoxes p
  have h0 := eb.T0; norm_num [QBox.mem, T0Box] at h0
  have h1 := eb.T1; norm_num [QBox.mem, T1Box] at h1
  change (1.046 : ℝ) < p.s.rail 1 p.G 0 ∧ p.s.rail 1 p.G 0 < 1.047 ∧
    (-0.076 : ℝ) < p.s.rail 1 p.G 1 ∧ p.s.rail 1 p.G 1 < -0.075
  exact ⟨by linarith [h0.1], by linarith [h0.2], by linarith [h1.1], by linarith [h1.2]⟩

private lemma B_bounds (p : Plan) :
    (0.830 : ℝ) < p.bot 0 ∧ p.bot 0 < 0.831 ∧ (-0.818 : ℝ) < p.bot 1 ∧ p.bot 1 < -0.817 := by
  have eb := endpointBoxes p
  have h0 := eb.B0; norm_num [QBox.mem, B0Box] at h0
  have h1 := eb.B1; norm_num [QBox.mem, B1Box] at h1
  change (0.830 : ℝ) < p.s.rail (-1) p.G 0 ∧ p.s.rail (-1) p.G 0 < 0.831 ∧
    (-0.818 : ℝ) < p.s.rail (-1) p.G 1 ∧ p.s.rail (-1) p.G 1 < -0.817
  exact ⟨by linarith [h0.1], by linarith [h0.2], by linarith [h1.1], by linarith [h1.2]⟩

/-! ## 3. `times p.X` 全域 16 窗口几何包围（用于两类内点阻挡） -/

private def winZ (i : ℕ) : Iv := ⟨(readSeg i).m - segWZ, (readSeg i).m + segWZ⟩
private def winU : Iv := ⟨-segWZ, segWZ⟩

private def cPairs : List (Nat × Nat) :=
  [(474, 525), (512, 559), (546, 590), (576, 618),
   (604, 644), (630, 667), (654, 689), (676, 710),
   (697, 729), (716, 748), (734, 764), (751, 780),
   (767, 795), (782, 809), (796, 822), (809, 835)]

private def cPair (i : ℕ) : Nat × Nat :=
  let (a, b) := cPairs.getD i (0, 1000)
  (a * 10 ^ 17, b * 10 ^ 17)

private def scaled (q : ℤ) : ℤ := q * 10 ^ 18 -- 百分位 `q / 100`
private def milli (q : ℤ) : ℤ := q * 10 ^ 17  -- 千分位 `q / 1000`

private def dTxI : Iv := ⟨milli 772, milli 773⟩
private def dTyI : Iv := ⟨milli 634, milli 636⟩
private def TxI : Iv := ⟨milli 1046, milli 1047⟩
private def TyI : Iv := ⟨milli (-76), milli (-75)⟩

private def checkWinG (i : ℕ) : Bool :=
  let zI := winZ i
  let f := frame i zI
  let sc := readSeg i
  let xI : Iv := ⟨(evalZIv sc.pLo winU).lo, (evalZIv sc.pHi winU).hi⟩
  let oneSub := (Iv.ofIntScaled S).sub xI.sq
  let sw := cPair i
  let cI : Iv := ⟨sw.1, sw.2⟩
  let co := Iv.cosMac zI
  let si := Iv.sinMacNeg zI
  let p1x := f.a.sub (f.r.mul si)
  let p1y := f.b.add (f.r.mul co)
  let pm1x := f.a.add (f.r.mul si)
  let pm1y := f.b.sub (f.r.mul co)
  let n1x := (cI.mul co).sub (xI.mul si)
  let n1y := (cI.mul si).add (xI.mul co)
  let nm1x := (cI.mul co).add (xI.mul si)
  let nm1y := (cI.mul si).sub (xI.mul co)
  let nm1_T := (nm1x.mul (TxI.sub pm1x)).add (nm1y.mul (TyI.sub pm1y))
  let nm1_dT := (nm1x.mul dTxI).add (nm1y.mul dTyI)
  let dT_pm1 := (dTxI.mul (TxI.sub pm1x)).add (dTyI.mul (TyI.sub pm1y))
  let dT_M := (dTxI.mul (TxI.sub f.a)).add (dTyI.mul (TyI.sub f.b))
  decide (0 ≤ oneSub.lo) &&
  decide ((sw.1 : ℤ) * (sw.1 : ℤ) ≤ oneSub.lo * S) &&
  decide (oneSub.hi * S ≤ (sw.2 : ℤ) * (sw.2 : ℤ)) &&
  decide (scaled 95 ≤ p1x.lo) &&
  decide (scaled (-11) ≤ p1y.lo) &&
  decide (scaled (-55) ≤ f.b.lo) &&
  decide (scaled 89 ≤ n1x.lo) &&
  decide (scaled 23 ≤ n1y.lo) &&
  decide (nm1_T.hi ≤ scaled (-25)) &&
  decide (nm1_dT.hi ≤ scaled 10) &&
  decide (scaled 45 ≤ dT_pm1.lo) &&
  decide (scaled 20 ≤ dT_M.lo)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem checkWinG_ok {i : ℕ} (hi : i < 16) : checkWinG i = true := by
  interval_cases i <;> rfl

private structure GlobalBoxG (p : Plan) (z : ℝ) : Prop where
  p1x_lo : 0.95 ≤ p.s.rail 1 z 0
  p1y_lo : -0.11 ≤ p.s.rail 1 z 1
  My_lo : -0.55 ≤ My p z
  n1x_lo : 0.89 ≤ p.s.normal 1 z 0
  n1y_lo : 0.23 ≤ p.s.normal 1 z 1
  nm1_T_hi : ⟪p.s.normal (-1) z, p.T - p.s.rail (-1) z⟫ ≤ -0.25
  nm1_dT_hi : ⟪p.s.normal (-1) z, unitVec 0.688⟫ ≤ 0.10
  dT_pm1_lo : 0.45 ≤ ⟪unitVec 0.688, p.T - p.s.rail (-1) z⟫
  dT_M_lo : 0.20 ≤ ⟪unitVec 0.688, p.T - vec2 (Mx p z) (My p z)⟫

private lemma scaled_div_SR (q : ℤ) : ((scaled q : ℤ) : ℝ) / SR = (q : ℝ) / 100 := by
  unfold scaled SR S; push_cast; ring

private lemma milli_mem {x : ℝ} {a b : ℤ}
    (ha : (a : ℝ) / 1000 ≤ x) (hb : x ≤ (b : ℝ) / 1000) :
    (⟨milli a, milli b⟩ : Iv).mem x := by
  simp only [Iv.mem, milli, SR, S]; push_cast
  exact ⟨by linarith, by linarith⟩

private lemma global_box_G (p : Plan) {z : ℝ} (hz : z ∈ times p.X) :
    GlobalBoxG p z := by
  obtain ⟨i, hi, hw⟩ := coverage hz
  have hmem_z : (winZ i).mem z := by
    have j := abs_le.mp hw
    unfold ctr mid W at j
    simp only [Iv.mem, winZ, Int.cast_sub, Int.cast_add, sub_div, add_div]
    exact ⟨by linarith, by linarith⟩
  have hmem_u : winU.mem (z - ctr i) := by
    have j := abs_le.mp hw
    unfold W at j
    simp only [Iv.mem, winU, Int.cast_neg, neg_div]
    exact j
  have hfr : (frame i (winZ i)).Holds p z := frame_ok hi hz hw hmem_z
  have hsc := series hi
  have ha := p.ideal.sel.a
  have hx_bound : evalZ (readSeg i).pLo (z - ctr i) ≤ p.s.x z ∧
      p.s.x z ≤ evalZ (readSeg i).pHi (z - ctr i) := by
    have h := ode_x_tight_enclosure ha.u ha.hx ha.eq ha.ix ha.init rfl ha.ode i (readSeg i) hsc z
    apply h
    have j := abs_le.mp hw
    unfold ctr mid W at j
    rw [mem_Icc, max_le_iff, le_min_iff]
    push_cast
    exact ⟨⟨hz.1, by rw [sub_div]; linarith⟩, hz.2, by rw [add_div]; linarith⟩
  have hxI : (⟨(evalZIv (readSeg i).pLo winU).lo, (evalZIv (readSeg i).pHi winU).hi⟩ : Iv).mem
      (p.s.x z) := by
    have hl := mem_evalZIv (readSeg i).pLo winU hmem_u
    have hh := mem_evalZIv (readSeg i).pHi winU hmem_u
    exact ⟨hl.1.trans hx_bound.1, hx_bound.2.trans hh.2⟩
  have hchk := checkWinG_ok hi
  simp only [checkWinG, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
  have hone : (Iv.ofIntScaled S).mem (1 : ℝ) := by
    have heq : (S : ℝ) / SR = 1 := div_self SR_ne
    exact ⟨by change (S : ℝ) / SR ≤ 1; linarith, by change 1 ≤ (S : ℝ) / SR; linarith⟩
  have hcI : (⟨(cPair i).1, (cPair i).2⟩ : Iv).mem (p.s.c z) := by
    simpa [StripData.c] using
      Iv.mem_sqrtWith (cPair i) h1 h2 h3 (Iv.mem_sub hone (Iv.mem_sq hxI))
  have hco := Iv.mem_cosMac hmem_z
  have hsi := Iv.mem_sinMacNeg (by linarith [hz.2]) hmem_z
  have hvalid : z ∈ Icc p.s.lo p.s.hi := Ioo_subset_Icc_self (valid hz)
  have hp1x_eq : p.s.rail 1 z 0 = Mx p z - rho p z * Real.sin z := by
    unfold Mx rho StripData.rail StripData.normal StripData.normalAngle
    simp [eVec, cos_add, p.s.sin_angle hvalid, p.s.cos_angle hvalid]; ring
  have hp1y_eq : p.s.rail 1 z 1 = My p z + rho p z * Real.cos z := by
    unfold My rho StripData.rail StripData.normal StripData.normalAngle
    simp [eVec, sin_add, p.s.sin_angle hvalid, p.s.cos_angle hvalid]; ring
  have hpm1x_eq : p.s.rail (-1) z 0 = Mx p z + rho p z * Real.sin z := by
    unfold Mx rho StripData.rail StripData.normal StripData.normalAngle
    simp [eVec, cos_add, p.s.sin_angle hvalid, p.s.cos_angle hvalid]; ring
  have hpm1y_eq : p.s.rail (-1) z 1 = My p z - rho p z * Real.cos z := by
    unfold My rho StripData.rail StripData.normal StripData.normalAngle
    simp [eVec, sin_add, p.s.sin_angle hvalid, p.s.cos_angle hvalid]; ring
  have hn1x_eq : p.s.normal 1 z 0 = p.s.c z * Real.cos z - p.s.x z * Real.sin z := by
    unfold StripData.normal StripData.normalAngle
    simp [eVec, cos_add, p.s.sin_angle hvalid, p.s.cos_angle hvalid]; ring
  have hn1y_eq : p.s.normal 1 z 1 = p.s.c z * Real.sin z + p.s.x z * Real.cos z := by
    unfold StripData.normal StripData.normalAngle
    simp [eVec, sin_add, p.s.sin_angle hvalid, p.s.cos_angle hvalid]; ring
  have hnm1x_eq : p.s.normal (-1) z 0 = p.s.c z * Real.cos z + p.s.x z * Real.sin z := by
    unfold StripData.normal StripData.normalAngle
    simp [eVec, cos_add, p.s.sin_angle hvalid, p.s.cos_angle hvalid]; ring
  have hnm1y_eq : p.s.normal (-1) z 1 = p.s.c z * Real.sin z - p.s.x z * Real.cos z := by
    unfold StripData.normal StripData.normalAngle
    simp [eVec, sin_add, p.s.sin_angle hvalid, p.s.cos_angle hvalid]; ring
  have hp1x_m := hp1x_eq ▸ Iv.mem_sub hfr.2.2.1 (Iv.mem_mul hfr.1 hsi)
  have hp1y_m := hp1y_eq ▸ Iv.mem_add hfr.2.2.2 (Iv.mem_mul hfr.1 hco)
  have hpm1x_m := hpm1x_eq ▸ Iv.mem_add hfr.2.2.1 (Iv.mem_mul hfr.1 hsi)
  have hpm1y_m := hpm1y_eq ▸ Iv.mem_sub hfr.2.2.2 (Iv.mem_mul hfr.1 hco)
  have hn1x_m := hn1x_eq ▸ Iv.mem_sub (Iv.mem_mul hcI hco) (Iv.mem_mul hxI hsi)
  have hn1y_m := hn1y_eq ▸ Iv.mem_add (Iv.mem_mul hcI hsi) (Iv.mem_mul hxI hco)
  have hnm1x_m := hnm1x_eq ▸ Iv.mem_add (Iv.mem_mul hcI hco) (Iv.mem_mul hxI hsi)
  have hnm1y_m := hnm1y_eq ▸ Iv.mem_sub (Iv.mem_mul hcI hsi) (Iv.mem_mul hxI hco)
  have hc0688 := cos_0688_bounds
  have hs0688 := sin_0688_bounds
  have hTb := T_bounds p
  have hdTx_m : dTxI.mem (unitVec 0.688 0) := by
    rw [unitVec_zero]; exact milli_mem (by linarith [hc0688.1]) (by linarith [hc0688.2])
  have hdTy_m : dTyI.mem (unitVec 0.688 1) := by
    rw [unitVec_one]; exact milli_mem (by linarith [hs0688.1]) (by linarith [hs0688.2])
  have hTx_m : TxI.mem (p.T 0) := milli_mem (by linarith [hTb.1]) (by linarith [hTb.2.1])
  have hTy_m : TyI.mem (p.T 1) := milli_mem (by linarith [hTb.2.2.1]) (by linarith [hTb.2.2.2])
  have hnm1_T_m := Iv.mem_add
    (Iv.mem_mul hnm1x_m (Iv.mem_sub hTx_m hpm1x_m))
    (Iv.mem_mul hnm1y_m (Iv.mem_sub hTy_m hpm1y_m))
  have hnm1_dT_m := Iv.mem_add (Iv.mem_mul hnm1x_m hdTx_m) (Iv.mem_mul hnm1y_m hdTy_m)
  have hdT_pm1_m := Iv.mem_add
    (Iv.mem_mul hdTx_m (Iv.mem_sub hTx_m hpm1x_m))
    (Iv.mem_mul hdTy_m (Iv.mem_sub hTy_m hpm1y_m))
  have hdT_M_m := Iv.mem_add
    (Iv.mem_mul hdTx_m (Iv.mem_sub hTx_m hfr.2.2.1))
    (Iv.mem_mul hdTy_m (Iv.mem_sub hTy_m hfr.2.2.2))
  have lo_of {I : Iv} {x : ℝ} {q : ℤ} (hm : I.mem x) (hq : scaled q ≤ I.lo) :
      (q : ℝ) / 100 ≤ x := by
    have := div_le_div_of_nonneg_right
      (by exact_mod_cast hq : ((scaled q : ℤ) : ℝ) ≤ (I.lo : ℝ)) SR_pos.le
    rw [scaled_div_SR] at this; exact this.trans hm.1
  have hi_of {I : Iv} {x : ℝ} {q : ℤ} (hm : I.mem x) (hq : I.hi ≤ scaled q) :
      x ≤ (q : ℝ) / 100 := by
    have := div_le_div_of_nonneg_right
      (by exact_mod_cast hq : (I.hi : ℝ) ≤ ((scaled q : ℤ) : ℝ)) SR_pos.le
    rw [scaled_div_SR] at this; exact hm.2.trans this
  refine ⟨by linarith [lo_of hp1x_m h4], by linarith [lo_of hp1y_m h5],
    by linarith [lo_of hfr.2.2.2 h6], by linarith [lo_of hn1x_m h7],
    by linarith [lo_of hn1y_m h8], ?_, ?_, ?_, ?_⟩
  · rw [dot2]; simp only [PiLp.sub_apply]; linarith [hi_of hnm1_T_m h9]
  · rw [dot2]; linarith [hi_of hnm1_dT_m h10]
  · rw [dot2]; simp only [PiLp.sub_apply]; linarith [lo_of hdT_pm1_m h11]
  · rw [dot2]; simp only [PiLp.sub_apply, vec2, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]; linarith [lo_of hdT_M_m h12]

/-! ## 4. 第一目标：`p.upper (-p.X)` 对 `Plan.rz`（`W = p.built.K`） -/

private lemma centralZ_coords : centralZ 0 = 0 ∧ centralZ 1 = -1 := by
  simp [centralZ, vec2]

private lemma rail_negX_labels (p : Plan) : p.u (-p.X) = 2 * p.X ∧ p.v (-p.X) = 0 := by
  constructor
  · simp [Plan.u, labelTop]
  · simp [Plan.v, labelBot]

/-- 基点 `(centralZ, 0)` 对整个主上轨 `p.upper (-p.X)`（直接由 `Lean24L` 得到）。 -/
theorem agrees_upper_rz_base_K (p : Plan) {g : ℝ} (hg : g ∈ Icc (-p.X) p.G) :
    Agrees p.built p.built.K (p.s.rail 1 g, p.u g) (centralZ, 0) := by
  have h := Lean24L.tiles_primary_upper_lower_K p
    (p.s.rail 1 g, p.u g) ⟨g, hg, rfl⟩
    (p.s.rail (-1) (-p.X), p.v (-p.X)) ⟨-p.X, ⟨le_rfl, p.pars.hXG⟩, rfl⟩
  rwa [p.ideal.bot, (rail_negX_labels p).2] at h

/-- 上轨起点 `g = -p.X`（`centralC p.X`）对所有 `rz` 保护点：由精确距离 `2X < dist` 直接排除。 -/
theorem agrees_upper_start_rz_guard_K (p : Plan) (i : ℕ) :
    Agrees p.built p.built.K (p.s.rail 1 (-p.X), p.u (-p.X))
      (Layer20.guard (centralZ, 0) (-(π / 2)) 0.18 (fun _ => 0) i) := by
  apply agrees_of_label_diff_le_dist p p.built.K
  set t : ℝ := (0.18 : ℝ) * ((1.18 : ℝ) ^ i)⁻¹
  have ht_pos : 0 < t := (guard_step_bounds i).1
  have hlab := rail_negX_labels p
  have hX_pos : 0 < p.X := by linarith [p.pars.hX_bounds.1]
  have hdist0 : dist (p.s.rail 1 (-p.X)) centralZ = 2 * p.X := by
    have h := gate_label_diff_eq_dist_first p ⟨le_rfl, p.pars.hXG⟩
    rw [p.ideal.bot, hlab.1, hlab.2, sub_zero, abs_of_pos (by linarith)] at h
    exact h.symm
  have hlabel_eq : |((Layer20.guard (centralZ, 0) (-(π / 2)) 0.18 (fun _ => 0) i).2) - p.u (-p.X)| =
      2 * p.X := by
    dsimp only [Layer20.guard]
    rw [mul_zero, add_zero, hlab.1, zero_sub, abs_neg, abs_of_pos (by linarith : 0 < 2 * p.X)]
  rw [hlabel_eq]
  have hC1 : 0 < p.s.rail 1 (-p.X) 1 := by
    rw [p.ideal.top]
    have hc1 : centralC p.X 1 = 2 * p.X ^ 2 - 1 := by
      simp [centralC, unitVec_one, Real.sin_pi_div_two_sub, Real.cos_two_mul, p.pars.hcosX]
    rw [hc1]
    have hXlo : (0.739 : ℝ) < p.X := by linarith [p.pars.hX_bounds.1]
    nlinarith only [hXlo]
  have hsq : (2 * p.X) ^ 2 ≤
      dist (p.s.rail 1 (-p.X)) (guardRayPt centralZ (-(π / 2)) 0.18 1.18 i) ^ 2 := by
    rw [← hdist0, dist_eq_norm, dist_eq_norm, norm2, norm2]
    unfold guardRayPt
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      centralZ_coords.1, centralZ_coords.2, unitVec_neg_pi_div_two.1, unitVec_neg_pi_div_two.2]
    have ht_eq : (0.18 : ℝ) * ((1.18 : ℝ) ^ i)⁻¹ = t := rfl
    rw [ht_eq]
    nlinarith only [ht_pos, hC1, sq_nonneg t]
  have hdist_nn : 0 ≤ dist (p.s.rail 1 (-p.X)) (guardRayPt centralZ (-(π / 2)) 0.18 1.18 i) :=
    dist_nonneg
  change 2 * p.X ≤ dist (p.s.rail 1 (-p.X)) (guardRayPt centralZ (-(π / 2)) 0.18 1.18 i)
  nlinarith only [hX_pos, hdist_nn, hsq]

/-- 上轨严格内点 `g ∈ Ioo (-p.X) p.G` 对所有 `rz` 保护点无 `Support p.built.K`。 -/
theorem no_support_upper_interior_rz_guard_K (p : Plan) {g s : ℝ} {v : P} (i : ℕ)
    (hg : g ∈ Ioo (-p.X) p.G)
    (hsupp : Support p.built.K (p.s.rail 1 g)
      (guardRayPt centralZ (-(π / 2)) 0.18 1.18 i) s v) : False := by
  set t : ℝ := (0.18 : ℝ) * ((1.18 : ℝ) ^ i)⁻¹
  have ht_pos : 0 < t := (guard_step_bounds i).1
  have hg_strip : g ∈ Ioo p.s.lo p.s.hi :=
    ⟨lt_of_lt_of_le p.pars.hlo hg.1.le, lt_of_le_of_lt hg.2.le p.pars.hhi⟩
  have hg_icc : g ∈ Icc (-p.X) p.G := Ioo_subset_Icc_self hg
  have hg_times : g ∈ times p.X := first_sub_times p hg_icc
  have hgb := global_box_G p hg_times
  have hmem : ∀ᶠ u in 𝓝 g, p.s.rail 1 u ∈ p.built.K :=
    Filter.mem_of_superset (Ioo_mem_nhds hg.1 hg.2) fun u hu =>
      upper_rail_mem_K p (Ioo_subset_Icc_self hu)
  have hmate : p.s.rail (-1) g ∈ p.built.K := lower_rail_mem_K p hg_icc
  have hZ_mem : centralZ ∈ p.built.K := by
    rw [← p.ideal.bot]; exact lower_rail_mem_K p ⟨le_rfl, p.pars.hXG⟩
  have hnorm_d : ‖unitVec (-(π / 2))‖ = 1 := norm_unitVec _
  have hneg : ⟪p.s.normal 1 g,
      (centralZ + t • unitVec (-(π / 2))) - p.s.rail 1 g⟫ < 0 := by
    rw [dot2]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      centralZ_coords.1, centralZ_coords.2, unitVec_neg_pi_div_two.1, unitVec_neg_pi_div_two.2]
    nlinarith [hgb.n1x_lo, hgb.n1y_lo, hgb.p1x_lo, hgb.p1y_lo, ht_pos]
  have hdp : 0 ≤ ⟪unitVec (-(π / 2)), centralZ - p.s.rail 1 g⟫ := by
    rw [dot2]
    simp only [PiLp.sub_apply, centralZ_coords.1, centralZ_coords.2,
      unitVec_neg_pi_div_two.1, unitVec_neg_pi_div_two.2]
    linarith [hgb.p1y_lo]
  have hdO : 0 ≤ ⟪unitVec (-(π / 2)), centralZ - p.s.O g⟫ := by
    rw [dot2]
    simp only [PiLp.sub_apply, centralZ_coords.1, centralZ_coords.2,
      unitVec_neg_pi_div_two.1, unitVec_neg_pi_div_two.2]
    have hO1 : p.s.O g 1 = My p g - p.s.r g * p.s.c g * Real.sin g := by
      have h := (center hg_times).2; linarith
    have hsin_neg : Real.sin g < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hg_times.2])
        (by linarith [hg_times.1, p.pars.hX_bounds.2, Real.pi_gt_three])
    have hr_pos : 0 < p.s.r g := p.s.hr_pos g (Ioo_subset_Icc_self hg_strip)
    have hc_pos : 0 < p.s.c g := p.s.c_pos (Ioo_subset_Icc_self hg_strip)
    have hterm : 0 < -(p.s.r g * p.s.c g * Real.sin g) := by
      nlinarith [mul_pos hr_pos hc_pos, hsin_neg]
    linarith [hgb.My_lo, hO1, hterm]
  exact no_support_rail_ray_of_normal_segment p.s (by norm_num) hg_strip hmem hmate hZ_mem
    ht_pos hnorm_d hneg hdp hdO hsupp

/-- 上轨终点 `g = p.G`（`p.T`）对所有 `rz` 保护点：`Four` 见证 `(p.bot, centralZ)`。 -/
theorem four_upper_end_rz_guard_K (p : Plan) (i : ℕ) :
    Four p.built.K p.T (guardRayPt centralZ (-(π / 2)) 0.18 1.18 i) := by
  set t : ℝ := (0.18 : ℝ) * ((1.18 : ℝ) ^ i)⁻¹
  obtain ⟨ht_pos, ht_le⟩ : 0 < t ∧ t ≤ 0.18 := guard_step_bounds i
  have hB_mem : p.bot ∈ p.built.K := lower_rail_mem_K p ⟨p.pars.hXG, le_rfl⟩
  have hZ_mem : centralZ ∈ p.built.K := by
    rw [← p.ideal.bot]; exact lower_rail_mem_K p ⟨le_rfl, p.pars.hXG⟩
  have hTb := T_bounds p
  have hBb := B_bounds p
  refine ⟨p.bot, hB_mem, centralZ, hZ_mem, ?_, ?_, ?_⟩
  · unfold guardRayPt turn
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      centralZ_coords.1, centralZ_coords.2, unitVec_neg_pi_div_two.1, unitVec_neg_pi_div_two.2]
    change (0 + t * 0 - p.T 0) * (p.bot 1 - p.T 1) -
      (-1 + t * -1 - p.T 1) * (p.bot 0 - p.T 0) > 0
    nlinarith only [hTb.1, hTb.2.1, hTb.2.2.1, hTb.2.2.2, hBb.1, hBb.2.1, hBb.2.2.1, hBb.2.2.2, ht_pos, ht_le]
  · unfold guardRayPt turn
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      centralZ_coords.1, centralZ_coords.2, unitVec_neg_pi_div_two.1, unitVec_neg_pi_div_two.2]
    change (0 + t * 0 - p.T 0) * (-1 - p.T 1) -
      (-1 + t * -1 - p.T 1) * (0 - p.T 0) < 0
    nlinarith only [hTb.1, ht_pos]
  · set tx : ℝ := p.T 0
    set ty : ℝ := p.T 1
    set bx : ℝ := p.bot 0
    set by_ : ℝ := p.bot 1
    have hfac : inc p.T (guardRayPt centralZ (-(π / 2)) 0.18 1.18 i) p.bot centralZ =
        t * ((bx - tx) * (1 - (tx ^ 2 + ty ^ 2)) +
          tx * ((bx ^ 2 + by_ ^ 2) - (tx ^ 2 + ty ^ 2)) +
          ((bx - tx) * (-1 - ty) - (by_ - ty) * (-tx)) * (2 + t)) := by
      unfold inc guardRayPt turn
      simp only [norm2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        centralZ_coords.1, centralZ_coords.2, unitVec_neg_pi_div_two.1, unitVec_neg_pi_div_two.2]
      change ((0 + t * 0 - tx) * (by_ - ty) - (-1 + t * -1 - ty) * (bx - tx)) *
          (0 * 0 + (-1) * (-1) - (tx * tx + ty * ty)) -
        ((0 + t * 0 - tx) * (-1 - ty) - (-1 + t * -1 - ty) * (0 - tx)) *
          (bx * bx + by_ * by_ - (tx * tx + ty * ty)) +
        ((bx - tx) * (-1 - ty) - (by_ - ty) * (0 - tx)) *
          ((0 + t * 0) * (0 + t * 0) + (-1 + t * -1) * (-1 + t * -1) - (tx * tx + ty * ty)) = _
      ring
    rw [hfac]
    have hTsq : (1.099 : ℝ) < tx ^ 2 + ty ^ 2 ∧ tx ^ 2 + ty ^ 2 < 1.103 := by
      constructor <;> nlinarith only [hTb.1, hTb.2.1, hTb.2.2.1, hTb.2.2.2]
    have hBsq : (1.356 : ℝ) < bx ^ 2 + by_ ^ 2 ∧ bx ^ 2 + by_ ^ 2 < 1.360 := by
      constructor <;> nlinarith only [hBb.1, hBb.2.1, hBb.2.2.1, hBb.2.2.2]
    have hturn : (bx - tx) * (-1 - ty) - (by_ - ty) * (-tx) < -0.57 := by
      nlinarith only [hTb.1, hTb.2.1, hTb.2.2.1, hTb.2.2.2, hBb.1, hBb.2.1, hBb.2.2.1, hBb.2.2.2]
    have hc1 : (bx - tx) * (1 - (tx ^ 2 + ty ^ 2)) < 0.03 := by
      nlinarith only [hTb.2.1, hBb.1, hTsq.1, hTsq.2]
    have hc2 : tx * ((bx ^ 2 + by_ ^ 2) - (tx ^ 2 + ty ^ 2)) < 0.28 := by
      nlinarith only [hTb.1, hTb.2.1, hTsq.1, hBsq.2]
    have hc3 : ((bx - tx) * (-1 - ty) - (by_ - ty) * (-tx)) * (2 + t) < -1.14 := by
      have h1 := mul_lt_mul_of_pos_right hturn (by linarith only [ht_pos] : (0 : ℝ) < 2 + t)
      linarith only [h1, ht_pos]
    exact mul_neg_of_pos_of_neg ht_pos (by linarith only [hc1, hc2, hc3])

/-- **第一主结论**：`Tiles p.built p.built.K (p.upper (-p.X)) Plan.rz`。 -/
theorem tiles_upper_rz_K (p : Plan) :
    Tiles p.built p.built.K (p.upper (-p.X)) Plan.rz := by
  rintro _ ⟨g, hg, rfl⟩ q hq
  rcases hq with rfl | ⟨i, rfl⟩
  · exact agrees_upper_rz_base_K p hg
  · rcases hg.1.eq_or_lt with hg_lo | hg_gt
    · rw [← hg_lo]; exact agrees_upper_start_rz_guard_K p i
    · rcases hg.2.eq_or_lt with hg_hi | hg_lt
      · rw [hg_hi]
        exact agrees_of_no_support p p.built.K fun s v hs =>
          excludes_four hs (four_upper_end_rz_guard_K p i)
      · exact agrees_of_no_support p p.built.K fun s v hs =>
          no_support_upper_interior_rz_guard_K p i ⟨hg_gt, hg_lt⟩ hs

/-- 对称版本：`Tiles p.built p.built.K Plan.rz (p.upper (-p.X))`。 -/
theorem tiles_rz_upper_K (p : Plan) :
    Tiles p.built p.built.K Plan.rz (p.upper (-p.X)) :=
  tiles_symm (tiles_upper_rz_K p)

/-! ## 5. 第二目标：`p.lower (-p.X)` 对 `p.rt`（`W = p.built.K`） -/

/-- 基点 `p.topSite` 对整个主下轨 `p.lower (-p.X)`（直接由 `Lean24L` 得到）。 -/
theorem agrees_lower_rt_base_K (p : Plan) {g : ℝ} (hg : g ∈ Icc (-p.X) p.G) :
    Agrees p.built p.built.K (p.s.rail (-1) g, p.v g) p.topSite :=
  Lean24L.tiles_primary_lower_upper_K p
    (p.s.rail (-1) g, p.v g) ⟨g, hg, rfl⟩
    p.topSite ⟨p.G, ⟨p.pars.hXG, le_rfl⟩, rfl⟩

/-- 下轨终点 `g = p.G`（`p.bot`）对所有 `rt` 保护点：由精确二次差证明 `|Δlabel| ≤ dist`。 -/
theorem agrees_lower_end_rt_guard_K (p : Plan) (i : ℕ) :
    Agrees p.built p.built.K (p.s.rail (-1) p.G, p.v p.G)
      (guard p.topSite 0.688 0.18 coeffT i) := by
  apply agrees_of_label_diff_le_dist p p.built.K
  set t : ℝ := (0.18 : ℝ) * ((1.18 : ℝ) ^ i)⁻¹
  set σ : ℝ := coeffT i
  obtain ⟨ht_pos, ht_le⟩ : 0 < t ∧ t ≤ 0.18 := guard_step_bounds i
  obtain ⟨hσ_lo, hσ_hi⟩ : (-0.26 : ℝ) ≤ σ ∧ σ ≤ 0.09 := coeffT_bounds i
  have hTb := T_bounds p
  have hBb := B_bounds p
  have hc := cos_0688_bounds
  have hs := sin_0688_bounds
  have hgap_pos : 0 < p.u p.G - p.v p.G := by
    have hlab := DT.Radial21.labels (first_sub_times p ⟨p.pars.hXG, le_rfl⟩)
    have hr := p.s.hr_pos p.G p.pars.hG_mem
    have hx := p.s.x_pos p.pars.hG_mem
    have heq : p.u p.G - p.v p.G = 2 * p.s.r p.G * p.s.x p.G := by
      have : p.u p.G - p.v p.G = 2 * rho p p.G := by linarith [hlab.1, hlab.2]
      unfold rho at this; linarith
    rw [heq]; positivity
  have hdist0 : p.u p.G - p.v p.G = dist p.bot p.T := by
    have h := gate_label_diff_eq_dist_first p ⟨p.pars.hXG, le_rfl⟩
    rw [abs_of_pos hgap_pos, dist_comm] at h
    exact h
  have hdist0_hi : dist p.bot p.T < 0.80 := by
    have hsq : dist p.bot p.T ^ 2 < (0.80 : ℝ) ^ 2 := by
      rw [dist_eq_norm, norm2]; simp only [PiLp.sub_apply]
      nlinarith [hTb.1, hTb.2.1, hTb.2.2.1, hTb.2.2.2, hBb.1, hBb.2.1, hBb.2.2.1, hBb.2.2.2]
    nlinarith [dist_nonneg (x := p.bot) (y := p.T)]
  have hdist0_lo : 0.70 < dist p.bot p.T := by
    have hsq : (0.70 : ℝ) ^ 2 < dist p.bot p.T ^ 2 := by
      rw [dist_eq_norm, norm2]; simp only [PiLp.sub_apply]
      nlinarith [hTb.1, hTb.2.1, hTb.2.2.1, hTb.2.2.2, hBb.1, hBb.2.1, hBb.2.2.1, hBb.2.2.2]
    nlinarith [dist_nonneg (x := p.bot) (y := p.T)]
  have hdh_pos : 0 < (p.u p.G - p.v p.G) + t * σ := by
    have h1 : t * (-0.26 : ℝ) ≤ t * σ := mul_le_mul_of_nonneg_left hσ_lo ht_pos.le
    rw [hdist0]; linarith only [hdist0_lo, h1, ht_le]
  have hlabel_eq : |(Layer20.guard p.topSite 0.688 0.18 coeffT i).2 - p.v p.G| =
      dist p.bot p.T + t * σ := by
    have hrew : (Layer20.guard p.topSite 0.688 0.18 coeffT i).2 - p.v p.G =
        (p.u p.G - p.v p.G) + t * σ := by
      change (p.u p.G + t * σ) - p.v p.G = (p.u p.G - p.v p.G) + t * σ; ring
    rw [hrew, abs_of_pos hdh_pos, hdist0]
  rw [hlabel_eq]
  have hdot_pos : 0.60 < ⟪unitVec 0.688, p.T - p.bot⟫ := by
    rw [dot2, unitVec_zero, unitVec_one]; simp only [PiLp.sub_apply]
    nlinarith only [hTb.1, hTb.2.1, hTb.2.2.1, hTb.2.2.2, hBb.1, hBb.2.1, hBb.2.2.1, hBb.2.2.2,
      hc.1, hc.2, hs.1, hs.2]
  have hsq_diff : (dist p.bot p.T + t * σ) ^ 2 ≤
      dist p.bot (guardRayPt p.T 0.688 0.18 1.18 i) ^ 2 := by
    have hrew : p.bot - guardRayPt p.T 0.688 0.18 1.18 i =
        (p.bot - p.T) - t • unitVec 0.688 := by
      unfold guardRayPt; dsimp only [t]; module
    have hnorm_rhs : dist p.bot (guardRayPt p.T 0.688 0.18 1.18 i) ^ 2 =
        ‖(p.bot - p.T) - t • unitVec 0.688‖ ^ 2 := by
      rw [dist_eq_norm, hrew]
    rw [hnorm_rhs, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos,
      norm_unitVec, mul_one, ← dist_eq_norm, real_inner_smul_right]
    have hsign : ⟪p.bot - p.T, unitVec 0.688⟫ = -⟪unitVec 0.688, p.T - p.bot⟫ := by
      rw [real_inner_comm, show p.bot - p.T = -(p.T - p.bot) by module, inner_neg_right]
    rw [hsign]
    have hds : dist p.bot p.T * σ ≤ dist p.bot p.T * 0.09 :=
      mul_le_mul_of_nonneg_left hσ_hi dist_nonneg
    have hlin : 0 ≤ 2 * (⟪unitVec 0.688, p.T - p.bot⟫ - dist p.bot p.T * σ) := by
      linarith only [hdot_pos, hds, hdist0_hi]
    have hquad : 0 ≤ 1 - σ ^ 2 := by nlinarith only [hσ_lo, hσ_hi]
    have hdiff : dist p.bot p.T ^ 2 - 2 * (t * -⟪unitVec 0.688, p.T - p.bot⟫) + t ^ 2 -
        (dist p.bot p.T + t * σ) ^ 2 =
        t * (2 * (⟪unitVec 0.688, p.T - p.bot⟫ - dist p.bot p.T * σ)) + t ^ 2 * (1 - σ ^ 2) := by
      ring
    linarith only [hdiff, mul_nonneg ht_pos.le hlin, mul_nonneg (sq_nonneg t) hquad]
  have hdist_nn : 0 ≤ dist p.bot (guardRayPt p.T 0.688 0.18 1.18 i) := dist_nonneg
  change dist p.bot p.T + t * σ ≤ dist p.bot (guardRayPt p.T 0.688 0.18 1.18 i)
  nlinarith only [hdh_pos, hdist0, hdist_nn, hsq_diff]

/-- 下轨严格内点 `g ∈ Ioo (-p.X) p.G` 对所有 `rt` 保护点无 `Support p.built.K`。 -/
theorem no_support_lower_interior_rt_guard_K (p : Plan) {g s : ℝ} {v : P} (i : ℕ)
    (hg : g ∈ Ioo (-p.X) p.G)
    (hsupp : Support p.built.K (p.s.rail (-1) g)
      (guardRayPt p.T 0.688 0.18 1.18 i) s v) : False := by
  set t : ℝ := (0.18 : ℝ) * ((1.18 : ℝ) ^ i)⁻¹
  obtain ⟨ht_pos, ht_le⟩ : 0 < t ∧ t ≤ 0.18 := guard_step_bounds i
  have hg_strip : g ∈ Ioo p.s.lo p.s.hi :=
    ⟨lt_of_lt_of_le p.pars.hlo hg.1.le, lt_of_le_of_lt hg.2.le p.pars.hhi⟩
  have hg_icc : g ∈ Icc (-p.X) p.G := Ioo_subset_Icc_self hg
  have hg_times : g ∈ times p.X := first_sub_times p hg_icc
  have hgb := global_box_G p hg_times
  have hmem : ∀ᶠ u in 𝓝 g, p.s.rail (-1) u ∈ p.built.K :=
    Filter.mem_of_superset (Ioo_mem_nhds hg.1 hg.2) fun u hu =>
      lower_rail_mem_K p (Ioo_subset_Icc_self hu)
  have hmate : p.s.rail 1 g ∈ p.built.K := by
    have := upper_rail_mem_K p hg_icc
    simpa using this
  have hT_mem : p.T ∈ p.built.K := upper_rail_mem_K p ⟨p.pars.hXG, le_rfl⟩
  have hneg : ⟪p.s.normal (-1) g,
      (p.T + t • unitVec 0.688) - p.s.rail (-1) g⟫ < 0 := by
    have hrew : (p.T + t • unitVec 0.688) - p.s.rail (-1) g =
        (p.T - p.s.rail (-1) g) + t • unitVec 0.688 := by module
    rw [hrew, inner_add_right, real_inner_smul_right]
    have ht_mul1 : t * ⟪p.s.normal (-1) g, unitVec 0.688⟫ ≤ t * 0.10 :=
      mul_le_mul_of_nonneg_left hgb.nm1_dT_hi ht_pos.le
    linarith only [hgb.nm1_T_hi, ht_mul1, ht_le]
  have hdp : 0 ≤ ⟪unitVec 0.688, p.T - p.s.rail (-1) g⟫ := by linarith only [hgb.dT_pm1_lo]
  have hdO : 0 ≤ ⟪unitVec 0.688, p.T - p.s.O g⟫ := by
    have hM_eq : p.s.O g = vec2 (Mx p g) (My p g) - (p.s.r g * p.s.c g) • eVec g := by
      have hc := center hg_times
      apply PiLp.ext; intro k; fin_cases k
      · simp [vec2, eVec]; linarith only [hc.1]
      · simp [vec2, eVec]; linarith only [hc.2]
    have hrew : p.T - p.s.O g =
        (p.T - vec2 (Mx p g) (My p g)) + (p.s.r g * p.s.c g) • eVec g := by
      rw [hM_eq]; module
    rw [hrew, inner_add_right, real_inner_smul_right, unitVec_eq_eVec, inner_eVec_eVec]
    have hdT_M : 0.20 ≤ ⟪eVec 0.688, p.T - vec2 (Mx p g) (My p g)⟫ := by
      rw [← unitVec_eq_eVec]; exact hgb.dT_M_lo
    have hcos_pos : 0 < Real.cos (0.688 - g) :=
      Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hg_times.2, Real.pi_gt_three],
         by linarith [hg_times.1, p.pars.hX_bounds.2, Real.pi_gt_three]⟩
    have hr_pos : 0 < p.s.r g := p.s.hr_pos g (Ioo_subset_Icc_self hg_strip)
    have hc_pos : 0 < p.s.c g := p.s.c_pos (Ioo_subset_Icc_self hg_strip)
    linarith only [hdT_M, mul_pos (mul_pos hr_pos hc_pos) hcos_pos]
  exact no_support_rail_ray_of_normal_segment p.s (by norm_num) hg_strip hmem hmate hT_mem
    ht_pos (norm_unitVec _) hneg hdp hdO hsupp

/-- 下轨起点 `g = -p.X`（`centralZ`）对所有 `rt` 保护点：`Four` 见证 `(p.T, p.bot)`。 -/
theorem four_lower_start_rt_guard_K (p : Plan) (i : ℕ) :
    Four p.built.K centralZ (guardRayPt p.T 0.688 0.18 1.18 i) := by
  set t : ℝ := (0.18 : ℝ) * ((1.18 : ℝ) ^ i)⁻¹
  obtain ⟨ht_pos, ht_le⟩ : 0 < t ∧ t ≤ 0.18 := guard_step_bounds i
  have hT_mem : p.T ∈ p.built.K := upper_rail_mem_K p ⟨p.pars.hXG, le_rfl⟩
  have hB_mem : p.bot ∈ p.built.K := lower_rail_mem_K p ⟨p.pars.hXG, le_rfl⟩
  have hTb := T_bounds p
  have hBb := B_bounds p
  have hc := cos_0688_bounds
  have hs := sin_0688_bounds
  set dx : ℝ := Real.cos 0.688
  set dy : ℝ := Real.sin 0.688
  set tx : ℝ := p.T 0
  set ty : ℝ := p.T 1
  set bx : ℝ := p.bot 0
  set by_ : ℝ := p.bot 1
  refine ⟨p.T, hT_mem, p.bot, hB_mem, ?_, ?_, ?_⟩
  · unfold guardRayPt turn
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      centralZ_coords.1, centralZ_coords.2, unitVec_zero, unitVec_one]
    have hfac : (tx + t * dx - 0) * (ty - -1) - (ty + t * dy - -1) * (tx - 0) =
        t * (dx * (ty + 1) - dy * tx) := by ring
    change (tx + t * dx - 0) * (ty - -1) - (ty + t * dy - -1) * (tx - 0) > 0
    rw [hfac]
    have hc_pos : 0 < dx * (ty + 1) - dy * tx := by
      nlinarith only [hc.1, hc.2, hs.1, hs.2, hTb.1, hTb.2.1, hTb.2.2.1, hTb.2.2.2]
    exact mul_pos ht_pos hc_pos
  · unfold guardRayPt turn
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      centralZ_coords.1, centralZ_coords.2, unitVec_zero, unitVec_one]
    change (tx + t * dx - 0) * (by_ - -1) - (ty + t * dy - -1) * (bx - 0) < 0
    have htdx : 0 < t * dx := mul_pos ht_pos (by linarith only [hc.1])
    have htdx_hi : t * dx < 0.14 := by
      have h1 : t * dx ≤ 0.18 * dx := mul_le_mul_of_nonneg_right ht_le (by linarith only [hc.1])
      linarith only [h1, hc.2]
    have htdy : 0 < t * dy := mul_pos ht_pos (by linarith only [hs.1])
    nlinarith only [hTb.1, hTb.2.1, hTb.2.2.1, hTb.2.2.2,
      hBb.1, hBb.2.1, hBb.2.2.1, hBb.2.2.2, htdx, htdx_hi, htdy]
  · have hfac : inc centralZ (guardRayPt p.T 0.688 0.18 1.18 i) p.T p.bot =
        t * ((dx * (ty + 1) - dy * tx) * (bx ^ 2 + by_ ^ 2 - 1) -
          (dx * (by_ + 1) - dy * bx) * (tx ^ 2 + ty ^ 2 - 1) +
          (tx * (by_ + 1) - (ty + 1) * bx) *
            (2 * (dx * tx + dy * ty) + t * (dx ^ 2 + dy ^ 2))) := by
      unfold inc guardRayPt turn
      simp only [norm2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        centralZ_coords.1, centralZ_coords.2, unitVec_zero, unitVec_one]
      change ((tx + t * dx - 0) * (ty - -1) - (ty + t * dy - -1) * (tx - 0)) *
          (bx * bx + by_ * by_ - (0 * 0 + (-1) * (-1))) -
        ((tx + t * dx - 0) * (by_ - -1) - (ty + t * dy - -1) * (bx - 0)) *
          (tx * tx + ty * ty - (0 * 0 + (-1) * (-1))) +
        ((tx - 0) * (by_ - -1) - (ty - -1) * (bx - 0)) *
          ((tx + t * dx) * (tx + t * dx) + (ty + t * dy) * (ty + t * dy) -
            (0 * 0 + (-1) * (-1))) = _
      ring
    rw [hfac]
    have hTsq : (1.099 : ℝ) < tx ^ 2 + ty ^ 2 ∧ tx ^ 2 + ty ^ 2 < 1.103 := by
      constructor <;> nlinarith only [hTb.1, hTb.2.1, hTb.2.2.1, hTb.2.2.2]
    have hBsq : (1.356 : ℝ) < bx ^ 2 + by_ ^ 2 ∧ bx ^ 2 + by_ ^ 2 < 1.360 := by
      constructor <;> nlinarith only [hBb.1, hBb.2.1, hBb.2.2.1, hBb.2.2.2]
    have hc1 : dx * (ty + 1) - dy * tx < 0.055 := by
      nlinarith only [hc.1, hc.2, hs.1, hs.2, hTb.1, hTb.2.1, hTb.2.2.1, hTb.2.2.2]
    have hc2 : (-0.39 : ℝ) < dx * (by_ + 1) - dy * bx := by
      nlinarith only [hc.1, hc.2, hs.1, hs.2, hBb.1, hBb.2.1, hBb.2.2.1, hBb.2.2.2]
    have hturn : tx * (by_ + 1) - (ty + 1) * bx < -0.57 := by
      nlinarith only [hTb.1, hTb.2.1, hTb.2.2.1, hTb.2.2.2, hBb.1, hBb.2.1, hBb.2.2.1, hBb.2.2.2]
    have hdotT : (0.75 : ℝ) < dx * tx + dy * ty := by
      nlinarith only [hc.1, hc.2, hs.1, hs.2, hTb.1, hTb.2.1, hTb.2.2.1, hTb.2.2.2]
    have hdsq : dx ^ 2 + dy ^ 2 = 1 := Real.cos_sq_add_sin_sq 0.688
    have ht1 : (dx * (ty + 1) - dy * tx) * (bx ^ 2 + by_ ^ 2 - 1) < 0.025 := by
      nlinarith only [hc1, hBsq.1, hBsq.2]
    have ht2 : -(dx * (by_ + 1) - dy * bx) * (tx ^ 2 + ty ^ 2 - 1) < 0.045 := by
      nlinarith only [hc2, hTsq.1, hTsq.2]
    have ht3 : (tx * (by_ + 1) - (ty + 1) * bx) *
        (2 * (dx * tx + dy * ty) + t * (dx ^ 2 + dy ^ 2)) < -0.85 := by
      rw [hdsq]
      have hpos : 0 < 2 * (dx * tx + dy * ty) + t * 1 := by linarith only [hdotT, ht_pos]
      have h1 := mul_lt_mul_of_pos_right hturn hpos
      linarith only [h1, hdotT, ht_pos]
    exact mul_neg_of_pos_of_neg ht_pos (by linarith only [ht1, ht2, ht3])

/-- **第二主结论**：`Tiles p.built p.built.K (p.lower (-p.X)) p.rt`。 -/
theorem tiles_lower_rt_K (p : Plan) :
    Tiles p.built p.built.K (p.lower (-p.X)) p.rt := by
  rintro _ ⟨g, hg, rfl⟩ q hq
  rcases hq with rfl | ⟨i, rfl⟩
  · exact agrees_lower_rt_base_K p hg
  · rcases hg.1.eq_or_lt with hg_lo | hg_gt
    · dsimp only
      rw [← hg_lo, p.ideal.bot]
      exact agrees_of_no_support p p.built.K fun s v hs =>
        excludes_four hs (four_lower_start_rt_guard_K p i)
    · rcases hg.2.eq_or_lt with hg_hi | hg_lt
      · rw [hg_hi]; exact agrees_lower_end_rt_guard_K p i
      · exact agrees_of_no_support p p.built.K fun s v hs =>
          no_support_lower_interior_rt_guard_K p i ⟨hg_gt, hg_lt⟩ hs

/-- 对称版本：`Tiles p.built p.built.K p.rt (p.lower (-p.X))`。 -/
theorem tiles_rt_lower_K (p : Plan) :
    Tiles p.built p.built.K p.rt (p.lower (-p.X)) :=
  tiles_symm (tiles_lower_rt_K p)

/-! ## 6. 总汇总定理与公理检查 -/

theorem lean25G_summary (p : Plan) :
    Tiles p.built p.built.K (p.upper (-p.X)) Plan.rz ∧
    Tiles p.built p.built.K Plan.rz (p.upper (-p.X)) ∧
    Tiles p.built p.built.K (p.lower (-p.X)) p.rt ∧
    Tiles p.built p.built.K p.rt (p.lower (-p.X)) :=
  ⟨tiles_upper_rz_K p, tiles_rz_upper_K p, tiles_lower_rt_K p, tiles_rt_lower_K p⟩

#print axioms no_support_rail_ray_of_normal_segment
#print axioms agrees_upper_rz_base_K
#print axioms agrees_upper_start_rz_guard_K
#print axioms no_support_upper_interior_rz_guard_K
#print axioms four_upper_end_rz_guard_K
#print axioms tiles_upper_rz_K
#print axioms tiles_rz_upper_K
#print axioms agrees_lower_rt_base_K
#print axioms agrees_lower_end_rt_guard_K
#print axioms no_support_lower_interior_rt_guard_K
#print axioms four_lower_start_rt_guard_K
#print axioms tiles_lower_rt_K
#print axioms tiles_rt_lower_K
#print axioms lean25G_summary

end
end DT.Lean25G
