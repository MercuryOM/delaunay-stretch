import Lean15K_Variation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Lean16E 变分局部逆函数构造与 `opposite_contacts_local_max_impossible` 化简 (`DT.Lean16E`)

在 `DT.Lean15K`（`Lean15K_Variation.lean`）基础上，不修改任何只读文件，独立完成：

1. **一维局部逆函数 `dmFn` 的构造与一、二阶导数推导**：
   - 利用 `meanCostFn` 在 `(0, π)` 上的 `C¹` 光滑性与已证正偏导 `∂M/∂m = H_fn a m > 0`，
     通过 `HasStrictFDerivAt.toOpenPartialHomeomorph` 在局部显式构造逆函数 `mInv` 与
     参数化曲线 `dmFn a m ε := mInv (M₀ - ε) - m`；
   - 证出 `dmFn 0 = 0`、局部精确方程 `meanCostFn h 1 (m + dmFn ε) = M₀ - ε`、
     邻域内合法角度 `0 < m + dmFn ε ∧ a + (m + dmFn ε) < π`、
     邻域内逐点一阶导 `HasDerivAt dmFn (-(1 / meanCost_m_fn h 1 (m + dmFn ε))) ε`、
     `deriv dmFn 0 = -(1 / H_fn a m)`、
     以及二阶导 `HasDerivAt (fun ε => deriv dmFn ε) (-K_fn a m * (1 / H_fn a m) ^ 3) 0`；
   - 证出局部唯一性 `dmFn_unique_ev`：任何满足 `ContinuousAt dm 0`、`dm 0 = 0` 且局部满足
     `meanCostFn h 1 (m + dm ε) = M₀ - ε` 的曲线均在 `𝓝 0` 上等于 `dmFn`。

2. **二维隐函数 `kmFn` 的构造与一阶导数推导**：
   - 对 `G(ε, t) = (ε, meanCostFn h (1 + ε) (m + t))` 在 `(0, 0)` 处利用 `C¹` 光滑性与
     已证偏导 `∂M/∂k = -f_fn a m`、`∂M/∂m = H_fn a m > 0` 构造局部逆函数；
   - 导出 `kmFn 0 = 0`、局部精确方程 `meanCostFn h (1 + ε) (m + kmFn ε) = M₀`、
     `HasDerivAt kmFn (f_fn a m / H_fn a m) 0` 及局部唯一性 `kmFn_unique_ev`。

3. **局部化 `hasDerivAt_D_base_second_ev` 与无逆函数假设的 `opposite_contacts_local_max_impossible`**：
   - 将 `Lean15K` 的全局假设 `∀ t, HasDerivAt dmᵢ (deriv dmᵢ t) t` 放宽为局部 `∀ᶠ t in 𝓝 0`；
   - 直接代入构造出的 `G.dm₁, G.dm₂, G.km₁, G.km₂`，**完全消除**原
     `DT.Lean15K.GeomOppositeContacts.opposite_contacts_local_max_impossible` 中的全部
     逆函数假设（`h10, h20, hd1, hd2, h1', h2', h1'', h2'', hk10, hk20, hk1, hk2`）；
   - 同时提供 `opposite_contacts_local_max_impossible_of_cost_eq`，对任意满足成本方程的
     连续局部曲线（无需预先假设可微性与导数公式）直接归约导出 `False`。

所有定理零 `sorry`/`admit`/`native_decide`/自定义公理，仅依赖 `[propext, Classical.choice, Quot.sound]`。
-/

namespace DT.Lean16E

open Real Filter Topology
open DelaunayLean.Section6
open DT.UpperRedTeam
open DT.Lean15K

/-! ## 第一部分：`meanCostFn` 的光滑性与局部一维逆函数 `dmFn` -/

/-- 归一化几何参数 `h = sin (a + m) / sin a` -/
noncomputable def hGeom (a m : ℝ) : ℝ :=
  sin (a + m) / sin a

lemma hGeom_pos {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (ham : a + m < π) :
    0 < hGeom a m := by
  unfold hGeom
  exact div_pos (sin_pos_of_pos_of_lt_pi (by linarith) ham)
    (sin_pos_of_pos_of_lt_pi ha (by linarith))

/-- 当 `h > 0, k > 0, 0 < u < π` 时，根号内 `h² + k² - 2 h k cos u > 0` -/
lemma radSq_pos {h k u : ℝ} (hh : 0 < h) (hk : 0 < k) (hu0 : 0 < u) (hu1 : u < π) :
    0 < h ^ 2 + k ^ 2 - 2 * h * k * cos u := by
  have hcos : cos u = 1 - 2 * sin (u / 2) ^ 2 := by
    have := Real.cos_two_mul (u / 2)
    have hsc := Real.sin_sq_add_cos_sq (u / 2)
    have h2 : 2 * (u / 2) = u := by ring
    rw [h2] at this
    linarith
  have hsu : 0 < sin (u / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [hcos]
  have heq : h ^ 2 + k ^ 2 - 2 * h * k * (1 - 2 * sin (u / 2) ^ 2) =
      (h - k) ^ 2 + 4 * h * k * sin (u / 2) ^ 2 := by ring
  rw [heq]
  positivity

/-- 任意 `(k, u)` 附近（`h > 0, k > 0, 0 < u < π`），`(k, u) ↦ meanCostFn h k u` 是 `C¹` 光滑的 -/
lemma contDiffAt_meanCostFn_ku {h k u : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hu0 : 0 < u) (hu1 : u < π) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ => meanCostFn h p.1 p.2) (k, u) := by
  unfold meanCostFn radFn
  have hq : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => h ^ 2 + p.1 ^ 2 - 2 * h * p.1 * cos p.2) (k, u) := by
    have h1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => p.1) (k, u) := contDiffAt_fst
    have h2 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => p.2) (k, u) := contDiffAt_snd
    exact ((contDiffAt_const.add (h1.pow 2)).sub
      ((contDiffAt_const.mul h1).mul (Real.contDiff_cos.contDiffAt.comp (k, u) h2)))
  have hq_ne : h ^ 2 + k ^ 2 - 2 * h * k * cos u ≠ 0 :=
    (radSq_pos hh hk hu0 hu1).ne'
  have hrt : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => Real.sqrt (h ^ 2 + p.1 ^ 2 - 2 * h * p.1 * cos p.2)) (k, u) :=
    hq.sqrt hq_ne
  have hsin : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => sin p.2) (k, u) :=
    Real.contDiff_sin.contDiffAt.comp (k, u) contDiffAt_snd
  have hsin_ne : sin u ≠ 0 := (sin_pos_of_pos_of_lt_pi hu0 hu1).ne'
  exact (hrt.div hsin hsin_ne).mul contDiffAt_snd

/-- 固定 `h > 0, k = 1`，`u ↦ meanCostFn h 1 u` 在 `m ∈ (0, π)` 处是 `C¹` 光滑的 -/
lemma contDiffAt_meanCostFn_m {h m : ℝ} (hh : 0 < h) (hm0 : 0 < m) (hm1 : m < π) :
    ContDiffAt ℝ 1 (fun u => meanCostFn h 1 u) m := by
  have hku := contDiffAt_meanCostFn_ku hh (by norm_num : (0 : ℝ) < 1) hm0 hm1
  have hpair : ContDiffAt ℝ 1 (fun u : ℝ => ((1 : ℝ), u)) m :=
    contDiffAt_const.prodMk contDiffAt_id
  exact hku.comp m hpair

/-- 一维实数乘以非零常数 `c` 构成的连续线性等价 -/
noncomputable def mulEquivR (c : ℝ) (hc : c ≠ 0) : ℝ ≃L[ℝ] ℝ where
  toFun x := c * x
  invFun y := c⁻¹ * y
  left_inv x := by field_simp [hc]
  right_inv y := by field_simp [hc]
  map_add' x y := mul_add c x y
  map_smul' r x := by simp [smul_eq_mul]; ring
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

lemma mulEquivR_toCLM (c : ℝ) (hc : c ≠ 0) :
    (mulEquivR c hc : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.toSpanSingleton ℝ c := by
  ext; simp [mulEquivR, mul_comm]

/-- 归一化几何处 `u ↦ meanCostFn (hGeom a m) 1 u` 在 `m` 处有严格 Fréchet 导数 `H_fn a m` -/
lemma hasStrictFDerivAt_meanCost_m {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (ham : a + m < π)
    (hbal : m ≤ sin a + sin (a + m)) :
    HasStrictFDerivAt (fun u => meanCostFn (hGeom a m) 1 u)
      (mulEquivR (H_fn a m)
        (H_fn_pos_all ha hm (m_lt_pi_div_two_of_balance ha ham hbal) ham).ne' : ℝ →L[ℝ] ℝ) m := by
  have hh : 0 < hGeom a m := hGeom_pos ha hm ham
  have hcd : ContDiffAt ℝ 1 (fun u => meanCostFn (hGeom a m) 1 u) m :=
    contDiffAt_meanCostFn_m hh hm (by linarith)
  have hd : HasDerivAt (fun u => meanCostFn (hGeom a m) 1 u) (H_fn a m) m :=
    hasDerivAt_meanCost_m ha hm ham
  have hsd : HasStrictDerivAt (fun u => meanCostFn (hGeom a m) 1 u) (H_fn a m) m :=
    hcd.hasStrictDerivAt hd one_ne_zero
  have hH_ne : H_fn a m ≠ 0 :=
    (H_fn_pos_all ha hm (m_lt_pi_div_two_of_balance ha ham hbal) ham).ne'
  rw [mulEquivR_toCLM]
  exact hsd.hasStrictFDerivAt

/-- `u ↦ meanCostFn (hGeom a m) 1 u` 在 `m` 处的局部同胚（由 `HasStrictFDerivAt` 构造） -/
noncomputable def mHomeo (a m : ℝ) (ha : 0 < a) (hm : 0 < m) (ham : a + m < π)
    (hbal : m ≤ sin a + sin (a + m)) : OpenPartialHomeomorph ℝ ℝ :=
  (hasStrictFDerivAt_meanCost_m ha hm ham hbal).toOpenPartialHomeomorph
    (fun u => meanCostFn (hGeom a m) 1 u)

/-- 局部逆函数 `y ↦ m(y)`，满足 `meanCostFn (hGeom a m) 1 (mInv y) = y` -/
noncomputable def mInv (a m : ℝ) (ha : 0 < a) (hm : 0 < m) (ham : a + m < π)
    (hbal : m ≤ sin a + sin (a + m)) : ℝ → ℝ :=
  (mHomeo a m ha hm ham hbal).symm

/-- 由 `meanCostFn` 正偏导局部构造的 `dm` 参数曲线：`dmFn ε = mInv (M₀ - ε) - m` -/
noncomputable def dmFn (a m : ℝ) (ha : 0 < a) (hm : 0 < m) (ham : a + m < π)
    (hbal : m ≤ sin a + sin (a + m)) (ε : ℝ) : ℝ :=
  mInv a m ha hm ham hbal (meanCostFn (hGeom a m) 1 m - ε) - m

section DmProps

variable {a m : ℝ}

private lemma hH_pos (ha : 0 < a) (hm : 0 < m) (ham : a + m < π)
    (hbal : m ≤ sin a + sin (a + m)) : 0 < H_fn a m :=
  H_fn_pos_all ha hm (m_lt_pi_div_two_of_balance ha ham hbal) ham

variable (ha : 0 < a) (hm : 0 < m) (ham : a + m < π) (hbal : m ≤ sin a + sin (a + m))

lemma mHomeo_mem_source : m ∈ (mHomeo a m ha hm ham hbal).source :=
  (hasStrictFDerivAt_meanCost_m ha hm ham hbal).mem_toOpenPartialHomeomorph_source

lemma mHomeo_mem_target :
    meanCostFn (hGeom a m) 1 m ∈ (mHomeo a m ha hm ham hbal).target :=
  (mHomeo a m ha hm ham hbal).map_source (mHomeo_mem_source ha hm ham hbal)

lemma mInv_apply_M0 :
    mInv a m ha hm ham hbal (meanCostFn (hGeom a m) 1 m) = m :=
  (mHomeo a m ha hm ham hbal).left_inv (mHomeo_mem_source ha hm ham hbal)

lemma mInv_right_inv_of_mem {y : ℝ}
    (hy : y ∈ (mHomeo a m ha hm ham hbal).target) :
    meanCostFn (hGeom a m) 1 (mInv a m ha hm ham hbal y) = y :=
  (mHomeo a m ha hm ham hbal).right_inv hy

lemma mInv_continuousAt_of_mem {y : ℝ}
    (hy : y ∈ (mHomeo a m ha hm ham hbal).target) :
    ContinuousAt (mInv a m ha hm ham hbal) y :=
  (mHomeo a m ha hm ham hbal).continuousOn_symm.continuousAt
    ((mHomeo a m ha hm ham hbal).open_target.mem_nhds hy)

lemma dmFn_zero : dmFn a m ha hm ham hbal 0 = 0 := by
  unfold dmFn
  rw [sub_zero, mInv_apply_M0, sub_self]

lemma dmFn_cost_eq_ev :
    ∀ᶠ ε in 𝓝 (0 : ℝ),
      meanCostFn (hGeom a m) 1 (m + dmFn a m ha hm ham hbal ε) =
        meanCostFn (hGeom a m) 1 m - ε := by
  let e := mHomeo a m ha hm ham hbal
  have hcont : ContinuousAt (fun ε : ℝ => meanCostFn (hGeom a m) 1 m - ε) 0 :=
    (continuous_const.sub continuous_id).continuousAt
  have htgt : ∀ᶠ ε in 𝓝 (0 : ℝ), meanCostFn (hGeom a m) 1 m - ε ∈ e.target :=
    hcont.eventually (e.open_target.mem_nhds (by simpa using mHomeo_mem_target ha hm ham hbal))
  filter_upwards [htgt] with ε hε
  unfold dmFn
  have heq : m + (mInv a m ha hm ham hbal (meanCostFn (hGeom a m) 1 m - ε) - m) =
      mInv a m ha hm ham hbal (meanCostFn (hGeom a m) 1 m - ε) := by ring
  rw [heq]
  exact mInv_right_inv_of_mem ha hm ham hbal hε

lemma dmFn_continuousAt_zero : ContinuousAt (dmFn a m ha hm ham hbal) 0 := by
  unfold dmFn
  have h1 : ContinuousAt (fun ε : ℝ => meanCostFn (hGeom a m) 1 m - ε) 0 :=
    (continuous_const.sub continuous_id).continuousAt
  have h2 : ContinuousAt (mInv a m ha hm ham hbal) (meanCostFn (hGeom a m) 1 m - 0) := by
    rw [sub_zero]
    exact mInv_continuousAt_of_mem ha hm ham hbal (mHomeo_mem_target ha hm ham hbal)
  exact (h2.comp h1).sub continuousAt_const

lemma dmFn_valid_angle_ev :
    ∀ᶠ ε in 𝓝 (0 : ℝ),
      0 < m + dmFn a m ha hm ham hbal ε ∧ a + (m + dmFn a m ha hm ham hbal ε) < π := by
  have hcont : ContinuousAt (fun ε => m + dmFn a m ha hm ham hbal ε) 0 :=
    continuousAt_const.add (dmFn_continuousAt_zero ha hm ham hbal)
  have h0 : m + dmFn a m ha hm ham hbal 0 = m := by rw [dmFn_zero]; ring
  have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < m + dmFn a m ha hm ham hbal ε :=
    hcont.eventually (lt_mem_nhds (by dsimp only; rw [h0]; exact hm))
  have h2 : ∀ᶠ ε in 𝓝 (0 : ℝ), a + (m + dmFn a m ha hm ham hbal ε) < π :=
    (continuousAt_const.add hcont).eventually (gt_mem_nhds (by dsimp only [Pi.add_apply]; rw [h0]; exact ham))
  exact h1.and h2

/-- 在 `m` 处 `meanCost_m_fn (hGeom a m) 1 m = H_fn a m` -/
lemma meanCost_m_fn_at_geom {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (ham : a + m < π) :
    meanCost_m_fn (hGeom a m) 1 m = H_fn a m := by
  have hh : 0 < hGeom a m := hGeom_pos ha hm ham
  have h1 := hasDerivAt_meanCostFn_m hm (by linarith) (radSq_pos hh one_pos hm (by linarith))
  have h2 := hasDerivAt_meanCost_m ha hm ham
  exact h1.unique h2

/-- `mInv` 在 `M₀` 的邻域内逐点可导，导数为 `(meanCost_m_fn h 1 (mInv y))⁻¹` -/
lemma mInv_hasDerivAt_ev :
    ∀ᶠ y in 𝓝 (meanCostFn (hGeom a m) 1 m),
      HasDerivAt (mInv a m ha hm ham hbal)
        ((meanCost_m_fn (hGeom a m) 1 (mInv a m ha hm ham hbal y))⁻¹) y := by
  let h := hGeom a m
  let M₀ := meanCostFn h 1 m
  let e := mHomeo a m ha hm ham hbal
  let g := mInv a m ha hm ham hbal
  have hh : 0 < h := hGeom_pos ha hm ham
  have hH_p : 0 < H_fn a m := hH_pos ha hm ham hbal
  have hM0_tgt : M₀ ∈ e.target := mHomeo_mem_target ha hm ham hbal
  have hg_cont0 : ContinuousAt g M₀ := mInv_continuousAt_of_mem ha hm ham hbal hM0_tgt
  have hg0 : g M₀ = m := mInv_apply_M0 ha hm ham hbal
  have hMm_cont : ContinuousAt (fun u => meanCost_m_fn h 1 u) m :=
    (hasDerivAt_meanCost_mm ha hm ham).continuousAt
  have hMm_pos_at : 0 < meanCost_m_fn h 1 m := by
    rw [meanCost_m_fn_at_geom ha hm ham]; exact hH_p
  have hMm_pos_u : ∀ᶠ u in 𝓝 m, 0 < meanCost_m_fn h 1 u :=
    hMm_cont.eventually (lt_mem_nhds hMm_pos_at)
  have htgt_ev : ∀ᶠ y in 𝓝 M₀, y ∈ e.target := e.open_target.mem_nhds hM0_tgt
  have hang_ev : ∀ᶠ y in 𝓝 M₀, 0 < g y ∧ g y < π :=
    hg_cont0.eventually (by
      rw [hg0]
      exact (lt_mem_nhds hm).and (gt_mem_nhds (by linarith : m < π)))
  have hMm_pos_ev : ∀ᶠ y in 𝓝 M₀, 0 < meanCost_m_fn h 1 (g y) :=
    hg_cont0.eventually (by rw [hg0]; exact hMm_pos_u)
  filter_upwards [htgt_ev, hang_ev, hMm_pos_ev] with y hy_tgt hy_ang hy_pos
  have hf_d : HasDerivAt (fun t => meanCostFn h 1 t) (meanCost_m_fn h 1 (g y)) (g y) :=
    hasDerivAt_meanCostFn_m hy_ang.1 hy_ang.2 (radSq_pos hh one_pos hy_ang.1 hy_ang.2)
  exact HasDerivAt.of_local_left_inverse
    (mInv_continuousAt_of_mem ha hm ham hbal hy_tgt)
    hf_d hy_pos.ne'
    (by
      filter_upwards [e.open_target.mem_nhds hy_tgt] with y' hy'
      exact mInv_right_inv_of_mem ha hm ham hbal hy')

/-- `dmFn` 在 `0` 的邻域内逐点可导，且导数为 `-(meanCost_m_fn h 1 (m + dmFn ε))⁻¹` -/
lemma dmFn_hasDerivAt_ev :
    ∀ᶠ ε in 𝓝 (0 : ℝ),
      HasDerivAt (dmFn a m ha hm ham hbal)
        (-(meanCost_m_fn (hGeom a m) 1 (m + dmFn a m ha hm ham hbal ε))⁻¹) ε := by
  have hsub_cont : ContinuousAt (fun ε : ℝ => meanCostFn (hGeom a m) 1 m - ε) 0 :=
    (continuous_const.sub continuous_id).continuousAt
  have hinv_ev : ∀ᶠ ε in 𝓝 (0 : ℝ),
      HasDerivAt (mInv a m ha hm ham hbal)
        ((meanCost_m_fn (hGeom a m) 1
          (mInv a m ha hm ham hbal (meanCostFn (hGeom a m) 1 m - ε)))⁻¹)
        (meanCostFn (hGeom a m) 1 m - ε) :=
    hsub_cont.eventually (by
      dsimp only; rw [sub_zero]
      exact mInv_hasDerivAt_ev ha hm ham hbal)
  filter_upwards [hinv_ev] with ε hε
  have hcomp := (hε.comp ε ((hasDerivAt_id ε).const_sub (meanCostFn (hGeom a m) 1 m))).sub_const m
  refine hcomp.congr_deriv ?_
  have heq : m + dmFn a m ha hm ham hbal ε =
      mInv a m ha hm ham hbal (meanCostFn (hGeom a m) 1 m - ε) := by
    unfold dmFn; ring
  rw [heq]; ring

/-- `dmFn` 在 `0` 处的一阶导数：`dmFn'(0) = -(1 / H_fn a m)` -/
lemma dmFn_hasDerivAt_zero :
    HasDerivAt (dmFn a m ha hm ham hbal) (-(1 / H_fn a m)) 0 := by
  have h0 := (dmFn_hasDerivAt_ev ha hm ham hbal).self_of_nhds
  refine h0.congr_deriv ?_
  rw [dmFn_zero, add_zero, meanCost_m_fn_at_geom ha hm ham, one_div]

lemma dmFn_deriv_zero :
    deriv (dmFn a m ha hm ham hbal) 0 = -(1 / H_fn a m) :=
  (dmFn_hasDerivAt_zero ha hm ham hbal).deriv

/-- 通用引理：若 `d'(ε) = -(g ε)⁻¹` 局部成立、`g 0 = H ≠ 0`、`g = F ∘ u`、`u'(0) = -1/H`、`F'(u 0) = K`，
    则 `d''(0) = -K * (1/H)³`。将 `d, u, F` 全部抽象化以避免内核展开 `dmFn`。 -/
private lemma hasDerivAt_deriv_neg_inv {d u F : ℝ → ℝ} {H K : ℝ}
    (hH : H ≠ 0)
    (hderiv_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), deriv d ε = -(F (u ε))⁻¹)
    (hu_d : HasDerivAt u (-(1 / H)) 0)
    (hF_d : HasDerivAt F K (u 0))
    (hF0 : F (u 0) = H) :
    HasDerivAt (fun ε => deriv d ε) (-K * (1 / H) ^ 3) 0 := by
  have hg_d : HasDerivAt (fun ε => F (u ε)) (K * -(1 / H)) 0 := hF_d.comp 0 hu_d
  have hinv := (hg_d.inv (by rw [hF0]; exact hH)).neg
  have hder_eq : -(-(K * -(1 / H)) / (F (u 0)) ^ 2) = -K * (1 / H) ^ 3 := by
    rw [hF0]; field_simp [hH]
  exact (hinv.congr_deriv hder_eq).congr_of_eventuallyEq hderiv_ev

/-- `dmFn` 在 `0` 处的二阶导数：`dmFn''(0) = -K_fn a m * (1 / H_fn a m) ^ 3` -/
theorem dmFn_hasDerivAt_deriv_zero :
    HasDerivAt (fun ε => deriv (dmFn a m ha hm ham hbal) ε)
      (-K_fn a m * (1 / H_fn a m) ^ 3) 0 := by
  have hH_p : 0 < H_fn a m := hH_pos ha hm ham hbal
  have hderiv_ev : ∀ᶠ ε in 𝓝 (0 : ℝ),
      deriv (dmFn a m ha hm ham hbal) ε =
        -(meanCost_m_fn (hGeom a m) 1 (m + dmFn a m ha hm ham hbal ε))⁻¹ := by
    filter_upwards [dmFn_hasDerivAt_ev ha hm ham hbal] with ε hε
    exact hε.deriv
  have hd0 : dmFn a m ha hm ham hbal 0 = 0 := dmFn_zero ha hm ham hbal
  have hu_d : HasDerivAt (fun ε => m + dmFn a m ha hm ham hbal ε) (-(1 / H_fn a m)) 0 :=
    (dmFn_hasDerivAt_zero ha hm ham hbal).const_add m
  have hMm_d : HasDerivAt (fun t => meanCost_m_fn (hGeom a m) 1 t) (K_fn a m)
      (m + dmFn a m ha hm ham hbal 0) := by
    rw [hd0, add_zero]
    exact hasDerivAt_meanCost_mm ha hm ham
  have hF0 : meanCost_m_fn (hGeom a m) 1 (m + dmFn a m ha hm ham hbal 0) = H_fn a m := by
    rw [hd0, add_zero]
    exact meanCost_m_fn_at_geom ha hm ham
  exact hasDerivAt_deriv_neg_inv hH_p.ne' hderiv_ev hu_d hMm_d hF0

/-- 局部唯一性：任何满足 `ContinuousAt dm 0`、`dm 0 = 0` 且在 `𝓝 0` 上满足
    `meanCostFn h 1 (m + dm ε) = M₀ - ε` 的曲线，均在 `𝓝 0` 上等于 `dmFn`。 -/
theorem dmFn_unique_ev {dm : ℝ → ℝ}
    (hcont : ContinuousAt dm 0) (h0 : dm 0 = 0)
    (heq : ∀ᶠ ε in 𝓝 (0 : ℝ),
      meanCostFn (hGeom a m) 1 (m + dm ε) = meanCostFn (hGeom a m) 1 m - ε) :
    dm =ᶠ[𝓝 (0 : ℝ)] dmFn a m ha hm ham hbal := by
  let e := mHomeo a m ha hm ham hbal
  have hu_cont : ContinuousAt (fun ε => m + dm ε) 0 := continuousAt_const.add hcont
  have hu_mem : ∀ᶠ ε in 𝓝 (0 : ℝ), m + dm ε ∈ e.source :=
    hu_cont.eventually (e.open_source.mem_nhds (by dsimp only; rw [h0, add_zero]; exact mHomeo_mem_source ha hm ham hbal))
  filter_upwards [hu_mem, heq] with ε hε_src hε_eq
  unfold dmFn mInv
  have hleft : e.symm (meanCostFn (hGeom a m) 1 (m + dm ε)) = m + dm ε :=
    e.left_inv hε_src
  rw [hε_eq] at hleft
  change dm ε = e.symm (meanCostFn (hGeom a m) 1 m - ε) - m
  linarith

end DmProps

/-! ## 第二部分：`meanCostFn` 的二维隐函数 `kmFn` 及其一阶导数 -/

/-- 可逆二维三角矩阵 `(u, v) ↦ (u, c * u + d * v)`（`d ≠ 0`） -/
noncomputable def triEquiv (c d : ℝ) (hd : d ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun p := (p.1, c * p.1 + d * p.2)
  invFun q := (q.1, (q.2 - c * q.1) / d)
  left_inv p := by ext; rfl; dsimp; field_simp [hd]; ring
  right_inv q := by ext; rfl; dsimp; field_simp [hd]; ring
  map_add' p q := by ext; dsimp; ring; dsimp; ring
  map_smul' r p := by ext; dsimp; ring; dsimp; ring
  continuous_toFun :=
    continuous_fst.prodMk ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
  continuous_invFun :=
    continuous_fst.prodMk (((continuous_snd.sub (continuous_const.mul continuous_fst))).div_const d)

/-- 平移后的二元平均轨长函数 `F(ε, t) = meanCostFn (hGeom a m) (1 + ε) (m + t)` -/
noncomputable def meanCostShift (a m : ℝ) (p : ℝ × ℝ) : ℝ :=
  meanCostFn (hGeom a m) (1 + p.1) (m + p.2)

/-- 辅助映射 `G(ε, t) = (ε, meanCostFn (hGeom a m) (1 + ε) (m + t))` -/
noncomputable def kmMap (a m : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, meanCostShift a m p)

private lemma eval_fderiv_meanCostShift_fst {a m : ℝ}
    (ha : 0 < a) (hm : 0 < m) (ham : a + m < π)
    {L : (ℝ × ℝ) →L[ℝ] ℝ} (hF_fd : HasFDerivAt (meanCostShift a m) L (0, 0)) :
    L (1, 0) = -f_fn a m := by
  have h1 : HasFDerivAt (ContinuousLinearMap.inl ℝ ℝ ℝ) (ContinuousLinearMap.inl ℝ ℝ ℝ) (0 : ℝ) :=
    (ContinuousLinearMap.inl ℝ ℝ ℝ).hasFDerivAt
  have hF_fd' : HasFDerivAt (meanCostShift a m) L ((ContinuousLinearMap.inl ℝ ℝ ℝ) (0 : ℝ)) := hF_fd
  have hc1 : HasDerivAt (fun t : ℝ => meanCostShift a m (t, 0)) (L (1, 0)) 0 :=
    (hF_fd'.comp (0 : ℝ) h1).hasDerivAt
  have hk : HasDerivAt (fun k => meanCostFn (hGeom a m) k m) (-f_fn a m) (1 + (0 : ℝ)) := by
    rw [add_zero]; exact hasDerivAt_meanCost_k ha hm ham
  have hc2' : HasDerivAt (fun t : ℝ => meanCostFn (hGeom a m) (1 + t) m) (-f_fn a m) 0 :=
    (hk.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add 1)).congr_deriv (by ring)
  have heq : (fun t : ℝ => meanCostShift a m (t, 0)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ => meanCostFn (hGeom a m) (1 + t) m) :=
    Eventually.of_forall fun t => by dsimp only [meanCostShift]; rw [add_zero]
  have hc2 : HasDerivAt (fun t : ℝ => meanCostShift a m (t, 0)) (-f_fn a m) 0 :=
    hc2'.congr_of_eventuallyEq heq
  exact hc1.unique hc2

private lemma eval_fderiv_meanCostShift_snd {a m : ℝ}
    (ha : 0 < a) (hm : 0 < m) (ham : a + m < π)
    {L : (ℝ × ℝ) →L[ℝ] ℝ} (hF_fd : HasFDerivAt (meanCostShift a m) L (0, 0)) :
    L (0, 1) = H_fn a m := by
  have h1 : HasFDerivAt (ContinuousLinearMap.inr ℝ ℝ ℝ) (ContinuousLinearMap.inr ℝ ℝ ℝ) (0 : ℝ) :=
    (ContinuousLinearMap.inr ℝ ℝ ℝ).hasFDerivAt
  have hF_fd' : HasFDerivAt (meanCostShift a m) L ((ContinuousLinearMap.inr ℝ ℝ ℝ) (0 : ℝ)) := hF_fd
  have hc1 : HasDerivAt (fun t : ℝ => meanCostShift a m (0, t)) (L (0, 1)) 0 :=
    (hF_fd'.comp (0 : ℝ) h1).hasDerivAt
  have hm_d : HasDerivAt (fun u => meanCostFn (hGeom a m) 1 u) (H_fn a m) (m + (0 : ℝ)) := by
    rw [add_zero]; exact hasDerivAt_meanCost_m ha hm ham
  have hc2' : HasDerivAt (fun t : ℝ => meanCostFn (hGeom a m) 1 (m + t)) (H_fn a m) 0 :=
    (hm_d.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add m)).congr_deriv (by ring)
  have heq : (fun t : ℝ => meanCostShift a m (0, t)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ => meanCostFn (hGeom a m) 1 (m + t)) :=
    Eventually.of_forall fun t => by dsimp only [meanCostShift]; rw [add_zero]
  have hc2 : HasDerivAt (fun t : ℝ => meanCostShift a m (0, t)) (H_fn a m) 0 :=
    hc2'.congr_of_eventuallyEq heq
  exact hc1.unique hc2

lemma hasStrictFDerivAt_kmMap {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (ham : a + m < π)
    (hbal : m ≤ sin a + sin (a + m)) :
    HasStrictFDerivAt (kmMap a m)
      (triEquiv (-f_fn a m) (H_fn a m)
        (H_fn_pos_all ha hm (m_lt_pi_div_two_of_balance ha ham hbal) ham).ne' :
        (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, 0) := by
  have hh : 0 < hGeom a m := hGeom_pos ha hm ham
  have hH_ne : H_fn a m ≠ 0 :=
    (H_fn_pos_all ha hm (m_lt_pi_div_two_of_balance ha ham hbal) ham).ne'
  have hshift : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => (1 + p.1, m + p.2)) (0, 0) :=
    (contDiffAt_const.add contDiffAt_fst).prodMk (contDiffAt_const.add contDiffAt_snd)
  have hF_cd : ContDiffAt ℝ 1 (meanCostShift a m) (0, 0) := by
    have hku : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => meanCostFn (hGeom a m) p.1 p.2)
        (1 + (0 : ℝ), m + (0 : ℝ)) := by
      rw [add_zero, add_zero]
      exact contDiffAt_meanCostFn_ku hh (by norm_num : (0 : ℝ) < 1) hm (by linarith)
    exact ContDiffAt.comp (g := fun p : ℝ × ℝ => meanCostFn (hGeom a m) p.1 p.2)
      (f := fun p : ℝ × ℝ => (1 + p.1, m + p.2)) (0, 0) hku hshift
  have hF_fd : HasFDerivAt (meanCostShift a m) (fderiv ℝ (meanCostShift a m) (0, 0)) (0, 0) :=
    (hF_cd.differentiableAt one_ne_zero).hasFDerivAt
  have hL_10 := eval_fderiv_meanCostShift_fst ha hm ham hF_fd
  have hL_01 := eval_fderiv_meanCostShift_snd ha hm ham hF_fd
  have hF_sfd : HasStrictFDerivAt (meanCostShift a m)
      (fderiv ℝ (meanCostShift a m) (0, 0)) (0, 0) :=
    hF_cd.hasStrictFDerivAt hF_fd one_ne_zero
  have hmap_sfd : HasStrictFDerivAt (kmMap a m)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ (meanCostShift a m) (0, 0))) (0, 0) :=
    (hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, 0))).prodMk hF_sfd
  have hclm_eq : (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ (meanCostShift a m) (0, 0)) =
      (triEquiv (-f_fn a m) (H_fn a m) hH_ne : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
    ext
    · rfl
    · change fderiv ℝ (meanCostShift a m) (0, 0) (1, 0) = -f_fn a m * 1 + H_fn a m * 0
      rw [hL_10]; ring
    · rfl
    · change fderiv ℝ (meanCostShift a m) (0, 0) (0, 1) = -f_fn a m * 0 + H_fn a m * 1
      rw [hL_01]; ring
  rw [← hclm_eq]
  exact hmap_sfd

/-- `kmMap` 在 `(0, 0)` 处的局部同胚 -/
noncomputable def kmHomeo (a m : ℝ) (ha : 0 < a) (hm : 0 < m) (ham : a + m < π)
    (hbal : m ≤ sin a + sin (a + m)) : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) :=
  (hasStrictFDerivAt_kmMap ha hm ham hbal).toOpenPartialHomeomorph (kmMap a m)

/-- 由二维隐函数定理构造的 `km` 参数曲线，保持 `meanCostFn h (1 + ε) (m + kmFn ε) = M₀` -/
noncomputable def kmFn (a m : ℝ) (ha : 0 < a) (hm : 0 < m) (ham : a + m < π)
    (hbal : m ≤ sin a + sin (a + m)) (ε : ℝ) : ℝ :=
  ((kmHomeo a m ha hm ham hbal).symm (ε, meanCostFn (hGeom a m) 1 m)).2

section KmProps

variable {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (ham : a + m < π)
  (hbal : m ≤ sin a + sin (a + m))

private lemma kmMap_zero (a m : ℝ) :
    kmMap a m (0, 0) = (0, meanCostFn (hGeom a m) 1 m) := by
  simp [kmMap, meanCostShift]

lemma kmHomeo_mem_source : (0, 0) ∈ (kmHomeo a m ha hm ham hbal).source :=
  (hasStrictFDerivAt_kmMap ha hm ham hbal).mem_toOpenPartialHomeomorph_source

lemma kmHomeo_mem_target :
    (0, meanCostFn (hGeom a m) 1 m) ∈ (kmHomeo a m ha hm ham hbal).target := by
  have h := (kmHomeo a m ha hm ham hbal).map_source (kmHomeo_mem_source ha hm ham hbal)
  have hto : (kmHomeo a m ha hm ham hbal) (0, 0) = (0, meanCostFn (hGeom a m) 1 m) :=
    kmMap_zero a m
  rwa [hto] at h

lemma kmFn_zero : kmFn a m ha hm ham hbal 0 = 0 := by
  unfold kmFn
  have h := (kmHomeo a m ha hm ham hbal).left_inv (kmHomeo_mem_source ha hm ham hbal)
  have hto : (kmHomeo a m ha hm ham hbal) (0, 0) = (0, meanCostFn (hGeom a m) 1 m) :=
    kmMap_zero a m
  rw [hto] at h
  rw [h]

lemma kmFn_cost_eq_ev :
    ∀ᶠ ε in 𝓝 (0 : ℝ),
      meanCostFn (hGeom a m) (1 + ε) (m + kmFn a m ha hm ham hbal ε) =
        meanCostFn (hGeom a m) 1 m := by
  let e := kmHomeo a m ha hm ham hbal
  have hline : ContinuousAt (fun ε : ℝ => (ε, meanCostFn (hGeom a m) 1 m)) 0 :=
    (continuous_id.prodMk continuous_const).continuousAt
  have htgt : ∀ᶠ ε in 𝓝 (0 : ℝ), (ε, meanCostFn (hGeom a m) 1 m) ∈ e.target :=
    hline.eventually (e.open_target.mem_nhds (kmHomeo_mem_target ha hm ham hbal))
  filter_upwards [htgt] with ε hε
  have hr : kmMap a m (e.symm (ε, meanCostFn (hGeom a m) 1 m)) =
      (ε, meanCostFn (hGeom a m) 1 m) := e.right_inv hε
  have h1 : (e.symm (ε, meanCostFn (hGeom a m) 1 m)).1 = ε := congrArg Prod.fst hr
  have h2 : meanCostFn (hGeom a m) (1 + (e.symm (ε, meanCostFn (hGeom a m) 1 m)).1)
      (m + (e.symm (ε, meanCostFn (hGeom a m) 1 m)).2) =
      meanCostFn (hGeom a m) 1 m := congrArg Prod.snd hr
  rw [h1] at h2
  exact h2

/-- `kmFn` 在 `0` 处的一阶导数：`kmFn'(0) = f_fn a m / H_fn a m` -/
theorem kmFn_hasDerivAt_zero :
    HasDerivAt (kmFn a m ha hm ham hbal) (f_fn a m / H_fn a m) 0 := by
  have hH_ne : H_fn a m ≠ 0 :=
    (H_fn_pos_all ha hm (m_lt_pi_div_two_of_balance ha ham hbal) ham).ne'
  have hinv_sfd := (hasStrictFDerivAt_kmMap ha hm ham hbal).to_localInverse
  have hline : HasDerivAt (fun ε : ℝ => (ε, meanCostFn (hGeom a m) 1 m)) ((1 : ℝ), (0 : ℝ)) (0 : ℝ) :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (meanCostFn (hGeom a m) 1 m))
  have hkm0 : kmMap a m (0, 0) = (0, meanCostFn (hGeom a m) 1 m) := kmMap_zero a m
  have hinv_fd : HasFDerivAt
      ((hasStrictFDerivAt_kmMap ha hm ham hbal).localInverse (kmMap a m)
        (triEquiv (-f_fn a m) (H_fn a m) hH_ne) (0, 0))
      ((triEquiv (-f_fn a m) (H_fn a m) hH_ne).symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
      (0, meanCostFn (hGeom a m) 1 m) := by
    rw [← hkm0]
    exact hinv_sfd.hasFDerivAt
  have hcomp := hinv_fd.comp_hasDerivAt (0 : ℝ) hline
  have hsnd : HasDerivAt (kmFn a m ha hm ham hbal)
      ((triEquiv (-f_fn a m) (H_fn a m) hH_ne).symm (1, 0)).2 0 :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hcomp
  refine hsnd.congr_deriv ?_
  change (0 - (-f_fn a m) * 1) / H_fn a m = f_fn a m / H_fn a m
  ring

/-- 局部唯一性：任何满足 `ContinuousAt km 0`、`km 0 = 0` 且在 `𝓝 0` 上满足
    `meanCostFn h (1 + ε) (m + km ε) = M₀` 的曲线，均在 `𝓝 0` 上等于 `kmFn`。 -/
theorem kmFn_unique_ev {km : ℝ → ℝ}
    (hcont : ContinuousAt km 0) (h0 : km 0 = 0)
    (heq : ∀ᶠ ε in 𝓝 (0 : ℝ),
      meanCostFn (hGeom a m) (1 + ε) (m + km ε) = meanCostFn (hGeom a m) 1 m) :
    km =ᶠ[𝓝 (0 : ℝ)] kmFn a m ha hm ham hbal := by
  let e := kmHomeo a m ha hm ham hbal
  have hp_cont : ContinuousAt (fun ε : ℝ => (ε, km ε)) 0 := continuousAt_id.prodMk hcont
  have hp_mem : ∀ᶠ ε in 𝓝 (0 : ℝ), (ε, km ε) ∈ e.source :=
    hp_cont.eventually (e.open_source.mem_nhds (by dsimp only; rw [h0]; exact kmHomeo_mem_source ha hm ham hbal))
  filter_upwards [hp_mem, heq] with ε hε_src hε_eq
  have hleft : e.symm (kmMap a m (ε, km ε)) = (ε, km ε) := e.left_inv hε_src
  have hmap : kmMap a m (ε, km ε) = (ε, meanCostFn (hGeom a m) 1 m) := by
    simp [kmMap, meanCostShift, hε_eq]
  rw [hmap] at hleft
  have h2 := congrArg Prod.snd hleft
  exact h2.symm

end KmProps

/-! ## 第三部分：局部化二阶距离导数与 `D_base''(0)` -/

/-- `hasDerivAt_dist2_horiz_second` 的局部版本（仅要求在 `𝓝 0` 上可导） -/
lemma hasDerivAt_dist2_horiz_second_ev {s e : ℝ → ℝ × ℝ} {D sx' sy' ex' ey' sx'' ex'' : ℝ}
    (hD : 0 < D)
    (hs0 : s 0 = (0, 0)) (he0 : e 0 = (D, 0))
    (hs1 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun u => (s u).1) (deriv (fun u => (s u).1) t) t)
    (hs2 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun u => (s u).2) (deriv (fun u => (s u).2) t) t)
    (he1 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun u => (e u).1) (deriv (fun u => (e u).1) t) t)
    (he2 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun u => (e u).2) (deriv (fun u => (e u).2) t) t)
    (hs1_0 : deriv (fun u => (s u).1) 0 = sx')
    (hs2_0 : deriv (fun u => (s u).2) 0 = sy')
    (he1_0 : deriv (fun u => (e u).1) 0 = ex')
    (he2_0 : deriv (fun u => (e u).2) 0 = ey')
    (hs1_2 : HasDerivAt (fun t => deriv (fun u => (s u).1) t) sx'' 0)
    (he1_2 : HasDerivAt (fun t => deriv (fun u => (e u).1) t) ex'' 0)
    (hs2_2 : DifferentiableAt ℝ (fun t => deriv (fun u => (s u).2) t) 0)
    (he2_2 : DifferentiableAt ℝ (fun t => deriv (fun u => (e u).2) t) 0) :
    HasDerivAt (fun t => deriv (fun u => dist2 (s u) (e u)) t)
      ((ey' - sy') ^ 2 / D + (ex'' - sx'')) 0 := by
  let dx : ℝ → ℝ := fun t => (e t).1 - (s t).1
  let dy : ℝ → ℝ := fun t => (e t).2 - (s t).2
  let dx' : ℝ → ℝ := fun t => deriv (fun u => (e u).1) t - deriv (fun u => (s u).1) t
  let dy' : ℝ → ℝ := fun t => deriv (fun u => (e u).2) t - deriv (fun u => (s u).2) t
  let Q : ℝ → ℝ := fun t => dx t ^ 2 + dy t ^ 2
  let R : ℝ → ℝ := fun t => Real.sqrt (Q t)
  have hQ0 : Q 0 = D ^ 2 := by simp [Q, dx, dy, hs0, he0]
  have hQ0_pos : 0 < Q 0 := by rw [hQ0]; positivity
  have hR0 : R 0 = D := by simp [R, hQ0, Real.sqrt_sq hD.le]
  have hdx_d : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt dx (dx' t) t := by
    filter_upwards [he1, hs1] with t ht1 ht2
    exact ht1.sub ht2
  have hdy_d : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt dy (dy' t) t := by
    filter_upwards [he2, hs2] with t ht1 ht2
    exact ht1.sub ht2
  have hQ_d : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt Q (2 * dx t * dx' t + 2 * dy t * dy' t) t := by
    filter_upwards [hdx_d, hdy_d] with t ht1 ht2
    convert (ht1.pow 2).add (ht2.pow 2) using 1
    ring
  have hQ_ne_ev : ∀ᶠ t in 𝓝 (0 : ℝ), Q t ≠ 0 :=
    hQ_d.self_of_nhds.continuousAt.eventually_ne hQ0_pos.ne'
  have hderiv_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
      deriv (fun u => dist2 (s u) (e u)) t = (dx t * dx' t + dy t * dy' t) / R t := by
    filter_upwards [hQ_d, hQ_ne_ev] with t htQ htne
    have hrt : HasDerivAt R ((2 * dx t * dx' t + 2 * dy t * dy' t) / (2 * R t)) t :=
      htQ.sqrt htne
    have hR_eq : (fun u => dist2 (s u) (e u)) = R := rfl
    rw [hR_eq, hrt.deriv]
    ring
  have hnum_d : HasDerivAt (fun t => dx t * dx' t + dy t * dy' t)
      (dx' 0 * dx' 0 + dx 0 * (ex'' - sx'') +
       dy' 0 * dy' 0 + dy 0 * (deriv dy' 0)) 0 := by
    have hdx'_d : HasDerivAt dx' (ex'' - sx'') 0 := he1_2.sub hs1_2
    have hdy'_d : HasDerivAt dy' (deriv dy' 0) 0 := (he2_2.sub hs2_2).hasDerivAt
    convert ((hdx_d.self_of_nhds).mul hdx'_d).add ((hdy_d.self_of_nhds).mul hdy'_d) using 1
    ring
  have hR_d : HasDerivAt R ((2 * dx 0 * dx' 0 + 2 * dy 0 * dy' 0) / (2 * R 0)) 0 :=
    (hQ_d.self_of_nhds).sqrt hQ0_pos.ne'
  have hquot := hnum_d.div hR_d (by rw [hR0]; exact hD.ne')
  have hres : HasDerivAt (fun t => (dx t * dx' t + dy t * dy' t) / R t)
      ((ey' - sy') ^ 2 / D + (ex'' - sx'')) 0 := by
    convert hquot using 1
    have hdx0 : dx 0 = D := by simp [dx, hs0, he0]
    have hdy0 : dy 0 = 0 := by simp [dy, hs0, he0]
    have hdx'0 : dx' 0 = ex' - sx' := by simp [dx', hs1_0, he1_0]
    have hdy'0 : dy' 0 = ey' - sy' := by simp [dy', hs2_0, he2_0]
    rw [hdx0, hdy0, hdx'0, hdy'0, hR0]
    field_simp [hD.ne']
    ring
  exact hres.congr_of_eventuallyEq hderiv_ev

/-- `hasDerivAt_D_base_second` 的局部版本（仅要求 `dm₁, dm₂` 在 `𝓝 0` 上可导） -/
theorem hasDerivAt_D_base_second_ev {ρ : ℝ} (G : GeomOppositeContacts ρ) {dm₁ dm₂ : ℝ → ℝ}
    (h10 : dm₁ 0 = 0) (h20 : dm₂ 0 = 0)
    (hd1 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt dm₁ (deriv dm₁ t) t)
    (hd2 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt dm₂ (deriv dm₂ t) t)
    (h1' : deriv dm₁ 0 = -G.p₁) (h2' : deriv dm₂ 0 = -G.p₂)
    (h1'' : HasDerivAt (fun t => deriv dm₁ t) (-G.K₁ * G.p₁ ^ 3) 0)
    (h2'' : HasDerivAt (fun t => deriv dm₂ t) (-G.K₂ * G.p₂ ^ 3) 0) :
    HasDerivAt (fun t => deriv (G.D_base dm₁ dm₂) t)
      ((G.X₁ * G.p₁ + G.X₂ * G.p₂) ^ 2 / G.D -
        ((G.X₁ + G.W₁ * G.K₁) * G.p₁ ^ 2 + (G.X₂ + G.W₂ * G.K₂) * G.p₂ ^ 2)) 0 := by
  have hs0 : G.startBase dm₁ 0 = (0, 0) := by simp [GeomOppositeContacts.startBase, h10, rot2_zero]
  have he0 : G.endBase dm₂ 0 = (G.D, 0) := by simp [GeomOppositeContacts.endBase, h20, rot2_zero]
  let sx' : ℝ → ℝ := fun t => -deriv dm₁ t * (sin (-dm₁ t) * G.P₁.1 + cos (-dm₁ t) * G.P₁.2)
  let sy' : ℝ → ℝ := fun t => -deriv dm₁ t * (-cos (-dm₁ t) * G.P₁.1 + sin (-dm₁ t) * G.P₁.2)
  let ex' : ℝ → ℝ := fun t => -deriv dm₂ t * (-sin (-dm₂ t) * (G.D - G.P₂.1) + cos (-dm₂ t) * G.P₂.2)
  let ey' : ℝ → ℝ := fun t => -deriv dm₂ t * (cos (-dm₂ t) * (G.D - G.P₂.1) + sin (-dm₂ t) * G.P₂.2)
  have hs1_ev : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun u => (G.startBase dm₁ u).1) (sx' t) t := by
    filter_upwards [hd1] with t ht
    have h := hasDerivAt_const_add_rot2_fst G.P₁.1 (-G.P₁.1, -G.P₁.2) ht.neg
    refine h.congr_deriv ?_
    simp only [Pi.neg_apply, sx']; ring
  have hs2_ev : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun u => (G.startBase dm₁ u).2) (sy' t) t := by
    filter_upwards [hd1] with t ht
    have h := hasDerivAt_const_add_rot2_snd G.P₁.2 (-G.P₁.1, -G.P₁.2) ht.neg
    refine h.congr_deriv ?_
    simp only [Pi.neg_apply, sy']; ring
  have he1_ev : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun u => (G.endBase dm₂ u).1) (ex' t) t := by
    filter_upwards [hd2] with t ht
    have h := hasDerivAt_const_add_rot2_fst G.P₂.1 (G.D - G.P₂.1, -G.P₂.2) ht.neg
    refine h.congr_deriv ?_
    simp only [Pi.neg_apply, ex']; ring
  have he2_ev : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun u => (G.endBase dm₂ u).2) (ey' t) t := by
    filter_upwards [hd2] with t ht
    have h := hasDerivAt_const_add_rot2_snd G.P₂.2 (G.D - G.P₂.1, -G.P₂.2) ht.neg
    refine h.congr_deriv ?_
    simp only [Pi.neg_apply, ey']; ring
  have hds1_ev : (fun t => deriv (fun u => (G.startBase dm₁ u).1) t) =ᶠ[𝓝 (0 : ℝ)] sx' := by
    filter_upwards [hs1_ev] with t ht; exact ht.deriv
  have hds2_ev : (fun t => deriv (fun u => (G.startBase dm₁ u).2) t) =ᶠ[𝓝 (0 : ℝ)] sy' := by
    filter_upwards [hs2_ev] with t ht; exact ht.deriv
  have hde1_ev : (fun t => deriv (fun u => (G.endBase dm₂ u).1) t) =ᶠ[𝓝 (0 : ℝ)] ex' := by
    filter_upwards [he1_ev] with t ht; exact ht.deriv
  have hde2_ev : (fun t => deriv (fun u => (G.endBase dm₂ u).2) t) =ᶠ[𝓝 (0 : ℝ)] ey' := by
    filter_upwards [he2_ev] with t ht; exact ht.deriv
  have hsin_d1 : HasDerivAt (fun t => sin (-dm₁ t)) (cos (-dm₁ 0) * -deriv dm₁ 0) 0 :=
    (hd1.self_of_nhds).neg.sin
  have hcos_d1 : HasDerivAt (fun t => cos (-dm₁ t)) (-sin (-dm₁ 0) * -deriv dm₁ 0) 0 :=
    (hd1.self_of_nhds).neg.cos
  have hsin_d2 : HasDerivAt (fun t => sin (-dm₂ t)) (cos (-dm₂ 0) * -deriv dm₂ 0) 0 :=
    (hd2.self_of_nhds).neg.sin
  have hcos_d2 : HasDerivAt (fun t => cos (-dm₂ t)) (-sin (-dm₂ 0) * -deriv dm₂ 0) 0 :=
    (hd2.self_of_nhds).neg.cos
  have hs1_d : HasDerivAt sx' (G.W₁ * G.K₁ * G.p₁ ^ 2 + G.X₁ * G.p₁ ^ 2) 0 := by
    have hb := (hsin_d1.mul_const G.P₁.1).add (hcos_d1.mul_const G.P₁.2)
    refine ((h1''.neg).mul hb).congr_deriv ?_
    simp only [Pi.add_apply, Pi.neg_apply, h10, h1', neg_zero, sin_zero, cos_zero,
      GeomOppositeContacts.W₁, GeomOppositeContacts.α₁,
      GeomOppositeContacts.X₁, GeomOppositeContacts.p₁]
    ring
  have he1_d : HasDerivAt ex' (-(G.W₂ * G.K₂ * G.p₂ ^ 2 + G.X₂ * G.p₂ ^ 2)) 0 := by
    have hb := (hsin_d2.neg.mul_const (G.D - G.P₂.1)).add (hcos_d2.mul_const G.P₂.2)
    refine ((h2''.neg).mul hb).congr_deriv ?_
    simp only [Pi.add_apply, Pi.neg_apply, h20, h2', neg_zero, sin_zero, cos_zero,
      GeomOppositeContacts.W₂, GeomOppositeContacts.α₂,
      GeomOppositeContacts.X₂, GeomOppositeContacts.p₂]
    ring
  have hs2_diff : DifferentiableAt ℝ sy' 0 :=
    (h1''.neg.differentiableAt).mul
      (((hcos_d1.neg.mul_const G.P₁.1).add (hsin_d1.mul_const G.P₁.2)).differentiableAt)
  have he2_diff : DifferentiableAt ℝ ey' 0 :=
    (h2''.neg.differentiableAt).mul
      (((hcos_d2.mul_const (G.D - G.P₂.1)).add (hsin_d2.mul_const G.P₂.2)).differentiableAt)
  have hmain := hasDerivAt_dist2_horiz_second_ev G.hD hs0 he0
    (by filter_upwards [hs1_ev, hds1_ev] with t ht he; rw [he]; exact ht)
    (by filter_upwards [hs2_ev, hds2_ev] with t ht he; rw [he]; exact ht)
    (by filter_upwards [he1_ev, hde1_ev] with t ht he; rw [he]; exact ht)
    (by filter_upwards [he2_ev, hde2_ev] with t ht he; rw [he]; exact ht)
    hds1_ev.self_of_nhds hds2_ev.self_of_nhds hde1_ev.self_of_nhds hde2_ev.self_of_nhds
    (hs1_d.congr_of_eventuallyEq hds1_ev)
    (he1_d.congr_of_eventuallyEq hde1_ev)
    (hs2_diff.congr_of_eventuallyEq hds2_ev)
    (he2_diff.congr_of_eventuallyEq hde2_ev)
  refine hmain.congr_deriv ?_
  have hsy0 : sy' 0 = -G.X₁ * G.p₁ := by
    simp only [sy', h10, h1', neg_zero, sin_zero, cos_zero,
      GeomOppositeContacts.X₁, GeomOppositeContacts.p₁]
    ring
  have hey0 : ey' 0 = G.X₂ * G.p₂ := by
    simp only [ey', h20, h2', neg_zero, sin_zero, cos_zero,
      GeomOppositeContacts.X₂, GeomOppositeContacts.p₂]
    ring
  rw [hsy0, hey0]; ring

/-! ## 第四部分：消除逆函数假设后的 `opposite_contacts_local_max_impossible` -/

section MainTheorem

variable {ρ : ℝ} (G : GeomOppositeContacts ρ)

/-- 由 `meanCostFn` 正偏导局部构造的左侧 `dm₁` 曲线 -/
noncomputable def dm₁ : ℝ → ℝ := dmFn G.a₁ G.m₁ G.ha₁ G.hm₁ G.ham₁ G.hbal₁

/-- 由 `meanCostFn` 正偏导局部构造的右侧 `dm₂` 曲线 -/
noncomputable def dm₂ : ℝ → ℝ := dmFn G.a₂ G.m₂ G.ha₂ G.hm₂ G.ham₂ G.hbal₂

/-- 由 `meanCostFn` 二维隐函数局部构造的左侧 `km₁` 曲线 -/
noncomputable def km₁ : ℝ → ℝ := kmFn G.a₁ G.m₁ G.ha₁ G.hm₁ G.ham₁ G.hbal₁

/-- 由 `meanCostFn` 二维隐函数局部构造的右侧 `km₂` 曲线 -/
noncomputable def km₂ : ℝ → ℝ := kmFn G.a₂ G.m₂ G.ha₂ G.hm₂ G.ham₂ G.hbal₂

lemma dm₁_cost_eq_ev :
    ∀ᶠ ε in 𝓝 (0 : ℝ),
      meanCostFn (hGeom G.a₁ G.m₁) 1 (G.m₁ + dm₁ G ε) =
        meanCostFn (hGeom G.a₁ G.m₁) 1 G.m₁ - ε :=
  dmFn_cost_eq_ev G.ha₁ G.hm₁ G.ham₁ G.hbal₁

lemma dm₂_cost_eq_ev :
    ∀ᶠ ε in 𝓝 (0 : ℝ),
      meanCostFn (hGeom G.a₂ G.m₂) 1 (G.m₂ + dm₂ G ε) =
        meanCostFn (hGeom G.a₂ G.m₂) 1 G.m₂ - ε :=
  dmFn_cost_eq_ev G.ha₂ G.hm₂ G.ham₂ G.hbal₂

lemma km₁_cost_eq_ev :
    ∀ᶠ ε in 𝓝 (0 : ℝ),
      meanCostFn (hGeom G.a₁ G.m₁) (1 + ε) (G.m₁ + km₁ G ε) =
        meanCostFn (hGeom G.a₁ G.m₁) 1 G.m₁ :=
  kmFn_cost_eq_ev G.ha₁ G.hm₁ G.ham₁ G.hbal₁

lemma km₂_cost_eq_ev :
    ∀ᶠ ε in 𝓝 (0 : ℝ),
      meanCostFn (hGeom G.a₂ G.m₂) (1 + ε) (G.m₂ + km₂ G ε) =
        meanCostFn (hGeom G.a₂ G.m₂) 1 G.m₂ :=
  kmFn_cost_eq_ev G.ha₂ G.hm₂ G.ham₂ G.hbal₂

/-- 消除全部 `dm₁, dm₂, km₁, km₂` 逆函数假设后的端到端排除定理：
    曲线 `dm₁, dm₂, km₁, km₂` 由 `meanCostFn` 的正偏导与隐函数定理直接构造，
    一、二阶导数全部在内核中证出，直接复用 `DT.Lean15K` 与
    `DT.UpperRedTeam.opposite_contacts_second_variation_neg` 导出 `False`。 -/
theorem opposite_contacts_local_max_impossible
    {S₀ : ℝ}
    (hmax_base : IsLocalMax (fun ε => (S₀ - 2 * ε) - ρ * G.D_base (dm₁ G) (dm₂ G) ε) 0)
    (hmax_k : IsLocalMax (fun ε => S₀ - ρ * G.D_k (km₁ G) (km₂ G) ε) 0)
    (hmax_open₁ : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (S₀ - ε) - ρ * G.D_open₁ (dm₂ G) ε ≤ S₀ - ρ * G.D_open₁ (dm₂ G) 0)
    (hmax_open₂ : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (S₀ - ε) - ρ * G.D_open₂ (dm₁ G) ε ≤ S₀ - ρ * G.D_open₂ (dm₁ G) 0) :
    False := by
  have hρ_pos : 0 < ρ := lt_trans (by linarith [Real.pi_pos]) G.hρ
  have h10 : dm₁ G 0 = 0 := dmFn_zero G.ha₁ G.hm₁ G.ham₁ G.hbal₁
  have h20 : dm₂ G 0 = 0 := dmFn_zero G.ha₂ G.hm₂ G.ham₂ G.hbal₂
  have h1 : HasDerivAt (dm₁ G) (-1 / G.H₁) 0 := by
    have := dmFn_hasDerivAt_zero G.ha₁ G.hm₁ G.ham₁ G.hbal₁
    refine this.congr_deriv ?_; unfold GeomOppositeContacts.H₁; ring
  have h2 : HasDerivAt (dm₂ G) (-1 / G.H₂) 0 := by
    have := dmFn_hasDerivAt_zero G.ha₂ G.hm₂ G.ham₂ G.hbal₂
    refine this.congr_deriv ?_; unfold GeomOppositeContacts.H₂; ring
  have hd1 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (dm₁ G) (deriv (dm₁ G) t) t := by
    filter_upwards [dmFn_hasDerivAt_ev G.ha₁ G.hm₁ G.ham₁ G.hbal₁] with t ht
    unfold dm₁; rw [ht.deriv]; exact ht
  have hd2 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (dm₂ G) (deriv (dm₂ G) t) t := by
    filter_upwards [dmFn_hasDerivAt_ev G.ha₂ G.hm₂ G.ham₂ G.hbal₂] with t ht
    unfold dm₂; rw [ht.deriv]; exact ht
  have h1' : deriv (dm₁ G) 0 = -G.p₁ := by
    unfold dm₁; rw [dmFn_deriv_zero G.ha₁ G.hm₁ G.ham₁ G.hbal₁]; rfl
  have h2' : deriv (dm₂ G) 0 = -G.p₂ := by
    unfold dm₂; rw [dmFn_deriv_zero G.ha₂ G.hm₂ G.ham₂ G.hbal₂]; rfl
  have h1'' : HasDerivAt (fun t => deriv (dm₁ G) t) (-G.K₁ * G.p₁ ^ 3) 0 :=
    dmFn_hasDerivAt_deriv_zero G.ha₁ G.hm₁ G.ham₁ G.hbal₁
  have h2'' : HasDerivAt (fun t => deriv (dm₂ G) t) (-G.K₂ * G.p₂ ^ 3) 0 :=
    dmFn_hasDerivAt_deriv_zero G.ha₂ G.hm₂ G.ham₂ G.hbal₂
  have hk10 : km₁ G 0 = 0 := kmFn_zero G.ha₁ G.hm₁ G.ham₁ G.hbal₁
  have hk20 : km₂ G 0 = 0 := kmFn_zero G.ha₂ G.hm₂ G.ham₂ G.hbal₂
  have hk1 : HasDerivAt (km₁ G) (G.f₁ / G.H₁) 0 := kmFn_hasDerivAt_zero G.ha₁ G.hm₁ G.ham₁ G.hbal₁
  have hk2 : HasDerivAt (km₂ G) (G.f₂ / G.H₂) 0 := kmFn_hasDerivAt_zero G.ha₂ G.hm₂ G.ham₂ G.hbal₂
  have hWsum : G.W₁ + G.W₂ = 2 / ρ := G.stationarity_W_sum h10 h20 h1 h2 hmax_base
  have hdbal : G.d = G.W₁ * G.f₁ + G.W₂ * G.f₂ := G.stationarity_d_bal hk10 hk20 hk1 hk2 hmax_k
  have hopen₁ := G.hopen_side₁ hWsum h20 h2 hmax_open₁
  have hopen₂ := G.hopen_side₂ hWsum h10 h1 hmax_open₂
  let S₁ := G.toContactSide₁ hopen₁
  let S₂ := G.toContactSide₂ hopen₂
  set Dpp := (G.X₁ * G.p₁ + G.X₂ * G.p₂) ^ 2 / G.D -
    ((G.X₁ + G.W₁ * G.K₁) * G.p₁ ^ 2 + (G.X₂ + G.W₂ * G.K₂) * G.p₂ ^ 2)
  have hneg : Dpp < 0 :=
    opposite_contacts_second_variation_neg G.hD G.hρ G.hφ_lo G.hφ_hi rfl
      S₁ S₂ G.X_sum hWsum hdbal
  -- 证 `D_base` 在 `0` 的邻域内处处可导
  let Q : ℝ → ℝ := fun t =>
    ((G.endBase (dm₂ G) t).1 - (G.startBase (dm₁ G) t).1) ^ 2 +
    ((G.endBase (dm₂ G) t).2 - (G.startBase (dm₁ G) t).2) ^ 2
  have hQ_diff_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ Q t := by
    filter_upwards [hd1, hd2] with t ht1 ht2
    have hs1t := (hasDerivAt_const_add_rot2_fst G.P₁.1 (-G.P₁.1, -G.P₁.2) ht1.neg).differentiableAt
    have hs2t := (hasDerivAt_const_add_rot2_snd G.P₁.2 (-G.P₁.1, -G.P₁.2) ht1.neg).differentiableAt
    have he1t := (hasDerivAt_const_add_rot2_fst G.P₂.1 (G.D - G.P₂.1, -G.P₂.2) ht2.neg).differentiableAt
    have he2t := (hasDerivAt_const_add_rot2_snd G.P₂.2 (G.D - G.P₂.1, -G.P₂.2) ht2.neg).differentiableAt
    exact ((he1t.sub hs1t).pow 2).add ((he2t.sub hs2t).pow 2)
  have hQ0_pos : 0 < Q 0 := by
    have hs0 : G.startBase (dm₁ G) 0 = (0, 0) := by
      simp [GeomOppositeContacts.startBase, h10, rot2_zero]
    have he0 : G.endBase (dm₂ G) 0 = (G.D, 0) := by
      simp [GeomOppositeContacts.endBase, h20, rot2_zero]
    have : Q 0 = G.D ^ 2 := by simp [Q, hs0, he0]
    rw [this]; exact sq_pos_of_pos G.hD
  have hQ_ne_ev : ∀ᶠ t in 𝓝 (0 : ℝ), Q t ≠ 0 :=
    hQ_diff_ev.self_of_nhds.continuousAt.eventually_ne hQ0_pos.ne'
  have hD_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (G.D_base (dm₁ G) (dm₂ G)) t := by
    filter_upwards [hQ_diff_ev, hQ_ne_ev] with t ht htne
    exact ht.sqrt htne
  let Φ : ℝ → ℝ := fun ε => (S₀ - 2 * ε) - ρ * G.D_base (dm₁ G) (dm₂ G) ε
  have hS_d : ∀ t, HasDerivAt (fun ε : ℝ => S₀ - 2 * ε) (-2) t :=
    fun t => (((hasDerivAt_id' t).const_mul 2).const_sub S₀).congr_deriv (by ring)
  have hΦ_ev : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt Φ (deriv Φ t) t := by
    filter_upwards [hD_ev] with t ht
    exact ((hS_d t).differentiableAt.sub (ht.const_mul ρ)).hasDerivAt
  have hΦ_deriv_ev : ∀ᶠ t in 𝓝 (0 : ℝ), deriv Φ t = -2 - ρ * deriv (G.D_base (dm₁ G) (dm₂ G)) t := by
    filter_upwards [hD_ev] with t ht
    exact ((hS_d t).sub (ht.hasDerivAt.const_mul ρ)).deriv
  have hΦ_0 : deriv Φ 0 = 0 := by
    have hD0 := G.hasDerivAt_D_base h10 h20 h1 h2
    have hΦ0 := (hS_d 0).sub (hD0.const_mul ρ)
    have h0 := hmax_base.hasDerivAt_eq_zero hΦ0
    change deriv ((fun ε => S₀ - 2 * ε) - fun y => ρ * G.D_base (dm₁ G) (dm₂ G) y) 0 = 0
    rw [hΦ0.deriv, h0]
  have hD_second := hasDerivAt_D_base_second_ev G h10 h20 hd1 hd2 h1' h2' h1'' h2''
  have hΦ_second : HasDerivAt (fun t => deriv Φ t) (-ρ * Dpp) 0 := by
    have h1 := (hD_second.const_mul ρ).const_sub (-2)
    have h2 : HasDerivAt (fun t => -2 - ρ * deriv (G.D_base (dm₁ G) (dm₂ G)) t) (-ρ * Dpp) 0 :=
      h1.congr_deriv (by ring)
    exact h2.congr_of_eventuallyEq hΦ_deriv_ev
  have hΦpp_le : -ρ * Dpp ≤ 0 :=
    GeomOppositeContacts.second_deriv_nonpos_of_isLocalMax hΦ_ev hΦ_0 hΦ_second hmax_base
  nlinarith

/-- 对任意满足成本方程的连续局部曲线（无需预先假设可微性或导数公式），
    利用局部唯一性归约至构造好的 `dm₁, dm₂, km₁, km₂` 并导出 `False`。 -/
theorem opposite_contacts_local_max_impossible_of_cost_eq
    {S₀ : ℝ}
    {dm₁' dm₂' km₁' km₂' : ℝ → ℝ}
    (hdm₁_cont : ContinuousAt dm₁' 0) (hdm₁_0 : dm₁' 0 = 0)
    (hdm₁_eq : ∀ᶠ ε in 𝓝 (0 : ℝ),
      meanCostFn (hGeom G.a₁ G.m₁) 1 (G.m₁ + dm₁' ε) =
        meanCostFn (hGeom G.a₁ G.m₁) 1 G.m₁ - ε)
    (hdm₂_cont : ContinuousAt dm₂' 0) (hdm₂_0 : dm₂' 0 = 0)
    (hdm₂_eq : ∀ᶠ ε in 𝓝 (0 : ℝ),
      meanCostFn (hGeom G.a₂ G.m₂) 1 (G.m₂ + dm₂' ε) =
        meanCostFn (hGeom G.a₂ G.m₂) 1 G.m₂ - ε)
    (hkm₁_cont : ContinuousAt km₁' 0) (hkm₁_0 : km₁' 0 = 0)
    (hkm₁_eq : ∀ᶠ ε in 𝓝 (0 : ℝ),
      meanCostFn (hGeom G.a₁ G.m₁) (1 + ε) (G.m₁ + km₁' ε) =
        meanCostFn (hGeom G.a₁ G.m₁) 1 G.m₁)
    (hkm₂_cont : ContinuousAt km₂' 0) (hkm₂_0 : km₂' 0 = 0)
    (hkm₂_eq : ∀ᶠ ε in 𝓝 (0 : ℝ),
      meanCostFn (hGeom G.a₂ G.m₂) (1 + ε) (G.m₂ + km₂' ε) =
        meanCostFn (hGeom G.a₂ G.m₂) 1 G.m₂)
    (hmax_base : IsLocalMax (fun ε => (S₀ - 2 * ε) - ρ * G.D_base dm₁' dm₂' ε) 0)
    (hmax_k : IsLocalMax (fun ε => S₀ - ρ * G.D_k km₁' km₂' ε) 0)
    (hmax_open₁ : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (S₀ - ε) - ρ * G.D_open₁ dm₂' ε ≤ S₀ - ρ * G.D_open₁ dm₂' 0)
    (hmax_open₂ : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (S₀ - ε) - ρ * G.D_open₂ dm₁' ε ≤ S₀ - ρ * G.D_open₂ dm₁' 0) :
    False := by
  have heq_d1 : dm₁' =ᶠ[𝓝 (0 : ℝ)] dm₁ G :=
    dmFn_unique_ev G.ha₁ G.hm₁ G.ham₁ G.hbal₁ hdm₁_cont hdm₁_0 hdm₁_eq
  have heq_d2 : dm₂' =ᶠ[𝓝 (0 : ℝ)] dm₂ G :=
    dmFn_unique_ev G.ha₂ G.hm₂ G.ham₂ G.hbal₂ hdm₂_cont hdm₂_0 hdm₂_eq
  have heq_k1 : km₁' =ᶠ[𝓝 (0 : ℝ)] km₁ G :=
    kmFn_unique_ev G.ha₁ G.hm₁ G.ham₁ G.hbal₁ hkm₁_cont hkm₁_0 hkm₁_eq
  have heq_k2 : km₂' =ᶠ[𝓝 (0 : ℝ)] km₂ G :=
    kmFn_unique_ev G.ha₂ G.hm₂ G.ham₂ G.hbal₂ hkm₂_cont hkm₂_0 hkm₂_eq
  have hbase_eq :
      (fun ε => (S₀ - 2 * ε) - ρ * G.D_base (dm₁ G) (dm₂ G) ε) =ᶠ[𝓝 (0 : ℝ)]
      (fun ε => (S₀ - 2 * ε) - ρ * G.D_base dm₁' dm₂' ε) := by
    filter_upwards [heq_d1, heq_d2] with ε h1 h2
    simp [GeomOppositeContacts.D_base, GeomOppositeContacts.startBase,
      GeomOppositeContacts.endBase, h1, h2]
  have hk_eq :
      (fun ε => S₀ - ρ * G.D_k (km₁ G) (km₂ G) ε) =ᶠ[𝓝 (0 : ℝ)]
      (fun ε => S₀ - ρ * G.D_k km₁' km₂' ε) := by
    filter_upwards [heq_k1, heq_k2] with ε h1 h2
    simp [GeomOppositeContacts.D_k, GeomOppositeContacts.startK,
      GeomOppositeContacts.endK, h1, h2]
  have hmax_base' : IsLocalMax (fun ε => (S₀ - 2 * ε) - ρ * G.D_base (dm₁ G) (dm₂ G) ε) 0 := by
    have h0 := hbase_eq.self_of_nhds
    dsimp only at h0
    filter_upwards [hbase_eq, hmax_base] with ε hε hle
    linarith
  have hmax_k' : IsLocalMax (fun ε => S₀ - ρ * G.D_k (km₁ G) (km₂ G) ε) 0 := by
    have h0 := hk_eq.self_of_nhds
    dsimp only at h0
    filter_upwards [hk_eq, hmax_k] with ε hε hle
    linarith
  have hmax_open₁' : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (S₀ - ε) - ρ * G.D_open₁ (dm₂ G) ε ≤ S₀ - ρ * G.D_open₁ (dm₂ G) 0 := by
    filter_upwards [heq_d2.filter_mono nhdsWithin_le_nhds, hmax_open₁] with ε h2 hle
    have h0 : dm₂' 0 = dm₂ G 0 := heq_d2.self_of_nhds
    simpa [GeomOppositeContacts.D_open₁, GeomOppositeContacts.endBase, h2, h0] using hle
  have hmax_open₂' : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (S₀ - ε) - ρ * G.D_open₂ (dm₁ G) ε ≤ S₀ - ρ * G.D_open₂ (dm₁ G) 0 := by
    filter_upwards [heq_d1.filter_mono nhdsWithin_le_nhds, hmax_open₂] with ε h1 hle
    have h0 : dm₁' 0 = dm₁ G 0 := heq_d1.self_of_nhds
    simpa [GeomOppositeContacts.D_open₂, GeomOppositeContacts.startBase, h1, h0] using hle
  exact opposite_contacts_local_max_impossible G hmax_base' hmax_k' hmax_open₁' hmax_open₂'

end MainTheorem

/-! ## 第五部分：`#print axioms` 全量审计 -/

#print axioms radSq_pos
#print axioms contDiffAt_meanCostFn_ku
#print axioms contDiffAt_meanCostFn_m
#print axioms hasStrictFDerivAt_meanCost_m
#print axioms dmFn_zero
#print axioms dmFn_cost_eq_ev
#print axioms dmFn_continuousAt_zero
#print axioms dmFn_valid_angle_ev
#print axioms dmFn_hasDerivAt_ev
#print axioms dmFn_hasDerivAt_zero
#print axioms dmFn_deriv_zero
#print axioms dmFn_hasDerivAt_deriv_zero
#print axioms dmFn_unique_ev
#print axioms hasStrictFDerivAt_kmMap
#print axioms kmFn_zero
#print axioms kmFn_cost_eq_ev
#print axioms kmFn_hasDerivAt_zero
#print axioms kmFn_unique_ev
#print axioms hasDerivAt_dist2_horiz_second_ev
#print axioms hasDerivAt_D_base_second_ev
#print axioms dm₁_cost_eq_ev
#print axioms dm₂_cost_eq_ev
#print axioms km₁_cost_eq_ev
#print axioms km₂_cost_eq_ev
#print axioms opposite_contacts_local_max_impossible
#print axioms opposite_contacts_local_max_impossible_of_cost_eq

end DT.Lean16E
