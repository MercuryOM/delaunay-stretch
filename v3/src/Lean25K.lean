import Lean23H
import Lean23I
import Lean23J
import Lean23L
import Lean23M
import Cxt0Corner

/-!
# Lean25K：共角点 `T`（及所有复制层 `p.rep j T`）两条轨线接缝的完整 `Four` 与 `Tiles` 验证

本模块置于 `namespace DT.Lean25K`，独立完成 `Round25.md` 的 K 组任务：
1. 抽象 `wedge_min` / `pick_guard_min` / `wedge_min_expand` 模板：
   用 `c_lo * min s t ≤ r ≤ c_hi * min s t` 替代 `max s t`，对任意 `s, t > 0`
   及任意比例 `s / t`（包括 `s ≫ t` 或 `t ≫ s`）统一封锁非法支撑，且无需 `s, t` 接近。
2. 通用 Cauchy 中值弦方向角引理：对参数化单位速率曲线 `γ' = speed • dir`、
   `s' = speed > 0`，任意弦平均向量与定常向量 `w` 的 `det2` 与内积均可化归到某个
   中间参数 `c ∈ (a, b)` 的瞬时切向 `dir c`，从而零 `arcsin`、零 Lipschitz 假定导出
   `det2 U V`、`det2 U e`、`det2 e V`、`‖U‖²`、`‖V‖²` 的严格界。
3. 真实短轨 `[p.H, p.G]` 上下法向角单调性与紧包络：
   - `plan_normalAngle_neg_short_bounds`：`p.s.normalAngle (-1) g ∈ Icc (-1088/1000) (-879/1000)`；
   - `plan_normalAngle_pos_short_bounds`：`p.s.normalAngle 1 g ∈ Icc (289/1000) (313/1000)`
     （由 `odeNum + c_lo * odeDen < 0` 在 `Lean23I.certSegs10Short` 的 10 段证书上直接证明
     `p.s.normalAngle 1` 在 `[p.H, p.G]` 上单调递增，第 12 段借助 `p.s.x' ≤ -0.519` 中值二分）。
4. **接缝 0（`T = p.topSite.1`，`W = p.built.K`）**：
   - `seam0_strict_four` / `seam0_strict_agrees`：对**全域** `a ∈ p.upper (-p.X)`、`b ∈ p.rep 1 '' p.lower p.H`，
     只要 `a.1 ≠ p.T ∧ b.1 ≠ p.T`（任意 `s > 0, t > 0` 及任意比例），`p.topSite.1` 与 `p.rt` 中某保护点
     严格给出 `Four p.built.K a.1 b.1` 与 `Agrees p.built p.built.K a b`；
   - `seam0_top_agrees`：`a = p.topSite` 对整条 `p.rep 1 '' p.lower p.H` 无条件闭合（调 `Lean23H`）；
   - `seam0_upper_interior_top_agrees`：`g ∈ Ioc (-p.X) p.G` 的上轨点对 `p.topSite` 无条件闭合（调 `Lean23I`）；
   - `seam0_tiles_of_CT_agrees`：仅差单一点对 `(C, T)` 即闭合全 `Tiles p.built p.built.K (p.upper (-p.X)) (p.rep 1 '' p.lower p.H)`。
5. **接缝 1（`p.rep 1 p.topSite.1`，`W = p.pool` 及 `W = p.built.K`）与所有更高层 `j ≥ 1`**：
   - `seam1_strict_four_pool` / `seam1_strict_agrees_pool`：借助 `wedge_min_expand` 与 `p.rp0`，
     对**全域** `a ∈ p.rep 1 '' p.upper p.H`、`b ∈ p.rep 2 '' p.lower p.H`（`a.1 ≠ p.rep 1 p.T ∧ b.1 ≠ p.rep 1 p.T`）
     给出 `Four p.pool a.1 b.1` 与 `Agrees p.built p.pool a b`；
   - `seam1_top_agrees_pool` 与 `seam1_upper_interior_top_agrees_pool` 分别调 `Lean23H`、`Lean23I`；
   - `seam1_tiles_pool_of_WY_agrees`：仅差单一点对 `(W, Y)` 即闭合全 `Tiles p.built p.pool`；
   - 通过 `Lean23J.agrees_rep_transfer` / `tiles_rep_transfer_pool` / `tiles_rep_transfer_pool_to_K`，
     将严格接缝与完整 `Tiles` 推广至**任意 `j ≥ 1`**（`p.rep j '' p.upper p.H` 对 `p.rep (j + 1) '' p.lower p.H`）。
-/

open Real Set Filter Topology DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open scoped RealInnerProductSpace Classical

namespace DT.Lean25K
noncomputable section

/-! ## 1. 抽象 `wedge_min` 模板（任意正尺度比 `s / t` 通用） -/

/-- `min s t` 版本的广义楔形 `Four` 判据：
    相比 `max s t` 版本，在两曲线夹角不趋近 0° 时仅要求 `c_lo * min s t ≤ w0_rad`，
    从而可统一覆盖 `s ≫ t`（例如 `p.rep 1 '' p.upper p.H` 对 `p.rep 2 '' p.lower p.H`）的整段接缝。 -/
theorem wedge_min {K : Set P} {p q o w : P}
    {s t r cLo cHi α β₁ β₂ ν₁ ν₂ : ℝ}
    (ho : o ∈ K) (hw : w ∈ K) (hs : 0 < s) (ht : 0 < t)
    (hcLo_pos : 0 < cLo)
    (hlo : cLo * min s t ≤ r) (hhi : r ≤ cHi * min s t)
    (hβ₁_pos : 0 < β₁) (hβ₂_pos : 0 < β₂)
    (hν₁_nn : 0 ≤ ν₁) (hν₂_nn : 0 ≤ ν₂)
    (hα_t2 : α ≤ min β₁ β₂ * cLo)
    (hα_inc : α * cHi < β₂ * ν₁ + β₁ * ν₂)
    (pq : 0 < turn o p q) (angle : turn o p q ≤ α * s * t)
    (pw : β₁ * s * r ≤ turn o p w) (wq : β₂ * t * r ≤ turn o w q)
    (np : ν₁ * s ^ 2 ≤ ‖p - o‖ ^ 2) (nq : ν₂ * t ^ 2 ≤ ‖q - o‖ ^ 2)
    (nw : ‖w - o‖ ^ 2 = r ^ 2) : Four K p q := by
  set m := min s t
  have hm_pos : 0 < m := lt_min hs ht
  have hr_pos : 0 < r := lt_of_lt_of_le (mul_pos hcLo_pos hm_pos) hlo
  have hms : m ≤ s := min_le_left s t
  have hmt : m ≤ t := min_le_right s t
  have hst_lt : s * t < (s + t) * m := by
    rcases min_cases s t with ⟨hm, _⟩ | ⟨hm, _⟩ <;> nlinarith [show m = min s t from rfl]
  have hmin_pos : 0 < min β₁ β₂ := lt_min hβ₁_pos hβ₂_pos
  have tri : turn p q w = turn o p q - turn o p w - turn o w q := by unfold turn; ring
  refine ⟨o, ho, w, hw, by rwa [show turn p q o = turn o p q by unfold turn; ring], ?_, ?_⟩
  · have h1 : min β₁ β₂ * (s + t) * r ≤ β₁ * s * r + β₂ * t * r := by
      have hmb1 : min β₁ β₂ ≤ β₁ := min_le_left β₁ β₂
      have hmb2 : min β₁ β₂ ≤ β₂ := min_le_right β₁ β₂
      have ha : min β₁ β₂ * s * r ≤ β₁ * s * r := by nlinarith [mul_pos hs hr_pos]
      have hb : min β₁ β₂ * t * r ≤ β₂ * t * r := by nlinarith [mul_pos ht hr_pos]
      linarith
    have h2 : min β₁ β₂ * cLo * ((s + t) * m) ≤ min β₁ β₂ * (s + t) * r := by
      have := mul_le_mul_of_nonneg_left hlo (mul_pos hmin_pos (by linarith : 0 < s + t)).le
      linarith
    have h3 : min β₁ β₂ * cLo * (s * t) < min β₁ β₂ * cLo * ((s + t) * m) :=
      mul_lt_mul_of_pos_left hst_lt (mul_pos hmin_pos hcLo_pos)
    have h4 : α * (s * t) ≤ min β₁ β₂ * cLo * (s * t) :=
      mul_le_mul_of_nonneg_right hα_t2 (mul_pos hs ht).le
    linarith
  · have cyc : inc p q o w = inc o p q w := by unfold inc turn; ring
    rw [cyc, translated_inc, nw, show turn o q w = -turn o w q by unfold turn; ring]
    have hA : β₁ * ν₂ * s * t * r * t ≤ turn o p w * ‖q - o‖ ^ 2 := by
      have hpw_nn : 0 ≤ β₁ * s * r := by positivity
      have := mul_le_mul pw nq (by positivity) (hpw_nn.trans pw)
      linarith
    have hB : β₂ * ν₁ * s * t * r * s ≤ turn o w q * ‖p - o‖ ^ 2 := by
      have hwq_nn : 0 ≤ β₂ * t * r := by positivity
      have := mul_le_mul wq np (by positivity) (hwq_nn.trans wq)
      linarith
    have hC : turn o p q * r ^ 2 ≤ α * s * t * r * r := by
      have := mul_le_mul_of_nonneg_right angle (sq_nonneg r)
      linarith
    have hD : α * r < β₂ * ν₁ * s + β₁ * ν₂ * t := by
      have h1 : α * r ≤ α * cHi * m := by
        have hα_nn : 0 ≤ α := by
          have : 0 < α * s * t := lt_of_lt_of_le pq angle
          exact (mul_pos_iff_of_pos_right (mul_pos hs ht)).mp (by linarith : 0 < α * (s * t)) |>.le
        have := mul_le_mul_of_nonneg_left hhi hα_nn
        linarith
      have h2 : α * cHi * m < (β₂ * ν₁ + β₁ * ν₂) * m :=
        mul_lt_mul_of_pos_right hα_inc hm_pos
      have h3 : (β₂ * ν₁ + β₁ * ν₂) * m ≤ β₂ * ν₁ * s + β₁ * ν₂ * t := by
        nlinarith [mul_nonneg hβ₂_pos.le hν₁_nn, mul_nonneg hβ₁_pos.le hν₂_nn]
      linarith
    have hstr : 0 < s * t * r := mul_pos (mul_pos hs ht) hr_pos
    have hkey := mul_lt_mul_of_pos_left hD hstr
    linarith

/-- 在公比 `1.18` 的等比保护点列中选取落入 `[cLo * m, cHi * m]` 的保护点索引（只需 `1.18 * cLo ≤ cHi`）。 -/
theorem pick_guard_band {w m cLo cHi : ℝ}
    (hm : 0 < m) (hcLo : 0 < cLo) (hratio : 1.18 * cLo ≤ cHi)
    (first : cLo * m ≤ w) :
    ∃ i : ℕ, cLo * m ≤ w * ((1.18 : ℝ) ^ i)⁻¹ ∧ w * ((1.18 : ℝ) ^ i)⁻¹ ≤ cHi * m := by
  have hcHi : 0 < cHi := by nlinarith
  have hlim : Tendsto (fun i : ℕ => w * ((1.18 : ℝ) ^ i)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun i : ℕ => (1 / 1.18 : ℝ) ^ i) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h2 : (fun i : ℕ => w * ((1.18 : ℝ) ^ i)⁻¹) = (fun i : ℕ => w * (1 / 1.18 : ℝ) ^ i) := by
      ext i; rw [one_div, inv_pow]
    rw [h2]
    simpa using h1.const_mul w
  have ex : ∃ i : ℕ, w * ((1.18 : ℝ) ^ i)⁻¹ ≤ cHi * m :=
    (hlim.eventually_le_const (mul_pos hcHi hm)).exists
  refine ⟨Nat.find ex, ?_, Nat.find_spec ex⟩
  cases h : Nat.find ex with
  | zero => simpa using first
  | succ i =>
    have hb : cHi * m < w * ((1.18 : ℝ) ^ i)⁻¹ :=
      lt_of_not_ge (Nat.find_min ex (show i < Nat.find ex by omega))
    have hstep : w * ((1.18 : ℝ) ^ (i + 1))⁻¹ = (w * ((1.18 : ℝ) ^ i)⁻¹) / 1.18 := by
      rw [pow_succ, mul_inv]; ring
    rw [hstep]
    have h1 : cLo * m ≤ cHi * m / 1.18 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1.18)]
      nlinarith
    have h2 : cHi * m / 1.18 < w * ((1.18 : ℝ) ^ i)⁻¹ / 1.18 :=
      div_lt_div_of_pos_right hb (by norm_num)
    exact h1.trans h2.le

/-- 归一化弦向量版本 `wedge_min_expand`。 -/
theorem wedge_min_expand {K : Set P} {o U V e : P}
    {s t w0_rad cLo cHi α β₁ β₂ ν₁ ν₂ : ℝ}
    (ho : o ∈ K)
    (hray : ∀ i : ℕ, o + (w0_rad * ((1.18 : ℝ) ^ i)⁻¹) • e ∈ K)
    (hs : 0 < s) (ht : 0 < t)
    (hcLo_pos : 0 < cLo) (hratio : 1.18 * cLo ≤ cHi)
    (hfirst : cLo * min s t ≤ w0_rad)
    (he : ‖e‖ = 1)
    (hβ₁_pos : 0 < β₁) (hβ₂_pos : 0 < β₂)
    (hν₁_nn : 0 ≤ ν₁) (hν₂_nn : 0 ≤ ν₂)
    (hα_t2 : α ≤ min β₁ β₂ * cLo)
    (hα_inc : α * cHi < β₂ * ν₁ + β₁ * ν₂)
    (hdet_pos : 0 < det2 U V) (hdet_hi : det2 U V ≤ α)
    (hUe : β₁ ≤ det2 U e) (heV : β₂ ≤ det2 e V)
    (hU2 : ν₁ ≤ ‖U‖ ^ 2) (hV2 : ν₂ ≤ ‖V‖ ^ 2) :
    Four K (o + s • U) (o + t • V) := by
  obtain ⟨i, hr_lo, hr_hi⟩ := pick_guard_band (lt_min hs ht) hcLo_pos hratio hfirst
  set r := w0_rad * ((1.18 : ℝ) ^ i)⁻¹
  have hr_pos : 0 < r := lt_of_lt_of_le (mul_pos hcLo_pos (lt_min hs ht)) hr_lo
  refine wedge_min ho (hray i) hs ht hcLo_pos hr_lo hr_hi hβ₁_pos hβ₂_pos hν₁_nn hν₂_nn
    hα_t2 hα_inc ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [turn_smul_add]; exact mul_pos (mul_pos hs ht) hdet_pos
  · rw [turn_smul_add]; nlinarith [mul_pos hs ht]
  · rw [turn_smul_add]
    have : s * r * β₁ ≤ s * r * det2 U e := mul_le_mul_of_nonneg_left hUe (mul_pos hs hr_pos).le
    have hreq : r = w0_rad * ((1.18 : ℝ) ^ i)⁻¹ := rfl
    rw [← hreq]; linarith
  · rw [turn_smul_add]
    have : r * t * β₂ ≤ r * t * det2 e V := mul_le_mul_of_nonneg_left heV (mul_pos hr_pos ht).le
    have hreq : r = w0_rad * ((1.18 : ℝ) ^ i)⁻¹ := rfl
    rw [← hreq]; linarith
  · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le, mul_pow]
    nlinarith [sq_nonneg s]
  · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le, mul_pow]
    nlinarith [sq_nonneg t]
  · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr_pos.le, mul_pow, he, one_pow, mul_one]

/-- 反转定向版本 `wedge_min_expand_swapped`：直接给出 `Four K (o + s • U) (o + t • V)`。 -/
theorem wedge_min_expand_swapped {K : Set P} {o U V e : P}
    {s t w0_rad cLo cHi α β₁ β₂ ν₁ ν₂ : ℝ}
    (ho : o ∈ K)
    (hray : ∀ i : ℕ, o + (w0_rad * ((1.18 : ℝ) ^ i)⁻¹) • e ∈ K)
    (hs : 0 < s) (ht : 0 < t)
    (hcLo_pos : 0 < cLo) (hratio : 1.18 * cLo ≤ cHi)
    (hfirst : cLo * min s t ≤ w0_rad)
    (he : ‖e‖ = 1)
    (hβ₁_pos : 0 < β₁) (hβ₂_pos : 0 < β₂)
    (hν₁_nn : 0 ≤ ν₁) (hν₂_nn : 0 ≤ ν₂)
    (hα_t2 : α ≤ min β₁ β₂ * cLo)
    (hα_inc : α * cHi < β₂ * ν₁ + β₁ * ν₂)
    (hdet_pos : 0 < det2 V U) (hdet_hi : det2 V U ≤ α)
    (hVe : β₁ ≤ det2 V e) (heU : β₂ ≤ det2 e U)
    (hU2 : ν₂ ≤ ‖U‖ ^ 2) (hV2 : ν₁ ≤ ‖V‖ ^ 2) :
    Four K (o + s • U) (o + t • V) := by
  have hfirst' : cLo * min t s ≤ w0_rad := by rwa [min_comm]
  exact four_symm (wedge_min_expand ho hray ht hs hcLo_pos hratio hfirst' he
    hβ₁_pos hβ₂_pos hν₁_nn hν₂_nn hα_t2 hα_inc hdet_pos hdet_hi hVe heU hV2 hU2)

/-! ## 2. 通用 Cauchy 中值弦方向角引理（无需重参数化与 Lipschitz 假定） -/

private lemma hasDerivAt_coord_k {γ τ : ℝ → P} {g : ℝ} (k : Fin 2)
    (hγ : HasDerivAt γ (τ g) g) :
    HasDerivAt (fun t => γ t k) (τ g k) g := by
  simpa [Function.comp_def] using
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt g hγ

private lemma hasDerivAt_det2_left' {γ τ : ℝ → P} {w : P} {g : ℝ}
    (hγ : HasDerivAt γ (τ g) g) :
    HasDerivAt (fun t => det2 (γ t) w) (det2 (τ g) w) g := by
  have h0 := (hasDerivAt_coord_k 0 hγ).mul_const (w 1)
  have h1 := (hasDerivAt_coord_k 1 hγ).mul_const (w 0)
  exact h0.sub h1

/-- Cauchy 中值 `det2`：若 `γ' = spd • dir`、`slen' = spd > 0`，则弦平均与定向量 `w` 的 `det2`
    等于某个中间参数 `c ∈ (a, b)` 处的 `det2 (dir c) w`。 -/
theorem cauchy_mvt_det2_left {γ dir : ℝ → P} {slen spd : ℝ → ℝ} {w : P} {a b : ℝ}
    (hab : a < b)
    (hγ : ∀ g ∈ Icc a b, HasDerivAt γ (spd g • dir g) g)
    (hs : ∀ g ∈ Icc a b, HasDerivAt slen (spd g) g)
    (hspd : ∀ g ∈ Ioo a b, 0 < spd g) :
    ∃ c ∈ Ioo a b, det2 ((slen b - slen a)⁻¹ • (γ b - γ a)) w = det2 (dir c) w := by
  let φ : ℝ → ℝ := fun g => det2 (γ g) w
  let φ' : ℝ → ℝ := fun g => spd g * det2 (dir g) w
  have hφ : ∀ g ∈ Icc a b, HasDerivAt φ (φ' g) g := by
    intro g hg
    have hd := hasDerivAt_det2_left' (τ := fun t => spd t • dir t) (w := w) (hγ g hg)
    convert hd using 1
    simp only [φ', det2, PiLp.smul_apply, smul_eq_mul]; ring
  have hφ_cont : ContinuousOn φ (Icc a b) :=
    fun g hg => (hφ g hg).continuousAt.continuousWithinAt
  have hs_cont : ContinuousOn slen (Icc a b) :=
    fun g hg => (hs g hg).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope φ φ' hab hφ_cont
    (fun g hg => hφ g (Ioo_subset_Icc_self hg)) slen spd hs_cont
    (fun g hg => hs g (Ioo_subset_Icc_self hg))
  have hs_pos : 0 < slen b - slen a := by
    have hsm : StrictMonoOn slen (Icc a b) :=
      strictMonoOn_of_deriv_pos (convex_Icc a b) hs_cont (fun g hg => by
        have hg' : g ∈ Ioo a b := by simpa [interior_Icc] using hg
        rw [(hs g (Ioo_subset_Icc_self hg')).deriv]
        exact hspd g hg')
    linarith [hsm (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab]
  refine ⟨c, hc, ?_⟩
  have hsc_ne : spd c ≠ 0 := (hspd c hc).ne'
  have hds_ne : slen b - slen a ≠ 0 := hs_pos.ne'
  have hdet_eq : det2 ((slen b - slen a)⁻¹ • (γ b - γ a)) w = (φ b - φ a) / (slen b - slen a) := by
    simp only [φ, det2, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp [hds_ne]; ring
  rw [hdet_eq]
  have hkey : (φ b - φ a) * spd c = (slen b - slen a) * (spd c * det2 (dir c) w) := by
    simpa [φ'] using hratio.symm
  field_simp [hds_ne]
  exact mul_right_cancel₀ hsc_ne (by linarith)

/-- Cauchy 中值内积：弦平均与定向量 `w` 的内积等于某个 `c ∈ (a, b)` 处的 `⟪w, dir c⟫`。 -/
theorem cauchy_mvt_inner_right {γ dir : ℝ → P} {slen spd : ℝ → ℝ} {w : P} {a b : ℝ}
    (hab : a < b)
    (hγ : ∀ g ∈ Icc a b, HasDerivAt γ (spd g • dir g) g)
    (hs : ∀ g ∈ Icc a b, HasDerivAt slen (spd g) g)
    (hspd : ∀ g ∈ Ioo a b, 0 < spd g) :
    ∃ c ∈ Ioo a b, ⟪w, (slen b - slen a)⁻¹ • (γ b - γ a)⟫ = ⟪w, dir c⟫ := by
  let φ : ℝ → ℝ := fun g => ⟪w, γ g⟫
  let φ' : ℝ → ℝ := fun g => spd g * ⟪w, dir g⟫
  have hφ : ∀ g ∈ Icc a b, HasDerivAt φ (φ' g) g := by
    intro g hg
    have hd := (hasDerivAt_const g w).inner ℝ (hγ g hg)
    convert hd using 1
    simp [φ', real_inner_smul_right]
  have hφ_cont : ContinuousOn φ (Icc a b) :=
    fun g hg => (hφ g hg).continuousAt.continuousWithinAt
  have hs_cont : ContinuousOn slen (Icc a b) :=
    fun g hg => (hs g hg).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope φ φ' hab hφ_cont
    (fun g hg => hφ g (Ioo_subset_Icc_self hg)) slen spd hs_cont
    (fun g hg => hs g (Ioo_subset_Icc_self hg))
  have hs_pos : 0 < slen b - slen a := by
    have hsm : StrictMonoOn slen (Icc a b) :=
      strictMonoOn_of_deriv_pos (convex_Icc a b) hs_cont (fun g hg => by
        have hg' : g ∈ Ioo a b := by simpa [interior_Icc] using hg
        rw [(hs g (Ioo_subset_Icc_self hg')).deriv]
        exact hspd g hg')
    linarith [hsm (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab]
  refine ⟨c, hc, ?_⟩
  have hsc_ne : spd c ≠ 0 := (hspd c hc).ne'
  have hds_ne : slen b - slen a ≠ 0 := hs_pos.ne'
  have heq : ⟪w, (slen b - slen a)⁻¹ • (γ b - γ a)⟫ = (φ b - φ a) / (slen b - slen a) := by
    simp only [φ, real_inner_smul_right, inner_sub_right]
    field_simp [hds_ne]
  rw [heq]
  have hkey : (φ b - φ a) * spd c = (slen b - slen a) * (spd c * ⟪w, dir c⟫) := by
    simpa [φ'] using hratio.symm
  field_simp [hds_ne]
  exact mul_right_cancel₀ hsc_ne (by linarith)

/-- 由 `det2` 抗对称性给出右变元版本。 -/
theorem cauchy_mvt_det2_right {γ dir : ℝ → P} {slen spd : ℝ → ℝ} {w : P} {a b : ℝ}
    (hab : a < b)
    (hγ : ∀ g ∈ Icc a b, HasDerivAt γ (spd g • dir g) g)
    (hs : ∀ g ∈ Icc a b, HasDerivAt slen (spd g) g)
    (hspd : ∀ g ∈ Ioo a b, 0 < spd g) :
    ∃ c ∈ Ioo a b, det2 w ((slen b - slen a)⁻¹ • (γ b - γ a)) = det2 w (dir c) := by
  obtain ⟨c, hc, heq⟩ := cauchy_mvt_det2_left (w := w) hab hγ hs hspd
  refine ⟨c, hc, ?_⟩
  have hanti : ∀ x : P, det2 w x = -det2 x w := fun x => by unfold det2; ring
  rw [hanti, heq, ← hanti]

/-- `det2` 对 `conjY` 反射的符号翻转公式。 -/
lemma det2_conjY (x y : P) : det2 (conjY x) (conjY y) = -det2 x y := by
  simp [det2, conjY]; ring

lemma norm_sq_conjY (x : P) : ‖conjY x‖ ^ 2 = ‖x‖ ^ 2 := by
  simp [norm2, conjY]

lemma conjY_conjY (x : P) : conjY (conjY x) = x := by
  ext k; fin_cases k <;> simp [conjY]

lemma norm_unitVec_eq_one (θ : ℝ) : ‖DT.unitVec θ‖ = 1 := by
  have hsq : ‖DT.unitVec θ‖ ^ 2 = 1 := by
    rw [norm2]
    change cos θ * cos θ + sin θ * sin θ = 1
    nlinarith [Real.sin_sq_add_cos_sq θ]
  nlinarith [norm_nonneg (DT.unitVec θ)]

/-! ## 3. 三角函数与 `normalAngle` 严格包围（短轨 `[p.H, p.G]`） -/

private lemma sin_pos_ub {θ hi : ℝ} (hθ0 : 0 ≤ θ) (hhi : DT.Lean18N.sinLo11' θ ≤ hi) :
    sin θ ≤ hi :=
  (DT.Lean18N.sin_bounds_11_nn hθ0).2.trans hhi

private lemma sin_pos_lb {θ lo : ℝ} (hθ0 : 0 ≤ θ) (hlo : lo ≤ DT.Lean18N.sinHi11' θ) :
    lo ≤ sin θ :=
  hlo.trans (DT.Lean18N.sin_bounds_11_nn hθ0).1

/-- 精确三角常数值（供 `wedge_min` 使用）。 -/
lemma trig_constants :
    (0.772517 : ℝ) ≤ cos 0.688 ∧ cos 0.688 ≤ 0.772518 ∧
    (0.634993 : ℝ) ≤ sin 0.688 ∧ sin 0.688 ≤ 0.634994 ∧
    (0.564474 : ℝ) ≤ cos 0.971 ∧ cos 0.971 ≤ 0.564475 ∧
    (0.825450 : ℝ) ≤ sin 0.971 ∧ sin 0.971 ≤ 0.825451 := by
  have h1 : (0.772517 : ℝ) ≤ cos 0.688 :=
    (by unfold DT.Lean18N.cosLo10'; norm_num : (0.772517 : ℝ) ≤ DT.Lean18N.cosLo10' 0.688).trans
      (DT.Lean18N.cos_bounds_12 0.688).1
  have h2 : cos 0.688 ≤ 0.772518 :=
    (DT.Lean18N.cos_bounds_12 0.688).2.trans
      (by unfold DT.Lean18N.cosHi12' DT.Lean18N.cosLo10'; norm_num : DT.Lean18N.cosHi12' 0.688 ≤ 0.772518)
  have h3 : (0.634993 : ℝ) ≤ sin 0.688 :=
    (by unfold DT.Lean18N.sinHi11'; norm_num : (0.634993 : ℝ) ≤ DT.Lean18N.sinHi11' 0.688).trans
      (DT.Lean18N.sin_bounds_11_nn (by norm_num)).1
  have h4 : sin 0.688 ≤ 0.634994 :=
    (DT.Lean18N.sin_bounds_11_nn (by norm_num)).2.trans
      (by unfold DT.Lean18N.sinLo11'; norm_num : DT.Lean18N.sinLo11' 0.688 ≤ 0.634994)
  have h5 : (0.564474 : ℝ) ≤ cos 0.971 :=
    (by unfold DT.Lean18N.cosLo10'; norm_num : (0.564474 : ℝ) ≤ DT.Lean18N.cosLo10' 0.971).trans
      (DT.Lean18N.cos_bounds_12 0.971).1
  have h6 : cos 0.971 ≤ 0.564475 :=
    (DT.Lean18N.cos_bounds_12 0.971).2.trans
      (by unfold DT.Lean18N.cosHi12' DT.Lean18N.cosLo10'; norm_num : DT.Lean18N.cosHi12' 0.971 ≤ 0.564475)
  have h7 : (0.825450 : ℝ) ≤ sin 0.971 :=
    (by unfold DT.Lean18N.sinHi11'; norm_num : (0.825450 : ℝ) ≤ DT.Lean18N.sinHi11' 0.971).trans
      (DT.Lean18N.sin_bounds_11_nn (by norm_num)).1
  have h8 : sin 0.971 ≤ 0.825451 :=
    (DT.Lean18N.sin_bounds_11_nn (by norm_num)).2.trans
      (by unfold DT.Lean18N.sinLo11'; norm_num : DT.Lean18N.sinLo11' 0.971 ≤ 0.825451)
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- 短轨 `[p.H, p.G]` 上 `normalAngle (-1) g` 的精确单调界（零 `arcsin` 数值逼近）。 -/
theorem plan_normalAngle_neg_short_bounds (p : Plan) {g : ℝ} (hg : g ∈ Icc p.H p.G) :
    p.s.normalAngle (-1) g ∈ Icc (-1088 / 1000 : ℝ) (-879 / 1000) := by
  have hsub : ∀ t ∈ Icc p.H p.G, t ∈ Icc (-p.X) p.G :=
    fun t ht => ⟨p.pars.hXH.trans ht.1, ht.2⟩
  have hstr : ∀ t ∈ Icc p.H p.G, t ∈ Ioo p.s.lo p.s.hi :=
    fun t ht => ⟨lt_of_lt_of_le p.pars.hlo (hsub t ht).1, lt_of_le_of_lt ht.2 p.pars.hhi⟩
  have hd : ∀ t ∈ Icc p.H p.G,
      HasDerivAt (p.s.normalAngle (-1)) (1 - p.s.x' t / p.s.c t) t := by
    intro t ht
    have htm := Ioo_subset_Icc_self (hstr t ht)
    have hlt1 : -1 < p.s.x t := by linarith [p.s.hx_lo t htm]
    have hgt1 : p.s.x t < 1 := by linarith [p.s.hx_hi t htm]
    have hxd := p.s.hd_x t htm
    have ha := (Real.hasDerivAt_arcsin hlt1.ne' hgt1.ne).comp t hxd
    have hc_eq : √(1 - p.s.x t ^ 2) = p.s.c t := rfl
    have heq := (hasDerivAt_id t).add (ha.const_mul (-1 : ℝ))
    exact (heq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by
      simp [StripData.normalAngle, StripData.angle])).congr_deriv (by
      rw [← hc_eq]; ring)
  have hmono : MonotoneOn (p.s.normalAngle (-1)) (Icc p.H p.G) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc p.H p.G)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hti : t ∈ Icc p.H p.G := interior_subset ht
      rw [(hd t hti).deriv]
      have hxneg : p.s.x' t < 0 := DT.Lean23H.plan_x'_neg_on_Icc p (hsub t hti)
      have hcpos : 0 < p.s.c t := p.s.c_pos (Ioo_subset_Icc_self (hstr t hti))
      have : p.s.x' t / p.s.c t < 0 := div_neg_of_neg_of_pos hxneg hcpos
      linarith
  have hH_le : p.s.normalAngle (-1) p.H ≤ p.s.normalAngle (-1) g :=
    hmono (left_mem_Icc.mpr p.pars.hHG) hg hg.1
  have hle_G : p.s.normalAngle (-1) g ≤ p.s.normalAngle (-1) p.G :=
    hmono hg (right_mem_Icc.mpr p.pars.hHG) hg.2
  have hbox := DT.Lean20D.ideal_trig_and_x_boxes p.ideal
  have hcg := hbox.1; unfold DT.Lean20D.cosGBox DT.Lean20D.QBox.mem at hcg; push_cast at hcg
  have hsg := hbox.2.1; unfold DT.Lean20D.sinGBox DT.Lean20D.QBox.mem at hsg; push_cast at hsg
  have hch : (921454888 : ℝ) / 10 ^ 9 ≤ cos p.H ∧ cos p.H ≤ 921454910 / 10 ^ 9 := by
    have := hbox.2.2.1; unfold DT.Lean20D.cosHBox DT.Lean20D.QBox.mem at this; push_cast at this; exact this
  have hsh : (-388485377 : ℝ) / 10 ^ 9 ≤ sin p.H ∧ sin p.H ≤ -388485327 / 10 ^ 9 := by
    have := hbox.2.2.2.1; unfold DT.Lean20D.sinHBox DT.Lean20D.QBox.mem at this; push_cast at this; exact this
  have hxg := hbox.2.2.2.2.2.2.2.2.1; unfold DT.Lean20D.xGBox DT.Lean20D.QBox.mem at hxg; push_cast at hxg
  have hxh : (635234730 : ℝ) / 10 ^ 9 ≤ p.s.x p.H ∧ p.s.x p.H ≤ 635234766 / 10 ^ 9 := by
    have := hbox.2.2.2.2.2.2.2.2.2.1; unfold DT.Lean20D.xHBox DT.Lean20D.QBox.mem at this; push_cast at this; exact this
  have hccG : (827706684 : ℝ) / 10 ^ 9 ≤ p.s.c p.G ∧ p.s.c p.G ≤ 827706696 / 10 ^ 9 := by
    have := hbox.2.2.2.2.2.2.2.2.2.2.1; unfold DT.Lean20D.cGBox DT.Lean20D.QBox.mem at this; push_cast at this; exact this
  have hccH : (772319099 : ℝ) / 10 ^ 9 ≤ p.s.c p.H ∧ p.s.c p.H ≤ 772319130 / 10 ^ 9 := by
    have := hbox.2.2.2.2.2.2.2.2.2.2.2; unfold DT.Lean20D.cHBox DT.Lean20D.QBox.mem at this; push_cast at this; exact this
  have hsin_H : sin (p.s.normalAngle (-1) p.H) = sin p.H * p.s.c p.H - cos p.H * p.s.x p.H := by
    unfold StripData.normalAngle
    have hHm : p.H ∈ Icc p.s.lo p.s.hi := p.pars.hH_mem
    rw [neg_one_mul, ← sub_eq_add_neg, sin_sub, p.s.cos_angle hHm, p.s.sin_angle hHm]
  have hsin_G : sin (p.s.normalAngle (-1) p.G) = sin p.G * p.s.c p.G - cos p.G * p.s.x p.G := by
    unfold StripData.normalAngle
    have hGm : p.G ∈ Icc p.s.lo p.s.hi := p.pars.hG_mem
    rw [neg_one_mul, ← sub_eq_add_neg, sin_sub, p.s.cos_angle hGm, p.s.sin_angle hGm]
  have hangH_mem : p.s.normalAngle (-1) p.H ∈ Icc (-(π / 2)) (π / 2) := by
    unfold StripData.normalAngle StripData.angle
    have h2 : 0 ≤ Real.arcsin (p.s.x p.H) := Real.arcsin_nonneg.mpr (p.s.x_pos p.pars.hH_mem).le
    have h3 : -(0.40 : ℝ) ≤ p.H := p.pars.hH_icc.1
    have h4 : p.H ≤ -(0.39 : ℝ) := p.pars.hH_icc.2
    have h5 : Real.arcsin (p.s.x p.H) ≤ (0.70 : ℝ) := by
      have hxle : p.s.x p.H ≤ sin (0.70 : ℝ) := by
        have hs70 : (0.644 : ℝ) ≤ sin (0.70 : ℝ) :=
          (by unfold DT.Lean18N.sinHi11'; norm_num : (0.644 : ℝ) ≤ DT.Lean18N.sinHi11' 0.70).trans
            (DT.Lean18N.sin_bounds_11_nn (by norm_num)).1
        linarith [hxh.2]
      rw [← Real.arcsin_sin (by linarith [pi_gt_three] : -(π / 2) ≤ 0.70)
        (by linarith [pi_gt_three] : (0.70 : ℝ) ≤ π / 2)]
      exact Real.arcsin_le_arcsin hxle
    exact ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
  have hangG_mem : p.s.normalAngle (-1) p.G ∈ Icc (-(π / 2)) (π / 2) := by
    unfold StripData.normalAngle StripData.angle
    have h2 : 0 ≤ Real.arcsin (p.s.x p.G) := Real.arcsin_nonneg.mpr (p.s.x_pos p.pars.hG_mem).le
    have h3 : -(0.40 : ℝ) ≤ p.G := p.pars.hH_icc.1.trans p.pars.hHG
    have h4 : p.G ≤ -(0.283 : ℝ) := p.pars.hG_icc.2
    have h5 : Real.arcsin (p.s.x p.G) ≤ (0.60 : ℝ) := by
      have hxle : p.s.x p.G ≤ sin (0.60 : ℝ) := by
        have hs60 : (0.564 : ℝ) ≤ sin (0.60 : ℝ) :=
          (by unfold DT.Lean18N.sinHi11'; norm_num : (0.564 : ℝ) ≤ DT.Lean18N.sinHi11' 0.60).trans
            (DT.Lean18N.sin_bounds_11_nn (by norm_num)).1
        linarith [hxg.2]
      rw [← Real.arcsin_sin (by linarith [pi_gt_three] : -(π / 2) ≤ 0.60)
        (by linarith [pi_gt_three] : (0.60 : ℝ) ≤ π / 2)]
      exact Real.arcsin_le_arcsin hxle
    exact ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
  have hsin_lb_val : sin (-1088 / 1000 : ℝ) < sin (p.s.normalAngle (-1) p.H) := by
    have hval : sin (-1088 / 1000 : ℝ) ≤ -0.8856 := by
      have := (DT.Lean18N.sin_bounds_11_np (by norm_num : (-1088 / 1000 : ℝ) ≤ 0)).2
      exact this.trans (by unfold DT.Lean18N.sinHi11'; norm_num)
    rw [hsin_H]; nlinarith [hsh.1, hch.2, hxh.2, hccH.1, hccH.2]
  have hsin_ub_val : sin (p.s.normalAngle (-1) p.G) < sin (-879 / 1000 : ℝ) := by
    have hval : (-0.7702 : ℝ) ≤ sin (-879 / 1000 : ℝ) := by
      have := (DT.Lean18N.sin_bounds_11_np (by norm_num : (-879 / 1000 : ℝ) ≤ 0)).1
      exact (by unfold DT.Lean18N.sinLo11'; norm_num : (-0.7702 : ℝ) ≤ DT.Lean18N.sinLo11' (-879 / 1000)).trans this
    rw [hsin_G]; nlinarith [hsg.2, hcg.1, hxg.1, hccG.1, hccG.2]
  have hlo : (-1088 / 1000 : ℝ) ≤ p.s.normalAngle (-1) p.H := by
    by_contra hlt; push Not at hlt
    have := Real.strictMonoOn_sin
      hangH_mem ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩ hlt
    linarith
  have hhi : p.s.normalAngle (-1) p.G ≤ (-879 / 1000 : ℝ) := by
    by_contra hgt; push Not at hgt
    have := Real.strictMonoOn_sin
      ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩ hangG_mem hgt
    linarith
  exact ⟨hlo.trans hH_le, hle_G.trans hhi⟩

/-- 盒子上证明 `odeNum + cLo * odeDen < 0` 的纯代数分组引理（抵消 `-U * x * cos g` 项）。 -/
private lemma odeNum_add_c_odeDen_neg_of_box {U g x a b xLo xHi cLo caLo saLo : ℝ}
    (hU : U ∈ Icc (1.5934 : ℝ) 1.5936)
    (hg : g ∈ Icc a b) (ha_lo : -(π / 2) ≤ a) (hb_hi : b ≤ 0)
    (hx : x ∈ Icc xLo xHi) (hxLo_pos : 0 ≤ xLo) (hxHi_le : xHi ≤ 0.7)
    (hcLo_pos : 0 < cLo) (hcLo_ge : 0.5 ≤ cLo)
    (hcaLo : caLo ≤ cos a) (hcaLo_nn : 0 ≤ caLo)
    (hsaLo : saLo ≤ sin a)
    (hineq : ((1 + cLo) + (2 * cLo - 1) * xHi ^ 2)
        - 1.5934 * (xLo * (1 - xLo ^ 2 + 3 * cLo)) * caLo
        + 1.5936 * ((1 + cLo) * (1 - xLo ^ 2)) * (-saLo) < 0) :
    DT.odeNum U g x + cLo * DT.odeDen U g x < 0 := by
  have hcos_ge : caLo ≤ cos g := by
    have hm : cos a ≤ cos g := by
      have := Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [hg.2], by linarith [hg.1, ha_lo, pi_pos]⟩
        ⟨by linarith [hg.1, hg.2], by linarith [ha_lo, pi_pos]⟩
        (show -g ≤ -a by linarith [hg.1])
      simpa [Real.cos_neg] using this
    exact hcaLo.trans hm
  have hsin_ge : saLo ≤ sin g := by
    have hm : sin a ≤ sin g := Real.strictMonoOn_sin.monotoneOn
      ⟨ha_lo, by linarith [hg.1, hg.2, hb_hi, pi_pos]⟩
      ⟨by linarith [hg.1], by linarith [hg.2, hb_hi, pi_pos]⟩ hg.1
    exact hsaLo.trans hm
  have hsin_np : sin g ≤ 0 := by
    have := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [hg.1], by linarith [hg.2, hb_hi, pi_pos]⟩
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
      (hg.2.trans hb_hi)
    simpa using this
  have hx_sq_lo : xLo ^ 2 ≤ x ^ 2 := by nlinarith [hx.1]
  have hx_sq_hi : x ^ 2 ≤ xHi ^ 2 := by nlinarith [hx.1, hx.2]
  have h1mx_nn : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2, hxHi_le]
  have h1mxLo_nn : 0 ≤ 1 - xLo ^ 2 := by nlinarith [hx.1, hx.2, hxHi_le]
  have hdecomp : DT.odeNum U g x + cLo * DT.odeDen U g x =
      ((1 + cLo) + (2 * cLo - 1) * x ^ 2)
      - U * (x * (1 - x ^ 2 + 3 * cLo)) * cos g
      + U * ((1 + cLo) * (1 - x ^ 2)) * (-sin g) := by
    unfold DT.odeNum DT.odeDen; ring
  rw [hdecomp]
  have hA : (1 + cLo) + (2 * cLo - 1) * x ^ 2 ≤ (1 + cLo) + (2 * cLo - 1) * xHi ^ 2 := by
    nlinarith
  have hB_le : xLo * (1 - xLo ^ 2 + 3 * cLo) ≤ x * (1 - x ^ 2 + 3 * cLo) := by
    have hdiff : x * (1 - x ^ 2 + 3 * cLo) - xLo * (1 - xLo ^ 2 + 3 * cLo) =
        (x - xLo) * (1 + 3 * cLo - (x ^ 2 + x * xLo + xLo ^ 2)) := by ring
    have hfac : 0 ≤ 1 + 3 * cLo - (x ^ 2 + x * xLo + xLo ^ 2) := by
      nlinarith [hx.1, hx.2, hxHi_le, hcLo_ge]
    nlinarith [hx.1]
  have hB_nn : 0 ≤ xLo * (1 - xLo ^ 2 + 3 * cLo) := by nlinarith
  have hcos_nn : 0 ≤ cos g := hcaLo_nn.trans hcos_ge
  have htermB : 1.5934 * (xLo * (1 - xLo ^ 2 + 3 * cLo)) * caLo ≤
      U * (x * (1 - x ^ 2 + 3 * cLo)) * cos g := by
    have h1 : 1.5934 * (xLo * (1 - xLo ^ 2 + 3 * cLo)) ≤ U * (x * (1 - x ^ 2 + 3 * cLo)) := by
      nlinarith [hU.1]
    exact mul_le_mul h1 hcos_ge hcaLo_nn (by nlinarith [hU.1])
  have htermC : U * ((1 + cLo) * (1 - x ^ 2)) * (-sin g) ≤
      1.5936 * ((1 + cLo) * (1 - xLo ^ 2)) * (-saLo) := by
    have hfac_le : (1 + cLo) * (1 - x ^ 2) ≤ (1 + cLo) * (1 - xLo ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hfac_nn : 0 ≤ (1 + cLo) * (1 - x ^ 2) := mul_nonneg (by linarith) h1mx_nn
    have h1 : U * ((1 + cLo) * (1 - x ^ 2)) ≤ 1.5936 * ((1 + cLo) * (1 - xLo ^ 2)) :=
      mul_le_mul hU.2 hfac_le hfac_nn (by norm_num)
    exact mul_le_mul h1 (by linarith) (by linarith) (by nlinarith [h1mxLo_nn, hcLo_pos])
  linarith

/-- 在整个短轨 `[p.H, p.G]` 上，`odeNum p.U g (p.s.x g) + p.s.c g * odeDen p.U g (p.s.x g) < 0`
    （即 `1 + p.s.x' g / p.s.c g > 0`），直接复用 `Lean23I.certSegs10Short` 的 10 段证书，
    第 12 段借助 `p.s.x' ≤ -0.519` 中值二分。 -/
private lemma plan_dnormalAngle_pos_short (p : Plan) {g : ℝ} (hg : g ∈ Icc p.H p.G) :
    0 < 1 + p.s.x' g / p.s.c g := by
  have hg1 : g ∈ Icc (-p.X) p.G := ⟨p.pars.hXH.trans hg.1, hg.2⟩
  have hg_times : g ∈ times p.X := DT.Lean23I.first_subset_times p hg1
  have hgm : g ∈ Icc p.s.lo p.s.hi :=
    ⟨le_of_lt (lt_of_lt_of_le p.pars.hlo hg1.1), le_of_lt (lt_of_le_of_lt hg.2 p.pars.hhi)⟩
  have hc_pos : 0 < p.s.c g := p.s.c_pos hgm
  have hden_neg : DT.odeDen p.U g (p.s.x g) < 0 := by
    have hd := DT.odeDen_le_neg_on_admissibleTube (DT.Transfer19.UIv_subset_tube p.pars.hU_iv)
      (in_tube_time p.pars.hX_ioo p.pars.hcosX hg_times) (p.ideal.sel.a.tube hg_times)
    linarith
  have hode_eq : p.s.x' g = DT.odeNum p.U g (p.s.x g) / DT.odeDen p.U g (p.s.x g) :=
    p.ideal.ode g hgm
  suffices hgoal : DT.odeNum p.U g (p.s.x g) + p.s.c g * DT.odeDen p.U g (p.s.x g) < 0 by
    rw [hode_eq]
    have hmul : (1 + DT.odeNum p.U g (p.s.x g) / DT.odeDen p.U g (p.s.x g) / p.s.c g) *
        (p.s.c g * DT.odeDen p.U g (p.s.x g)) =
        DT.odeNum p.U g (p.s.x g) + p.s.c g * DT.odeDen p.U g (p.s.x g) := by
      field_simp [hc_pos.ne', hden_neg.ne]; ring
    nlinarith [mul_neg_of_pos_of_neg hc_pos hden_neg]
  have hreduce : ∀ {cLo : ℝ}, cLo ≤ p.s.c g →
      DT.odeNum p.U g (p.s.x g) + cLo * DT.odeDen p.U g (p.s.x g) < 0 →
      DT.odeNum p.U g (p.s.x g) + p.s.c g * DT.odeDen p.U g (p.s.x g) < 0 := by
    intro cLo hcle hneg
    nlinarith
  have hsqrt_lb : ∀ {xHi cLo : ℝ}, 0 ≤ cLo → p.s.x g ≤ xHi → cLo ^ 2 ≤ 1 - xHi ^ 2 →
      cLo ≤ p.s.c g := by
    intro xHi cLo hnn hxh hsq
    change cLo ≤ √(1 - p.s.x g ^ 2)
    have hxp : 0 ≤ p.s.x g := (p.s.x_pos hgm).le
    exact (Real.le_sqrt hnn (p.s.one_sub_x_sq_pos hgm).le).mpr (by nlinarith)
  have hH_lo : (-0.3990 : ℝ) ≤ p.H := by
    have := (DT.Lean20D.ideal_domains p.ideal).2.2.2.1
    change hTIv.mem p.H at this
    unfold hTIv Iv.mem SR S at this; linarith [this.1]
  have hxh_hi : p.s.x p.H ≤ 0.6353 := by
    have := (DT.Lean20D.ideal_trig_and_x_boxes p.ideal).2.2.2.2.2.2.2.2.2.1
    change DT.Lean20D.xHBox.mem (p.s.x p.H) at this
    unfold DT.Lean20D.xHBox DT.Lean20D.QBox.mem at this; push_cast at this; linarith [this.2]
  have hx_anti := DT.Lean23I.plan_x_antitone_times p
  have hcov := DT.Lean23I.plan_covered_short p g hg
  obtain ⟨gseg, hgm_seg, hgab, hbox⟩ := hcov
  obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.mp hgm_seg
  simp only [DT.Lean23I.certSegs10Short, DT.Lean23I.certSegs21, List.drop_succ_cons,
    List.drop_zero, List.mem_cons, List.not_mem_nil, or_false] at hc_mem
  have hcos_lb : ∀ {a lo : ℝ}, -(π / 2) ≤ a → a ≤ 0 → lo ≤ DT.Lean18N.cosLo10' a → lo ≤ cos a := by
    intro a lo _ _ h3
    exact h3.trans (DT.Lean18N.cos_bounds_12 a).1
  have hsin_lb : ∀ {a lo : ℝ}, a ≤ 0 → lo ≤ DT.Lean18N.sinLo11' a → lo ≤ sin a := by
    intro a lo h1 h2
    exact h2.trans (DT.Lean18N.sin_bounds_11_np h1).1
  dsimp only [DT.Lean23I.CertSeg.toGuardSeg, DT.Lean23I.CertSeg.a, DT.Lean23I.CertSeg.b,
    DT.Lean23I.CertSeg.xLo, DT.Lean23I.CertSeg.xHi, DT.Lean23I.shortStrip,
    DT.Lean23H.restrictStrip] at hgab hbox
  rcases hc_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- seg 11: clipped to [-0.3990, -0.39698], x ∈ [0.6339, 0.6353]
    have hg_a : (-0.3990 : ℝ) ≤ g := hH_lo.trans hg.1
    have hg_b : g ≤ -0.39698 := by
      have h := hgab.2; push_cast at h; unfold SR S at h; linarith
    have hxhi : p.s.x g ≤ 0.6353 := (hx_anti (DT.Lean23I.first_subset_times p ⟨p.pars.hXH, p.pars.hHG⟩) hg_times hg.1).trans hxh_hi
    have hxlo : (0.6339 : ℝ) ≤ p.s.x g := by
      have h := hbox.1; push_cast at h; unfold SR S at h
      exact (by norm_num : (0.6339 : ℝ) ≤ _).trans h
    exact hreduce (hsqrt_lb (by norm_num) hxhi (by norm_num : (0.7722 : ℝ) ^ 2 ≤ 1 - 0.6353 ^ 2))
      (odeNum_add_c_odeDen_neg_of_box p.pars.hU_wide ⟨hg_a, hg_b⟩ (by linarith [pi_gt_three]) (by norm_num)
        ⟨hxlo, hxhi⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (hcos_lb (by linarith [pi_gt_three]) (by norm_num) (by unfold DT.Lean18N.cosLo10'; norm_num : (0.9214 : ℝ) ≤ _))
        (by norm_num)
        (hsin_lb (by norm_num) (by unfold DT.Lean18N.sinLo11'; norm_num : (-0.3886 : ℝ) ≤ _))
        (by norm_num))
  · -- seg 12: [-0.39698, -0.36847], x ∈ [0.6152, 0.6340], xp ≤ -0.5190; split at -0.3827
    have hg_a : (-0.39698 : ℝ) ≤ g := by
      have h := hgab.1; push_cast at h; unfold SR S at h; linarith
    have hg_b : g ≤ -0.36847 := by
      have h := hgab.2; push_cast at h; unfold SR S at h; linarith
    have hxlo0 : (0.6152 : ℝ) ≤ p.s.x g := by
      have h := hbox.1; push_cast at h; unfold SR S at h
      exact (by norm_num : (0.6152 : ℝ) ≤ _).trans h
    have hxhi0 : p.s.x g ≤ 0.6340 := by
      have h := hbox.2.1; push_cast at h; unfold SR S at h
      exact h.trans (by norm_num)
    have hseg_sub : ∀ t ∈ Icc (-0.39698 : ℝ) (-0.36847), t ∈ Icc (-p.X) p.G := by
      intro t ht
      refine ⟨by linarith [p.pars.hX_bounds.1, ht.1], by linarith [p.pars.hG_icc.1, ht.2]⟩
    have hseg_pt_ioo : ∀ t ∈ Ioo (-0.39698 : ℝ) (-0.36847),
        (0.6152 : ℝ) ≤ p.s.x t ∧ p.s.x t ≤ 0.6340 ∧ p.s.x' t ≤ -0.5190 := by
      intro t ht
      have ht1 := hseg_sub t (Ioo_subset_Icc_self ht)
      obtain ⟨gt, hgt_mem, hgt_ab, hgt_box⟩ := DT.Lean23I.plan_covered_first p t ht1
      obtain ⟨ct, hct_mem, rfl⟩ := List.mem_map.mp hgt_mem
      simp only [DT.Lean23I.certSegs21, List.mem_cons, List.not_mem_nil, or_false] at hct_mem
      dsimp only [DT.Lean23I.CertSeg.toGuardSeg, DT.Lean23I.CertSeg.a, DT.Lean23I.CertSeg.b,
        DT.Lean23I.CertSeg.xLo, DT.Lean23I.CertSeg.xHi, DT.Lean23I.firstStrip,
        DT.Lean23H.restrictStrip] at hgt_ab hgt_box
      rcases hct_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso; have h := hgt_ab.2; push_cast at h; unfold SR S at h; linarith [ht.1]
      · exfalso; have h := hgt_ab.2; push_cast at h; unfold SR S at h; linarith [ht.1]
      · exfalso; have h := hgt_ab.2; push_cast at h; unfold SR S at h; linarith [ht.1]
      · exfalso; have h := hgt_ab.2; push_cast at h; unfold SR S at h; linarith [ht.1]
      · exfalso; have h := hgt_ab.2; push_cast at h; unfold SR S at h; linarith [ht.1]
      · exfalso; have h := hgt_ab.2; push_cast at h; unfold SR S at h; linarith [ht.1]
      · exfalso; have h := hgt_ab.2; push_cast at h; unfold SR S at h; linarith [ht.1]
      · exfalso; have h := hgt_ab.2; push_cast at h; unfold SR S at h; linarith [ht.1]
      · exfalso; have h := hgt_ab.2; push_cast at h; unfold SR S at h; linarith [ht.1]
      · exfalso; have h := hgt_ab.2; push_cast at h; unfold SR S at h; linarith [ht.1]
      · exfalso; have h := hgt_ab.2; push_cast at h; unfold SR S at h; linarith [ht.1]
      · exfalso; have h := hgt_ab.2; push_cast at h; unfold SR S at h; linarith [ht.1]
      · refine ⟨?_, ?_, ?_⟩
        · have h := hgt_box.1; push_cast at h; unfold SR S at h
          exact (by norm_num : (0.6152 : ℝ) ≤ _).trans h
        · have h := hgt_box.2.1; push_cast at h; unfold SR S at h
          exact h.trans (by norm_num)
        · have h : p.s.x' t ≤ -5190 / 10000 := hgt_box.2.2.1
          linarith
      · exfalso; have h := hgt_ab.1; push_cast at h; unfold SR S at h; linarith [ht.2]
      · exfalso; have h := hgt_ab.1; push_cast at h; unfold SR S at h; linarith [ht.2]
      · exfalso; have h := hgt_ab.1; push_cast at h; unfold SR S at h; linarith [ht.2]
      · exfalso; have h := hgt_ab.1; push_cast at h; unfold SR S at h; linarith [ht.2]
      · exfalso; have h := hgt_ab.1; push_cast at h; unfold SR S at h; linarith [ht.2]
      · exfalso; have h := hgt_ab.1; push_cast at h; unfold SR S at h; linarith [ht.2]
      · exfalso; have h := hgt_ab.1; push_cast at h; unfold SR S at h; linarith [ht.2]
      · exfalso; have h := hgt_ab.1; push_cast at h; unfold SR S at h; linarith [ht.2]
    have hxd_seg : ∀ t ∈ Icc (-0.39698 : ℝ) (-0.36847), HasDerivAt p.s.x (p.s.x' t) t := by
      intro t ht
      have ht1 := hseg_sub t ht
      exact p.s.hd_x t ⟨le_of_lt (lt_of_lt_of_le p.pars.hlo ht1.1), le_of_lt (lt_of_le_of_lt ht1.2 p.pars.hhi)⟩
    have hanti_lin : AntitoneOn (fun t => p.s.x t + 0.5190 * t) (Icc (-0.39698 : ℝ) (-0.36847)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · exact fun t ht => ((hxd_seg t ht).add ((hasDerivAt_id t).const_mul 0.5190)).continuousAt.continuousWithinAt
      · exact fun t ht => ((hxd_seg t (interior_subset ht)).add ((hasDerivAt_id t).const_mul 0.5190)).differentiableAt.differentiableWithinAt
      · intro t ht
        have hti : t ∈ Ioo (-0.39698 : ℝ) (-0.36847) := by simpa [interior_Icc] using ht
        have hder : HasDerivAt (fun u => p.s.x u + 0.5190 * u) (p.s.x' t + 0.5190) t := by
          have h := (hxd_seg t (Ioo_subset_Icc_self hti)).add ((hasDerivAt_id t).const_mul 0.5190)
          exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
        rw [hder.deriv]; linarith [(hseg_pt_ioo t hti).2.2]
    by_cases hmid : g ≤ -0.3827
    · have h1 := hanti_lin ⟨hg_a, hg_b⟩ ⟨by norm_num, by norm_num⟩ (by linarith : g ≤ -0.3685)
      have hxb : (0.6152 : ℝ) ≤ p.s.x (-0.3685) := (hseg_pt_ioo (-0.3685) ⟨by norm_num, by norm_num⟩).1
      have hxlo : (0.6225 : ℝ) ≤ p.s.x g := by linarith
      exact hreduce (hsqrt_lb (by norm_num) hxhi0 (by norm_num : (0.7733 : ℝ) ^ 2 ≤ 1 - 0.6340 ^ 2))
        (odeNum_add_c_odeDen_neg_of_box p.pars.hU_wide ⟨hg_a, hmid⟩ (by linarith [pi_gt_three]) (by norm_num)
          ⟨hxlo, hxhi0⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (hcos_lb (by linarith [pi_gt_three]) (by norm_num) (by unfold DT.Lean18N.cosLo10'; norm_num : (0.9222 : ℝ) ≤ _))
          (by norm_num)
          (hsin_lb (by norm_num) (by unfold DT.Lean18N.sinLo11'; norm_num : (-0.3867 : ℝ) ≤ _))
          (by norm_num))
    · push Not at hmid
      have h1 := hanti_lin ⟨by norm_num, by norm_num⟩ ⟨hg_a, hg_b⟩ (by linarith : (-0.3969 : ℝ) ≤ g)
      have hxa : p.s.x (-0.3969) ≤ 0.6340 := (hseg_pt_ioo (-0.3969) ⟨by norm_num, by norm_num⟩).2.1
      have hxhi : p.s.x g ≤ 0.6267 := by linarith
      exact hreduce (hsqrt_lb (by norm_num) hxhi (by norm_num : (0.7792 : ℝ) ^ 2 ≤ 1 - 0.6267 ^ 2))
        (odeNum_add_c_odeDen_neg_of_box p.pars.hU_wide ⟨hmid.le, hg_b⟩ (by linarith [pi_gt_three]) (by norm_num)
          ⟨hxlo0, hxhi⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (hcos_lb (by linarith [pi_gt_three]) (by norm_num) (by unfold DT.Lean18N.cosLo10'; norm_num : (0.9276 : ℝ) ≤ _))
          (by norm_num)
          (hsin_lb (by norm_num) (by unfold DT.Lean18N.sinLo11'; norm_num : (-0.3735 : ℝ) ≤ _))
          (by norm_num))
  · -- seg 13a: [-0.36847, -0.354215], x ∈ [0.6060, 0.6153]
    have hg_a : (-0.36847 : ℝ) ≤ g := by have h := hgab.1; push_cast at h; unfold SR S at h; linarith
    have hg_b : g ≤ -0.354215 := by have h := hgab.2; push_cast at h; unfold SR S at h; linarith
    have hxlo : (0.6060 : ℝ) ≤ p.s.x g := by have h := hbox.1; push_cast at h; unfold SR S at h; exact (by norm_num : (0.6060 : ℝ) ≤ _).trans h
    have hxhi : p.s.x g ≤ 0.6153 := by have h := hbox.2.1; push_cast at h; unfold SR S at h; exact h.trans (by norm_num)
    exact hreduce (hsqrt_lb (by norm_num) hxhi (by norm_num : (0.7882 : ℝ) ^ 2 ≤ 1 - 0.6153 ^ 2))
      (odeNum_add_c_odeDen_neg_of_box p.pars.hU_wide ⟨hg_a, hg_b⟩ (by linarith [pi_gt_three]) (by norm_num)
        ⟨hxlo, hxhi⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (hcos_lb (by linarith [pi_gt_three]) (by norm_num) (by unfold DT.Lean18N.cosLo10'; norm_num : (0.9328 : ℝ) ≤ _))
        (by norm_num)
        (hsin_lb (by norm_num) (by unfold DT.Lean18N.sinLo11'; norm_num : (-0.3603 : ℝ) ≤ _))
        (by norm_num))
  · -- seg 13b: [-0.354215, -0.33996], x ∈ [0.5968, 0.6061]
    have hg_a : (-0.354215 : ℝ) ≤ g := by have h := hgab.1; push_cast at h; unfold SR S at h; linarith
    have hg_b : g ≤ -0.33996 := by have h := hgab.2; push_cast at h; unfold SR S at h; linarith
    have hxlo : (0.5968 : ℝ) ≤ p.s.x g := by have h := hbox.1; push_cast at h; unfold SR S at h; exact (by norm_num : (0.5968 : ℝ) ≤ _).trans h
    have hxhi : p.s.x g ≤ 0.6061 := by have h := hbox.2.1; push_cast at h; unfold SR S at h; exact h.trans (by norm_num)
    exact hreduce (hsqrt_lb (by norm_num) hxhi (by norm_num : (0.7953 : ℝ) ^ 2 ≤ 1 - 0.6061 ^ 2))
      (odeNum_add_c_odeDen_neg_of_box p.pars.hU_wide ⟨hg_a, hg_b⟩ (by linarith [pi_gt_three]) (by norm_num)
        ⟨hxlo, hxhi⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (hcos_lb (by linarith [pi_gt_three]) (by norm_num) (by unfold DT.Lean18N.cosLo10'; norm_num : (0.9379 : ℝ) ≤ _))
        (by norm_num)
        (hsin_lb (by norm_num) (by unfold DT.Lean18N.sinLo11'; norm_num : (-0.3469 : ℝ) ≤ _))
        (by norm_num))
  · -- seg 14a: [-0.33996, -0.325705], x ∈ [0.5876, 0.5969]
    have hg_a : (-0.33996 : ℝ) ≤ g := by have h := hgab.1; push_cast at h; unfold SR S at h; linarith
    have hg_b : g ≤ -0.325705 := by have h := hgab.2; push_cast at h; unfold SR S at h; linarith
    have hxlo : (0.5876 : ℝ) ≤ p.s.x g := by have h := hbox.1; push_cast at h; unfold SR S at h; exact (by norm_num : (0.5876 : ℝ) ≤ _).trans h
    have hxhi : p.s.x g ≤ 0.5969 := by have h := hbox.2.1; push_cast at h; unfold SR S at h; exact h.trans (by norm_num)
    exact hreduce (hsqrt_lb (by norm_num) hxhi (by norm_num : (0.8023 : ℝ) ^ 2 ≤ 1 - 0.5969 ^ 2))
      (odeNum_add_c_odeDen_neg_of_box p.pars.hU_wide ⟨hg_a, hg_b⟩ (by linarith [pi_gt_three]) (by norm_num)
        ⟨hxlo, hxhi⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (hcos_lb (by linarith [pi_gt_three]) (by norm_num) (by unfold DT.Lean18N.cosLo10'; norm_num : (0.9427 : ℝ) ≤ _))
        (by norm_num)
        (hsin_lb (by norm_num) (by unfold DT.Lean18N.sinLo11'; norm_num : (-0.3335 : ℝ) ≤ _))
        (by norm_num))
  · -- seg 14b: [-0.325705, -0.31145], x ∈ [0.5785, 0.5877]
    have hg_a : (-0.325705 : ℝ) ≤ g := by have h := hgab.1; push_cast at h; unfold SR S at h; linarith
    have hg_b : g ≤ -0.31145 := by have h := hgab.2; push_cast at h; unfold SR S at h; linarith
    have hxlo : (0.5785 : ℝ) ≤ p.s.x g := by have h := hbox.1; push_cast at h; unfold SR S at h; exact (by norm_num : (0.5785 : ℝ) ≤ _).trans h
    have hxhi : p.s.x g ≤ 0.5877 := by have h := hbox.2.1; push_cast at h; unfold SR S at h; exact h.trans (by norm_num)
    exact hreduce (hsqrt_lb (by norm_num) hxhi (by norm_num : (0.8090 : ℝ) ^ 2 ≤ 1 - 0.5877 ^ 2))
      (odeNum_add_c_odeDen_neg_of_box p.pars.hU_wide ⟨hg_a, hg_b⟩ (by linarith [pi_gt_three]) (by norm_num)
        ⟨hxlo, hxhi⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (hcos_lb (by linarith [pi_gt_three]) (by norm_num) (by unfold DT.Lean18N.cosLo10'; norm_num : (0.9474 : ℝ) ≤ _))
        (by norm_num)
        (hsin_lb (by norm_num) (by unfold DT.Lean18N.sinLo11'; norm_num : (-0.3200 : ℝ) ≤ _))
        (by norm_num))
  · -- seg 15a: [-0.31145, -0.304564406], x ∈ [0.5742, 0.5786]
    have hg_a : (-0.31145 : ℝ) ≤ g := by have h := hgab.1; push_cast at h; unfold SR S at h; linarith
    have hg_b : g ≤ -0.304564406 := by have h := hgab.2; push_cast at h; unfold SR S at h; linarith
    have hxlo : (0.5742 : ℝ) ≤ p.s.x g := by have h := hbox.1; push_cast at h; unfold SR S at h; exact (by norm_num : (0.5742 : ℝ) ≤ _).trans h
    have hxhi : p.s.x g ≤ 0.5786 := by have h := hbox.2.1; push_cast at h; unfold SR S at h; exact h.trans (by norm_num)
    exact hreduce (hsqrt_lb (by norm_num) hxhi (by norm_num : (0.8156 : ℝ) ^ 2 ≤ 1 - 0.5786 ^ 2))
      (odeNum_add_c_odeDen_neg_of_box p.pars.hU_wide ⟨hg_a, hg_b⟩ (by linarith [pi_gt_three]) (by norm_num)
        ⟨hxlo, hxhi⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (hcos_lb (by linarith [pi_gt_three]) (by norm_num) (by unfold DT.Lean18N.cosLo10'; norm_num : (0.9518 : ℝ) ≤ _))
        (by norm_num)
        (hsin_lb (by norm_num) (by unfold DT.Lean18N.sinLo11'; norm_num : (-0.3065 : ℝ) ≤ _))
        (by norm_num))
  · -- seg 15b: [-0.304564406, -0.297678812], x ∈ [0.5698, 0.5743]
    have hg_a : (-0.304564406 : ℝ) ≤ g := by have h := hgab.1; push_cast at h; unfold SR S at h; linarith
    have hg_b : g ≤ -0.297678812 := by have h := hgab.2; push_cast at h; unfold SR S at h; linarith
    have hxlo : (0.5698 : ℝ) ≤ p.s.x g := by have h := hbox.1; push_cast at h; unfold SR S at h; exact (by norm_num : (0.5698 : ℝ) ≤ _).trans h
    have hxhi : p.s.x g ≤ 0.5743 := by have h := hbox.2.1; push_cast at h; unfold SR S at h; exact h.trans (by norm_num)
    exact hreduce (hsqrt_lb (by norm_num) hxhi (by norm_num : (0.8186 : ℝ) ^ 2 ≤ 1 - 0.5743 ^ 2))
      (odeNum_add_c_odeDen_neg_of_box p.pars.hU_wide ⟨hg_a, hg_b⟩ (by linarith [pi_gt_three]) (by norm_num)
        ⟨hxlo, hxhi⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (hcos_lb (by linarith [pi_gt_three]) (by norm_num) (by unfold DT.Lean18N.cosLo10'; norm_num : (0.9539 : ℝ) ≤ _))
        (by norm_num)
        (hsin_lb (by norm_num) (by unfold DT.Lean18N.sinLo11'; norm_num : (-0.2999 : ℝ) ≤ _))
        (by norm_num))
  · -- seg 15c: [-0.297678812, -0.290793218], x ∈ [0.5655, 0.5699]
    have hg_a : (-0.297678812 : ℝ) ≤ g := by have h := hgab.1; push_cast at h; unfold SR S at h; linarith
    have hg_b : g ≤ -0.290793218 := by have h := hgab.2; push_cast at h; unfold SR S at h; linarith
    have hxlo : (0.5655 : ℝ) ≤ p.s.x g := by have h := hbox.1; push_cast at h; unfold SR S at h; exact (by norm_num : (0.5655 : ℝ) ≤ _).trans h
    have hxhi : p.s.x g ≤ 0.5699 := by have h := hbox.2.1; push_cast at h; unfold SR S at h; exact h.trans (by norm_num)
    exact hreduce (hsqrt_lb (by norm_num) hxhi (by norm_num : (0.8217 : ℝ) ^ 2 ≤ 1 - 0.5699 ^ 2))
      (odeNum_add_c_odeDen_neg_of_box p.pars.hU_wide ⟨hg_a, hg_b⟩ (by linarith [pi_gt_three]) (by norm_num)
        ⟨hxlo, hxhi⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (hcos_lb (by linarith [pi_gt_three]) (by norm_num) (by unfold DT.Lean18N.cosLo10'; norm_num : (0.9560 : ℝ) ≤ _))
        (by norm_num)
        (hsin_lb (by norm_num) (by unfold DT.Lean18N.sinLo11'; norm_num : (-0.2934 : ℝ) ≤ _))
        (by norm_num))
  · -- seg 15d: [-0.290793218, -0.283907624], x ∈ [0.5611, 0.5656]
    have hg_a : (-0.290793218 : ℝ) ≤ g := by have h := hgab.1; push_cast at h; unfold SR S at h; linarith
    have hg_b : g ≤ -0.283907624 := by have h := hgab.2; push_cast at h; unfold SR S at h; linarith
    have hxlo : (0.5611 : ℝ) ≤ p.s.x g := by have h := hbox.1; push_cast at h; unfold SR S at h; exact (by norm_num : (0.5611 : ℝ) ≤ _).trans h
    have hxhi : p.s.x g ≤ 0.5656 := by have h := hbox.2.1; push_cast at h; unfold SR S at h; exact h.trans (by norm_num)
    exact hreduce (hsqrt_lb (by norm_num) hxhi (by norm_num : (0.8246 : ℝ) ^ 2 ≤ 1 - 0.5656 ^ 2))
      (odeNum_add_c_odeDen_neg_of_box p.pars.hU_wide ⟨hg_a, hg_b⟩ (by linarith [pi_gt_three]) (by norm_num)
        ⟨hxlo, hxhi⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (hcos_lb (by linarith [pi_gt_three]) (by norm_num) (by unfold DT.Lean18N.cosLo10'; norm_num : (0.9580 : ℝ) ≤ _))
        (by norm_num)
        (hsin_lb (by norm_num) (by unfold DT.Lean18N.sinLo11'; norm_num : (-0.2868 : ℝ) ≤ _))
        (by norm_num))

/-- 短轨 `[p.H, p.G]` 上 `normalAngle 1 g` 的紧单调界 `[0.289, 0.313]`。 -/
theorem plan_normalAngle_pos_short_bounds (p : Plan) {g : ℝ} (hg : g ∈ Icc p.H p.G) :
    p.s.normalAngle 1 g ∈ Icc (289 / 1000 : ℝ) (313 / 1000) := by
  have hsub : ∀ t ∈ Icc p.H p.G, t ∈ Icc (-p.X) p.G :=
    fun t ht => ⟨p.pars.hXH.trans ht.1, ht.2⟩
  have hstr : ∀ t ∈ Icc p.H p.G, t ∈ Ioo p.s.lo p.s.hi :=
    fun t ht => ⟨lt_of_lt_of_le p.pars.hlo (hsub t ht).1, lt_of_le_of_lt ht.2 p.pars.hhi⟩
  have hd : ∀ t ∈ Icc p.H p.G,
      HasDerivAt (p.s.normalAngle 1) (1 + p.s.x' t / p.s.c t) t := by
    intro t ht
    have htm := Ioo_subset_Icc_self (hstr t ht)
    have hlt1 : -1 < p.s.x t := by linarith [p.s.hx_lo t htm]
    have hgt1 : p.s.x t < 1 := by linarith [p.s.hx_hi t htm]
    have hxd := p.s.hd_x t htm
    have ha := (Real.hasDerivAt_arcsin hlt1.ne' hgt1.ne).comp t hxd
    have hc_eq : √(1 - p.s.x t ^ 2) = p.s.c t := rfl
    have heq := (hasDerivAt_id t).add (ha.const_mul (1 : ℝ))
    exact (heq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by
      simp [StripData.normalAngle, StripData.angle])).congr_deriv (by
      rw [← hc_eq]; ring)
  have hmono : MonotoneOn (p.s.normalAngle 1) (Icc p.H p.G) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc p.H p.G)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hti := interior_subset ht
      rw [(hd t hti).deriv]
      exact (plan_dnormalAngle_pos_short p hti).le
  have hH_le := hmono (left_mem_Icc.mpr p.pars.hHG) hg hg.1
  have hle_G := hmono hg (right_mem_Icc.mpr p.pars.hHG) hg.2
  have h1st := (DT.Lean23I.plan_upper_angle_and_curvature_first p).1
  have hH_ang := h1st p.H ⟨p.pars.hXH, p.pars.hHG⟩
  have hG_ang := h1st p.G ⟨p.pars.hXG, le_rfl⟩
  have hbox := DT.Lean20D.ideal_trig_and_x_boxes p.ideal
  have hcg := hbox.1; unfold DT.Lean20D.cosGBox DT.Lean20D.QBox.mem at hcg; push_cast at hcg
  have hsg := hbox.2.1; unfold DT.Lean20D.sinGBox DT.Lean20D.QBox.mem at hsg; push_cast at hsg
  have hch : (921454888 : ℝ) / 10 ^ 9 ≤ cos p.H ∧ cos p.H ≤ 921454910 / 10 ^ 9 := by
    have := hbox.2.2.1; unfold DT.Lean20D.cosHBox DT.Lean20D.QBox.mem at this; push_cast at this; exact this
  have hsh : (-388485377 : ℝ) / 10 ^ 9 ≤ sin p.H ∧ sin p.H ≤ -388485327 / 10 ^ 9 := by
    have := hbox.2.2.2.1; unfold DT.Lean20D.sinHBox DT.Lean20D.QBox.mem at this; push_cast at this; exact this
  have hxg := hbox.2.2.2.2.2.2.2.2.1; unfold DT.Lean20D.xGBox DT.Lean20D.QBox.mem at hxg; push_cast at hxg
  have hxh : (635234730 : ℝ) / 10 ^ 9 ≤ p.s.x p.H ∧ p.s.x p.H ≤ 635234766 / 10 ^ 9 := by
    have := hbox.2.2.2.2.2.2.2.2.2.1; unfold DT.Lean20D.xHBox DT.Lean20D.QBox.mem at this; push_cast at this; exact this
  have hccG : (827706684 : ℝ) / 10 ^ 9 ≤ p.s.c p.G ∧ p.s.c p.G ≤ 827706696 / 10 ^ 9 := by
    have := hbox.2.2.2.2.2.2.2.2.2.2.1; unfold DT.Lean20D.cGBox DT.Lean20D.QBox.mem at this; push_cast at this; exact this
  have hccH : (772319099 : ℝ) / 10 ^ 9 ≤ p.s.c p.H ∧ p.s.c p.H ≤ 772319130 / 10 ^ 9 := by
    have := hbox.2.2.2.2.2.2.2.2.2.2.2; unfold DT.Lean20D.cHBox DT.Lean20D.QBox.mem at this; push_cast at this; exact this
  have hsin_H : sin (p.s.normalAngle 1 p.H) = sin p.H * p.s.c p.H + cos p.H * p.s.x p.H := by
    unfold StripData.normalAngle
    have hHm : p.H ∈ Icc p.s.lo p.s.hi := p.pars.hH_mem
    rw [one_mul, sin_add, p.s.cos_angle hHm, p.s.sin_angle hHm]
  have hsin_G : sin (p.s.normalAngle 1 p.G) = sin p.G * p.s.c p.G + cos p.G * p.s.x p.G := by
    unfold StripData.normalAngle
    have hGm : p.G ∈ Icc p.s.lo p.s.hi := p.pars.hG_mem
    rw [one_mul, sin_add, p.s.cos_angle hGm, p.s.sin_angle hGm]
  have hsin_lb_val : sin (289 / 1000 : ℝ) < sin (p.s.normalAngle 1 p.H) := by
    have hval : sin (289 / 1000 : ℝ) ≤ 0.2850 :=
      (DT.Lean18N.sin_bounds_11_nn (by norm_num)).2.trans (by unfold DT.Lean18N.sinLo11'; norm_num)
    rw [hsin_H]; nlinarith [hsh.1, hch.1, hxh.1, hccH.1, hccH.2]
  have hsin_ub_val : sin (p.s.normalAngle 1 p.G) < sin (313 / 1000 : ℝ) := by
    have hval : (0.3079 : ℝ) ≤ sin (313 / 1000 : ℝ) :=
      (by unfold DT.Lean18N.sinHi11'; norm_num : (0.3079 : ℝ) ≤ DT.Lean18N.sinHi11' (313 / 1000)).trans
        (DT.Lean18N.sin_bounds_11_nn (by norm_num)).1
    rw [hsin_G]; nlinarith [hsg.2, hcg.2, hxg.2, hccG.1, hccG.2]
  have hlo : (289 / 1000 : ℝ) ≤ p.s.normalAngle 1 p.H := by
    by_contra hlt; push Not at hlt
    have := Real.strictMonoOn_sin
      ⟨by linarith [hH_ang.1, pi_gt_three], by linarith [hH_ang.2, pi_gt_three]⟩
      ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩ hlt
    linarith
  have hhi : p.s.normalAngle 1 p.G ≤ (313 / 1000 : ℝ) := by
    by_contra hgt; push Not at hgt
    have := Real.strictMonoOn_sin
      ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
      ⟨by linarith [hG_ang.1, pi_gt_three], by linarith [hG_ang.2, pi_gt_three]⟩ hgt
    linarith
  exact ⟨hlo.trans hH_le, hle_G.trans hhi⟩

/-! ## 4. 真实保护射线隶属与短下轨长度界 -/

lemma topSite_fst_mem_K (p : Plan) : p.topSite.1 ∈ p.built.K :=
  DT.Lean23I.core_subset_K p ⟨p.topSite, DT.Lean23L.topSite_mem_head p, rfl⟩

lemma rt_pt_mem_K (p : Plan) (i : ℕ) :
    p.T + (0.18 * ((1.18 : ℝ) ^ i)⁻¹) • DT.unitVec 0.688 ∈ p.built.K := by
  have hg_mem : guard p.topSite 0.688 0.18 coeffT i ∈ p.head :=
    Or.inr (Or.inl (Or.inr (Or.inr ⟨i, rfl⟩)))
  exact DT.Lean23I.core_subset_K p ⟨_, hg_mem, rfl⟩

lemma rep1_topSite_fst_mem_pool (p : Plan) : (p.rep 1 p.topSite).1 ∈ p.pool :=
  Or.inl (Set.mem_iUnion.mpr ⟨0, ⟨(p.rep 1 p.topSite).1,
    ⟨p.rep 1 p.topSite, DT.Lean23L.rep_one_topSite_mem_unit p, rfl⟩,
    by simp [Plan.pt, Plan.rep, simIter_zero]⟩⟩)

lemma rp0_pt_mem_pool (p : Plan) (i : ℕ) :
    (p.rep 1 p.topSite).1 + (0.329266 * p.m * ((1.18 : ℝ) ^ i)⁻¹) • DT.unitVec (-0.971) ∈ p.pool := by
  have hg_mem : guard (p.rep 1 p.topSite) (-0.971) (0.329266 * p.m) coeffP0 i ∈ p.unit :=
    Or.inr (Or.inl (Or.inl (Or.inr (Or.inr ⟨i, rfl⟩))))
  exact Or.inl (Set.mem_iUnion.mpr ⟨0, ⟨(guard (p.rep 1 p.topSite) (-0.971) (0.329266 * p.m) coeffP0 i).1,
    ⟨_, hg_mem, rfl⟩, by change simIter p.E p.k 0 _ = _; rw [simIter_zero]; rfl⟩⟩)

/-- `p.k² * (p.v p.G - p.v p.H) ≤ 0.335 * p.m`（直接来自 `Lean23M` 与 `Lean20D` 紧包围盒）。 -/
lemma plan_rep2_lower_short_len_le (p : Plan) :
    p.k ^ 2 * (p.v p.G - p.v p.H) ≤ 0.335 * p.m := by
  have hvG := DT.Lean23M.vG_mem p
  have hvH := DT.Lean23M.vH_mem p
  have hvG' : (88120848600000000000 : ℝ) / SR ≤ p.v p.G ∧ p.v p.G ≤ 88120849000000000000 / SR := hvG
  have hvH' : (69645980000000000000 : ℝ) / SR ≤ p.v p.H ∧ p.v p.H ≤ 69645980300000000000 / SR := hvH
  have hdv : p.v p.G - p.v p.H ≤ 0.184749 := by
    have hdiff : (88120849000000000000 : ℝ) / SR - 69645980000000000000 / SR ≤ 0.184749 := by
      unfold SR S; norm_num
    linarith
  have hk_hi : p.k < 0.037043 := by
    have ht := DT.Lean20C.scale_tight_of_ideal p.ideal
    change scale p.s p.G p.B < 0.037043
    linarith [ht.2]
  have hm_lo : (0.000758 : ℝ) < p.m := (p.bounds (DT.Radial21.realized p)).ml
  have hk_pos : 0 < p.k := p.pars.hk_pos
  have hdv_nn : 0 ≤ p.v p.G - p.v p.H := by
    have : (69645980300000000000 : ℝ) / SR ≤ (88120848600000000000 : ℝ) / SR := by unfold SR S; norm_num
    linarith
  have h1 : p.k ^ 2 ≤ (0.037043 : ℝ) ^ 2 := by nlinarith
  have h2 : p.k ^ 2 * (p.v p.G - p.v p.H) ≤ (0.037043 : ℝ) ^ 2 * 0.184749 :=
    mul_le_mul h1 hdv hdv_nn (by norm_num)
  linarith

/-! ## 5. 上/下轨切向坐标展开与 `det2` / `‖·‖²` 通用界 -/

private lemma neg_tangent_one_eq (p : Plan) (g : ℝ) :
    -p.s.tangent 1 g = !₂[-sin (p.s.normalAngle 1 g), cos (p.s.normalAngle 1 g)] := by
  ext k; fin_cases k <;>
    simp [StripData.tangent, railTangent, StripData.normalAngle, StripData.angle, rot90, eVec]

private lemma tangent_neg_one_eq (p : Plan) (g : ℝ) :
    p.s.tangent (-1) g = !₂[-sin (p.s.normalAngle (-1) g), cos (p.s.normalAngle (-1) g)] := by
  ext k; fin_cases k <;>
    simp [StripData.tangent, railTangent, StripData.normalAngle, StripData.angle, rot90, eVec]

private lemma upper_rail_chord_mvt_det2_left (p : Plan) {g : ℝ} {w : P}
    (hg : g ∈ Ico (-p.X) p.G) :
    ∃ c ∈ Ioo g p.G,
      det2 ((p.u p.G - p.u g)⁻¹ • (p.s.rail 1 g - p.T)) w = det2 (-p.s.tangent 1 c) w := by
  have hsub : ∀ t ∈ Icc g p.G, t ∈ Icc p.s.lo p.s.hi :=
    fun t ht => ⟨le_of_lt (lt_of_lt_of_le p.pars.hlo (hg.1.trans ht.1)),
      le_of_lt (lt_of_le_of_lt ht.2 p.pars.hhi)⟩
  have hγ : ∀ t ∈ Icc g p.G,
      HasDerivAt (fun x => -p.s.rail 1 x) (p.s.speed 1 t • (-p.s.tangent 1 t)) t := by
    intro t ht
    convert (p.s.hasDerivAt_rail (σ := 1) (by norm_num) (hsub t ht)).neg using 1
    simp [smul_neg]
  have hs : ∀ t ∈ Icc g p.G, HasDerivAt p.u (p.s.speed 1 t) t := by
    intro t ht
    have hstr : t ∈ Ioo p.s.lo p.s.hi :=
      ⟨lt_of_lt_of_le p.pars.hlo (hg.1.trans ht.1), lt_of_le_of_lt ht.2 p.pars.hhi⟩
    change HasDerivAt (fun x => 2 * p.X + p.s.arcLen 1 (-p.X) x) (p.s.speed 1 t) t
    simpa using (p.s.hasDerivAt_arcLen (σ := 1) p.pars.hX_mem hstr).const_add (2 * p.X)
  have hspd : ∀ t ∈ Ioo g p.G, 0 < p.s.speed 1 t :=
    fun t ht => p.s.speed_pos (σ := 1) (by norm_num) (hsub t (Ioo_subset_Icc_self ht))
  obtain ⟨c, hc, heq⟩ := cauchy_mvt_det2_left (w := w) hg.2 hγ hs hspd
  refine ⟨c, hc, ?_⟩
  convert heq using 2
  ext k; simp [Plan.T]; ring

private lemma upper_rail_chord_mvt_inner_right (p : Plan) {g : ℝ} {w : P}
    (hg : g ∈ Ico (-p.X) p.G) :
    ∃ c ∈ Ioo g p.G,
      ⟪w, (p.u p.G - p.u g)⁻¹ • (p.s.rail 1 g - p.T)⟫ = ⟪w, -p.s.tangent 1 c⟫ := by
  have hsub : ∀ t ∈ Icc g p.G, t ∈ Icc p.s.lo p.s.hi :=
    fun t ht => ⟨le_of_lt (lt_of_lt_of_le p.pars.hlo (hg.1.trans ht.1)),
      le_of_lt (lt_of_le_of_lt ht.2 p.pars.hhi)⟩
  have hγ : ∀ t ∈ Icc g p.G,
      HasDerivAt (fun x => -p.s.rail 1 x) (p.s.speed 1 t • (-p.s.tangent 1 t)) t := by
    intro t ht
    convert (p.s.hasDerivAt_rail (σ := 1) (by norm_num) (hsub t ht)).neg using 1
    simp [smul_neg]
  have hs : ∀ t ∈ Icc g p.G, HasDerivAt p.u (p.s.speed 1 t) t := by
    intro t ht
    have hstr : t ∈ Ioo p.s.lo p.s.hi :=
      ⟨lt_of_lt_of_le p.pars.hlo (hg.1.trans ht.1), lt_of_le_of_lt ht.2 p.pars.hhi⟩
    change HasDerivAt (fun x => 2 * p.X + p.s.arcLen 1 (-p.X) x) (p.s.speed 1 t) t
    simpa using (p.s.hasDerivAt_arcLen (σ := 1) p.pars.hX_mem hstr).const_add (2 * p.X)
  have hspd : ∀ t ∈ Ioo g p.G, 0 < p.s.speed 1 t :=
    fun t ht => p.s.speed_pos (σ := 1) (by norm_num) (hsub t (Ioo_subset_Icc_self ht))
  obtain ⟨c, hc, heq⟩ := cauchy_mvt_inner_right (w := w) hg.2 hγ hs hspd
  refine ⟨c, hc, ?_⟩
  convert heq using 2
  ext k; simp [Plan.T]; ring

private lemma lower_rail_chord_mvt_det2_left (p : Plan) {g : ℝ} {w : P}
    (hg : g ∈ Ioc p.H p.G) :
    ∃ c ∈ Ioo p.H g,
      det2 ((p.v g - p.v p.H)⁻¹ • (p.s.rail (-1) g - p.s.rail (-1) p.H)) w = det2 (p.s.tangent (-1) c) w := by
  have hsub : ∀ t ∈ Icc p.H g, t ∈ Icc p.s.lo p.s.hi :=
    fun t ht => ⟨le_of_lt (lt_of_lt_of_le p.pars.hlo (p.pars.hXH.trans ht.1)),
      le_of_lt (lt_of_le_of_lt (ht.2.trans hg.2) p.pars.hhi)⟩
  have hγ : ∀ t ∈ Icc p.H g,
      HasDerivAt (p.s.rail (-1)) (p.s.speed (-1) t • p.s.tangent (-1) t) t :=
    fun t ht => p.s.hasDerivAt_rail (σ := -1) (by norm_num) (hsub t ht)
  have hs : ∀ t ∈ Icc p.H g, HasDerivAt p.v (p.s.speed (-1) t) t := by
    intro t ht
    have hstr : t ∈ Ioo p.s.lo p.s.hi :=
      ⟨lt_of_lt_of_le p.pars.hlo (p.pars.hXH.trans ht.1),
        lt_of_le_of_lt (ht.2.trans hg.2) p.pars.hhi⟩
    exact p.s.hasDerivAt_arcLen (σ := -1) p.pars.hX_mem hstr
  have hspd : ∀ t ∈ Ioo p.H g, 0 < p.s.speed (-1) t :=
    fun t ht => p.s.speed_pos (σ := -1) (by norm_num) (hsub t (Ioo_subset_Icc_self ht))
  exact cauchy_mvt_det2_left (w := w) hg.1 hγ hs hspd

private lemma lower_rail_chord_mvt_inner_right (p : Plan) {g : ℝ} {w : P}
    (hg : g ∈ Ioc p.H p.G) :
    ∃ c ∈ Ioo p.H g,
      ⟪w, (p.v g - p.v p.H)⁻¹ • (p.s.rail (-1) g - p.s.rail (-1) p.H)⟫ = ⟪w, p.s.tangent (-1) c⟫ := by
  have hsub : ∀ t ∈ Icc p.H g, t ∈ Icc p.s.lo p.s.hi :=
    fun t ht => ⟨le_of_lt (lt_of_lt_of_le p.pars.hlo (p.pars.hXH.trans ht.1)),
      le_of_lt (lt_of_le_of_lt (ht.2.trans hg.2) p.pars.hhi)⟩
  have hγ : ∀ t ∈ Icc p.H g,
      HasDerivAt (p.s.rail (-1)) (p.s.speed (-1) t • p.s.tangent (-1) t) t :=
    fun t ht => p.s.hasDerivAt_rail (σ := -1) (by norm_num) (hsub t ht)
  have hs : ∀ t ∈ Icc p.H g, HasDerivAt p.v (p.s.speed (-1) t) t := by
    intro t ht
    have hstr : t ∈ Ioo p.s.lo p.s.hi :=
      ⟨lt_of_lt_of_le p.pars.hlo (p.pars.hXH.trans ht.1),
        lt_of_le_of_lt (ht.2.trans hg.2) p.pars.hhi⟩
    exact p.s.hasDerivAt_arcLen (σ := -1) p.pars.hX_mem hstr
  have hspd : ∀ t ∈ Ioo p.H g, 0 < p.s.speed (-1) t :=
    fun t ht => p.s.speed_pos (σ := -1) (by norm_num) (hsub t (Ioo_subset_Icc_self ht))
  exact cauchy_mvt_inner_right (w := w) hg.1 hγ hs hspd

lemma upper_arcLen_pos (p : Plan) {g : ℝ} (hg : g ∈ Ico (-p.X) p.G) : 0 < p.u p.G - p.u g := by
  have hs : ∀ t ∈ Icc g p.G, HasDerivAt p.u (p.s.speed 1 t) t := by
    intro t ht
    have hstr : t ∈ Ioo p.s.lo p.s.hi :=
      ⟨lt_of_lt_of_le p.pars.hlo (hg.1.trans ht.1), lt_of_le_of_lt ht.2 p.pars.hhi⟩
    change HasDerivAt (fun x => 2 * p.X + p.s.arcLen 1 (-p.X) x) (p.s.speed 1 t) t
    simpa using (p.s.hasDerivAt_arcLen (σ := 1) p.pars.hX_mem hstr).const_add (2 * p.X)
  have hsm : StrictMonoOn p.u (Icc g p.G) :=
    strictMonoOn_of_deriv_pos (convex_Icc g p.G)
      (fun t ht => (hs t ht).continuousAt.continuousWithinAt)
      (fun t ht => by
        have ht' : t ∈ Ioo g p.G := by simpa [interior_Icc] using ht
        rw [(hs t (Ioo_subset_Icc_self ht')).deriv]
        exact p.s.speed_pos (σ := 1) (by norm_num)
          ⟨le_of_lt (lt_of_lt_of_le p.pars.hlo (hg.1.trans ht'.1.le)),
            le_of_lt (lt_of_le_of_lt ht'.2.le p.pars.hhi)⟩)
  linarith [hsm (left_mem_Icc.mpr hg.2.le) (right_mem_Icc.mpr hg.2.le) hg.2]

lemma lower_short_arcLen_pos (p : Plan) {g : ℝ} (hg : g ∈ Ioc p.H p.G) : 0 < p.v g - p.v p.H := by
  have hs : ∀ t ∈ Icc p.H g, HasDerivAt p.v (p.s.speed (-1) t) t := by
    intro t ht
    have hstr : t ∈ Ioo p.s.lo p.s.hi :=
      ⟨lt_of_lt_of_le p.pars.hlo (p.pars.hXH.trans ht.1),
        lt_of_le_of_lt (ht.2.trans hg.2) p.pars.hhi⟩
    exact p.s.hasDerivAt_arcLen (σ := -1) p.pars.hX_mem hstr
  have hsm : StrictMonoOn p.v (Icc p.H g) :=
    strictMonoOn_of_deriv_pos (convex_Icc p.H g)
      (fun t ht => (hs t ht).continuousAt.continuousWithinAt)
      (fun t ht => by
        have ht' : t ∈ Ioo p.H g := by simpa [interior_Icc] using ht
        rw [(hs t (Ioo_subset_Icc_self ht')).deriv]
        exact p.s.speed_pos (σ := -1) (by norm_num)
          ⟨le_of_lt (lt_of_lt_of_le p.pars.hlo (p.pars.hXH.trans ht'.1.le)),
            le_of_lt (lt_of_le_of_lt (ht'.2.le.trans hg.2) p.pars.hhi)⟩)
  linarith [hsm (left_mem_Icc.mpr hg.1.le) (right_mem_Icc.mpr hg.1.le) hg.1]

/-- `det2` 与内积的三角恒等式。 -/
private lemma norm_sq_ge_of_inner_unit {w u : P} {δ : ℝ}
    (hw : ‖w‖ = 1) (hδ : 0 ≤ δ) (h : δ ≤ ⟪w, u⟫) : δ ^ 2 ≤ ‖u‖ ^ 2 := by
  have hcs : ⟪w, u⟫ ≤ ‖w‖ * ‖u‖ := real_inner_le_norm w u
  rw [hw, one_mul] at hcs
  have : δ ≤ ‖u‖ := h.trans hcs
  nlinarith

/-! ## 6. 接缝 0：`T = p.topSite.1`，`p.upper (-p.X)` 对 `p.rep 1 '' p.lower p.H`（`W = p.built.K`） -/

/-- **接缝 0 全域严格 `Four` 主定理**（任意 `s > 0, t > 0` 及任意尺度比 `s / t`）：
    对任意 `g_u ∈ [-p.X, p.G)` 与 `g_l ∈ (p.H, p.G]`，公共角点 `p.topSite.1` 与
    保护射线 `p.rt` 中某个保护点严格阻挡 `p.s.rail 1 g_u` 与 `simStep p.E p.k (p.s.rail (-1) g_l)`。 -/
theorem seam0_strict_four_param (p : Plan) {gu gl : ℝ}
    (hgu : gu ∈ Ico (-p.X) p.G) (hgl : gl ∈ Ioc p.H p.G) :
    Four p.built.K (p.s.rail 1 gu) (simStep p.E p.k (p.s.rail (-1) gl)) := by
  have hk_pos : 0 < p.k := p.pars.hk_pos
  set s : ℝ := p.u p.G - p.u gu
  set t : ℝ := p.k * (p.v gl - p.v p.H)
  have hs_pos : 0 < s := upper_arcLen_pos p hgu
  have hv_pos : 0 < p.v gl - p.v p.H := lower_short_arcLen_pos p hgl
  have ht_pos : 0 < t := mul_pos hk_pos hv_pos
  set U : P := s⁻¹ • (p.s.rail 1 gu - p.T)
  set Vraw : P := (p.v gl - p.v p.H)⁻¹ • (p.s.rail (-1) gl - p.s.rail (-1) p.H)
  set V : P := conjY Vraw
  set eT : P := DT.unitVec 0.688
  have hT_eq : simStep p.E p.k (p.s.rail (-1) p.H) = p.T := by
    have := congrArg Prod.fst (DT.Lean23L.rep_one_lowerH_eq_topSite p)
    simpa [DT.Lean23L.rep_one, Plan.topSite] using this
  have hU_pt : p.T + s • U = p.s.rail 1 gu := by
    simp only [U, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul, add_sub_cancel]
  have hV_pt : p.T + t • V = simStep p.E p.k (p.s.rail (-1) gl) := by
    have hdiff : simStep p.E p.k (p.s.rail (-1) gl) - simStep p.E p.k (p.s.rail (-1) p.H) =
        p.k • conjY (p.s.rail (-1) gl - p.s.rail (-1) p.H) := by
      ext k; simp only [simStep, conjY, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      fin_cases k <;> simp <;> ring
    have hsm : t • V = simStep p.E p.k (p.s.rail (-1) gl) - p.T := by
      rw [← hT_eq, hdiff]
      simp only [t, V, Vraw]
      ext k
      have hlin : (conjY ((p.v gl - p.v p.H)⁻¹ • (p.s.rail (-1) gl - p.s.rail (-1) p.H))) k =
          (p.v gl - p.v p.H)⁻¹ * (conjY (p.s.rail (-1) gl - p.s.rail (-1) p.H)) k := by
        fin_cases k
        · simp [conjY, PiLp.smul_apply, smul_eq_mul]
        · simp [conjY, PiLp.smul_apply, smul_eq_mul]; ring
      simp only [PiLp.smul_apply, smul_eq_mul, hlin]
      field_simp [hv_pos.ne']
    rw [hsm, add_sub_cancel]
  -- 1. 长度上界：0.85 * min s t ≤ 0.18
  have hfirst : (0.85 : ℝ) * min s t ≤ 0.18 := by
    have hvG := DT.Lean23M.vG_mem p
    have hvH := DT.Lean23M.vH_mem p
    have hv_hi : p.v gl - p.v p.H ≤ 0.185 := by
      have hv_mono : p.v gl ≤ p.v p.G := by
        by_cases heq : gl = p.G
        · subst heq; exact le_rfl
        · have hs' : ∀ u ∈ Icc gl p.G, HasDerivAt p.v (p.s.speed (-1) u) u := fun u hu =>
            p.s.hasDerivAt_arcLen (σ := -1) p.pars.hX_mem
              ⟨lt_of_lt_of_le p.pars.hlo (p.pars.hXH.trans (hgl.1.le.trans hu.1)),
                lt_of_le_of_lt hu.2 p.pars.hhi⟩
          have hsm : StrictMonoOn p.v (Icc gl p.G) :=
            strictMonoOn_of_deriv_pos (convex_Icc gl p.G)
              (fun u hu => (hs' u hu).continuousAt.continuousWithinAt)
              (fun u hu => by
                have hu' : u ∈ Ioo gl p.G := by simpa [interior_Icc] using hu
                rw [(hs' u (Ioo_subset_Icc_self hu')).deriv]
                exact p.s.speed_pos (σ := -1) (by norm_num)
                  ⟨le_of_lt (lt_of_lt_of_le p.pars.hlo (p.pars.hXH.trans (hgl.1.le.trans hu'.1.le))),
                    le_of_lt (lt_of_le_of_lt hu'.2.le p.pars.hhi)⟩)
          exact (hsm (left_mem_Icc.mpr hgl.2) (right_mem_Icc.mpr hgl.2)
            (lt_of_le_of_ne hgl.2 heq)).le
      have hvG' : p.v p.G ≤ 88120849000000000000 / SR := hvG.2
      have hvH' : (69645980000000000000 : ℝ) / SR ≤ p.v p.H := hvH.1
      have hdiff : (88120849000000000000 : ℝ) / SR - 69645980000000000000 / SR ≤ 0.185 := by
        unfold SR S; norm_num
      linarith
    have hk_hi : p.k < 0.038 := p.width.2
    have ht_hi : t ≤ 0.01 := by nlinarith
    exact (mul_le_mul_of_nonneg_left (min_le_right s t) (by norm_num)).trans (by linarith)
  -- 2. 由 Cauchy MVT 给出全部 det2 与 ‖·‖² 界
  have hang1 := (DT.Lean23I.plan_upper_angle_and_curvature_first p).1
  have hVe : (0.92 : ℝ) ≤ det2 V eT := by
    have hrew : det2 V eT = -det2 Vraw (conjY eT) := by
      have := det2_conjY Vraw (conjY eT)
      rw [conjY_conjY] at this
      exact this
    rw [hrew]
    obtain ⟨c, hc, heq⟩ := lower_rail_chord_mvt_det2_left p (w := conjY eT) hgl
    rw [heq, tangent_neg_one_eq]
    have hcb : p.s.normalAngle (-1) c ∈ Icc (-1088 / 1000 : ℝ) (-879 / 1000) :=
      plan_normalAngle_neg_short_bounds p ⟨hc.1.le, hc.2.le.trans hgl.2⟩
    have hcalc : -det2 !₂[-sin (p.s.normalAngle (-1) c), cos (p.s.normalAngle (-1) c)] (conjY eT) =
        cos (0.688 + p.s.normalAngle (-1) c) := by
      have he0 : eT 0 = cos 0.688 := rfl
      have he1 : eT 1 = sin 0.688 := rfl
      simp only [det2, conjY, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_add]
      change -((-sin (p.s.normalAngle (-1) c)) * (-eT 1) - cos (p.s.normalAngle (-1) c) * eT 0) = _
      rw [he0, he1]; ring
    rw [hcalc]
    have hlb := one_sub_sq_div_two_le_cos (0.688 + p.s.normalAngle (-1) c)
    have hsq : (0.688 + p.s.normalAngle (-1) c) ^ 2 ≤ (0.400 : ℝ) ^ 2 := by
      nlinarith [hcb.1, hcb.2]
    linarith
  have heU : (0.90 : ℝ) ≤ det2 eT U := by
    obtain ⟨c, hc, heq⟩ := upper_rail_chord_mvt_det2_left p (w := eT) hgu
    have hflip : det2 eT U = -det2 U eT := by unfold det2; ring
    rw [hflip, heq, neg_tangent_one_eq]
    have hca : p.s.normalAngle 1 c ∈ Icc (249 / 1000 : ℝ) (360 / 1000) :=
      hang1 c ⟨hgu.1.trans hc.1.le, hc.2.le⟩
    have hcalc : -det2 !₂[-sin (p.s.normalAngle 1 c), cos (p.s.normalAngle 1 c)] eT =
        cos (0.688 - p.s.normalAngle 1 c) := by
      have he0 : eT 0 = cos 0.688 := rfl
      have he1 : eT 1 = sin 0.688 := rfl
      simp only [det2, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_sub]
      rw [he0, he1]; ring
    rw [hcalc]
    have hlb := one_sub_sq_div_two_le_cos (0.688 - p.s.normalAngle 1 c)
    have hsq : (0.688 - p.s.normalAngle 1 c) ^ 2 ≤ (0.439 : ℝ) ^ 2 := by
      nlinarith [hca.1, hca.2]
    linarith
  have hVU : 0 < det2 V U ∧ det2 V U ≤ 0.75 := by
    obtain ⟨c, hc, heq1⟩ := upper_rail_chord_mvt_det2_left p (w := V) hgu
    have h1 : det2 V U = -det2 (-p.s.tangent 1 c) V := by
      have : det2 V U = -det2 U V := by unfold det2; ring
      rw [this, heq1]
    rw [h1]
    have h2 : -det2 (-p.s.tangent 1 c) V = -det2 Vraw (conjY (-p.s.tangent 1 c)) := by
      have hsub' := det2_conjY Vraw (conjY (-p.s.tangent 1 c))
      rw [conjY_conjY] at hsub'
      have : -det2 (-p.s.tangent 1 c) V = det2 V (-p.s.tangent 1 c) := by unfold det2; ring
      rw [this, hsub']
    rw [h2]
    obtain ⟨d, hd, heq2⟩ := lower_rail_chord_mvt_det2_left p (w := conjY (-p.s.tangent 1 c)) hgl
    rw [heq2, neg_tangent_one_eq, tangent_neg_one_eq]
    have hca : p.s.normalAngle 1 c ∈ Icc (249 / 1000 : ℝ) (360 / 1000) :=
      hang1 c ⟨hgu.1.trans hc.1.le, hc.2.le⟩
    have hdb : p.s.normalAngle (-1) d ∈ Icc (-1088 / 1000 : ℝ) (-879 / 1000) :=
      plan_normalAngle_neg_short_bounds p ⟨hd.1.le, hd.2.le.trans hgl.2⟩
    have hcalc : -det2 !₂[-sin (p.s.normalAngle (-1) d), cos (p.s.normalAngle (-1) d)]
          (conjY !₂[-sin (p.s.normalAngle 1 c), cos (p.s.normalAngle 1 c)]) =
        sin (-(p.s.normalAngle 1 c + p.s.normalAngle (-1) d)) := by
      simp only [det2, conjY, Matrix.cons_val_zero, Matrix.cons_val_one, Real.sin_neg, Real.sin_add]
      change -((-sin (p.s.normalAngle (-1) d)) * (-cos (p.s.normalAngle 1 c)) -
        cos (p.s.normalAngle (-1) d) * (-sin (p.s.normalAngle 1 c))) = _
      ring
    have harg_lo : (0.519 : ℝ) ≤ -(p.s.normalAngle 1 c + p.s.normalAngle (-1) d) := by
      linarith [hca.2, hdb.2]
    have harg_hi : -(p.s.normalAngle 1 c + p.s.normalAngle (-1) d) ≤ (0.839 : ℝ) := by
      linarith [hca.1, hdb.1]
    rw [hcalc]
    constructor
    · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_gt_three])
    · have hm := Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
        ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩ harg_hi
      have hsin839 : sin (0.839 : ℝ) ≤ 0.75 :=
        (DT.Lean18N.sin_bounds_11_nn (by norm_num)).2.trans (by unfold DT.Lean18N.sinLo11'; norm_num)
      exact hm.trans hsin839
  have hU2 : (0.99 : ℝ) ≤ ‖U‖ ^ 2 := by
    let wU : P := !₂[-sin (0.3045 : ℝ), cos (0.3045 : ℝ)]
    have hwU : ‖wU‖ = 1 := by
      have hsq : ‖wU‖ ^ 2 = 1 := by
        rw [norm2]; simp only [wU, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith [Real.sin_sq_add_cos_sq 0.3045]
      nlinarith [norm_nonneg wU]
    obtain ⟨c, hc, heq⟩ := upper_rail_chord_mvt_inner_right p (w := wU) hgu
    have hca := hang1 c ⟨hgu.1.trans hc.1.le, hc.2.le⟩
    have hdot : (0.996 : ℝ) ≤ ⟪wU, U⟫ := by
      rw [heq, neg_tangent_one_eq, dot2]
      simp only [wU, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hcid : (-sin 0.3045) * (-sin (p.s.normalAngle 1 c)) +
          cos 0.3045 * cos (p.s.normalAngle 1 c) = cos (p.s.normalAngle 1 c - 0.3045) := by
        rw [Real.cos_sub]; ring
      rw [hcid]
      have hlb := one_sub_sq_div_two_le_cos (p.s.normalAngle 1 c - 0.3045)
      nlinarith [hca.1, hca.2]
    have := norm_sq_ge_of_inner_unit hwU (by norm_num) hdot
    linarith
  have hV2 : (0.98 : ℝ) ≤ ‖V‖ ^ 2 := by
    rw [norm_sq_conjY]
    let wV : P := !₂[-sin (-0.9835 : ℝ), cos (-0.9835 : ℝ)]
    have hwV : ‖wV‖ = 1 := by
      have hsq : ‖wV‖ ^ 2 = 1 := by
        rw [norm2]; simp only [wV, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith [Real.sin_sq_add_cos_sq (-0.9835)]
      nlinarith [norm_nonneg wV]
    obtain ⟨d, hd, heq⟩ := lower_rail_chord_mvt_inner_right p (w := wV) hgl
    have hdb := plan_normalAngle_neg_short_bounds p ⟨hd.1.le, hd.2.le.trans hgl.2⟩
    have hdot : (0.994 : ℝ) ≤ ⟪wV, Vraw⟫ := by
      rw [heq, tangent_neg_one_eq, dot2]
      simp only [wV, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hcid : (-sin (-0.9835)) * (-sin (p.s.normalAngle (-1) d)) +
          cos (-0.9835) * cos (p.s.normalAngle (-1) d) =
          cos (p.s.normalAngle (-1) d - (-0.9835)) := by
        rw [Real.cos_sub]; ring
      rw [hcid]
      have hlb := one_sub_sq_div_two_le_cos (p.s.normalAngle (-1) d - (-0.9835))
      nlinarith [hdb.1, hdb.2]
    have := norm_sq_ge_of_inner_unit hwV (by norm_num) hdot
    linarith
  rw [← hU_pt, ← hV_pt]
  exact wedge_min_expand_swapped (cLo := 0.85) (cHi := 1.01)
    (α := 0.75) (β₁ := 0.92) (β₂ := 0.90) (ν₁ := 0.98) (ν₂ := 0.99)
    (topSite_fst_mem_K p) (rt_pt_mem_K p) hs_pos ht_pos
    (by norm_num) (by norm_num) hfirst (norm_unitVec_eq_one 0.688)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hVU.1 hVU.2 hVe heU hU2 hV2

/-- **接缝 0 集合形式严格 `Four`**：任意非公共角点对 `a ∈ p.upper (-p.X)`、`b ∈ p.rep 1 '' p.lower p.H`。 -/
theorem seam0_strict_four (p : Plan) {a b : Site}
    (ha : a ∈ p.upper (-p.X)) (hb : b ∈ p.rep 1 '' p.lower p.H)
    (ha_ne : a.1 ≠ p.T) (hb_ne : b.1 ≠ p.T) :
    Four p.built.K a.1 b.1 := by
  obtain ⟨gu, hgu, rfl⟩ := ha
  obtain ⟨b0, ⟨gl, hgl, rfl⟩, rfl⟩ := hb
  have hgu_ne : gu ≠ p.G := fun heq => ha_ne (by simp [heq, Plan.T])
  have hgl_ne : gl ≠ p.H := fun heq => hb_ne (by
    have := congrArg Prod.fst (DT.Lean23L.rep_one_lowerH_eq_topSite p)
    simpa [heq, DT.Lean23L.rep_one, Plan.topSite] using this)
  have hb_eq : (p.rep 1 (p.s.rail (-1) gl, p.v gl)).1 = simStep p.E p.k (p.s.rail (-1) gl) := by
    simp [DT.Lean23L.rep_one]
  rw [hb_eq]
  exact seam0_strict_four_param p ⟨hgu.1, lt_of_le_of_ne hgu.2 hgu_ne⟩
    ⟨lt_of_le_of_ne hgl.1 hgl_ne.symm, hgl.2⟩

/-- **接缝 0 严格 `Agrees`**。 -/
theorem seam0_strict_agrees (p : Plan) {a b : Site}
    (ha : a ∈ p.upper (-p.X)) (hb : b ∈ p.rep 1 '' p.lower p.H)
    (ha_ne : a.1 ≠ p.T) (hb_ne : b.1 ≠ p.T) :
    Agrees p.built p.built.K a b := by
  intro s v hsupp hlt
  exact (excludes_four hsupp (seam0_strict_four p ha hb ha_ne hb_ne)).elim

/-- **接缝 0 边缘 1（`a = p.topSite`）**：对整条 `p.rep 1 '' p.lower p.H` 无条件闭合（调 `Lean23H`）。 -/
theorem seam0_top_agrees (p : Plan) {b : Site} (hb : b ∈ p.rep 1 '' p.lower p.H) :
    Agrees p.built p.built.K p.topSite b :=
  DT.Lean23H.tiles_rep_lower_short_K p (le_rfl : 1 ≤ 1)
    p.topSite
    ⟨(p.s.rail (-1) p.H, p.v p.H), DT.Lean23L.lowerH_mem_lower_H p,
      DT.Lean23L.rep_one_lowerH_eq_topSite p⟩
    b hb

/-- **接缝 0 边缘 2（`b = p.topSite`，`gu ∈ (-p.X, p.G]`）**：无条件闭合（调 `Lean23I`）。 -/
theorem seam0_upper_interior_top_agrees (p : Plan) {gu : ℝ} (hgu : gu ∈ Ioc (-p.X) p.G) :
    Agrees p.built p.built.K (p.s.rail 1 gu, p.u gu) p.topSite := by
  by_cases heq : gu = p.G
  · subst heq
    intro s v _ hlt
    simp [Plan.topSite, Plan.T] at hlt
  · intro s v hsupp _
    exact (DT.Lean23I.plan_first_upper_stop p ⟨hgu.1.le, hgu.2⟩ ⟨p.pars.hXG, le_rfl⟩
      heq (Or.inl ⟨hgu.1, lt_of_le_of_ne hgu.2 heq⟩) hsupp).elim

/-- **接缝 0 总装（显式仅留单一点对 `(C, T)`）**。 -/
theorem seam0_tiles_of_CT_agrees (p : Plan)
    (hCT : Agrees p.built p.built.K (p.s.rail 1 (-p.X), p.u (-p.X)) p.topSite) :
    Tiles p.built p.built.K (p.upper (-p.X)) (p.rep 1 '' p.lower p.H) := by
  have hsub_u : Icc (-p.X) p.G ⊆ Icc p.s.lo p.s.hi := fun t ht =>
    ⟨le_of_lt (lt_of_lt_of_le p.pars.hlo ht.1), le_of_lt (lt_of_le_of_lt ht.2 p.pars.hhi)⟩
  have hsub_l : Icc p.H p.G ⊆ Icc p.s.lo p.s.hi := fun t ht =>
    hsub_u ⟨p.pars.hXH.trans ht.1, ht.2⟩
  intro a ha b hb
  by_cases hbT : b.1 = p.T
  · obtain ⟨b0, ⟨gl, hgl, rfl⟩, rfl⟩ := hb
    have hgl_eq : gl = p.H := by
      have hT_eq : simStep p.E p.k (p.s.rail (-1) p.H) = p.T := by
        simpa [DT.Lean23L.rep_one, Plan.topSite] using congrArg Prod.fst (DT.Lean23L.rep_one_lowerH_eq_topSite p)
      have hb_fst : (p.rep 1 (p.s.rail (-1) gl, p.v gl)).1 = simStep p.E p.k (p.s.rail (-1) gl) := by
        simp [DT.Lean23L.rep_one]
      have hsame_img : simStep p.E p.k (p.s.rail (-1) gl) = simStep p.E p.k (p.s.rail (-1) p.H) := by
        rw [← hb_fst, hbT, hT_eq]
      have hsame : p.s.rail (-1) gl = p.s.rail (-1) p.H :=
        DT.Lean23L.simIter_inj p 1 (by simpa [simIter_succ, simIter_zero] using hsame_img)
      exact strip_rail_injOn p.s (by norm_num) hsub_l hgl ⟨le_rfl, p.pars.hHG⟩ hsame
    subst hgl_eq
    rw [DT.Lean23L.rep_one_lowerH_eq_topSite p]
    obtain ⟨gu, hgu, rfl⟩ := ha
    rcases eq_or_lt_of_le hgu.1 with h | h
    · subst h; exact hCT
    · exact seam0_upper_interior_top_agrees p ⟨h, hgu.2⟩
  · by_cases haT : a.1 = p.T
    · obtain ⟨gu, hgu, rfl⟩ := ha
      have hgu_eq : gu = p.G :=
        strip_rail_injOn p.s (by norm_num) hsub_u hgu ⟨p.pars.hXG, le_rfl⟩ haT
      subst hgu_eq
      exact seam0_top_agrees p hb
    · exact seam0_strict_agrees p ha hb haT hbT

/-! ## 7. 接缝 1：`p.rep 1 '' p.upper p.H` 对 `p.rep 2 '' p.lower p.H`（`W = p.pool` / `p.built.K`）
    及任意 `j ≥ 1` 推广 -/

/-- **接缝 1 全域严格 `Four` 主定理（`W = p.pool`，任意尺度比 `s / t`）**。 -/
theorem seam1_strict_four_param_pool (p : Plan) {gu gl : ℝ}
    (hgu : gu ∈ Ico p.H p.G) (hgl : gl ∈ Ioc p.H p.G) :
    Four p.pool (simIter p.E p.k 1 (p.s.rail 1 gu)) (simIter p.E p.k 2 (p.s.rail (-1) gl)) := by
  have hk_pos : 0 < p.k := p.pars.hk_pos
  set s : ℝ := p.k * (p.u p.G - p.u gu)
  set t : ℝ := p.k ^ 2 * (p.v gl - p.v p.H)
  have hu_pos : 0 < p.u p.G - p.u gu := upper_arcLen_pos p ⟨p.pars.hXH.trans hgu.1, hgu.2⟩
  have hv_pos : 0 < p.v gl - p.v p.H := lower_short_arcLen_pos p hgl
  have hs_pos : 0 < s := mul_pos hk_pos hu_pos
  have ht_pos : 0 < t := mul_pos (sq_pos_of_pos hk_pos) hv_pos
  set T1 : P := (p.rep 1 p.topSite).1
  set Uraw : P := (p.u p.G - p.u gu)⁻¹ • (p.s.rail 1 gu - p.T)
  set U : P := conjY Uraw
  set V : P := (p.v gl - p.v p.H)⁻¹ • (p.s.rail (-1) gl - p.s.rail (-1) p.H)
  set eP0 : P := DT.unitVec (-0.971)
  have hT1_eq_u : simIter p.E p.k 1 p.T = T1 := by simp [T1, Plan.rep, Plan.topSite]
  have hT1_eq_l : simIter p.E p.k 2 (p.s.rail (-1) p.H) = T1 := by
    have := congrArg Prod.fst (DT.Lean23L.rep_succ_lowerH_eq_rep_topSite p 1)
    simpa [T1, Plan.rep] using this
  have hU_pt : T1 + s • U = simIter p.E p.k 1 (p.s.rail 1 gu) := by
    have hdiff : simIter p.E p.k 1 (p.s.rail 1 gu) - T1 = p.k • conjY (p.s.rail 1 gu - p.T) := by
      rw [← hT1_eq_u]
      ext k; fin_cases k <;>
        simp [simIter_succ, simIter_zero, simStep, conjY, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul] <;> ring
    have hsm : s • U = simIter p.E p.k 1 (p.s.rail 1 gu) - T1 := by
      rw [hdiff]
      ext k
      have hlin : (conjY Uraw) k = (p.u p.G - p.u gu)⁻¹ * (conjY (p.s.rail 1 gu - p.T)) k := by
        fin_cases k
        · simp [Uraw, conjY, PiLp.smul_apply, smul_eq_mul]
        · simp [Uraw, conjY, PiLp.smul_apply, smul_eq_mul]; ring
      simp only [s, U, PiLp.smul_apply, smul_eq_mul, hlin]
      field_simp [hu_pos.ne']
    rw [hsm, add_sub_cancel]
  have hV_pt : T1 + t • V = simIter p.E p.k 2 (p.s.rail (-1) gl) := by
    have hdiff : simIter p.E p.k 2 (p.s.rail (-1) gl) - T1 =
        p.k ^ 2 • (p.s.rail (-1) gl - p.s.rail (-1) p.H) := by
      rw [← hT1_eq_l]
      ext k; fin_cases k <;>
        simp [simIter_succ, simIter_zero, simStep, conjY, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul] <;> ring
    have hsm : t • V = simIter p.E p.k 2 (p.s.rail (-1) gl) - T1 := by
      rw [hdiff]
      ext k
      simp only [t, V, PiLp.smul_apply, smul_eq_mul]
      field_simp [hv_pos.ne']
    rw [hsm, add_sub_cancel]
  -- 1. 长度上界：0.925 * min s t ≤ 0.925 * t ≤ 0.925 * (0.3343 * p.m) ≤ 0.329266 * p.m
  have hfirst : (0.925 : ℝ) * min s t ≤ 0.329266 * p.m := by
    have hv_le : p.v gl - p.v p.H ≤ p.v p.G - p.v p.H := by
      by_cases heq : gl = p.G
      · subst heq; exact le_rfl
      · have hs' : ∀ u ∈ Icc gl p.G, HasDerivAt p.v (p.s.speed (-1) u) u := fun u hu =>
          p.s.hasDerivAt_arcLen (σ := -1) p.pars.hX_mem
            ⟨lt_of_lt_of_le p.pars.hlo (p.pars.hXH.trans (hgl.1.le.trans hu.1)),
              lt_of_le_of_lt hu.2 p.pars.hhi⟩
        have hsm : StrictMonoOn p.v (Icc gl p.G) :=
          strictMonoOn_of_deriv_pos (convex_Icc gl p.G)
            (fun u hu => (hs' u hu).continuousAt.continuousWithinAt)
            (fun u hu => by
              have hu' : u ∈ Ioo gl p.G := by simpa [interior_Icc] using hu
              rw [(hs' u (Ioo_subset_Icc_self hu')).deriv]
              exact p.s.speed_pos (σ := -1) (by norm_num)
                ⟨le_of_lt (lt_of_lt_of_le p.pars.hlo (p.pars.hXH.trans (hgl.1.le.trans hu'.1.le))),
                  le_of_lt (lt_of_le_of_lt hu'.2.le p.pars.hhi)⟩)
        have := (hsm (left_mem_Icc.mpr hgl.2) (right_mem_Icc.mpr hgl.2)
          (lt_of_le_of_ne hgl.2 heq)).le
        linarith
    have ht_le : t ≤ 0.335 * p.m :=
      (mul_le_mul_of_nonneg_left hv_le (sq_nonneg p.k)).trans (plan_rep2_lower_short_len_le p)
    have hm_pos : 0 < p.m := by linarith [(p.bounds (DT.Radial21.realized p)).ml]
    exact (mul_le_mul_of_nonneg_left (min_le_right s t) (by norm_num)).trans (by linarith)
  -- 2. 由短轨紧 normalAngle 界与 Cauchy MVT 给出全部 det2 / ‖·‖² 界
  have hUe : (0.776 : ℝ) ≤ det2 U eP0 := by
    have hrew : det2 U eP0 = -det2 Uraw (conjY eP0) := by
      have := det2_conjY Uraw (conjY eP0)
      rw [conjY_conjY] at this
      exact this
    rw [hrew]
    obtain ⟨c, hc, heq⟩ := upper_rail_chord_mvt_det2_left p (w := conjY eP0)
      ⟨p.pars.hXH.trans hgu.1, hgu.2⟩
    rw [heq, neg_tangent_one_eq]
    have hca : p.s.normalAngle 1 c ∈ Icc (289 / 1000 : ℝ) (313 / 1000) :=
      plan_normalAngle_pos_short_bounds p ⟨hgu.1.trans hc.1.le, hc.2.le⟩
    have hcalc : -det2 !₂[-sin (p.s.normalAngle 1 c), cos (p.s.normalAngle 1 c)] (conjY eP0) =
        cos (0.971 - p.s.normalAngle 1 c) := by
      have he0 : eP0 0 = cos (-0.971) := rfl
      have he1 : eP0 1 = sin (-0.971) := rfl
      simp only [det2, conjY, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_sub]
      change -((-sin (p.s.normalAngle 1 c)) * (-eP0 1) - cos (p.s.normalAngle 1 c) * eP0 0) = _
      rw [he0, he1, Real.cos_neg, Real.sin_neg]; ring
    rw [hcalc]
    have hmono : cos (0.682 : ℝ) ≤ cos (0.971 - p.s.normalAngle 1 c) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [hca.2], by linarith [hca.1, pi_gt_three]⟩
        ⟨by norm_num, by linarith [pi_gt_three]⟩ (by linarith [hca.1])
    have hcos682 : (0.776 : ℝ) ≤ cos (0.682 : ℝ) :=
      (by unfold DT.Lean18N.cosLo10'; norm_num : (0.776 : ℝ) ≤ DT.Lean18N.cosLo10' 0.682).trans
        (DT.Lean18N.cos_bounds_12 0.682).1
    exact hcos682.trans hmono
  have heV : (0.993 : ℝ) ≤ det2 eP0 V := by
    obtain ⟨d, hd, heq⟩ := lower_rail_chord_mvt_det2_left p (w := eP0) hgl
    have hflip : det2 eP0 V = -det2 V eP0 := by unfold det2; ring
    rw [hflip, heq, tangent_neg_one_eq]
    have hdb : p.s.normalAngle (-1) d ∈ Icc (-1088 / 1000 : ℝ) (-879 / 1000) :=
      plan_normalAngle_neg_short_bounds p ⟨hd.1.le, hd.2.le.trans hgl.2⟩
    have hcalc : -det2 !₂[-sin (p.s.normalAngle (-1) d), cos (p.s.normalAngle (-1) d)] eP0 =
        cos (0.971 + p.s.normalAngle (-1) d) := by
      have he0 : eP0 0 = cos (-0.971) := rfl
      have he1 : eP0 1 = sin (-0.971) := rfl
      simp only [det2, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_add]
      rw [he0, he1, Real.cos_neg, Real.sin_neg]; ring
    rw [hcalc]
    have hlb := one_sub_sq_div_two_le_cos (0.971 + p.s.normalAngle (-1) d)
    nlinarith [hdb.1, hdb.2]
  have hUV : 0 < det2 U V ∧ det2 U V ≤ 0.717 := by
    obtain ⟨c, hc, heq1⟩ := upper_rail_chord_mvt_det2_left p (w := conjY V)
      ⟨p.pars.hXH.trans hgu.1, hgu.2⟩
    have h1 : det2 U V = -det2 Uraw (conjY V) := by
      have := det2_conjY Uraw (conjY V)
      rw [conjY_conjY] at this
      exact this
    rw [h1, heq1]
    have h2 : -det2 (-p.s.tangent 1 c) (conjY V) = -det2 V (conjY (-p.s.tangent 1 c)) := by
      have hsub' := det2_conjY V (conjY (-p.s.tangent 1 c))
      rw [conjY_conjY] at hsub'
      have : -det2 (-p.s.tangent 1 c) (conjY V) = det2 (conjY V) (-p.s.tangent 1 c) := by
        unfold det2; ring
      rw [this, hsub']
    rw [h2]
    obtain ⟨d, hd, heq2⟩ := lower_rail_chord_mvt_det2_left p (w := conjY (-p.s.tangent 1 c)) hgl
    rw [heq2, neg_tangent_one_eq, tangent_neg_one_eq]
    have hca : p.s.normalAngle 1 c ∈ Icc (289 / 1000 : ℝ) (313 / 1000) :=
      plan_normalAngle_pos_short_bounds p ⟨hgu.1.trans hc.1.le, hc.2.le⟩
    have hdb : p.s.normalAngle (-1) d ∈ Icc (-1088 / 1000 : ℝ) (-879 / 1000) :=
      plan_normalAngle_neg_short_bounds p ⟨hd.1.le, hd.2.le.trans hgl.2⟩
    have hcalc : -det2 !₂[-sin (p.s.normalAngle (-1) d), cos (p.s.normalAngle (-1) d)]
          (conjY !₂[-sin (p.s.normalAngle 1 c), cos (p.s.normalAngle 1 c)]) =
        sin (-(p.s.normalAngle 1 c + p.s.normalAngle (-1) d)) := by
      simp only [det2, conjY, Matrix.cons_val_zero, Matrix.cons_val_one, Real.sin_neg, Real.sin_add]
      change -((-sin (p.s.normalAngle (-1) d)) * (-cos (p.s.normalAngle 1 c)) -
        cos (p.s.normalAngle (-1) d) * (-sin (p.s.normalAngle 1 c))) = _
      ring
    have harg_lo : (0.566 : ℝ) ≤ -(p.s.normalAngle 1 c + p.s.normalAngle (-1) d) := by
      linarith [hca.2, hdb.2]
    have harg_hi : -(p.s.normalAngle 1 c + p.s.normalAngle (-1) d) ≤ (0.799 : ℝ) := by
      linarith [hca.1, hdb.1]
    rw [hcalc]
    constructor
    · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_gt_three])
    · have hm := Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
        ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩ harg_hi
      have hsin799 : sin (0.799 : ℝ) ≤ 0.717 :=
        (DT.Lean18N.sin_bounds_11_nn (by norm_num)).2.trans (by unfold DT.Lean18N.sinLo11'; norm_num)
      exact hm.trans hsin799
  have hU2 : (0.999 : ℝ) ≤ ‖U‖ ^ 2 := by
    rw [norm_sq_conjY]
    let wU : P := !₂[-sin (0.301 : ℝ), cos (0.301 : ℝ)]
    have hwU : ‖wU‖ = 1 := by
      have hsq : ‖wU‖ ^ 2 = 1 := by
        rw [norm2]; simp only [wU, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith [Real.sin_sq_add_cos_sq 0.301]
      nlinarith [norm_nonneg wU]
    obtain ⟨c, hc, heq⟩ := upper_rail_chord_mvt_inner_right p (w := wU) ⟨p.pars.hXH.trans hgu.1, hgu.2⟩
    have hca := plan_normalAngle_pos_short_bounds p ⟨hgu.1.trans hc.1.le, hc.2.le⟩
    have hdot : (0.9996 : ℝ) ≤ ⟪wU, Uraw⟫ := by
      rw [heq, neg_tangent_one_eq, dot2]
      simp only [wU, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hcid : (-sin 0.301) * (-sin (p.s.normalAngle 1 c)) +
          cos 0.301 * cos (p.s.normalAngle 1 c) = cos (p.s.normalAngle 1 c - 0.301) := by
        rw [Real.cos_sub]; ring
      rw [hcid]
      have hlb := one_sub_sq_div_two_le_cos (p.s.normalAngle 1 c - 0.301)
      nlinarith [hca.1, hca.2]
    have := norm_sq_ge_of_inner_unit hwU (by norm_num) hdot
    linarith
  have hV2 : (0.989 : ℝ) ≤ ‖V‖ ^ 2 := by
    let wV : P := !₂[-sin (-0.9835 : ℝ), cos (-0.9835 : ℝ)]
    have hwV : ‖wV‖ = 1 := by
      have hsq : ‖wV‖ ^ 2 = 1 := by
        rw [norm2]; simp only [wV, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith [Real.sin_sq_add_cos_sq (-0.9835)]
      nlinarith [norm_nonneg wV]
    obtain ⟨d, hd, heq⟩ := lower_rail_chord_mvt_inner_right p (w := wV) hgl
    have hdb := plan_normalAngle_neg_short_bounds p ⟨hd.1.le, hd.2.le.trans hgl.2⟩
    have hdot : (0.9945 : ℝ) ≤ ⟪wV, V⟫ := by
      rw [heq, tangent_neg_one_eq, dot2]
      simp only [wV, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hcid : (-sin (-0.9835)) * (-sin (p.s.normalAngle (-1) d)) +
          cos (-0.9835) * cos (p.s.normalAngle (-1) d) =
          cos (p.s.normalAngle (-1) d - (-0.9835)) := by
        rw [Real.cos_sub]; ring
      rw [hcid]
      have hlb := one_sub_sq_div_two_le_cos (p.s.normalAngle (-1) d - (-0.9835))
      nlinarith [hdb.1, hdb.2]
    have := norm_sq_ge_of_inner_unit hwV (by norm_num) hdot
    linarith
  rw [← hU_pt, ← hV_pt]
  exact wedge_min_expand (cLo := 0.925) (cHi := 1.095)
    (α := 0.717) (β₁ := 0.776) (β₂ := 0.993) (ν₁ := 0.999) (ν₂ := 0.989)
    (rep1_topSite_fst_mem_pool p) (rp0_pt_mem_pool p) hs_pos ht_pos
    (by norm_num) (by norm_num) hfirst (norm_unitVec_eq_one (-0.971))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hUV.1 hUV.2 hUe heV hU2 hV2

/-- **接缝 1 集合形式严格 `Four`（`W = p.pool`）**。 -/
theorem seam1_strict_four_pool (p : Plan) {a b : Site}
    (ha : a ∈ p.rep 1 '' p.upper p.H) (hb : b ∈ p.rep 2 '' p.lower p.H)
    (ha_ne : a.1 ≠ (p.rep 1 p.topSite).1) (hb_ne : b.1 ≠ (p.rep 1 p.topSite).1) :
    Four p.pool a.1 b.1 := by
  obtain ⟨a0, ⟨gu, hgu, rfl⟩, rfl⟩ := ha
  obtain ⟨b0, ⟨gl, hgl, rfl⟩, rfl⟩ := hb
  have hgu_ne : gu ≠ p.G := fun heq => ha_ne (by simp [heq, Plan.rep, Plan.topSite, Plan.T])
  have hgl_ne : gl ≠ p.H := fun heq => hb_ne (by
    have := congrArg Prod.fst (DT.Lean23L.rep_succ_lowerH_eq_rep_topSite p 1)
    simpa [heq, Plan.rep] using this)
  exact seam1_strict_four_param_pool p ⟨hgu.1, lt_of_le_of_ne hgu.2 hgu_ne⟩
    ⟨lt_of_le_of_ne hgl.1 hgl_ne.symm, hgl.2⟩

/-- **接缝 1 严格 `Agrees`（`W = p.pool` 与 `W = p.built.K`）**。 -/
theorem seam1_strict_agrees_pool (p : Plan) {a b : Site}
    (ha : a ∈ p.rep 1 '' p.upper p.H) (hb : b ∈ p.rep 2 '' p.lower p.H)
    (ha_ne : a.1 ≠ (p.rep 1 p.topSite).1) (hb_ne : b.1 ≠ (p.rep 1 p.topSite).1) :
    Agrees p.built p.pool a b := by
  intro s v hsupp _
  exact (excludes_four hsupp (seam1_strict_four_pool p ha hb ha_ne hb_ne)).elim

theorem seam1_strict_agrees_K (p : Plan) {a b : Site}
    (ha : a ∈ p.rep 1 '' p.upper p.H) (hb : b ∈ p.rep 2 '' p.lower p.H)
    (ha_ne : a.1 ≠ (p.rep 1 p.topSite).1) (hb_ne : b.1 ≠ (p.rep 1 p.topSite).1) :
    Agrees p.built p.built.K a b := by
  intro s v hsupp hlt
  have hsub : p.pool ⊆ p.built.K := DT.Lean23J.pool_subset_K p
  exact seam1_strict_agrees_pool p ha hb ha_ne hb_ne s v
    ⟨hsupp.1, hsupp.2.1, hsupp.2.2.1, fun w hw => hsupp.2.2.2 w (hsub hw)⟩ hlt

/-- **接缝 1 边缘 1（`a = p.rep 1 p.topSite`）**：在 `p.pool` 上无条件闭合（调 `Lean23H`）。 -/
theorem seam1_top_agrees_pool (p : Plan) {b : Site} (hb : b ∈ p.rep 2 '' p.lower p.H) :
    Agrees p.built p.pool (p.rep 1 p.topSite) b :=
  DT.Lean23H.tiles_rep_lower_short_pool p (by norm_num : 1 ≤ 2)
    (p.rep 1 p.topSite)
    ⟨(p.s.rail (-1) p.H, p.v p.H), DT.Lean23L.lowerH_mem_lower_H p,
      DT.Lean23L.rep_succ_lowerH_eq_rep_topSite p 1⟩
    b hb

/-- **接缝 1 边缘 2（`b = p.rep 1 p.topSite`，`gu ∈ (p.H, p.G]`）**：在 `p.pool` 上无条件闭合（调 `Lean23I`）。 -/
theorem seam1_upper_interior_top_agrees_pool (p : Plan) {gu : ℝ} (hgu : gu ∈ Ioc p.H p.G) :
    Agrees p.built p.pool (p.rep 1 (p.s.rail 1 gu, p.u gu)) (p.rep 1 p.topSite) := by
  by_cases heq : gu = p.G
  · subst heq
    intro s v _ hlt
    simp [Plan.topSite, Plan.T] at hlt
  · intro s v hsupp _
    have hsupp' : Support p.pool (p.pt 1 (p.s.rail 1 gu)) (p.pt 1 (p.s.rail 1 p.G)) s v := by
      simpa [Plan.pt, Plan.rep, Plan.topSite, Plan.T] using hsupp
    exact (DT.Lean23I.plan_copy_upper_stop_pool p 0 ⟨hgu.1.le, hgu.2⟩ ⟨p.pars.hHG, le_rfl⟩
      heq (Or.inl ⟨hgu.1, lt_of_le_of_ne hgu.2 heq⟩) hsupp').elim

/-- **推广到任意复制层 `j ≥ 1` 的严格接缝 `Agrees`（`W = p.pool` 与 `W = p.built.K`）**。 -/
theorem seam_j_strict_agrees_pool (p : Plan) {j : ℕ} (hj : 1 ≤ j) {a b : Site}
    (ha : a ∈ p.rep j '' p.upper p.H) (hb : b ∈ p.rep (j + 1) '' p.lower p.H)
    (ha_ne : a.1 ≠ (p.rep j p.topSite).1) (hb_ne : b.1 ≠ (p.rep j p.topSite).1) :
    Agrees p.built p.pool a b := by
  rcases Nat.exists_eq_add_of_le' hj with ⟨n, rfl⟩
  obtain ⟨a0, ha0, rfl⟩ := ha
  obtain ⟨b0, hb0, rfl⟩ := hb
  have ha1 : p.rep 1 a0 ∈ p.rep 1 '' p.upper p.H := ⟨a0, ha0, rfl⟩
  have hb1 : p.rep 2 b0 ∈ p.rep 2 '' p.lower p.H := ⟨b0, hb0, rfl⟩
  have heqa : p.rep (n + 1) a0 = p.rep n (p.rep 1 a0) := DT.Lean23J.rep_add p n 1 a0
  have heqb : p.rep (n + 1 + 1) b0 = p.rep n (p.rep 2 b0) := DT.Lean23J.rep_add p n 2 b0
  have heqT : (p.rep (n + 1) p.topSite).1 = simIter p.E p.k n (p.rep 1 p.topSite).1 := by
    rw [DT.Lean23J.rep_add p n 1 p.topSite]; rfl
  have ha1_ne : (p.rep 1 a0).1 ≠ (p.rep 1 p.topSite).1 := fun h =>
    ha_ne (by rw [heqa, heqT]; exact congrArg (simIter p.E p.k n) h)
  have hb1_ne : (p.rep 2 b0).1 ≠ (p.rep 1 p.topSite).1 := fun h =>
    hb_ne (by rw [heqb, heqT]; exact congrArg (simIter p.E p.k n) h)
  rw [heqa, heqb]
  have ha1_mem : (p.rep 1 a0).1 ∈ p.pool := by
    obtain ⟨gu, hgu, rfl⟩ := ha0
    exact DT.Lean23I.plan_copy_upper_mem_pool p 0 hgu
  have hb1_mem : (p.rep 2 b0).1 ∈ p.pool := by
    obtain ⟨gl, hgl, rfl⟩ := hb0
    exact DT.Lean23I.plan_copy_lower_mem_pool p 1 hgl
  exact DT.Lean23J.agrees_rep_transfer p n
    (seam1_strict_agrees_pool p ha1 hb1 ha1_ne hb1_ne)
    ha1_mem hb1_mem (DT.Lean23J.pt_image_pool_subset p n)

theorem seam_j_strict_agrees_K (p : Plan) {j : ℕ} (hj : 1 ≤ j) {a b : Site}
    (ha : a ∈ p.rep j '' p.upper p.H) (hb : b ∈ p.rep (j + 1) '' p.lower p.H)
    (ha_ne : a.1 ≠ (p.rep j p.topSite).1) (hb_ne : b.1 ≠ (p.rep j p.topSite).1) :
    Agrees p.built p.built.K a b := by
  intro s v hsupp hlt
  have hsub : p.pool ⊆ p.built.K := DT.Lean23J.pool_subset_K p
  exact seam_j_strict_agrees_pool p hj ha hb ha_ne hb_ne s v
    ⟨hsupp.1, hsupp.2.1, hsupp.2.2.1, fun w hw => hsupp.2.2.2 w (hsub hw)⟩ hlt

/-- **接缝 1 总装（`W = p.pool`，显式仅留单一点对 `(W, Y)`）**。 -/
theorem seam1_tiles_pool_of_WY_agrees (p : Plan)
    (hWY : Agrees p.built p.pool (p.rep 1 (p.s.rail 1 p.H, p.u p.H)) (p.rep 1 p.topSite)) :
    Tiles p.built p.pool (p.rep 1 '' p.upper p.H) (p.rep 2 '' p.lower p.H) := by
  have hsub : Icc p.H p.G ⊆ Icc p.s.lo p.s.hi := fun t ht =>
    ⟨le_of_lt (lt_of_lt_of_le p.pars.hlo (p.pars.hXH.trans ht.1)),
      le_of_lt (lt_of_le_of_lt ht.2 p.pars.hhi)⟩
  intro a ha b hb
  by_cases hbT : b.1 = (p.rep 1 p.topSite).1
  · obtain ⟨b0, ⟨gl, hgl, rfl⟩, rfl⟩ := hb
    have hgl_eq : gl = p.H := by
      have hT1_eq : (p.rep 2 (p.s.rail (-1) p.H, p.v p.H)).1 = (p.rep 1 p.topSite).1 :=
        congrArg Prod.fst (DT.Lean23L.rep_succ_lowerH_eq_rep_topSite p 1)
      have hsame_img : simIter p.E p.k 2 (p.s.rail (-1) gl) = simIter p.E p.k 2 (p.s.rail (-1) p.H) :=
        hbT.trans hT1_eq.symm
      exact strip_rail_injOn p.s (by norm_num) hsub hgl ⟨le_rfl, p.pars.hHG⟩
        (DT.Lean23L.simIter_inj p 2 hsame_img)
    subst hgl_eq
    rw [DT.Lean23L.rep_succ_lowerH_eq_rep_topSite p 1]
    obtain ⟨a0, ⟨gu, hgu, rfl⟩, rfl⟩ := ha
    rcases eq_or_lt_of_le hgu.1 with h | h
    · subst h; exact hWY
    · exact seam1_upper_interior_top_agrees_pool p ⟨h, hgu.2⟩
  · by_cases haT : a.1 = (p.rep 1 p.topSite).1
    · obtain ⟨a0, ⟨gu, hgu, rfl⟩, rfl⟩ := ha
      have hgu_eq : gu = p.G := by
        have hsame : p.s.rail 1 gu = p.s.rail 1 p.G :=
          DT.Lean23L.simIter_inj p 1 haT
        exact strip_rail_injOn p.s (by norm_num) hsub hgu ⟨p.pars.hHG, le_rfl⟩ hsame
      subst hgu_eq
      exact seam1_top_agrees_pool p hb
    · exact seam1_strict_agrees_pool p ha hb haT hbT

/-- **任意 `j ≥ 1` 接缝总装（`W = p.pool` 与 `W = p.built.K`，显式仅留单一点对 `(W, Y)`）**。 -/
theorem seam_j_tiles_pool_of_WY_agrees (p : Plan) {j : ℕ} (hj : 1 ≤ j)
    (hWY : Agrees p.built p.pool (p.rep 1 (p.s.rail 1 p.H, p.u p.H)) (p.rep 1 p.topSite)) :
    Tiles p.built p.pool (p.rep j '' p.upper p.H) (p.rep (j + 1) '' p.lower p.H) := by
  rcases Nat.exists_eq_add_of_le' hj with ⟨n, rfl⟩
  have heqA : p.rep (n + 1) '' p.upper p.H = p.rep n '' (p.rep 1 '' p.upper p.H) :=
    DT.Lean23L.rep_image_add p n 1 (p.upper p.H)
  have heqB : p.rep (n + 1 + 1) '' p.lower p.H = p.rep n '' (p.rep 2 '' p.lower p.H) :=
    DT.Lean23L.rep_image_add p n 2 (p.lower p.H)
  rw [heqA, heqB]
  have hA : ground (p.rep 1 '' p.upper p.H) ⊆ p.pool := by
    rintro _ ⟨_, ⟨a0, ha0, rfl⟩, rfl⟩
    obtain ⟨gu, hgu, rfl⟩ := ha0
    exact DT.Lean23I.plan_copy_upper_mem_pool p 0 hgu
  have hB : ground (p.rep 2 '' p.lower p.H) ⊆ p.pool := by
    rintro _ ⟨_, ⟨b0, hb0, rfl⟩, rfl⟩
    obtain ⟨gl, hgl, rfl⟩ := hb0
    exact DT.Lean23I.plan_copy_lower_mem_pool p 1 hgl
  exact DT.Lean23J.tiles_rep_transfer_pool p n (seam1_tiles_pool_of_WY_agrees p hWY) hA hB

theorem seam_j_tiles_K_of_WY_agrees (p : Plan) {j : ℕ} (hj : 1 ≤ j)
    (hWY : Agrees p.built p.pool (p.rep 1 (p.s.rail 1 p.H, p.u p.H)) (p.rep 1 p.topSite)) :
    Tiles p.built p.built.K (p.rep j '' p.upper p.H) (p.rep (j + 1) '' p.lower p.H) :=
  DT.Lean23J.tiles_mono_W p (DT.Lean23J.pool_subset_K p) (seam_j_tiles_pool_of_WY_agrees p hj hWY)

#print axioms wedge_min
#print axioms pick_guard_band
#print axioms wedge_min_expand
#print axioms wedge_min_expand_swapped
#print axioms cauchy_mvt_det2_left
#print axioms cauchy_mvt_inner_right
#print axioms plan_normalAngle_neg_short_bounds
#print axioms plan_normalAngle_pos_short_bounds
#print axioms plan_rep2_lower_short_len_le
#print axioms seam0_strict_four_param
#print axioms seam0_strict_four
#print axioms seam0_strict_agrees
#print axioms seam0_top_agrees
#print axioms seam0_upper_interior_top_agrees
#print axioms seam0_tiles_of_CT_agrees
#print axioms seam1_strict_four_param_pool
#print axioms seam1_strict_four_pool
#print axioms seam1_strict_agrees_pool
#print axioms seam1_strict_agrees_K
#print axioms seam1_top_agrees_pool
#print axioms seam1_upper_interior_top_agrees_pool
#print axioms seam_j_strict_agrees_pool
#print axioms seam_j_strict_agrees_K
#print axioms seam1_tiles_pool_of_WY_agrees
#print axioms seam_j_tiles_pool_of_WY_agrees
#print axioms seam_j_tiles_K_of_WY_agrees

end
end DT.Lean25K
