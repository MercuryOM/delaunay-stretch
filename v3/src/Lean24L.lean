import Lean23G
import Lean23H

/-!
# Lean24L：同一对上下轨关系的完整闭合（含双端点与复制层）

命名空间：`DT.Lean24L`
依赖：`Lean23G`、`Lean23H`（均基于 `Mixed22`）。

本模块补全 `Plan.Compare` 中同一对上下轨（及下轨自身）的全部配对关系：
1. **通用纯解析门线交叉封锁 `no_support_of_gate_cross`**：
   对任意 `S : StripData`、`σ₁² = σ₂² = 1` 及 `g₁ < g_m < g₂ ∈ [S.lo, S.hi]`，
   若 `S.rail (-1) g_m, S.rail 1 g_m ∈ K`，且弦 `(S.rail σ₁ g₁, S.rail σ₂ g₂)`
   与门线段 `(S.rail (-1) g_m, S.rail 1 g_m)` 在沿 `eVec g_m` 的交点 `M` 处
   严格位于 `mb` 与 `mt` 之间（`0 < u₂ * v₁b - u₁ * v₂b` 且 `u₂ * v₁t - u₁ * v₂t < 0`），
   则 `(S.rail σ₁ g₁, S.rail σ₂ g₂)` 不可能存在 `Support K`（同时覆盖 `s > 0` 与 `s = 0`）。
2. **第一段主轨 `A = p.upper (-p.X), B = p.lower (-p.X)`（`W = p.built.K`）**：
   - 以 `g_m = p.H` 及 `Lean20D`/`Lean21D` 紧有理包围盒闭合两组异轨双端点
     `(-p.X, p.G)` 与 `(p.G, -p.X)`。
   - 联合 `DT.Lean23G.first_diff_rail_dichotomy` 得到全区间双向 `Tiles`：
     `tiles_primary_upper_lower_K`、`tiles_primary_lower_upper_K`。
   - 复用 `DT.Lean23H.tiles_lower_primary_K` 导出 `tiles_primary_lower_self_K`。
3. **短轨与复制层 `p.rep j '' p.upper p.H`、`p.rep j '' p.lower p.H`（任意 `j ≥ 1`，特化 `j = 1`）**：
   - 以 `g_m = -0.35`（位于 `Radial21` 第 `13` 号窗口内）经 `frame_ok` 单窗精确 `rfl`
     包围盒闭合任意包含两短轨的 `W` 上的两组异轨双端点 `(p.H, p.G)` 与 `(p.G, p.H)`。
   - 联合 `DT.Lean23G.short_diff_rail_dichotomy` 得到一般 `W` 与 `p.built.K` 上的双向 `Tiles`。
   - 通过 `pull` 与 `realSim_pow_f` 传递给全部复制层 `j ≥ 1`（`W = p.pool` 与 `W = p.built.K`），
     并复用 `DT.Lean23H.tiles_rep_lower_short_pool` / `tiles_rep_lower_short_K` 给出复制下轨自匹配。
4. **总汇总定理 `lean24L_summary`**。
-/

open Real Set Filter Topology DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean20D DT.Lean21D DT.Lean23G DT.Lean23H
open scoped RealInnerProductSpace Classical

namespace DT.Lean24L
noncomputable section

/-! ## 1. 通用门线交叉封锁定理（覆盖任意符号 `σ₁, σ₂ = ±1` 与 `s ≥ 0`） -/

private lemma eq_zero_of_ortho_eVec {w : P} {g : ℝ}
    (hwe : ⟪w, eVec g⟫ = 0) (hwn : ⟪w, rot90 (eVec g)⟫ = 0) : w = 0 := by
  have h1 : w 0 * Real.cos g + w 1 * Real.sin g = 0 := by
    rw [dot2, eVec_zero, eVec_one] at hwe; exact hwe
  have h2 : w 0 * (-Real.sin g) + w 1 * Real.cos g = 0 := by
    rw [dot2, rot90_zero, rot90_one, eVec_zero, eVec_one] at hwn; exact hwn
  have hsq : Real.cos g ^ 2 + Real.sin g ^ 2 = 1 := Real.cos_sq_add_sin_sq g
  apply PiLp.ext; intro i; fin_cases i
  · change w 0 = 0
    linear_combination Real.cos g * h1 - Real.sin g * h2 - w 0 * hsq
  · change w 1 = 0
    linear_combination Real.sin g * h1 + Real.cos g * h2 - w 1 * hsq

private lemma cross_identity_eVec (p1 p2 M mb : P) (g : ℝ) :
    ⟪M - mb, rot90 (eVec g)⟫ * ⟪p2 - p1, eVec g⟫ -
      ⟪M - mb, eVec g⟫ * ⟪p2 - p1, rot90 (eVec g)⟫ =
    turn p1 p2 M - turn p1 p2 mb := by
  have hsq : Real.cos g ^ 2 + Real.sin g ^ 2 = 1 := Real.cos_sq_add_sin_sq g
  rw [dot2, dot2, dot2, dot2]
  simp only [PiLp.sub_apply, rot90_zero, rot90_one, eVec_zero, eVec_one]
  unfold turn
  linear_combination ((M 1 - mb 1) * (p2 0 - p1 0) - (M 0 - mb 0) * (p2 1 - p1 1)) * hsq

private lemma radical_affine (s : ℝ) (v p1 O : P) (r t : ℝ) (a b : P) :
    let φ := fun z : P => (val s v z - val s v p1) - s * (‖O - z‖ ^ 2 - r ^ 2)
    φ ((1 - t) • a + t • b) = (1 - t) * φ a + t * φ b := by
  dsimp only
  unfold val
  simp only [← real_inner_self_eq_norm_sq, dot2, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

/-- 同一参数 `g_m` 上两轨点在前进轴 `eVec g_m` 上的投影相等。 -/
private lemma rail_proj_eq_bot (S : StripData) {σ g_m : ℝ}
    (hσ : σ ^ 2 = 1) (hm : g_m ∈ Icc S.lo S.hi) :
    ⟪S.rail σ g_m, eVec g_m⟫ = ⟪S.rail (-1) g_m, eVec g_m⟫ := by
  rcases mul_eq_zero.mp (show (σ - 1) * (σ + 1) = 0 by nlinarith) with h | h
  · have hσ1 : σ = 1 := by linarith
    subst hσ1
    have hgate : S.rail 1 g_m - S.rail (-1) g_m = (2 * S.r g_m * S.x g_m) • rot90 (eVec g_m) := by
      have hsub := S.rail_top_sub_bot hm
      rw [← rot90_eVec_eq_normalVec] at hsub
      exact hsub
    have h0 : ⟪S.rail 1 g_m - S.rail (-1) g_m, eVec g_m⟫ = 0 := by
      rw [hgate, real_inner_smul_left, inner_rot90_eVec, sub_self, Real.sin_zero]; ring
    rw [inner_sub_left] at h0
    linarith
  · have hσm1 : σ = -1 := by linarith
    rw [hσm1]

/-- **通用门线交叉封锁定理**：
    若 `g₁ < g_m < g₂` 均在 `S` 内，`K` 包含内点门对 `mb = S.rail (-1) g_m`、`mt = S.rail 1 g_m`，
    且弦 `(S.rail σ₁ g₁, S.rail σ₂ g₂)` 穿过开区间 `(mb, mt)`（以无分母行列式表达），
    则 `(S.rail σ₁ g₁, S.rail σ₂ g₂)` 不存在任何 `Support K`（同时涵盖 `s > 0` 与 `s = 0`）。 -/
theorem no_support_of_gate_cross (S : StripData) {K : Set P} {σ₁ σ₂ g₁ g_m g₂ s : ℝ} {v : P}
    (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1)
    (h1 : g₁ ∈ Icc S.lo S.hi) (hm : g_m ∈ Icc S.lo S.hi) (h2 : g₂ ∈ Icc S.lo S.hi)
    (hlt1 : g₁ < g_m) (hlt2 : g_m < g₂)
    (hkm_b : S.rail (-1) g_m ∈ K) (hkm_t : S.rail 1 g_m ∈ K)
    (hdet_b : 0 < ⟪S.rail σ₂ g₂ - S.rail (-1) g_m, eVec g_m⟫ *
        ⟪S.rail σ₁ g₁ - S.rail (-1) g_m, rot90 (eVec g_m)⟫ -
      ⟪S.rail σ₁ g₁ - S.rail (-1) g_m, eVec g_m⟫ *
        ⟪S.rail σ₂ g₂ - S.rail (-1) g_m, rot90 (eVec g_m)⟫)
    (hdet_t : ⟪S.rail σ₂ g₂ - S.rail (-1) g_m, eVec g_m⟫ *
        ⟪S.rail σ₁ g₁ - S.rail 1 g_m, rot90 (eVec g_m)⟫ -
      ⟪S.rail σ₁ g₁ - S.rail (-1) g_m, eVec g_m⟫ *
        ⟪S.rail σ₂ g₂ - S.rail 1 g_m, rot90 (eVec g_m)⟫ < 0)
    (hsupp : Support K (S.rail σ₁ g₁) (S.rail σ₂ g₂) s v) : False := by
  set p1 := S.rail σ₁ g₁
  set p2 := S.rail σ₂ g₂
  set mb := S.rail (-1) g_m
  set mt := S.rail 1 g_m
  set eg := eVec g_m
  set ng := rot90 (eVec g_m)
  -- 1. 沿前进轴 `eg` 严格单调，得到 `u₁ < 0 < u₂` 与严格内交点 `M`
  set u1 : ℝ := ⟪p1 - mb, eg⟫
  set u2 : ℝ := ⟪p2 - mb, eg⟫
  have hu1_neg : u1 < 0 := by
    have hlt := S.rail_proj_strictMonoOn hσ₁ hm h1 hm hlt1
    have heq := rail_proj_eq_bot S hσ₁ hm
    dsimp only [u1, p1, mb, eg]
    rw [inner_sub_left]; linarith
  have hu2_pos : 0 < u2 := by
    have hlt := S.rail_proj_strictMonoOn hσ₂ hm hm h2 hlt2
    have heq := rail_proj_eq_bot S hσ₂ hm
    dsimp only [u2, p2, mb, eg]
    rw [inner_sub_left]; linarith
  have hden_pos : 0 < u2 - u1 := by linarith
  set lam : ℝ := (-u1) / (u2 - u1)
  have hlam_pos : 0 < lam := div_pos (by linarith) hden_pos
  have hlam_lt1 : lam < 1 := (div_lt_one hden_pos).mpr (by linarith)
  have h1lam_pos : 0 < 1 - lam := by linarith
  have h1lam_eq : 1 - lam = u2 / (u2 - u1) := by
    dsimp only [lam]; field_simp [hden_pos.ne']; ring
  set M : P := (1 - lam) • p1 + lam • p2
  have hM_e : ⟪M - mb, eg⟫ = 0 := by
    have hrew : M - mb = (1 - lam) • (p1 - mb) + lam • (p2 - mb) := by
      dsimp only [M]; module
    rw [hrew, inner_add_left, real_inner_smul_left, real_inner_smul_left, h1lam_eq]
    change (u2 / (u2 - u1)) * u1 + ((-u1) / (u2 - u1)) * u2 = 0
    field_simp [hden_pos.ne']; ring
  -- 2. 由两个行列式条件导出 `0 < ⟪ng, M - mb⟫` 与 `⟪ng, M - mt⟫ < 0`
  have hng_M_gt_mb : 0 < ⟪ng, M - mb⟫ := by
    have hrew : M - mb = (1 - lam) • (p1 - mb) + lam • (p2 - mb) := by
      dsimp only [M]; module
    rw [hrew, inner_add_right, real_inner_smul_right, real_inner_smul_right, h1lam_eq,
      real_inner_comm (p1 - mb) ng, real_inner_comm (p2 - mb) ng]
    have heq : u2 / (u2 - u1) * ⟪p1 - mb, ng⟫ + (-u1) / (u2 - u1) * ⟪p2 - mb, ng⟫ =
        (u2 * ⟪p1 - mb, ng⟫ - u1 * ⟪p2 - mb, ng⟫) / (u2 - u1) := by
      field_simp [hden_pos.ne']; ring
    rw [heq]
    exact div_pos hdet_b hden_pos
  have hng_M_lt_mt : ⟪ng, M - mt⟫ < 0 := by
    have hrew : M - mt = (1 - lam) • (p1 - mt) + lam • (p2 - mt) := by
      dsimp only [M]; module
    rw [hrew, inner_add_right, real_inner_smul_right, real_inner_smul_right, h1lam_eq,
      real_inner_comm (p1 - mt) ng, real_inner_comm (p2 - mt) ng]
    have heq : u2 / (u2 - u1) * ⟪p1 - mt, ng⟫ + (-u1) / (u2 - u1) * ⟪p2 - mt, ng⟫ =
        (u2 * ⟪p1 - mt, ng⟫ - u1 * ⟪p2 - mt, ng⟫) / (u2 - u1) := by
      field_simp [hden_pos.ne']; ring
    rw [heq]
    exact div_neg_of_neg_of_pos hdet_t hden_pos
  -- 3. `M` 严格位于门线段 `(mb, mt)` 上：`M = (1 - mu) • mb + mu • mt`
  have hgate_vec : mt - mb = (2 * S.r g_m * S.x g_m) • ng := by
    have h := S.rail_top_sub_bot hm
    rw [← rot90_eVec_eq_normalVec] at h
    exact h
  have hgate_len_pos : 0 < 2 * S.r g_m * S.x g_m :=
    mul_pos (mul_pos (by norm_num) (S.hr_pos g_m hm)) (S.x_pos hm)
  have hng_norm_sq : ⟪ng, ng⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_rot90, norm_eVec]; norm_num
  have hng_gate : ⟪ng, mt - mb⟫ = 2 * S.r g_m * S.x g_m := by
    rw [hgate_vec, real_inner_smul_right, hng_norm_sq, mul_one]
  set mu : ℝ := ⟪ng, M - mb⟫ / (2 * S.r g_m * S.x g_m)
  have hmu_pos : 0 < mu := div_pos hng_M_gt_mb hgate_len_pos
  have hmu_lt1 : mu < 1 := by
    rw [div_lt_one hgate_len_pos]
    have hsplit : ⟪ng, M - mb⟫ - ⟪ng, mt - mb⟫ = ⟪ng, M - mt⟫ := by
      rw [← inner_sub_right]; congr 1; module
    linarith
  have h1mu_pos : 0 < 1 - mu := by linarith
  have hM_gate : M = (1 - mu) • mb + mu • mt := by
    have heq_n : ⟪M - mb, ng⟫ = mu * (2 * S.r g_m * S.x g_m) := by
      rw [real_inner_comm]
      exact (div_mul_cancel₀ _ hgate_len_pos.ne').symm
    have hdiff_eq : M - mb = mu • (mt - mb) := by
      rw [hgate_vec, smul_smul]
      set w : P := M - mb - (mu * (2 * S.r g_m * S.x g_m)) • ng
      have hwe : ⟪w, eg⟫ = 0 := by
        dsimp only [w]
        rw [inner_sub_left, hM_e, real_inner_smul_left, inner_rot90_eVec,
          sub_self, Real.sin_zero]; ring
      have hwn : ⟪w, ng⟫ = 0 := by
        dsimp only [w]
        rw [inner_sub_left, heq_n, real_inner_smul_left, hng_norm_sq, mul_one, sub_self]
      exact sub_eq_zero.mp (eq_zero_of_ortho_eVec hwe hwn)
    have : M = mb + mu • (mt - mb) := by rw [← hdiff_eq]; module
    rw [this]; module
  -- 4. 分 `s = 0`（半平面）与 `s > 0`（仿射根轴）推出严格矛盾
  rcases hsupp.1.eq_or_lt with hs0 | hs_pos
  · subst hs0
    have hv12 : ⟪v, p2⟫ = ⟪v, p1⟫ := by
      have h := hsupp.2.2.1; unfold val at h; linarith
    have hv_mb_le : ⟪v, mb⟫ ≤ ⟪v, p1⟫ := by
      have h := hsupp.2.2.2 mb hkm_b; unfold val at h; linarith
    have hv_mt_le : ⟪v, mt⟫ ≤ ⟪v, p1⟫ := by
      have h := hsupp.2.2.2 mt hkm_t; unfold val at h; linarith
    have hv_M : ⟪v, M⟫ = ⟪v, p1⟫ := by
      dsimp only [M]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hv12]; ring
    have hv_M_gate : ⟪v, M⟫ = (1 - mu) * ⟪v, mb⟫ + mu * ⟪v, mt⟫ := by
      rw [hM_gate, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hv_mb_eq : ⟪v, mb⟫ = ⟪v, p1⟫ := by nlinarith
    have hturn_ne : turn p1 p2 mb ≠ 0 := by
      intro htz
      have hcol : turn p1 p2 M = 0 := by
        dsimp only [M]; unfold turn
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hcross := cross_identity_eVec p1 p2 M mb g_m
      have h1_pos : 0 < ⟪M - mb, ng⟫ := by rw [real_inner_comm]; exact hng_M_gt_mb
      have h2_pos : 0 < ⟪p2 - p1, eg⟫ := by
        have hrew : p2 - p1 = (p2 - mb) - (p1 - mb) := by module
        rw [hrew, inner_sub_left]; linarith
      have hcross_pos : 0 < ⟪M - mb, ng⟫ * ⟪p2 - p1, eg⟫ := mul_pos h1_pos h2_pos
      rw [hM_e, zero_mul, sub_zero, hcol, htz, sub_zero] at hcross
      linarith
    have hv0 : v = 0 := by
      rcases lt_or_gt_of_ne hturn_ne with hlt | hgt
      · have hta : 0 < turn p2 p1 mb := by
          have : turn p2 p1 mb = -turn p1 p2 mb := by unfold turn; ring
          linarith
        exact unique_normal hta hv12.symm (by linarith)
      · exact unique_normal hgt hv12 hv_mb_eq
    have hnorm := hsupp.2.1
    simp [hv0] at hnorm
  · let φ : P → ℝ := fun z => (val s v z - val s v p1) - s * (‖S.O g_m - z‖ ^ 2 - S.r g_m ^ 2)
    have hφ_aff : ∀ (t : ℝ) (a b : P), φ ((1 - t) • a + t • b) = (1 - t) * φ a + t * φ b :=
      radical_affine s v p1 (S.O g_m) (S.r g_m)
    have hpow1 : S.r g_m ^ 2 < ‖S.O g_m - p1‖ ^ 2 :=
      strip_center_power_pos S hσ₁ hm h1 hlt1.ne
    have hpow2 : S.r g_m ^ 2 < ‖S.O g_m - p2‖ ^ 2 :=
      strip_center_power_pos S hσ₂ hm h2 hlt2.ne'
    have hφ1 : φ p1 < 0 := by
      dsimp only [φ]; rw [sub_self, zero_sub]
      linarith [mul_pos hs_pos (sub_pos.mpr hpow1)]
    have hφ2 : φ p2 < 0 := by
      dsimp only [φ]; rw [hsupp.2.2.1, sub_self, zero_sub]
      linarith [mul_pos hs_pos (sub_pos.mpr hpow2)]
    have hφM_neg : φ M < 0 := by
      rw [show M = (1 - lam) • p1 + lam • p2 from rfl, hφ_aff]
      exact add_neg (mul_neg_of_pos_of_neg h1lam_pos hφ1) (mul_neg_of_pos_of_neg hlam_pos hφ2)
    have hφmb : 0 ≤ φ mb := by
      dsimp only [φ]
      rw [S.norm_sq_center_sub_rail, sub_self, mul_zero, sub_zero]
      linarith [hsupp.2.2.2 mb hkm_b]
    have hφmt : 0 ≤ φ mt := by
      dsimp only [φ]
      rw [S.norm_sq_center_sub_rail, sub_self, mul_zero, sub_zero]
      linarith [hsupp.2.2.2 mt hkm_t]
    have hφM_nn : 0 ≤ φ M := by
      rw [hM_gate, hφ_aff]
      exact add_nonneg (mul_nonneg h1mu_pos.le hφmb) (mul_nonneg hmu_pos.le hφmt)
    exact (not_lt_of_ge hφM_nn hφM_neg).elim

/-! ## 2. 第一段端点与 `p.H` 门对的紧有理包围盒（零新 `Iv`） -/

private lemma sin_lb_pos {u : ℝ} (hu : 0 ≤ u) : u - u ^ 3 / 6 ≤ Real.sin u := by
  let f : ℝ → ℝ := fun t => Real.sin t - (t - t ^ 3 / 6)
  have hf : ∀ t : ℝ, HasDerivAt f (Real.cos t - (1 - t ^ 2 / 2)) t := by
    intro t
    have hsub := (Real.hasDerivAt_sin t).sub
      ((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6))
    convert hsub using 1; ring
  have hcos_lb : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t := by
    intro t ht
    let cfun : ℝ → ℝ := fun z => Real.cos z - (1 - z ^ 2 / 2)
    have hcf : ∀ z : ℝ, HasDerivAt cfun (-Real.sin z + z) z := by
      intro z
      have hsub := (Real.hasDerivAt_cos z).sub
        ((hasDerivAt_const z (1 : ℝ)).sub ((hasDerivAt_pow 2 z).div_const 2))
      convert hsub using 1; ring
    have hcmono : MonotoneOn cfun (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun z _ => (hcf z).continuousAt.continuousWithinAt)
        (fun z _ => (hcf z).differentiableAt.differentiableWithinAt)
        (fun z hz => by rw [(hcf z).deriv]; linarith [Real.sin_le (interior_subset hz : 0 ≤ z)])
    have h0 := hcmono (by simp) ht ht
    simp only [cfun, Real.cos_zero] at h0; linarith
  have hfmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hf t).continuousAt.continuousWithinAt)
      (fun t _ => (hf t).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hf t).deriv]; linarith [hcos_lb t (interior_subset ht)])
  have h0 := hfmono (by simp) hu hu
  simp only [f, Real.sin_zero] at h0; linarith

/-- 第一段与短轨共用端点坐标盒：`T, bot, rail 1 H, rail (-1) H, cos H, sin H`。 -/
structure EndpointBoxes (p : Plan) : Prop where
  T0 : T0Box.mem (p.s.rail 1 p.G 0)
  T1 : T1Box.mem (p.s.rail 1 p.G 1)
  B0 : B0Box.mem (p.s.rail (-1) p.G 0)
  B1 : B1Box.mem (p.s.rail (-1) p.G 1)
  ptH0 : ptH0Box.mem (p.s.rail 1 p.H 0)
  ptH1 : ptH1Box.mem (p.s.rail 1 p.H 1)
  pbH0 : pbH0Box.mem (p.s.rail (-1) p.H 0)
  pbH1 : pbH1Box.mem (p.s.rail (-1) p.H 1)
  cosH : cosHBox.mem (Real.cos p.H)
  sinH : sinHBox.mem (Real.sin p.H)

private lemma switchArcPt_coords' (O : P) (R θ : ℝ) :
    switchArcPt O R θ 0 = O 0 + R * Real.cos θ ∧
    switchArcPt O R θ 1 = O 1 + R * Real.sin θ := by
  unfold switchArcPt
  exact ⟨by simp [unitVec_zero], by simp [unitVec_one]⟩

lemma endpointBoxes (p : Plan) : EndpointBoxes p := by
  have hd := realized p
  have hk : kBox.mem (DT.Path19.scale p.s p.G p.B) := (scale_box_from_ideal_and_r p.ideal hd.rg hd.rh).2
  have hg := geom_bounds_from_ideal_and_rO_k p.ideal hd.rg hd.rh hd.gx hd.gy hd.hx hd.hy hk
  have tr := ideal_trig_and_x_boxes p.ideal
  have b := (layout p).numbers
  have hlow_arc := arc_angle_and_trig_boxes p
  have hB_eq : switchArcPt p.O p.R p.low = p.s.rail (-1) p.G := by
    have := p.low_eq
    simpa [Plan.face, DT.Lean15G.switchCircleChart_atAngle, Plan.bot] using this
  have hB0 : B0Box.mem (p.s.rail (-1) p.G 0) := by
    rw [← hB_eq, (switchArcPt_coords' p.O p.R p.low).1]
    exact QBox.mem_mono
      (QBox.mem_add b.ox (QBox.mem_mulNN b.rr hlow_arc.2.2.2.2.2.1
        (by norm_num [QBox.mulNN, rStarBox, cosLowBox])
        (by norm_num [QBox.mulNN, rStarBox, cosLowBox])))
      (by norm_num [QBox.add, QBox.mulNN, OStar0Box, rStarBox, cosLowBox, B0Box])
      (by norm_num [QBox.add, QBox.mulNN, OStar0Box, rStarBox, cosLowBox, B0Box])
  have hB1 : B1Box.mem (p.s.rail (-1) p.G 1) := by
    rw [← hB_eq, (switchArcPt_coords' p.O p.R p.low).2]
    have hm : QBox.mem (sinLowBox.mulNPNN rStarBox) (p.R * Real.sin p.low) := by
      rw [mul_comm]
      exact QBox.mem_mulNPNN hlow_arc.2.2.2.2.2.2.1 b.rr
        (by norm_num [sinLowBox, rStarBox]) (by norm_num [sinLowBox, rStarBox])
    exact QBox.mem_mono (QBox.mem_add b.oy hm)
      (by norm_num [QBox.add, QBox.mulNPNN, OStar1Box, sinLowBox, rStarBox, B1Box])
      (by norm_num [QBox.add, QBox.mulNPNN, OStar1Box, sinLowBox, rStarBox, B1Box])
  exact ⟨hg.1, hg.2.1, hB0, hB1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2.1,
    tr.2.2.1, tr.2.2.2.1⟩

/-- `centralC p.X` 的粗坐标界（由 `p.pars.hX_bounds` 与 `p.pars.hcosX` 直接推出）。 -/
private lemma centralC_bounds (p : Plan) :
    0.99 < centralC p.X 0 ∧ centralC p.X 0 < 1.00 ∧
    0.09 < centralC p.X 1 ∧ centralC p.X 1 < 0.10 := by
  have hp := p.pars
  have hXlo : (0.739 : ℝ) < p.X := by linarith [hp.hX_bounds.1]
  have hXhi : p.X < 0.740 := by linarith [hp.hX_bounds.2]
  have hsin_lo : (0.671 : ℝ) < Real.sin p.X := by
    have h1 := sin_lb_pos (by linarith : (0 : ℝ) ≤ p.X)
    have hX2 : p.X ^ 2 < (0.740 : ℝ) ^ 2 := by nlinarith
    have hX3 : p.X ^ 3 < 0.740 * (0.740 : ℝ) ^ 2 := by nlinarith
    linarith
  have hsin_hi : Real.sin p.X < 0.675 := by
    have h1 : Real.sin p.X = Real.sqrt (1 - Real.cos p.X ^ 2) := by
      have hpos : 0 < Real.sin p.X := by linarith
      rw [← Real.sqrt_sq hpos.le]; congr 1; linarith [Real.sin_sq_add_cos_sq p.X]
    rw [h1, hp.hcosX]
    have hsq : 1 - p.X ^ 2 < (0.675 : ℝ) ^ 2 := by nlinarith [hXlo, hXhi]
    nlinarith [Real.sqrt_nonneg (1 - p.X ^ 2), Real.sq_sqrt (by nlinarith : (0 : ℝ) ≤ 1 - p.X ^ 2)]
  have hc0 : centralC p.X 0 = 2 * p.X * Real.sin p.X := by
    simp [centralC, unitVec_zero, Real.cos_pi_div_two_sub, Real.sin_two_mul, hp.hcosX]; ring
  have hc1 : centralC p.X 1 = 2 * p.X ^ 2 - 1 := by
    simp [centralC, unitVec_one, Real.sin_pi_div_two_sub, Real.cos_two_mul, hp.hcosX]
  rw [hc0, hc1]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-! ## 3. 第一段主轨双端点封锁与全区间双向 `Tiles` -/

/-- 主轨双端点对 1：`(-p.X, p.G)`（即 `centralC p.X` 与 `p.bot`）在 `p.built.K` 上无支撑。 -/
theorem no_support_primary_diag_CX_bot (p : Plan) {s : ℝ} {v : P}
    (hsupp : Support p.built.K (p.s.rail 1 (-p.X)) (p.s.rail (-1) p.G) s v) : False := by
  have hp := p.pars
  have hH_icc : p.H ∈ Icc (-0.40 : ℝ) (-0.39) := hp.hH_icc
  have hlt1 : -p.X < p.H := by linarith [hp.hX_bounds.1, hH_icc.1]
  have hlt2 : p.H < p.G := by linarith [hH_icc.2, hp.hG_icc.1]
  have h1 : -p.X ∈ Icc p.s.lo p.s.hi := ⟨hp.hlo.le, hp.hXG.trans hp.hhi.le⟩
  have hm : p.H ∈ Icc p.s.lo p.s.hi := hp.hH_mem
  have h2 : p.G ∈ Icc p.s.lo p.s.hi := hp.hG_mem
  have eb := endpointBoxes p
  have hc := centralC_bounds p
  have hp1_eq : p.s.rail 1 (-p.X) = centralC p.X := p.ideal.top
  have hB0 : (0.830 : ℝ) < p.s.rail (-1) p.G 0 ∧ p.s.rail (-1) p.G 0 < 0.831 := by
    have h := eb.B0; norm_num [QBox.mem, B0Box] at h; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hB1 : (-0.818 : ℝ) < p.s.rail (-1) p.G 1 ∧ p.s.rail (-1) p.G 1 < -0.817 := by
    have h := eb.B1; norm_num [QBox.mem, B1Box] at h; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hptH0 : (1.040 : ℝ) < p.s.rail 1 p.H 0 ∧ p.s.rail 1 p.H 0 < 1.041 := by
    have h := eb.ptH0; norm_num [QBox.mem, ptH0Box] at h; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hptH1 : (-0.057 : ℝ) < p.s.rail 1 p.H 1 ∧ p.s.rail 1 p.H 1 < -0.056 := by
    have h := eb.ptH1; norm_num [QBox.mem, ptH1Box] at h; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hpbH0 : (0.676 : ℝ) < p.s.rail (-1) p.H 0 ∧ p.s.rail (-1) p.H 0 < 0.677 := by
    have h := eb.pbH0; norm_num [QBox.mem, pbH0Box] at h; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hpbH1 : (-0.920 : ℝ) < p.s.rail (-1) p.H 1 ∧ p.s.rail (-1) p.H 1 < -0.919 := by
    have h := eb.pbH1; norm_num [QBox.mem, pbH1Box] at h; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hcos : (0.921 : ℝ) < Real.cos p.H ∧ Real.cos p.H < 0.922 := by
    have h := eb.cosH; norm_num [QBox.mem, cosHBox] at h; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hsin : (-0.389 : ℝ) < Real.sin p.H ∧ Real.sin p.H < -0.388 := by
    have h := eb.sinH; norm_num [QBox.mem, sinHBox] at h; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  refine no_support_of_gate_cross p.s (by norm_num) (by norm_num) h1 hm h2 hlt1 hlt2
    (lower_rail_mem_K p ⟨hlt1.le, hlt2.le⟩) (upper_rail_mem_K p ⟨hlt1.le, hlt2.le⟩) ?_ ?_ hsupp
  · rw [hp1_eq, dot2, dot2, dot2, dot2]
    simp only [PiLp.sub_apply, rot90_zero, rot90_one, eVec_zero, eVec_one]
    have hu1 : (centralC p.X 0 - p.s.rail (-1) p.H 0) * Real.cos p.H +
        (centralC p.X 1 - p.s.rail (-1) p.H 1) * Real.sin p.H < -0.09 := by nlinarith
    have hu2 : (0.10 : ℝ) < (p.s.rail (-1) p.G 0 - p.s.rail (-1) p.H 0) * Real.cos p.H +
        (p.s.rail (-1) p.G 1 - p.s.rail (-1) p.H 1) * Real.sin p.H := by nlinarith
    have hv1 : (1.05 : ℝ) < (centralC p.X 0 - p.s.rail (-1) p.H 0) * -Real.sin p.H +
        (centralC p.X 1 - p.s.rail (-1) p.H 1) * Real.cos p.H := by nlinarith
    have hv2 : (0.15 : ℝ) < (p.s.rail (-1) p.G 0 - p.s.rail (-1) p.H 0) * -Real.sin p.H +
        (p.s.rail (-1) p.G 1 - p.s.rail (-1) p.H 1) * Real.cos p.H := by nlinarith
    nlinarith only [hu1, hu2, hv1, hv2]
  · rw [hp1_eq, dot2, dot2, dot2, dot2]
    simp only [PiLp.sub_apply, rot90_zero, rot90_one, eVec_zero, eVec_one]
    have hu1_hi : (centralC p.X 0 - p.s.rail (-1) p.H 0) * Real.cos p.H +
        (centralC p.X 1 - p.s.rail (-1) p.H 1) * Real.sin p.H < -0.09 := by nlinarith
    have hu2_lo : (0.10 : ℝ) < (p.s.rail (-1) p.G 0 - p.s.rail (-1) p.H 0) * Real.cos p.H +
        (p.s.rail (-1) p.G 1 - p.s.rail (-1) p.H 1) * Real.sin p.H := by nlinarith
    have hu2_hi : (p.s.rail (-1) p.G 0 - p.s.rail (-1) p.H 0) * Real.cos p.H +
        (p.s.rail (-1) p.G 1 - p.s.rail (-1) p.H 1) * Real.sin p.H < 0.11 := by nlinarith
    have hv1 : (centralC p.X 0 - p.s.rail 1 p.H 0) * -Real.sin p.H +
        (centralC p.X 1 - p.s.rail 1 p.H 1) * Real.cos p.H < 0.14 := by nlinarith
    have hv2 : (p.s.rail (-1) p.G 0 - p.s.rail 1 p.H 0) * -Real.sin p.H +
        (p.s.rail (-1) p.G 1 - p.s.rail 1 p.H 1) * Real.cos p.H < -0.77 := by nlinarith
    nlinarith only [hu1_hi, hu2_lo, hu2_hi, hv1, hv2]

/-- 主轨双端点对 2：`(p.G, -p.X)`（即 `p.T` 与 `centralZ`）在 `p.built.K` 上无支撑。 -/
theorem no_support_primary_diag_T_Z (p : Plan) {s : ℝ} {v : P}
    (hsupp : Support p.built.K (p.s.rail 1 p.G) (p.s.rail (-1) (-p.X)) s v) : False := by
  have hp := p.pars
  have hH_icc : p.H ∈ Icc (-0.40 : ℝ) (-0.39) := hp.hH_icc
  have hlt1 : -p.X < p.H := by linarith [hp.hX_bounds.1, hH_icc.1]
  have hlt2 : p.H < p.G := by linarith [hH_icc.2, hp.hG_icc.1]
  have h1 : -p.X ∈ Icc p.s.lo p.s.hi := ⟨hp.hlo.le, hp.hXG.trans hp.hhi.le⟩
  have hm : p.H ∈ Icc p.s.lo p.s.hi := hp.hH_mem
  have h2 : p.G ∈ Icc p.s.lo p.s.hi := hp.hG_mem
  have eb := endpointBoxes p
  have hp1_eq : p.s.rail (-1) (-p.X) = centralZ := p.ideal.bot
  have hZ0 : centralZ 0 = 0 := by simp [centralZ, vec2]
  have hZ1 : centralZ 1 = -1 := by simp [centralZ, vec2]
  have hT0 : (1.046 : ℝ) < p.s.rail 1 p.G 0 ∧ p.s.rail 1 p.G 0 < 1.047 := by
    have h := eb.T0; norm_num [QBox.mem, T0Box] at h; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hT1 : (-0.076 : ℝ) < p.s.rail 1 p.G 1 ∧ p.s.rail 1 p.G 1 < -0.075 := by
    have h := eb.T1; norm_num [QBox.mem, T1Box] at h; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hptH0 : (1.040 : ℝ) < p.s.rail 1 p.H 0 ∧ p.s.rail 1 p.H 0 < 1.041 := by
    have h := eb.ptH0; norm_num [QBox.mem, ptH0Box] at h; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hptH1 : (-0.057 : ℝ) < p.s.rail 1 p.H 1 ∧ p.s.rail 1 p.H 1 < -0.056 := by
    have h := eb.ptH1; norm_num [QBox.mem, ptH1Box] at h; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hpbH0 : (0.676 : ℝ) < p.s.rail (-1) p.H 0 ∧ p.s.rail (-1) p.H 0 < 0.677 := by
    have h := eb.pbH0; norm_num [QBox.mem, pbH0Box] at h; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hpbH1 : (-0.920 : ℝ) < p.s.rail (-1) p.H 1 ∧ p.s.rail (-1) p.H 1 < -0.919 := by
    have h := eb.pbH1; norm_num [QBox.mem, pbH1Box] at h; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hcos : (0.921 : ℝ) < Real.cos p.H ∧ Real.cos p.H < 0.922 := by
    have h := eb.cosH; norm_num [QBox.mem, cosHBox] at h; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hsin : (-0.389 : ℝ) < Real.sin p.H ∧ Real.sin p.H < -0.388 := by
    have h := eb.sinH; norm_num [QBox.mem, sinHBox] at h; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  refine no_support_of_gate_cross p.s (by norm_num) (by norm_num) h1 hm h2 hlt1 hlt2
    (lower_rail_mem_K p ⟨hlt1.le, hlt2.le⟩) (upper_rail_mem_K p ⟨hlt1.le, hlt2.le⟩) ?_ ?_
    (support_symm hsupp)
  · rw [hp1_eq, dot2, dot2, dot2, dot2]
    simp only [PiLp.sub_apply, rot90_zero, rot90_one, eVec_zero, eVec_one, hZ0, hZ1]
    have hu1 : (0 - p.s.rail (-1) p.H 0) * Real.cos p.H +
        (-1 - p.s.rail (-1) p.H 1) * Real.sin p.H < -0.58 := by nlinarith
    have hu2_lo : (0.01 : ℝ) < (p.s.rail 1 p.G 0 - p.s.rail (-1) p.H 0) * Real.cos p.H +
        (p.s.rail 1 p.G 1 - p.s.rail (-1) p.H 1) * Real.sin p.H := by nlinarith
    have hu2_hi : (p.s.rail 1 p.G 0 - p.s.rail (-1) p.H 0) * Real.cos p.H +
        (p.s.rail 1 p.G 1 - p.s.rail (-1) p.H 1) * Real.sin p.H < 0.025 := by nlinarith
    have hv1 : (-0.35 : ℝ) < (0 - p.s.rail (-1) p.H 0) * -Real.sin p.H +
        (-1 - p.s.rail (-1) p.H 1) * Real.cos p.H := by nlinarith
    have hv2 : (0.90 : ℝ) < (p.s.rail 1 p.G 0 - p.s.rail (-1) p.H 0) * -Real.sin p.H +
        (p.s.rail 1 p.G 1 - p.s.rail (-1) p.H 1) * Real.cos p.H := by nlinarith
    nlinarith only [hu1, hu2_lo, hu2_hi, hv1, hv2]
  · rw [hp1_eq, dot2, dot2, dot2, dot2]
    simp only [PiLp.sub_apply, rot90_zero, rot90_one, eVec_zero, eVec_one, hZ0, hZ1]
    have hu1 : (0 - p.s.rail (-1) p.H 0) * Real.cos p.H +
        (-1 - p.s.rail (-1) p.H 1) * Real.sin p.H < -0.58 := by nlinarith
    have hu2 : (0.01 : ℝ) < (p.s.rail 1 p.G 0 - p.s.rail (-1) p.H 0) * Real.cos p.H +
        (p.s.rail 1 p.G 1 - p.s.rail (-1) p.H 1) * Real.sin p.H := by nlinarith
    have hv1 : (0 - p.s.rail 1 p.H 0) * -Real.sin p.H +
        (-1 - p.s.rail 1 p.H 1) * Real.cos p.H < -1.25 := by nlinarith
    have hv2 : (p.s.rail 1 p.G 0 - p.s.rail 1 p.H 0) * -Real.sin p.H +
        (p.s.rail 1 p.G 1 - p.s.rail 1 p.H 1) * Real.cos p.H < -0.01 := by nlinarith
    nlinarith only [hu1, hu2, hv1, hv2]

/-- 主轨 `Icc (-p.X) p.G` 异轨全闭合：`p.upper (-p.X)` 对 `p.lower (-p.X)`（`W = p.built.K`）。 -/
theorem tiles_primary_upper_lower_K (p : Plan) :
    Tiles p.built p.built.K (p.upper (-p.X)) (p.lower (-p.X)) := by
  rintro _ ⟨gp, hgp, rfl⟩ _ ⟨gq, hgq, rfl⟩
  rcases first_diff_rail_dichotomy p hgp hgq with h | h | h
  · exact h.1
  · rcases h with ⟨rfl, rfl⟩
    exact agrees_of_no_support p p.built.K fun s v hs => no_support_primary_diag_CX_bot p hs
  · rcases h with ⟨rfl, rfl⟩
    exact agrees_of_no_support p p.built.K fun s v hs => no_support_primary_diag_T_Z p hs

/-- 主轨 `Icc (-p.X) p.G` 异轨全闭合反向：`p.lower (-p.X)` 对 `p.upper (-p.X)`（`W = p.built.K`）。 -/
theorem tiles_primary_lower_upper_K (p : Plan) :
    Tiles p.built p.built.K (p.lower (-p.X)) (p.upper (-p.X)) := by
  rintro _ ⟨gq, hgq, rfl⟩ _ ⟨gp, hgp, rfl⟩
  rcases first_diff_rail_dichotomy p hgp hgq with h | h | h
  · exact h.2
  · rcases h with ⟨rfl, rfl⟩
    exact agrees_of_no_support p p.built.K fun s v hs =>
      no_support_primary_diag_CX_bot p (support_symm hs)
  · rcases h with ⟨rfl, rfl⟩
    exact agrees_of_no_support p p.built.K fun s v hs =>
      no_support_primary_diag_T_Z p (support_symm hs)

/-- 主下轨自匹配 `Tiles p.built p.built.K (p.lower (-p.X)) (p.lower (-p.X))`（复用 `Lean23H`）。 -/
theorem tiles_primary_lower_self_K (p : Plan) :
    Tiles p.built p.built.K (p.lower (-p.X)) (p.lower (-p.X)) :=
  tiles_lower_primary_K p

/-! ## 4. 短轨门 `g_m = -0.35`（第 `13` 号窗口）单窗精确包围与双端点封锁 -/

private def gmZ : ℤ := -35 * 10 ^ 18
private def gmR : ℝ := (-35 : ℝ) / 100

private lemma gm_mem_short (p : Plan) : gmR ∈ Ioo p.H p.G := by
  have hH : p.H ∈ Icc (-0.40 : ℝ) (-0.39) := p.pars.hH_icc
  have hG : p.G ∈ Icc (-0.284 : ℝ) (-0.283) := p.pars.hG_icc
  exact ⟨by unfold gmR; linarith [hH.2], by unfold gmR; linarith [hG.1]⟩

private lemma gm_mem_times (p : Plan) : gmR ∈ times p.X :=
  short_sub_times p (Ioo_subset_Icc_self (gm_mem_short p))

private lemma gm_window13 : DT.Radial21.Window 13 gmR := by
  rw [DT.Radial21.Window, ctr_eq (i := 13) (by decide), w_eq, abs_le]
  unfold gmR; norm_num

private lemma gm_iv_mem : (Iv.ofIntScaled gmZ).mem gmR := by
  have h := Iv.mem_ofIntScaled gmZ
  have heq : (gmZ : ℝ) / SR = gmR := by unfold gmZ gmR SR S; norm_num
  rwa [heq] at h

/-- 单窗 `Bool` 检查器：核验 `g_m = -0.35` 处两轨点及 `cos/sin` 的 1e-5 级整数包围。 -/
private def checkShortGate : Bool :=
  let zI : Iv := Iv.ofIntScaled gmZ
  let f := frame 13 zI
  let co := Iv.cosMac zI
  let si := Iv.sinMacNeg zI
  let p1x := f.a.sub (f.r.mul si)
  let p1y := f.b.add (f.r.mul co)
  let pm1x := f.a.add (f.r.mul si)
  let pm1y := f.b.sub (f.r.mul co)
  let sc5 (q : ℤ) : ℤ := q * 10 ^ 15 -- 十万分位 `q / 10^5`
  decide (sc5 104372 ≤ p1x.lo) && decide (p1x.hi ≤ sc5 104375) &&
  decide (sc5 (-6564) ≤ p1y.lo) && decide (p1y.hi ≤ sc5 (-6561)) &&
  decide (sc5 74680 ≤ pm1x.lo) && decide (pm1x.hi ≤ sc5 74683) &&
  decide (sc5 (-87905) ≤ pm1y.lo) && decide (pm1y.hi ≤ sc5 (-87902)) &&
  decide (sc5 93936 ≤ co.lo) && decide (co.hi ≤ sc5 93939) &&
  decide (sc5 (-34291) ≤ si.lo) && decide (si.hi ≤ sc5 (-34288))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem checkShortGate_ok : checkShortGate = true := by rfl

private lemma short_gate_bounds (p : Plan) :
    (1.04372 : ℝ) ≤ p.s.rail 1 gmR 0 ∧ p.s.rail 1 gmR 0 ≤ 1.04375 ∧
    (-0.06564 : ℝ) ≤ p.s.rail 1 gmR 1 ∧ p.s.rail 1 gmR 1 ≤ -0.06561 ∧
    (0.74680 : ℝ) ≤ p.s.rail (-1) gmR 0 ∧ p.s.rail (-1) gmR 0 ≤ 0.74683 ∧
    (-0.87905 : ℝ) ≤ p.s.rail (-1) gmR 1 ∧ p.s.rail (-1) gmR 1 ≤ -0.87902 ∧
    (0.93936 : ℝ) ≤ Real.cos gmR ∧ Real.cos gmR ≤ 0.93939 ∧
    (-0.34291 : ℝ) ≤ Real.sin gmR ∧ Real.sin gmR ≤ -0.34288 := by
  have hz : gmR ∈ times p.X := gm_mem_times p
  have hvalid : gmR ∈ Icc p.s.lo p.s.hi := Ioo_subset_Icc_self (valid hz)
  have hfr : (frame 13 (Iv.ofIntScaled gmZ)).Holds p gmR :=
    frame_ok (by decide) hz gm_window13 gm_iv_mem
  have hco := Iv.mem_cosMac gm_iv_mem
  have hsi := Iv.mem_sinMacNeg (by unfold gmR; norm_num : gmR ≤ 0) gm_iv_mem
  have hp1x_eq : p.s.rail 1 gmR 0 = Mx p gmR - rho p gmR * Real.sin gmR := by
    unfold Mx rho StripData.rail StripData.normal StripData.normalAngle
    simp [eVec, cos_add, p.s.sin_angle hvalid, p.s.cos_angle hvalid]; ring
  have hp1y_eq : p.s.rail 1 gmR 1 = My p gmR + rho p gmR * Real.cos gmR := by
    unfold My rho StripData.rail StripData.normal StripData.normalAngle
    simp [eVec, sin_add, p.s.sin_angle hvalid, p.s.cos_angle hvalid]; ring
  have hpm1x_eq : p.s.rail (-1) gmR 0 = Mx p gmR + rho p gmR * Real.sin gmR := by
    unfold Mx rho StripData.rail StripData.normal StripData.normalAngle
    simp [eVec, cos_add, p.s.sin_angle hvalid, p.s.cos_angle hvalid]; ring
  have hpm1y_eq : p.s.rail (-1) gmR 1 = My p gmR - rho p gmR * Real.cos gmR := by
    unfold My rho StripData.rail StripData.normal StripData.normalAngle
    simp [eVec, sin_add, p.s.sin_angle hvalid, p.s.cos_angle hvalid]; ring
  have hp1x_m := hp1x_eq ▸ Iv.mem_sub hfr.2.2.1 (Iv.mem_mul hfr.1 hsi)
  have hp1y_m := hp1y_eq ▸ Iv.mem_add hfr.2.2.2 (Iv.mem_mul hfr.1 hco)
  have hpm1x_m := hpm1x_eq ▸ Iv.mem_add hfr.2.2.1 (Iv.mem_mul hfr.1 hsi)
  have hpm1y_m := hpm1y_eq ▸ Iv.mem_sub hfr.2.2.2 (Iv.mem_mul hfr.1 hco)
  have hchk := checkShortGate_ok
  simp only [checkShortGate, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
  have lo_of {I : Iv} {x : ℝ} {q : ℤ} (hm : I.mem x) (hq : q * 10 ^ 15 ≤ I.lo) :
      (q : ℝ) / 10 ^ 5 ≤ x := by
    have hdiv := div_le_div_of_nonneg_right
      (by exact_mod_cast hq : ((q * 10 ^ 15 : ℤ) : ℝ) ≤ (I.lo : ℝ)) SR_pos.le
    have heq : ((q * 10 ^ 15 : ℤ) : ℝ) / SR = (q : ℝ) / 10 ^ 5 := by
      unfold SR S; push_cast; ring
    rw [heq] at hdiv
    exact hdiv.trans hm.1
  have hi_of {I : Iv} {x : ℝ} {q : ℤ} (hm : I.mem x) (hq : I.hi ≤ q * 10 ^ 15) :
      x ≤ (q : ℝ) / 10 ^ 5 := by
    have hdiv := div_le_div_of_nonneg_right
      (by exact_mod_cast hq : (I.hi : ℝ) ≤ ((q * 10 ^ 15 : ℤ) : ℝ)) SR_pos.le
    have heq : ((q * 10 ^ 15 : ℤ) : ℝ) / SR = (q : ℝ) / 10 ^ 5 := by
      unfold SR S; push_cast; ring
    rw [heq] at hdiv
    exact hm.2.trans hdiv
  refine ⟨by linarith [lo_of hp1x_m h1], by linarith [hi_of hp1x_m h2],
    by linarith [lo_of hp1y_m h3], by linarith [hi_of hp1y_m h4],
    by linarith [lo_of hpm1x_m h5], by linarith [hi_of hpm1x_m h6],
    by linarith [lo_of hpm1y_m h7], by linarith [hi_of hpm1y_m h8],
    by linarith [lo_of hco h9], by linarith [hi_of hco h10],
    by linarith [lo_of hsi h11], by linarith [hi_of hsi h12]⟩

/-- 短轨双端点对 1：`(p.H, p.G)`（`rail 1 H` 与 `rail (-1) G`）对包含 `g_m = -0.35` 门对的任意 `W` 无支撑。 -/
theorem no_support_short_diag_ptH_bot (p : Plan) {W : Set P} {s : ℝ} {v : P}
    (hmb : p.s.rail (-1) gmR ∈ W) (hmt : p.s.rail 1 gmR ∈ W)
    (hsupp : Support W (p.s.rail 1 p.H) (p.s.rail (-1) p.G) s v) : False := by
  have hp := p.pars
  have hgm := gm_mem_short p
  have hm : gmR ∈ Icc p.s.lo p.s.hi := short_sub_strip p (Ioo_subset_Icc_self hgm)
  have eb := endpointBoxes p
  have gb := short_gate_bounds p
  have hptH0 : (1.04091 : ℝ) ≤ p.s.rail 1 p.H 0 ∧ p.s.rail 1 p.H 0 ≤ 1.04092 := by
    have h := eb.ptH0; norm_num [QBox.mem, ptH0Box] at h; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hptH1 : (-0.05628 : ℝ) ≤ p.s.rail 1 p.H 1 ∧ p.s.rail 1 p.H 1 ≤ -0.05627 := by
    have h := eb.ptH1; norm_num [QBox.mem, ptH1Box] at h; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hB0 : (0.83043 : ℝ) ≤ p.s.rail (-1) p.G 0 ∧ p.s.rail (-1) p.G 0 ≤ 0.83044 := by
    have h := eb.B0; norm_num [QBox.mem, B0Box] at h; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hB1 : (-0.81784 : ℝ) ≤ p.s.rail (-1) p.G 1 ∧ p.s.rail (-1) p.G 1 ≤ -0.81783 := by
    have h := eb.B1; norm_num [QBox.mem, B1Box] at h; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  refine no_support_of_gate_cross p.s (by norm_num) (by norm_num) hp.hH_mem hm hp.hG_mem
    hgm.1 hgm.2 hmb hmt ?_ ?_ hsupp
  · rw [dot2, dot2, dot2, dot2]
    simp only [PiLp.sub_apply, rot90_zero, rot90_one, eVec_zero, eVec_one]
    have hu1 : (p.s.rail 1 p.H 0 - p.s.rail (-1) gmR 0) * Real.cos gmR +
        (p.s.rail 1 p.H 1 - p.s.rail (-1) gmR 1) * Real.sin gmR < -0.005 := by nlinarith
    have hu2 : (0.057 : ℝ) < (p.s.rail (-1) p.G 0 - p.s.rail (-1) gmR 0) * Real.cos gmR +
        (p.s.rail (-1) p.G 1 - p.s.rail (-1) gmR 1) * Real.sin gmR := by nlinarith
    have hv1 : (0.87 : ℝ) < (p.s.rail 1 p.H 0 - p.s.rail (-1) gmR 0) * -Real.sin gmR +
        (p.s.rail 1 p.H 1 - p.s.rail (-1) gmR 1) * Real.cos gmR := by nlinarith
    have hv2 : (0.08 : ℝ) < (p.s.rail (-1) p.G 0 - p.s.rail (-1) gmR 0) * -Real.sin gmR +
        (p.s.rail (-1) p.G 1 - p.s.rail (-1) gmR 1) * Real.cos gmR := by nlinarith
    change _ < _ at hu1; change _ < _ at hv1
    dsimp only [Plan.H] at hu1 hv1
    nlinarith only [hu1, hu2, hv1, hv2]
  · rw [dot2, dot2, dot2, dot2]
    simp only [PiLp.sub_apply, rot90_zero, rot90_one, eVec_zero, eVec_one]
    have hu1 : (p.s.rail 1 p.H 0 - p.s.rail (-1) gmR 0) * Real.cos gmR +
        (p.s.rail 1 p.H 1 - p.s.rail (-1) gmR 1) * Real.sin gmR < -0.005 := by nlinarith
    have hu2_lo : (0.057 : ℝ) < (p.s.rail (-1) p.G 0 - p.s.rail (-1) gmR 0) * Real.cos gmR +
        (p.s.rail (-1) p.G 1 - p.s.rail (-1) gmR 1) * Real.sin gmR := by nlinarith
    have hu2_hi : (p.s.rail (-1) p.G 0 - p.s.rail (-1) gmR 0) * Real.cos gmR +
        (p.s.rail (-1) p.G 1 - p.s.rail (-1) gmR 1) * Real.sin gmR < 0.058 := by nlinarith
    have hv1 : (p.s.rail 1 p.H 0 - p.s.rail 1 gmR 0) * -Real.sin gmR +
        (p.s.rail 1 p.H 1 - p.s.rail 1 gmR 1) * Real.cos gmR < 0.009 := by nlinarith
    have hv2 : (p.s.rail (-1) p.G 0 - p.s.rail 1 gmR 0) * -Real.sin gmR +
        (p.s.rail (-1) p.G 1 - p.s.rail 1 gmR 1) * Real.cos gmR < -0.77 := by nlinarith
    dsimp only [Plan.H] at hu1 hv1
    nlinarith only [hu1, hu2_lo, hu2_hi, hv1, hv2]

/-- 短轨双端点对 2：`(p.G, p.H)`（`rail 1 G` 与 `rail (-1) H`）对包含 `g_m = -0.35` 门对的任意 `W` 无支撑。 -/
theorem no_support_short_diag_T_pbH (p : Plan) {W : Set P} {s : ℝ} {v : P}
    (hmb : p.s.rail (-1) gmR ∈ W) (hmt : p.s.rail 1 gmR ∈ W)
    (hsupp : Support W (p.s.rail 1 p.G) (p.s.rail (-1) p.H) s v) : False := by
  have hp := p.pars
  have hgm := gm_mem_short p
  have hm : gmR ∈ Icc p.s.lo p.s.hi := short_sub_strip p (Ioo_subset_Icc_self hgm)
  have eb := endpointBoxes p
  have gb := short_gate_bounds p
  have hpbH0 : (0.67681 : ℝ) ≤ p.s.rail (-1) p.H 0 ∧ p.s.rail (-1) p.H 0 ≤ 0.67682 := by
    have h := eb.pbH0; norm_num [QBox.mem, pbH0Box] at h; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hpbH1 : (-0.91988 : ℝ) ≤ p.s.rail (-1) p.H 1 ∧ p.s.rail (-1) p.H 1 ≤ -0.91987 := by
    have h := eb.pbH1; norm_num [QBox.mem, pbH1Box] at h; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hT0 : (1.04694 : ℝ) ≤ p.s.rail 1 p.G 0 ∧ p.s.rail 1 p.G 0 ≤ 1.04695 := by
    have h := eb.T0; norm_num [QBox.mem, T0Box] at h; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hT1 : (-0.07585 : ℝ) ≤ p.s.rail 1 p.G 1 ∧ p.s.rail 1 p.G 1 ≤ -0.07584 := by
    have h := eb.T1; norm_num [QBox.mem, T1Box] at h; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  refine no_support_of_gate_cross p.s (by norm_num) (by norm_num) hp.hH_mem hm hp.hG_mem
    hgm.1 hgm.2 hmb hmt ?_ ?_ (support_symm hsupp)
  · rw [dot2, dot2, dot2, dot2]
    simp only [PiLp.sub_apply, rot90_zero, rot90_one, eVec_zero, eVec_one]
    have hu1 : (p.s.rail (-1) p.H 0 - p.s.rail (-1) gmR 0) * Real.cos gmR +
        (p.s.rail (-1) p.H 1 - p.s.rail (-1) gmR 1) * Real.sin gmR < -0.05 := by nlinarith
    have hu2_lo : (0.006 : ℝ) < (p.s.rail 1 p.G 0 - p.s.rail (-1) gmR 0) * Real.cos gmR +
        (p.s.rail 1 p.G 1 - p.s.rail (-1) gmR 1) * Real.sin gmR := by nlinarith
    have hu2_hi : (p.s.rail 1 p.G 0 - p.s.rail (-1) gmR 0) * Real.cos gmR +
        (p.s.rail 1 p.G 1 - p.s.rail (-1) gmR 1) * Real.sin gmR < 0.007 := by nlinarith
    have hv1 : (-0.065 : ℝ) < (p.s.rail (-1) p.H 0 - p.s.rail (-1) gmR 0) * -Real.sin gmR +
        (p.s.rail (-1) p.H 1 - p.s.rail (-1) gmR 1) * Real.cos gmR := by nlinarith
    have hv2 : (0.85 : ℝ) < (p.s.rail 1 p.G 0 - p.s.rail (-1) gmR 0) * -Real.sin gmR +
        (p.s.rail 1 p.G 1 - p.s.rail (-1) gmR 1) * Real.cos gmR := by nlinarith
    dsimp only [Plan.H] at hu1 hv1
    nlinarith only [hu1, hu2_lo, hu2_hi, hv1, hv2]
  · rw [dot2, dot2, dot2, dot2]
    simp only [PiLp.sub_apply, rot90_zero, rot90_one, eVec_zero, eVec_one]
    have hu1 : (p.s.rail (-1) p.H 0 - p.s.rail (-1) gmR 0) * Real.cos gmR +
        (p.s.rail (-1) p.H 1 - p.s.rail (-1) gmR 1) * Real.sin gmR < -0.05 := by nlinarith
    have hu2 : (0.006 : ℝ) < (p.s.rail 1 p.G 0 - p.s.rail (-1) gmR 0) * Real.cos gmR +
        (p.s.rail 1 p.G 1 - p.s.rail (-1) gmR 1) * Real.sin gmR := by nlinarith
    have hv1 : (p.s.rail (-1) p.H 0 - p.s.rail 1 gmR 0) * -Real.sin gmR +
        (p.s.rail (-1) p.H 1 - p.s.rail 1 gmR 1) * Real.cos gmR < -0.92 := by nlinarith
    have hv2 : (p.s.rail 1 p.G 0 - p.s.rail 1 gmR 0) * -Real.sin gmR +
        (p.s.rail 1 p.G 1 - p.s.rail 1 gmR 1) * Real.cos gmR < -0.007 := by nlinarith
    dsimp only [Plan.H] at hu1 hv1
    nlinarith only [hu1, hu2, hv1, hv2]

/-! ## 5. 短轨及其所有复制层（`j ≥ 1`，特别地 `j = 1`）完整 `Tiles` -/

/-- 短轨 `[p.H, p.G]` 对包含两短轨的任意 `W`：任意相异参数的异轨点对均无支撑。 -/
theorem no_support_short_diff_rail_all (p : Plan) {W : Set P} {gp gq s : ℝ} {v : P}
    (htop : ∀ g ∈ Icc p.H p.G, p.s.rail 1 g ∈ W)
    (hbot : ∀ g ∈ Icc p.H p.G, p.s.rail (-1) g ∈ W)
    (hp : gp ∈ Icc p.H p.G) (hq : gq ∈ Icc p.H p.G) (hne : gp ≠ gq)
    (hsupp : Support W (p.s.rail 1 gp) (p.s.rail (-1) gq) s v) : False := by
  have hgm := Ioo_subset_Icc_self (gm_mem_short p)
  by_cases hint : gp ∈ Ioo p.H p.G ∨ gq ∈ Ioo p.H p.G
  · exact short_stop_diff_rail p htop hbot (by norm_num) (by norm_num) (by norm_num)
      hp hq hne hint hsupp
  · push Not at hint
    rcases hp.1.eq_or_lt with hp_lo | hp_gt
    · rcases hq.2.eq_or_lt with hq_hi | hq_lt
      · rw [← hp_lo, hq_hi] at hsupp
        exact no_support_short_diag_ptH_bot p (hbot gmR hgm) (htop gmR hgm) hsupp
      · rcases hq.1.eq_or_lt with hq_lo | hq_gt
        · exact absurd (by linarith : gp = gq) hne
        · exact absurd ⟨hq_gt, hq_lt⟩ hint.2
    · rcases hp.2.eq_or_lt with hp_hi | hp_lt
      · rcases hq.1.eq_or_lt with hq_lo | hq_gt
        · rw [hp_hi, ← hq_lo] at hsupp
          exact no_support_short_diag_T_pbH p (hbot gmR hgm) (htop gmR hgm) hsupp
        · rcases hq.2.eq_or_lt with hq_hi | hq_lt
          · exact absurd (by linarith : gp = gq) hne
          · exact absurd ⟨hq_gt, hq_lt⟩ hint.2
      · exact absurd ⟨hp_gt, hp_lt⟩ hint.1

/-- 一般 `W`：短上轨对短下轨全闭合。 -/
theorem tiles_short_upper_lower_of_superset (p : Plan) {W : Set P}
    (htop : ∀ g ∈ Icc p.H p.G, p.s.rail 1 g ∈ W)
    (hbot : ∀ g ∈ Icc p.H p.G, p.s.rail (-1) g ∈ W) :
    Tiles p.built W (p.upper p.H) (p.lower p.H) := by
  rintro _ ⟨gp, hgp, rfl⟩ _ ⟨gq, hgq, rfl⟩
  by_cases heq : gp = gq
  · subst heq; exact (short_agrees_gate p W hgp).1
  · exact agrees_of_no_support p W fun s v hs =>
      no_support_short_diff_rail_all p htop hbot hgp hgq heq hs

/-- 一般 `W`：短下轨对短上轨全闭合。 -/
theorem tiles_short_lower_upper_of_superset (p : Plan) {W : Set P}
    (htop : ∀ g ∈ Icc p.H p.G, p.s.rail 1 g ∈ W)
    (hbot : ∀ g ∈ Icc p.H p.G, p.s.rail (-1) g ∈ W) :
    Tiles p.built W (p.lower p.H) (p.upper p.H) := by
  rintro _ ⟨gq, hgq, rfl⟩ _ ⟨gp, hgp, rfl⟩
  by_cases heq : gp = gq
  · subst heq; exact (short_agrees_gate p W hgp).2
  · exact agrees_of_no_support p W fun s v hs =>
      no_support_short_diff_rail_all p htop hbot hgp hgq heq (support_symm hs)

/-- `p.built.K` 上短上轨对短下轨全闭合（含双端点）。 -/
theorem tiles_short_upper_lower_K (p : Plan) :
    Tiles p.built p.built.K (p.upper p.H) (p.lower p.H) :=
  tiles_short_upper_lower_of_superset p
    (fun _ hg => upper_rail_mem_K p (short_sub_first p hg))
    (fun _ hg => lower_rail_mem_K p (short_sub_first p hg))

/-- `p.built.K` 上短下轨对短上轨全闭合（含双端点）。 -/
theorem tiles_short_lower_upper_K (p : Plan) :
    Tiles p.built p.built.K (p.lower p.H) (p.upper p.H) :=
  tiles_short_lower_upper_of_superset p
    (fun _ hg => upper_rail_mem_K p (short_sub_first p hg))
    (fun _ hg => lower_rail_mem_K p (short_sub_first p hg))

/-- 对任意 `j ≥ 1`，短轨两轨在第 `j` 层复制后在 `p.pool` 上满足同参数门等距、异参数无支撑。 -/
private lemma rep_short_pool_sub (p : Plan) (n : ℕ) :
    ∀ x ∈ ground (p.lower p.H ∪ p.upper p.H),
      ((realSim p.E p.k p.pars.hk_pos).pow (n + 1)).f x ∈ p.pool := by
  let sim := (realSim p.E p.k p.pars.hk_pos).pow (n + 1)
  have hsim_eq : ∀ z : P, sim.f z = simIter p.E p.k (n + 1) z :=
    realSim_pow_f p.E p.pars.hk_pos (n + 1)
  rintro _ ⟨⟨x, l⟩, hx, rfl⟩
  change sim.f x ∈ p.pool
  rw [hsim_eq]
  left
  refine mem_iUnion.mpr ⟨n, ?_⟩
  refine ⟨simIter p.E p.k 1 x, ?_, ?_⟩
  · refine ⟨(simIter p.E p.k 1 x, labelIter p.L p.k 1 l), ?_, rfl⟩
    left; right
    exact ⟨(x, l), hx.symm, rfl⟩
  · rw [simIter_add]; rfl

private lemma rep_gate_label_diff_eq_dist (p : Plan) (j : ℕ) {g : ℝ} (hg : g ∈ Icc p.H p.G) :
    |(p.rep j (p.s.rail (-1) g, p.v g)).2 - (p.rep j (p.s.rail 1 g, p.u g)).2| =
      dist (p.rep j (p.s.rail 1 g, p.u g)).1 (p.rep j (p.s.rail (-1) g, p.v g)).1 := by
  have hk0 : 0 < p.k ^ j := pow_pos p.pars.hk_pos j
  have hdist : dist (p.rep j (p.s.rail 1 g, p.u g)).1 (p.rep j (p.s.rail (-1) g, p.v g)).1 =
      p.k ^ j * dist (p.s.rail 1 g) (p.s.rail (-1) g) :=
    simIter_dist p.pars.hk_pos.le j _ _
  have hlab : |(p.rep j (p.s.rail (-1) g, p.v g)).2 - (p.rep j (p.s.rail 1 g, p.u g)).2| =
      p.k ^ j * |p.v g - p.u g| := by
    change |labelIter p.L p.k j (p.v g) - labelIter p.L p.k j (p.u g)| =
      p.k ^ j * |p.v g - p.u g|
    unfold labelIter
    have heq : p.L + p.k ^ j * (p.v g - p.L) - (p.L + p.k ^ j * (p.u g - p.L)) =
        p.k ^ j * (p.v g - p.u g) := by ring
    rw [heq, abs_mul, abs_of_pos hk0]
  rw [hlab, hdist, abs_sub_comm, gate_label_diff_eq_dist_short p hg]

/-- 对任意 `j ≥ 1`，`p.pool` 上 `p.rep j '' p.upper p.H` 对 `p.rep j '' p.lower p.H` 全闭合。 -/
theorem tiles_rep_short_upper_lower_pool (p : Plan) {j : ℕ} (hj : 1 ≤ j) :
    Tiles p.built p.pool (p.rep j '' p.upper p.H) (p.rep j '' p.lower p.H) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
  let sim := (realSim p.E p.k p.pars.hk_pos).pow (n + 1)
  have hsim_eq : ∀ z : P, sim.f z = simIter p.E p.k (n + 1) z :=
    realSim_pow_f p.E p.pars.hk_pos (n + 1)
  rintro _ ⟨⟨x1, l1⟩, ⟨g1, hg1, h1⟩, rfl⟩ _ ⟨⟨x2, l2⟩, ⟨g2, hg2, h2⟩, rfl⟩ s v hsupp hlt
  have hx1 : x1 = p.s.rail 1 g1 := congrArg Prod.fst h1.symm
  have hx2 : x2 = p.s.rail (-1) g2 := congrArg Prod.fst h2.symm
  have hl1 : l1 = p.u g1 := congrArg Prod.snd h1.symm
  have hl2 : l2 = p.v g2 := congrArg Prod.snd h2.symm
  subst hx1; subst hx2; subst hl1; subst hl2
  by_cases heq : g1 = g2
  · subst heq
    have hge := (rep_gate_label_diff_eq_dist p (n + 1) hg1).le
    exact (not_le_of_gt hlt hge).elim
  · have hsupp' : Support p.pool (sim.f (p.s.rail 1 g1)) (sim.f (p.s.rail (-1) g2)) s v := by
      rw [hsim_eq, hsim_eq]; exact hsupp
    obtain ⟨s0, v0, hpull⟩ := pull sim (rep_short_pool_sub p n) hsupp'
    have htop : ∀ g ∈ Icc p.H p.G, p.s.rail 1 g ∈ ground (p.lower p.H ∪ p.upper p.H) :=
      fun g hg => ⟨(p.s.rail 1 g, p.u g), Or.inr ⟨g, hg, rfl⟩, rfl⟩
    have hbot : ∀ g ∈ Icc p.H p.G, p.s.rail (-1) g ∈ ground (p.lower p.H ∪ p.upper p.H) :=
      fun g hg => ⟨(p.s.rail (-1) g, p.v g), Or.inl ⟨g, hg, rfl⟩, rfl⟩
    exact (no_support_short_diff_rail_all p htop hbot hg1 hg2 heq hpull).elim

/-- 对任意 `j ≥ 1`，`p.pool` 上 `p.rep j '' p.lower p.H` 对 `p.rep j '' p.upper p.H` 全闭合。 -/
theorem tiles_rep_short_lower_upper_pool (p : Plan) {j : ℕ} (hj : 1 ≤ j) :
    Tiles p.built p.pool (p.rep j '' p.lower p.H) (p.rep j '' p.upper p.H) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
  let sim := (realSim p.E p.k p.pars.hk_pos).pow (n + 1)
  have hsim_eq : ∀ z : P, sim.f z = simIter p.E p.k (n + 1) z :=
    realSim_pow_f p.E p.pars.hk_pos (n + 1)
  rintro _ ⟨⟨x2, l2⟩, ⟨g2, hg2, h2⟩, rfl⟩ _ ⟨⟨x1, l1⟩, ⟨g1, hg1, h1⟩, rfl⟩ s v hsupp hlt
  have hx1 : x1 = p.s.rail 1 g1 := congrArg Prod.fst h1.symm
  have hx2 : x2 = p.s.rail (-1) g2 := congrArg Prod.fst h2.symm
  have hl1 : l1 = p.u g1 := congrArg Prod.snd h1.symm
  have hl2 : l2 = p.v g2 := congrArg Prod.snd h2.symm
  subst hx1; subst hx2; subst hl1; subst hl2
  by_cases heq : g1 = g2
  · subst heq
    rw [dist_comm, abs_sub_comm] at hlt
    have hge := (rep_gate_label_diff_eq_dist p (n + 1) hg1).le
    exact (not_le_of_gt hlt hge).elim
  · have hsupp' : Support p.pool (sim.f (p.s.rail 1 g1)) (sim.f (p.s.rail (-1) g2)) s v := by
      rw [hsim_eq, hsim_eq]; exact support_symm hsupp
    obtain ⟨s0, v0, hpull⟩ := pull sim (rep_short_pool_sub p n) hsupp'
    have htop : ∀ g ∈ Icc p.H p.G, p.s.rail 1 g ∈ ground (p.lower p.H ∪ p.upper p.H) :=
      fun g hg => ⟨(p.s.rail 1 g, p.u g), Or.inr ⟨g, hg, rfl⟩, rfl⟩
    have hbot : ∀ g ∈ Icc p.H p.G, p.s.rail (-1) g ∈ ground (p.lower p.H ∪ p.upper p.H) :=
      fun g hg => ⟨(p.s.rail (-1) g, p.v g), Or.inl ⟨g, hg, rfl⟩, rfl⟩
    exact (no_support_short_diff_rail_all p htop hbot hg1 hg2 heq hpull).elim

private lemma tiles_pool_to_K (p : Plan) {A B : Part}
    (h : Tiles p.built p.pool A B) : Tiles p.built p.built.K A B := by
  have hsub : p.pool ⊆ p.built.K := rightPool_sub_K p.built
  rintro x hx y hy s v hsupp hlt
  exact h x hx y hy s v ⟨hsupp.1, hsupp.2.1, hsupp.2.2.1, fun w hw => hsupp.2.2.2 w (hsub hw)⟩ hlt

/-- 对任意 `j ≥ 1`，`p.built.K` 上 `p.rep j '' p.upper p.H` 对 `p.rep j '' p.lower p.H` 全闭合。 -/
theorem tiles_rep_short_upper_lower_K (p : Plan) {j : ℕ} (hj : 1 ≤ j) :
    Tiles p.built p.built.K (p.rep j '' p.upper p.H) (p.rep j '' p.lower p.H) :=
  tiles_pool_to_K p (tiles_rep_short_upper_lower_pool p hj)

/-- 对任意 `j ≥ 1`，`p.built.K` 上 `p.rep j '' p.lower p.H` 对 `p.rep j '' p.upper p.H` 全闭合。 -/
theorem tiles_rep_short_lower_upper_K (p : Plan) {j : ℕ} (hj : 1 ≤ j) :
    Tiles p.built p.built.K (p.rep j '' p.lower p.H) (p.rep j '' p.upper p.H) :=
  tiles_pool_to_K p (tiles_rep_short_lower_upper_pool p hj)

/-- 特化 `j = 1`：`p.pool` 上复制上下轨双向全闭合。 -/
theorem tiles_rep1_short_upper_lower_pool (p : Plan) :
    Tiles p.built p.pool (p.rep 1 '' p.upper p.H) (p.rep 1 '' p.lower p.H) :=
  tiles_rep_short_upper_lower_pool p le_rfl

theorem tiles_rep1_short_lower_upper_pool (p : Plan) :
    Tiles p.built p.pool (p.rep 1 '' p.lower p.H) (p.rep 1 '' p.upper p.H) :=
  tiles_rep_short_lower_upper_pool p le_rfl

/-- 特化 `j = 1`：`p.built.K` 上复制上下轨双向全闭合。 -/
theorem tiles_rep1_short_upper_lower_K (p : Plan) :
    Tiles p.built p.built.K (p.rep 1 '' p.upper p.H) (p.rep 1 '' p.lower p.H) :=
  tiles_rep_short_upper_lower_K p le_rfl

theorem tiles_rep1_short_lower_upper_K (p : Plan) :
    Tiles p.built p.built.K (p.rep 1 '' p.lower p.H) (p.rep 1 '' p.upper p.H) :=
  tiles_rep_short_lower_upper_K p le_rfl

/-- 特化 `j = 1`：复制下轨对自身（`W = p.pool` 与 `W = p.built.K`，复用 `Lean23H`）。 -/
theorem tiles_rep1_lower_short_pool (p : Plan) :
    Tiles p.built p.pool (p.rep 1 '' p.lower p.H) (p.rep 1 '' p.lower p.H) :=
  tiles_rep_lower_short_pool p le_rfl

theorem tiles_rep1_lower_short_K (p : Plan) :
    Tiles p.built p.built.K (p.rep 1 '' p.lower p.H) (p.rep 1 '' p.lower p.H) :=
  tiles_rep_lower_short_K p le_rfl

/-! ## 6. Lean24L 总汇总定理 -/

/-- 任务 L 全部目标定理汇总（`A = p.upper (-p.X)`, `B = p.lower (-p.X)` 及 `p.rep 1` 短轨）。 -/
theorem lean24L_summary (p : Plan) :
    Tiles p.built p.built.K (p.upper (-p.X)) (p.lower (-p.X)) ∧
    Tiles p.built p.built.K (p.lower (-p.X)) (p.upper (-p.X)) ∧
    Tiles p.built p.built.K (p.lower (-p.X)) (p.lower (-p.X)) ∧
    Tiles p.built p.pool (p.rep 1 '' p.upper p.H) (p.rep 1 '' p.lower p.H) ∧
    Tiles p.built p.pool (p.rep 1 '' p.lower p.H) (p.rep 1 '' p.upper p.H) ∧
    Tiles p.built p.built.K (p.rep 1 '' p.upper p.H) (p.rep 1 '' p.lower p.H) ∧
    Tiles p.built p.built.K (p.rep 1 '' p.lower p.H) (p.rep 1 '' p.upper p.H) ∧
    Tiles p.built p.pool (p.rep 1 '' p.lower p.H) (p.rep 1 '' p.lower p.H) ∧
    Tiles p.built p.built.K (p.rep 1 '' p.lower p.H) (p.rep 1 '' p.lower p.H) :=
  ⟨tiles_primary_upper_lower_K p,
   tiles_primary_lower_upper_K p,
   tiles_primary_lower_self_K p,
   tiles_rep1_short_upper_lower_pool p,
   tiles_rep1_short_lower_upper_pool p,
   tiles_rep1_short_upper_lower_K p,
   tiles_rep1_short_lower_upper_K p,
   tiles_rep1_lower_short_pool p,
   tiles_rep1_lower_short_K p⟩

/-! ## 7. 公理审计 -/

#print axioms no_support_of_gate_cross
#print axioms endpointBoxes
#print axioms no_support_primary_diag_CX_bot
#print axioms no_support_primary_diag_T_Z
#print axioms tiles_primary_upper_lower_K
#print axioms tiles_primary_lower_upper_K
#print axioms tiles_primary_lower_self_K
#print axioms no_support_short_diag_ptH_bot
#print axioms no_support_short_diag_T_pbH
#print axioms no_support_short_diff_rail_all
#print axioms tiles_short_upper_lower_of_superset
#print axioms tiles_short_lower_upper_of_superset
#print axioms tiles_short_upper_lower_K
#print axioms tiles_short_lower_upper_K
#print axioms tiles_rep_short_upper_lower_pool
#print axioms tiles_rep_short_lower_upper_pool
#print axioms tiles_rep_short_upper_lower_K
#print axioms tiles_rep_short_lower_upper_K
#print axioms tiles_rep1_short_upper_lower_pool
#print axioms tiles_rep1_short_lower_upper_pool
#print axioms tiles_rep1_short_upper_lower_K
#print axioms tiles_rep1_short_lower_upper_K
#print axioms tiles_rep1_lower_short_pool
#print axioms tiles_rep1_lower_short_K
#print axioms lean24L_summary

end
end DT.Lean24L
