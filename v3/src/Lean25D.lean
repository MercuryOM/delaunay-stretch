import Lean23I
import Lean23P

/-!
# Lean25D：`p.exitSite × p.upper (-p.X)` 全域闭合

独立命名空间：`DT.Lean25D`
工作目录：`scratch/Lean25D`

## 核心思路（零分段树、零残段、无额外假设）

1. **端点 `g = p.G`**：直接复用 `DT.Lean23P.exitSite_topSite_tiles p p.built.K`
   （精确等号 `dist p.T p.W = p.hw - p.u p.G`）。
2. **其余全部 `g ∈ Ico (-p.X) p.G`**：
   - 利用 `DT.Lean23I.plan_upper_angle_and_curvature_first p`，在整个 `Icc (-p.X) p.G` 上
     `p.s.normalAngle 1 τ ∈ Icc (249/1000) (360/1000)`；
   - 由 `p.s.hasDerivAt_rail` 对两坐标分量做柯西中值定理（`exists_ratio_deriv_eq_ratio_slope`），
     再结合普通中值定理（`exists_deriv_eq_slope`）证得 `p.T 0 - p.s.rail 1 g 0 > 0`，
     得到**单个** `θ ∈ Icc (249/1000) (360/1000)` 与 `lam > 0` 使：
     `p.s.rail 1 g 0 = p.T 0 - lam * Real.sin θ`
     `p.s.rail 1 g 1 = p.T 1 + lam * Real.cos θ`；
   - 以 `a = p.T ∈ p.built.K`、`b = (guard p.topSite 0.688 0.18 coeffT 0).1 ∈ p.built.K`（即 `rt[0]`）
     直接验证 `Four p.built.K p.W (p.s.rail 1 g)`：
     - `turn p.W q p.T = lam * c₁ > 0`
     - `turn p.W q b = t₂₀ - lam * c₂ < 0`
     - `inc p.W q p.T b = lam * (A + lam * B) < 0`（对**一切** `lam > 0` 成立，无需 `lam` 上界！）；
   - 由 `excludes_four` 排除支撑（含 `s = 0`），经 `DT.Lean23P.agrees_of_no_support` 得出全域 `Tiles`。
3. **三角函数常数界**：全部由 `DT.Anchored19.Iv.mem_cosMac` 与 `Iv.mem_sinMacPos` 结合
   `sin`/`cos` 在 `[0, π/2]` 上的单调性经内核 `decide` 证得，无 `native_decide`。
-/

open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21

namespace DT.Lean25D
noncomputable section

private lemma cos_688_bounds :
    (7725 / 10000 : ℝ) ≤ Real.cos 0.688 ∧ Real.cos 0.688 ≤ (7726 / 10000 : ℝ) := by
  have hx : (Iv.ofIntScaled 68800000000000000000).mem (0.688 : ℝ) := by
    norm_num [Iv.mem, Iv.ofIntScaled, SR, S]
  have hm := Iv.mem_cosMac hx
  have h1 : (77250000000000000000 : ℤ) ≤ (Iv.cosMac (Iv.ofIntScaled 68800000000000000000)).lo := by
    decide
  have h2 : (Iv.cosMac (Iv.ofIntScaled 68800000000000000000)).hi ≤ (77260000000000000000 : ℤ) := by
    decide
  have h1r : ((77250000000000000000 : ℤ) : ℝ) ≤
      ((Iv.cosMac (Iv.ofIntScaled 68800000000000000000)).lo : ℝ) := by exact_mod_cast h1
  have h2r : ((Iv.cosMac (Iv.ofIntScaled 68800000000000000000)).hi : ℝ) ≤
      ((77260000000000000000 : ℤ) : ℝ) := by exact_mod_cast h2
  exact ⟨(by norm_num [SR, S] : (7725 / 10000 : ℝ) ≤ ((77250000000000000000 : ℤ) : ℝ) / SR).trans
      ((div_le_div_of_nonneg_right h1r SR_pos.le).trans hm.1),
    hm.2.trans ((div_le_div_of_nonneg_right h2r SR_pos.le).trans
      (by norm_num [SR, S]))⟩

private lemma sin_688_bounds :
    (6349 / 10000 : ℝ) ≤ Real.sin 0.688 ∧ Real.sin 0.688 ≤ (6350 / 10000 : ℝ) := by
  have hx : (Iv.ofIntScaled 68800000000000000000).mem (0.688 : ℝ) := by
    norm_num [Iv.mem, Iv.ofIntScaled, SR, S]
  have hm := Iv.mem_sinMacPos (by norm_num) hx
  have h1 : (63490000000000000000 : ℤ) ≤ (Iv.sinMacPos (Iv.ofIntScaled 68800000000000000000)).lo := by
    decide
  have h2 : (Iv.sinMacPos (Iv.ofIntScaled 68800000000000000000)).hi ≤ (63500000000000000000 : ℤ) := by
    decide
  have h1r : ((63490000000000000000 : ℤ) : ℝ) ≤
      ((Iv.sinMacPos (Iv.ofIntScaled 68800000000000000000)).lo : ℝ) := by exact_mod_cast h1
  have h2r : ((Iv.sinMacPos (Iv.ofIntScaled 68800000000000000000)).hi : ℝ) ≤
      ((63500000000000000000 : ℤ) : ℝ) := by exact_mod_cast h2
  exact ⟨(by norm_num [SR, S] : (6349 / 10000 : ℝ) ≤ ((63490000000000000000 : ℤ) : ℝ) / SR).trans
      ((div_le_div_of_nonneg_right h1r SR_pos.le).trans hm.1),
    hm.2.trans ((div_le_div_of_nonneg_right h2r SR_pos.le).trans
      (by norm_num [SR, S]))⟩

private lemma sin_cos_angle_bounds {θ : ℝ}
    (hθ : θ ∈ Icc (249 / 1000 : ℝ) (360 / 1000 : ℝ)) :
    (246 / 1000 : ℝ) ≤ Real.sin θ ∧ Real.sin θ ≤ (353 / 1000 : ℝ) ∧
    (-970 / 1000 : ℝ) ≤ -Real.cos θ ∧ -Real.cos θ ≤ (-935 / 1000 : ℝ) := by
  have hpi2 : (360 / 1000 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  -- 端点 0.249 与 0.360 的 sin/cos 内核区间界，避免宽区间依赖膨胀
  have hx1 : (Iv.ofIntScaled 24900000000000000000).mem (249 / 1000 : ℝ) := by
    norm_num [Iv.mem, Iv.ofIntScaled, SR, S]
  have hx2 : (Iv.ofIntScaled 36000000000000000000).mem (360 / 1000 : ℝ) := by
    norm_num [Iv.mem, Iv.ofIntScaled, SR, S]
  have hs1m := Iv.mem_sinMacPos (by norm_num) hx1
  have hs2m := Iv.mem_sinMacPos (by norm_num) hx2
  have hc1m := Iv.mem_cosMac hx1
  have hc2m := Iv.mem_cosMac hx2
  have hs1z : (24600000000000000000 : ℤ) ≤
      (Iv.sinMacPos (Iv.ofIntScaled 24900000000000000000)).lo := by decide
  have hs2z : (Iv.sinMacPos (Iv.ofIntScaled 36000000000000000000)).hi ≤
      (35300000000000000000 : ℤ) := by decide
  have hc1z : (Iv.cosMac (Iv.ofIntScaled 24900000000000000000)).hi ≤
      (97000000000000000000 : ℤ) := by decide
  have hc2z : (93500000000000000000 : ℤ) ≤
      (Iv.cosMac (Iv.ofIntScaled 36000000000000000000)).lo := by decide
  have hs1_lo : (246 / 1000 : ℝ) ≤ Real.sin (249 / 1000) := by
    have hr : ((24600000000000000000 : ℤ) : ℝ) ≤
        ((Iv.sinMacPos (Iv.ofIntScaled 24900000000000000000)).lo : ℝ) := by exact_mod_cast hs1z
    exact (by norm_num [SR, S] : (246 / 1000 : ℝ) ≤ ((24600000000000000000 : ℤ) : ℝ) / SR).trans
      ((div_le_div_of_nonneg_right hr SR_pos.le).trans hs1m.1)
  have hs2_hi : Real.sin (360 / 1000) ≤ (353 / 1000 : ℝ) := by
    have hr : ((Iv.sinMacPos (Iv.ofIntScaled 36000000000000000000)).hi : ℝ) ≤
        ((35300000000000000000 : ℤ) : ℝ) := by exact_mod_cast hs2z
    exact hs2m.2.trans ((div_le_div_of_nonneg_right hr SR_pos.le).trans (by norm_num [SR, S]))
  have hc1_hi : Real.cos (249 / 1000) ≤ (970 / 1000 : ℝ) := by
    have hr : ((Iv.cosMac (Iv.ofIntScaled 24900000000000000000)).hi : ℝ) ≤
        ((97000000000000000000 : ℤ) : ℝ) := by exact_mod_cast hc1z
    exact hc1m.2.trans ((div_le_div_of_nonneg_right hr SR_pos.le).trans (by norm_num [SR, S]))
  have hc2_lo : (935 / 1000 : ℝ) ≤ Real.cos (360 / 1000) := by
    have hr : ((93500000000000000000 : ℤ) : ℝ) ≤
        ((Iv.cosMac (Iv.ofIntScaled 36000000000000000000)).lo : ℝ) := by exact_mod_cast hc2z
    exact (by norm_num [SR, S] : (935 / 1000 : ℝ) ≤ ((93500000000000000000 : ℤ) : ℝ) / SR).trans
      ((div_le_div_of_nonneg_right hr SR_pos.le).trans hc2m.1)
  have hsin_mono_l : Real.sin (249 / 1000) ≤ Real.sin θ :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (hθ.2.trans hpi2) hθ.1
  have hsin_mono_r : Real.sin θ ≤ Real.sin (360 / 1000) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθ.1]) hpi2 hθ.2
  have hcos_anti_l : Real.cos θ ≤ Real.cos (249 / 1000) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨by norm_num, by linarith [hpi2]⟩
      ⟨by linarith [hθ.1], by linarith [hθ.2, hpi2]⟩ hθ.1
  have hcos_anti_r : Real.cos (360 / 1000) ≤ Real.cos θ :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith [hθ.1], by linarith [hθ.2, hpi2]⟩
      ⟨by norm_num, by linarith [hpi2]⟩ hθ.2
  exact ⟨hs1_lo.trans hsin_mono_l, hsin_mono_r.trans hs2_hi,
    by linarith [hcos_anti_l, hc1_hi], by linarith [hcos_anti_r, hc2_lo]⟩

/-- `p.s.rail 1` 在 `g ∈ Ico (-p.X) p.G` 处相对终点 `p.T` 的精确切向位移表示：
    存在单一参数 `θ ∈ [249/1000, 360/1000]` 与 `lam > 0`，使得
    `p.s.rail 1 g 0 = p.T 0 - lam * sin θ` 且 `p.s.rail 1 g 1 = p.T 1 + lam * cos θ`。 -/
lemma rail1_sub_T_representation (p : Plan) {g : ℝ} (hg : g ∈ Ico (-p.X) p.G) :
    ∃ θ ∈ Icc (249 / 1000 : ℝ) (360 / 1000 : ℝ), ∃ lam : ℝ, 0 < lam ∧
      p.s.rail 1 g 0 = p.T 0 - lam * Real.sin θ ∧
      p.s.rail 1 g 1 = p.T 1 + lam * Real.cos θ := by
  have hθ_all := (DT.Lean23I.plan_upper_angle_and_curvature_first p).1
  have hsub : Icc g p.G ⊆ Icc p.s.lo p.s.hi := fun _ hτ =>
    ⟨p.pars.hlo.le.trans (hg.1.trans hτ.1), hτ.2.trans p.pars.hhi.le⟩
  have hsub_first : Icc g p.G ⊆ Icc (-p.X) p.G := fun _ hτ =>
    ⟨hg.1.trans hτ.1, hτ.2⟩
  have hσ : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hcoord : ∀ τ ∈ Icc g p.G,
      HasDerivAt (fun t => p.s.rail 1 t 0) (p.s.speed 1 τ * Real.sin (p.s.normalAngle 1 τ)) τ ∧
      HasDerivAt (fun t => p.s.rail 1 t 1) (p.s.speed 1 τ * (-Real.cos (p.s.normalAngle 1 τ))) τ := by
    intro τ hτ
    have hr := p.s.hasDerivAt_rail hσ (hsub hτ)
    constructor
    · have h0 : HasDerivAt (fun t => p.s.rail 1 t 0)
          ((p.s.speed 1 τ • p.s.tangent 1 τ) 0) τ :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt τ hr
      have hval : (p.s.speed 1 τ • p.s.tangent 1 τ) 0 =
          p.s.speed 1 τ * Real.sin (p.s.normalAngle 1 τ) := by
        simp [StripData.tangent, StripData.normalAngle, StripData.angle, railTangent, rot90, eVec,
          linVec2, e0, e1]
      rwa [hval] at h0
    · have h1 : HasDerivAt (fun t => p.s.rail 1 t 1)
          ((p.s.speed 1 τ • p.s.tangent 1 τ) 1) τ :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt τ hr
      have hval : (p.s.speed 1 τ • p.s.tangent 1 τ) 1 =
          p.s.speed 1 τ * (-Real.cos (p.s.normalAngle 1 τ)) := by
        simp [StripData.tangent, StripData.normalAngle, StripData.angle, railTangent, rot90, eVec,
          linVec2, e0, e1]
      rwa [hval] at h1
  have hT_eq : p.s.rail 1 p.G = p.T := by
    unfold Plan.T
    rw [p.s.rail_top_eq_stripTop]
  have hcont0 : ContinuousOn (fun t => p.s.rail 1 t 0) (Icc g p.G) :=
    fun τ hτ => (hcoord τ hτ).1.continuousAt.continuousWithinAt
  have hcont1 : ContinuousOn (fun t => p.s.rail 1 t 1) (Icc g p.G) :=
    fun τ hτ => (hcoord τ hτ).2.continuousAt.continuousWithinAt
  have hdiff0 : DifferentiableOn ℝ (fun t => p.s.rail 1 t 0) (Ioo g p.G) :=
    fun τ hτ => (hcoord τ (Ioo_subset_Icc_self hτ)).1.differentiableAt.differentiableWithinAt
  -- 普通中值定理：p.T 0 - p.s.rail 1 g 0 > 0
  obtain ⟨c0, hc0, hslope0⟩ := exists_deriv_eq_slope (fun t => p.s.rail 1 t 0) hg.2 hcont0 hdiff0
  have hc0_icc : c0 ∈ Icc g p.G := Ioo_subset_Icc_self hc0
  have hspd0 : 0 < p.s.speed 1 c0 := p.s.speed_pos hσ (hsub hc0_icc)
  have hθ0 := hθ_all c0 (hsub_first hc0_icc)
  have hsin0_pos : 0 < Real.sin (p.s.normalAngle 1 c0) := by
    linarith [(sin_cos_angle_bounds hθ0).1]
  have hderiv0_eq : deriv (fun t => p.s.rail 1 t 0) c0 =
      p.s.speed 1 c0 * Real.sin (p.s.normalAngle 1 c0) := (hcoord c0 hc0_icc).1.deriv
  have hdx_pos : 0 < p.T 0 - p.s.rail 1 g 0 := by
    rw [← hT_eq]
    have hpos : 0 < (p.s.rail 1 p.G 0 - p.s.rail 1 g 0) / (p.G - g) := by
      rw [← hslope0, hderiv0_eq]
      exact mul_pos hspd0 hsin0_pos
    exact (div_pos_iff_of_pos_right (sub_pos.mpr hg.2)).mp hpos
  -- 柯西中值定理：存在单一 τ ∈ Ioo g p.G
  -- 直接对辅助函数 h(t) = (p.T 0 - p.s.rail 1 g 0) * p.s.rail 1 t 1 - (p.T 1 - p.s.rail 1 g 1) * p.s.rail 1 t 0 使用 Rolle 定理，完全不依赖参数顺序！
  set hF : ℝ → ℝ := fun t =>
    (p.T 0 - p.s.rail 1 g 0) * p.s.rail 1 t 1 - (p.T 1 - p.s.rail 1 g 1) * p.s.rail 1 t 0
  have hh_eq : hF g = hF p.G := by
    simp only [hF, hT_eq]; ring
  have hh_cont : ContinuousOn hF (Icc g p.G) :=
    (continuousOn_const.mul hcont1).sub (continuousOn_const.mul hcont0)
  have hh_deriv : ∀ t ∈ Ioo g p.G, HasDerivAt hF
      ((p.T 0 - p.s.rail 1 g 0) * (p.s.speed 1 t * (-Real.cos (p.s.normalAngle 1 t))) -
       (p.T 1 - p.s.rail 1 g 1) * (p.s.speed 1 t * Real.sin (p.s.normalAngle 1 t))) t := by
    intro t ht
    have ht_icc := Ioo_subset_Icc_self ht
    exact ((hcoord t ht_icc).2.const_mul _).sub ((hcoord t ht_icc).1.const_mul _)
  obtain ⟨τ, hτ, hrolle⟩ := exists_hasDerivAt_eq_zero hg.2 hh_cont hh_eq hh_deriv
  have hcmvt : (p.T 1 - p.s.rail 1 g 1) * (p.s.speed 1 τ * Real.sin (p.s.normalAngle 1 τ)) =
      (p.T 0 - p.s.rail 1 g 0) * (p.s.speed 1 τ * (-Real.cos (p.s.normalAngle 1 τ))) := by
    linarith [hrolle]
  have hτ_icc : τ ∈ Icc g p.G := Ioo_subset_Icc_self hτ
  have hθτ : p.s.normalAngle 1 τ ∈ Icc (249 / 1000 : ℝ) (360 / 1000 : ℝ) :=
    hθ_all τ (hsub_first hτ_icc)
  have hspdτ : 0 < p.s.speed 1 τ := p.s.speed_pos hσ (hsub hτ_icc)
  have hsinτ_pos : 0 < Real.sin (p.s.normalAngle 1 τ) := by
    linarith [(sin_cos_angle_bounds hθτ).1]
  set ε := p.T 0 - p.s.rail 1 g 0
  set θ := p.s.normalAngle 1 τ
  refine ⟨θ, hθτ, ε / Real.sin θ, div_pos hdx_pos hsinτ_pos, ?_, ?_⟩
  · field_simp [hsinτ_pos.ne']
    ring
  · have hdy : p.T 1 - p.s.rail 1 g 1 = -(ε * Real.cos θ / Real.sin θ) := by
      have hspd_ne : p.s.speed 1 τ ≠ 0 := hspdτ.ne'
      have hsin_ne : Real.sin θ ≠ 0 := hsinτ_pos.ne'
      have h2 : (p.T 1 - p.s.rail 1 g 1) * Real.sin θ = ε * (-Real.cos θ) := by
        apply mul_right_cancel₀ hspd_ne
        linarith [hcmvt]
      field_simp [hsin_ne]
      linarith
    have heq : (ε / Real.sin θ) * Real.cos θ = ε * Real.cos θ / Real.sin θ := by ring
    linarith

/-- 核心 `Four` 证书：对任意 `g ∈ Ico (-p.X) p.G`，
    `p.T` 与 `rt[0]` 严格阻挡 `(p.W, p.s.rail 1 g)`。 -/
theorem four_exit_upper (p : Plan) {g : ℝ} (hg : g ∈ Ico (-p.X) p.G) :
    Four p.built.K p.W (p.s.rail 1 g) := by
  obtain ⟨θ, hθ, lam, hlam_pos, hqx, hqy⟩ := rail1_sub_T_representation p hg
  obtain ⟨hwx_lo, hwx_hi, hwy_lo, hwy_hi⟩ := sin_cos_angle_bounds hθ
  have hcos := cos_688_bounds
  have hsin := sin_688_bounds
  have hb := (layout p).numbers
  have htx := hb.tx; have hty := hb.ty; have hwx := hb.wx; have hwy := hb.wy
  norm_num [Lean20D.QBox.mem, Lean20D.T0Box, Lean20D.T1Box, Lean20D.W0Box, Lean20D.W1Box]
    at htx hty hwx hwy
  set bPt : P := (guard p.topSite 0.688 0.18 coeffT 0).1
  have hbx_eq : bPt 0 = p.T 0 + (0.18 : ℝ) * Real.cos 0.688 := by
    simp [bPt, Layer20.guard, guardRayPt, Plan.topSite, unitVec, vec2]
  have hby_eq : bPt 1 = p.T 1 + (0.18 : ℝ) * Real.sin 0.688 := by
    simp [bPt, Layer20.guard, guardRayPt, Plan.topSite, unitVec, vec2]
  -- 位移坐标
  set wx := Real.sin θ
  set wy := -Real.cos θ
  set WTx := p.W 0 - p.T 0
  set WTy := p.W 1 - p.T 1
  set bTx := bPt 0 - p.T 0
  set bTy := bPt 1 - p.T 1
  set bWx := bPt 0 - p.W 0
  set bWy := bPt 1 - p.W 1
  -- 常数包围
  have hWTx_lo : (0.01348654 : ℝ) ≤ WTx := by linarith [hwx.1, htx.2]
  have hWTx_hi : WTx ≤ (0.01348742 : ℝ) := by linarith [hwx.2, htx.1]
  have hWTy_lo : (-0.03199031 : ℝ) ≤ WTy := by linarith [hwy.1, hty.2]
  have hWTy_hi : WTy ≤ (-0.03198966 : ℝ) := by linarith [hwy.2, hty.1]
  have hbTx_lo : (0.13905 : ℝ) ≤ bTx := by dsimp only [bTx]; rw [hbx_eq]; linarith [hcos.1]
  have hbTx_hi : bTx ≤ (0.139068 : ℝ) := by dsimp only [bTx]; rw [hbx_eq]; linarith [hcos.2]
  have hbTy_lo : (0.114282 : ℝ) ≤ bTy := by dsimp only [bTy]; rw [hby_eq]; linarith [hsin.1]
  have hbTy_hi : bTy ≤ (0.1143 : ℝ) := by dsimp only [bTy]; rw [hby_eq]; linarith [hsin.2]
  have hbWx_lo : (0.12556 : ℝ) ≤ bWx := by linarith [hbTx_lo, hWTx_hi]
  have hbWx_hi : bWx ≤ (0.125582 : ℝ) := by linarith [hbTx_hi, hWTx_lo]
  have hbWy_lo : (0.14627 : ℝ) ≤ bWy := by linarith [hbTy_lo, hWTy_hi]
  have hbWy_hi : bWy ≤ (0.146291 : ℝ) := by linarith [hbTy_hi, hWTy_lo]
  -- 四个线性/内积系数
  set c1 := wx * WTy - wy * WTx
  set d1 := WTx * wx + WTy * wy
  set c2 := wx * bWy - wy * bWx
  set d2 := bWx * wx + bWy * wy
  set t20 := (-WTx) * bWy - (-WTy) * bWx
  set cp20 := bWx * bTx + bWy * bTy
  have hc1_lo : (0.00131 : ℝ) < c1 := by
    nlinarith only [hwx_lo, hwx_hi, hwy_lo, hwy_hi, hWTx_lo, hWTx_hi, hWTy_lo, hWTy_hi]
  have hc1_hi : c1 < (0.00522 : ℝ) := by
    nlinarith only [hwx_lo, hwx_hi, hwy_lo, hwy_hi, hWTx_lo, hWTx_hi, hWTy_lo, hWTy_hi]
  have hd1_lo : (0.0332 : ℝ) < d1 := by
    nlinarith only [hwx_lo, hwx_hi, hwy_lo, hwy_hi, hWTx_lo, hWTx_hi, hWTy_lo, hWTy_hi]
  have hd1_hi : d1 < (0.0358 : ℝ) := by
    nlinarith only [hwx_lo, hwx_hi, hwy_lo, hwy_hi, hWTx_lo, hWTx_hi, hWTy_lo, hWTy_hi]
  have hc2_lo : (0.153 : ℝ) < c2 := by
    nlinarith only [hwx_lo, hwx_hi, hwy_lo, hwy_hi, hbWx_lo, hbWx_hi, hbWy_lo, hbWy_hi]
  have hd2_hi : d2 < (-0.092 : ℝ) := by
    nlinarith only [hwx_lo, hwx_hi, hwy_lo, hwy_hi, hbWx_lo, hbWx_hi, hbWy_lo, hbWy_hi]
  have ht20_hi : t20 < (-0.005989 : ℝ) := by
    nlinarith only [hWTx_lo, hWTx_hi, hWTy_lo, hWTy_hi, hbWx_lo, hbWx_hi, hbWy_lo, hbWy_hi]
  have hcp20_lo : (0.03417 : ℝ) < cp20 := by
    nlinarith only [hbTx_lo, hbTx_hi, hbTy_lo, hbTy_hi, hbWx_lo, hbWx_hi, hbWy_lo, hbWy_hi]
  have hcp20_hi : cp20 < (0.03419 : ℝ) := by
    nlinarith only [hbTx_lo, hbTx_hi, hbTy_lo, hbTy_hi, hbWx_lo, hbWx_hi, hbWy_lo, hbWy_hi]
  have hA_neg : c1 * cp20 + d1 * t20 < 0 := by
    have h1 : c1 * cp20 < (0.00522 : ℝ) * 0.03419 := by
      nlinarith only [hc1_lo, hc1_hi, hcp20_lo, hcp20_hi]
    have h2 : d1 * t20 < (0.0332 : ℝ) * (-0.005989) := by
      nlinarith only [hd1_lo, ht20_hi]
    linarith only [h1, h2]
  have hB_neg : c1 * d2 - d1 * c2 < 0 := by
    have h1 : c1 * d2 < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have h2 : 0 < d1 * c2 := mul_pos (by linarith) (by linarith)
    linarith only [h1, h2]
  have hqx' : p.s.rail 1 g 0 = p.T 0 - lam * wx := hqx
  have hqy' : p.s.rail 1 g 1 = p.T 1 - lam * wy := by simp [wy]; exact hqy
  refine ⟨p.T, DT.Lean23P.T_mem_K p, bPt, DT.Lean23P.rt_guard_mem_K p 0, ?_, ?_, ?_⟩
  · -- 0 < turn p.W (p.s.rail 1 g) p.T
    have hid : turn p.W (p.s.rail 1 g) p.T = lam * c1 := by
      unfold turn
      rw [hqx', hqy']
      simp only [c1, WTx, WTy]
      ring
    rw [hid]
    exact mul_pos hlam_pos (by linarith)
  · -- turn p.W (p.s.rail 1 g) bPt < 0
    have hid : turn p.W (p.s.rail 1 g) bPt = t20 - lam * c2 := by
      unfold turn
      rw [hqx', hqy']
      simp only [t20, c2, WTx, WTy, bWx, bWy]
      ring
    rw [hid]
    have : 0 < lam * c2 := mul_pos hlam_pos (by linarith)
    linarith
  · -- inc p.W (p.s.rail 1 g) p.T bPt < 0
    have hid : inc p.W (p.s.rail 1 g) p.T bPt =
        lam * ((c1 * cp20 + d1 * t20) + lam * (c1 * d2 - d1 * c2)) := by
      unfold inc turn
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.isValue,
        Real.norm_eq_abs, sq_abs]
      rw [hqx', hqy']
      simp only [c1, d1, c2, d2, t20, cp20, WTx, WTy, bTx, bTy, bWx, bWy]
      ring
    rw [hid]
    have hinner : (c1 * cp20 + d1 * t20) + lam * (c1 * d2 - d1 * c2) < 0 := by
      have : lam * (c1 * d2 - d1 * c2) < 0 := mul_neg_of_pos_of_neg hlam_pos hB_neg
      linarith
    exact mul_neg_of_pos_of_neg hlam_pos hinner

/-- **主定理（D 组全域闭合）**：
    对任意 `p : Plan`，`Tiles p.built p.built.K {p.exitSite} (p.upper (-p.X))`。 -/
theorem exitSite_upper_tiles (p : Plan) :
    Tiles p.built p.built.K {p.exitSite} (p.upper (-p.X)) := by
  rintro x hx y ⟨g, hg, rfl⟩
  rw [Set.mem_singleton_iff] at hx
  subst hx
  dsimp only
  rcases eq_or_lt_of_le hg.2 with rfl | hlt
  · have htop : (p.s.rail 1 p.G, p.u p.G) = p.topSite := by
      apply Prod.ext
      · change p.s.rail 1 p.G = p.T
        unfold Plan.T
        rw [p.s.rail_top_eq_stripTop]
      · rfl
    rw [htop]
    exact DT.Lean23P.exitSite_topSite_tiles p p.built.K p.exitSite rfl p.topSite rfl
  · exact DT.Lean23P.agrees_of_no_support fun _ _ hsupp =>
      excludes_four hsupp (four_exit_upper p ⟨hg.1, hlt⟩)

#print axioms rail1_sub_T_representation
#print axioms four_exit_upper
#print axioms exitSite_upper_tiles

end
end DT.Lean25D
