import Lean23M
import Lean23P

/-!
# Lean25C：`p.exitSite × p.lower (-p.X)` 全域闭合

独立命名空间：`DT.Lean25C`
工作目录：`scratch/Lean25C`

## 证明路线（零 `sorry`、零 `admit`、零 `native_decide`、零外加公理）

1. 双端点由 `DT.Lean23P` 直接给出：
   - `g = -p.X`：`DT.Lean23P.exitSite_centralZ_tiles p`；
   - `g = p.G`：`DT.Lean23P.exitSite_botSite_tiles p p.built.K`。
2. 严格内点 `g ∈ Ioo (-p.X) p.G` 使用 `Bracket p.built.K (p.s.rail (-1) g) p.W`（取 `n = p.s.normal (-1) g`）：
   - `NormalAt`：在截断条带 `DT.Lean23P.cutStrip p` 上调用 `StripData.normalAt_rail`；
   - 圆外性 `p.s.r g ^ 2 < ‖p.W - p.s.O g‖ ^ 2`：
     - 终点 `g = p.G` 处利用 `Lean20O.ideal_switch0_center_order` 的圆心前移等式
       `p.O - p.s.O p.G = δ • eVec p.G`（`δ > 0`）与两圆交点 `p.T` 的根轴展开，
       化为 `2 * δ * ⟪eVec p.G, p.W - p.T⟫ > 0`；
     - 向左回扫 `[0, p.G - g]`：由 `ideal_rail_top_x_strictMono`、`ideal_rail_top_y_strictAnti`
       与 `T0Box, T1Box, W0Box, W1Box` 得 `⟪p.W - p.s.rail 1 t, eVec t⟫ > 0`，
       配合 `StripData.inner_center_sub_rail_deriv`、`centerSpeed_pos` 与 `growth`
       推得 `f(t) = ‖p.s.O (p.G - t) - p.W‖² - p.s.r (p.G - t)²` 严格递增，
       从而对所有 `g ∈ Icc (-p.X) p.G` 成立 `p.s.r g ^ 2 < ‖p.W - p.s.O g‖ ^ 2`；
     - 由圆幂展开直接推出对轨点 `a = p.s.rail 1 g ∈ p.built.K` 满足 `Bracket` 的下界分支
       `⟪n, a - q⟫ * ‖p.W - q‖² < ⟪n, p.W - q‖ * ‖a - q‖²`；
   - 法向负性 `⟪p.s.normal (-1) g, p.W - p.s.rail (-1) g⟫ < 0`：
     - 将 `Icc (-p.X) p.G` 覆盖到 `DT.Radial21` 的 16 个窗口 `winIv i`（`i < 16`），
       调用 `DT.Lean23M.lowerIv_mem` 获取下轨坐标的 `Iv` 包围，
       配合 `Lean20D.W0Box`/`W1Box`、`0.55 < p.s.x g < 0.89` 推出的 `0.58 < arcsin (p.s.x g) < 1.10`，
       以及 `Iv.cosMac` / `Iv.sinMacNeg` 对 16 个窗口一次 `by decide` 校验
       `0 < dxLo ∧ 0 < dyLo ∧ 0 ≤ cosHi ∧ sinHi ≤ 0 ∧ cosHi * dxHi + sinHi * dyLo < 0`，
       同时得到 `Bracket` 的上界分支与 `p.s.rail (-1) g ≠ p.W`；
   - 调用 `bracket_stop` 排除全部 `Support p.built.K (p.s.rail (-1) g) p.W s v`（含 `s = 0`）。
3. 主定理：`exitSite_lower_tiles (p : Plan) : Tiles p.built p.built.K {p.exitSite} (p.lower (-p.X))`。
-/

open Real Set Filter Topology DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open scoped RealInnerProductSpace Classical

namespace DT.Lean25C
noncomputable section

set_option maxRecDepth 4096

/-! ## 第一部分：终点与整段上的圆外性 `p.s.r g ^ 2 < ‖p.W - p.s.O g‖ ^ 2` -/

lemma W_T_coord_order (p : Plan) :
    p.T 0 < p.W 0 ∧ p.W 1 < p.T 1 := by
  have hb := (layout p).numbers
  have htx := hb.tx; have hty := hb.ty; have hwx := hb.wx; have hwy := hb.wy
  norm_num [Lean20D.QBox.mem, Lean20D.T0Box, Lean20D.T1Box, Lean20D.W0Box, Lean20D.W1Box] at htx hty hwx hwy
  exact ⟨by linarith, by linarith⟩

lemma inner_W_sub_rail_top_eVec_pos (p : Plan) {g : ℝ} (hg : g ∈ Icc (-p.X) p.G) :
    0 < ⟪p.W - p.s.rail 1 g, eVec g⟫ := by
  obtain ⟨hTW0, hWT1⟩ := W_T_coord_order p
  have hmono := (ideal_rail_top_x_strictMono p.ideal).1
  have hanti := (ideal_rail_top_y_strictAnti p.ideal).1
  have hG_mem : p.G ∈ Icc (-p.X) p.G := ⟨p.pars.hXG, le_rfl⟩
  have hrx : p.s.rail 1 g 0 ≤ p.T 0 := by
    change p.s.rail 1 g 0 ≤ p.s.rail 1 p.G 0
    exact hmono.monotoneOn hg hG_mem hg.2
  have hry : p.T 1 ≤ p.s.rail 1 g 1 := by
    change p.s.rail 1 p.G 1 ≤ p.s.rail 1 g 1
    exact hanti.antitoneOn hg hG_mem hg.2
  have hX_bnd := p.pars.hX_bounds
  have hg_lo : -(π / 2) < g := by linarith [hg.1, hX_bnd.2, pi_gt_three]
  have hg_hi : g < 0 := by linarith [hg.2, p.pars.hG_icc.2]
  have hcos : 0 < Real.cos g := Real.cos_pos_of_mem_Ioo ⟨hg_lo, by linarith [pi_pos]⟩
  have hsin : Real.sin g < 0 := by
    have h := Real.sin_neg_of_neg_of_neg_pi_lt hg_hi (by linarith [pi_gt_three])
    exact h
  rw [dot2, eVec_zero, eVec_one]
  simp only [PiLp.sub_apply]
  have hdx : 0 < p.W 0 - p.s.rail 1 g 0 := by linarith
  have hdy : p.W 1 - p.s.rail 1 g 1 < 0 := by linarith
  nlinarith

lemma W_outside_OG_sq (p : Plan) :
    p.s.r p.G ^ 2 < ‖p.W - p.s.O p.G‖ ^ 2 := by
  have hord := Lean20O.ideal_switch0_center_order p.ideal
  have hcenter : p.O - p.s.O p.G =
      (p.s.r p.G * p.s.c p.G - p.R * Real.cos p.B) • eVec p.G := hord.1
  have hδ_pos : 0 < p.s.r p.G * p.s.c p.G - p.R * Real.cos p.B := hord.2
  have hR_pos : 0 < p.R := p.rpos
  have hW_O : ‖p.W - p.O‖ ^ 2 = p.R ^ 2 := by
    rw [← p.high_eq]
    have hsub : p.face.atAngle p.high - p.O = p.R • unitVec p.high := by
      change p.O + p.R • unitVec p.high - p.O = _; abel
    rw [hsub, norm_smul, norm_unitVec, Real.norm_eq_abs, abs_of_pos hR_pos, mul_one]
  have hT_O : ‖p.T - p.O‖ ^ 2 = p.R ^ 2 := by
    have h := Lean20O.switch_circle_dist_top_eq p.s (G := p.G) (B := p.B) hR_pos.le
    dsimp only at h
    rw [dist_eq_norm] at h
    change ‖p.T - p.O‖ = p.R at h
    rw [h]
  have hT_OG : ‖p.T - p.s.O p.G‖ ^ 2 = p.s.r p.G ^ 2 := by
    have h := p.s.norm_sq_center_sub_rail (σ := 1) (g := p.G)
    change ‖p.s.O p.G - p.T‖ ^ 2 = p.s.r p.G ^ 2 at h
    rwa [norm_sub_rev] at h
  have hrad (z : P) :
      ‖z - p.s.O p.G‖ ^ 2 - ‖z - p.O‖ ^ 2 =
        ‖p.O - p.s.O p.G‖ ^ 2 + 2 * ⟪p.O - p.s.O p.G, z - p.O⟫ := by
    have hsub : z - p.s.O p.G = (z - p.O) + (p.O - p.s.O p.G) := by abel
    rw [hsub, norm_add_sq_real, real_inner_comm (z - p.O) (p.O - p.s.O p.G)]
    ring
  have hdiff : ‖p.W - p.s.O p.G‖ ^ 2 - p.s.r p.G ^ 2 =
      2 * ⟪p.O - p.s.O p.G, p.W - p.T⟫ := by
    have h1 := hrad p.W
    have h2 := hrad p.T
    have hsub : (p.W - p.O) - (p.T - p.O) = p.W - p.T := by abel
    rw [← hsub, inner_sub_right]
    linarith
  have hdot_pos : 0 < ⟪eVec p.G, p.W - p.T⟫ := by
    have h := inner_W_sub_rail_top_eVec_pos p ⟨p.pars.hXG, le_rfl⟩
    rw [real_inner_comm] at h
    exact h
  rw [hcenter, real_inner_smul_left] at hdiff
  linarith [mul_pos hδ_pos hdot_pos]

lemma W_outside_O_sq (p : Plan) {g : ℝ} (hg : g ∈ Icc (-p.X) p.G) :
    p.s.r g ^ 2 < ‖p.W - p.s.O g‖ ^ 2 := by
  rcases hg.2.eq_or_lt with rfl | hlt
  · exact W_outside_OG_sq p
  · let d : ℝ := p.G - g
    let γ : ℝ → ℝ := fun t => p.G - t
    have hd : 0 < d := sub_pos.mpr hlt
    have hγ_mem : ∀ t ∈ Icc 0 d, γ t ∈ Icc (-p.X) p.G := fun t ht =>
      ⟨by linarith [hg.1, ht.2], by linarith [ht.1]⟩
    have hγ_s : ∀ t ∈ Icc 0 d, γ t ∈ Icc p.s.lo p.s.hi := fun t ht =>
      ⟨p.pars.hlo.le.trans (hγ_mem t ht).1, (hγ_mem t ht).2.trans p.pars.hhi.le⟩
    have hinc := growth (f := fun t => ‖p.s.O (γ t) - p.W‖ ^ 2 - (p.s.r (γ t)) ^ 2) hd (by
      intro t ht
      have hgm : γ t ∈ Icc (-p.X) p.G := hγ_mem t ht
      have hgs : γ t ∈ Icc p.s.lo p.s.hi := hγ_s t ht
      have hdγ : HasDerivAt γ (-1) t := by
        have h : HasDerivAt (fun u : ℝ => p.G - u) (0 - 1) t :=
          (hasDerivAt_const t p.G).sub (hasDerivAt_id' t)
        simpa [γ] using h
      have hO : HasDerivAt (fun u => p.s.O (γ u)) ((-1 : ℝ) • p.s.centerDeriv (γ t)) t := by
        have h := (p.s.hd_O (γ t) hgs).scomp t hdγ
        simpa [Function.comp_def, StripData.centerDeriv, StripData.centerSpeed, StripData.c] using h
      have hr : HasDerivAt (fun u => p.s.r (γ u)) (-(p.s.rDeriv (γ t))) t := by
        have h := (p.s.hd_r (γ t) hgs).comp t hdγ
        simpa [Function.comp_def, StripData.rDeriv] using h
      refine ⟨_, (hO.sub_const p.W).norm_sq.sub (hr.pow 2), ?_⟩
      intro _ _
      have hA := p.s.inner_center_sub_rail_deriv (σ := 1) (by norm_num) hgs
      have hcs : 0 < p.s.centerSpeed (γ t) := p.s.centerSpeed_pos hgs
      have hproj : 0 < ⟪p.W - p.s.rail 1 (γ t), eVec (γ t)⟫ :=
        inner_W_sub_rail_top_eVec_pos p hgm
      have hB : 0 < ⟪p.s.rail 1 (γ t) - p.W, (-1 : ℝ) • p.s.centerDeriv (γ t)⟫ := by
        rw [real_inner_smul_right, StripData.centerDeriv, real_inner_smul_right]
        have hneg : ⟪p.s.rail 1 (γ t) - p.W, eVec (γ t)⟫ = -⟪p.W - p.s.rail 1 (γ t), eVec (γ t)⟫ := by
          rw [show p.s.rail 1 (γ t) - p.W = -(p.W - p.s.rail 1 (γ t)) by abel, inner_neg_left]
        rw [hneg]
        nlinarith
      simp only [Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one, neg_one_smul,
        inner_neg_right] at hA hB ⊢
      have hsub_id : ⟪p.s.O (γ t) - p.W, p.s.centerDeriv (γ t)⟫ =
          ⟪p.s.O (γ t) - p.s.rail 1 (γ t), p.s.centerDeriv (γ t)⟫ +
          ⟪p.s.rail 1 (γ t) - p.W, p.s.centerDeriv (γ t)⟫ := by
        rw [← inner_add_left, show (p.s.O (γ t) - p.s.rail 1 (γ t)) +
          (p.s.rail 1 (γ t) - p.W) = p.s.O (γ t) - p.W by abel]
      linarith)
    have h0 : 0 < ‖p.s.O (γ 0) - p.W‖ ^ 2 - (p.s.r (γ 0)) ^ 2 := by
      have heq : γ 0 = p.G := by simp [γ]
      rw [heq, norm_sub_rev]
      linarith [W_outside_OG_sq p]
    have hd_eq : γ d = g := by simp [γ, d]
    rw [hd_eq] at hinc
    rw [norm_sub_rev p.W (p.s.O g)]
    linarith

/-! ## 第二部分：16 窗口法向负性验证 `⟪p.s.normal (-1) g, p.W - p.s.rail (-1) g⟫ < 0` -/

def winCtrZ (i : ℕ) : ℤ := -72484500000000000000 + (i : ℤ) * 2851000000000000000
def winWZ : ℤ := 1425500000000000000
def winIv (i : ℕ) : Iv := ⟨winCtrZ i - winWZ, winCtrZ i + winWZ⟩

def W0Iv : Iv := ⟨106042732000000000000, 106042777000000000000⟩
def W1Iv : Iv := ⟨-10783167000000000000, -10783133000000000000⟩

def aLoZ : ℤ := 58000000000000000000
def aHiZ : ℤ := 110000000000000000000

def checkWin (i : ℕ) : Bool :=
  let wi := winIv i
  let bi := DT.Lean23M.lowerIv i wi
  let dx := W0Iv.sub bi.1
  let dy := W1Iv.sub bi.2.1
  let tlo := Iv.ofIntScaled (wi.lo - aHiZ)
  let thi := Iv.ofIntScaled (wi.hi - aLoZ)
  let cosHi := (Iv.cosMac thi).hi
  let sinHi := max (Iv.sinMacNeg tlo).hi (Iv.sinMacNeg thi).hi
  decide (0 < dx.lo && 0 < dy.lo && 0 ≤ cosHi && sinHi ≤ 0 &&
    cosHi * dx.hi + sinHi * dy.lo < 0)

theorem all_windows_ok : ∀ i < 16, checkWin i = true := by
  intro i hi
  interval_cases i <;> decide

lemma W0_mem_Iv (p : Plan) : W0Iv.mem (p.W 0) := by
  have hw := (layout p).numbers.wx
  norm_num [Lean20D.QBox.mem, Lean20D.W0Box] at hw
  simp only [Iv.mem, W0Iv, SR, S]
  constructor <;> norm_num <;> linarith [hw.1, hw.2]

lemma W1_mem_Iv (p : Plan) : W1Iv.mem (p.W 1) := by
  have hw := (layout p).numbers.wy
  norm_num [Lean20D.QBox.mem, Lean20D.W1Box] at hw
  simp only [Iv.mem, W1Iv, SR, S]
  constructor <;> norm_num <;> linarith [hw.1, hw.2]

lemma arcsin_strip_tight {x : ℝ} (hlo : 0.55 < x) (hhi : x < 0.89) :
    (0.58 : ℝ) < Real.arcsin x ∧ Real.arcsin x < 1.10 := by
  have hs_lo : Real.sin 0.58 < x := by
    have h1 := (DT.Lean18N.sin_bounds_11_nn (show (0 : ℝ) ≤ 0.58 by norm_num)).2
    have h2 : DT.Lean18N.sinLo11' 0.58 < 0.55 := by unfold DT.Lean18N.sinLo11'; norm_num
    linarith
  have hs_hi : x < Real.sin 1.10 := by
    have h1 := (DT.Lean18N.sin_bounds_11_nn (show (0 : ℝ) ≤ 1.10 by norm_num)).1
    have h2 : (0.89 : ℝ) < DT.Lean18N.sinHi11' 1.10 := by unfold DT.Lean18N.sinHi11'; norm_num
    linarith
  have hax_mem : Real.arcsin x ∈ Icc (-(π / 2)) (π / 2) :=
    ⟨Real.neg_pi_div_two_le_arcsin x, Real.arcsin_le_pi_div_two x⟩
  have hsin_eq : Real.sin (Real.arcsin x) = x := Real.sin_arcsin (by linarith) (by linarith)
  have h1 : (0.58 : ℝ) < Real.arcsin x := by
    by_contra! hle
    have := Real.strictMonoOn_sin.monotoneOn hax_mem
      ⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩ hle
    linarith
  have h2 : Real.arcsin x < 1.10 := by
    by_contra! hge
    have := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩ hax_mem hge
    linarith
  exact ⟨h1, h2⟩

lemma X_lt_07391 (p : Plan) : p.X < 0.7391 := by
  by_contra! hge
  have hX_bnd := p.pars.hX_bounds
  have hcos_mono : Real.cos p.X ≤ Real.cos 0.7391 :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨by norm_num, by linarith [pi_gt_three]⟩
      ⟨by linarith, by linarith [hX_bnd.2, pi_gt_three]⟩ hge
  have hcos_ub := (DT.Lean18N.cos_bounds_12 0.7391).2
  have hnum : DT.Lean18N.cosHi12' 0.7391 < 0.7391 := by
    unfold DT.Lean18N.cosHi12' DT.Lean18N.cosLo10'; norm_num
  have heq : Real.cos p.X = p.X := p.ideal.sel.a.eq
  linarith

lemma exists_window_of_mem_Icc (p : Plan) {g : ℝ} (hg : g ∈ Icc (-p.X) p.G) :
    ∃ i < 16, DT.Radial21.Window i g ∧ (winIv i).mem g := by
  have hg_lo : (-0.7391 : ℝ) ≤ g := by linarith [hg.1, X_lt_07391 p]
  have hg_hi : g ≤ -0.28294 := by linarith [hg.2, p.pars.hG_icc.2]
  let raw : ℕ := Nat.floor ((g + 0.7391) / 0.02851)
  let i : ℕ := min raw 15
  have hi : i < 16 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hlo : -0.7391 + (i : ℝ) * 0.02851 ≤ g := by
    have hfl : (raw : ℝ) ≤ (g + 0.7391) / 0.02851 :=
      Nat.floor_le (div_nonneg (by linarith) (by norm_num))
    have hmin : (i : ℝ) ≤ (raw : ℝ) := by exact_mod_cast min_le_left raw 15
    linarith [hfl, hmin, (le_div_iff₀ (show (0 : ℝ) < 0.02851 by norm_num)).mp (hmin.trans hfl)]
  have hhi : g ≤ -0.7391 + ((i : ℝ) + 1) * 0.02851 := by
    by_cases h15 : raw < 15
    · have heq : i = raw := min_eq_left h15.le
      rw [heq]
      have hlt : (g + 0.7391) / 0.02851 < (raw : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith [(div_lt_iff₀ (show (0 : ℝ) < 0.02851 by norm_num)).mp hlt]
    · have heq : i = 15 := min_eq_right (le_of_not_gt h15)
      rw [heq]
      linarith [hg_hi]
  have hwin : DT.Radial21.Window i g := by
    rw [DT.Radial21.Window, DT.Radial21.ctr_eq hi, DT.Radial21.w_eq, abs_le]
    constructor <;> linarith
  have hmem : (winIv i).mem g := by
    simp only [Iv.mem, winIv, winCtrZ, winWZ, Int.cast_sub, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, SR, S]
    push_cast
    constructor <;> linarith
  exact ⟨i, hi, hwin, hmem⟩

lemma winIv_bounds {i : ℕ} (hi : i < 16) :
    (-0.74 : ℝ) ≤ ((winIv i).lo : ℝ) / SR ∧ ((winIv i).hi : ℝ) / SR ≤ -0.28 := by
  have hiR : (i : ℝ) ≤ 15 := by exact_mod_cast Nat.lt_succ_iff.mp hi
  simp only [winIv, winCtrZ, winWZ, Int.cast_sub, Int.cast_add, Int.cast_mul,
    Int.cast_natCast, SR, S]
  push_cast
  constructor <;> linarith

lemma sin_le_max_endpoints {lo hi θ : ℝ}
    (hlo_pi : -π ≤ lo) (hhi_zero : hi ≤ 0) (h1 : lo ≤ θ) (h2 : θ ≤ hi) :
    Real.sin θ ≤ max (Real.sin lo) (Real.sin hi) := by
  rcases le_total θ (-(π / 2)) with hleft | hright
  · have hm : Real.sin (-(π + θ)) ≤ Real.sin (-(π + lo)) :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
        ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
        (by linarith)
    have heq (x : ℝ) : Real.sin (-(π + x)) = Real.sin x := by
      rw [show -(π + x) = -x - π by ring, Real.sin_sub_pi, Real.sin_neg, neg_neg]
    rw [heq θ, heq lo] at hm
    exact hm.trans (le_max_left _ _)
  · exact (Real.strictMonoOn_sin.monotoneOn ⟨hright, by linarith [pi_pos]⟩
      ⟨hright.trans h2, by linarith [pi_pos]⟩ h2).trans (le_max_right _ _)

lemma cos_le_hi_of_neg {lo hi θ : ℝ}
    (hlo_pi : -π ≤ lo) (hhi_zero : hi ≤ 0) (h1 : lo ≤ θ) (h2 : θ ≤ hi) :
    Real.cos θ ≤ Real.cos hi := by
  have := Real.strictAntiOn_cos.antitoneOn
    ⟨by linarith, by linarith [pi_pos]⟩
    ⟨by linarith, by linarith [pi_pos]⟩
    (show -hi ≤ -θ by linarith)
  simpa [Real.cos_neg] using this

lemma inner_normal_bot_W_neg (p : Plan) {g : ℝ} (hg : g ∈ Icc (-p.X) p.G) :
    ⟪p.s.normal (-1) g, p.W - p.s.rail (-1) g⟫ < 0 := by
  obtain ⟨i, hi, hw, hgm⟩ := exists_window_of_mem_Icc p hg
  have ht : g ∈ times p.X := ⟨hg.1, hg.2.trans p.pars.hG_icc.2⟩
  have hb := DT.Lean23M.lowerIv_mem hi ht hw hgm
  have hdx := Iv.mem_sub (W0_mem_Iv p) hb.1
  have hdy := Iv.mem_sub (W1_mem_Iv p) hb.2.1
  have hgs : g ∈ Icc p.s.lo p.s.hi := ⟨p.pars.hlo.le.trans hg.1, hg.2.trans p.pars.hhi.le⟩
  obtain ⟨ha_lo, ha_hi⟩ := arcsin_strip_tight (p.s.hx_lo g hgs) (p.s.hx_hi g hgs)
  have hθ_eq : p.s.normalAngle (-1) g = g - Real.arcsin (p.s.x g) := by
    unfold StripData.normalAngle StripData.angle; ring
  let θ : ℝ := g - Real.arcsin (p.s.x g)
  let loZ : ℤ := (winIv i).lo - aHiZ
  let hiZ : ℤ := (winIv i).hi - aLoZ
  let lo : ℝ := (loZ : ℝ) / SR
  let hi_θ : ℝ := (hiZ : ℝ) / SR
  obtain ⟨hwlo, hwhi⟩ := winIv_bounds hi
  have hlo_eq : lo = ((winIv i).lo : ℝ) / SR - 1.10 := by
    dsimp [lo, loZ]; push_cast; simp only [aHiZ, SR, S]; push_cast; ring
  have hhi_eq : hi_θ = ((winIv i).hi : ℝ) / SR - 0.58 := by
    dsimp [hi_θ, hiZ]; push_cast; simp only [aLoZ, SR, S]; push_cast; ring
  have hθ_lo : lo ≤ θ := by linarith [hgm.1, hlo_eq]
  have hθ_hi : θ ≤ hi_θ := by linarith [hgm.2, hhi_eq]
  have hlo_gt_pi : -π ≤ lo := by linarith [hlo_eq, hwlo, pi_gt_three]
  have hhi_lt_zero : hi_θ ≤ 0 := by linarith [hhi_eq, hwhi]
  let cosHiZ : ℤ := (Iv.cosMac (Iv.ofIntScaled hiZ)).hi
  let sinHiZ : ℤ := max (Iv.sinMacNeg (Iv.ofIntScaled loZ)).hi
                        (Iv.sinMacNeg (Iv.ofIntScaled hiZ)).hi
  have hcos_mem := Iv.mem_cosMac (Iv.mem_ofIntScaled hiZ)
  have hsin_lo_mem := Iv.mem_sinMacNeg (by linarith : lo ≤ 0) (Iv.mem_ofIntScaled loZ)
  have hsin_hi_mem := Iv.mem_sinMacNeg hhi_lt_zero (Iv.mem_ofIntScaled hiZ)
  have hcos_le : Real.cos θ ≤ (cosHiZ : ℝ) / SR :=
    (cos_le_hi_of_neg hlo_gt_pi hhi_lt_zero hθ_lo hθ_hi).trans hcos_mem.2
  have hsin_le : Real.sin θ ≤ (sinHiZ : ℝ) / SR := by
    have h1 := sin_le_max_endpoints hlo_gt_pi hhi_lt_zero hθ_lo hθ_hi
    have h2 : Real.sin lo ≤ (sinHiZ : ℝ) / SR :=
      hsin_lo_mem.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left _ _) SR_pos.le)
    have h3 : Real.sin hi_θ ≤ (sinHiZ : ℝ) / SR :=
      hsin_hi_mem.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right _ _) SR_pos.le)
    exact h1.trans (max_le h2 h3)
  have hok := all_windows_ok i hi
  simp only [checkWin, decide_eq_true_eq, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨hdx_posZ, hdy_posZ⟩, hcos_nnZ⟩, hsin_npZ⟩, hsum_negZ⟩ := hok
  let dxIv := W0Iv.sub (DT.Lean23M.lowerIv i (winIv i)).1
  let dyIv := W1Iv.sub (DT.Lean23M.lowerIv i (winIv i)).2.1
  have hdx_pos : 0 < p.W 0 - p.s.rail (-1) g 0 :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast hdx_posZ) SR_pos) hdx.1
  have hdy_lo_pos : 0 < (dyIv.lo : ℝ) / SR :=
    div_pos (by exact_mod_cast hdy_posZ) SR_pos
  have hdy_pos : 0 < p.W 1 - p.s.rail (-1) g 1 := lt_of_lt_of_le hdy_lo_pos hdy.1
  have hcos_nn : 0 ≤ (cosHiZ : ℝ) / SR :=
    div_nonneg (by exact_mod_cast hcos_nnZ) SR_pos.le
  have hsin_np : (sinHiZ : ℝ) / SR ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hsin_npZ) SR_pos.le
  have hsum_neg : ((cosHiZ : ℝ) / SR) * ((dxIv.hi : ℝ) / SR) +
      ((sinHiZ : ℝ) / SR) * ((dyIv.lo : ℝ) / SR) < 0 := by
    have hltR : ((cosHiZ * dxIv.hi + sinHiZ * dyIv.lo : ℤ) : ℝ) < 0 := by
      exact_mod_cast hsum_negZ
    have hdiv := div_neg_of_neg_of_pos hltR (mul_pos SR_pos SR_pos)
    push_cast at hdiv
    linarith [show ((cosHiZ : ℝ) * (dxIv.hi : ℝ) + (sinHiZ : ℝ) * (dyIv.lo : ℝ)) / (SR * SR) =
      ((cosHiZ : ℝ) / SR) * ((dxIv.hi : ℝ) / SR) +
      ((sinHiZ : ℝ) / SR) * ((dyIv.lo : ℝ) / SR) by ring]
  have ht1 : Real.cos θ * (p.W 0 - p.s.rail (-1) g 0) ≤
      ((cosHiZ : ℝ) / SR) * ((dxIv.hi : ℝ) / SR) := by
    nlinarith [hcos_le, hdx.2, hdx_pos, hcos_nn]
  have ht2 : Real.sin θ * (p.W 1 - p.s.rail (-1) g 1) ≤
      ((sinHiZ : ℝ) / SR) * ((dyIv.lo : ℝ) / SR) := by
    nlinarith [hsin_le, hdy.1, hdy_pos, hsin_np]
  change ⟪eVec (p.s.normalAngle (-1) g), p.W - p.s.rail (-1) g⟫ < 0
  rw [hθ_eq, dot2, eVec_zero, eVec_one]
  simp only [PiLp.sub_apply]
  linarith

/-! ## 第三部分：构造 `Bracket` 并闭合 `exitSite_lower_tiles` -/

theorem bracket_lower_W (p : Plan) {g : ℝ} (hg : g ∈ Ioo (-p.X) p.G) :
    Bracket p.built.K (p.s.rail (-1) g) p.W := by
  have hgs : g ∈ Icc p.s.lo p.s.hi :=
    ⟨p.pars.hlo.le.trans hg.1.le, hg.2.le.trans p.pars.hhi.le⟩
  have hreg : NormalAt p.built.K (p.s.rail (-1) g) (p.s.normal (-1) g) :=
    p.s.normalAt_rail (by norm_num) hgs
      (Filter.mem_of_superset (Ioo_mem_nhds hg.1 hg.2) fun t ht =>
        DT.Lean23P.rail_bot_mem_K p (Ioo_subset_Icc_self ht))
  have hdot : ⟪p.s.normal (-1) g, p.W - p.s.rail (-1) g⟫ < 0 :=
    inner_normal_bot_W_neg p (Ioo_subset_Icc_self hg)
  have hpow : p.s.r g ^ 2 < ‖p.W - p.s.O g‖ ^ 2 :=
    W_outside_O_sq p (Ioo_subset_Icc_self hg)
  refine ⟨p.s.normal (-1) g, hreg, Or.inl hdot, Or.inr ⟨p.s.rail 1 g,
    DT.Lean23P.rail_top_mem_K p (Ioo_subset_Icc_self hg), ?_⟩⟩
  set q := p.s.rail (-1) g
  set a := p.s.rail 1 g
  set n := p.s.normal (-1) g
  set Og := p.s.O g
  set rg := p.s.r g
  have hq_id (z : P) : ‖z - Og‖ ^ 2 - rg ^ 2 = ‖z - q‖ ^ 2 + 2 * rg * ⟪n, z - q⟫ := by
    have hsub : z - Og = (z - q) + rg • n := by
      dsimp [q, StripData.rail]; abel
    have hn : ‖n‖ = 1 := norm_eVec _
    rw [hsub, norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos (p.s.hr_pos g hgs),
      hn, mul_one, real_inner_smul_right, real_inner_comm (z - q) n]
    ring
  have hW_id : 0 < ‖p.W - q‖ ^ 2 + 2 * rg * ⟪n, p.W - q⟫ := by
    linarith [hq_id p.W]
  have ha_id : ‖a - q‖ ^ 2 + 2 * rg * ⟪n, a - q⟫ = 0 := by
    have haO : ‖a - Og‖ ^ 2 = rg ^ 2 := by
      have := p.s.norm_sq_center_sub_rail (σ := 1) (g := g)
      rwa [norm_sub_rev] at this
    linarith [hq_id a]
  have ha_ne : a ≠ q := by
    intro heq
    have hd := p.s.dist_rail_top_bot hgs
    change dist a q = 2 * rg * p.s.x g at hd
    rw [heq, dist_self] at hd
    have hpos : 0 < 2 * rg * p.s.x g :=
      mul_pos (mul_pos (by norm_num) (p.s.hr_pos g hgs)) (p.s.x_pos hgs)
    linarith
  have ha_pos : 0 < ‖a - q‖ ^ 2 := pow_pos (norm_sub_pos_iff.mpr ha_ne) 2
  have hmul : 0 < 2 * rg * (⟪n, p.W - q⟫ * ‖a - q‖ ^ 2 - ⟪n, a - q⟫ * ‖p.W - q‖ ^ 2) := by
    linarith only [mul_pos hW_id ha_pos, congrArg (fun z => z * ‖p.W - q‖ ^ 2) ha_id]
  have h2r : 0 < 2 * rg := mul_pos (by norm_num) (p.s.hr_pos g hgs)
  nlinarith

/-- **主定理**：`p.exitSite` 对整个 `p.lower (-p.X)` 在地面集 `p.built.K` 上全部闭合（含 `s = 0`）。 -/
theorem exitSite_lower_tiles (p : Plan) :
    Tiles p.built p.built.K {p.exitSite} (p.lower (-p.X)) := by
  rintro x hx y hy
  rw [mem_singleton_iff] at hx; subst hx
  rcases hy with ⟨g, hg, rfl⟩
  rcases hg.1.eq_or_lt with rfl | hg_gt
  · have h := DT.Lean23P.exitSite_centralZ_tiles p p.exitSite rfl (centralZ, 0) rfl
    have hsite : (p.s.rail (-1) (-p.X), p.v (-p.X)) = (centralZ, 0) := by
      apply Prod.ext
      · exact p.ideal.bot
      · change p.s.arcLen (-1) (-p.X) (-p.X) = 0
        simp [StripData.arcLen]
    change Agrees p.built p.built.K p.exitSite (p.s.rail (-1) (-p.X), p.v (-p.X))
    rwa [hsite]
  · rcases hg.2.eq_or_lt with rfl | hg_lt
    · exact DT.Lean23P.exitSite_botSite_tiles p p.built.K p.exitSite rfl p.botSite rfl
    · have hg_ioo : g ∈ Ioo (-p.X) p.G := ⟨hg_gt, hg_lt⟩
      have hne : p.s.rail (-1) g ≠ p.W := by
        intro heq
        have hdot := inner_normal_bot_W_neg p (Ioo_subset_Icc_self hg_ioo)
        rw [heq, sub_self, inner_zero_right] at hdot
        linarith
      exact DT.Lean23P.agrees_of_no_support fun s v hsupp =>
        bracket_stop (DT.Lean23P.support_symm hsupp) hne (bracket_lower_W p hg_ioo)

#print axioms W_outside_OG_sq
#print axioms inner_W_sub_rail_top_eVec_pos
#print axioms W_outside_O_sq
#print axioms all_windows_ok
#print axioms inner_normal_bot_W_neg
#print axioms bracket_lower_W
#print axioms exitSite_lower_tiles

end
end DT.Lean25C
