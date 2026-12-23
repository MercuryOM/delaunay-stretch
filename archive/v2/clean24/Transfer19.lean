import Anchored19
open Set Real Filter Topology Metric DT.Anchored19
namespace DT.Transfer19
noncomputable section
def rootTableCore (U : ℝ) (x : ℝ → ℝ) (g_star b_star : ℝ) : Prop :=
  gBIv.mem g_star ∧ bBIv.mem b_star ∧
  mgFn U x g_star b_star = 0 ∧ mbFn U x g_star b_star = 0 ∧
  (∀ g b : ℝ, gBIv.mem g → bBIv.mem b →
    mgFn U x g b = 0 → mbFn U x g b = 0 → g = g_star ∧ b = b_star) ∧
  |g_star - GGR| ≤ RTIGHTR ∧ |b_star - BBR| ≤ RTIGHTR ∧
  (∀ g b : ℝ, gBIv.mem g → bBIv.mem b →
    0.0005 < mggFn U x g b ∧
    0 < (mggFn U x g b - 0.0005) * (mbbFn U x g b - 0.0005) - (mgbFn U x g b) ^ 2) ∧
  aTIv.mem (switchA b_star) ∧ hTIv.mem (hOf g_star b_star) ∧
  xgTIv.mem (x g_star) ∧ xhTIv.mem (x (hOf g_star b_star))

theorem UIv_subset_wide {U : ℝ} (hU : UIv.mem U) : U ∈ Icc (1.5934 : ℝ) 1.5936 := by
  refine ⟨?_, ?_⟩
  · exact le_trans (by unfold ULoZ SR S; norm_num : (1.5934 : ℝ) ≤ (ULoZ : ℝ) / SR) hU.1
  · exact le_trans hU.2 (by unfold UHiZ SR S; norm_num : (UHiZ : ℝ) / SR ≤ (1.5936 : ℝ))

theorem UIv_subset_tasks16 {U : ℝ} (hU : UIv.mem U) : U ∈ Icc (1.593498 : ℝ) 1.593499 := by
  refine ⟨?_, ?_⟩
  · exact le_trans (by unfold ULoZ SR S; norm_num : (1.593498 : ℝ) ≤ (ULoZ : ℝ) / SR) hU.1
  · exact le_trans hU.2 (by unfold UHiZ SR S; norm_num : (UHiZ : ℝ) / SR ≤ (1.593499 : ℝ))

theorem UIv_subset_tube {U : ℝ} (hU : UIv.mem U) : U ∈ Icc (1.59 : ℝ) 1.60 := by
  have hw := UIv_subset_wide hU
  exact ⟨by linarith [hw.1], by linarith [hw.2]⟩

/-- 任意两个满足 Dottie 方程的 `X₁, X₂ ∈ (0, 1)` 必相等（由 `DT.existsUnique_dottie_X`）。 -/
theorem dottie_X_eq_of_spec {X₁ X₂ : ℝ}
    (hX₁ : X₁ ∈ Ioo (0 : ℝ) 1) (hcos₁ : Real.cos X₁ = X₁)
    (hX₂ : X₂ ∈ Ioo (0 : ℝ) 1) (hcos₂ : Real.cos X₂ = X₂) :
    X₁ = X₂ := by
  obtain ⟨X, _, huniq⟩ := DT.existsUnique_dottie_X
  exact (huniq X₁ ⟨hX₁, hcos₁⟩).trans (huniq X₂ ⟨hX₂, hcos₂⟩).symm

/-- 任意两对满足 Dottie 方程与中央初值方程的 `(X₁, x₀₁), (X₂, x₀₂)` 必完全相等。 -/
theorem central_X_x0_eq_of_spec {U X₁ X₂ x₀₁ x₀₂ : ℝ}
    (hU : U ∈ Icc (1.5934 : ℝ) 1.5936)
    (hX₁ : X₁ ∈ Ioo (0 : ℝ) 1) (hcos₁ : Real.cos X₁ = X₁)
    (hX₂ : X₂ ∈ Ioo (0 : ℝ) 1) (hcos₂ : Real.cos X₂ = X₂)
    (hx₀₁ : x₀₁ ∈ Ioo (0.875 : ℝ) 0.879) (heq₁ : odeK0 U (-X₁) x₀₁ = U * Real.sin X₁ - 1)
    (hx₀₂ : x₀₂ ∈ Ioo (0.875 : ℝ) 0.879) (heq₂ : odeK0 U (-X₂) x₀₂ = U * Real.sin X₂ - 1) :
    X₁ = X₂ ∧ x₀₁ = x₀₂ := by
  have hXeq : X₁ = X₂ := dottie_X_eq_of_spec hX₁ hcos₁ hX₂ hcos₂
  subst hXeq
  obtain ⟨x₀, _, huniq⟩ := DT.existsUnique_central_x0 hU hX₁ hcos₁
  exact ⟨rfl, (huniq x₀₁ ⟨hx₀₁, heq₁⟩).trans (huniq x₀₂ ⟨hx₀₂, heq₂⟩).symm⟩

def checkSegTubeBool (sc : SegCert) : Bool :=
  let l := sc.m - segWZ
  let loIv := evalZIv sc.pLo ⟨-segWZ, segWZ⟩
  let hiIv := evalZIv sc.pHi ⟨-segWZ, segWZ⟩
  let c055 : ℤ := 55000000000000000000
  let c089 : ℤ := 89000000000000000000
  -- 向上取整覆盖 `-(7*l)/10`（当 `l < 0` 时 `-7*l > 0`）
  let linCeil : ℤ := 30000000000000000000 + cdivBy (-7 * l) 10
  (c055 ≤ loIv.lo) && (linCeil ≤ loIv.lo) && (hiIv.hi ≤ c089) && (0 ≤ segWZ)

def segsTubeOk : Bool :=
  (segs.length == 16) && segs.all checkSegTubeBool

set_option maxRecDepth 4096 in
private lemma segTube_0 : checkSegTubeBool (segs[0]'(by decide)) = true := by decide
set_option maxRecDepth 4096 in
private lemma segTube_1 : checkSegTubeBool (segs[1]'(by decide)) = true := by decide
set_option maxRecDepth 4096 in
private lemma segTube_2 : checkSegTubeBool (segs[2]'(by decide)) = true := by decide
set_option maxRecDepth 4096 in
private lemma segTube_3 : checkSegTubeBool (segs[3]'(by decide)) = true := by decide
set_option maxRecDepth 4096 in
private lemma segTube_4 : checkSegTubeBool (segs[4]'(by decide)) = true := by decide
set_option maxRecDepth 4096 in
private lemma segTube_5 : checkSegTubeBool (segs[5]'(by decide)) = true := by decide
set_option maxRecDepth 4096 in
private lemma segTube_6 : checkSegTubeBool (segs[6]'(by decide)) = true := by decide
set_option maxRecDepth 4096 in
private lemma segTube_7 : checkSegTubeBool (segs[7]'(by decide)) = true := by decide
set_option maxRecDepth 4096 in
private lemma segTube_8 : checkSegTubeBool (segs[8]'(by decide)) = true := by decide
set_option maxRecDepth 4096 in
private lemma segTube_9 : checkSegTubeBool (segs[9]'(by decide)) = true := by decide
set_option maxRecDepth 4096 in
private lemma segTube_10 : checkSegTubeBool (segs[10]'(by decide)) = true := by decide
set_option maxRecDepth 4096 in
private lemma segTube_11 : checkSegTubeBool (segs[11]'(by decide)) = true := by decide
set_option maxRecDepth 4096 in
private lemma segTube_12 : checkSegTubeBool (segs[12]'(by decide)) = true := by decide
set_option maxRecDepth 4096 in
private lemma segTube_13 : checkSegTubeBool (segs[13]'(by decide)) = true := by decide
set_option maxRecDepth 4096 in
private lemma segTube_14 : checkSegTubeBool (segs[14]'(by decide)) = true := by decide
set_option maxRecDepth 4096 in
private lemma segTube_15 : checkSegTubeBool (segs[15]'(by decide)) = true := by decide

theorem all_segs_in_tube : ∀ (i : ℕ) (sc : SegCert), segs[i]? = some sc → checkSegTubeBool sc = true := by
  intro i sc hsc
  have hlen : segs.length = 16 := by rfl
  have hi : i < 16 := by
    have : i < segs.length := by
      by_contra hge; push Not at hge
      rw [List.getElem?_eq_none hge] at hsc; cases hsc
    omega
  interval_cases i
  · rw [List.getElem?_eq_getElem (by decide)] at hsc; cases hsc; exact segTube_0
  · rw [List.getElem?_eq_getElem (by decide)] at hsc; cases hsc; exact segTube_1
  · rw [List.getElem?_eq_getElem (by decide)] at hsc; cases hsc; exact segTube_2
  · rw [List.getElem?_eq_getElem (by decide)] at hsc; cases hsc; exact segTube_3
  · rw [List.getElem?_eq_getElem (by decide)] at hsc; cases hsc; exact segTube_4
  · rw [List.getElem?_eq_getElem (by decide)] at hsc; cases hsc; exact segTube_5
  · rw [List.getElem?_eq_getElem (by decide)] at hsc; cases hsc; exact segTube_6
  · rw [List.getElem?_eq_getElem (by decide)] at hsc; cases hsc; exact segTube_7
  · rw [List.getElem?_eq_getElem (by decide)] at hsc; cases hsc; exact segTube_8
  · rw [List.getElem?_eq_getElem (by decide)] at hsc; cases hsc; exact segTube_9
  · rw [List.getElem?_eq_getElem (by decide)] at hsc; cases hsc; exact segTube_10
  · rw [List.getElem?_eq_getElem (by decide)] at hsc; cases hsc; exact segTube_11
  · rw [List.getElem?_eq_getElem (by decide)] at hsc; cases hsc; exact segTube_12
  · rw [List.getElem?_eq_getElem (by decide)] at hsc; cases hsc; exact segTube_13
  · rw [List.getElem?_eq_getElem (by decide)] at hsc; cases hsc; exact segTube_14
  · rw [List.getElem?_eq_getElem (by decide)] at hsc; cases hsc; exact segTube_15

/-- 16 段区间覆盖整个 `[-X, -0.283]`。 -/
theorem segs_cover_Icc {X g : ℝ} (hX : X ∈ Ioo (0 : ℝ) 1) (hcosX : Real.cos X = X)
    (hg : g ∈ Icc (-X) (-0.283 : ℝ)) :
    ∃ (i : ℕ) (sc : SegCert), segs[i]? = some sc ∧
      ((sc.m - segWZ : ℤ) : ℝ) / SR ≤ g ∧ g ≤ ((sc.m + segWZ : ℤ) : ℝ) / SR := by
  have hXt := DT.Anchored19.dottie_X_tight hX hcosX
  have hchain := DT.Anchored19.segChainOk_true
  simp only [segChainOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hchain
  have hlen : segs.length = 16 := hchain.1.1.1
  have hcover : ∀ (k : ℕ) (hk : k < 16) (sk : SegCert), segs[k]? = some sk →
      g ≤ ((sk.m + segWZ : ℤ) : ℝ) / SR →
      ∃ (i : ℕ) (sc : SegCert), segs[i]? = some sc ∧
        ((sc.m - segWZ : ℤ) : ℝ) / SR ≤ g ∧ g ≤ ((sc.m + segWZ : ℤ) : ℝ) / SR := by
    intro k
    induction k with
    | zero =>
      intro _ s0 hs0 hgle
      have h0c := hchain.1.1.2; rw [hs0] at h0c; dsimp only at h0c
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h0c
      have h1 : ((s0.m - segWZ : ℤ) : ℝ) / SR < ((-XHiZ : ℤ) : ℝ) / SR :=
        div_lt_div_of_pos_right (by exact_mod_cast h0c.1.1.1) SR_pos
      rw [Int.cast_neg, neg_div] at h1
      have hX2 : X ≤ (XHiZ : ℝ) / SR := hXt.2
      exact ⟨0, s0, hs0, by linarith [hg.1], hgle⟩
    | succ k ih =>
      intro hk sk1 hsk1 hgle
      obtain ⟨sk, hsk⟩ : ∃ sk, segs[k]? = some sk :=
        ⟨segs[k]'(by omega), List.getElem?_eq_getElem (by omega)⟩
      by_cases hleft : g ≤ ((sk.m + segWZ : ℤ) : ℝ) / SR
      · exact ih (by omega) sk hsk hleft
      · push Not at hleft
        have hlink := hchain.1.2 k (by omega)
        rw [hsk, hsk1] at hlink; dsimp only at hlink
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hlink
        have hpt : ((sk.m + segWZ : ℤ) : ℝ) / SR = ((sk1.m - segWZ : ℤ) : ℝ) / SR := by
          rw [hlink.1.1]
        exact ⟨k + 1, sk1, hsk1, by linarith, hgle⟩
  obtain ⟨s15, hs15⟩ : ∃ s15, segs[15]? = some s15 :=
    ⟨segs[15]'(by omega), List.getElem?_eq_getElem (by omega)⟩
  have h15c := hchain.2; rw [hs15] at h15c; dsimp only at h15c
  simp only [decide_eq_true_eq] at h15c
  have hs15_ge : (-0.283 : ℝ) ≤ ((s15.m + segWZ : ℤ) : ℝ) / SR := by
    have h1 : ((-28300000000000000000 : ℤ) : ℝ) / SR ≤ ((s15.m + segWZ : ℤ) : ℝ) / SR :=
      div_le_div_of_nonneg_right (by exact_mod_cast h15c) SR_pos.le
    have h2 : ((-28300000000000000000 : ℤ) : ℝ) / SR = (-0.283 : ℝ) := by unfold SR S; norm_num
    linarith
  exact hcover 15 (by omega) s15 hs15 (hg.2.trans hs15_ge)

/-- **免 `barrierP` 自动落管定理**：
    任意满足中央初值与 `odeR` 的解 `x`（在 `Icc (-X) (-0.283)` 上）
    由 `DT.Anchored19.ode_x_tight_enclosure` + `all_segs_in_tube` 自动落入 `DT.admissibleSlice`。 -/
theorem ode_x_mem_admissibleSlice_of_ode {U X x₀ : ℝ} {x : ℝ → ℝ}
    (hU : UIv.mem U)
    (hX : X ∈ Ioo (0 : ℝ) 1) (hcosX : Real.cos X = X)
    (hx₀ : x₀ ∈ Ioo (0.875 : ℝ) 0.879)
    (hx₀_eq : odeK0 U (-X) x₀ = U * Real.sin X - 1)
    (hx_init : x (-X) = x₀)
    (hx_ode : ∀ g ∈ Icc (-X) (-0.283 : ℝ), HasDerivAt x (odeR U g (x g)) g) :
    ∀ g ∈ Icc (-X) (-0.283 : ℝ), x g ∈ admissibleSlice g := by
  intro g hg
  obtain ⟨i, sc, hsc, hlo, hhi⟩ := segs_cover_Icc hX hcosX hg
  have hb := DT.Anchored19.ode_x_tight_enclosure hU hX hcosX hx₀ hx₀_eq hx_init hx_ode i sc hsc g
    ⟨max_le hg.1 hlo, le_min hg.2 hhi⟩
  have hu : (⟨-segWZ, segWZ⟩ : Iv).mem (g - (sc.m : ℝ) / SR) := by
    constructor
    · change ((-segWZ : ℤ) : ℝ) / SR ≤ g - (sc.m : ℝ) / SR
      rw [Int.cast_neg, neg_div]
      rw [Int.cast_sub, sub_div] at hlo
      linarith
    · change g - (sc.m : ℝ) / SR ≤ (segWZ : ℝ) / SR
      rw [Int.cast_add, add_div] at hhi
      linarith
  have hmLo := mem_evalZIv sc.pLo ⟨-segWZ, segWZ⟩ hu
  have hmHi := mem_evalZIv sc.pHi ⟨-segWZ, segWZ⟩ hu
  have hok := all_segs_in_tube i sc hsc
  simp only [checkSegTubeBool, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨h055, hlin⟩, h089⟩, _⟩
  have hlo_055 : (0.55 : ℝ) ≤ x g := by
    have h1 : (55000000000000000000 : ℝ) / SR ≤ ((evalZIv sc.pLo ⟨-segWZ, segWZ⟩).lo : ℝ) / SR :=
      div_le_div_of_nonneg_right (by exact_mod_cast h055) SR_pos.le
    have h2 : (55000000000000000000 : ℝ) / SR = (0.55 : ℝ) := by unfold SR S; norm_num
    linarith [hmLo.1, hb.1]
  have hlo_lin : (0.30 : ℝ) - 0.7 * g ≤ x g := by
    set l : ℤ := sc.m - segWZ
    have h1 : ((30000000000000000000 + cdivBy (-7 * l) 10 : ℤ) : ℝ) / SR ≤
        ((evalZIv sc.pLo ⟨-segWZ, segWZ⟩).lo : ℝ) / SR :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlin) SR_pos.le
    have hcdiv : (-7 * (l : ℝ)) / 10 ≤ ((cdivBy (-7 * l) 10 : ℤ) : ℝ) := by
      have := le_cdivBy (a := -7 * l) (b := 10) (by decide)
      push_cast at this; linarith
    have h2 : (0.30 : ℝ) - 0.7 * ((l : ℝ) / SR) ≤
        ((30000000000000000000 + cdivBy (-7 * l) 10 : ℤ) : ℝ) / SR := by
      rw [Int.cast_add, add_div]
      have hc03 : (30000000000000000000 : ℝ) / SR = 0.30 := by unfold SR S; norm_num
      have hdiv := div_le_div_of_nonneg_right hcdiv SR_pos.le
      have heq : (-7 * (l : ℝ)) / 10 / SR = -(0.7 * ((l : ℝ) / SR)) := by ring
      rw [heq] at hdiv
      linarith
    linarith [hlo, h1, h2, hmLo.1, hb.1]
  have hhi_089 : x g ≤ 0.89 := by
    have h1 : ((evalZIv sc.pHi ⟨-segWZ, segWZ⟩).hi : ℝ) / SR ≤ (89000000000000000000 : ℝ) / SR :=
      div_le_div_of_nonneg_right (by exact_mod_cast h089) SR_pos.le
    have h2 : (89000000000000000000 : ℝ) / SR = (0.89 : ℝ) := by unfold SR S; norm_num
    linarith [hmHi.2, hb.2]
  exact ⟨max_le hlo_055 hlo_lin, hhi_089⟩

private lemma box_a_check_ok : aBoxCheck bBIv aBIv = true := by decide
private lemma box_h_bounds_ok :
    (Iv.add (Iv.sub (Iv.neg gBIv) bBIv) aBIv).lo ≥ hBIv.lo ∧
    (Iv.add (Iv.sub (Iv.neg gBIv) bBIv) aBIv).hi ≤ hBIv.hi := by decide

/-- `(g, b) ∈ gBIv × bBIv ⇒ hOf g b ∈ hBIv ⊆ [-0.40, -0.39]`。 -/
theorem hOf_mem_Icc_of_box {g b : ℝ} (hg : gBIv.mem g) (hb : bBIv.mem b) :
    hOf g b ∈ Icc (-0.40 : ℝ) (-0.39 : ℝ) := by
  have haok := box_a_check_ok
  simp only [aBoxCheck, Bool.and_eq_true, decide_eq_true_eq] at haok
  rcases haok with ⟨⟨⟨⟨⟨hb1, hb2⟩, ha1⟩, ha2⟩, hlo⟩, hhi⟩
  have ha : aBIv.mem (switchA b) := by
    refine DT.Anchored19.switchA_mem_iv hb ⟨?_, ?_⟩ ⟨ha1, ?_⟩ (by decide) hlo hhi
    · exact le_trans (by unfold SR S; norm_num : (0.70 : ℝ) ≤ (70000000000000000000 : ℝ) / SR)
        (div_le_div_of_nonneg_right (by exact_mod_cast hb1) SR_pos.le)
    · exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hb2) SR_pos.le)
        (by unfold SR S; norm_num : (72000000000000000000 : ℝ) / SR ≤ (0.72 : ℝ))
    · have : (0.5 : ℝ) = (50000000000000000000 : ℝ) / SR := by unfold SR S; norm_num
      rw [this]
      exact div_le_div_of_nonneg_right (by exact_mod_cast ha2) SR_pos.le
  have hh_raw := Iv.mem_add (Iv.mem_sub (Iv.mem_neg hg) hb) ha
  have hh : hBIv.mem (hOf g b) := Iv.mem_mono hh_raw box_h_bounds_ok.1 box_h_bounds_ok.2
  exact ⟨le_trans (by unfold hBIv SR S; norm_num : (-0.40 : ℝ) ≤ (hBIv.lo : ℝ) / SR) hh.1,
         le_trans hh.2 (by unfold hBIv SR S; norm_num : (hBIv.hi : ℝ) / SR ≤ (-0.39 : ℝ))⟩

theorem g_mem_Icc_of_box {g : ℝ} (hg : gBIv.mem g) :
    g ∈ Icc (-0.40 : ℝ) (-0.283 : ℝ) :=
  ⟨le_trans (by unfold gBIv GGZ RBOXZ SR S; norm_num : (-0.40 : ℝ) ≤ (gBIv.lo : ℝ) / SR) hg.1,
   le_trans hg.2 (by unfold gBIv GGZ RBOXZ SR S; norm_num : (gBIv.hi : ℝ) / SR ≤ (-0.283 : ℝ))⟩

/-- 同一点 `(g, hOf g b)` 处函数值相等 ⇒ `mgFn, mbFn, mggFn, mgbFn, mbbFn` 全部相等。 -/
theorem m_fns_congr_at {U g b : ℝ} {x₁ x₂ : ℝ → ℝ}
    (hg : x₁ g = x₂ g) (hh : x₁ (hOf g b) = x₂ (hOf g b)) :
    mgFn U x₁ g b = mgFn U x₂ g b ∧
    mbFn U x₁ g b = mbFn U x₂ g b ∧
    mggFn U x₁ g b = mggFn U x₂ g b ∧
    mgbFn U x₁ g b = mgbFn U x₂ g b ∧
    mbbFn U x₁ g b = mbbFn U x₂ g b := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold mgFn; dsimp only; rw [hg, hh]
  · unfold mbFn; dsimp only; rw [hg, hh]
  · unfold mggFn; dsimp only; rw [hg, hh]
  · unfold mgbFn; dsimp only; rw [hg, hh]
  · unfold mbbFn; dsimp only; rw [hg, hh]

/-- **根表核心转移定理**：只要 `EqOn x₁ x₂ (Icc (-0.40) (-0.283))`，
    `rootTableCore` 的全部合取项（零点、盒内唯一性、紧根包围、Hessian `good(Hess, 0.0005)`、
    `#49` 参数包围 `aTIv, hTIv, xgTIv, xhTIv`）原封不动转移。 -/
theorem rootTableCore_transfer_of_eqOn {U g_star b_star : ℝ} {x₁ x₂ : ℝ → ℝ}
    (heq : EqOn x₁ x₂ (Icc (-0.40 : ℝ) (-0.283 : ℝ)))
    (hcore : rootTableCore U x₁ g_star b_star) :
    rootTableCore U x₂ g_star b_star := by
  rcases hcore with ⟨hgS, hbS, hmgS, hmbS, huniq, hgT, hbT, hhess, haT, hhT, hxgT, hxhT⟩
  have hcongr_box : ∀ g b : ℝ, gBIv.mem g → bBIv.mem b →
      mgFn U x₁ g b = mgFn U x₂ g b ∧
      mbFn U x₁ g b = mbFn U x₂ g b ∧
      mggFn U x₁ g b = mggFn U x₂ g b ∧
      mgbFn U x₁ g b = mgbFn U x₂ g b ∧
      mbbFn U x₁ g b = mbbFn U x₂ g b := fun g b hg hb => by
    have hh_mem := hOf_mem_Icc_of_box hg hb
    exact m_fns_congr_at (heq (g_mem_Icc_of_box hg)) (heq ⟨hh_mem.1, by linarith [hh_mem.2]⟩)
  have hS := hcongr_box g_star b_star hgS hbS
  have hS_g := heq (g_mem_Icc_of_box hgS)
  have hS_h := heq (by have hh := hOf_mem_Icc_of_box hgS hbS; exact ⟨hh.1, by linarith [hh.2]⟩)
  refine ⟨hgS, hbS, hS.1 ▸ hmgS, hS.2.1 ▸ hmbS, ?_, hgT, hbT, ?_, haT, hhT, hS_g ▸ hxgT, hS_h ▸ hxhT⟩
  · intro g b hg hb hmg hmb
    have hc := hcongr_box g b hg hb
    exact huniq g b hg hb (hc.1.symm ▸ hmg) (hc.2.1.symm ▸ hmb)
  · intro g b hg hb
    have hc := hcongr_box g b hg hb
    have hh := hhess g b hg hb
    rwa [hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2] at hh

end
end DT.Transfer19
