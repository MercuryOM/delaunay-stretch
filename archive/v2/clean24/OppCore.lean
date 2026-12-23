import Lead
-- Adapted from Lean18Q. The bound is on the chosen prefix only.
open Real Filter Topology DT.Ladder DT.Lean15K DT.Lean16E DT.Lean17E DT.Lean18Q
namespace DT.Turn
noncomputable section
structure OppData (D : ℝ) (xs : List Step) where
  q₀ : Sites
  d₀ : DiskData (pole 0) q₀
  hsp₀ : SplitGate q₀
  hL₀ : d₀.leftX = 0
  midPre : List Step
  p_in : Sites
  g_mid : Sites
  p_out : Sites
  post : List Step
  hpin_split : SplitGate p_in
  hmid_split : SplitGate g_mid
  hpout_split : SplitGate p_out
  d₁ : DiskData p_in g_mid
  d₂ : DiskData g_mid p_out
  pre : Lead d₀.x q₀ midPre p_in d₁.x
  hd₁_lt_d₂ : d₁.x < d₂.x
  hpin_lt_mid : atX p_in < atX g_mid
  hmid_lt_pout : atX g_mid < atX p_out
  htail_post : StrictTail d₂.x p_out post D
  h1_t : d₁.cost.rail true = 0
  h1_f : 0 < d₁.cost.rail false
  h2_t : 0 < d₂.cost.rail true
  h2_f : d₂.cost.rail false = 0
  hg_mid : toll g_mid = 2
  hxs_eq : xs = d₀.cost :: (midPre ++ [d₁.cost, d₂.cost] ++ post)

theorem buildOpp {ρ D : ℝ} {xs : List Step}
    (S : OppData D xs)
    (hρ : π / 2 < ρ)
    (hD : 0 < D)
    -- 平衡标签条件（`advance` 在 `d₁`、`d₂` 未裁剪且中门严格松弛；由 P 组在极值链上供应）
    (hbal_unclip₁ :
      let p := finish (S.d₀.cost :: S.midPre) (flat 0)
      let ℓ_in := (p true - p false) / 2
      let ℓ := ℓ_in - S.d₁.cost.rail false / 2
      |ℓ| < 1)
    (hℓ_in₁_le :
      let p := finish (S.d₀.cost :: S.midPre) (flat 0)
      |(p true - p false) / 2| ≤ toll S.p_in / 2)
    (hℓ_out₂_le :
      let p := finish (S.d₀.cost :: S.midPre) (flat 0)
      let ℓ_in := (p true - p false) / 2
      let ℓ := ℓ_in - S.d₁.cost.rail false / 2
      |ℓ + S.d₂.cost.rail true / 2| ≤ toll S.p_out / 2) :
    ∃ C : OppositeContactChain ρ,
      C.xs₀ = xs ∧ C.G.D = D ∧ C.S₀ = price xs ∧
      C.pre = S.d₀.cost :: S.midPre ∧ C.post = S.post ∧
      (C.midPreChain.isNone ↔ S.midPre = []) := by
  classical
  -- 提取真实几何参数
  have hgeom := opp_contact_geom_from_disks S.d₁ S.d₂ S.hpin_split S.hmid_split S.hpout_split
    S.h1_t S.h1_f S.h2_t S.h2_f S.hg_mid
  dsimp only at hgeom
  obtain ⟨⟨hφ_lo, hφ_hi⟩, ⟨ha₁_0, hm₁_0, ham₁_pi⟩, ⟨ha₂_0, hm₂_0, ham₂_pi⟩,
    hr₁_eq, hr₂_eq, hcross1, hcross2, hP1_on, hP2_on, hP1_above, hP2_below,
    hpin_t, hpin_f, hpout_t, hpout_f, hs1_eq, hs2_eq, htoll_in, htoll_out⟩ := hgeom
  set O₁ : ℝ × ℝ := (S.d₁.x, -S.d₁.r * cos S.d₁.a)
  set O₂ : ℝ × ℝ := (S.d₂.x, -S.d₂.r * cos S.d₂.a)
  set φ : ℝ := (S.d₁.v false - S.d₁.v true) / 2
  set Mg : ℝ × ℝ := ((S.g_mid true 0 + S.g_mid false 0) / 2, (S.g_mid true 1 + S.g_mid false 1) / 2)
  set a₁ : ℝ := (π - (S.d₁.v true + S.d₁.v false)) / 2
  set m₁ : ℝ := (S.d₁.v false - S.d₁.u false) / 2
  set a₂ : ℝ := (π + (S.d₂.u true + S.d₂.u false)) / 2
  set m₂ : ℝ := (S.d₂.v true - S.d₂.u true) / 2
  -- 提取后缀 `OpenChain`
  obtain ⟨postC, hpost_cx, hpost_cr, hpost_last⟩ := strictTail_to_openChain S.htail_post S.hpout_split
  -- 用根轴单调性证明 `0 ≤ L₁` 与 `R₂ ≤ D`
  have hL₁_gt : 0 < S.d₁.leftX := by
    rw [← S.hL₀]
    exact Lead.monotone S.d₀ S.d₁ S.pre S.hsp₀
  have hL₁_nn : 0 ≤ O₁.1 - Real.sqrt ((1 / sin a₁) ^ 2 - O₁.2 ^ 2) := by
    have hsq : (1 / sin a₁) ^ 2 - O₁.2 ^ 2 = (S.d₁.r * sin S.d₁.a) ^ 2 := by
      rw [← hr₁_eq]; dsimp only [O₁]
      linear_combination -(S.d₁.r ^ 2) * Real.sin_sq_add_cos_sq S.d₁.a
    obtain ⟨hr₁, ha0₁, ha1₁⟩ := strict_disk_nondeg_of_stop S.d₁ S.hmid_split
    rw [hsq, Real.sqrt_sq (mul_nonneg hr₁.le (sin_nonneg_of_nonneg_of_le_pi ha0₁.le ha1₁.le))]
    exact hL₁_gt.le
  have hR₂_lt : S.d₂.rightX < D :=
    rightX_lt_of_openChain S.d₂ postC rfl S.hpout_split hpost_cx
  have hR₂_le : O₂.1 + Real.sqrt ((1 / sin a₂) ^ 2 - O₂.2 ^ 2) ≤ D := by
    have hsq : (1 / sin a₂) ^ 2 - O₂.2 ^ 2 = (S.d₂.r * sin S.d₂.a) ^ 2 := by
      rw [← hr₂_eq]; dsimp only [O₂]
      linear_combination -(S.d₂.r ^ 2) * Real.sin_sq_add_cos_sq S.d₂.a
    obtain ⟨hr₂, ha0₂, ha1₂⟩ := strict_disk_nondeg_of_start S.d₂ S.hmid_split
    rw [hsq, Real.sqrt_sq (mul_nonneg hr₂.le (sin_nonneg_of_nonneg_of_le_pi ha0₂.le ha1₂.le))]
    exact hR₂_lt.le
  -- 标签定义与平衡方程
  set p := finish (S.d₀.cost :: S.midPre) (flat 0)
  set S_pre : ℝ := (p true + p false) / 2
  set ℓ_in₁ : ℝ := (p true - p false) / 2
  set ℓ : ℝ := ℓ_in₁ - (1 / sin a₁) * m₁
  set ℓ_out₂ : ℝ := ℓ + (1 / sin a₂) * m₂
  have hM1 : (1 / sin a₁) * m₁ = S.d₁.cost.rail false / 2 := by
    rw [hs1_eq]; simp only [Bool.false_eq_true, ite_false]; ring
  have hM2 : (1 / sin a₂) * m₂ = S.d₂.cost.rail true / 2 := by
    rw [hs2_eq]; simp only [ite_true]; ring
  let G : GeomOppositeContacts ρ :=
    { D := D, φ := φ, Mg := Mg
      a₁ := a₁, m₁ := m₁, O₁ := O₁, ℓ := ℓ, ℓ_in₁ := ℓ_in₁
      a₂ := a₂, m₂ := m₂, O₂ := O₂, ℓ_out₂ := ℓ_out₂
      hD := hD, hρ := hρ, hφ_lo := hφ_lo, hφ_hi := hφ_hi
      ha₁ := ha₁_0, hm₁ := hm₁_0, ham₁ := ham₁_pi
      ha₂ := ha₂_0, hm₂ := hm₂_0, ham₂ := ham₂_pi
      hP₁_on := hP1_on, hP₂_on := hP2_on
      hO₁_cross := hcross1, hO₂_cross := hcross2
      hP₁_above := hP1_above, hP₂_below := hP2_below
      hL₁_nn := hL₁_nn, hR₂_le := hR₂_le
      hℓ_slack := by dsimp only [ℓ]; rw [hM1]; exact hbal_unclip₁
      hℓ_in₁ := by have := hℓ_in₁_le; rw [htoll_in] at this; linarith
      hℓ_out₂ := by
        have := hℓ_out₂_le; rw [htoll_out] at this
        dsimp only [ℓ_out₂, ℓ]; rw [hM1, hM2]; linarith
      hbal₁_eq := by dsimp only [ℓ]; ring
      hbal₂_eq := by dsimp only [ℓ_out₂]; ring }
  -- 构造 `midPreChain : Option (OpenChain S.q₀ S.midPre S.p_in)`
  obtain ⟨mc,hmc_some,hmc_none,hmc_iff⟩ := S.pre.choose S.hsp₀
  have hg_mid_eq : (fun i : Bool => if i then toP G.P₁ else toP G.P₂) = S.g_mid := by
    funext i; cases i
    · change toP (Mg.1 + sin φ, Mg.2 - cos φ) = S.g_mid false
      have hr₂ := (strict_disk_nondeg_of_start S.d₂ S.hmid_split).1
      have heq : S.d₂.v false = S.d₂.u false := by
        have : S.d₂.r * (S.d₂.v false - S.d₂.u false) = 0 := S.h2_f
        linarith [(mul_eq_zero.mp this).resolve_left hr₂.ne']
      rw [← hpout_f, S.d₂.stop false, heq, ← S.d₂.start false]
    · change toP (Mg.1 - sin φ, Mg.2 + cos φ) = S.g_mid true
      have hr₁ := (strict_disk_nondeg_of_stop S.d₁ S.hmid_split).1
      have heq : S.d₁.v true = S.d₁.u true := by
        have : S.d₁.r * (S.d₁.v true - S.d₁.u true) = 0 := S.h1_t
        linarith [(mul_eq_zero.mp this).resolve_left hr₁.ne']
      rw [← hpin_t, S.d₁.start true, ← heq, ← S.d₁.stop true]
  let Cmin : OppositeContactChainMin ρ :=
    { G := G
      q₀ := S.q₀
      d₀ := S.d₀
      hsp₀ := S.hsp₀
      midPre := S.midPre
      p_in := S.p_in
      midPreChain := mc
      post := S.post
      p_out := S.p_out
      postChain := postC
      hpin_true := hpin_t
      hpin_false := hpin_f
      hpout_true := hpout_t
      hpout_false := hpout_f
      hpin_split := S.hpin_split
      hpout_split := S.hpout_split
      hO₁_lt_O₂ := S.hd₁_lt_d₂
      hpost_centers := hpost_cx
      hpost_cross := hpost_cr
      hpin_lt_mid := by rw [hg_mid_eq]; exact S.hpin_lt_mid
      hmid_lt_pout := by rw [hg_mid_eq]; exact S.hmid_lt_pout
      hmid_centers := hmc_some
      hd₀_lt_O₁ := fun _ => S.pre.bound
      hmid_nil := hmc_none
      S_pre := S_pre
      S₀ := price xs
      hpre_lab_t := by dsimp only [S_pre, ℓ_in₁]; ring
      hpre_lab_f := by dsimp only [S_pre, ℓ_in₁]; ring
      hprice₀ := by
        have hxs_r : (S.d₀.cost :: S.midPre) ++
            [⟨fun i => if i then 0 else 2 * (G.r₁ * G.m₁), 2⟩,
             ⟨fun i => if i then 2 * (G.r₂ * G.m₂) else 0, 2 * G.h₂⟩] ++ S.post = xs := by
          have hs1' : (⟨fun i => if i then 0 else 2 * (G.r₁ * G.m₁), 2⟩ : Step) = S.d₁.cost := hs1_eq.symm
          have hs2' : (⟨fun i => if i then 2 * (G.r₂ * G.m₂) else 0, 2 * G.h₂⟩ : Step) = S.d₂.cost := hs2_eq.symm
          rw [hs1', hs2']
          exact S.hxs_eq.symm
        exact congrArg price hxs_r }
  let C := Cmin.toOppositeContactChain
  refine ⟨C, ?_, rfl, rfl, rfl, rfl, hmc_iff⟩
  change (S.d₀.cost :: S.midPre) ++ [⟨fun i => if i then 0 else 2 * ((1 / sin a₁) * m₁), 2⟩,
    ⟨fun i => if i then 2 * ((1 / sin a₂) * m₂) else 0, 2 * (sin (a₂ + m₂) / sin a₂)⟩] ++ S.post = xs
  have hs1' : (⟨fun i => if i then 0 else 2 * ((1 / sin a₁) * m₁), 2⟩ : Step) = S.d₁.cost := hs1_eq.symm
  have hs2' : (⟨fun i => if i then 2 * ((1 / sin a₂) * m₂) else 0, 2 * (sin (a₂ + m₂) / sin a₂)⟩ : Step) = S.d₂.cost := hs2_eq.symm
  rw [hs1', hs2']
  exact S.hxs_eq.symm

/-- 直接接入 `DT.Lean17E.OppositeContactChain.opposite_contacts_chain_max_impossible`：
    任何满足 `OppData`、中门未饱和平衡条件且在同长度 `StrictRun` 族内达到
    尺度不变极大 `price ys ≤ ρ * D`（`price xs = ρ * D`、`π/2 < ρ`）的链均导矛盾。 -/
theorem oppCore {ρ D : ℝ} {xs : List Step}
    (S : OppData D xs)
    (hρ : π / 2 < ρ) (hD : 0 < D)
    (hbal_unclip₁ :
      let p := finish (S.d₀.cost :: S.midPre) (flat 0)
      |((p true - p false) / 2) - S.d₁.cost.rail false / 2| < 1)
    (hℓ_in₁_le :
      let p := finish (S.d₀.cost :: S.midPre) (flat 0)
      |(p true - p false) / 2| ≤ toll S.p_in / 2)
    (hℓ_out₂_le :
      let p := finish (S.d₀.cost :: S.midPre) (flat 0)
      |((p true - p false) / 2) - S.d₁.cost.rail false / 2 + S.d₂.cost.rail true / 2| ≤ toll S.p_out / 2)
    (hS₀ : price xs = ρ * D)
    (hmax : ∀ {D' : ℝ} {ys : List Step},
      0 < D' → StrictRun 0 ys D' → ys.length = xs.length → price ys ≤ ρ * D') :
    False := by
  obtain ⟨C, hxs, hD_eq, hC_S0, _, _, _⟩ :=
    buildOpp S hρ hD hbal_unclip₁ hℓ_in₁_le hℓ_out₂_le
  have hS₀' : C.S₀ = ρ * C.G.D := by rw [hC_S0, hD_eq]; exact hS₀
  exact C.opposite_contacts_chain_max_impossible hS₀' fun hD' hrun hlen =>
    hmax hD' hrun (hlen.trans (congrArg List.length hxs))


#print axioms oppCore
end
end DT.Turn
