import Mixed22

/-!
# Lean23G: 第一段对轨同参数、异轨无支持与剩余端点情形

独立命名空间：`DT.Lean23G`

主要结果：
1. **同参数门恒等式与 `Agrees`**：
   对任意 `g ∈ times p.X`（特别地 `Icc (-p.X) p.G` 与短轨 `Icc p.H p.G`），
   由 `Radial21.labels` 与 `StripData.dist_rail_top_bot` 证明
   `|p.u g - p.v g| = dist (p.s.rail 1 g) (p.s.rail (-1) g)`，
   从而对任意挡点集 `W` 均有双向 `Agrees p.built W`。
2. **通用 `StripData` 异轨半空间引理（`g_q ≤ g_p`）**：
   对任意 `S : StripData`、`σ^2 = 1` 与 `g_p, g_q ∈ Icc S.lo S.hi`、`g_q ≤ g_p`，
   利用轨道切向角范围直接证明 `⟪S.normal σ g_p, S.rail (-σ) g_q - S.rail σ g_p⟫ < 0`
   （零数值证书假设）。
3. **真实轨线 `times p.X` 全域异轨半空间引理（无 `hneg` 假设）**：
   复用 `Radial21.coverage`、`Radial21.frame_ok`、`Anchored19.ode_x_tight_enclosure`
   以及 `Iv.cosMac` / `Iv.sinMacNeg` / `Iv.mem_sqrtWith`，在 16 个窗口上经纯内核
   `decide` / `rfl` 检验轨道与法向包围盒，严格证明对任意 `σ^2 = 1` 与
   `g_p, g_q ∈ times p.X` 都有
   `⟪p.s.normal σ g_p, p.s.rail (-σ) g_q - p.s.rail σ g_p⟫ < 0`。
4. **异轨无 `Support`、`Agrees` 与精确剩余端点情形**：
   调用 `SameStrip.strip_stop_diff_rail` 与 `support_swap`，证明：
   - 对任意 `Icc a b ⊆ times p.X` 及包含两条轨道的任意 `W`，
     只要 `g_p, g_q ∈ Icc a b`、`g_p ≠ g_q` 且至少一点为严格内点，
     就不存在 `Support W (p.s.rail σ_p g_p) (p.s.rail σ_q g_q) s v`（`σ_p * σ_q = -1`），
     并直接推出双向 `Agrees p.built W`。
   - 特化到第一段 `Icc (-p.X) p.G` 与 `W = p.built.K`（并给出轨道属 `p.built.K` 的真实成员证明）。
   - 扩展到短轨 `Icc p.H p.G` 与包含两条短轨的任意 `W`（并特化到 `W = p.built.K`）。
   - 以二分定理精确刻画剩余未覆盖的异轨双端点对：
     第一段为 `(-p.X, p.G)` 与 `(p.G, -p.X)`；短轨为 `(p.H, p.G)` 与 `(p.G, p.H)`。
-/

open Real Set Filter Topology DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open scoped RealInnerProductSpace Classical

namespace DT.Lean23G
noncomputable section

/-! ## 1. 区间包含、轨道隶属与基础辅助引理 -/

/-- 第一段区间 `[-p.X, p.G]` 含于 `times p.X = [-p.X, -0.283]`。 -/
lemma first_sub_times (p : Plan) : Icc (-p.X) p.G ⊆ times p.X :=
  Icc_subset_Icc le_rfl p.pars.hG_icc.2

/-- 短轨区间 `[p.H, p.G]` 含于第一段区间 `[-p.X, p.G]`。 -/
lemma short_sub_first (p : Plan) : Icc p.H p.G ⊆ Icc (-p.X) p.G :=
  Icc_subset_Icc p.pars.hXH le_rfl

/-- 短轨区间 `[p.H, p.G]` 含于 `times p.X`。 -/
lemma short_sub_times (p : Plan) : Icc p.H p.G ⊆ times p.X :=
  (short_sub_first p).trans (first_sub_times p)

/-- 第一段区间 `[-p.X, p.G]` 含于 `[p.s.lo, p.s.hi]`。 -/
lemma first_sub_strip (p : Plan) : Icc (-p.X) p.G ⊆ Icc p.s.lo p.s.hi :=
  fun _ hg => Ioo_subset_Icc_self (valid (first_sub_times p hg))

/-- 短轨区间 `[p.H, p.G]` 含于 `[p.s.lo, p.s.hi]`。 -/
lemma short_sub_strip (p : Plan) : Icc p.H p.G ⊆ Icc p.s.lo p.s.hi :=
  (short_sub_first p).trans (first_sub_strip p)

/-- `p.s.rail 1 g`（`g ∈ [-p.X, p.G]`）真实隶属于 `p.built.K`。 -/
lemma upper_rail_mem_K (p : Plan) {g : ℝ} (hg : g ∈ Icc (-p.X) p.G) :
    p.s.rail 1 g ∈ p.built.K := by
  have hm : (p.s.rail 1 g, p.u g) ∈ p.head :=
    Or.inl (Or.inl (Or.inr ⟨g, hg, rfl⟩))
  exact Or.inl (Or.inl (Or.inl ⟨(p.s.rail 1 g, p.u g), hm, rfl⟩))

/-- `p.s.rail (-1) g`（`g ∈ [-p.X, p.G]`）真实隶属于 `p.built.K`。 -/
lemma lower_rail_mem_K (p : Plan) {g : ℝ} (hg : g ∈ Icc (-p.X) p.G) :
    p.s.rail (-1) g ∈ p.built.K := by
  have hm : (p.s.rail (-1) g, p.v g) ∈ p.head :=
    Or.inl (Or.inr ⟨g, hg, rfl⟩)
  exact Or.inl (Or.inl (Or.inl ⟨(p.s.rail (-1) g, p.v g), hm, rfl⟩))

/-- 统一符号版：`σ^2 = 1` 时 `p.s.rail σ g ∈ p.built.K`。 -/
lemma rail_mem_K (p : Plan) {σ g : ℝ} (hσ : σ ^ 2 = 1) (hg : g ∈ Icc (-p.X) p.G) :
    p.s.rail σ g ∈ p.built.K := by
  rcases mul_eq_zero.mp (show (σ - 1) * (σ + 1) = 0 by nlinarith) with h | h
  · have : σ = 1 := by linarith
    subst this; exact upper_rail_mem_K p hg
  · have : σ = -1 := by linarith
    subst this; exact lower_rail_mem_K p hg

/-- `Support` 对两点对称。 -/
lemma support_symm {W : Set P} {x y : P} {s : ℝ} {v : P}
    (h : Support W x y s v) : Support W y x s v :=
  ⟨h.1, h.2.1, h.2.2.1.symm, fun z hz => h.2.2.1 ▸ h.2.2.2 z hz⟩

/-- 若 `|y.2 - x.2| ≤ dist x.1 y.1`，则对任意挡点集 `W` 均满足 `Agrees p.built W x y`。 -/
lemma agrees_of_label_diff_le_dist (p : Plan) (W : Set P) {x y : Site}
    (h : |y.2 - x.2| ≤ dist x.1 y.1) : Agrees p.built W x y :=
  fun _ _ _ hlt => absurd h (not_le_of_gt hlt)

/-- 若不存在 `Support W x.1 y.1 s v`，则自动满足 `Agrees p.built W x y`。 -/
lemma agrees_of_no_support (p : Plan) (W : Set P) {x y : Site}
    (h : ∀ s v, ¬ Support W x.1 y.1 s v) : Agrees p.built W x y :=
  fun s v hsupp _ => absurd hsupp (h s v)

/-- 符号 `σ^2 = 1` 的两分支分解。 -/
private lemma sq_eq_one_cases {σ : ℝ} (hσ : σ ^ 2 = 1) : σ = 1 ∨ σ = -1 := by
  rcases mul_eq_zero.mp (show (σ - 1) * (σ + 1) = 0 by nlinarith) with h | h
  · exact .inl (by linarith)
  · exact .inr (by linarith)

/-! ## 2. 同参数门标签差恒等式与 `Agrees` -/

/-- 对任意 `g ∈ times p.X`，同参数门标签差精确等于两轨几何距离。 -/
theorem gate_label_diff_eq_dist (p : Plan) {g : ℝ} (hg : g ∈ times p.X) :
    |p.u g - p.v g| = dist (p.s.rail 1 g) (p.s.rail (-1) g) := by
  have hlab := DT.Radial21.labels hg
  have hmem : g ∈ Icc p.s.lo p.s.hi := Ioo_subset_Icc_self (valid hg)
  have hdiff : p.u g - p.v g = 2 * p.s.r g * p.s.x g := by
    have : p.u g - p.v g = 2 * rho p g := by linarith [hlab.1, hlab.2]
    unfold rho at this
    linarith
  have hdist : dist (p.s.rail 1 g) (p.s.rail (-1) g) = 2 * p.s.r g * p.s.x g :=
    p.s.dist_rail_top_bot hmem
  have hnn : 0 ≤ 2 * p.s.r g * p.s.x g := by
    have hr := (p.s.hr_pos g hmem).le
    have hx := (p.s.x_pos hmem).le
    positivity
  rw [hdiff, hdist, abs_of_nonneg hnn]

/-- 第一段 `[-p.X, p.G]` 上的同参数门恒等式。 -/
theorem gate_label_diff_eq_dist_first (p : Plan) {g : ℝ} (hg : g ∈ Icc (-p.X) p.G) :
    |p.u g - p.v g| = dist (p.s.rail 1 g) (p.s.rail (-1) g) :=
  gate_label_diff_eq_dist p (first_sub_times p hg)

/-- 短轨 `[p.H, p.G]` 上的同参数门恒等式。 -/
theorem gate_label_diff_eq_dist_short (p : Plan) {g : ℝ} (hg : g ∈ Icc p.H p.G) :
    |p.u g - p.v g| = dist (p.s.rail 1 g) (p.s.rail (-1) g) :=
  gate_label_diff_eq_dist p (short_sub_times p hg)

/-- 同参数门（上轨对下轨）对任意挡点集 `W` 均满足 `Agrees p.built W`。 -/
theorem agrees_gate_top_bot (p : Plan) (W : Set P) {g : ℝ} (hg : g ∈ times p.X) :
    Agrees p.built W (p.s.rail 1 g, p.u g) (p.s.rail (-1) g, p.v g) := by
  apply agrees_of_label_diff_le_dist p W
  rw [abs_sub_comm]
  exact (gate_label_diff_eq_dist p hg).le

/-- 同参数门（下轨对上轨）对任意挡点集 `W` 均满足 `Agrees p.built W`。 -/
theorem agrees_gate_bot_top (p : Plan) (W : Set P) {g : ℝ} (hg : g ∈ times p.X) :
    Agrees p.built W (p.s.rail (-1) g, p.v g) (p.s.rail 1 g, p.u g) := by
  apply agrees_of_label_diff_le_dist p W
  rw [dist_comm]
  exact (gate_label_diff_eq_dist p hg).le

/-- 第一段 `[-p.X, p.G]` 同参数门对 `p.built.K` 的双向 `Agrees`。 -/
theorem first_agrees_gate (p : Plan) {g : ℝ} (hg : g ∈ Icc (-p.X) p.G) :
    Agrees p.built p.built.K (p.s.rail 1 g, p.u g) (p.s.rail (-1) g, p.v g) ∧
    Agrees p.built p.built.K (p.s.rail (-1) g, p.v g) (p.s.rail 1 g, p.u g) :=
  ⟨agrees_gate_top_bot p p.built.K (first_sub_times p hg),
   agrees_gate_bot_top p p.built.K (first_sub_times p hg)⟩

/-- 短轨 `[p.H, p.G]` 同参数门对任意 `W` 的双向 `Agrees`。 -/
theorem short_agrees_gate (p : Plan) (W : Set P) {g : ℝ} (hg : g ∈ Icc p.H p.G) :
    Agrees p.built W (p.s.rail 1 g, p.u g) (p.s.rail (-1) g, p.v g) ∧
    Agrees p.built W (p.s.rail (-1) g, p.v g) (p.s.rail 1 g, p.u g) :=
  ⟨agrees_gate_top_bot p W (short_sub_times p hg),
   agrees_gate_bot_top p W (short_sub_times p hg)⟩

/-! ## 3. 通用 `StripData` 异轨半空间引理（`g_q ≤ g_p`，纯微积分） -/

/-- 由 `Iv.mem_sinMacPos` 证明 `0.89 < sin 1.12`。 -/
private lemma sin_112_gt_089 : (0.89 : ℝ) < Real.sin (1.12 : ℝ) := by
  let I : Iv := Iv.ofIntScaled (112 * 10 ^ 18)
  have hmem : I.mem (1.12 : ℝ) := by
    have h := Iv.mem_ofIntScaled (112 * 10 ^ 18 : ℤ)
    have heq : ((112 * 10 ^ 18 : ℤ) : ℝ) / SR = (1.12 : ℝ) := by
      unfold SR S; norm_num
    rwa [heq] at h
  have hsin := Iv.mem_sinMacPos (by norm_num : (0 : ℝ) ≤ 1.12) hmem
  have hlo : (89 * 10 ^ 18 : ℤ) < (Iv.sinMacPos I).lo := by decide
  have hloR : (0.89 : ℝ) < ((Iv.sinMacPos I).lo : ℝ) / SR := by
    have := div_lt_div_of_pos_right (by exact_mod_cast hlo : ((89 * 10 ^ 18 : ℤ) : ℝ) < ((Iv.sinMacPos I).lo : ℝ)) SR_pos
    have heq : ((89 * 10 ^ 18 : ℤ) : ℝ) / SR = (0.89 : ℝ) := by unfold SR S; norm_num
    rwa [heq] at this
  exact lt_of_lt_of_le hloR hsin.1

/-- 若 `x < 0.89`，则 `arcsin x < 1.12`。 -/
private lemma arcsin_lt_112 {x : ℝ} (hx : x < 0.89) : Real.arcsin x < 1.12 := by
  by_contra hle
  push Not at hle
  have h1 : (1.12 : ℝ) ∈ Icc (-(π / 2)) (π / 2) := by
    constructor <;> linarith [Real.pi_gt_three]
  have h2 : Real.arcsin x ∈ Icc (-(π / 2)) (π / 2) :=
    ⟨Real.neg_pi_div_two_le_arcsin x, Real.arcsin_le_pi_div_two x⟩
  have hmono : Real.sin 1.12 ≤ Real.sin (Real.arcsin x) :=
    Real.strictMonoOn_sin.monotoneOn h1 h2 hle
  have hsin_x : Real.sin (Real.arcsin x) ≤ x := by
    by_cases hx_lo : -1 ≤ x
    · exact (Real.sin_arcsin hx_lo (by linarith)).le
    · rw [Real.arcsin_of_le_neg_one (by linarith), Real.sin_neg, Real.sin_pi_div_two] at hmono
      linarith [sin_112_gt_089]
  linarith [sin_112_gt_089]

/-- 同参数时异轨法向内积恒为 `-2 * r(g) * x(g)^2 < 0`。 -/
lemma inner_normal_diff_rail_self (S : StripData) {σ g : ℝ} (hσ : σ ^ 2 = 1)
    (hg : g ∈ Icc S.lo S.hi) :
    ⟪S.normal σ g, S.rail (-σ) g - S.rail σ g⟫ = -2 * S.r g * (S.x g) ^ 2 := by
  have hsub : S.rail (-σ) g - S.rail σ g =
      S.r g • (S.normal (-σ) g - S.normal σ g) := by
    unfold StripData.rail; module
  rw [hsub, real_inner_smul_right, inner_sub_right, StripData.normal, StripData.normal,
    inner_eVec_eVec, inner_eVec_eVec]
  have hself : S.normalAngle σ g - S.normalAngle σ g = 0 := sub_self _
  have hdiff : S.normalAngle σ g - S.normalAngle (-σ) g = 2 * σ * S.angle g := by
    unfold StripData.normalAngle; ring
  rw [hself, Real.cos_zero, hdiff]
  have hcos : Real.cos (2 * σ * S.angle g) = Real.cos (2 * S.angle g) := by
    rcases sq_eq_one_cases hσ with rfl | rfl
    · simp
    · rw [show 2 * (-1 : ℝ) * S.angle g = -(2 * S.angle g) by ring, Real.cos_neg]
  rw [hcos, Real.cos_two_mul', S.sin_angle hg, S.cos_angle hg, S.c_sq hg]
  ring

/-- 通用 `StripData` 异轨半空间引理（`g_q ≤ g_p`）：无任何额外假设。 -/
theorem strip_inner_normal_diff_rail_neg_of_le (S : StripData) {σ g_p g_q : ℝ}
    (hσ : σ ^ 2 = 1) (hp : g_p ∈ Icc S.lo S.hi) (hq : g_q ∈ Icc S.lo S.hi)
    (hle : g_q ≤ g_p) :
    ⟪S.normal σ g_p, S.rail (-σ) g_q - S.rail σ g_p⟫ < 0 := by
  let f : ℝ → ℝ := fun t => ⟪S.normal σ g_p, S.rail (-σ) t - S.rail σ g_p⟫
  have hσ_neg : (-σ) ^ 2 = 1 := by simpa [neg_sq] using hσ
  have hd : ∀ t ∈ Icc S.lo S.hi, HasDerivAt f
      (S.speed (-σ) t * ⟪S.normal σ g_p, S.tangent (-σ) t⟫) t := by
    intro t ht
    have h := (hasDerivAt_const t (S.normal σ g_p)).inner ℝ
      ((S.hasDerivAt_rail hσ_neg ht).sub_const (S.rail σ g_p))
    simpa [f, inner_zero_left, zero_add, real_inner_smul_right] using h
  have hpos : ∀ t ∈ Icc S.lo S.hi,
      0 < S.speed (-σ) t * ⟪S.normal σ g_p, S.tangent (-σ) t⟫ := by
    intro t ht
    refine mul_pos (S.speed_pos hσ_neg ht) ?_
    have hdot : ⟪S.normal σ g_p, S.tangent (-σ) t⟫ =
        Real.sin (σ * (g_p - t) + S.angle g_p + S.angle t) := by
      rw [real_inner_comm, StripData.tangent, railTangent, real_inner_smul_left,
        StripData.normal, inner_rot90_eVec]
      rcases sq_eq_one_cases hσ with rfl | rfl
      · have harg : t + -1 * Real.arcsin (S.x t) - S.normalAngle 1 g_p =
            -(1 * (g_p - t) + S.angle g_p + S.angle t) := by
          unfold StripData.normalAngle StripData.angle; ring
        rw [harg, Real.sin_neg]; ring
      · have harg : t + -(-1) * Real.arcsin (S.x t) - S.normalAngle (-1) g_p =
            (-1) * (g_p - t) + S.angle g_p + S.angle t := by
          unfold StripData.normalAngle StripData.angle; ring
        rw [harg]; ring
    rw [hdot]
    have hap_lo : 0.55 < S.angle g_p := (arcsin_bounds_of_strip (S.hx_lo _ hp) (S.hx_hi _ hp)).1
    have hat_lo : 0.55 < S.angle t := (arcsin_bounds_of_strip (S.hx_lo _ ht) (S.hx_hi _ ht)).1
    have hap_hi : S.angle g_p < 1.12 := arcsin_lt_112 (S.hx_hi _ hp)
    have hat_hi : S.angle t < 1.12 := arcsin_lt_112 (S.hx_hi _ ht)
    have hd_abs : |g_p - t| < 0.46 := S.abs_sub_lt_width hp ht
    have hσ_abs : |σ| = 1 := by
      rcases sq_eq_one_cases hσ with rfl | rfl <;> simp
    have hσd : |σ * (g_p - t)| < 0.46 := by rw [abs_mul, hσ_abs, one_mul]; exact hd_abs
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hσd
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_gt_three])
  have hmono : MonotoneOn f (Icc S.lo S.hi) :=
    monotoneOn_of_deriv_nonneg (convex_Icc S.lo S.hi)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (by rw [interior_Icc]
          exact fun t ht => (hd t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
      (by rw [interior_Icc]
          intro t ht
          rw [(hd t (Ioo_subset_Icc_self ht)).deriv]
          exact (hpos t (Ioo_subset_Icc_self ht)).le)
  have hfg : f g_q ≤ f g_p := hmono hq hp hle
  have hfp : f g_p < 0 := by
    change ⟪S.normal σ g_p, S.rail (-σ) g_p - S.rail σ g_p⟫ < 0
    rw [inner_normal_diff_rail_self S hσ hp]
    have hr := S.hr_pos g_p hp
    have hx := S.x_pos hp
    have hprod : 0 < S.r g_p * (S.x g_p) ^ 2 := mul_pos hr (sq_pos_of_pos hx)
    linarith
  exact lt_of_le_of_lt hfg hfp

/-! ## 4. `times p.X` 全域 16 窗口异轨半空间验证（无 `hneg` 假设） -/

/-- `Eval` 窗口区间 `[m - segWZ, m + segWZ]`（缩放 `SR = 10^20`）。 -/
private def winZ (i : ℕ) : Iv :=
  ⟨(readSeg i).m - segWZ, (readSeg i).m + segWZ⟩

/-- 窗口相对位移区间 `[-segWZ, segWZ]`。 -/
private def winU : Iv := ⟨-segWZ, segWZ⟩

/-- 按 `10^-3` 缩放的 `c = √(1 - x^2)` 保守整数界（覆盖 16 段全窗）。 -/
private def cPairs : List (Nat × Nat) :=
  [(474, 525), (512, 559), (546, 590), (576, 618),
   (604, 644), (630, 667), (654, 689), (676, 710),
   (697, 729), (716, 748), (734, 764), (751, 780),
   (767, 795), (782, 809), (796, 822), (809, 835)]

private def cPair (i : ℕ) : Nat × Nat :=
  let (a, b) := cPairs.getD i (0, 1000)
  (a * 10 ^ 17, b * 10 ^ 17)

private def scaled (q : ℤ) : ℤ := q * 10 ^ 18 -- 百分位 `q / 100`

/-- 单窗 `Bool` 检查器：验证 `c` 平方界及轨道/法向全局粗包围。 -/
private def checkWin (i : ℕ) : Bool :=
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
  decide (0 ≤ oneSub.lo) &&
  decide ((sw.1 : ℤ) * (sw.1 : ℤ) ≤ oneSub.lo * S) &&
  decide (oneSub.hi * S ≤ (sw.2 : ℤ) * (sw.2 : ℤ)) &&
  decide (scaled 95 ≤ p1x.lo) && decide (p1x.hi ≤ scaled 107) &&
  decide (scaled (-11) ≤ p1y.lo) && decide (p1y.hi ≤ scaled 11) &&
  decide (scaled (-2) ≤ pm1x.lo) && decide (pm1x.hi ≤ scaled 84) &&
  decide (scaled (-106) ≤ pm1y.lo) && decide (pm1y.hi ≤ scaled (-81)) &&
  decide (scaled 89 ≤ n1x.lo) && decide (n1x.hi ≤ scaled 101) &&
  decide (scaled 23 ≤ n1y.lo) && decide (n1y.hi ≤ scaled 37) &&
  decide (nm1x.hi ≤ scaled 65) &&
  decide (nm1y.hi ≤ scaled (-75)) &&
  decide (nm1x.hi ≤ scaled 43 ∨ scaled 62 ≤ pm1x.lo)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem checkWin_ok {i : ℕ} (hi : i < 16) : checkWin i = true := by
  interval_cases i <;> rfl

/-- `times p.X` 上两轨与外法向的全局粗包围（足够一次 `nlinarith` 证负）。 -/
private structure GlobalStripBox (p : Plan) (z : ℝ) : Prop where
  p1x_lo : 0.95 ≤ p.s.rail 1 z 0
  p1x_hi : p.s.rail 1 z 0 ≤ 1.07
  p1y_lo : -0.11 ≤ p.s.rail 1 z 1
  p1y_hi : p.s.rail 1 z 1 ≤ 0.11
  pm1x_lo : -0.02 ≤ p.s.rail (-1) z 0
  pm1x_hi : p.s.rail (-1) z 0 ≤ 0.84
  pm1y_lo : -1.06 ≤ p.s.rail (-1) z 1
  pm1y_hi : p.s.rail (-1) z 1 ≤ -0.81
  n1x_lo : 0.89 ≤ p.s.normal 1 z 0
  n1x_hi : p.s.normal 1 z 0 ≤ 1.01
  n1y_lo : 0.23 ≤ p.s.normal 1 z 1
  n1y_hi : p.s.normal 1 z 1 ≤ 0.37
  nm1x_hi : p.s.normal (-1) z 0 ≤ 0.65
  nm1y_hi : p.s.normal (-1) z 1 ≤ -0.75
  split : p.s.normal (-1) z 0 ≤ 0.43 ∨ 0.62 ≤ p.s.rail (-1) z 0

private lemma scaled_div_SR (q : ℤ) : ((scaled q : ℤ) : ℝ) / SR = (q : ℝ) / 100 := by
  unfold scaled SR S; push_cast; ring

/-- 从 `Radial21.frame_ok` 与 `ode_x_tight_enclosure` 推出 `times p.X` 全域 `GlobalStripBox`。 -/
private lemma global_strip_box (p : Plan) {z : ℝ} (hz : z ∈ times p.X) :
    GlobalStripBox p z := by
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
  have hchk := checkWin_ok hi
  simp only [checkWin, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩,
      h15⟩, h16⟩, h17⟩, h18⟩
  have hone : (Iv.ofIntScaled S).mem (1 : ℝ) := by
    have heq : (S : ℝ) / SR = 1 := div_self SR_ne
    exact ⟨by change (S : ℝ) / SR ≤ 1; linarith, by change 1 ≤ (S : ℝ) / SR; linarith⟩
  have hsub_mem := Iv.mem_sub hone (Iv.mem_sq hxI)
  have hcI_raw := Iv.mem_sqrtWith (cPair i) h1 h2 h3 hsub_mem
  have hcI : (⟨(cPair i).1, (cPair i).2⟩ : Iv).mem (p.s.c z) := by
    simpa [StripData.c] using hcI_raw
  have hco := Iv.mem_cosMac hmem_z
  have hsi := Iv.mem_sinMacNeg (by linarith [hz.2]) hmem_z
  have hvalid : z ∈ Icc p.s.lo p.s.hi := Ioo_subset_Icc_self (valid hz)
  have hlab_mid := (center hz)
  -- Rail coordinate identities via Mx, My, rho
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
  have lo_of {I : Iv} {x : ℝ} {q : ℤ} (hm : I.mem x) (hq : scaled q ≤ I.lo) :
      (q : ℝ) / 100 ≤ x := by
    have := div_le_div_of_nonneg_right (by exact_mod_cast hq : ((scaled q : ℤ) : ℝ) ≤ (I.lo : ℝ)) SR_pos.le
    rw [scaled_div_SR] at this
    exact this.trans hm.1
  have hi_of {I : Iv} {x : ℝ} {q : ℤ} (hm : I.mem x) (hq : I.hi ≤ scaled q) :
      x ≤ (q : ℝ) / 100 := by
    have := div_le_div_of_nonneg_right (by exact_mod_cast hq : (I.hi : ℝ) ≤ ((scaled q : ℤ) : ℝ)) SR_pos.le
    rw [scaled_div_SR] at this
    exact hm.2.trans this
  refine ⟨by linarith [lo_of hp1x_m h4], by linarith [hi_of hp1x_m h5],
    by linarith [lo_of hp1y_m h6], by linarith [hi_of hp1y_m h7],
    by linarith [lo_of hpm1x_m h8], by linarith [hi_of hpm1x_m h9],
    by linarith [lo_of hpm1y_m h10], by linarith [hi_of hpm1y_m h11],
    by linarith [lo_of hn1x_m h12], by linarith [hi_of hn1x_m h13],
    by linarith [lo_of hn1y_m h14], by linarith [hi_of hn1y_m h15],
    by linarith [hi_of hnm1x_m h16], by linarith [hi_of hnm1y_m h17], ?_⟩
  rcases h18 with h18a | h18b
  · exact .inl (by linarith [hi_of hnm1x_m h18a])
  · exact .inr (by linarith [lo_of hpm1x_m h18b])

/-- 真实轨线 `times p.X` 上任意异轨点对的法向半空间严格负不等式（无需额外假设 `hneg`）。 -/
theorem plan_inner_normal_diff_rail_neg (p : Plan) {σ g_p g_q : ℝ}
    (hσ : σ ^ 2 = 1) (hp : g_p ∈ times p.X) (hq : g_q ∈ times p.X) :
    ⟪p.s.normal σ g_p, p.s.rail (-σ) g_q - p.s.rail σ g_p⟫ < 0 := by
  have bp := global_strip_box p hp
  have bq := global_strip_box p hq
  rcases sq_eq_one_cases hσ with rfl | rfl
  · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, star_trivial]
    nlinarith [bp.n1x_lo, bp.n1y_lo, bp.p1x_lo, bp.p1y_lo, bq.pm1x_hi, bq.pm1y_hi]
  · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, star_trivial, neg_neg]
    have hdy : 0.70 ≤ p.s.rail 1 g_q 1 - p.s.rail (-1) g_p 1 := by
      linarith [bq.p1y_lo, bp.pm1y_hi]
    have hdx_pos : 0.11 ≤ p.s.rail 1 g_q 0 - p.s.rail (-1) g_p 0 := by
      linarith [bq.p1x_lo, bp.pm1x_hi]
    rcases bp.split with hsmall | hlarge
    · have hdx_hi : p.s.rail 1 g_q 0 - p.s.rail (-1) g_p 0 ≤ 1.09 := by
        linarith [bq.p1x_hi, bp.pm1x_lo]
      nlinarith [bp.nm1y_hi, hdy, hdx_pos, hdx_hi, hsmall]
    · have hdx_hi : p.s.rail 1 g_q 0 - p.s.rail (-1) g_p 0 ≤ 0.45 := by
        linarith [bq.p1x_hi, hlarge]
      nlinarith [bp.nm1y_hi, bp.nm1x_hi, hdy, hdx_pos, hdx_hi]

/-! ## 5. 异轨无 `Support`、`Agrees` 与剩余双端点二分 -/

/-- 对任意子区间 `[a, b] ⊆ times p.X` 与包含双轨的任意 `W`，
    只要 `g_p ≠ g_q` 且至少一点为严格内点，异轨点对不存在 `Support W`。 -/
theorem plan_stop_diff_rail (p : Plan) {W : Set P} {a b σ_p σ_q g_p g_q s : ℝ} {v : P}
    (hsub : Icc a b ⊆ times p.X)
    (htop : ∀ g ∈ Icc a b, p.s.rail 1 g ∈ W)
    (hbot : ∀ g ∈ Icc a b, p.s.rail (-1) g ∈ W)
    (hσp : σ_p ^ 2 = 1) (hσq : σ_q ^ 2 = 1) (hopp : σ_p * σ_q = -1)
    (hp : g_p ∈ Icc a b) (hq : g_q ∈ Icc a b) (hne : g_p ≠ g_q)
    (hint : g_p ∈ Ioo a b ∨ g_q ∈ Ioo a b)
    (hsupp : Support W (p.s.rail σ_p g_p) (p.s.rail σ_q g_q) s v) : False := by
  have hmem_of : ∀ σ : ℝ, σ ^ 2 = 1 → ∀ g ∈ Icc a b, p.s.rail σ g ∈ W := by
    intro σ hσ g hg
    rcases sq_eq_one_cases hσ with rfl | rfl
    · exact htop g hg
    · exact hbot g hg
  have hσq_eq : σ_q = -σ_p := by
    rcases sq_eq_one_cases hσp with rfl | rfl <;> linarith
  have hσp_eq : σ_p = -σ_q := by linarith
  rcases hint with hp_ioo | hq_ioo
  · have hmem : ∀ᶠ g in 𝓝 g_p, p.s.rail σ_p g ∈ W :=
      Filter.mem_of_superset (Ioo_mem_nhds hp_ioo.1 hp_ioo.2) fun g hg =>
        hmem_of σ_p hσp g (Ioo_subset_Icc_self hg)
    have hmate : p.s.rail (-σ_p) g_p ∈ W :=
      hmem_of (-σ_p) (by simpa [neg_sq] using hσp) g_p hp
    have hneg : ⟪p.s.normal σ_p g_p, p.s.rail σ_q g_q - p.s.rail σ_p g_p⟫ < 0 := by
      rw [hσq_eq]
      exact plan_inner_normal_diff_rail_neg p hσp (hsub hp) (hsub hq)
    exact p.s.strip_stop_diff_rail hσp hσq
      (Ioo_subset_Icc_self (valid (hsub hp)))
      (Ioo_subset_Icc_self (valid (hsub hq)))
      hne hmem hmate hneg hsupp
  · have hmem : ∀ᶠ g in 𝓝 g_q, p.s.rail σ_q g ∈ W :=
      Filter.mem_of_superset (Ioo_mem_nhds hq_ioo.1 hq_ioo.2) fun g hg =>
        hmem_of σ_q hσq g (Ioo_subset_Icc_self hg)
    have hmate : p.s.rail (-σ_q) g_q ∈ W :=
      hmem_of (-σ_q) (by simpa [neg_sq] using hσq) g_q hq
    have hneg : ⟪p.s.normal σ_q g_q, p.s.rail σ_p g_p - p.s.rail σ_q g_q⟫ < 0 := by
      rw [hσp_eq]
      exact plan_inner_normal_diff_rail_neg p hσq (hsub hq) (hsub hp)
    exact p.s.strip_stop_diff_rail hσq hσp
      (Ioo_subset_Icc_self (valid (hsub hq)))
      (Ioo_subset_Icc_self (valid (hsub hp)))
      hne.symm hmem hmate hneg (support_symm hsupp)

/-- 第一段 `[-p.X, p.G]` 对 `p.built.K` 的异轨无支持（任意 `g_p ≠ g_q` 且至少一点为内点）。 -/
theorem first_stop_diff_rail (p : Plan) {σ_p σ_q g_p g_q s : ℝ} {v : P}
    (hσp : σ_p ^ 2 = 1) (hσq : σ_q ^ 2 = 1) (hopp : σ_p * σ_q = -1)
    (hp : g_p ∈ Icc (-p.X) p.G) (hq : g_q ∈ Icc (-p.X) p.G) (hne : g_p ≠ g_q)
    (hint : g_p ∈ Ioo (-p.X) p.G ∨ g_q ∈ Ioo (-p.X) p.G)
    (hsupp : Support p.built.K (p.s.rail σ_p g_p) (p.s.rail σ_q g_q) s v) : False :=
  plan_stop_diff_rail p (first_sub_times p)
    (fun _ hg => upper_rail_mem_K p hg) (fun _ hg => lower_rail_mem_K p hg)
    hσp hσq hopp hp hq hne hint hsupp

/-- 通用区间 `[a, b] ⊆ times p.X` 上，除两个异轨双端点外，全部异轨点对满足双向 `Agrees`。 -/
theorem plan_agrees_diff_rail_of_mem (p : Plan) {W : Set P} {a b g_p g_q : ℝ}
    (hsub : Icc a b ⊆ times p.X)
    (htop : ∀ g ∈ Icc a b, p.s.rail 1 g ∈ W)
    (hbot : ∀ g ∈ Icc a b, p.s.rail (-1) g ∈ W)
    (hp : g_p ∈ Icc a b) (hq : g_q ∈ Icc a b)
    (hcov : g_p = g_q ∨ g_p ∈ Ioo a b ∨ g_q ∈ Ioo a b) :
    Agrees p.built W (p.s.rail 1 g_p, p.u g_p) (p.s.rail (-1) g_q, p.v g_q) ∧
    Agrees p.built W (p.s.rail (-1) g_q, p.v g_q) (p.s.rail 1 g_p, p.u g_p) := by
  rcases hcov with rfl | hint
  · exact ⟨agrees_gate_top_bot p W (hsub hp), agrees_gate_bot_top p W (hsub hp)⟩
  · by_cases heq : g_p = g_q
    · subst heq
      exact ⟨agrees_gate_top_bot p W (hsub hp), agrees_gate_bot_top p W (hsub hp)⟩
    · constructor
      · exact agrees_of_no_support p W fun s v hsupp =>
          plan_stop_diff_rail p hsub htop hbot (by norm_num) (by norm_num) (by norm_num)
            hp hq heq hint hsupp
      · exact agrees_of_no_support p W fun s v hsupp =>
          plan_stop_diff_rail p hsub htop hbot (by norm_num) (by norm_num) (by norm_num)
            hq hp (Ne.symm heq) hint.symm hsupp

/-- 第一段 `[-p.X, p.G]` 对 `p.built.K` 的异轨 `Agrees` 二分定理：
    要么直接得到双向 `Agrees`，要么落在仅有的两个异轨双端点情形
    `(-p.X, p.G)` 或 `(p.G, -p.X)`。 -/
theorem first_diff_rail_dichotomy (p : Plan) {g_p g_q : ℝ}
    (hp : g_p ∈ Icc (-p.X) p.G) (hq : g_q ∈ Icc (-p.X) p.G) :
    (Agrees p.built p.built.K (p.s.rail 1 g_p, p.u g_p) (p.s.rail (-1) g_q, p.v g_q) ∧
     Agrees p.built p.built.K (p.s.rail (-1) g_q, p.v g_q) (p.s.rail 1 g_p, p.u g_p)) ∨
    (g_p = -p.X ∧ g_q = p.G) ∨ (g_p = p.G ∧ g_q = -p.X) := by
  by_cases hcov : g_p = g_q ∨ g_p ∈ Ioo (-p.X) p.G ∨ g_q ∈ Ioo (-p.X) p.G
  · exact .inl (plan_agrees_diff_rail_of_mem p (first_sub_times p)
      (fun _ hg => upper_rail_mem_K p hg) (fun _ hg => lower_rail_mem_K p hg) hp hq hcov)
  · push Not at hcov
    rcases hp.1.eq_or_lt with hp_lo | hp_gt
    · rcases hq.2.eq_or_lt with hq_hi | hq_lt
      · exact .inr (.inl ⟨hp_lo.symm, hq_hi⟩)
      · rcases hq.1.eq_or_lt with hq_lo | hq_gt
        · exact absurd (by linarith : g_p = g_q) hcov.1
        · exact absurd ⟨hq_gt, hq_lt⟩ hcov.2.2
    · rcases hp.2.eq_or_lt with hp_hi | hp_lt
      · rcases hq.1.eq_or_lt with hq_lo | hq_gt
        · exact .inr (.inr ⟨hp_hi, hq_lo.symm⟩)
        · rcases hq.2.eq_or_lt with hq_hi | hq_lt
          · exact absurd (by linarith : g_p = g_q) hcov.1
          · exact absurd ⟨hq_gt, hq_lt⟩ hcov.2.2
      · exact absurd ⟨hp_gt, hp_lt⟩ hcov.2.1

/-- 短轨 `[p.H, p.G]` 对包含两条短轨的任意 `W` 的异轨 `Agrees` 二分定理：
    要么直接得到双向 `Agrees`，要么落在仅有的两个异轨双端点情形
    `(p.H, p.G)` 或 `(p.G, p.H)`。 -/
theorem short_diff_rail_dichotomy (p : Plan) {W : Set P} {g_p g_q : ℝ}
    (htop : ∀ g ∈ Icc p.H p.G, p.s.rail 1 g ∈ W)
    (hbot : ∀ g ∈ Icc p.H p.G, p.s.rail (-1) g ∈ W)
    (hp : g_p ∈ Icc p.H p.G) (hq : g_q ∈ Icc p.H p.G) :
    (Agrees p.built W (p.s.rail 1 g_p, p.u g_p) (p.s.rail (-1) g_q, p.v g_q) ∧
     Agrees p.built W (p.s.rail (-1) g_q, p.v g_q) (p.s.rail 1 g_p, p.u g_p)) ∨
    (g_p = p.H ∧ g_q = p.G) ∨ (g_p = p.G ∧ g_q = p.H) := by
  by_cases hcov : g_p = g_q ∨ g_p ∈ Ioo p.H p.G ∨ g_q ∈ Ioo p.H p.G
  · exact .inl (plan_agrees_diff_rail_of_mem p (short_sub_times p) htop hbot hp hq hcov)
  · push Not at hcov
    rcases hp.1.eq_or_lt with hp_lo | hp_gt
    · rcases hq.2.eq_or_lt with hq_hi | hq_lt
      · exact .inr (.inl ⟨hp_lo.symm, hq_hi⟩)
      · rcases hq.1.eq_or_lt with hq_lo | hq_gt
        · exact absurd (by linarith : g_p = g_q) hcov.1
        · exact absurd ⟨hq_gt, hq_lt⟩ hcov.2.2
    · rcases hp.2.eq_or_lt with hp_hi | hp_lt
      · rcases hq.1.eq_or_lt with hq_lo | hq_gt
        · exact .inr (.inr ⟨hp_hi, hq_lo.symm⟩)
        · rcases hq.2.eq_or_lt with hq_hi | hq_lt
          · exact absurd (by linarith : g_p = g_q) hcov.1
          · exact absurd ⟨hq_gt, hq_lt⟩ hcov.2.2
      · exact absurd ⟨hp_gt, hp_lt⟩ hcov.2.1

/-- 短轨 `[p.H, p.G]` 对包含两条短轨的任意 `W` 的异轨无支持定理。 -/
theorem short_stop_diff_rail (p : Plan) {W : Set P} {σ_p σ_q g_p g_q s : ℝ} {v : P}
    (htop : ∀ g ∈ Icc p.H p.G, p.s.rail 1 g ∈ W)
    (hbot : ∀ g ∈ Icc p.H p.G, p.s.rail (-1) g ∈ W)
    (hσp : σ_p ^ 2 = 1) (hσq : σ_q ^ 2 = 1) (hopp : σ_p * σ_q = -1)
    (hp : g_p ∈ Icc p.H p.G) (hq : g_q ∈ Icc p.H p.G) (hne : g_p ≠ g_q)
    (hint : g_p ∈ Ioo p.H p.G ∨ g_q ∈ Ioo p.H p.G)
    (hsupp : Support W (p.s.rail σ_p g_p) (p.s.rail σ_q g_q) s v) : False :=
  plan_stop_diff_rail p (short_sub_times p) htop hbot hσp hσq hopp hp hq hne hint hsupp

/-- 短轨 `[p.H, p.G]` 对 `p.built.K` 的异轨无支持定理。 -/
theorem short_stop_diff_rail_K (p : Plan) {σ_p σ_q g_p g_q s : ℝ} {v : P}
    (hσp : σ_p ^ 2 = 1) (hσq : σ_q ^ 2 = 1) (hopp : σ_p * σ_q = -1)
    (hp : g_p ∈ Icc p.H p.G) (hq : g_q ∈ Icc p.H p.G) (hne : g_p ≠ g_q)
    (hint : g_p ∈ Ioo p.H p.G ∨ g_q ∈ Ioo p.H p.G)
    (hsupp : Support p.built.K (p.s.rail σ_p g_p) (p.s.rail σ_q g_q) s v) : False :=
  short_stop_diff_rail p
    (fun _ hg => upper_rail_mem_K p (short_sub_first p hg))
    (fun _ hg => lower_rail_mem_K p (short_sub_first p hg))
    hσp hσq hopp hp hq hne hint hsupp

#print axioms gate_label_diff_eq_dist
#print axioms gate_label_diff_eq_dist_first
#print axioms gate_label_diff_eq_dist_short
#print axioms agrees_gate_top_bot
#print axioms agrees_gate_bot_top
#print axioms first_agrees_gate
#print axioms short_agrees_gate
#print axioms strip_inner_normal_diff_rail_neg_of_le
#print axioms plan_inner_normal_diff_rail_neg
#print axioms plan_stop_diff_rail
#print axioms first_stop_diff_rail
#print axioms plan_agrees_diff_rail_of_mem
#print axioms first_diff_rail_dichotomy
#print axioms short_diff_rail_dichotomy
#print axioms short_stop_diff_rail
#print axioms short_stop_diff_rail_K

end
end DT.Lean23G
