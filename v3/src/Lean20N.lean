import Joint19

/-!
# Lean20N: 原点单位圆对中央右上、下轨的严格空性

独立命名空间：`DT.Lean20N`

基于 `Joint19`（`DT.Path19.Ideal U X G B s`），在不引入任何新假设、数值证书、
辅助点或复制段的前提下，严格证明：
1. 起点等号：对 `σ = ±1`（`σ ^ 2 = 1`），`‖s.rail σ (-X)‖ = 1`
   （即 `‖centralC X‖ = 1` 与 `‖centralZ‖ = 1`）。
2. 初始圆心严格前移：`s.O (-X) = λ • eVec (-X)`，其中
   `λ = sin X - s.r (-X) * s.c (-X) > 0`（由 `X = cos X < s.x (-X) < 1` 平方差直接导出）。
3. 初始圆严格空性：对任意 `g ∈ (-X, s.hi]` 与 `σ = ±1`，
   利用 `SameStrip` 的 `inner_center_sub_rail_deriv`、`inner_rail_sub_centerDeriv_pos_rev`
   与 `strictMonoOn_of_deriv_pos` 沿反向路径 `γ(t) = g - t` 证明
   `‖s.O (-X) - s.rail σ g‖ ^ 2 > s.r (-X) ^ 2`。
4. 两圆公共门圆幂比较：由于原点单位圆与初始条带圆都通过 `s.rail σ (-X)`，
   `(‖q‖ ^ 2 - 1) - (‖s.O (-X) - q‖ ^ 2 - s.r (-X) ^ 2) = 2 * λ * ⟪q - s.rail σ (-X), eVec (-X)⟫`，
   结合 `StripData.rail_proj_strictMonoOn` 严格为正。
5. 严格空性主定理：对所有 `g ∈ (-X, s.hi]`（特别地 `g ∈ (-X, G]`）与 `σ = ±1`，
   `1 < ‖s.rail σ g‖`；在闭区间 `[-X, G]` 上 `1 ≤ ‖s.rail σ g‖` 且
   `‖s.rail σ g‖ = 1 ↔ g = -X`。
-/

open Real Set Filter Topology
open scoped RealInnerProductSpace
open DT DT.Path19 DT.Anchored19 DT.Transfer19

namespace DT.Lean20N
noncomputable section

/-! ## 1. 公共几何引理 -/

/-- `eVec θ` 与 `unitVec θ` 逐分量相等，因此范数为 `1`。 -/
lemma norm_unitVec_eq_one (θ : ℝ) : ‖unitVec θ‖ = 1 := by
  have hsq : ‖unitVec θ‖ ^ 2 = 1 := by
    rw [norm2]
    simp only [unitVec_zero, unitVec_one]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  nlinarith [norm_nonneg (unitVec θ), hsq]

/-- 中央上起点 `centralC X` 位于原点单位圆上。 -/
lemma norm_centralC (X : ℝ) : ‖centralC X‖ = 1 := by
  exact norm_unitVec_eq_one (Real.pi / 2 - 2 * X)

/-- 中央下起点 `centralZ = (0, -1)` 位于原点单位圆上。 -/
lemma norm_centralZ : ‖centralZ‖ = 1 := by
  have hsq : ‖centralZ‖ ^ 2 = 1 := by
    rw [norm2]
    simp [centralZ]
  nlinarith [norm_nonneg centralZ, hsq]

/-- 公共点圆幂差恒等式：若圆心为 `O`、半径为 `r` 的圆与原点单位圆都过 `p`，
    则任意点 `q` 相对于两圆的圆幂差为 `2 * ⟪O, q - p⟫`。 -/
lemma unit_circle_power_sub {O p q : P} {r : ℝ}
    (hp1 : ‖p‖ = 1) (hp2 : ‖O - p‖ ^ 2 = r ^ 2) :
    (‖q‖ ^ 2 - 1) - (‖O - q‖ ^ 2 - r ^ 2) = 2 * ⟪O, q - p⟫ := by
  have h1 : ‖p‖ ^ 2 = 1 := by rw [hp1]; norm_num
  have e1 : ‖O - p‖ ^ 2 = ‖O‖ ^ 2 - 2 * ⟪O, p⟫ + ‖p‖ ^ 2 := norm_sub_sq_real O p
  have e2 : ‖O - q‖ ^ 2 = ‖O‖ ^ 2 - 2 * ⟪O, q⟫ + ‖q‖ ^ 2 := norm_sub_sq_real O q
  rw [inner_sub_right]
  linarith

/-- 纯代数判别式：当 `0 < X = cos X < x < 1` 时，`sin X - (X / x) * √(1 - x²) > 0`。 -/
lemma sin_sub_div_mul_sqrt_pos {X x : ℝ}
    (hX0 : 0 < X) (hX1 : X < 1) (hcosX : Real.cos X = X)
    (hXx : X < x) (hx1 : x < 1) :
    0 < Real.sin X - (X / x) * Real.sqrt (1 - x ^ 2) := by
  have hx0 : 0 < x := hX0.trans hXx
  have hsin_pos : 0 < Real.sin X :=
    Real.sin_pos_of_pos_of_lt_pi hX0 (by linarith [Real.pi_gt_three])
  have h1x_nn : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hsqrt_nn : 0 ≤ Real.sqrt (1 - x ^ 2) := Real.sqrt_nonneg _
  have hsq_diff : (x * Real.sin X) ^ 2 - (X * Real.sqrt (1 - x ^ 2)) ^ 2 = x ^ 2 - X ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt h1x_nn]
    have htrig : Real.sin X ^ 2 = 1 - X ^ 2 := by
      have := Real.sin_sq_add_cos_sq X
      rw [hcosX] at this
      linarith
    rw [htrig]
    ring
  have hsq_pos : (X * Real.sqrt (1 - x ^ 2)) ^ 2 < (x * Real.sin X) ^ 2 := by
    nlinarith [hsq_diff, hX0, hXx]
  have hmul_lt : X * Real.sqrt (1 - x ^ 2) < x * Real.sin X := by
    nlinarith [mul_nonneg hX0.le hsqrt_nn, mul_pos hx0 hsin_pos, hsq_pos]
  have hdiv : (X / x) * Real.sqrt (1 - x ^ 2) < Real.sin X := by
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ hx0).mpr (by linarith)
  linarith

/-! ## 2. 从 `Joint19.Ideal` 提取的区间、起点与圆心参数 -/

variable {U X G B : ℝ} {s : StripData}

lemma start_mem_strip (hI : Ideal U X G B s) : -X ∈ Icc s.lo s.hi := by
  have hXb := DT.dottie_X_bounds hI.sel.a.hx hI.sel.a.eq
  exact ⟨by linarith [hI.lo], by linarith [hI.hi, hXb.1]⟩

lemma G_mem_Icc (hI : Ideal U X G B s) : G ∈ Icc (-0.284 : ℝ) (-0.283) := by
  have gg := hI.sel.stat.1
  norm_num [Iv.mem, gBIv, GGZ, RBOXZ, SR, S] at gg
  exact ⟨by linarith [gg.1], by linarith [gg.2]⟩

lemma neg_X_lt_G (hI : Ideal U X G B s) : -X < G := by
  have hXb := DT.dottie_X_bounds hI.sel.a.hx hI.sel.a.eq
  have hG := G_mem_Icc hI
  linarith [hXb.1, hG.1]

lemma G_lt_hi (hI : Ideal U X G B s) : G < s.hi := by
  have hG := G_mem_Icc hI
  linarith [hI.hi, hG.2]

lemma Ioc_G_subset_Ioc_hi (hI : Ideal U X G B s) : Ioc (-X) G ⊆ Ioc (-X) s.hi :=
  fun _ hg => ⟨hg.1, hg.2.trans (G_lt_hi hI).le⟩

lemma Ioc_hi_subset_strip (hI : Ideal U X G B s) : Ioc (-X) s.hi ⊆ Icc s.lo s.hi := by
  have h0 := start_mem_strip hI
  exact fun _ hg => ⟨h0.1.trans hg.1.le, hg.2⟩

/-- 起点等号（统一 `σ ^ 2 = 1`）。 -/
theorem rail_norm_at_start (hI : Ideal U X G B s) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    ‖s.rail σ (-X)‖ = 1 := by
  have hcases : σ = 1 ∨ σ = -1 := by
    rcases mul_eq_zero.mp (show (σ - 1) * (σ + 1) = 0 by nlinarith) with h | h
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  rcases hcases with rfl | rfl
  · rw [hI.top]; exact norm_centralC X
  · rw [hI.bot]; exact norm_centralZ

/-- 上轨起点等号：`‖s.rail 1 (-X)‖ = 1`。 -/
theorem top_rail_norm_at_start (hI : Ideal U X G B s) :
    ‖s.rail 1 (-X)‖ = 1 :=
  rail_norm_at_start hI (by norm_num)

/-- 下轨起点等号：`‖s.rail (-1) (-X)‖ = 1`。 -/
theorem bot_rail_norm_at_start (hI : Ideal U X G B s) :
    ‖s.rail (-1) (-X)‖ = 1 :=
  rail_norm_at_start hI (by norm_num)

/-- 初始圆心与半径精确公式。 -/
theorem init_center_params (hI : Ideal U X G B s) :
    s.r (-X) = X / s.x (-X) ∧
    s.O (-X) = (Real.sin X - s.r (-X) * s.c (-X)) • eVec (-X) := by
  obtain ⟨hr, hO⟩ := DT.Lean18N.central_init_from_rails s
    (start_mem_strip hI) hI.sel.a.hx.1 hI.sel.a.eq hI.top hI.bot
  exact ⟨hr, hO⟩

/-- 初始圆心沿前进法向 `eVec (-X)` 相对于原点严格为正。 -/
theorem init_center_offset_pos (hI : Ideal U X G B s) :
    0 < Real.sin X - s.r (-X) * s.c (-X) := by
  obtain ⟨hr, _⟩ := init_center_params hI
  rw [hr]
  have hXb := DT.dottie_X_bounds hI.sel.a.hx hI.sel.a.eq
  have hix := hI.sel.a.ix
  have hXx : X < s.x (-X) := by linarith [hXb.2, hix.1]
  have hx1 : s.x (-X) < 1 := by linarith [hix.2]
  exact sin_sub_div_mul_sqrt_pos hI.sel.a.hx.1 hI.sel.a.hx.2 hI.sel.a.eq hXx hx1

/-! ## 3. 初始圆严格空性（反向条带圆幂递增）与投影严格正 -/

/-- 沿反向参数 `γ(t) = g - t` 对 `f(t) = ‖O(γ(t)) - p_σ(g)‖² - r(γ(t))²` 应用单调性定理，
    证明初始振荡圆 `(s.O (-X), s.r (-X))` 对 `(-X, s.hi]` 上两轨均严格空。 -/
theorem init_circle_power_pos (hI : Ideal U X G B s) {σ g : ℝ}
    (hσ : σ ^ 2 = 1) (hg : g ∈ Ioc (-X) s.hi) :
    s.r (-X) ^ 2 < ‖s.O (-X) - s.rail σ g‖ ^ 2 := by
  have hstart : -X ∈ Icc s.lo s.hi := start_mem_strip hI
  have hgm : g ∈ Icc s.lo s.hi := Ioc_hi_subset_strip hI hg
  let d : ℝ := g - (-X)
  let γ : ℝ → ℝ := fun t => g - t
  have hd : 0 < d := sub_pos.mpr hg.1
  have hγ0 : γ 0 = g := by simp [γ]
  have hγd : γ d = -X := by simp [γ, d]
  have hγ_mem : ∀ t ∈ Icc 0 d, γ t ∈ Icc s.lo s.hi := fun t ht =>
    ⟨by linarith [hstart.1, ht.2, hγd], by linarith [hgm.2, ht.1, hγ0]⟩
  let f : ℝ → ℝ := fun t => ‖s.O (γ t) - s.rail σ g‖ ^ 2 - s.r (γ t) ^ 2
  have hdf : ∀ t ∈ Icc 0 d, ∃ v, HasDerivAt f v t ∧ (0 < t → 0 < v) := by
    intro t ht
    have hgt : γ t ∈ Icc s.lo s.hi := hγ_mem t ht
    have hdγ : HasDerivAt γ (-1) t := by
      have h : HasDerivAt (fun u : ℝ => g - u) (0 - 1) t :=
        (hasDerivAt_const t g).sub (hasDerivAt_id' t)
      simpa [γ] using h
    have hO : HasDerivAt (fun u => s.O (γ u)) ((-1 : ℝ) • s.centerDeriv (γ t)) t := by
      have h := (s.hd_O (γ t) hgt).scomp t hdγ
      simpa [Function.comp_def, StripData.centerDeriv, StripData.centerSpeed, StripData.c] using h
    have hr : HasDerivAt (fun u => s.r (γ u)) (-(s.rDeriv (γ t))) t := by
      have h := (s.hd_r (γ t) hgt).comp t hdγ
      simpa [Function.comp_def, StripData.rDeriv] using h
    refine ⟨_, (hO.sub_const (s.rail σ g)).norm_sq.sub (hr.pow 2), ?_⟩
    intro ht_pos
    have hA := s.inner_center_sub_rail_deriv hσ hgt
    have hB := s.inner_rail_sub_centerDeriv_pos_rev hσ hgm hgt (by dsimp [γ]; linarith)
    simp only [inner_sub_left, real_inner_smul_right, Nat.cast_ofNat,
      show 2 - 1 = 1 from rfl, pow_one] at hA hB ⊢
    linarith
  have hcont : ContinuousOn f (Icc 0 d) :=
    fun t ht => (hdf t ht).choose_spec.1.continuousAt.continuousWithinAt
  have hmono : StrictMonoOn f (Icc 0 d) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) d) hcont ?_
    rw [interior_Icc]
    intro t ht
    obtain ⟨v, hv, hpos⟩ := hdf t (Ioo_subset_Icc_self ht)
    rw [hv.deriv]
    exact hpos ht.1
  have hgrow : f 0 < f d := hmono (left_mem_Icc.mpr hd.le) (right_mem_Icc.mpr hd.le) hd
  have hf0 : f 0 = 0 := by
    dsimp [f]; rw [hγ0, s.norm_sq_center_sub_rail, sub_self]
  have hfd : 0 < ‖s.O (-X) - s.rail σ g‖ ^ 2 - s.r (-X) ^ 2 := by
    dsimp [f] at hgrow
    rw [hγd] at hgrow
    linarith
  linarith

/-- 初始振荡圆严格空性（距离形式）：`s.r (-X) < ‖s.O (-X) - s.rail σ g‖`。 -/
theorem init_circle_empty (hI : Ideal U X G B s) {σ g : ℝ}
    (hσ : σ ^ 2 = 1) (hg : g ∈ Ioc (-X) s.hi) :
    s.r (-X) < ‖s.O (-X) - s.rail σ g‖ := by
  have hsq := init_circle_power_pos hI hσ hg
  have hr : 0 < s.r (-X) := s.hr_pos (-X) (start_mem_strip hI)
  nlinarith [norm_nonneg (s.O (-X) - s.rail σ g), hr, hsq]

/-- 沿起点门法向 `eVec (-X)`，任意 `g ∈ (-X, s.hi]` 上的轨道点都严格位于起点门前侧。 -/
theorem rail_proj_gt_start (hI : Ideal U X G B s) {σ g : ℝ}
    (hσ : σ ^ 2 = 1) (hg : g ∈ Ioc (-X) s.hi) :
    0 < ⟪s.rail σ g - s.rail σ (-X), eVec (-X)⟫ := by
  have hstart : -X ∈ Icc s.lo s.hi := start_mem_strip hI
  have hgm : g ∈ Icc s.lo s.hi := Ioc_hi_subset_strip hI hg
  have hmono := s.rail_proj_strictMonoOn hσ hstart hstart hgm hg.1
  rw [inner_sub_left]
  linarith

/-- 定量圆幂下界：原点单位圆幂严格大于 `2 * λ * ⟪s.rail σ g - s.rail σ (-X), eVec (-X)⟫`。 -/
theorem unit_circle_power_gt_offset (hI : Ideal U X G B s) {σ g : ℝ}
    (hσ : σ ^ 2 = 1) (hg : g ∈ Ioc (-X) s.hi) :
    2 * (Real.sin X - s.r (-X) * s.c (-X)) * ⟪s.rail σ g - s.rail σ (-X), eVec (-X)⟫ <
      ‖s.rail σ g‖ ^ 2 - 1 := by
  obtain ⟨_, hO⟩ := init_center_params hI
  have hdiff := unit_circle_power_sub (O := s.O (-X)) (p := s.rail σ (-X)) (q := s.rail σ g)
    (r := s.r (-X)) (rail_norm_at_start hI hσ) s.norm_sq_center_sub_rail
  have hinit_pos := init_circle_power_pos hI hσ hg
  have hdot : ⟪s.O (-X), s.rail σ g - s.rail σ (-X)⟫ =
      (Real.sin X - s.r (-X) * s.c (-X)) * ⟪s.rail σ g - s.rail σ (-X), eVec (-X)⟫ := by
    rw [hO, real_inner_smul_left, real_inner_comm]
  rw [hdot] at hdiff
  linarith

/-! ## 4. 原点单位圆严格空性主定理 -/

/-- 原点单位圆对整个 `(-X, s.hi]` 段上的上、下轨（`σ ^ 2 = 1`）严格空：`1 < ‖s.rail σ g‖`。 -/
theorem rail_norm_gt_one_of_Ioc_hi (hI : Ideal U X G B s) {σ g : ℝ}
    (hσ : σ ^ 2 = 1) (hg : g ∈ Ioc (-X) s.hi) :
    1 < ‖s.rail σ g‖ := by
  have hlam := init_center_offset_pos hI
  have hproj := rail_proj_gt_start hI hσ hg
  have hpow := unit_circle_power_gt_offset hI hσ hg
  have hsq : 1 < ‖s.rail σ g‖ ^ 2 := by
    nlinarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hlam) hproj, hpow]
  nlinarith [norm_nonneg (s.rail σ g), hsq]

/-- 原点单位圆对 `(-X, G]` 段上的上、下轨（`σ ^ 2 = 1`）严格空：`1 < ‖s.rail σ g‖`。 -/
theorem rail_norm_gt_one_of_Ioc_G (hI : Ideal U X G B s) {σ g : ℝ}
    (hσ : σ ^ 2 = 1) (hg : g ∈ Ioc (-X) G) :
    1 < ‖s.rail σ g‖ :=
  rail_norm_gt_one_of_Ioc_hi hI hσ (Ioc_G_subset_Ioc_hi hI hg)

/-- 上轨（`σ = 1`）在 `(-X, G]` 上严格位于原点单位圆外。 -/
theorem top_rail_norm_gt_one (hI : Ideal U X G B s) {g : ℝ} (hg : g ∈ Ioc (-X) G) :
    1 < ‖s.rail 1 g‖ :=
  rail_norm_gt_one_of_Ioc_G hI (by norm_num) hg

/-- 下轨（`σ = -1`）在 `(-X, G]` 上严格位于原点单位圆外。 -/
theorem bot_rail_norm_gt_one (hI : Ideal U X G B s) {g : ℝ} (hg : g ∈ Ioc (-X) G) :
    1 < ‖s.rail (-1) g‖ :=
  rail_norm_gt_one_of_Ioc_G hI (by norm_num) hg

/-- 闭区间 `[-X, s.hi]` 上两轨均不在原点单位圆内：`1 ≤ ‖s.rail σ g‖`。 -/
theorem rail_norm_ge_one_of_Icc_hi (hI : Ideal U X G B s) {σ g : ℝ}
    (hσ : σ ^ 2 = 1) (hg : g ∈ Icc (-X) s.hi) :
    1 ≤ ‖s.rail σ g‖ := by
  rcases hg.1.eq_or_lt with rfl | hlt
  · exact (rail_norm_at_start hI hσ).ge
  · exact (rail_norm_gt_one_of_Ioc_hi hI hσ ⟨hlt, hg.2⟩).le

/-- 闭区间 `[-X, G]` 上两轨均不在原点单位圆内：`1 ≤ ‖s.rail σ g‖`。 -/
theorem rail_norm_ge_one_of_Icc_G (hI : Ideal U X G B s) {σ g : ℝ}
    (hσ : σ ^ 2 = 1) (hg : g ∈ Icc (-X) G) :
    1 ≤ ‖s.rail σ g‖ :=
  rail_norm_ge_one_of_Icc_hi hI hσ ⟨hg.1, hg.2.trans (G_lt_hi hI).le⟩

/-- 唯一接触刻画：在 `[-X, s.hi]` 上，`‖s.rail σ g‖ = 1 ↔ g = -X`。 -/
theorem rail_norm_eq_one_iff_of_Icc_hi (hI : Ideal U X G B s) {σ g : ℝ}
    (hσ : σ ^ 2 = 1) (hg : g ∈ Icc (-X) s.hi) :
    ‖s.rail σ g‖ = 1 ↔ g = -X := by
  constructor
  · intro heq
    by_contra hne
    have hlt : -X < g := lt_of_le_of_ne hg.1 (Ne.symm hne)
    linarith [rail_norm_gt_one_of_Ioc_hi hI hσ ⟨hlt, hg.2⟩]
  · rintro rfl
    exact rail_norm_at_start hI hσ

/-- 唯一接触刻画：在 `[-X, G]` 上，`‖s.rail σ g‖ = 1 ↔ g = -X`。 -/
theorem rail_norm_eq_one_iff_of_Icc_G (hI : Ideal U X G B s) {σ g : ℝ}
    (hσ : σ ^ 2 = 1) (hg : g ∈ Icc (-X) G) :
    ‖s.rail σ g‖ = 1 ↔ g = -X :=
  rail_norm_eq_one_iff_of_Icc_hi hI hσ ⟨hg.1, hg.2.trans (G_lt_hi hI).le⟩

/-- 汇总定理（任务 N 主交付）：由 `Joint19.Ideal` 无附加假设直接推出
    中央原点单位圆在起点 `g = -X` 与上、下两轨相切/取等，
    在 `(-X, G]`（乃至 `(-X, s.hi]`）上严格位于两轨内部，且初始圆心严格前移。 -/
theorem central_unit_circle_empty_of_ideal (hI : Ideal U X G B s) :
    ‖s.rail 1 (-X)‖ = 1 ∧
    ‖s.rail (-1) (-X)‖ = 1 ∧
    (∀ σ : ℝ, σ ^ 2 = 1 → ∀ g ∈ Ioc (-X) G, 1 < ‖s.rail σ g‖) ∧
    (∀ σ : ℝ, σ ^ 2 = 1 → ∀ g ∈ Icc (-X) G, 1 ≤ ‖s.rail σ g‖ ∧ (‖s.rail σ g‖ = 1 ↔ g = -X)) ∧
    0 < Real.sin X - s.r (-X) * s.c (-X) ∧
    (∀ σ : ℝ, σ ^ 2 = 1 → ∀ g ∈ Ioc (-X) s.hi, s.r (-X) < ‖s.O (-X) - s.rail σ g‖) :=
  ⟨top_rail_norm_at_start hI,
   bot_rail_norm_at_start hI,
   fun _ hσ _ hg => rail_norm_gt_one_of_Ioc_G hI hσ hg,
   fun _ hσ _ hg => ⟨rail_norm_ge_one_of_Icc_G hI hσ hg, rail_norm_eq_one_iff_of_Icc_G hI hσ hg⟩,
   init_center_offset_pos hI,
   fun _ hσ _ hg => init_circle_empty hI hσ hg⟩

#print axioms rail_norm_at_start
#print axioms init_center_offset_pos
#print axioms init_circle_power_pos
#print axioms unit_circle_power_gt_offset
#print axioms rail_norm_gt_one_of_Ioc_hi
#print axioms rail_norm_gt_one_of_Ioc_G
#print axioms rail_norm_eq_one_iff_of_Icc_G
#print axioms central_unit_circle_empty_of_ideal

end
end DT.Lean20N
