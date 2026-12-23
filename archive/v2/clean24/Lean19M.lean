import PathBase

open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper

/-!
# Lean19M：精确曲线性质三的左端点等号、一阶相消与邻域二阶导归约

依据 `outputs/Lean19/Round19.md` M 组要求、《精确上界证明.md》§§3, 6, 8.3 与 `core/asym.py`
（`central_bound`），在命名空间 `DT.Path19` 下直接复用真实定义
`DelaunayLean.ExactUpper.F_0`、`DT.odeK0`、`DT.odeDen`、`DT.odeR` 与
`DT.Lean17J` 中的常数/三角界/初值下界，完成以下形式化（零 `sorry`、零 `admit`、
零 `native_decide`、零自定义公理）：

1. **左端点精确等号（`a = A, α = A, t = 0`）**：
   - `prop3_switch_unique_at_A`：在 `[0, π]` 上 `α + sin α = π - A - sin A` 的唯一解为 `α = A`；
   - `prop3_F0_at_A`：由 `cos X = X` 与 `K0 (-X) = U * sin X - 1` 证得 `F_0 U K0 A (-X) = -(π / 2)`；
   - `prop3_eq_zero_at_A`：`π + F_0 U K0 A (-sin A) + F_0 U K0 A (-sin A) = 0`。
2. **隐函数 `prop3Alpha` 及一二阶导数**：
   - 在 `[0.80, 0.90]` 上构造并证明唯一解 `prop3Alpha a ∈ [0.70, 0.90]`；
   - 证明 `prop3Alpha_at_A`、`hasDerivAt_prop3Alpha`（`α' = -(1 + cos a)/(1 + cos α)`）、
     `prop3AlphaP_at_A`（`α'(A) = -1`）与 `hasDerivAt_prop3AlphaP`（`α'' = (sin a + sin α · α'²)/(1 + cos α)`）。
3. **一阶项精确相消与 `prop3Phi` 的一、二阶导公式**：
   - 证明 `prop3F1_at_A : prop3F1 = U - 1 - sin X` 与 `prop3F3_at_A : prop3F3 = X`；
   - 对任意斜率 `c : ℝ`（含论文取法 `c = 16/100`），证明
     `hasDerivAt_prop3Phi_at_A : HasDerivAt (prop3Phi U K0 c X) 0 (prop3A X)`；
   - 给出与 `core/asym.py` 第 146、149–151 行完全一致的 `prop3PhiP` 与 `prop3PhiPP` 精确导数定理，
     并在 `a = A` 处化简为 `prop3PhiPP_at_A`。
4. **邻域目标归约为二阶导上界及局部严格负性**：
   - `prop3Phi_nonpos_of_pp_nonpos`：若 `[A, b]` 上 `prop3PhiPP ≤ 0`，则 `[A, b]` 上 `prop3Phi ≤ 0`；
   - `prop3Phi_neg_of_pp_neg`：若 `[A, b]` 上 `prop3PhiPP < 0`，则 `(A, b]` 上严格 `prop3Phi < 0`；
   - `prop3Phi_nonpos_of_split`：将 `[A, A + 0.037]` 拆成近 `A` 的二阶导负段 `[A, b]` 与外段 `[b, A + 0.037]`；
   - `prop3Phi_neg_near_A_of_continuous`：若 `K0''` 在 `-X` 处连续且 `prop3PhiPP(A) < 0`，
     则存在 `δ > 0` 使 `(A, A + δ]` 上严格 `prop3Phi < 0`。
5. **对接真实条带 ODE（`DT.odeK0`、`DT.odeDen`、`DT.odeR`）与 `prop3PhiPP(A) < 0` 严格证明**：
   - 定义 `prop3OdeD0`、`prop3OdeH0` 并证毕沿 ODE 的 `dK0/dg = D0`、`dD0/dg = H0`；
   - 补齐 `ode_init_upper_bound`（与 `Lean17J.ode_init_lower_bound` 配对给出 `x₀ ∈ [0.876835, 0.876840]`）；
   - 严格证出 `prop3PhiPP_at_A_neg_of_ODE`：对任意 `U ∈ [UWideLo, UWideHi]`、Dottie `X` 及初值根 `x₀`，
     在 `c = 16/100` 下 `prop3PhiPP(A) < -1/50 < 0`（数值约 `-0.0385`），并证出在 `c = 0` 时严格正
     （`prop3PhiPP_at_A_pos_zero_slope`，说明论文取 `t = 0.16(a - A)` 的必要性）。
6. **移位角范围与正部修正归零**：
   - `prop3_angles_in_no_kink_dom`：证出在 `[A, A + 0.037]` 上 `g(a), h(a) ∈ [-0.763, 0]`，
     与 `DelaunayLean.ExactUpper.obtuse_central_window` 中两项正部为零的条件无缝衔接。
-/

namespace DT.Path19
noncomputable section

/-! ## 1. 常数、左端点 `a = A, α = A` 等号与唯一性 -/

/-- 性质三线性移位斜率 `0.16`。 -/
def prop3Slope : ℝ := 16 / 100

/-- 性质三区间宽度 `0.037`。 -/
def prop3Rad : ℝ := 37 / 1000

/-- 左端点 `A = π / 2 - X`。 -/
def prop3A (X : ℝ) : ℝ := π / 2 - X

theorem prop3_sin_A (X : ℝ) : sin (prop3A X) = cos X := by
  unfold prop3A; exact sin_pi_div_two_sub X

theorem prop3_cos_A (X : ℝ) : cos (prop3A X) = sin X := by
  unfold prop3A; exact cos_pi_div_two_sub X

theorem prop3_sin_A_eq_X {X : ℝ} (hdot : cos X = X) : sin (prop3A X) = X := by
  rw [prop3_sin_A, hdot]

theorem prop3_A_mem_Ioo {X : ℝ} (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X) :
    prop3A X ∈ Ioo (83 / 100 : ℝ) (84 / 100) := by
  have ⟨hXlo, hXhi⟩ := DT.Lean17J.dottie_X_bounds hX0 hX1 hdot
  have hpi_lo : (3.14159265358979323846 : ℝ) < π := Real.pi_gt_d20
  have hpi_hi : π < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  unfold prop3A
  constructor <;> linarith

theorem prop3_dom_subset {X : ℝ} (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X) :
    Icc (prop3A X) (prop3A X + prop3Rad) ⊆ Ioo (4 / 5 : ℝ) (9 / 10) := by
  have ⟨hAlo, hAhi⟩ := prop3_A_mem_Ioo hX0 hX1 hdot
  intro a ha
  unfold prop3Rad at ha
  exact ⟨by linarith [ha.1], by linarith [ha.2]⟩

/-- 精确曲线左端点势函数值：`F_0(A, -X) = -π / 2`。 -/
theorem prop3_F0_at_A {U X : ℝ} {K0 : ℝ → ℝ}
    (hdot : cos X = X) (hinit : K0 (-X) = U * sin X - 1) :
    F_0 U K0 (prop3A X) (-X) = -(π / 2) := by
  unfold F_0
  rw [prop3_cos_A, prop3_sin_A_eq_X hdot, cos_neg, hdot, hinit]
  unfold prop3A
  ring

/-- 左端点 `a = A, α = A, t = 0` 处性质三 (2) 精确取等。 -/
theorem prop3_eq_zero_at_A {U X : ℝ} {K0 : ℝ → ℝ}
    (hdot : cos X = X) (hinit : K0 (-X) = U * sin X - 1) :
    π + F_0 U K0 (prop3A X) (0 - sin (prop3A X)) +
        F_0 U K0 (prop3A X) (-0 - sin (prop3A X)) = 0 := by
  have h1 : (0 : ℝ) - sin (prop3A X) = -X := by rw [prop3_sin_A_eq_X hdot]; ring
  have h2 : -(0 : ℝ) - sin (prop3A X) = -X := by rw [prop3_sin_A_eq_X hdot]; ring
  rw [h1, h2, prop3_F0_at_A hdot hinit]
  ring

/-- 左端点处满足换向方程 `A + sin A = π - A - sin A`。 -/
theorem prop3_switch_eq_at_A {X : ℝ} (hdot : cos X = X) :
    prop3A X + sin (prop3A X) = π - prop3A X - sin (prop3A X) := by
  rw [prop3_sin_A_eq_X hdot]
  unfold prop3A
  ring

/-- 在整个 `[0, π]` 上，`α = A` 是 `α + sin α = π - A - sin A` 的唯一解。 -/
theorem prop3_switch_unique_at_A {X α : ℝ}
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hα : α ∈ Icc (0 : ℝ) π)
    (heq : α + sin α = π - prop3A X - sin (prop3A X)) :
    α = prop3A X := by
  have hmono : StrictMonoOn (fun t : ℝ => t + sin t) (Icc (0 : ℝ) π) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 π)
      (continuous_id.add continuous_sin).continuousOn ?_
    rw [interior_Icc]
    intro t ht
    have hd : HasDerivAt (fun s : ℝ => s + sin s) (1 + cos t) t :=
      (hasDerivAt_id t).add (hasDerivAt_sin t)
    rw [hd.deriv]
    have hcos_gt : -1 < cos t := by
      have h1 : cos π < cos t := strictAntiOn_cos ⟨ht.1.le, ht.2.le⟩ ⟨pi_pos.le, le_rfl⟩ ht.2
      rwa [cos_pi] at h1
    linarith
  have ⟨hAlo, hAhi⟩ := prop3_A_mem_Ioo hX0 hX1 hdot
  have hAmem : prop3A X ∈ Icc (0 : ℝ) π := ⟨by linarith, by linarith [Real.pi_gt_three]⟩
  exact hmono.injOn hα hAmem (heq.trans (prop3_switch_eq_at_A hdot).symm)

/-! ## 2. 隐函数 `prop3Alpha` 及一、二阶导数 -/

/-- 在 `[0.80, 0.90]` 上，`α + sin α = π - a - sin a` 在 `[0.60, 0.95]` 上有唯一解。 -/
theorem existsUnique_prop3Alpha {a : ℝ} (ha : a ∈ Icc (4 / 5 : ℝ) (9 / 10)) :
    ∃! α : ℝ, α ∈ Icc (6 / 10 : ℝ) (95 / 100) ∧ α + sin α = π - a - sin a := by
  have hmono_lhs : StrictMonoOn (fun t : ℝ => t + sin t) (Icc (6 / 10 : ℝ) (95 / 100)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (continuous_id.add continuous_sin).continuousOn ?_
    rw [interior_Icc]
    intro t ht
    have hd : HasDerivAt (fun s : ℝ => s + sin s) (1 + cos t) t :=
      (hasDerivAt_id' t).add (hasDerivAt_sin t)
    rw [hd.deriv]
    have hcp : 0 < cos t :=
      cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_gt_three], by linarith [ht.2, Real.pi_gt_three]⟩
    linarith
  have hmono_rhs : StrictMonoOn (fun t : ℝ => t + sin t) (Icc (4 / 5 : ℝ) (9 / 10)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (continuous_id.add continuous_sin).continuousOn ?_
    rw [interior_Icc]
    intro t ht
    have hd : HasDerivAt (fun s : ℝ => s + sin s) (1 + cos t) t :=
      (hasDerivAt_id' t).add (hasDerivAt_sin t)
    rw [hd.deriv]
    have hcp : 0 < cos t :=
      cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_gt_three], by linarith [ht.2, Real.pi_gt_three]⟩
    linarith
  have hpi_lo : (3.14159265358979323846 : ℝ) < π := Real.pi_gt_d20
  have hpi_hi : π < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  have hsin_60 : sin (6 / 10 : ℝ) ≤ 6 / 10 := (sin_lt (by norm_num)).le
  have hsin_90_ub : sin (9 / 10 : ℝ) ≤ 9 / 10 := (sin_lt (by norm_num)).le
  have hsin_80_lb : (70 / 100 : ℝ) ≤ sin (4 / 5 : ℝ) := by
    have h := sin_le_sinHi7_of_nonpos (g := -(4 / 5 : ℝ)) (by norm_num)
    rw [sin_neg] at h
    unfold sinHi7 at h
    norm_num at h
    linarith
  have hsin_95_lb : (75 / 100 : ℝ) ≤ sin (95 / 100 : ℝ) := by
    have h := sin_le_sinHi7_of_nonpos (g := -(95 / 100 : ℝ)) (by norm_num)
    rw [sin_neg] at h
    unfold sinHi7 at h
    norm_num at h
    linarith
  have hlo : (6 / 10 : ℝ) + sin (6 / 10) ≤ π - a - sin a := by
    have h := hmono_rhs.monotoneOn ha ⟨by norm_num, le_rfl⟩ ha.2
    linarith
  have hhi : π - a - sin a ≤ (95 / 100 : ℝ) + sin (95 / 100) := by
    have h := hmono_rhs.monotoneOn ⟨le_rfl, by norm_num⟩ ha ha.1
    linarith
  obtain ⟨α, hα_mem, hα_eq⟩ := intermediate_value_Icc (by norm_num : (6 / 10 : ℝ) ≤ 95 / 100)
    (continuous_id.add continuous_sin).continuousOn ⟨hlo, hhi⟩
  refine ⟨α, ⟨hα_mem, hα_eq⟩, ?_⟩
  intro β ⟨hβ_mem, hβ_eq⟩
  exact hmono_lhs.injOn hβ_mem hα_mem (hβ_eq.trans hα_eq.symm)

/-- 性质三隐函数 `α(a)`：在 `[0.80, 0.90]` 上满足 `α(a) + sin(α(a)) = π - a - sin a`。 -/
def prop3Alpha (a : ℝ) : ℝ :=
  if h : a ∈ Icc (4 / 5 : ℝ) (9 / 10) then (existsUnique_prop3Alpha h).exists.choose else 0

theorem prop3Alpha_spec {a : ℝ} (ha : a ∈ Icc (4 / 5 : ℝ) (9 / 10)) :
    prop3Alpha a ∈ Icc (6 / 10 : ℝ) (95 / 100) ∧
      prop3Alpha a + sin (prop3Alpha a) = π - a - sin a := by
  unfold prop3Alpha
  rw [dite_eq_left ha]
  exact (existsUnique_prop3Alpha ha).exists.choose_spec

theorem prop3Alpha_unique {a α : ℝ} (ha : a ∈ Icc (4 / 5 : ℝ) (9 / 10))
    (hα : α ∈ Icc (6 / 10 : ℝ) (95 / 100)) (heq : α + sin α = π - a - sin a) :
    α = prop3Alpha a := by
  obtain ⟨_, _, huniq⟩ := existsUnique_prop3Alpha ha
  exact (huniq α ⟨hα, heq⟩).trans (huniq (prop3Alpha a) (prop3Alpha_spec ha)).symm

theorem prop3Alpha_at_A {X : ℝ} (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X) :
    prop3Alpha (prop3A X) = prop3A X := by
  have ⟨hAlo, hAhi⟩ := prop3_A_mem_Ioo hX0 hX1 hdot
  exact (prop3Alpha_unique ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (prop3_switch_eq_at_A hdot)).symm

/-- `α(a)` 在 `[0.80, 0.90]` 上严格递减。 -/
theorem prop3Alpha_strictAntiOn : StrictAntiOn prop3Alpha (Icc (4 / 5 : ℝ) (9 / 10)) := by
  intro a ha b hb hab
  have hsa := prop3Alpha_spec ha
  have hsb := prop3Alpha_spec hb
  have hmono_a : StrictMonoOn (fun t : ℝ => t + sin t) (Icc (4 / 5 : ℝ) (9 / 10)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (continuous_id.add continuous_sin).continuousOn ?_
    rw [interior_Icc]
    intro t ht
    have hd : HasDerivAt (fun s : ℝ => s + sin s) (1 + cos t) t :=
      (hasDerivAt_id' t).add (hasDerivAt_sin t)
    rw [hd.deriv]
    have hcp : 0 < cos t :=
      cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_gt_three], by linarith [ht.2, Real.pi_gt_three]⟩
    linarith
  have hmono_α : StrictMonoOn (fun t : ℝ => t + sin t) (Icc (6 / 10 : ℝ) (95 / 100)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (continuous_id.add continuous_sin).continuousOn ?_
    rw [interior_Icc]
    intro t ht
    have hd : HasDerivAt (fun s : ℝ => s + sin s) (1 + cos t) t :=
      (hasDerivAt_id' t).add (hasDerivAt_sin t)
    rw [hd.deriv]
    have hcp : 0 < cos t :=
      cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_gt_three], by linarith [ht.2, Real.pi_gt_three]⟩
    linarith
  have hrhs_lt : π - b - sin b < π - a - sin a := by linarith [hmono_a ha hb hab]
  by_contra hnot
  push Not at hnot
  have hle : prop3Alpha a + sin (prop3Alpha a) ≤ prop3Alpha b + sin (prop3Alpha b) :=
    hmono_α.monotoneOn hsa.1 hsb.1 hnot
  linarith [hsa.2, hsb.2]

theorem prop3Alpha_continuousAt {a : ℝ} (ha : a ∈ Ioo (4 / 5 : ℝ) (9 / 10)) :
    ContinuousAt prop3Alpha a := by
  have hsa := prop3Alpha_spec (Ioo_subset_Icc_self ha)
  have hmono_α : MonotoneOn (fun t : ℝ => sin t) (Icc (6 / 10 : ℝ) (95 / 100)) := by
    intro u hu v hv huv
    exact sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [hu.1, Real.pi_gt_three]) (by linarith [hv.2, Real.pi_gt_three]) huv
  rw [Metric.continuousAt_iff]
  intro ε hε
  set δ := min (min (a - 4 / 5) (9 / 10 - a)) (ε / 2)
  have hδ : 0 < δ := lt_min (lt_min (by linarith [ha.1]) (by linarith [ha.2])) (by linarith)
  refine ⟨δ, hδ, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have hy_mem : y ∈ Icc (4 / 5 : ℝ) (9 / 10) := by
    have h1 := (abs_lt.mp hy).1
    have h2 := (abs_lt.mp hy).2
    have h3 : δ ≤ a - 4 / 5 := (min_le_left _ _).trans (min_le_left _ _)
    have h4 : δ ≤ 9 / 10 - a := (min_le_left _ _).trans (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩
  have hsy := prop3Alpha_spec hy_mem
  have hsin_lip : |sin y - sin a| ≤ |y - a| := by
    have := Real.lipschitzWith_sin.dist_le_mul y a
    simpa [Real.dist_eq] using this
  have hdiff_rhs : |(π - y - sin y) - (π - a - sin a)| ≤ 2 * |y - a| := by
    calc |(π - y - sin y) - (π - a - sin a)|
        = |-(y - a) - (sin y - sin a)| := by congr 1; ring
      _ ≤ |-(y - a)| + |sin y - sin a| := abs_sub _ _
      _ = |y - a| + |sin y - sin a| := by rw [abs_neg]
      _ ≤ 2 * |y - a| := by linarith
  have hdiff_lhs : |prop3Alpha y - prop3Alpha a| ≤
      |(prop3Alpha y + sin (prop3Alpha y)) - (prop3Alpha a + sin (prop3Alpha a))| := by
    rcases le_total (prop3Alpha y) (prop3Alpha a) with hle | hle
    · have hsle := hmono_α hsy.1 hsa.1 hle
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · have hsle := hmono_α hsa.1 hsy.1 hle
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  rw [hsy.2, hsa.2] at hdiff_lhs
  have hδe : δ ≤ ε / 2 := min_le_right _ _
  linarith

/-- 一阶导公式 `α'(a) = -(1 + cos a) / (1 + cos (α(a)))`。 -/
def prop3AlphaP (a : ℝ) : ℝ :=
  -(1 + cos a) / (1 + cos (prop3Alpha a))

/-- 二阶导公式 `α''(a) = (sin a + sin (α(a)) * α'(a)^2) / (1 + cos (α(a)))`。 -/
def prop3AlphaPP (a : ℝ) : ℝ :=
  (sin a + sin (prop3Alpha a) * (prop3AlphaP a) ^ 2) / (1 + cos (prop3Alpha a))

theorem prop3_one_add_cos_alpha_pos {a : ℝ} (ha : a ∈ Icc (4 / 5 : ℝ) (9 / 10)) :
    0 < 1 + cos (prop3Alpha a) := by
  have hs := (prop3Alpha_spec ha).1
  have hcp : 0 < cos (prop3Alpha a) :=
    cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_gt_three], by linarith [hs.2, Real.pi_gt_three]⟩
  linarith

theorem hasDerivAt_prop3Alpha {a : ℝ} (ha : a ∈ Ioo (4 / 5 : ℝ) (9 / 10)) :
    HasDerivAt prop3Alpha (prop3AlphaP a) a := by
  have hden_pos : 0 < 1 + cos (prop3Alpha a) :=
    prop3_one_add_cos_alpha_pos (Ioo_subset_Icc_self ha)
  have hcont : ContinuousAt prop3Alpha a := prop3Alpha_continuousAt ha
  have hsin_slope : HasDerivAt (fun t : ℝ => t + sin t) (1 + cos (prop3Alpha a)) (prop3Alpha a) :=
    (hasDerivAt_id (prop3Alpha a)).add (hasDerivAt_sin (prop3Alpha a))
  have hne_ev : ∀ᶠ y in 𝓝[≠] a, prop3Alpha y ≠ prop3Alpha a := by
    have hmem_nhd : Ioo (4 / 5 : ℝ) (9 / 10) ∈ 𝓝 a := isOpen_Ioo.mem_nhds ha
    have hmem_w : Ioo (4 / 5 : ℝ) (9 / 10) ∈ 𝓝[≠] a := nhdsWithin_le_nhds hmem_nhd
    filter_upwards [hmem_w, self_mem_nhdsWithin] with y hy hya
    intro heq
    exact hya (prop3Alpha_strictAntiOn.injOn
      (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self ha) heq)
  have hinv_t : Tendsto (fun y => slope (fun t : ℝ => t + sin t) (prop3Alpha a) (prop3Alpha y))
      (𝓝[≠] a) (𝓝 (1 + cos (prop3Alpha a))) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp hsin_slope
    have ht_α : Tendsto prop3Alpha (𝓝[≠] a) (𝓝[≠] (prop3Alpha a)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hcont.tendsto.mono_left nhdsWithin_le_nhds) hne_ev
    exact hs.comp ht_α
  have hrhs_d : HasDerivAt (fun t : ℝ => π - t - sin t) (-(1 + cos a)) a := by
    have h := ((hasDerivAt_const a π).sub (hasDerivAt_id a)).sub (hasDerivAt_sin a)
    exact h.congr_deriv (by ring)
  have hrhs_t : Tendsto (slope (fun t : ℝ => π - t - sin t) a) (𝓝[≠] a) (𝓝 (-(1 + cos a))) :=
    hasDerivAt_iff_tendsto_slope.mp hrhs_d
  have hquot : Tendsto (fun y => slope (fun t : ℝ => π - t - sin t) a y /
      slope (fun t : ℝ => t + sin t) (prop3Alpha a) (prop3Alpha y))
      (𝓝[≠] a) (𝓝 (-(1 + cos a) / (1 + cos (prop3Alpha a)))) :=
    hrhs_t.div hinv_t hden_pos.ne'
  rw [hasDerivAt_iff_tendsto_slope]
  refine hquot.congr' ?_
  have hmem_nhd : Ioo (4 / 5 : ℝ) (9 / 10) ∈ 𝓝 a := isOpen_Ioo.mem_nhds ha
  have hmem_w : Ioo (4 / 5 : ℝ) (9 / 10) ∈ 𝓝[≠] a := nhdsWithin_le_nhds hmem_nhd
  filter_upwards [hmem_w, self_mem_nhdsWithin, hne_ev] with y hy hya hαne
  have hsy := prop3Alpha_spec (Ioo_subset_Icc_self hy)
  have hsa := prop3Alpha_spec (Ioo_subset_Icc_self ha)
  simp only [slope_def_field]
  have hnum_eq : (π - y - sin y) - (π - a - sin a) =
      (prop3Alpha y + sin (prop3Alpha y)) - (prop3Alpha a + sin (prop3Alpha a)) := by
    rw [hsy.2, hsa.2]
  have hdy : y - a ≠ 0 := sub_ne_zero.mpr hya
  have hdα : prop3Alpha y - prop3Alpha a ≠ 0 := sub_ne_zero.mpr hαne
  rw [hnum_eq]
  field_simp [hdy, hdα]
  by_cases hz : (prop3Alpha y + sin (prop3Alpha y)) - (prop3Alpha a + sin (prop3Alpha a)) = 0
  · exfalso
    have : y - a = 0 := by
      have hmono_a : StrictMonoOn (fun t : ℝ => t + sin t) (Icc (4 / 5 : ℝ) (9 / 10)) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
          (continuous_id.add continuous_sin).continuousOn ?_
        rw [interior_Icc]; intro t ht
        have hd : HasDerivAt (fun s : ℝ => s + sin s) (1 + cos t) t :=
          (hasDerivAt_id' t).add (hasDerivAt_sin t)
        rw [hd.deriv]
        have hcp : 0 < cos t :=
          cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_gt_three], by linarith [ht.2, Real.pi_gt_three]⟩
        linarith
      have heq_t : y + sin y = a + sin a := by linarith [hsy.2, hsa.2]
      exact sub_eq_zero.mpr (hmono_a.injOn (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self ha) heq_t)
    exact hdy this
  · field_simp [hz]

theorem prop3AlphaP_at_A {X : ℝ} (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X) :
    prop3AlphaP (prop3A X) = -1 := by
  unfold prop3AlphaP
  rw [prop3Alpha_at_A hX0 hX1 hdot]
  have hpos : 0 < 1 + cos (prop3A X) := by
    have ⟨hAlo, hAhi⟩ := prop3_A_mem_Ioo hX0 hX1 hdot
    have hcp : 0 < cos (prop3A X) :=
      cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    linarith
  field_simp [hpos.ne']

theorem prop3AlphaPP_at_A {X : ℝ} (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X) :
    prop3AlphaPP (prop3A X) = 2 * X / (1 + sin X) := by
  unfold prop3AlphaPP
  rw [prop3AlphaP_at_A hX0 hX1 hdot, prop3Alpha_at_A hX0 hX1 hdot,
      prop3_sin_A_eq_X hdot, prop3_cos_A]
  ring

theorem hasDerivAt_prop3AlphaP {a : ℝ} (ha : a ∈ Ioo (4 / 5 : ℝ) (9 / 10)) :
    HasDerivAt prop3AlphaP (prop3AlphaPP a) a := by
  have hdα := hasDerivAt_prop3Alpha ha
  have hden_pos : 0 < 1 + cos (prop3Alpha a) :=
    prop3_one_add_cos_alpha_pos (Ioo_subset_Icc_self ha)
  have hnum : HasDerivAt (fun t : ℝ => -(1 + cos t)) (sin a) a := by
    have h := ((hasDerivAt_const a (1 : ℝ)).add (hasDerivAt_cos a)).neg
    exact h.congr_deriv (by ring)
  have hden : HasDerivAt (fun t : ℝ => 1 + cos (prop3Alpha t))
      (-sin (prop3Alpha a) * prop3AlphaP a) a := by
    have hc : HasDerivAt (fun t : ℝ => cos (prop3Alpha t))
        (-sin (prop3Alpha a) * prop3AlphaP a) a := hdα.cos
    exact ((hasDerivAt_const a (1 : ℝ)).add hc).congr_deriv (by ring)
  have hdiv := hnum.div hden hden_pos.ne'
  refine hdiv.congr_deriv ?_
  unfold prop3AlphaPP prop3AlphaP at *
  have hne : 1 + cos (prop3Alpha a) ≠ 0 := hden_pos.ne'
  field_simp [hne]
  ring

/-! ## 3. `F_0` 偏导、`prop3Phi` 的一阶相消与二阶导公式 -/

/-- `∂_a F_0(a, z) = -1 + U sin a cos z + cos a K_0(z)` -/
def prop3F1 (U K0v a z : ℝ) : ℝ := -1 + U * sin a * cos z + cos a * K0v
/-- `∂_z F_0(a, z) = U cos a sin z + sin a K_0'(z)` -/
def prop3F2 (U K1v a z : ℝ) : ℝ := U * cos a * sin z + sin a * K1v
/-- `∂_{aa} F_0(a, z) = U cos a cos z - sin a K_0(z)` -/
def prop3F3 (U K0v a z : ℝ) : ℝ := U * cos a * cos z - sin a * K0v
/-- `∂_{az} F_0(a, z) = -U sin a sin z + cos a K_0'(z)` -/
def prop3F4 (U K1v a z : ℝ) : ℝ := -U * sin a * sin z + cos a * K1v
/-- `∂_{zz} F_0(a, z) = U cos a cos z + sin a K_0''(z)` -/
def prop3F5 (U K2v a z : ℝ) : ℝ := U * cos a * cos z + sin a * K2v

theorem prop3F1_at_A {U X K0v : ℝ} (hdot : cos X = X) (hinit : K0v = U * sin X - 1) :
    prop3F1 U K0v (prop3A X) (-X) = U - 1 - sin X := by
  unfold prop3F1
  rw [prop3_sin_A_eq_X hdot, prop3_cos_A, cos_neg, hdot, hinit]
  have hpyth : X ^ 2 + sin X ^ 2 = 1 := by
    calc X ^ 2 + sin X ^ 2 = cos X ^ 2 + sin X ^ 2 := by rw [hdot]
      _ = 1 := cos_sq_add_sin_sq X
  linear_combination U * hpyth

theorem prop3F3_at_A {U X K0v : ℝ} (hdot : cos X = X) (hinit : K0v = U * sin X - 1) :
    prop3F3 U K0v (prop3A X) (-X) = X := by
  unfold prop3F3
  rw [prop3_cos_A, prop3_sin_A_eq_X hdot, cos_neg, hdot, hinit]
  ring

/-- 左移位角 `g(a) = c (a - A) - sin a`。 -/
def prop3G (c X a : ℝ) : ℝ := c * (a - prop3A X) - sin a
/-- 左移位角一阶导 `g'(a) = c - cos a`。 -/
def prop3GP (c a : ℝ) : ℝ := c - cos a
/-- 右移位角 `h(a) = -c (a - A) - sin (α(a))`。 -/
def prop3H (c X a : ℝ) : ℝ := -c * (a - prop3A X) - sin (prop3Alpha a)
/-- 右移位角一阶导 `h'(a) = -c - cos (α(a)) * α'(a)`。 -/
def prop3HP (c a : ℝ) : ℝ := -c - cos (prop3Alpha a) * prop3AlphaP a

/-- 性质三目标函数 `Φ(a) = π + F_0(a, g(a)) + F_0(α(a), h(a))`。 -/
def prop3Phi (U : ℝ) (K0 : ℝ → ℝ) (c X a : ℝ) : ℝ :=
  π + F_0 U K0 a (prop3G c X a) + F_0 U K0 (prop3Alpha a) (prop3H c X a)

/-- `Φ'(a)`（对应 `core/asym.py` 第 146 行）。 -/
def prop3PhiP (U : ℝ) (K0 K1 : ℝ → ℝ) (c X a : ℝ) : ℝ :=
  let g := prop3G c X a
  let h := prop3H c X a
  let α := prop3Alpha a
  let gp := prop3GP c a
  let hp := prop3HP c a
  let αp := prop3AlphaP a
  prop3F1 U (K0 g) a g + gp * prop3F2 U (K1 g) a g +
    αp * prop3F1 U (K0 h) α h + hp * prop3F2 U (K1 h) α h

/-- `Φ''(a)`（对应 `core/asym.py` 第 149–151 行）。 -/
def prop3PhiPP (U : ℝ) (K0 K1 K2 : ℝ → ℝ) (c X a : ℝ) : ℝ :=
  let g := prop3G c X a
  let h := prop3H c X a
  let α := prop3Alpha a
  let gp := prop3GP c a
  let hp := prop3HP c a
  let αp := prop3AlphaP a
  let αpp := prop3AlphaPP a
  (prop3F3 U (K0 g) a g + 2 * gp * prop3F4 U (K1 g) a g + gp ^ 2 * prop3F5 U (K2 g) a g +
      sin a * prop3F2 U (K1 g) a g) +
    (αp ^ 2 * prop3F3 U (K0 h) α h + 2 * αp * hp * prop3F4 U (K1 h) α h +
      hp ^ 2 * prop3F5 U (K2 h) α h + αpp * prop3F1 U (K0 h) α h +
      (sin α * αp ^ 2 - cos α * αpp) * prop3F2 U (K1 h) α h)

theorem prop3G_at_A {c X : ℝ} (hdot : cos X = X) : prop3G c X (prop3A X) = -X := by
  unfold prop3G; rw [prop3_sin_A_eq_X hdot]; ring

theorem prop3H_at_A {c X : ℝ} (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X) :
    prop3H c X (prop3A X) = -X := by
  unfold prop3H; rw [prop3Alpha_at_A hX0 hX1 hdot, prop3_sin_A_eq_X hdot]; ring

theorem prop3HP_at_A {c X : ℝ} (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X) :
    prop3HP c (prop3A X) = -prop3GP c (prop3A X) := by
  unfold prop3HP prop3GP
  rw [prop3Alpha_at_A hX0 hX1 hdot, prop3AlphaP_at_A hX0 hX1 hdot]
  ring

theorem prop3Phi_at_A {U X c : ℝ} {K0 : ℝ → ℝ}
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X) (hinit : K0 (-X) = U * sin X - 1) :
    prop3Phi U K0 c X (prop3A X) = 0 := by
  unfold prop3Phi
  rw [prop3G_at_A hdot, prop3H_at_A hX0 hX1 hdot, prop3Alpha_at_A hX0 hX1 hdot,
      prop3_F0_at_A hdot hinit]
  ring

private theorem hasDerivAt_prop3G (c X a : ℝ) :
    HasDerivAt (prop3G c X) (prop3GP c a) a := by
  unfold prop3G prop3GP
  have h1 := ((hasDerivAt_id a).sub_const (prop3A X)).const_mul c
  exact (h1.sub (hasDerivAt_sin a)).congr_deriv (by ring)

private theorem hasDerivAt_prop3H {c X a : ℝ} (ha : a ∈ Ioo (4 / 5 : ℝ) (9 / 10)) :
    HasDerivAt (prop3H c X) (prop3HP c a) a := by
  unfold prop3H prop3HP
  have h1 := ((hasDerivAt_id a).sub_const (prop3A X)).const_mul (-c)
  have h2 := (hasDerivAt_prop3Alpha ha).sin
  exact (h1.sub h2).congr_deriv (by ring)

private theorem hasDerivAt_F0_comp {U a : ℝ} {K0 K1 : ℝ → ℝ} {α z : ℝ → ℝ} {αp zp : ℝ}
    (hα : HasDerivAt α αp a) (hz : HasDerivAt z zp a)
    (hK0 : HasDerivAt K0 (K1 (z a)) (z a)) :
    HasDerivAt (fun t => F_0 U K0 (α t) (z t))
      (αp * prop3F1 U (K0 (z a)) (α a) (z a) + zp * prop3F2 U (K1 (z a)) (α a) (z a)) a := by
  unfold F_0 prop3F1 prop3F2
  have hcosα := hα.cos
  have hsinα := hα.sin
  have hcosz := hz.cos
  have hKcomp := hK0.comp a hz
  have hmid := (hcosα.const_mul U).mul hcosz
  have hlast := hsinα.mul hKcomp
  exact ((hα.neg.sub hmid).add hlast).congr_deriv (by dsimp only [Function.comp_apply]; ring)

/-- `prop3Phi` 在 `(0.80, 0.90)` 上的精确一阶导数。 -/
theorem hasDerivAt_prop3Phi {U c X a : ℝ} {K0 K1 : ℝ → ℝ}
    (ha : a ∈ Ioo (4 / 5 : ℝ) (9 / 10))
    (hKg : HasDerivAt K0 (K1 (prop3G c X a)) (prop3G c X a))
    (hKh : HasDerivAt K0 (K1 (prop3H c X a)) (prop3H c X a)) :
    HasDerivAt (prop3Phi U K0 c X) (prop3PhiP U K0 K1 c X a) a := by
  have hdL := hasDerivAt_F0_comp (U := U) (K1 := K1) (hasDerivAt_id a) (hasDerivAt_prop3G c X a) hKg
  have hdR := hasDerivAt_F0_comp (U := U) (K1 := K1) (hasDerivAt_prop3Alpha ha) (hasDerivAt_prop3H ha) hKh
  unfold prop3Phi prop3PhiP
  exact (((hasDerivAt_const a π).add hdL).add hdR).congr_deriv (by simp only [id_eq]; ring)

/-- 左端点 `a = A` 处一阶导数精确相消为零（对任意移位斜率 `c` 成立，无需 `K0'(-X)` 的具体值）。 -/
theorem prop3PhiP_at_A {U c X : ℝ} {K0 K1 : ℝ → ℝ}
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X) :
    prop3PhiP U K0 K1 c X (prop3A X) = 0 := by
  unfold prop3PhiP
  rw [prop3G_at_A hdot, prop3H_at_A hX0 hX1 hdot,
      prop3Alpha_at_A hX0 hX1 hdot, prop3AlphaP_at_A hX0 hX1 hdot,
      prop3HP_at_A hX0 hX1 hdot]
  ring

theorem hasDerivAt_prop3Phi_at_A {U c X : ℝ} {K0 K1 : ℝ → ℝ}
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hK : HasDerivAt K0 (K1 (-X)) (-X)) :
    HasDerivAt (prop3Phi U K0 c X) 0 (prop3A X) := by
  have ⟨hAlo, hAhi⟩ := prop3_A_mem_Ioo hX0 hX1 hdot
  have hAmem : prop3A X ∈ Ioo (4 / 5 : ℝ) (9 / 10) := ⟨by linarith, by linarith⟩
  have hKg : HasDerivAt K0 (K1 (prop3G c X (prop3A X))) (prop3G c X (prop3A X)) := by
    rwa [prop3G_at_A hdot]
  have hKh : HasDerivAt K0 (K1 (prop3H c X (prop3A X))) (prop3H c X (prop3A X)) := by
    rwa [prop3H_at_A hX0 hX1 hdot]
  have hd := hasDerivAt_prop3Phi (U := U) (c := c) (X := X) hAmem hKg hKh
  rwa [prop3PhiP_at_A hX0 hX1 hdot] at hd

private theorem hasDerivAt_one_branch_P {U a : ℝ} {K0 K1 K2 : ℝ → ℝ}
    {α z : ℝ → ℝ} {αp αpp zp zpp : ℝ}
    (hα : HasDerivAt α αp a) (hz : HasDerivAt z zp a)
    (hαp : HasDerivAt (fun _ => αp) 0 a → True)
    (hK0 : HasDerivAt K0 (K1 (z a)) (z a))
    (hK1 : HasDerivAt K1 (K2 (z a)) (z a))
    {αpF zpF : ℝ → ℝ}
    (hdαp : HasDerivAt αpF αpp a) (hαp_eq : αpF a = αp)
    (hdzp : HasDerivAt zpF zpp a) (hzp_eq : zpF a = zp) :
    HasDerivAt
      (fun t => αpF t * prop3F1 U (K0 (z t)) (α t) (z t) +
                zpF t * prop3F2 U (K1 (z t)) (α t) (z t))
      (αp ^ 2 * prop3F3 U (K0 (z a)) (α a) (z a) +
        2 * αp * zp * prop3F4 U (K1 (z a)) (α a) (z a) +
        zp ^ 2 * prop3F5 U (K2 (z a)) (α a) (z a) +
        αpp * prop3F1 U (K0 (z a)) (α a) (z a) +
        zpp * prop3F2 U (K1 (z a)) (α a) (z a)) a := by
  have _ := hαp
  have hK0c := hK0.comp a hz
  have hK1c := hK1.comp a hz
  have hdF1 : HasDerivAt (fun t => prop3F1 U (K0 (z t)) (α t) (z t))
      (αp * prop3F3 U (K0 (z a)) (α a) (z a) + zp * prop3F4 U (K1 (z a)) (α a) (z a)) a := by
    unfold prop3F1 prop3F3 prop3F4
    have h1 := ((hα.sin.const_mul U).mul hz.cos)
    have h2 := hα.cos.mul hK0c
    exact (((hasDerivAt_const a (-1 : ℝ)).add h1).add h2).congr_deriv
      (by dsimp only [Function.comp_apply]; ring)
  have hdF2 : HasDerivAt (fun t => prop3F2 U (K1 (z t)) (α t) (z t))
      (αp * prop3F4 U (K1 (z a)) (α a) (z a) + zp * prop3F5 U (K2 (z a)) (α a) (z a)) a := by
    unfold prop3F2 prop3F4 prop3F5
    have h1 := (hα.cos.const_mul U).mul hz.sin
    have h2 := hα.sin.mul hK1c
    exact (h1.add h2).congr_deriv (by dsimp only [Function.comp_apply]; ring)
  have hsum := (hdαp.mul hdF1).add (hdzp.mul hdF2)
  refine hsum.congr_deriv ?_
  rw [hαp_eq, hzp_eq]
  ring

/-- `prop3PhiP` 在 `(0.80, 0.90)` 上的精确导数等于 `prop3PhiPP`。 -/
theorem hasDerivAt_prop3PhiP {U c X a : ℝ} {K0 K1 K2 : ℝ → ℝ}
    (ha : a ∈ Ioo (4 / 5 : ℝ) (9 / 10))
    (hK0g : HasDerivAt K0 (K1 (prop3G c X a)) (prop3G c X a))
    (hK1g : HasDerivAt K1 (K2 (prop3G c X a)) (prop3G c X a))
    (hK0h : HasDerivAt K0 (K1 (prop3H c X a)) (prop3H c X a))
    (hK1h : HasDerivAt K1 (K2 (prop3H c X a)) (prop3H c X a)) :
    HasDerivAt (prop3PhiP U K0 K1 c X) (prop3PhiPP U K0 K1 K2 c X a) a := by
  have hdα := hasDerivAt_prop3Alpha ha
  have hdαp := hasDerivAt_prop3AlphaP ha
  have hdgp : HasDerivAt (prop3GP c) (sin a) a := by
    unfold prop3GP
    exact ((hasDerivAt_const a c).sub (hasDerivAt_cos a)).congr_deriv (by ring)
  have hdhp : HasDerivAt (prop3HP c)
      (sin (prop3Alpha a) * (prop3AlphaP a) ^ 2 - cos (prop3Alpha a) * prop3AlphaPP a) a := by
    unfold prop3HP
    have h1 := hdα.cos.mul hdαp
    exact ((hasDerivAt_const a (-c)).sub h1).congr_deriv (by ring)
  have hdL := hasDerivAt_one_branch_P (U := U) (K0 := K0) (K1 := K1) (K2 := K2)
    (α := id) (z := prop3G c X) (αp := 1) (αpp := 0) (zp := prop3GP c a) (zpp := sin a)
    (hasDerivAt_id a) (hasDerivAt_prop3G c X a) (fun _ => trivial) hK0g hK1g
    (αpF := fun _ => (1 : ℝ)) (hasDerivAt_const a 1) rfl hdgp rfl
  have hdR := hasDerivAt_one_branch_P (U := U) (K0 := K0) (K1 := K1) (K2 := K2)
    (α := prop3Alpha) (z := prop3H c X) (αp := prop3AlphaP a) (αpp := prop3AlphaPP a)
    (zp := prop3HP c a)
    (zpp := sin (prop3Alpha a) * (prop3AlphaP a) ^ 2 - cos (prop3Alpha a) * prop3AlphaPP a)
    hdα (hasDerivAt_prop3H ha) (fun _ => trivial) hK0h hK1h
    hdαp rfl hdhp rfl
  have hsum : HasDerivAt (prop3PhiP U K0 K1 c X) _ a :=
    (hdL.add hdR).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by
        show prop3PhiP U K0 K1 c X t = _
        unfold prop3PhiP; simp only [id_eq, Pi.add_apply]; ring)
  refine hsum.congr_deriv ?_
  unfold prop3PhiPP
  simp only [id_eq]
  ring

/-- 左端点 `a = A` 处 `prop3PhiPP` 的精确简化公式。 -/
theorem prop3PhiPP_at_A_eq {U c X : ℝ} {K0 K1 K2 : ℝ → ℝ}
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hinit : K0 (-X) = U * sin X - 1) :
    prop3PhiPP U K0 K1 K2 c X (prop3A X) =
      2 * (X + 2 * (c - sin X) * (U * X * sin X + sin X * K1 (-X)) +
            (c - sin X) ^ 2 * (U * X * sin X + X * K2 (-X))) +
        (2 * X / (1 + sin X)) * (U * X ^ 2 - 1 - sin X + X * K1 (-X)) := by
  unfold prop3PhiPP
  rw [prop3G_at_A hdot, prop3H_at_A hX0 hX1 hdot,
      prop3Alpha_at_A hX0 hX1 hdot, prop3AlphaP_at_A hX0 hX1 hdot,
      prop3AlphaPP_at_A hX0 hX1 hdot, prop3HP_at_A hX0 hX1 hdot]
  dsimp only
  have hF1 := prop3F1_at_A (U := U) hdot hinit
  have hF3 := prop3F3_at_A (U := U) hdot hinit
  rw [hF1, hF3]
  unfold prop3GP prop3F2 prop3F4 prop3F5
  rw [prop3_sin_A_eq_X hdot, prop3_cos_A, sin_neg, cos_neg, hdot]
  have hden : 1 + sin X ≠ 0 := by
    have : 0 < sin X := sin_pos_of_pos_of_lt_pi hX0 (by linarith [Real.pi_gt_three])
    linarith
  have hpyth : X ^ 2 + sin X ^ 2 = 1 := by
    calc X ^ 2 + sin X ^ 2 = cos X ^ 2 + sin X ^ 2 := by rw [hdot]
      _ = 1 := cos_sq_add_sin_sq X
  have hsub : U - 1 - sin X + (-U * sin X ^ 2 + X * K1 (-X)) =
      U * X ^ 2 - 1 - sin X + X * K1 (-X) := by
    linear_combination U * (-hpyth)
  field_simp [hden]
  linear_combination (2 * X) * hsub

/-! ## 4. 将左端点邻域目标归约为二阶导上界 -/

/-- 若 `[A, b] ⊆ (0.80, 0.90)` 上 `prop3PhiPP ≤ 0`，则 `[A, b]` 上 `prop3Phi ≤ 0`。 -/
theorem prop3Phi_nonpos_of_pp_nonpos {U c X b : ℝ} {K0 K1 K2 : ℝ → ℝ}
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X) (hinit : K0 (-X) = U * sin X - 1)
    (hb_lo : prop3A X ≤ b) (hb_hi : b < 9 / 10)
    (hK0g : ∀ a ∈ Icc (prop3A X) b, HasDerivAt K0 (K1 (prop3G c X a)) (prop3G c X a))
    (hK1g : ∀ a ∈ Icc (prop3A X) b, HasDerivAt K1 (K2 (prop3G c X a)) (prop3G c X a))
    (hK0h : ∀ a ∈ Icc (prop3A X) b, HasDerivAt K0 (K1 (prop3H c X a)) (prop3H c X a))
    (hK1h : ∀ a ∈ Icc (prop3A X) b, HasDerivAt K1 (K2 (prop3H c X a)) (prop3H c X a))
    (hpp : ∀ a ∈ Icc (prop3A X) b, prop3PhiPP U K0 K1 K2 c X a ≤ 0) :
    ∀ a ∈ Icc (prop3A X) b, prop3Phi U K0 c X a ≤ 0 := by
  have ⟨hAlo, _⟩ := prop3_A_mem_Ioo hX0 hX1 hdot
  have hsub : Icc (prop3A X) b ⊆ Ioo (4 / 5 : ℝ) (9 / 10) := fun a ha =>
    ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hP_anti : AntitoneOn (prop3PhiP U K0 K1 c X) (Icc (prop3A X) b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun a ha => (hasDerivAt_prop3PhiP (hsub ha) (hK0g a ha) (hK1g a ha)
        (hK0h a ha) (hK1h a ha)).continuousAt.continuousWithinAt)
      (fun a ha => (hasDerivAt_prop3PhiP (hsub (interior_subset ha))
        (hK0g a (interior_subset ha)) (hK1g a (interior_subset ha))
        (hK0h a (interior_subset ha)) (hK1h a (interior_subset ha))).differentiableAt.differentiableWithinAt)
      (fun a ha => by
        rw [(hasDerivAt_prop3PhiP (hsub (interior_subset ha))
          (hK0g a (interior_subset ha)) (hK1g a (interior_subset ha))
          (hK0h a (interior_subset ha)) (hK1h a (interior_subset ha))).deriv]
        exact hpp a (interior_subset ha))
  have hΦ_anti : AntitoneOn (prop3Phi U K0 c X) (Icc (prop3A X) b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun a ha => (hasDerivAt_prop3Phi (hsub ha) (hK0g a ha) (hK0h a ha)).continuousAt.continuousWithinAt)
      (fun a ha => (hasDerivAt_prop3Phi (hsub (interior_subset ha))
        (hK0g a (interior_subset ha)) (hK0h a (interior_subset ha))).differentiableAt.differentiableWithinAt)
      (fun a ha => by
        rw [(hasDerivAt_prop3Phi (hsub (interior_subset ha))
          (hK0g a (interior_subset ha)) (hK0h a (interior_subset ha))).deriv]
        have hle := hP_anti ⟨le_rfl, hb_lo⟩ (interior_subset ha) (interior_subset ha).1
        rwa [prop3PhiP_at_A hX0 hX1 hdot] at hle)
  intro a ha
  have hle := hΦ_anti ⟨le_rfl, hb_lo⟩ ha ha.1
  rwa [prop3Phi_at_A hX0 hX1 hdot hinit] at hle

/-- 若 `[A, b]` 上严格 `prop3PhiPP < 0`，则 `(A, b]` 上严格 `prop3Phi < 0`（用于左邻域严格脱开零点）。 -/
theorem prop3Phi_neg_of_pp_neg {U c X b : ℝ} {K0 K1 K2 : ℝ → ℝ}
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X) (hinit : K0 (-X) = U * sin X - 1)
    (hb_hi : b < 9 / 10)
    (hK0g : ∀ a ∈ Icc (prop3A X) b, HasDerivAt K0 (K1 (prop3G c X a)) (prop3G c X a))
    (hK1g : ∀ a ∈ Icc (prop3A X) b, HasDerivAt K1 (K2 (prop3G c X a)) (prop3G c X a))
    (hK0h : ∀ a ∈ Icc (prop3A X) b, HasDerivAt K0 (K1 (prop3H c X a)) (prop3H c X a))
    (hK1h : ∀ a ∈ Icc (prop3A X) b, HasDerivAt K1 (K2 (prop3H c X a)) (prop3H c X a))
    (hpp : ∀ a ∈ Icc (prop3A X) b, prop3PhiPP U K0 K1 K2 c X a < 0) :
    ∀ a ∈ Ioc (prop3A X) b, prop3Phi U K0 c X a < 0 := by
  have ⟨hAlo, _⟩ := prop3_A_mem_Ioo hX0 hX1 hdot
  intro a ha
  have hsub : Icc (prop3A X) b ⊆ Ioo (4 / 5 : ℝ) (9 / 10) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hP_anti : StrictAntiOn (prop3PhiP U K0 K1 c X) (Icc (prop3A X) b) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t ht => (hasDerivAt_prop3PhiP (hsub ht) (hK0g t ht) (hK1g t ht)
        (hK0h t ht) (hK1h t ht)).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [(hasDerivAt_prop3PhiP (hsub (interior_subset ht))
          (hK0g t (interior_subset ht)) (hK1g t (interior_subset ht))
          (hK0h t (interior_subset ht)) (hK1h t (interior_subset ht))).deriv]
        exact hpp t (interior_subset ht))
  have hΦ_anti : StrictAntiOn (prop3Phi U K0 c X) (Icc (prop3A X) b) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t ht => (hasDerivAt_prop3Phi (hsub ht) (hK0g t ht) (hK0h t ht)).continuousAt.continuousWithinAt)
      (fun t ht => by
        have ht_icc : t ∈ Icc (prop3A X) b := interior_subset ht
        rw [interior_Icc] at ht
        rw [(hasDerivAt_prop3Phi (hsub ht_icc) (hK0g t ht_icc) (hK0h t ht_icc)).deriv]
        have hlt := hP_anti ⟨le_rfl, ha.1.le.trans ha.2⟩ ht_icc ht.1
        rwa [prop3PhiP_at_A hX0 hX1 hdot] at hlt)
  have hlt := hΦ_anti ⟨le_rfl, ha.1.le.trans ha.2⟩ ⟨ha.1.le, ha.2⟩ ha.1
  rwa [prop3Phi_at_A hX0 hX1 hdot hinit] at hlt

/-- 拆分归约：近 `A` 段 `[A, b]` 用二阶导非正，外段 `[b, A + 0.037]` 用直接区间/中值检验。 -/
theorem prop3Phi_nonpos_of_split {U c X b : ℝ} {K0 K1 K2 : ℝ → ℝ}
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X) (hinit : K0 (-X) = U * sin X - 1)
    (hb_lo : prop3A X ≤ b) (hb_hi : b ≤ prop3A X + prop3Rad)
    (hK0g : ∀ a ∈ Icc (prop3A X) b, HasDerivAt K0 (K1 (prop3G c X a)) (prop3G c X a))
    (hK1g : ∀ a ∈ Icc (prop3A X) b, HasDerivAt K1 (K2 (prop3G c X a)) (prop3G c X a))
    (hK0h : ∀ a ∈ Icc (prop3A X) b, HasDerivAt K0 (K1 (prop3H c X a)) (prop3H c X a))
    (hK1h : ∀ a ∈ Icc (prop3A X) b, HasDerivAt K1 (K2 (prop3H c X a)) (prop3H c X a))
    (hnear : ∀ a ∈ Icc (prop3A X) b, prop3PhiPP U K0 K1 K2 c X a ≤ 0)
    (htail : ∀ a ∈ Icc b (prop3A X + prop3Rad), prop3Phi U K0 c X a ≤ 0) :
    ∀ a ∈ Icc (prop3A X) (prop3A X + prop3Rad), prop3Phi U K0 c X a ≤ 0 := by
  have hlt9 : b < 9 / 10 := (prop3_dom_subset hX0 hX1 hdot ⟨hb_lo, hb_hi⟩).2
  have hn := prop3Phi_nonpos_of_pp_nonpos hX0 hX1 hdot hinit hb_lo hlt9
    hK0g hK1g hK0h hK1h hnear
  intro a ha
  by_cases hle : a ≤ b
  · exact hn a ⟨ha.1, hle⟩
  · exact htail a ⟨le_of_not_ge hle, ha.2⟩

/-- 连续性推论：若 `K0''` 在 `-X` 处连续且 `prop3PhiPP(A) < 0`，则存在正右邻域使 `prop3Phi < 0`。 -/
theorem prop3Phi_neg_near_A_of_continuous {U c X : ℝ} {K0 K1 K2 : ℝ → ℝ}
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X) (hinit : K0 (-X) = U * sin X - 1)
    (hK0_ev : ∀ᶠ z in 𝓝 (-X), HasDerivAt K0 (K1 z) z)
    (hK1_ev : ∀ᶠ z in 𝓝 (-X), HasDerivAt K1 (K2 z) z)
    (hK2_cont : ContinuousAt K2 (-X))
    (hppA : prop3PhiPP U K0 K1 K2 c X (prop3A X) < 0) :
    ∃ δ : ℝ, 0 < δ ∧ prop3A X + δ ≤ prop3A X + prop3Rad ∧
      ∀ a ∈ Ioc (prop3A X) (prop3A X + δ), prop3Phi U K0 c X a < 0 := by
  set A := prop3A X
  have ⟨hAlo, hAhi⟩ := prop3_A_mem_Ioo hX0 hX1 hdot
  have hA_mem : A ∈ Ioo (4 / 5 : ℝ) (9 / 10) := ⟨by linarith, by linarith⟩
  have hcg : ContinuousAt (prop3G c X) A := (hasDerivAt_prop3G c X A).continuousAt
  have hch : ContinuousAt (prop3H c X) A := (hasDerivAt_prop3H hA_mem).continuousAt
  have hcα : ContinuousAt prop3Alpha A := prop3Alpha_continuousAt hA_mem
  have hcαp : ContinuousAt prop3AlphaP A := (hasDerivAt_prop3AlphaP hA_mem).continuousAt
  have hcαpp : ContinuousAt prop3AlphaPP A := by
    unfold prop3AlphaPP
    have hden_ne : 1 + cos (prop3Alpha A) ≠ 0 :=
      (prop3_one_add_cos_alpha_pos (Ioo_subset_Icc_self hA_mem)).ne'
    exact (continuous_sin.continuousAt.add
      ((continuous_sin.continuousAt.comp hcα).mul (hcαp.pow 2))).div
      (continuousAt_const.add (continuous_cos.continuousAt.comp hcα)) hden_ne
  have hK0_cont : ContinuousAt K0 (-X) := hK0_ev.self_of_nhds.continuousAt
  have hK1_cont : ContinuousAt K1 (-X) := hK1_ev.self_of_nhds.continuousAt
  have hK0g_c : ContinuousAt (fun a => K0 (prop3G c X a)) A :=
    (by rw [prop3G_at_A hdot]; exact hK0_cont : ContinuousAt K0 (prop3G c X A)).comp hcg
  have hK1g_c : ContinuousAt (fun a => K1 (prop3G c X a)) A :=
    (by rw [prop3G_at_A hdot]; exact hK1_cont : ContinuousAt K1 (prop3G c X A)).comp hcg
  have hK2g_c : ContinuousAt (fun a => K2 (prop3G c X a)) A :=
    (by rw [prop3G_at_A hdot]; exact hK2_cont : ContinuousAt K2 (prop3G c X A)).comp hcg
  have hK0h_c : ContinuousAt (fun a => K0 (prop3H c X a)) A :=
    (by rw [prop3H_at_A hX0 hX1 hdot]; exact hK0_cont : ContinuousAt K0 (prop3H c X A)).comp hch
  have hK1h_c : ContinuousAt (fun a => K1 (prop3H c X a)) A :=
    (by rw [prop3H_at_A hX0 hX1 hdot]; exact hK1_cont : ContinuousAt K1 (prop3H c X A)).comp hch
  have hK2h_c : ContinuousAt (fun a => K2 (prop3H c X a)) A :=
    (by rw [prop3H_at_A hX0 hX1 hdot]; exact hK2_cont : ContinuousAt K2 (prop3H c X A)).comp hch
  have hcgp : ContinuousAt (prop3GP c) A := continuousAt_const.sub continuous_cos.continuousAt
  have hchp : ContinuousAt (prop3HP c) A :=
    continuousAt_const.sub ((continuous_cos.continuousAt.comp hcα).mul hcαp)
  have hca_s : ContinuousAt (fun a => sin a) A := continuous_sin.continuousAt
  have hca_c : ContinuousAt (fun a => cos a) A := continuous_cos.continuousAt
  have hcg_s : ContinuousAt (fun a => sin (prop3G c X a)) A := continuous_sin.continuousAt.comp hcg
  have hcg_c : ContinuousAt (fun a => cos (prop3G c X a)) A := continuous_cos.continuousAt.comp hcg
  have hch_s : ContinuousAt (fun a => sin (prop3H c X a)) A := continuous_sin.continuousAt.comp hch
  have hch_c : ContinuousAt (fun a => cos (prop3H c X a)) A := continuous_cos.continuousAt.comp hch
  have hcα_s : ContinuousAt (fun a => sin (prop3Alpha a)) A := continuous_sin.continuousAt.comp hcα
  have hcα_c : ContinuousAt (fun a => cos (prop3Alpha a)) A := continuous_cos.continuousAt.comp hcα
  have hF3g_c : ContinuousAt (fun a => prop3F3 U (K0 (prop3G c X a)) a (prop3G c X a)) A := by
    unfold prop3F3; exact ((continuousAt_const.mul hca_c).mul hcg_c).sub (hca_s.mul hK0g_c)
  have hF4g_c : ContinuousAt (fun a => prop3F4 U (K1 (prop3G c X a)) a (prop3G c X a)) A := by
    unfold prop3F4; exact ((continuousAt_const.mul hca_s).mul hcg_s).add (hca_c.mul hK1g_c)
  have hF5g_c : ContinuousAt (fun a => prop3F5 U (K2 (prop3G c X a)) a (prop3G c X a)) A := by
    unfold prop3F5; exact ((continuousAt_const.mul hca_c).mul hcg_c).add (hca_s.mul hK2g_c)
  have hF2g_c : ContinuousAt (fun a => prop3F2 U (K1 (prop3G c X a)) a (prop3G c X a)) A := by
    unfold prop3F2; exact ((continuousAt_const.mul hca_c).mul hcg_s).add (hca_s.mul hK1g_c)
  have hF1h_c : ContinuousAt (fun a => prop3F1 U (K0 (prop3H c X a)) (prop3Alpha a) (prop3H c X a)) A := by
    unfold prop3F1
    exact (continuousAt_const.add ((continuousAt_const.mul hcα_s).mul hch_c)).add (hcα_c.mul hK0h_c)
  have hF2h_c : ContinuousAt (fun a => prop3F2 U (K1 (prop3H c X a)) (prop3Alpha a) (prop3H c X a)) A := by
    unfold prop3F2; exact ((continuousAt_const.mul hcα_c).mul hch_s).add (hcα_s.mul hK1h_c)
  have hF3h_c : ContinuousAt (fun a => prop3F3 U (K0 (prop3H c X a)) (prop3Alpha a) (prop3H c X a)) A := by
    unfold prop3F3; exact ((continuousAt_const.mul hcα_c).mul hch_c).sub (hcα_s.mul hK0h_c)
  have hF4h_c : ContinuousAt (fun a => prop3F4 U (K1 (prop3H c X a)) (prop3Alpha a) (prop3H c X a)) A := by
    unfold prop3F4; exact ((continuousAt_const.mul hcα_s).mul hch_s).add (hcα_c.mul hK1h_c)
  have hF5h_c : ContinuousAt (fun a => prop3F5 U (K2 (prop3H c X a)) (prop3Alpha a) (prop3H c X a)) A := by
    unfold prop3F5; exact ((continuousAt_const.mul hcα_c).mul hch_c).add (hcα_s.mul hK2h_c)
  have hpp_cont : ContinuousAt (prop3PhiPP U K0 K1 K2 c X) A := by
    unfold prop3PhiPP
    have h2c : ContinuousAt (fun _ : ℝ => (2 : ℝ)) A := continuousAt_const
    have hL := ((hF3g_c.add ((h2c.mul hcgp).mul hF4g_c)).add
      ((hcgp.pow 2).mul hF5g_c)).add (hca_s.mul hF2g_c)
    have hR := ((((hcαp.pow 2).mul hF3h_c).add
      (((h2c.mul hcαp).mul hchp).mul hF4h_c)).add
      ((hchp.pow 2).mul hF5h_c)).add (hcαpp.mul hF1h_c) |>.add
      (((hcα_s.mul (hcαp.pow 2)).sub (hcα_c.mul hcαpp)).mul hF2h_c)
    exact hL.add hR
  have hev_neg : ∀ᶠ a in 𝓝 A, prop3PhiPP U K0 K1 K2 c X a < 0 :=
    hpp_cont.eventually (Iio_mem_nhds hppA)
  have hev_g0 : ∀ᶠ a in 𝓝 A, HasDerivAt K0 (K1 (prop3G c X a)) (prop3G c X a) :=
    (by rw [← prop3G_at_A hdot]; exact hcg.tendsto : Tendsto (prop3G c X) (𝓝 A) (𝓝 (-X))).eventually hK0_ev
  have hev_g1 : ∀ᶠ a in 𝓝 A, HasDerivAt K1 (K2 (prop3G c X a)) (prop3G c X a) :=
    (by rw [← prop3G_at_A hdot]; exact hcg.tendsto : Tendsto (prop3G c X) (𝓝 A) (𝓝 (-X))).eventually hK1_ev
  have hev_h0 : ∀ᶠ a in 𝓝 A, HasDerivAt K0 (K1 (prop3H c X a)) (prop3H c X a) :=
    (by rw [← prop3H_at_A hX0 hX1 hdot]; exact hch.tendsto : Tendsto (prop3H c X) (𝓝 A) (𝓝 (-X))).eventually hK0_ev
  have hev_h1 : ∀ᶠ a in 𝓝 A, HasDerivAt K1 (K2 (prop3H c X a)) (prop3H c X a) :=
    (by rw [← prop3H_at_A hX0 hX1 hdot]; exact hch.tendsto : Tendsto (prop3H c X) (𝓝 A) (𝓝 (-X))).eventually hK1_ev
  have hev_all := hev_neg.and (hev_g0.and (hev_g1.and (hev_h0.and hev_h1)))
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp hev_all
  set δ := min (r / 2) prop3Rad
  have hδ_pos : 0 < δ := lt_min (by linarith) (by unfold prop3Rad; norm_num)
  have hδ_le_rad : δ ≤ prop3Rad := min_le_right _ _
  have hmem_ball : ∀ a ∈ Icc A (A + δ), a ∈ Metric.ball A r := by
    intro a ha
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [ha.1])]
    have : δ ≤ r / 2 := min_le_left _ _
    linarith [ha.2]
  refine ⟨δ, hδ_pos, by linarith, ?_⟩
  exact prop3Phi_neg_of_pp_neg hX0 hX1 hdot hinit
    (by unfold prop3Rad at hδ_le_rad; linarith)
    (fun a ha => (hr (hmem_ball a ha)).2.1)
    (fun a ha => (hr (hmem_ball a ha)).2.2.1)
    (fun a ha => (hr (hmem_ball a ha)).2.2.2.1)
    (fun a ha => (hr (hmem_ball a ha)).2.2.2.2)
    (fun a ha => (hr (hmem_ball a ha)).1)

/-! ## 5. 对接真实条带 ODE（`DT.odeK0`、`DT.odeDen`、`DT.odeR`）与 `prop3PhiPP(A) < 0` 严格证明 -/

/-- `K_0'(g) = D_0(U, g, x(g))`（与 `arbproof.py` L27、`Lean18M.odeD0` 一致）。 -/
def prop3OdeD0 (U g x : ℝ) : ℝ :=
  (U * (cos g + x * (1 - x ^ 2) * sin g) - x) / (Real.sqrt (1 - x ^ 2)) ^ 3

/-- `K_0''(g) = H_0(U, g, x(g))`（与 `arbproof.py` L27、`Lean18M.odeH0` 一致）。 -/
def prop3OdeH0 (U g x : ℝ) : ℝ :=
  ((2 - x ^ 2) * U * x * cos g - 1) / (Real.sqrt (1 - x ^ 2)) ^ 3

/-- 沿真实条带 ODE `x' = DT.odeR U g x`，精确成立 `d/dg (odeK0 U g (x g)) = prop3OdeD0 U g (x g)`。 -/
theorem hasDerivAt_odeK0_along_ODE {U g : ℝ} {x : ℝ → ℝ}
    (hx_lt : 0 < 1 - (x g) ^ 2)
    (hden : DT.odeDen U g (x g) ≠ 0)
    (hd_x : HasDerivAt x (DT.odeR U g (x g)) g) :
    HasDerivAt (fun t => DT.odeK0 U t (x t)) (prop3OdeD0 U g (x g)) g := by
  set y := x g
  have hsq_pos : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr hx_lt
  have hsq_ne : Real.sqrt (1 - y ^ 2) ≠ 0 := hsq_pos.ne'
  have hsq_sq : (Real.sqrt (1 - y ^ 2)) ^ 2 = 1 - y ^ 2 := Real.sq_sqrt hx_lt.le
  have h1y : HasDerivAt (fun t => 1 - (x t) ^ 2) (-2 * y * DT.odeR U g y) g :=
    ((hasDerivAt_const g (1 : ℝ)).sub (hd_x.pow 2)).congr_deriv
      (by change 0 - ((2 : ℕ) : ℝ) * y ^ (2 - 1) * DT.odeR U g y = _; norm_num)
  have hsqrt : HasDerivAt (fun t => Real.sqrt (1 - (x t) ^ 2))
      ((-2 * y * DT.odeR U g y) / (2 * Real.sqrt (1 - y ^ 2))) g :=
    h1y.sqrt hx_lt.ne'
  have hden_d : HasDerivAt (fun t => (Real.sqrt (1 - (x t) ^ 2)) ^ 3)
      (3 * (Real.sqrt (1 - y ^ 2)) ^ 2 * ((-2 * y * DT.odeR U g y) / (2 * Real.sqrt (1 - y ^ 2)))) g :=
    (hsqrt.pow 3).congr_deriv (by change ((3 : ℕ) : ℝ) * (Real.sqrt (1 - y ^ 2)) ^ (3 - 1) * _ = _; norm_num)
  have hnum_d : HasDerivAt
      (fun t => 1 - 2 * (x t) ^ 2 + U * ((x t) ^ 3 * cos t + (1 - (x t) ^ 2) * sin t))
      (-4 * y * DT.odeR U g y +
        U * ((3 * y ^ 2 * DT.odeR U g y * cos g - y ^ 3 * sin g) +
          (-2 * y * DT.odeR U g y * sin g + (1 - y ^ 2) * cos g))) g := by
    have ha := (hasDerivAt_const g (1 : ℝ)).sub ((hd_x.pow 2).const_mul 2)
    have hb1 := (hd_x.pow 3).mul (hasDerivAt_cos g)
    have hb2 := h1y.mul (hasDerivAt_sin g)
    exact (ha.add ((hb1.add hb2).const_mul U)).congr_deriv
      (by change (0 - 2 * (((2 : ℕ) : ℝ) * y ^ (2 - 1) * DT.odeR U g y)) + _ = _; norm_num; ring)
  refine (hnum_d.div hden_d (pow_ne_zero 3 hsq_ne)).congr_deriv ?_
  have hxg : x g = y := rfl
  rw [hxg]
  unfold prop3OdeD0 DT.odeR DT.odeNum
  have hden' : DT.odeDen U g y ≠ 0 := hden
  unfold DT.odeDen at hden' ⊢
  have hpow3 : Real.sqrt (1 - y ^ 2) ^ 3 = (1 - y ^ 2) * Real.sqrt (1 - y ^ 2) := by
    calc Real.sqrt (1 - y ^ 2) ^ 3 = Real.sqrt (1 - y ^ 2) ^ 2 * Real.sqrt (1 - y ^ 2) := by ring
      _ = (1 - y ^ 2) * Real.sqrt (1 - y ^ 2) := by rw [hsq_sq]
  have hy_ne : 1 - y ^ 2 ≠ 0 := hx_lt.ne'
  simp only [hpow3]
  generalize hD : 1 + 2 * y ^ 2 - U * (3 * y * cos g + (1 - y ^ 2) * sin g) = D at hden' ⊢
  field_simp [hsq_ne, hy_ne, hden']
  rw [← hD]
  ring

/-- 沿真实条带 ODE `x' = DT.odeR U g x`，精确成立 `d/dg (prop3OdeD0 U g (x g)) = prop3OdeH0 U g (x g)`。 -/
theorem hasDerivAt_odeD0_along_ODE {U g : ℝ} {x : ℝ → ℝ}
    (hx_lt : 0 < 1 - (x g) ^ 2)
    (hden : DT.odeDen U g (x g) ≠ 0)
    (hd_x : HasDerivAt x (DT.odeR U g (x g)) g) :
    HasDerivAt (fun t => prop3OdeD0 U t (x t)) (prop3OdeH0 U g (x g)) g := by
  set y := x g
  have hsq_pos : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr hx_lt
  have hsq_ne : Real.sqrt (1 - y ^ 2) ≠ 0 := hsq_pos.ne'
  have hsq_sq : (Real.sqrt (1 - y ^ 2)) ^ 2 = 1 - y ^ 2 := Real.sq_sqrt hx_lt.le
  have h1y : HasDerivAt (fun t => 1 - (x t) ^ 2) (-2 * y * DT.odeR U g y) g :=
    ((hasDerivAt_const g (1 : ℝ)).sub (hd_x.pow 2)).congr_deriv
      (by change 0 - ((2 : ℕ) : ℝ) * y ^ (2 - 1) * DT.odeR U g y = _; norm_num)
  have hsqrt : HasDerivAt (fun t => Real.sqrt (1 - (x t) ^ 2))
      ((-2 * y * DT.odeR U g y) / (2 * Real.sqrt (1 - y ^ 2))) g :=
    h1y.sqrt hx_lt.ne'
  have hden_d : HasDerivAt (fun t => (Real.sqrt (1 - (x t) ^ 2)) ^ 3)
      (3 * (Real.sqrt (1 - y ^ 2)) ^ 2 * ((-2 * y * DT.odeR U g y) / (2 * Real.sqrt (1 - y ^ 2)))) g :=
    (hsqrt.pow 3).congr_deriv (by change ((3 : ℕ) : ℝ) * (Real.sqrt (1 - y ^ 2)) ^ (3 - 1) * _ = _; norm_num)
  have hnum_d : HasDerivAt
      (fun t => U * (cos t + x t * (1 - (x t) ^ 2) * sin t) - x t)
      (U * (-sin g +
          ((DT.odeR U g y * (1 - y ^ 2) + y * (-2 * y * DT.odeR U g y)) * sin g +
            y * (1 - y ^ 2) * cos g)) - DT.odeR U g y) g := by
    have hprod := (hd_x.mul h1y).mul (hasDerivAt_sin g)
    have hsum := (hasDerivAt_cos g).add hprod
    exact ((hsum.const_mul U).sub hd_x).congr_deriv
      (by change U * (-sin g + ((DT.odeR U g y * (1 - y ^ 2) + y * (-2 * y * DT.odeR U g y)) * sin g +
        y * (1 - y ^ 2) * cos g)) - DT.odeR U g y = _; ring)
  refine (hnum_d.div hden_d (pow_ne_zero 3 hsq_ne)).congr_deriv ?_
  have hxg : x g = y := rfl
  rw [hxg]
  unfold prop3OdeH0 DT.odeR DT.odeNum
  have hden' : DT.odeDen U g y ≠ 0 := hden
  unfold DT.odeDen at hden' ⊢
  have hpow3 : Real.sqrt (1 - y ^ 2) ^ 3 = (1 - y ^ 2) * Real.sqrt (1 - y ^ 2) := by
    calc Real.sqrt (1 - y ^ 2) ^ 3 = Real.sqrt (1 - y ^ 2) ^ 2 * Real.sqrt (1 - y ^ 2) := by ring
      _ = (1 - y ^ 2) * Real.sqrt (1 - y ^ 2) := by rw [hsq_sq]
  have hy_ne : 1 - y ^ 2 ≠ 0 := hx_lt.ne'
  simp only [hpow3]
  generalize hD : 1 + 2 * y ^ 2 - U * (3 * y * cos g + (1 - y ^ 2) * sin g) = D at hden' ⊢
  field_simp [hsq_ne, hy_ne, hden']
  rw [← hD]
  ring

/-- Dottie `X` 处 `sin X` 的紧致初等界（复用 `Lean17J` 的 Maclaurin 界）。 -/
private theorem dottie_sin_X_bounds {X : ℝ} (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X) :
    (673611 / 1000000 : ℝ) ≤ sin X ∧ sin X ≤ (673614 / 1000000 : ℝ) := by
  have ⟨hXlo, hXhi⟩ := DT.Lean17J.dottie_X_bounds hX0 hX1 hdot
  have hX2_lo : (546246 / 1000000 : ℝ) ≤ X ^ 2 := by nlinarith
  have hX2_hi : X ^ 2 ≤ (546249 / 1000000 : ℝ) := by nlinarith
  have hX3_lo : (403722 / 1000000 : ℝ) ≤ X ^ 3 := by
    calc (403722 / 1000000 : ℝ) ≤ (546246 / 1000000) * (739085 / 1000000) := by norm_num
      _ ≤ X ^ 2 * X := mul_le_mul hX2_lo hXlo.le (by norm_num) (by linarith)
      _ = X ^ 3 := by ring
  have hX3_hi : X ^ 3 ≤ (403726 / 1000000 : ℝ) := by
    calc X ^ 3 = X ^ 2 * X := by ring
      _ ≤ (546249 / 1000000) * (739086 / 1000000) := mul_le_mul hX2_hi hXhi.le hX0.le (by norm_num)
      _ ≤ 403726 / 1000000 := by norm_num
  have hX5_lo : (220531 / 1000000 : ℝ) ≤ X ^ 5 := by
    calc (220531 / 1000000 : ℝ) ≤ (403722 / 1000000) * (546246 / 1000000) := by norm_num
      _ ≤ X ^ 3 * X ^ 2 := mul_le_mul hX3_lo hX2_lo (by norm_num) (by linarith)
      _ = X ^ 5 := by ring
  have hX5_hi : X ^ 5 ≤ (220536 / 1000000 : ℝ) := by
    calc X ^ 5 = X ^ 3 * X ^ 2 := by ring
      _ ≤ (403726 / 1000000) * (546249 / 1000000) := mul_le_mul hX3_hi hX2_hi (by positivity) (by norm_num)
      _ ≤ 220536 / 1000000 := by norm_num
  have hX7_lo : (120464 / 1000000 : ℝ) ≤ X ^ 7 := by
    calc (120464 / 1000000 : ℝ) ≤ (220531 / 1000000) * (546246 / 1000000) := by norm_num
      _ ≤ X ^ 5 * X ^ 2 := mul_le_mul hX5_lo hX2_lo (by norm_num) (by linarith)
      _ = X ^ 7 := by ring
  have hX7_hi : X ^ 7 ≤ (120468 / 1000000 : ℝ) := by
    calc X ^ 7 = X ^ 5 * X ^ 2 := by ring
      _ ≤ (220536 / 1000000) * (546249 / 1000000) := mul_le_mul hX5_hi hX2_hi (by positivity) (by norm_num)
      _ ≤ 120468 / 1000000 := by norm_num
  have hX9_hi : X ^ 9 ≤ (65806 / 1000000 : ℝ) := by
    calc X ^ 9 = X ^ 7 * X ^ 2 := by ring
      _ ≤ (120468 / 1000000) * (546249 / 1000000) := mul_le_mul hX7_hi hX2_hi (by positivity) (by norm_num)
      _ ≤ 65806 / 1000000 := by norm_num
  constructor
  · have h2 : sin (-X) ≤ sinHi7 (-X) := sin_le_sinHi7_of_nonpos (by linarith)
    rw [sin_neg] at h2
    have heq : sinHi7 (-X) = -X + X ^ 3 / 6 - X ^ 5 / 120 + X ^ 7 / 5040 := by
      unfold sinHi7; ring
    rw [heq] at h2; linarith
  · have h1 : sinLo9 (-X) ≤ sin (-X) := sinLo9_le_sin_of_nonpos (by linarith)
    rw [sin_neg] at h1
    have heq : sinLo9 (-X) = -X + X ^ 3 / 6 - X ^ 5 / 120 + X ^ 7 / 5040 - X ^ 9 / 362880 := by
      unfold sinLo9 sinHi7; ring
    rw [heq] at h1; linarith

/-- 初值上界（与 `DT.Lean17J.ode_init_lower_bound` 配对给出 `x₀ ∈ [0.876835, 0.876840]`）。 -/
theorem ode_init_upper_bound {U X x₀ : ℝ}
    (hU : U ∈ Icc UWideLo UWideHi)
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (_hx0_pos : 0 < x₀) (hx0_lt1 : x₀ < 1)
    (hDx0 : DT.odeDen U (-X) x₀ < 0)
    (hinit : DT.odeK0 U (-X) x₀ = U * sin X - 1) :
    x₀ ≤ (876840 / 1000000 : ℝ) := by
  have ⟨hXlo, hXhi⟩ := DT.Lean17J.dottie_X_bounds hX0 hX1 hdot
  have ⟨hsin_lo, hsin_hi⟩ := dottie_sin_X_bounds hX0 hX1 hdot
  have hUlo : (1593498 / 1000000 : ℝ) ≤ U := by
    have := hU.1; unfold UWideLo at this; linarith
  have hUhi : U ≤ (1593499 / 1000000 : ℝ) := by
    have := hU.2; unfold UWideHi at this; linarith
  have hcos_neg : cos (-X) = X := by rw [cos_neg, hdot]
  by_contra hgt
  push Not at hgt
  let p : ℝ := 876840 / 1000000
  have hp_eq : p = 876840 / 1000000 := rfl
  have hconv : 0 < 2 + U * sin (-X) := by rw [sin_neg]; nlinarith
  have hDp : DT.odeDen U (-X) p < 0 := by
    unfold DT.odeDen; rw [hcos_neg, sin_neg, hp_eq]; nlinarith
  have hmono : DT.odeK0 U (-X) p ≤ DT.odeK0 U (-X) x₀ :=
    odeK0_mono_of_den_neg hconv (by simp [hp_eq]) hgt.le hx0_lt1 hDp hDx0
  have hp_pos : 0 < 1 - p ^ 2 := by rw [hp_eq]; norm_num
  have hsq_pos : 0 < Real.sqrt (1 - p ^ 2) := Real.sqrt_pos.mpr hp_pos
  have hsq_ub : Real.sqrt (1 - p ^ 2) ≤ (480783 / 1000000 : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    rw [hp_eq]; norm_num
  have hnum_gt : (U * sin X - 1) * (1 - p ^ 2) * Real.sqrt (1 - p ^ 2) <
      1 - 2 * p ^ 2 + U * (p ^ 3 * cos (-X) + (1 - p ^ 2) * sin (-X)) := by
    rw [hcos_neg, sin_neg]
    have hUsin_hi : U * sin X - 1 ≤ (73404 / 1000000 : ℝ) := by nlinarith
    have hlhs : (U * sin X - 1) * (1 - p ^ 2) * Real.sqrt (1 - p ^ 2) ≤ (8158 / 1000000 : ℝ) := by
      have h1 : (U * sin X - 1) * (1 - p ^ 2) ≤ (73404 / 1000000) * (1 - p ^ 2) :=
        mul_le_mul_of_nonneg_right hUsin_hi hp_pos.le
      have h2 : (73404 / 1000000) * (1 - p ^ 2) ≤ 16968 / 1000000 := by rw [hp_eq]; norm_num
      calc (U * sin X - 1) * (1 - p ^ 2) * Real.sqrt (1 - p ^ 2)
          ≤ (16968 / 1000000) * (480783 / 1000000) :=
            mul_le_mul (h1.trans h2) hsq_ub hsq_pos.le (by norm_num)
        _ ≤ 8158 / 1000000 := by norm_num
    have hinner : (3425523 / 10000000 : ℝ) ≤ p ^ 3 * X - (1 - p ^ 2) * sin X := by
      rw [hp_eq]; nlinarith
    have hrhs : (8159 / 1000000 : ℝ) ≤ 1 - 2 * p ^ 2 + U * (p ^ 3 * X + (1 - p ^ 2) * -sin X) := by
      have hprod : (1593498 / 1000000 : ℝ) * (3425523 / 10000000) ≤
          U * (p ^ 3 * X - (1 - p ^ 2) * sin X) :=
        mul_le_mul hUlo hinner (by norm_num) (by linarith)
      rw [hp_eq] at hprod ⊢; linarith
    exact hlhs.trans_lt (lt_of_lt_of_le (by norm_num) hrhs)
  have hpow3 : Real.sqrt (1 - p ^ 2) ^ 3 = (1 - p ^ 2) * Real.sqrt (1 - p ^ 2) := by
    calc Real.sqrt (1 - p ^ 2) ^ 3 = Real.sqrt (1 - p ^ 2) ^ 2 * Real.sqrt (1 - p ^ 2) := by ring
      _ = (1 - p ^ 2) * Real.sqrt (1 - p ^ 2) := by rw [Real.sq_sqrt hp_pos.le]
  have hKp_gt : U * sin X - 1 < DT.odeK0 U (-X) p := by
    unfold DT.odeK0
    rw [hpow3, lt_div_iff₀ (mul_pos hp_pos hsq_pos)]
    linarith
  linarith

private theorem ode_D0_H0_bounds_at_neg_X {U X x₀ : ℝ}
    (hU : U ∈ Icc UWideLo UWideHi)
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hx0_pos : 0 < x₀) (hx0_lt1 : x₀ < 1)
    (hDx0 : DT.odeDen U (-X) x₀ < 0)
    (hinit : DT.odeK0 U (-X) x₀ = U * sin X - 1) :
    (749 / 1000 : ℝ) ≤ prop3OdeD0 U (-X) x₀ ∧ prop3OdeD0 U (-X) x₀ ≤ (751 / 1000 : ℝ) ∧
    (2440 / 1000 : ℝ) ≤ prop3OdeH0 U (-X) x₀ ∧ prop3OdeH0 U (-X) x₀ ≤ (2444 / 1000 : ℝ) := by
  have hxlo : (876835 / 1000000 : ℝ) ≤ x₀ :=
    ode_init_lower_bound hU hX0 hX1 hdot hx0_pos hx0_lt1 hDx0 hinit
  have hxhi : x₀ ≤ (876840 / 1000000 : ℝ) :=
    ode_init_upper_bound hU hX0 hX1 hdot hx0_pos hx0_lt1 hDx0 hinit
  have ⟨hXlo, hXhi⟩ := DT.Lean17J.dottie_X_bounds hX0 hX1 hdot
  have ⟨hSlo, hShi⟩ := dottie_sin_X_bounds hX0 hX1 hdot
  have hUlo : (1593498 / 1000000 : ℝ) ≤ U := by
    have := hU.1; unfold UWideLo at this; linarith
  have hUhi : U ≤ (1593499 / 1000000 : ℝ) := by
    have := hU.2; unfold UWideHi at this; linarith
  have hx2_lo : (768839 / 1000000 : ℝ) ≤ x₀ ^ 2 := by
    calc (768839 / 1000000 : ℝ) ≤ (876835 / 1000000) * (876835 / 1000000) := by norm_num
      _ ≤ x₀ * x₀ := mul_le_mul hxlo hxlo (by norm_num) (by linarith)
      _ = x₀ ^ 2 := by ring
  have hx2_hi : x₀ ^ 2 ≤ (768849 / 1000000 : ℝ) := by
    calc x₀ ^ 2 = x₀ * x₀ := by ring
      _ ≤ (876840 / 1000000) * (876840 / 1000000) := mul_le_mul hxhi hxhi hx0_pos.le (by norm_num)
      _ ≤ 768849 / 1000000 := by norm_num
  have h1x_lo : (231151 / 1000000 : ℝ) ≤ 1 - x₀ ^ 2 := by linarith
  have h1x_hi : 1 - x₀ ^ 2 ≤ (231161 / 1000000 : ℝ) := by linarith
  have h1x_pos : 0 < 1 - x₀ ^ 2 := by linarith
  have hsq_pos : 0 < Real.sqrt (1 - x₀ ^ 2) := Real.sqrt_pos.mpr h1x_pos
  have hsq_lo : (48078 / 100000 : ℝ) ≤ Real.sqrt (1 - x₀ ^ 2) := by
    rw [Real.le_sqrt (by norm_num) h1x_pos.le]; linarith
  have hsq_hi : Real.sqrt (1 - x₀ ^ 2) ≤ (48080 / 100000 : ℝ) := by
    rw [Real.sqrt_le_iff]; constructor <;> linarith
  have hpow3 : Real.sqrt (1 - x₀ ^ 2) ^ 3 = (1 - x₀ ^ 2) * Real.sqrt (1 - x₀ ^ 2) := by
    calc _ = Real.sqrt (1 - x₀ ^ 2) ^ 2 * Real.sqrt (1 - x₀ ^ 2) := by ring
      _ = _ := by rw [Real.sq_sqrt h1x_pos.le]
  have hden_lo : (11113 / 100000 : ℝ) ≤ Real.sqrt (1 - x₀ ^ 2) ^ 3 := by
    rw [hpow3]
    calc (11113 / 100000 : ℝ) ≤ (231151 / 1000000) * (48078 / 100000) := by norm_num
      _ ≤ (1 - x₀ ^ 2) * Real.sqrt (1 - x₀ ^ 2) := mul_le_mul h1x_lo hsq_lo (by norm_num) h1x_pos.le
  have hden_hi : Real.sqrt (1 - x₀ ^ 2) ^ 3 ≤ (11115 / 100000 : ℝ) := by
    rw [hpow3]
    calc (1 - x₀ ^ 2) * Real.sqrt (1 - x₀ ^ 2)
        ≤ (231161 / 1000000) * (48080 / 100000) := mul_le_mul h1x_hi hsq_hi hsq_pos.le (by norm_num)
      _ ≤ 11115 / 100000 := by norm_num
  have hden_pos : 0 < Real.sqrt (1 - x₀ ^ 2) ^ 3 := pow_pos hsq_pos 3
  have hx1x_lo : (202680 / 1000000 : ℝ) ≤ x₀ * (1 - x₀ ^ 2) := by
    calc (202680 / 1000000 : ℝ) ≤ (876835 / 1000000) * (231151 / 1000000) := by norm_num
      _ ≤ x₀ * (1 - x₀ ^ 2) := mul_le_mul hxlo h1x_lo (by norm_num) hx0_pos.le
  have hx1x_hi : x₀ * (1 - x₀ ^ 2) ≤ (202692 / 1000000 : ℝ) := by
    calc x₀ * (1 - x₀ ^ 2)
        ≤ (876840 / 1000000) * (231161 / 1000000) := mul_le_mul hxhi h1x_hi h1x_pos.le (by norm_num)
      _ ≤ 202692 / 1000000 := by norm_num
  have hxs_lo : (136527 / 1000000 : ℝ) ≤ x₀ * (1 - x₀ ^ 2) * sin X := by
    calc (136527 / 1000000 : ℝ) ≤ (202680 / 1000000) * (673611 / 1000000) := by norm_num
      _ ≤ x₀ * (1 - x₀ ^ 2) * sin X := mul_le_mul hx1x_lo hSlo (by norm_num) (by linarith)
  have hxs_hi : x₀ * (1 - x₀ ^ 2) * sin X ≤ (136539 / 1000000 : ℝ) := by
    calc x₀ * (1 - x₀ ^ 2) * sin X
        ≤ (202692 / 1000000) * (673614 / 1000000) := mul_le_mul hx1x_hi hShi (by linarith) (by norm_num)
      _ ≤ 136539 / 1000000 := by norm_num
  have hDnum_lo : (8331 / 100000 : ℝ) ≤ U * (cos (-X) + x₀ * (1 - x₀ ^ 2) * sin (-X)) - x₀ := by
    rw [cos_neg, sin_neg, hdot]
    have h1 : (602546 / 1000000 : ℝ) ≤ X + x₀ * (1 - x₀ ^ 2) * -sin X := by linarith
    have h2 : (1593498 / 1000000 : ℝ) * (602546 / 1000000) ≤ U * (X + x₀ * (1 - x₀ ^ 2) * -sin X) :=
      mul_le_mul hUlo h1 (by norm_num) (by linarith)
    linarith
  have hDnum_hi : U * (cos (-X) + x₀ * (1 - x₀ ^ 2) * sin (-X)) - x₀ ≤ (8340 / 100000 : ℝ) := by
    rw [cos_neg, sin_neg, hdot]
    have h1 : X + x₀ * (1 - x₀ ^ 2) * -sin X ≤ (602559 / 1000000 : ℝ) := by linarith
    have h2 : U * (X + x₀ * (1 - x₀ ^ 2) * -sin X) ≤ (1593499 / 1000000) * (602559 / 1000000) :=
      mul_le_mul hUhi h1 (by linarith) (by norm_num)
    linarith
  have h2x_lo : (123115 / 100000 : ℝ) ≤ 2 - x₀ ^ 2 := by linarith
  have h2x_hi : 2 - x₀ ^ 2 ≤ (123117 / 100000 : ℝ) := by linarith
  have hUx_lo : (139723 / 100000 : ℝ) ≤ U * x₀ := by
    calc (139723 / 100000 : ℝ) ≤ (1593498 / 1000000) * (876835 / 1000000) := by norm_num
      _ ≤ U * x₀ := mul_le_mul hUlo hxlo (by norm_num) (by linarith)
  have hUx_hi : U * x₀ ≤ (139725 / 100000 : ℝ) := by
    calc U * x₀ ≤ (1593499 / 1000000) * (876840 / 1000000) :=
          mul_le_mul hUhi hxhi hx0_pos.le (by norm_num)
      _ ≤ 139725 / 100000 := by norm_num
  have hprod_lo : (172019 / 100000 : ℝ) ≤ (2 - x₀ ^ 2) * (U * x₀) := by
    calc (172019 / 100000 : ℝ) ≤ (123115 / 100000) * (139723 / 100000) := by norm_num
      _ ≤ (2 - x₀ ^ 2) * (U * x₀) := mul_le_mul h2x_lo hUx_lo (by norm_num) (by linarith)
  have hprod_hi : (2 - x₀ ^ 2) * (U * x₀) ≤ (172026 / 100000 : ℝ) := by
    calc (2 - x₀ ^ 2) * (U * x₀)
        ≤ (123117 / 100000) * (139725 / 100000) := mul_le_mul h2x_hi hUx_hi (by linarith) (by norm_num)
      _ ≤ 172026 / 100000 := by norm_num
  have hHnum_lo : (2713 / 10000 : ℝ) ≤ (2 - x₀ ^ 2) * U * x₀ * cos (-X) - 1 := by
    rw [cos_neg, hdot]
    have h := mul_le_mul hprod_lo hXlo.le (by norm_num) (by linarith)
    linarith
  have hHnum_hi : (2 - x₀ ^ 2) * U * x₀ * cos (-X) - 1 ≤ (2715 / 10000 : ℝ) := by
    rw [cos_neg, hdot]
    have h := mul_le_mul hprod_hi hXhi.le hX0.le (by norm_num)
    linarith
  unfold prop3OdeD0 prop3OdeH0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hden_pos]; linarith
  · rw [div_le_iff₀ hden_pos]; linarith
  · rw [le_div_iff₀ hden_pos]; linarith
  · rw [div_le_iff₀ hden_pos]; linarith

/-- 核心数值结论：在论文实际参数 `U ∈ [UWideLo, UWideHi]` 与斜率 `c = 0.16` 下，
    左端点 `a = A` 处真实曲线二阶导严格负（`< -1/50 < 0`，实际值约 `-0.0385`）。 -/
theorem prop3PhiPP_at_A_neg_of_ODE {U X x₀ : ℝ} {K0 K1 K2 : ℝ → ℝ}
    (hU : U ∈ Icc UWideLo UWideHi)
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hx0_pos : 0 < x₀) (hx0_lt1 : x₀ < 1)
    (hDx0 : DT.odeDen U (-X) x₀ < 0)
    (hinit0 : DT.odeK0 U (-X) x₀ = U * sin X - 1)
    (hK0v : K0 (-X) = U * sin X - 1)
    (hK1v : K1 (-X) = prop3OdeD0 U (-X) x₀)
    (hK2v : K2 (-X) = prop3OdeH0 U (-X) x₀) :
    prop3PhiPP U K0 K1 K2 prop3Slope X (prop3A X) < -(1 / 50) := by
  rw [prop3PhiPP_at_A_eq hX0 hX1 hdot hK0v, hK1v, hK2v]
  unfold prop3Slope
  have ⟨hDlo, hDhi, hHlo, hHhi⟩ := ode_D0_H0_bounds_at_neg_X hU hX0 hX1 hdot hx0_pos hx0_lt1 hDx0 hinit0
  have ⟨hXlo, hXhi⟩ := DT.Lean17J.dottie_X_bounds hX0 hX1 hdot
  have ⟨hSlo, hShi⟩ := dottie_sin_X_bounds hX0 hX1 hdot
  have hUlo : (1593498 / 1000000 : ℝ) ≤ U := by
    have := hU.1; unfold UWideLo at this; linarith
  have hUhi : U ≤ (1593499 / 1000000 : ℝ) := by
    have := hU.2; unfold UWideHi at this; linarith
  have h1S_pos : 0 < 1 + sin X := by linarith
  have hUXS_lo : (7933 / 10000 : ℝ) ≤ U * X * sin X := by
    have h1 : (11777 / 10000 : ℝ) ≤ U * X := by nlinarith
    have h2 := mul_le_mul h1 hSlo (by norm_num) (by linarith)
    linarith
  have hUXS_hi : U * X * sin X ≤ (7934 / 10000 : ℝ) := by
    have h1 : U * X ≤ (11778 / 10000 : ℝ) := by nlinarith
    have h2 := mul_le_mul h1 hShi (by linarith) (by norm_num)
    linarith
  have hF4_lo : (1297 / 1000 : ℝ) ≤ U * X * sin X + sin X * prop3OdeD0 U (-X) x₀ := by nlinarith
  have hF5_hi : U * X * sin X + X * prop3OdeH0 U (-X) x₀ ≤ (2600 / 1000 : ℝ) := by nlinarith
  have hgp_lo : -(514 / 1000 : ℝ) ≤ 16 / 100 - sin X := by linarith
  have hgp_hi : 16 / 100 - sin X ≤ -(513 / 1000 : ℝ) := by linarith
  have hgp2_hi : (16 / 100 - sin X) ^ 2 ≤ (265 / 1000 : ℝ) := by nlinarith
  have hterm1 : 2 * (X + 2 * (16 / 100 - sin X) * (U * X * sin X + sin X * prop3OdeD0 U (-X) x₀) +
      (16 / 100 - sin X) ^ 2 * (U * X * sin X + X * prop3OdeH0 U (-X) x₀)) < (195 / 1000 : ℝ) := by
    nlinarith
  have hUX2_hi : U * X ^ 2 ≤ (8706 / 10000 : ℝ) := by
    have hX2 : X ^ 2 ≤ (5463 / 10000 : ℝ) := by nlinarith
    nlinarith
  have hF12 : U * X ^ 2 - 1 - sin X + X * prop3OdeD0 U (-X) x₀ < -(24 / 100 : ℝ) := by
    nlinarith
  have hterm2 : (2 * X / (1 + sin X)) * (U * X ^ 2 - 1 - sin X + X * prop3OdeD0 U (-X) x₀) <
      -(215 / 1000 : ℝ) := by
    have hcoeff : (88 / 100 : ℝ) ≤ 2 * X / (1 + sin X) := by
      rw [le_div_iff₀ h1S_pos]; nlinarith
    have hF12' : U * X ^ 2 - 1 - sin X + X * prop3OdeD0 U (-X) x₀ < -(246 / 1000 : ℝ) := by
      nlinarith
    nlinarith
  linarith

/-- 对照检验：若不加斜率修正（`c = 0`），左端点 `a = A` 处二阶导严格正（`> 0`），
    说明论文引入 `t = 0.16(a - A)` 是必要的。 -/
theorem prop3PhiPP_at_A_pos_zero_slope {U X x₀ : ℝ} {K0 K1 K2 : ℝ → ℝ}
    (hU : U ∈ Icc UWideLo UWideHi)
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hx0_pos : 0 < x₀) (hx0_lt1 : x₀ < 1)
    (hDx0 : DT.odeDen U (-X) x₀ < 0)
    (hinit0 : DT.odeK0 U (-X) x₀ = U * sin X - 1)
    (hK0v : K0 (-X) = U * sin X - 1)
    (hK1v : K1 (-X) = prop3OdeD0 U (-X) x₀)
    (hK2v : K2 (-X) = prop3OdeH0 U (-X) x₀) :
    0 < prop3PhiPP U K0 K1 K2 0 X (prop3A X) := by
  rw [prop3PhiPP_at_A_eq hX0 hX1 hdot hK0v, hK1v, hK2v]
  have ⟨hDlo, hDhi, hHlo, hHhi⟩ := ode_D0_H0_bounds_at_neg_X hU hX0 hX1 hdot hx0_pos hx0_lt1 hDx0 hinit0
  have ⟨hXlo, hXhi⟩ := DT.Lean17J.dottie_X_bounds hX0 hX1 hdot
  have ⟨hSlo, hShi⟩ := dottie_sin_X_bounds hX0 hX1 hdot
  have hUlo : (1593498 / 1000000 : ℝ) ≤ U := by
    have := hU.1; unfold UWideLo at this; linarith
  have hUhi : U ≤ (1593499 / 1000000 : ℝ) := by
    have := hU.2; unfold UWideHi at this; linarith
  have h1S_pos : 0 < 1 + sin X := by linarith
  have hUXS_lo : (7933 / 10000 : ℝ) ≤ U * X * sin X := by
    have h1 : (11777 / 10000 : ℝ) ≤ U * X := by nlinarith
    have h2 := mul_le_mul h1 hSlo (by norm_num) (by linarith)
    linarith
  have hUXS_hi : U * X * sin X ≤ (7934 / 10000 : ℝ) := by
    have h1 : U * X ≤ (11778 / 10000 : ℝ) := by nlinarith
    have h2 := mul_le_mul h1 hShi (by linarith) (by norm_num)
    linarith
  have hF4_hi : U * X * sin X + sin X * prop3OdeD0 U (-X) x₀ ≤ (1300 / 1000 : ℝ) := by nlinarith
  have hF5_lo : (2596 / 1000 : ℝ) ≤ U * X * sin X + X * prop3OdeH0 U (-X) x₀ := by nlinarith
  have hS2_lo : (4537 / 10000 : ℝ) ≤ (0 - sin X) ^ 2 := by nlinarith
  have hterm1 : (33 / 100 : ℝ) <
      2 * (X + 2 * (0 - sin X) * (U * X * sin X + sin X * prop3OdeD0 U (-X) x₀) +
        (0 - sin X) ^ 2 * (U * X * sin X + X * prop3OdeH0 U (-X) x₀)) := by
    nlinarith
  have hUX2_lo : (8704 / 10000 : ℝ) ≤ U * X ^ 2 := by
    have hX2 : (5462 / 10000 : ℝ) ≤ X ^ 2 := by nlinarith
    nlinarith
  have hF12 : -(252 / 1000 : ℝ) < U * X ^ 2 - 1 - sin X + X * prop3OdeD0 U (-X) x₀ := by
    nlinarith
  have hterm2 : -(23 / 100 : ℝ) <
      (2 * X / (1 + sin X)) * (U * X ^ 2 - 1 - sin X + X * prop3OdeD0 U (-X) x₀) := by
    have hcoeff : 2 * X / (1 + sin X) ≤ (89 / 100 : ℝ) := by
      rw [div_le_iff₀ h1S_pos]; nlinarith
    have hcoeff_pos : 0 < 2 * X / (1 + sin X) := div_pos (by linarith) h1S_pos
    nlinarith
  linarith

/-! ## 6. 性质三区间 `[A, A + 0.037]` 上两个移位角均落在 `[-0.763, 0]`（正部修正归零） -/

theorem prop3_angles_in_no_kink_dom {X a : ℝ}
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (ha : a ∈ Icc (prop3A X) (prop3A X + prop3Rad)) :
    prop3G prop3Slope X a ∈ Icc (-763 / 1000 : ℝ) 0 ∧
    prop3H prop3Slope X a ∈ Icc (-763 / 1000 : ℝ) 0 := by
  have ⟨hXlo, hXhi⟩ := DT.Lean17J.dottie_X_bounds hX0 hX1 hdot
  have ⟨hAlo, hAhi⟩ := prop3_A_mem_Ioo hX0 hX1 hdot
  have hsub := prop3_dom_subset hX0 hX1 hdot ha
  have hA_icc : prop3A X ∈ Icc (4 / 5 : ℝ) (9 / 10) := ⟨by linarith, by linarith⟩
  have ha_icc : a ∈ Icc (4 / 5 : ℝ) (9 / 10) := Ioo_subset_Icc_self hsub
  have ha_rad : a - prop3A X ≤ prop3Rad := by linarith [ha.2]
  have ha_nn : 0 ≤ a - prop3A X := by linarith [ha.1]
  have hsin_a_ge : sin (prop3A X) ≤ sin a :=
    sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_gt_three]) (by linarith [hsub.2, Real.pi_gt_three]) ha.1
  have hsin_a_le : sin a ≤ sin (prop3A X) + (a - prop3A X) := by
    have hlip : |sin a - sin (prop3A X)| ≤ |a - prop3A X| := by
      have := Real.lipschitzWith_sin.dist_le_mul a (prop3A X)
      simpa [Real.dist_eq] using this
    linarith [(abs_le.mp hlip).2, abs_of_nonneg ha_nn]
  have hα_le_A : prop3Alpha a ≤ prop3A X := by
    rw [← prop3Alpha_at_A hX0 hX1 hdot]
    exact prop3Alpha_strictAntiOn.antitoneOn hA_icc ha_icc ha.1
  have hα_ge : (6 / 10 : ℝ) ≤ prop3Alpha a := (prop3Alpha_spec ha_icc).1.1
  have hsin_α_le : sin (prop3Alpha a) ≤ sin (prop3A X) :=
    sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_gt_three]) (by linarith [hAhi, Real.pi_gt_three]) hα_le_A
  have hsin_α_nn : 0 ≤ sin (prop3Alpha a) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
  unfold prop3G prop3H prop3Slope prop3Rad at *
  rw [prop3_sin_A_eq_X hdot] at hsin_a_ge hsin_a_le hsin_α_le
  -- 上界 g(a) ≤ 0.16 * 0.037 - X < 0; 下界 g(a) ≥ -X - 0.84 * (a - A) ≥ -0.739086 - 0.03108?
  -- 注意：更紧的下界用 sin(a) - sin(A) ≤ cos(A) * (a - A) ≤ 0.674 * 0.037 < 0.025!
  have hcos_A_le : cos (prop3A X) ≤ (674 / 1000 : ℝ) := by
    rw [prop3_cos_A]
    exact (dottie_sin_X_bounds hX0 hX1 hdot).2.trans (by norm_num)
  have hsin_diff_tight : sin a - sin (prop3A X) ≤ (674 / 1000 : ℝ) * (a - prop3A X) := by
    have hanti : AntitoneOn (fun t => sin t - (674 / 1000 : ℝ) * t) (Icc (prop3A X) a) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        ((continuous_sin.sub (continuous_const.mul continuous_id)).continuousOn)
        ((differentiable_sin.sub ((differentiable_const _).mul differentiable_id)).differentiableOn)
        (fun t ht => by
          have ht' := interior_subset ht
          have hd : HasDerivAt (fun s => sin s - (674 / 1000 : ℝ) * s) (cos t - 674 / 1000) t := by
            have := (hasDerivAt_sin t).sub ((hasDerivAt_id t).const_mul (674 / 1000 : ℝ))
            exact this.congr_deriv (by ring)
          rw [hd.deriv]
          have hcle : cos t ≤ cos (prop3A X) :=
            strictAntiOn_cos.antitoneOn
              ⟨by linarith [hAlo], by linarith [hAhi, Real.pi_gt_three]⟩
              ⟨by linarith [ht'.1, hAlo], by linarith [ht'.2, hsub.2, Real.pi_gt_three]⟩
              ht'.1
          linarith)
    have := hanti ⟨le_rfl, ha.1⟩ ⟨ha.1, le_rfl⟩ ha.1
    linarith
  rw [prop3_sin_A_eq_X hdot] at hsin_diff_tight
  constructor
  · constructor <;> linarith
  · constructor <;> linarith

end
end DT.Path19

#print axioms DT.Path19.prop3_F0_at_A
#print axioms DT.Path19.prop3_eq_zero_at_A
#print axioms DT.Path19.prop3_switch_unique_at_A
#print axioms DT.Path19.hasDerivAt_prop3Alpha
#print axioms DT.Path19.hasDerivAt_prop3AlphaP
#print axioms DT.Path19.hasDerivAt_prop3Phi
#print axioms DT.Path19.hasDerivAt_prop3Phi_at_A
#print axioms DT.Path19.hasDerivAt_prop3PhiP
#print axioms DT.Path19.prop3PhiPP_at_A_eq
#print axioms DT.Path19.prop3Phi_nonpos_of_pp_nonpos
#print axioms DT.Path19.prop3Phi_neg_of_pp_neg
#print axioms DT.Path19.prop3Phi_nonpos_of_split
#print axioms DT.Path19.prop3Phi_neg_near_A_of_continuous
#print axioms DT.Path19.hasDerivAt_odeK0_along_ODE
#print axioms DT.Path19.hasDerivAt_odeD0_along_ODE
#print axioms DT.Path19.ode_init_upper_bound
#print axioms DT.Path19.prop3PhiPP_at_A_neg_of_ODE
#print axioms DT.Path19.prop3PhiPP_at_A_pos_zero_slope
#print axioms DT.Path19.prop3_angles_in_no_kink_dom
