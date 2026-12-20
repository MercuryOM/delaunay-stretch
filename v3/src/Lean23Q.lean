import Mixed22

/-!
# Lean23Q：圆弧内点支撑排除、充要刻画、边界反例及 `Plan` 实际调用引理

本模块位于命名空间 `DT.Lean23Q`，只读依赖 `Mixed22`（无 `sorry`、`admit`、`native_decide`、
外加公理及跳过内核检查）。

## 核心内容与对任务条件的精确核实
1. **通用圆弧内点支撑主恒等式与充要刻画（不要求 `q ∈ K`，完整包含 `s = 0`）**：
   设 `0 < R`、`dist O p = R`、`NormalAt K p (p - O)`、`T ∈ K`、`dist O T = R`、`T ≠ p`、
   `R < dist O q`：
   - 主恒等式 `normal_form_circle`：由 `normal_form` 取 `w = b + 2 * s`，得
     `val s v z - val s v p = s * (dist O z ^ 2 - R ^ 2) - w * ⟪p - O, z - p⟫`；
     再由挡点 `T` 推出 `0 ≤ w`（且 `R < dist O q` 时严格 `0 < w`），并得 **`s = 0 ↔ ⟪q - p, p - O⟫ = 0`**。
   - **严格半平面排除 `no_support_of_inner_neg`**：只要 `⟪q - p, p - O⟫ < 0`，
     无条件（含 `s = 0`，不要求 `q ∈ K`）推出 `¬ Support K p q s v`。
   - **正权重情形 `no_support_of_inner_nonpos_of_s_pos`**：若 `0 < s` 且 `⟪q - p, p - O⟫ ≤ 0`，
     推出 `¬ Support K p q s v`。
   - **边界切线情形 `support_of_inner_eq_zero_iff`**：当 `⟪q - p, p - O⟫ = 0` 时，
     `Support K p q s v ↔ s = 0 ∧ v = R⁻¹ • (p - O) ∧ ∀ z ∈ K, ⟪p - O, z - p⟫ ≤ 0`。
     因此在切线边界上 `¬ Support K p q s v` **不能**仅由弧和顶点 `T` 推出；只要另有见证点
     `a ∈ K` 满足 `0 < ⟪p - O, a - p⟫`，`no_support_of_inner_nonpos_of_witness` 即可连同
     `= 0` 与 `s = 0` 一并排除。
   - **更强无除法充要刻画 `support_arc_iff`**（含 `s = 0`）：
     `(∃ s v, Support K p q s v) ↔ 0 ≤ ⟪p - O, q - p⟫ ∧ ∀ a ∈ K, (dist O q ^ 2 - R ^ 2) * ⟪p - O, a - p⟫ ≤ ⟪p - O, q - p⟫ * (dist O a ^ 2 - R ^ 2)`；
     并给出统一挡点推论 `no_support_of_witness_ratio` 与 `0 < ⟪p - O, q - p⟫` 时的显式空圆刻画
     `support_arc_empty_circle`。
2. **形式化反例（说明 `⟪q - p, p - O⟫ = 0` 时 `s = 0` 确有真实支撑）**：
   - `counterexample_inner_eq_zero`：抽象单位圆上半弧加顶点 `(0, -1)`、`p = (0, 1)`、`q = (1, 1)`。
   - `central_counterexample_inner_eq_zero`：**直接针对 `p : Plan` 的真实集合 `p.built.K`**，
     在中央圆弧内点 `u = 1/100` 处构造严格圆外点 `q`（`1 < dist 0 q`、`⟪q - p₀, p₀⟫ = 0`），
     证明 `Support p.built.K p₀ q 0 p₀` 确实成立。
3. **相似变换保持 `NormalAt` 与 `central` / `turn` / `rep j '' turn` 的实际调用引理**：
   - 证明 `simStep_normalAt` 与 `simIter_normalAt`（兼容奇偶层 `conjY` 反射）。
   - 分别给出 `central`、`turn` 与任意 `j : ℕ` 的 `rep j '' turn` 在 `W = p.built.K`、
     `W = p.pool`（换向弧）及一般包含弧与顶点的 `W` 上的 `NormalAt`、负内积无支撑、
     `Agrees`、边界切线见证排除、无除法挡点排除与充要刻画。
-/

open Real Set Filter Topology DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open scoped RealInnerProductSpace Classical

namespace DT.Lean23Q
noncomputable section

/-! ## 第一部分：通用圆弧内点支撑主恒等式、排除定理与充要刻画 -/

section GeneralCircle

variable {K : Set P} {O p q T v a : P} {R s : ℝ}

/-- 圆上任意两点 `a, p` 满足 `2 ⟪p - O, a - p⟫ = -‖a - p‖²`。 -/
lemma circle_inner_eq (ha : dist O a = R) (hp : dist O p = R) :
    2 * ⟪p - O, a - p⟫ = -‖a - p‖ ^ 2 := by
  have ha' : ‖a - O‖ ^ 2 = R ^ 2 := by rw [← dist_eq_norm, dist_comm, ha]
  have hp' : ‖p - O‖ ^ 2 = R ^ 2 := by rw [← dist_eq_norm, dist_comm, hp]
  have hsub : a - p = (a - O) - (p - O) := by abel
  rw [hsub, norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_comm (a - O) (p - O)]
  linarith

/-- 对圆 `dist O p = R` 与任意点 `z`，有 `dist O z ^ 2 - R ^ 2 = ‖z - p‖² + 2 ⟪p - O, z - p⟫`。 -/
lemma circle_dist_sq_sub (hp : dist O p = R) (z : P) :
    dist O z ^ 2 - R ^ 2 = ‖z - p‖ ^ 2 + 2 * ⟪p - O, z - p⟫ := by
  have hp' : ‖p - O‖ ^ 2 = R ^ 2 := by rw [← dist_eq_norm, dist_comm, hp]
  have hadd : z - O = (z - p) + (p - O) := by abel
  rw [dist_comm O z, dist_eq_norm, hadd, norm_add_sq_real, real_inner_comm (z - p) (p - O)]
  linarith

/-- 圆周法向下的 `normal_form` 重写：令 `w = b + 2 * s`，消除 `‖z - p‖²` 项。 -/
theorem normal_form_circle (h : Support K p q s v) (reg : NormalAt K p (p - O))
    (hp : dist O p = R) :
    ∃ w : ℝ, (s ≠ 0 ∨ w ≠ 0) ∧
      ∀ z : P, val s v z - val s v p = s * (dist O z ^ 2 - R ^ 2) - w * ⟪p - O, z - p⟫ := by
  obtain ⟨b, hnz, heq⟩ := normal_form h reg
  refine ⟨b + 2 * s, ?_, fun z => ?_⟩
  · rcases hnz with hs | hb
    · exact Or.inl hs
    · by_cases hs : s = 0
      · exact Or.inr (by simpa [hs] using hb)
      · exact Or.inl hs
  · rw [heq z, circle_dist_sq_sub hp z]
    ring

/-- 引入同圆挡点 `T ∈ K`（`T ≠ p`）后得到 `0 ≤ w`，且当 `s = 0` 或 `R < dist O q` 时严格 `0 < w`。 -/
theorem normal_form_circle_of_witness (h : Support K p q s v) (reg : NormalAt K p (p - O))
    (hp : dist O p = R) (hT : T ∈ K) (hTR : dist O T = R) (hTne : T ≠ p) :
    ∃ w : ℝ, 0 ≤ w ∧ (s ≠ 0 ∨ 0 < w) ∧
      (R < dist O q → 0 < w) ∧
      (∀ z : P, val s v z - val s v p = s * (dist O z ^ 2 - R ^ 2) - w * ⟪p - O, z - p⟫) := by
  obtain ⟨w, hnz, heq⟩ := normal_form_circle h reg hp
  have hTval : 0 ≤ val s v T - val s v p := sub_nonneg.mpr (h.2.2.2 T hT)
  rw [heq T, hTR, sub_self, mul_zero, zero_sub] at hTval
  have hTin : 2 * ⟪p - O, T - p⟫ = -‖T - p‖ ^ 2 := circle_inner_eq hTR hp
  have hTpos : 0 < ‖T - p‖ ^ 2 := pow_pos (norm_sub_pos_iff.mpr hTne) 2
  have hw_nonneg : 0 ≤ w := by
    have h1 : 0 ≤ w * ‖T - p‖ ^ 2 := by nlinarith
    exact nonneg_of_mul_nonneg_left h1 hTpos
  have hsw : s ≠ 0 ∨ 0 < w := by
    rcases hnz with hs | hw
    · exact Or.inl hs
    · exact Or.inr (lt_of_le_of_ne hw_nonneg hw.symm)
  have hw_pos : R < dist O q → 0 < w := by
    intro hqR
    by_contra! hw0
    have hwz : w = 0 := le_antisymm hw0 hw_nonneg
    have hs_ne : s ≠ 0 := hsw.resolve_right (by linarith)
    have hs_pos : 0 < s := lt_of_le_of_ne h.1 hs_ne.symm
    have hqeq : val s v q - val s v p = 0 := sub_eq_zero.mpr h.2.2.1.symm
    rw [heq q, hwz, zero_mul, sub_zero] at hqeq
    have hDq : 0 < dist O q ^ 2 - R ^ 2 := by
      have hR0 : 0 ≤ R := hp ▸ dist_nonneg
      nlinarith
    exact (mul_pos hs_pos hDq).ne' hqeq
  exact ⟨w, hw_nonneg, hsw, hw_pos, heq⟩

/-- 圆弧内点自动满足以径向向量 `p - O` 为法向的 `NormalAt`。 -/
theorem normalAt_of_circle_arc_interior {l r θ : ℝ} (hR : 0 < R)
    (hθ : θ ∈ Ioo l r) (harc : (fun t => O + R • unitVec t) '' Icc l r ⊆ K) :
    NormalAt K (O + R • unitVec θ) ((O + R • unitVec θ) - O) := by
  have hdiff : (O + R • unitVec θ) - O = R • unitVec θ := add_sub_cancel_left O _
  have hn_ne : (O + R • unitVec θ) - O ≠ 0 := by
    rw [hdiff]
    intro hz
    have h0 : ‖R • unitVec θ‖ = 0 := by rw [hz, norm_zero]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, norm_unitVec, mul_one] at h0
    linarith
  refine ⟨hn_ne, R • normalVec θ, ?_, ?_, ?_⟩
  · refine ⟨fun t => O + R • unitVec t, θ, rfl, ?_, ?_⟩
    · have hd : HasDerivAt (switchArcPt O R) (R • normalVec θ) θ :=
        DT.Lean15G.hasDerivAt_switchArcPt O hR θ
      exact hd
    · filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht
      exact harc ⟨t, Ioo_subset_Icc_self ht, rfl⟩
  · rw [hdiff]
    simp [normalVec, unitVec, vec2]
  · rw [hdiff]
    simp [normalVec, unitVec, vec2]

/-- 圆弧内点自身邻域即可提供一个同圆异点见证 `T ∈ K`（`dist O T = R ∧ T ≠ p`）。 -/
theorem circle_arc_has_other_point {l r θ : ℝ} (hR : 0 < R)
    (hθ : θ ∈ Ioo l r) (harc : (fun t => O + R • unitVec t) '' Icc l r ⊆ K) :
    ∃ T ∈ K, dist O T = R ∧ T ≠ O + R • unitVec θ := by
  let δ := min ((r - θ) / 2) (Real.pi / 2)
  have hδpos : 0 < δ := lt_min (by linarith [hθ.2]) (by linarith [Real.pi_pos])
  have hδr : θ + δ ∈ Icc l r :=
    ⟨by linarith [hθ.1], by linarith [min_le_left ((r - θ) / 2) (Real.pi / 2), hθ.2]⟩
  have hδpi : δ < Real.pi := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  refine ⟨O + R • unitVec (θ + δ), harc ⟨θ + δ, hδr, rfl⟩, ?_, ?_⟩
  · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hR, norm_unitVec, mul_one]
  · intro heq
    have h1 : R • unitVec (θ + δ) = R • unitVec θ := add_left_cancel heq
    have hu : unitVec (θ + δ) = unitVec θ := smul_right_injective P hR.ne' h1
    have hnorm : ‖unitVec (θ + δ) - unitVec θ‖ ^ 2 = 0 := by rw [hu, sub_self, norm_zero]; norm_num
    have htrig : ‖unitVec (θ + δ) - unitVec θ‖ ^ 2 = 2 * (1 - Real.cos δ) := by
      rw [norm_sub_sq_real, norm_unitVec, norm_unitVec]
      have hdot : ⟪unitVec (θ + δ), unitVec θ⟫ = Real.cos δ := by
        rw [dot2]
        simp only [unitVec, vec2]
        norm_num
        rw [show δ = (θ + δ) - θ by ring, Real.cos_sub]
        ring
      linarith
    have hcos : Real.cos δ < 1 := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hδpi.le hδpos
      simpa [Real.cos_zero] using this
    linarith

/-- **严格负内积无支撑（含 `s = 0`，不要求 `q ∈ K`）**：
    只要 `⟪q - p, p - O⟫ < 0` 且 `R < dist O q`，不存在任何 `Support K p q s v`。 -/
theorem no_support_of_inner_neg (h : Support K p q s v) (reg : NormalAt K p (p - O))
    (hp : dist O p = R) (hT : T ∈ K) (hTR : dist O T = R) (hTne : T ≠ p)
    (hqR : R < dist O q) (hneg : ⟪q - p, p - O⟫ < 0) : False := by
  obtain ⟨w, _, _, hwpos, heq⟩ := normal_form_circle_of_witness h reg hp hT hTR hTne
  have hR0 : 0 ≤ R := hp ▸ dist_nonneg
  have hDq : 0 < dist O q ^ 2 - R ^ 2 := by nlinarith
  have hqeq : val s v q - val s v p = 0 := sub_eq_zero.mpr h.2.2.1.symm
  rw [heq q] at hqeq
  have hneg' : ⟪p - O, q - p⟫ < 0 := by rwa [real_inner_comm]
  have h1 : 0 ≤ s * (dist O q ^ 2 - R ^ 2) := mul_nonneg h.1 hDq.le
  have h2 : 0 < -(w * ⟪p - O, q - p⟫) := by nlinarith [hwpos hqR]
  linarith

/-- **正权重情形**：若 `0 < s`，即使取到边界 `⟪q - p, p - O⟫ ≤ 0` 也无支撑。 -/
theorem no_support_of_inner_nonpos_of_s_pos (h : Support K p q s v) (reg : NormalAt K p (p - O))
    (hp : dist O p = R) (hT : T ∈ K) (hTR : dist O T = R) (hTne : T ≠ p)
    (hqR : R < dist O q) (hs : 0 < s) (hnp : ⟪q - p, p - O⟫ ≤ 0) : False := by
  obtain ⟨w, hwnn, _, _, heq⟩ := normal_form_circle_of_witness h reg hp hT hTR hTne
  have hR0 : 0 ≤ R := hp ▸ dist_nonneg
  have hDq : 0 < dist O q ^ 2 - R ^ 2 := by nlinarith
  have hqeq : val s v q - val s v p = 0 := sub_eq_zero.mpr h.2.2.1.symm
  rw [heq q] at hqeq
  have hnp' : ⟪p - O, q - p⟫ ≤ 0 := by rwa [real_inner_comm]
  have h1 : 0 < s * (dist O q ^ 2 - R ^ 2) := mul_pos hs hDq
  have h2 : 0 ≤ -(w * ⟪p - O, q - p⟫) := by nlinarith
  linarith

/-- 严格圆外点支撑的退化判据：**`s = 0 ↔ ⟪q - p, p - O⟫ = 0`**。 -/
theorem support_eq_zero_iff_inner_eq_zero (h : Support K p q s v) (reg : NormalAt K p (p - O))
    (hp : dist O p = R) (hT : T ∈ K) (hTR : dist O T = R) (hTne : T ≠ p)
    (hqR : R < dist O q) :
    s = 0 ↔ ⟪q - p, p - O⟫ = 0 := by
  obtain ⟨w, _, _, hwpos, heq⟩ := normal_form_circle_of_witness h reg hp hT hTR hTne
  have hR0 : 0 ≤ R := hp ▸ dist_nonneg
  have hDq : 0 < dist O q ^ 2 - R ^ 2 := by nlinarith
  have hqeq : s * (dist O q ^ 2 - R ^ 2) = w * ⟪q - p, p - O⟫ := by
    have := sub_eq_zero.mpr h.2.2.1.symm
    rw [heq q] at this
    rw [real_inner_comm (p - O) (q - p)]
    linarith
  constructor
  · intro hs0
    rw [hs0, zero_mul] at hqeq
    exact (mul_eq_zero.mp hqeq.symm).resolve_left (hwpos hqR).ne'
  · intro hi0
    rw [hi0, mul_zero] at hqeq
    exact (mul_eq_zero.mp hqeq).resolve_right hDq.ne'

/-- **切线边界 `⟪q - p, p - O⟫ = 0` 的精确充要刻画**：
    支撑存在且唯一为 `s = 0, v = R⁻¹ • (p - O)`，且等价于全集 `K` 位于切线闭半平面内。 -/
theorem support_of_inner_eq_zero_iff (hR : 0 < R) (reg : NormalAt K p (p - O))
    (hp : dist O p = R) (hT : T ∈ K) (hTR : dist O T = R) (hTne : T ≠ p)
    (hqR : R < dist O q) (hi0 : ⟪q - p, p - O⟫ = 0) :
    Support K p q s v ↔ s = 0 ∧ v = R⁻¹ • (p - O) ∧ ∀ z ∈ K, ⟪p - O, z - p⟫ ≤ 0 := by
  constructor
  · intro h
    have hs0 : s = 0 := (support_eq_zero_iff_inner_eq_zero h reg hp hT hTR hTne hqR).mpr hi0
    obtain ⟨w, _, _, hwpos, heq⟩ := normal_form_circle_of_witness h reg hp hT hTR hTne
    have hw0 : 0 < w := hwpos hqR
    have hv_eq : ∀ z : P, 2 * ⟪v, z - p⟫ = w * ⟪p - O, z - p⟫ := by
      intro z
      have hz := heq z
      rw [hs0] at hz
      simp only [val, zero_mul, zero_sub] at hz
      rw [inner_sub_right]
      linarith
    have hvec : (2 : ℝ) • v = w • (p - O) := by
      have htest := hv_eq (p + ((2 : ℝ) • v - w • (p - O)))
      simp only [add_sub_cancel_left] at htest
      have h0 : ⟪(2 : ℝ) • v - w • (p - O), (2 : ℝ) • v - w • (p - O)⟫ = 0 := by
        rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
        linarith
      exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
    have hvn : ‖v‖ = 1 := by linarith [h.2.1, hs0]
    have hnorm_eq : 2 * ‖v‖ = w * R := by
      have h1 := congrArg norm hvec
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hw0, ← dist_eq_norm, dist_comm, hp] at h1
      exact h1
    have hwR : w = 2 * R⁻¹ := by
      have : w * R = 2 := by linarith
      field_simp [hR.ne']
      linarith
    have hv_formula : v = R⁻¹ • (p - O) := by
      have h1 : v = (w / 2) • (p - O) := by
        have := congrArg (fun x : P => (2 : ℝ)⁻¹ • x) hvec
        simp only [smul_smul] at this
        simpa [div_eq_inv_mul] using this
      rw [h1, hwR]
      congr 1
      ring
    have hhalf : ∀ z ∈ K, ⟪p - O, z - p⟫ ≤ 0 := by
      intro z hz
      have hval := sub_nonneg.mpr (h.2.2.2 z hz)
      rw [heq z, hs0, zero_mul, zero_sub] at hval
      nlinarith
    exact ⟨hs0, hv_formula, hhalf⟩
  · rintro ⟨rfl, rfl, hhalf⟩
    refine ⟨le_refl 0, ?_, ?_, ?_⟩
    · rw [zero_add, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
        ← dist_eq_norm, dist_comm, hp, inv_mul_cancel₀ hR.ne']
    · have hsub : val 0 (R⁻¹ • (p - O)) q - val 0 (R⁻¹ • (p - O)) p = 0 := by
        simp only [val, zero_mul, zero_sub, real_inner_smul_left]
        have hi : ⟪p - O, q⟫ - ⟪p - O, p⟫ = 0 := by
          rw [← inner_sub_right, real_inner_comm (q - p) (p - O), hi0]
        linear_combination -(2 * R⁻¹) * hi
      linarith
    · intro z hz
      have hsub : val 0 (R⁻¹ • (p - O)) z - val 0 (R⁻¹ • (p - O)) p =
          -(2 * R⁻¹ * ⟪p - O, z - p⟫) := by
        simp only [val, zero_mul, zero_sub, real_inner_smul_left]
        rw [inner_sub_right]
        ring
      have hnn : 0 ≤ -(2 * R⁻¹ * ⟪p - O, z - p⟫) := by
        have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
          (inv_pos.mpr hR).le) (hhalf z hz)
        linarith
      linarith

/-- 若 `K` 中存在严格位于切线外侧的见证点 `a`（`0 < ⟪p - O, a - p⟫`），
    则连同切线边界 `⟪q - p, p - O⟫ = 0`（及 `s = 0`）在内全部无支撑。 -/
theorem no_support_of_inner_nonpos_of_witness (h : Support K p q s v) (reg : NormalAt K p (p - O))
    (hR : 0 < R) (hp : dist O p = R) (hT : T ∈ K) (hTR : dist O T = R) (hTne : T ≠ p)
    (hqR : R < dist O q) (ha : a ∈ K) (haw : 0 < ⟪p - O, a - p⟫)
    (hnp : ⟪q - p, p - O⟫ ≤ 0) : False := by
  rcases hnp.eq_or_lt with h0 | hneg
  · have hiff := (support_of_inner_eq_zero_iff hR reg hp hT hTR hTne hqR h0).mp h
    linarith [hiff.2.2 a ha]
  · exact no_support_of_inner_neg h reg hp hT hTR hTne hqR hneg

/-- **更强无除法必要条件（包含 `s = 0`，不要求 `q ∈ K`）**：
    任意支撑均迫使 `q` 位于闭外半平面且满足对所有 `a ∈ K` 的无除法空圆/半平面不等式。 -/
theorem support_arc_nec (h : Support K p q s v) (reg : NormalAt K p (p - O))
    (hp : dist O p = R) (hT : T ∈ K) (hTR : dist O T = R) (hTne : T ≠ p)
    (hqR : R < dist O q) :
    0 ≤ ⟪p - O, q - p⟫ ∧
    ∀ a ∈ K, (dist O q ^ 2 - R ^ 2) * ⟪p - O, a - p⟫ ≤
      ⟪p - O, q - p⟫ * (dist O a ^ 2 - R ^ 2) := by
  obtain ⟨w, _, _, hwpos, heq⟩ := normal_form_circle_of_witness h reg hp hT hTR hTne
  have hR0 : 0 ≤ R := hp ▸ dist_nonneg
  have hDq : 0 < dist O q ^ 2 - R ^ 2 := by nlinarith
  have hw0 : 0 < w := hwpos hqR
  have hqeq : s * (dist O q ^ 2 - R ^ 2) = w * ⟪p - O, q - p⟫ := by
    have := sub_eq_zero.mpr h.2.2.1.symm
    rw [heq q] at this
    linarith
  have hHq_nn : 0 ≤ ⟪p - O, q - p⟫ := by
    have h1 : 0 ≤ w * ⟪p - O, q - p⟫ := hqeq ▸ mul_nonneg h.1 hDq.le
    exact nonneg_of_mul_nonneg_right h1 hw0
  refine ⟨hHq_nn, fun a ha => ?_⟩
  have ha_nn : 0 ≤ s * (dist O a ^ 2 - R ^ 2) - w * ⟪p - O, a - p⟫ := by
    have := sub_nonneg.mpr (h.2.2.2 a ha)
    rwa [heq a] at this
  have hmul : 0 ≤ (dist O q ^ 2 - R ^ 2) * (s * (dist O a ^ 2 - R ^ 2) - w * ⟪p - O, a - p⟫) :=
    mul_nonneg hDq.le ha_nn
  have hrew : (dist O q ^ 2 - R ^ 2) * (s * (dist O a ^ 2 - R ^ 2) - w * ⟪p - O, a - p⟫) =
      w * (⟪p - O, q - p⟫ * (dist O a ^ 2 - R ^ 2) - (dist O q ^ 2 - R ^ 2) * ⟪p - O, a - p⟫) := by
    linear_combination (dist O a ^ 2 - R ^ 2) * hqeq
  rw [hrew] at hmul
  have := nonneg_of_mul_nonneg_right hmul hw0
  linarith

/-- **完整充要刻画（`↔`，包含 `s = 0`，不要求 `q ∈ K`）**。 -/
theorem support_arc_iff (hR : 0 < R) (reg : NormalAt K p (p - O))
    (hp : dist O p = R) (hT : T ∈ K) (hTR : dist O T = R) (hTne : T ≠ p)
    (hqR : R < dist O q) :
    (∃ s v, Support K p q s v) ↔
      0 ≤ ⟪p - O, q - p⟫ ∧
      ∀ a ∈ K, (dist O q ^ 2 - R ^ 2) * ⟪p - O, a - p⟫ ≤
        ⟪p - O, q - p⟫ * (dist O a ^ 2 - R ^ 2) := by
  constructor
  · rintro ⟨s, v, h⟩
    exact support_arc_nec h reg hp hT hTR hTne hqR
  · rintro ⟨hHq_nn, hbound⟩
    have hDq : 0 < dist O q ^ 2 - R ^ 2 := by nlinarith
    rcases hHq_nn.eq_or_lt with h0 | hpos
    · refine ⟨0, R⁻¹ • (p - O), ?_⟩
      refine (support_of_inner_eq_zero_iff hR reg hp hT hTR hTne hqR
        (by rw [real_inner_comm]; exact h0.symm)).mpr ⟨rfl, rfl, fun z hz => ?_⟩
      have hb := hbound z hz
      rw [← h0, zero_mul] at hb
      exact nonpos_of_mul_nonpos_right hb hDq
    · let lam : ℝ := (dist O q ^ 2 - R ^ 2) / (2 * ⟪p - O, q - p⟫)
      let c : P := O + lam • (p - O)
      have hdist_diff : ∀ z : P,
          dist c z ^ 2 - dist c p ^ 2 = (dist O z ^ 2 - R ^ 2) - 2 * lam * ⟪p - O, z - p⟫ := by
        intro z
        have hp' : ‖p - O‖ ^ 2 = R ^ 2 := by rw [← dist_eq_norm, dist_comm, hp]
        have hz_eq : z - c = (z - O) - lam • (p - O) := by dsimp [c]; abel
        have hp_eq : p - c = (p - O) - lam • (p - O) := by dsimp [c]; abel
        have hzp : z - p = (z - O) - (p - O) := by abel
        rw [dist_comm c z, dist_comm c p, dist_eq_norm, dist_eq_norm, hz_eq, hp_eq,
          norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right,
          hzp, inner_sub_right (p - O) (z - O) (p - O), real_inner_comm (p - O) (z - O)]
        have hDz' : ‖z‖ ^ 2 - 2 * ⟪z, O⟫ + ‖O‖ ^ 2 = dist O z ^ 2 := by
          rw [← norm_sub_sq_real, ← dist_eq_norm, dist_comm]
        have hself : ‖p - O - lam • (p - O)‖ ^ 2 = (1 - lam) ^ 2 * R ^ 2 := by
          rw [show p - O - lam • (p - O) = (1 - lam) • (p - O) by rw [sub_smul, one_smul],
            norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hp']
        have hlam_sq : ‖lam • (p - O)‖ ^ 2 = lam ^ 2 * R ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hp']
        have hinner_self : ⟪p - O, p - O⟫ = R ^ 2 := by
          rw [real_inner_self_eq_norm_sq, hp']
        rw [hDz', hself, hlam_sq, hinner_self]
        ring
      let s0 : ℝ := (1 + ‖c‖)⁻¹
      have hs0_pos : 0 < s0 := inv_pos.mpr (by linarith [norm_nonneg c])
      refine ⟨s0, s0 • c, hs0_pos.le, ?_, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0_pos]
        have hid : s0 * (1 + ‖c‖) = 1 := inv_mul_cancel₀ (by linarith [norm_nonneg c])
        linarith
      · rw [score, score]
        have hq0 : dist c q ^ 2 - dist c p ^ 2 = 0 := by
          rw [hdist_diff q]
          dsimp [lam]
          field_simp [hpos.ne']
          ring
        have hqp : dist c p ^ 2 = dist c q ^ 2 := by linarith
        rw [hqp]
      · intro z hz
        rw [score, score]
        have hz0 : 0 ≤ dist c z ^ 2 - dist c p ^ 2 := by
          rw [hdist_diff z]
          dsimp [lam]
          have hb := hbound z hz
          have hnum : 0 ≤ ⟪p - O, q - p⟫ * (dist O z ^ 2 - R ^ 2) -
              (dist O q ^ 2 - R ^ 2) * ⟪p - O, z - p⟫ := by linarith
          have hdiv : 0 ≤ (⟪p - O, q - p⟫ * (dist O z ^ 2 - R ^ 2) -
              (dist O q ^ 2 - R ^ 2) * ⟪p - O, z - p⟫) / ⟪p - O, q - p⟫ :=
            div_nonneg hnum hpos.le
          have heq_f : (dist O z ^ 2 - R ^ 2) -
              2 * ((dist O q ^ 2 - R ^ 2) / (2 * ⟪p - O, q - p⟫)) * ⟪p - O, z - p⟫ =
              (⟪p - O, q - p⟫ * (dist O z ^ 2 - R ^ 2) -
              (dist O q ^ 2 - R ^ 2) * ⟪p - O, z - p⟫) / ⟪p - O, q - p⟫ := by
            field_simp [hpos.ne']
          rwa [heq_f]
        nlinarith

/-- **统一无除法挡点排除定理**（同时覆盖 `⟪p - O, q - p⟫ < 0, = 0, > 0` 与 `s = 0`）。 -/
theorem no_support_of_witness_ratio (h : Support K p q s v) (reg : NormalAt K p (p - O))
    (hp : dist O p = R) (hT : T ∈ K) (hTR : dist O T = R) (hTne : T ≠ p)
    (hqR : R < dist O q) (ha : a ∈ K)
    (hlt : ⟪p - O, q - p⟫ * (dist O a ^ 2 - R ^ 2) <
      (dist O q ^ 2 - R ^ 2) * ⟪p - O, a - p⟫) : False := by
  have hnec := (support_arc_nec h reg hp hT hTR hTne hqR).2 a ha
  linarith

/-- 当 `0 < ⟪p - O, q - p⟫` 且 `R < dist O q` 时，`s` 自动严格为正，空圆圆心精确落在
    射线 `O + lam • (p - O)`（`lam > 1`）上。 -/
theorem support_arc_empty_circle (h : Support K p q s v) (reg : NormalAt K p (p - O))
    (hp : dist O p = R) (hT : T ∈ K) (hTR : dist O T = R) (hTne : T ≠ p)
    (hqR : R < dist O q) (hpos : 0 < ⟪p - O, q - p⟫) :
    let lam := (dist O q ^ 2 - R ^ 2) / (2 * ⟪p - O, q - p⟫)
    let c := O + lam • (p - O)
    0 < s ∧ 1 < lam ∧ v = s • c ∧ dist c q = dist c p ∧ ∀ a ∈ K, dist c p ≤ dist c a := by
  intro lam c
  have hs_ne : s ≠ 0 := by
    intro hs0
    have hi0 := (support_eq_zero_iff_inner_eq_zero h reg hp hT hTR hTne hqR).mp hs0
    rw [real_inner_comm] at hi0
    linarith
  have hs_pos : 0 < s := lt_of_le_of_ne h.1 hs_ne.symm
  have hqne : q ≠ p := by intro heq; rw [heq, hp] at hqR; linarith
  have hlam : 1 < lam := by
    dsimp [lam]
    rw [one_lt_div (by linarith)]
    have hD := circle_dist_sq_sub hp q
    have hq_norm : 0 < ‖q - p‖ ^ 2 := pow_pos (norm_sub_pos_iff.mpr hqne) 2
    linarith
  obtain ⟨w, _, _, hwpos, heq⟩ := normal_form_circle_of_witness h reg hp hT hTR hTne
  have hqeq : s * (dist O q ^ 2 - R ^ 2) = w * ⟪p - O, q - p⟫ := by
    have := sub_eq_zero.mpr h.2.2.1.symm
    rw [heq q] at this
    linarith
  have hw_eq : w = 2 * s * lam := by
    dsimp [lam]
    field_simp [hpos.ne']
    linarith
  have hvec_eq : ∀ z : P, 2 * ⟪v - s • c, z - p⟫ = 0 := by
    intro z
    have hz := heq z
    have h1 : val s v z - val s v p =
        s * (dist O z ^ 2 - R ^ 2) - 2 * ⟪v - s • O, z - p⟫ := by
      have hsub : ‖z - O‖ ^ 2 - ‖p - O‖ ^ 2 = dist O z ^ 2 - R ^ 2 := by
        rw [← dist_eq_norm, ← dist_eq_norm, dist_comm z O, dist_comm p O, hp]
      have hval : val s v z - val s v p =
          s * (‖z - O‖ ^ 2 - ‖p - O‖ ^ 2) - 2 * ⟪v - s • O, z - p⟫ := by
        have hz_n : ‖z - O‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪O, z⟫ + ‖O‖ ^ 2 := by
          rw [norm_sub_sq_real, real_inner_comm O z]
        have hp_n : ‖p - O‖ ^ 2 = ‖p‖ ^ 2 - 2 * ⟪O, p⟫ + ‖O‖ ^ 2 := by
          rw [norm_sub_sq_real, real_inner_comm O p]
        simp only [val, inner_sub_left, real_inner_smul_left, inner_sub_right]
        rw [hz_n, hp_n]
        ring
      rw [hval, hsub]
    have h2 : 2 * ⟪v - s • O, z - p⟫ = w * ⟪p - O, z - p⟫ := by linarith
    have h3 : v - s • c = (v - s • O) - (s * lam) • (p - O) := by
      dsimp [c]; rw [smul_add, smul_smul]; abel
    rw [h3, inner_sub_left, real_inner_smul_left]
    linarith [h2, congrArg (fun x => x * ⟪p - O, z - p⟫) hw_eq]
  have hv_eq : v = s • c := by
    have h0 := hvec_eq (p + (v - s • c))
    simp only [add_sub_cancel_left] at h0
    have hself : ⟪v - s • c, v - s • c⟫ = 0 := by linarith
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)
  have hcq : dist c q = dist c p := by
    have hq := h.2.2.1
    rw [hv_eq, score, score] at hq
    have hsq : dist c p ^ 2 = dist c q ^ 2 := by
      have := mul_left_cancel₀ hs_pos.ne' hq
      linarith
    exact ((sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq).symm
  have hca : ∀ a ∈ K, dist c p ≤ dist c a := by
    intro a ha
    have hle := h.2.2.2 a ha
    rw [hv_eq, score, score] at hle
    have hsq : dist c p ^ 2 ≤ dist c a ^ 2 := by
      have := le_of_mul_le_mul_left hle hs_pos
      linarith
    exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp hsq
  exact ⟨hs_pos, hlam, hv_eq, hcq, hca⟩

/-- 通用抽象反例：当仅假设 `⟪q - p, p - O⟫ ≤ 0`（取等号 `= 0`）并包含圆弧与顶点 `T` 时，
    `s = 0` 的切半平面支撑确实存在。 -/
theorem counterexample_inner_eq_zero :
    let O : P := 0
    let R : ℝ := 1
    let p : P := vec2 0 1
    let T : P := vec2 0 (-1)
    let q : P := vec2 1 1
    let K : Set P := insert T (unitVec '' Icc (0 : ℝ) Real.pi)
    0 < R ∧ dist O p = R ∧ NormalAt K p (p - O) ∧
    T ∈ K ∧ dist O T = R ∧ T ≠ p ∧
    R < dist O q ∧ ⟪q - p, p - O⟫ = 0 ∧
    Support K p q 0 (vec2 0 1) := by
  intro O R p T q K
  have hR : 0 < R := zero_lt_one
  have hp : dist O p = R := by
    change dist (0 : P) (vec2 0 1) = 1
    rw [dist_zero_left]
    have hsq : ‖vec2 0 1‖ ^ 2 = 1 := by simp [norm2, vec2]
    nlinarith [norm_nonneg (vec2 0 1)]
  have hnorm : NormalAt K p (p - O) := by
    have hsub : (fun t => O + R • unitVec t) '' Icc (0 : ℝ) Real.pi ⊆ K := by
      rintro z ⟨t, ht, rfl⟩
      exact Or.inr ⟨t, ht, by simp [O, R]⟩
    have hn := normalAt_of_circle_arc_interior hR
      (θ := Real.pi / 2) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hsub
    have hpeq : O + R • unitVec (Real.pi / 2) = p := by
      ext i; fin_cases i <;> simp [O, R, p, unitVec, vec2]
    rwa [hpeq] at hn
  have hTmem : T ∈ K := mem_insert T _
  have hTR : dist O T = R := by
    change dist (0 : P) (vec2 0 (-1)) = 1
    rw [dist_zero_left]
    have hsq : ‖vec2 0 (-1)‖ ^ 2 = 1 := by simp [norm2, vec2]
    nlinarith [norm_nonneg (vec2 0 (-1))]
  have hTne : T ≠ p := by
    intro heq
    have := congrArg (fun z : P => z 1) heq
    simp [T, p, vec2] at this
    norm_num at this
  have hqR : R < dist O q := by
    change (1 : ℝ) < dist (0 : P) (vec2 1 1)
    rw [dist_zero_left]
    have hsq : ‖vec2 1 1‖ ^ 2 = 2 := by simp [norm2, vec2]; norm_num
    nlinarith [norm_nonneg (vec2 1 1)]
  have hi0 : ⟪q - p, p - O⟫ = 0 := by
    rw [dot2]; simp [q, p, O, vec2]
  have hsupp : Support K p q 0 (vec2 0 1) := by
    refine (support_of_inner_eq_zero_iff hR hnorm hp hTmem hTR hTne hqR hi0).mpr ?_
    refine ⟨rfl, by simp [R, O, p], ?_⟩
    rintro z (rfl | ⟨t, _, rfl⟩)
    · rw [dot2]; simp [O, p, T, vec2]
    · rw [dot2]
      simp [O, p, unitVec, vec2]
      linarith [Real.sin_le_one t]
  exact ⟨hR, hp, hnorm, hTmem, hTR, hTne, hqR, hi0, hsupp⟩

/-- 从任意无支撑结论直接导出 `Agrees`。 -/
lemma agrees_of_no_support {D : RealConfigJointData} {W : Set P} {x y : Site}
    (h : ∀ s v, ¬ Support W x.1 y.1 s v) : Agrees D W x y :=
  fun s v hs _ => (h s v hs).elim

end GeneralCircle

/-! ## 第二部分：交替相似变换 `simStep` / `simIter` 保持内积与 `NormalAt` -/

section SimTransform

variable {E O p K W : P} {k : ℝ}

/-- `conjY` 保持实内积。 -/
lemma conjY_inner (x y : P) : ⟪conjY x, conjY y⟫ = ⟪x, y⟫ := by
  rw [dot2, dot2]
  simp [conjY]

/-- 单步相似变换 `simStep E k` 对两差分向量的内积缩放因子为 `k²`。 -/
lemma simStep_inner_sub (E : P) (k : ℝ) (x y u v : P) :
    ⟪simStep E k x - simStep E k y, simStep E k u - simStep E k v⟫ =
      k ^ 2 * ⟪x - y, u - v⟫ := by
  unfold simStep
  have h1 : E + k • conjY (x - E) - (E + k • conjY (y - E)) = k • conjY (x - y) := by
    rw [add_sub_add_left_eq_sub, ← smul_sub, ← conjY_sub, sub_sub_sub_cancel_right]
  have h2 : E + k • conjY (u - E) - (E + k • conjY (v - E)) = k • conjY (u - v) := by
    rw [add_sub_add_left_eq_sub, ← smul_sub, ← conjY_sub, sub_sub_sub_cancel_right]
  rw [h1, h2, real_inner_smul_left, real_inner_smul_right, conjY_inner]
  ring

/-- 任意 `j : ℕ` 次迭代 `simIter E k j` 对两差分向量的内积缩放因子为 `k^(2j)`。 -/
lemma simIter_inner_sub (E : P) (k : ℝ) (j : ℕ) (x y u v : P) :
    ⟪simIter E k j x - simIter E k j y, simIter E k j u - simIter E k j v⟫ =
      k ^ (2 * j) * ⟪x - y, u - v⟫ := by
  induction j with
  | zero => simp [simIter_zero]
  | succ n ih =>
    rw [simIter_succ, simIter_succ, simIter_succ, simIter_succ, simStep_inner_sub, ih]
    ring

/-- 连续线性映射 `conjY` 的 `HasDerivAt`。 -/
lemma hasDerivAt_conjY {f : ℝ → P} {t : P} {x : ℝ} (hf : HasDerivAt f t x) :
    HasDerivAt (fun s => conjY (f s)) (conjY t) x := by
  let Llin : P →ₗ[ℝ] P :=
    { toFun := conjY
      map_add' := fun a b => by
        ext i; fin_cases i
        · simp [conjY]
        · simp [conjY]; ring
      map_smul' := fun r a => by ext i; fin_cases i <;> simp [conjY] }
  let L : P →L[ℝ] P := Llin.toContinuousLinearMap
  exact L.hasFDerivAt.comp_hasDerivAt x hf

/-- 单步相似变换 `simStep E k`（含 `conjY` 反射）保持 `NormalAt`（反向参数化切向量）。 -/
theorem simStep_normalAt {K W : Set P} {E O p : P} {k : ℝ} (hk : 0 < k)
    (hsub : simStep E k '' K ⊆ W) (reg : NormalAt K p (p - O)) :
    NormalAt W (simStep E k p) (simStep E k p - simStep E k O) := by
  obtain ⟨hn, t, ⟨f, x, hfx, hder, hmem⟩, ht0, ht1⟩ := reg
  have hdiff : simStep E k p - simStep E k O = k • conjY (p - O) := by
    unfold simStep
    rw [add_sub_add_left_eq_sub, ← smul_sub, ← conjY_sub, sub_sub_sub_cancel_right]
  have hn' : simStep E k p - simStep E k O ≠ 0 := by
    rw [hdiff]
    intro hz
    have h0 : ‖k • conjY (p - O)‖ = 0 := by rw [hz, norm_zero]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk, conjY_norm] at h0
    exact hn (norm_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hk.ne'))
  refine ⟨hn', -(k • conjY t), ?_, ?_, ?_⟩
  · let φ : ℝ → ℝ := fun s => 2 * x - s
    have hφx : φ x = x := by dsimp [φ]; ring
    have hφ : HasDerivAt φ (-1) x := (hasDerivAt_id' x).const_sub (2 * x)
    have hcomp : HasDerivAt (fun s => f (φ s)) (-t) x := by
      have hder' : HasDerivAt f t (φ x) := by rwa [hφx]
      have hc := hder'.scomp x hφ
      have hc' : HasDerivAt (fun s => f (φ s)) ((-1 : ℝ) • t) x := by convert hc using 1; rfl
      simpa [neg_one_smul] using hc'
    have hstep : HasDerivAt (fun s => simStep E k (f (φ s))) (-(k • conjY t)) x := by
      unfold simStep
      have h1 : HasDerivAt (fun s => f (φ s) - E) (-t) x := hcomp.sub_const E
      have h2 : HasDerivAt (fun s => conjY (f (φ s) - E)) (conjY (-t)) x :=
        hasDerivAt_conjY h1
      have h3 : HasDerivAt (fun s => E + k • conjY (f (φ s) - E)) (k • conjY (-t)) x :=
        (h2.const_smul k).const_add E
      have hcneg : conjY (-t) = -conjY t := by ext i; fin_cases i <;> simp [conjY]
      rw [hcneg, smul_neg] at h3
      exact h3
    refine ⟨fun s => simStep E k (f (φ s)), x, ?_, hstep, ?_⟩
    · simp [hφx, hfx]
    · have hmem' : ∀ᶠ y in 𝓝 (φ x), f y ∈ K := by rwa [hφx]
      have hev : ∀ᶠ s in 𝓝 x, f (φ s) ∈ K := hφ.continuousAt.tendsto.eventually hmem'
      exact hev.mono fun s hs => hsub ⟨f (φ s), hs, rfl⟩
  · rw [hdiff]; simp [conjY, ht0]
  · rw [hdiff]; simp [conjY, ht1]; ring

/-- 任意 `j : ℕ` 次交替相似变换 `simIter E k j` 保持 `NormalAt`（兼容奇偶层）。 -/
theorem simIter_normalAt {K W : Set P} {E O p : P} {k : ℝ} (hk : 0 < k)
    (j : ℕ) (hsub : simIter E k j '' K ⊆ W) (reg : NormalAt K p (p - O)) :
    NormalAt W (simIter E k j p) (simIter E k j p - simIter E k j O) := by
  induction j generalizing W with
  | zero =>
    rw [simIter_zero, simIter_zero]
    rw [simIter_zero_image] at hsub
    obtain ⟨hn, t, ⟨f, x, hfx, hder, hmem⟩, ht0, ht1⟩ := reg
    exact ⟨hn, t, ⟨f, x, hfx, hder, hmem.mono fun s hs => hsub hs⟩, ht0, ht1⟩
  | succ n ih =>
    have h1 := ih (W := simIter E k n '' K) subset_rfl
    have hsub' : simStep E k '' (simIter E k n '' K) ⊆ W := by
      rintro z ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact hsub ⟨w, hw, by rw [simIter_succ]⟩
    have h2 := simStep_normalAt hk hsub' h1
    simpa [simIter_succ] using h2

end SimTransform

/-! ## 第三部分：`Plan` 上的真实调用引理（`central`、`turn`、`rep j '' turn`） -/

section PlanApplications

variable (p : Plan)

lemma Core_subset_builtK : p.Core ⊆ p.built.K := by
  intro z hz
  exact Or.inl (Or.inl (Or.inl hz))

lemma pool_eq_rightPool : p.pool = rightPool p.built := rfl

lemma pool_subset_builtK : p.pool ⊆ p.built.K := by
  rw [pool_eq_rightPool]
  exact rightPool_sub_K p.built

lemma central_ground_subset_Core : ground p.central ⊆ p.Core := by
  unfold Plan.Core Plan.head Plan.primary
  rw [ground_union, ground_union, ground_union]
  intro z hz
  exact Or.inl (Or.inl (Or.inl hz))

lemma centralZ_mem_Core : centralZ ∈ p.Core := by
  rw [Plan.base_corner]
  exact p.corners_in (mem_insert zCorner _)

lemma turn_ground_subset_arc : ground p.turn ⊆ p.arc := by
  unfold Plan.turn Plan.arc arcTarget
  rw [ground_graph]
  rintro _ ⟨θ, hθ, rfl⟩
  refine Or.inr ⟨θ, hθ, ?_⟩
  rw [Plan.face, DT.Lean15G.switchCircleChart_atAngle]

lemma T_mem_arc : p.T ∈ p.arc := by
  unfold Plan.arc arcTarget
  exact Or.inl p.tip_eq.symm

lemma arc_subset_T0 : p.arc ⊆ p.T0 := p.arcT0

lemma T0_subset_pool : p.T0 ⊆ p.pool := by
  intro z hz
  exact Or.inl (mem_iUnion.mpr ⟨0, ⟨z, hz, simIter_zero _ _ _⟩⟩)

lemma rep_T0_subset_pool (j : ℕ) : p.pt j '' p.T0 ⊆ p.pool := by
  intro z hz
  exact Or.inl (mem_iUnion.mpr ⟨j, hz⟩)

lemma rep_arc_subset_pool (j : ℕ) : p.pt j '' p.arc ⊆ p.pool :=
  (image_mono (arc_subset_T0 p)).trans (rep_T0_subset_pool p j)

lemma central_dist_one (u : ℝ) : dist (0 : P) (centralArcPt p.X u) = 1 := by
  rw [dist_zero_left]
  exact norm_unitVec _

lemma centralZ_dist_one : dist (0 : P) centralZ = 1 := by
  rw [dist_zero_left]
  have hsq : ‖centralZ‖ ^ 2 = 1 := by simp [centralZ, norm2, vec2]
  nlinarith [norm_nonneg centralZ]

lemma centralZ_ne_pt {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : centralZ ≠ centralArcPt p.X u := by
  intro heq
  have h1 := congrArg (fun z : P => z 1) heq
  have harg_pos : 0 < Real.pi / 2 - 2 * p.X * u := by
    have hX := p.pars.hX_bounds
    have h1 : 2 * p.X * u < 2 * 0.7395 * 1 := by nlinarith [hX.2, hu.1, hu.2]
    linarith [Real.pi_gt_three]
  have harg_lt : Real.pi / 2 - 2 * p.X * u < Real.pi := by
    nlinarith [p.pars.hX_pos, hu.1, Real.pi_pos]
  have hsin_pos : 0 < Real.sin (Real.pi / 2 - 2 * p.X * u) :=
    Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt
  simp [centralZ, centralArcPt, unitVec, vec2] at h1
  linarith

lemma switchArc_dist_R (θ : ℝ) : dist p.O (switchArcPt p.O p.R θ) = p.R := by
  change dist p.O (p.O + p.R • unitVec θ) = p.R
  rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos p.rpos, norm_unitVec, mul_one]

lemma T_dist_R : dist p.O p.T = p.R := by
  rw [← p.tip_eq]
  exact p.face_member (p.tip_eq ▸ T_mem_arc p)

lemma T_ne_switchArc {θ : ℝ} (hθ : θ ∈ Ioo p.low p.high) :
    p.T ≠ switchArcPt p.O p.R θ := by
  rw [← p.tip_eq]
  rw [Plan.face, DT.Lean15G.switchCircleChart_atAngle]
  intro heq
  have hsub : p.R • unitVec p.tip = p.R • unitVec θ := add_left_cancel heq
  have hu : unitVec p.tip = unitVec θ := smul_right_injective P p.rpos.ne' hsub
  have hc := p.corners
  have hδpos : 0 < p.tip - θ := by linarith [hθ.2, hc.2.1]
  have hδlt : p.tip - θ < 2 * Real.pi := by linarith [hθ.1, hc.2.2]
  have hdot : ⟪unitVec p.tip, unitVec θ⟫ = 1 := by
    rw [hu, real_inner_self_eq_norm_sq, norm_unitVec]; norm_num
  have hcos : Real.cos (p.tip - θ) = 1 := by
    rw [Real.cos_sub]
    rw [dot2] at hdot
    simp [unitVec, vec2] at hdot
    linarith
  have hlt1 : Real.cos (p.tip - θ) < 1 := by
    rcases le_or_gt (p.tip - θ) Real.pi with hle | hgt
    · simpa [Real.cos_zero] using
        Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hle hδpos
    · have : Real.cos (p.tip - θ) = Real.cos (2 * Real.pi - (p.tip - θ)) := by
        rw [Real.cos_two_pi_sub]
      rw [this]
      have hcos' := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (x := 0)
        (y := 2 * Real.pi - (p.tip - θ)) (by linarith [hgt]) (by linarith [hδlt])
      simpa [Real.cos_zero] using hcos'
  linarith

/-! ### 3.1 `central` 中央圆弧实际调用引理 -/

/-- `central` 任意内点 `u ∈ (0, 1)` 在任何包含 `ground p.central` 的集合 `W` 中满足 `NormalAt`。 -/
theorem central_normalAt {W : Set P} (hW : ground p.central ⊆ W)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    NormalAt W (centralArcPt p.X u) (centralArcPt p.X u - 0) := by
  have hX := p.pars.hX_pos
  have harc : (fun t => (0 : P) + (1 : ℝ) • unitVec t) ''
      Icc (Real.pi / 2 - 2 * p.X) (Real.pi / 2) ⊆ W := by
    rintro _ ⟨t, ht, rfl⟩
    let s := (Real.pi / 2 - t) / (2 * p.X)
    have hs : s ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [ht.2]) (by linarith),
       (div_le_one (by linarith)).mpr (by linarith [ht.1])⟩
    have harg : Real.pi / 2 - 2 * p.X * s = t := by dsimp [s]; field_simp [hX.ne']; ring
    have heq : (0 : P) + (1 : ℝ) • unitVec t = centralArcPt p.X s := by
      simp [centralArcPt, harg]
    dsimp only
    rw [heq]
    exact hW ⟨(centralArcPt p.X s, centralArcLabel p.X s), ⟨s, hs, rfl⟩, rfl⟩
  have hθ : Real.pi / 2 - 2 * p.X * u ∈ Ioo (Real.pi / 2 - 2 * p.X) (Real.pi / 2) :=
    ⟨by nlinarith [hu.2], by nlinarith [hu.1]⟩
  have hn := normalAt_of_circle_arc_interior (K := W) (O := 0) (R := 1) zero_lt_one hθ harc
  simpa [centralArcPt] using hn

/-- `central` 内点排除任意严格圆外且 `⟪q - p_u, p_u⟫ < 0` 的点（含 `s = 0`，不要求 `q ∈ W`）。 -/
theorem central_no_support_neg {W : Set P} (hWc : ground p.central ⊆ W) (hWz : centralZ ∈ W)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) {q v : P} {s : ℝ}
    (hq : 1 < dist (0 : P) q) (hneg : ⟪q - centralArcPt p.X u, centralArcPt p.X u⟫ < 0) :
    ¬ Support W (centralArcPt p.X u) q s v := fun hs =>
  no_support_of_inner_neg hs (central_normalAt p hWc hu) (central_dist_one p u)
    hWz centralZ_dist_one (centralZ_ne_pt p hu) hq (by simpa using hneg)

theorem central_no_support_neg_K {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) {q v : P} {s : ℝ}
    (hq : 1 < dist (0 : P) q) (hneg : ⟪q - centralArcPt p.X u, centralArcPt p.X u⟫ < 0) :
    ¬ Support p.built.K (centralArcPt p.X u) q s v :=
  central_no_support_neg p ((central_ground_subset_Core p).trans (Core_subset_builtK p))
    (Core_subset_builtK p (centralZ_mem_Core p)) hu hq hneg

theorem central_agrees_neg_K {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) {y : Site}
    (hq : 1 < dist (0 : P) y.1) (hneg : ⟪y.1 - centralArcPt p.X u, centralArcPt p.X u⟫ < 0) :
    Agrees p.built p.built.K (centralArcPt p.X u, centralArcLabel p.X u) y :=
  agrees_of_no_support fun _ _ hs => central_no_support_neg_K p hu hq hneg hs

/-- `central` 内点完整充要刻画（`W ⊇ ground p.central ∪ {centralZ}`，含 `s = 0`）。 -/
theorem central_support_iff {W : Set P} (hWc : ground p.central ⊆ W) (hWz : centralZ ∈ W)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) {q : P} (hq : 1 < dist (0 : P) q) :
    (∃ s v, Support W (centralArcPt p.X u) q s v) ↔
      0 ≤ ⟪centralArcPt p.X u, q - centralArcPt p.X u⟫ ∧
      ∀ a ∈ W, (dist (0 : P) q ^ 2 - 1) * ⟪centralArcPt p.X u, a - centralArcPt p.X u⟫ ≤
        ⟪centralArcPt p.X u, q - centralArcPt p.X u⟫ * (dist (0 : P) a ^ 2 - 1) := by
  have := support_arc_iff (K := W) (O := 0) (R := 1) (p := centralArcPt p.X u) (T := centralZ)
    (q := q) zero_lt_one (central_normalAt p hWc hu) (central_dist_one p u)
    hWz centralZ_dist_one (centralZ_ne_pt p hu) hq
  simpa using this

/-- `central` 内点含边界 `⟪q - p_u, p_u⟫ = 0` 排除（需额外见证点 `a ∈ W`）。 -/
theorem central_no_support_nonpos_of_witness {W : Set P}
    (hWc : ground p.central ⊆ W) (hWz : centralZ ∈ W)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) {q a v : P} {s : ℝ}
    (hq : 1 < dist (0 : P) q) (ha : a ∈ W)
    (haw : 0 < ⟪centralArcPt p.X u, a - centralArcPt p.X u⟫)
    (hnp : ⟪q - centralArcPt p.X u, centralArcPt p.X u⟫ ≤ 0) :
    ¬ Support W (centralArcPt p.X u) q s v := fun hs =>
  no_support_of_inner_nonpos_of_witness hs (central_normalAt p hWc hu) zero_lt_one
    (central_dist_one p u) hWz centralZ_dist_one (centralZ_ne_pt p hu) hq ha
    (by simpa using haw) (by simpa using hnp)

theorem central_no_support_of_witness_ratio_K {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    {q a v : P} {s : ℝ} (hq : 1 < dist (0 : P) q) (ha : a ∈ p.built.K)
    (hlt : ⟪centralArcPt p.X u, q - centralArcPt p.X u⟫ * (dist (0 : P) a ^ 2 - 1) <
      (dist (0 : P) q ^ 2 - 1) * ⟪centralArcPt p.X u, a - centralArcPt p.X u⟫) :
    ¬ Support p.built.K (centralArcPt p.X u) q s v := fun hs =>
  no_support_of_witness_ratio hs
    (central_normalAt p ((central_ground_subset_Core p).trans (Core_subset_builtK p)) hu)
    (central_dist_one p u) (Core_subset_builtK p (centralZ_mem_Core p))
    centralZ_dist_one (centralZ_ne_pt p hu) hq ha (by simpa using hlt)

/-! ### 3.2 `central` 在真实构型 `p.built.K` 上的边界切线反例 -/

/-- 在 `p.s.lo..p.s.hi` 上 `s.O g 1` 单调递减且 `s.rail (-1) g 1 < 0`（用于确认 `p.built.K`
    在靠近 `(0, 1)` 的中央圆弧内点处的切线确实支撑 `p.built.K`）。 -/
private lemma rail_bot_y_neg (g : ℝ) (hg : g ∈ Icc (-p.X) p.G) :
    p.s.rail (-1) g 1 < 0 := by
  have hp := p.pars
  have hmem : g ∈ Icc p.s.lo p.s.hi := ⟨hp.hlo.le.trans hg.1, hg.2.trans hp.hhi.le⟩
  have hO0_neg : p.s.O (-p.X) 1 < 0 := by
    have hOeq := hp.hO0
    rw [Real.cos_pi_div_two_sub] at hOeq
    have hX := hp.hX_bounds
    have htube := p.ideal.sel.a.tube (show (-p.X) ∈ times p.X from ⟨le_rfl, hp.hG_icc.2.trans' hp.hXG⟩)
    have hx_lo : 0.30 + 0.7 * p.X ≤ p.s.x (-p.X) := by
      have := le_trans (le_max_right _ _) htube.1; linarith
    have hx_ge : (0.817 : ℝ) ≤ p.s.x (-p.X) := by linarith [hX.1]
    have hx_pos : 0 < p.s.x (-p.X) := by linarith
    have hsinX_pos : 0 < Real.sin p.X := Real.sin_pos_of_pos_of_lt_pi hp.hX_pos (by linarith [hX.2, Real.pi_gt_three])
    have hc_le : p.s.c (-p.X) ≤ 0.58 := by
      unfold StripData.c
      have hsq : 1 - p.s.x (-p.X) ^ 2 ≤ 0.58 ^ 2 := by nlinarith
      exact (Real.sqrt_le_iff).mpr ⟨by norm_num, hsq⟩
    have hr_le : p.s.r (-p.X) ≤ p.X / 0.817 := by
      rw [hp.hr0]
      exact div_le_div_of_nonneg_left hp.hX_pos.le (by norm_num) hx_ge
    have hrc_le : p.s.r (-p.X) * p.s.c (-p.X) ≤ 0.53 := by
      have hc_nn : 0 ≤ p.s.c (-p.X) := Real.sqrt_nonneg _
      have hXpos : 0 ≤ p.X / 0.817 := div_nonneg hp.hX_pos.le (by norm_num)
      have := mul_le_mul hr_le hc_le hc_nn hXpos
      have hdiv : p.X / 0.817 * 0.58 ≤ 0.53 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 0.817)]
        linarith [hX.2]
      exact this.trans hdiv
    have hsinX_gt : (0.67 : ℝ) < Real.sin p.X := by
      have h1 : p.X - p.X ^ 3 / 6 < Real.sin p.X := Real.sin_gt_sub_cube hp.hX_pos
      have hx1 : (0.7390 : ℝ) < p.X := hX.1
      have hx2 : p.X < (0.7395 : ℝ) := hX.2
      have hcube : p.X ^ 3 < 0.7395 ^ 3 := pow_lt_pow_left₀ hx2 hp.hX_pos.le (by norm_num)
      linarith
    have hcoef_pos : 0 < Real.sin p.X - p.s.r (-p.X) * p.s.c (-p.X) := by linarith
    have h1 := congrArg (fun z : P => z 1) hOeq
    simp only [PiLp.smul_apply, smul_eq_mul, eVec_one, Real.sin_neg] at h1
    nlinarith
  have hO_anti : AntitoneOn (fun t => p.s.O t 1) (Icc (-p.X) p.G) := by
    have hdO1 : ∀ t ∈ Icc (-p.X) p.G, HasDerivAt (fun u => p.s.O u 1)
        ((p.s.r t * (1 + p.s.x' t) / (p.s.x t * Real.sqrt (1 - p.s.x t ^ 2))) * Real.sin t) t := by
      intro t ht
      have htm : t ∈ Icc p.s.lo p.s.hi := ⟨hp.hlo.le.trans ht.1, ht.2.trans hp.hhi.le⟩
      have h1 := (EuclideanSpace.proj (1 : Fin 2) : P →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t (p.s.hd_O t htm)
      change HasDerivAt (fun u => p.s.O u 1) _ t at h1
      simpa [eVec_one] using h1
    refine antitoneOn_of_deriv_nonpos (convex_Icc (-p.X) p.G)
      (fun t ht => (hdO1 t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hdO1 t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Icc]
    intro t ht
    have htm : t ∈ Icc p.s.lo p.s.hi := ⟨hp.hlo.le.trans ht.1.le, ht.2.le.trans hp.hhi.le⟩
    rw [(hdO1 t (Ioo_subset_Icc_self ht)).deriv]
    have hnum : 0 < p.s.r t * (1 + p.s.x' t) := mul_pos (p.s.hr_pos t htm) (p.s.hxp_pos t htm)
    have hx_hi := p.s.hx_hi t htm
    have hden : 0 < p.s.x t * Real.sqrt (1 - p.s.x t ^ 2) :=
      mul_pos (p.s.x_pos htm) (Real.sqrt_pos.mpr (by nlinarith [p.s.x_pos htm]))
    have hsin_neg : Real.sin t < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [ht.2, hp.hG_icc.2])
        (by linarith [ht.1, hp.hX_bounds.2, Real.pi_gt_three])
    exact (mul_neg_of_pos_of_neg (div_pos hnum hden) hsin_neg).le
  have hOg_neg : p.s.O g 1 < 0 := lt_of_le_of_lt (hO_anti ⟨le_rfl, hp.hXG⟩ hg hg.1) hO0_neg
  have hang : p.s.normalAngle (-1) g ∈ Ioo (-Real.pi) 0 := by
    unfold StripData.normalAngle StripData.angle
    have ha_pos : 0 < Real.arcsin (p.s.x g) := Real.arcsin_pos.mpr (p.s.x_pos hmem)
    have ha_lt : Real.arcsin (p.s.x g) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
    exact ⟨by linarith [hg.1, hp.hX_bounds.2, Real.pi_gt_three], by linarith [hg.2, hp.hG_icc.2]⟩
  have hsin_neg : Real.sin (p.s.normalAngle (-1) g) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt hang.2 hang.1
  have hr_pos : 0 < p.s.r g := p.s.hr_pos g hmem
  have hreq : p.s.rail (-1) g 1 = p.s.O g 1 + p.s.r g * Real.sin (p.s.normalAngle (-1) g) := by
    simp [StripData.rail, StripData.normal, eVec_one]
  rw [hreq]
  nlinarith

/-- **真实构型反例**：对任意 `p : Plan`，在中央圆弧内点 `u = 1/100` 处存在严格圆外点 `q`
    （`1 < dist 0 q` 且 `⟪q - p_u, p_u⟫ = 0`）使得 `Support p.built.K p_u q 0 p_u` 成立。
    因此仅靠圆弧、顶点与 `⟪q - p, p - O⟫ ≤ 0` 无法排除边界等号 `= 0`（含 `s = 0`）。 -/
theorem central_counterexample_inner_eq_zero :
    let u : ℝ := 1 / 100
    let p₀ : P := centralArcPt p.X u
    let q : P := p₀ + normalVec (Real.pi / 2 - 2 * p.X * u)
    u ∈ Ioo (0 : ℝ) 1 ∧
    1 < dist (0 : P) q ∧
    ⟪q - p₀, p₀ - 0⟫ = 0 ∧
    Support p.built.K p₀ q 0 p₀ := by
  intro u p₀ q
  have hu : u ∈ Ioo (0 : ℝ) 1 := by norm_num [u]
  have hp_dist : dist (0 : P) p₀ = 1 := central_dist_one p u
  have hp_norm : ‖p₀‖ = 1 := by simpa [dist_zero_left] using hp_dist
  have hq_dist : 1 < dist (0 : P) q := by
    rw [dist_zero_left]
    have horth : ⟪p₀, normalVec (Real.pi / 2 - 2 * p.X * u)⟫ = 0 := by
      rw [dot2]
      simp [p₀, centralArcPt, unitVec, normalVec, vec2]
      ring
    have hsq : ‖q‖ ^ 2 = 2 := by
      dsimp [q]
      rw [norm_add_sq_real, hp_norm, norm_normalVec, horth]
      norm_num
    nlinarith [norm_nonneg q]
  have hi0 : ⟪q - p₀, p₀ - 0⟫ = 0 := by
    rw [sub_zero]
    dsimp [q]
    rw [add_sub_cancel_left, dot2]
    simp [p₀, centralArcPt, unitVec, normalVec, vec2]
    ring
  have hsupp : Support p.built.K p₀ q 0 p₀ := by
    have hWc := (central_ground_subset_Core p).trans (Core_subset_builtK p)
    have hWz := Core_subset_builtK p (centralZ_mem_Core p)
    refine (support_of_inner_eq_zero_iff zero_lt_one (central_normalAt p hWc hu)
      hp_dist hWz centralZ_dist_one (centralZ_ne_pt p hu) hq_dist hi0).mpr ?_
    refine ⟨rfl, by simp [p₀], ?_⟩
    -- 只需证 ∀ z ∈ p.built.K, ⟪p₀, z⟫ ≤ 1
    have hX := p.pars.hX_bounds
    have hnb := (layout p).numbers
    have hθ_pos : 0 < 2 * p.X * u := by
      have : 0 < u := hu.1
      have : 0 < p.X := p.pars.hX_pos
      positivity
    have hθ_le : 2 * p.X * u ≤ 0.015 := by dsimp [u]; linarith [hX.2]
    have hp0_pos : 0 < p₀ 0 := by
      change 0 < Real.cos (Real.pi / 2 - 2 * p.X * u)
      rw [Real.cos_pi_div_two_sub]
      exact Real.sin_pos_of_pos_of_lt_pi hθ_pos (lt_of_le_of_lt hθ_le (by linarith [Real.pi_gt_three]))
    have hp0_le : p₀ 0 ≤ 0.015 := by
      change Real.cos (Real.pi / 2 - 2 * p.X * u) ≤ 0.015
      rw [Real.cos_pi_div_two_sub]
      exact (Real.sin_le hθ_pos.le).trans hθ_le
    have hp1_pos : 0 < p₀ 1 := by
      change 0 < Real.sin (Real.pi / 2 - 2 * p.X * u)
      rw [Real.sin_pi_div_two_sub]
      exact Real.cos_pos_of_mem_Ioo
        ⟨lt_trans (by linarith [Real.pi_pos] : -(Real.pi / 2) < 0) hθ_pos,
         lt_of_le_of_lt hθ_le (by linarith [Real.pi_gt_three])⟩
    have hp1_le : p₀ 1 ≤ 1 := by
      change Real.sin (Real.pi / 2 - 2 * p.X * u) ≤ 1
      exact Real.sin_le_one _
    -- E 坐标上界
    have hE0_le : p.E 0 ≤ 1.062 := by
      have := hnb.ex; norm_num [DT.Lean20D.QBox.mem, DT.Lean20D.E0Box] at this; linarith
    have hE1_le : p.E 1 ≤ -0.105 := by
      have := hnb.ey; norm_num [DT.Lean20D.QBox.mem, DT.Lean20D.E1Box] at this; linarith
    -- 辅助：由 ‖z - a‖ ≤ r 与 ⟪p₀, a⟫ ≤ c 推 ⟪p₀, z⟫ ≤ c + r
    have hball : ∀ a z : P, ∀ r : ℝ, dist a z ≤ r → ⟪p₀, z⟫ ≤ ⟪p₀, a⟫ + r := by
      intro a z r hdz
      have hcs : ⟪p₀, z - a⟫ ≤ ‖p₀‖ * ‖z - a‖ := real_inner_le_norm p₀ (z - a)
      rw [hp_norm, one_mul, ← dist_eq_norm, dist_comm] at hcs
      rw [inner_sub_right] at hcs
      linarith
    have hT0_le : p.T 0 ≤ 1.047 := by
      have := hnb.tx; norm_num [DT.Lean20D.QBox.mem, DT.Lean20D.T0Box] at this; linarith
    have hT1_le : p.T 1 ≤ -0.075 := by
      have := hnb.ty; norm_num [DT.Lean20D.QBox.mem, DT.Lean20D.T1Box] at this; linarith
    have hO0_le : p.O 0 ≤ 0.510 := by
      have := hnb.ox; norm_num [DT.Lean20D.QBox.mem, DT.Lean20D.OStar0Box] at this; linarith
    have hO1_le : p.O 1 ≤ -0.321 := by
      have := hnb.oy; norm_num [DT.Lean20D.QBox.mem, DT.Lean20D.OStar1Box] at this; linarith
    have hR_le : p.R ≤ 0.592 := by
      have := hnb.rr; norm_num [DT.Lean20D.QBox.mem, DT.Lean20D.rStarBox] at this; linarith
    have hC0_le : centralC p.X 0 ≤ 1 := by
      have := Real.cos_le_one (Real.pi / 2 - 2 * p.X)
      simpa [centralC, unitVec_zero] using this
    have hC1_le : centralC p.X 1 ≤ 0.11 := by
      simp only [centralC, unitVec_one, Real.sin_pi_div_two_sub]
      have h1 : Real.cos (2 * p.X) ≤ Real.cos 1.47 :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [hX.2, Real.pi_gt_three])
          (by linarith [hX.1])
      have h2 : Real.cos 1.47 ≤ 0.11 := by
        have hpi := Real.pi_lt_d4
        rw [show (1.47 : ℝ) = Real.pi / 2 - (Real.pi / 2 - 1.47) by ring, Real.cos_pi_div_two_sub]
        have hpos : 0 ≤ Real.pi / 2 - 1.47 := by linarith [Real.pi_gt_three]
        exact (Real.sin_le hpos).trans (by linarith)
      linarith
    have hdot_C : ⟪p₀, centralC p.X⟫ ≤ 0.13 := by
      rw [dot2]
      have hC0_nn : 0 ≤ centralC p.X 0 := by
        simpa [centralC, unitVec_zero, Real.cos_pi_div_two_sub] using
          (Real.sin_pos_of_pos_of_lt_pi (by linarith [p.pars.hX_pos]) p.pars.hX_width).le
      have hC1_nn : 0 ≤ centralC p.X 1 := by
        simpa [centralC, unitVec_one, Real.sin_pi_div_two_sub] using
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [hX.2, Real.pi_gt_three, p.pars.hX_pos],
            by linarith [hX.2, Real.pi_gt_three]⟩).le
      nlinarith
    have hp1_ge : 0.99 ≤ p₀ 1 := by
      change (0.99 : ℝ) ≤ Real.sin (Real.pi / 2 - 2 * p.X * u)
      rw [Real.sin_pi_div_two_sub]
      have hhalf : 0 ≤ p.X * u := by linarith
      have hhalf_le : p.X * u ≤ 0.0075 := by linarith [hθ_le]
      have hs : Real.sin (p.X * u) ≤ p.X * u := Real.sin_le hhalf
      have hs_nn : 0 ≤ Real.sin (p.X * u) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hhalf (le_trans hhalf_le (by linarith [Real.pi_gt_three]))
      have hc2 : Real.cos (2 * p.X * u) = 1 - 2 * Real.sin (p.X * u) ^ 2 := by
        rw [show 2 * p.X * u = 2 * (p.X * u) by ring, Real.cos_two_mul']
        linarith [Real.sin_sq_add_cos_sq (p.X * u)]
      rw [hc2]
      have hsq : Real.sin (p.X * u) ^ 2 ≤ (0.0075 : ℝ) ^ 2 :=
        pow_le_pow_left₀ hs_nn (hs.trans hhalf_le) 2
      linarith only [hsq]
    have hdot_T : ⟪p₀, p.T⟫ ≤ 0 := by
      rw [dot2]
      have hT0_nn : 0 ≤ p.T 0 := by
        have := hnb.tx; norm_num [DT.Lean20D.QBox.mem, DT.Lean20D.T0Box] at this; linarith
      nlinarith
    have hdot_E : ⟪p₀, p.E⟫ ≤ 0 := by
      rw [dot2]
      have hE0_nn : 0 ≤ p.E 0 := by linarith [hnb.east]
      nlinarith
    have hbot_dist : dist p.O p.bot = p.R := by
      have hmem : p.bot ∈ p.arc := by
        rw [← p.low_eq]
        exact Or.inr ⟨p.low, ⟨le_rfl, p.corners.1.le⟩, rfl⟩
      exact p.face_member hmem
    have hbot0_le : p.bot 0 ≤ 1.11 := by
      have h : |p.bot 0 - p.O 0| ≤ p.R := by
        have := PiLp.norm_apply_le (p.bot - p.O) 0
        rw [← dist_eq_norm, dist_comm, hbot_dist] at this
        simpa [Real.norm_eq_abs] using this
      linarith [(abs_le.mp h).2]
    have hdot_bot : ⟪p₀, p.bot⟫ ≤ 0.02 := by
      have hb1_neg : p.bot 1 < 0 := rail_bot_y_neg p p.G ⟨p.pars.hXG, le_rfl⟩
      rw [dot2]; nlinarith
    -- 辅助：射线任意点到基点距离 ≤ w
    have hray_le : ∀ (qs : Site) (θ w : ℝ) (σ : ℕ → ℝ) (y : P),
        0 ≤ w → y ∈ ground (ray qs θ w σ) → dist qs.1 y ≤ w := by
      intro qs θ w σ y hw hy
      rw [ground_ray] at hy
      rcases hy with rfl | ⟨l, rfl⟩
      · simp [hw]
      · rw [dist_comm, dist_eq_norm, guardRayPt, add_sub_cancel_left, norm_smul,
          norm_unitVec, mul_one, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw (by positivity))]
        have h1 : (1 : ℝ) ≤ (1.18 : ℝ) ^ l := one_le_pow₀ (by norm_num)
        have h2 : ((1.18 : ℝ) ^ l)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
        nlinarith
    -- 先证明右臂上 0 ≤ z 0 且 ⟪p₀, z⟫ ≤ 1
    have hright : ∀ z ∈ rightArm p.Core p.T0 p.E p.k,
        0 ≤ z 0 ∧ ⟪p₀, z⟫ ≤ 1 := by
      intro z hz
      rcases hz with (hcore | hpool) | hE
      · -- z ∈ p.Core
        have hx_nn : 0 ≤ z 0 := ((layout p).headBand z hcore).2.1
        refine ⟨hx_nn, ?_⟩
        unfold Plan.Core Plan.head Plan.primary Plan.outer at hcore
        simp only [ground_union] at hcore
        rcases hcore with (((hcent | hup) | hlo) | ((((hrz | hrc) | hrb) | hrt) | hru))
        · -- central
          obtain ⟨⟨z0, z1⟩, ⟨s, _, heq⟩, rfl⟩ := hcent
          have hnorm : ‖centralArcPt p.X s‖ = 1 := norm_unitVec _
          have hcs := real_inner_le_norm p₀ (centralArcPt p.X s)
          rw [hp_norm, hnorm, mul_one] at hcs
          have hz_eq : z0 = centralArcPt p.X s := congrArg Prod.fst heq.symm
          exact hz_eq.symm ▸ hcs
        · -- upper
          obtain ⟨_, ⟨g, hg, rfl⟩, rfl⟩ := hup
          have hx_le : p.s.rail 1 g 0 ≤ p.T 0 :=
            (ideal_rail_top_x_strictMono p.ideal).1.monotoneOn hg ⟨p.pars.hXG, le_rfl⟩ hg.2
          have hy_le : p.s.rail 1 g 1 ≤ centralC p.X 1 :=
            ((ideal_rail_top_y_strictAnti p.ideal).2 g hg).1
          rw [dot2]
          nlinarith only [hp0_pos, hp0_le, hp1_pos, hp1_le, hx_le, hy_le, hT0_le, hC1_le]
        · -- lower
          obtain ⟨_, ⟨g, hg, rfl⟩, rfl⟩ := hlo
          have hx_le : p.s.rail (-1) g 0 ≤ p.bot 0 :=
            (ideal_rail_bot_x_strictMono p.ideal).1.monotoneOn hg ⟨p.pars.hXG, le_rfl⟩ hg.2
          have hy_neg : p.s.rail (-1) g 1 < 0 := rail_bot_y_neg p g hg
          rw [dot2]
          nlinarith only [hp0_pos, hp0_le, hp1_pos, hx_le, hbot0_le, hy_neg]
        · -- rz
          unfold Plan.rz at hrz
          rw [ground_ray] at hrz
          rcases hrz with rfl | ⟨l, rfl⟩
          · rw [dot2]; simp [centralZ]; linarith only [hp1_pos]
          · rw [dot2]
            have hz0 : (guardRayPt centralZ (-(Real.pi / 2)) 0.18 1.18 l) 0 = 0 := by
              simp [guardRayPt, centralZ, vec2, unitVec_zero, Real.cos_neg, Real.cos_pi_div_two]
            have hz1 : (guardRayPt centralZ (-(Real.pi / 2)) 0.18 1.18 l) 1 =
                -1 - 0.18 * ((1.18 : ℝ) ^ l)⁻¹ := by
              simp [guardRayPt, centralZ, vec2, unitVec_one, Real.sin_neg, Real.sin_pi_div_two]
              ring
            rw [show (centralZ, (0 : ℝ)).1 = centralZ from rfl, hz0, hz1]
            have ht : 0 ≤ 0.18 * ((1.18 : ℝ) ^ l)⁻¹ := by positivity
            nlinarith only [hp1_pos, ht]
        · -- rc
          have hd := hray_le (centralC p.X, 2 * p.X) 0.21 0.04 coeffC z (by norm_num) hrc
          linarith [hball (centralC p.X) z 0.04 hd]
        · -- rb
          have hd := hray_le p.botSite (-0.938) 0.04 coeffB z (by norm_num) hrb
          linarith [hball p.bot z 0.04 hd]
        · -- rt
          have hd := hray_le p.topSite 0.688 0.18 coeffT z (by norm_num) hrt
          linarith [hball p.T z 0.18 hd]
        · -- ru
          have hkpos : 0 < p.k := by linarith [p.width.1]
          have hmpos : 0 < p.m := by linarith [hnb.ml]
          have hw_nn : 0 ≤ 0.02 * p.m / p.k := by positivity
          have hd := hray_le (p.rep 1 p.botSite) 0.938 (0.02 * p.m / p.k) coeffU z hw_nn hru
          have hw_le : 0.02 * p.m / p.k ≤ 0.001 := by
            rw [div_le_iff₀ hkpos]; linarith [hnb.mh, p.width.1]
          have hEbot : dist p.E (p.pt 1 p.bot) ≤ 0.04 := by
            rw [show p.pt 1 p.bot = simIter p.E p.k 1 p.bot from rfl,
              simIter_dist_fix hkpos.le 1 p.bot, pow_one]
            have hb_mem : p.bot ∈ p.T0 :=
              p.arcT0 (p.low_eq ▸ Or.inr ⟨p.low, ⟨le_rfl, p.corners.1.le⟩, rfl⟩)
            have hbd := ((layout p).unitBand p.bot hb_mem).2.1
            have h1 : p.k * dist p.E p.bot ≤ p.k * (987 * p.m) :=
              mul_le_mul_of_nonneg_left hbd hkpos.le
            nlinarith only [h1, hnb.mh, p.width.2, hkpos, hmpos]
          have hEz : dist p.E z ≤ 0.041 := by
            have htri := dist_triangle p.E (p.pt 1 p.bot) z
            have hd' : dist (p.pt 1 p.bot) z ≤ 0.001 := hd.trans hw_le
            linarith only [htri, hEbot, hd']
          have hfin := hball p.E z 0.041 hEz
          linarith only [hfin, hdot_E]
      · -- z ∈ ⋃ j, pt j '' T0
        obtain ⟨j, ⟨w, hw, rfl⟩⟩ := mem_iUnion.mp hpool
        have hband := (layout p).unitBand w hw
        have hkpos : 0 < p.k := by linarith only [p.width.1]
        have hEd : dist p.E (simIter p.E p.k j w) ≤ 0.75 := by
          rw [simIter_dist_fix hkpos.le j w]
          have hkj : p.k ^ j ≤ 1 := pow_le_one₀ hkpos.le (by linarith only [p.width.2])
          have h1 : p.k ^ j * dist p.E w ≤ 1 * dist p.E w :=
            mul_le_mul_of_nonneg_right hkj dist_nonneg
          linarith only [h1, hband.2.1, hnb.mh]
        have hx_nn : 0 ≤ (simIter p.E p.k j w) 0 := by
          have h0 : |(simIter p.E p.k j w) 0 - p.E 0| ≤ dist p.E (simIter p.E p.k j w) := by
            have := PiLp.norm_apply_le (simIter p.E p.k j w - p.E) 0
            rw [← dist_eq_norm, dist_comm] at this
            simpa [Real.norm_eq_abs] using this
          linarith only [(abs_le.mp (h0.trans hEd)).1, hnb.east]
        have hdot_le : ⟪p₀, simIter p.E p.k j w⟫ ≤ 1 := by
          have := hball p.E (simIter p.E p.k j w) 0.75 hEd
          linarith only [this, hdot_E]
        exact ⟨hx_nn, hdot_le⟩
      · -- z = E
        rw [mem_singleton_iff.mp hE]
        exact ⟨by linarith only [hnb.east], by linarith only [hdot_E]⟩
    intro z hz
    rw [sub_zero, inner_sub_right]
    have hnorm_p0 : ⟪p₀, p₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp_norm]; norm_num
    rw [hnorm_p0]
    have hz_le : ⟪p₀, z⟫ ≤ 1 := by
      rcases hz with hr | ⟨w, hw, rfl⟩
      · exact (hright z hr).2
      · obtain ⟨hx_nn, hle⟩ := hright w hw
        have hm : ⟪p₀, mirrorX w⟫ ≤ ⟪p₀, w⟫ := by
          rw [dot2, dot2, mirrorX_apply_zero, mirrorX_apply_one]
          nlinarith only [hp0_pos, hx_nn]
        exact hm.trans hle
    linarith only [hz_le]
  exact ⟨hu, hq_dist, hi0, hsupp⟩

/-! ### 3.3 `turn` 换向圆弧实际调用引理 -/

/-- `turn` 任意内点 `θ ∈ (p.low, p.high)` 在任何包含 `ground p.turn` 的集合 `W` 中满足 `NormalAt`。 -/
theorem turn_normalAt {W : Set P} (hW : ground p.turn ⊆ W)
    {θ : ℝ} (hθ : θ ∈ Ioo p.low p.high) :
    NormalAt W (switchArcPt p.O p.R θ) (switchArcPt p.O p.R θ - p.O) := by
  have harc : (fun t => p.O + p.R • unitVec t) '' Icc p.low p.high ⊆ W := by
    rintro _ ⟨t, ht, rfl⟩
    exact hW ⟨(switchArcPt p.O p.R t, switchArcLabel (p.v p.G) p.R p.G p.B t), ⟨t, ht, rfl⟩, rfl⟩
  exact normalAt_of_circle_arc_interior p.rpos hθ harc

/-- `turn` 内点排除任意严格圆外且 `⟪q - p_θ, p_θ - p.O⟫ < 0` 的点（含 `s = 0`，不要求 `q ∈ W`）。 -/
theorem turn_no_support_neg {W : Set P} (hWa : p.arc ⊆ W)
    {θ : ℝ} (hθ : θ ∈ Ioo p.low p.high) {q v : P} {s : ℝ}
    (hq : p.R < dist p.O q)
    (hneg : ⟪q - switchArcPt p.O p.R θ, switchArcPt p.O p.R θ - p.O⟫ < 0) :
    ¬ Support W (switchArcPt p.O p.R θ) q s v := fun hs =>
  no_support_of_inner_neg hs (turn_normalAt p ((turn_ground_subset_arc p).trans hWa) hθ)
    (switchArc_dist_R p θ) (hWa (T_mem_arc p)) (T_dist_R p) (T_ne_switchArc p hθ) hq hneg

theorem turn_no_support_neg_pool {θ : ℝ} (hθ : θ ∈ Ioo p.low p.high) {q v : P} {s : ℝ}
    (hq : p.R < dist p.O q)
    (hneg : ⟪q - switchArcPt p.O p.R θ, switchArcPt p.O p.R θ - p.O⟫ < 0) :
    ¬ Support p.pool (switchArcPt p.O p.R θ) q s v :=
  turn_no_support_neg p ((arc_subset_T0 p).trans (T0_subset_pool p)) hθ hq hneg

theorem turn_no_support_neg_K {θ : ℝ} (hθ : θ ∈ Ioo p.low p.high) {q v : P} {s : ℝ}
    (hq : p.R < dist p.O q)
    (hneg : ⟪q - switchArcPt p.O p.R θ, switchArcPt p.O p.R θ - p.O⟫ < 0) :
    ¬ Support p.built.K (switchArcPt p.O p.R θ) q s v :=
  turn_no_support_neg p ((arc_subset_T0 p).trans ((T0_subset_pool p).trans (pool_subset_builtK p)))
    hθ hq hneg

theorem turn_agrees_neg {W : Set P} (hWa : p.arc ⊆ W)
    {θ : ℝ} (hθ : θ ∈ Ioo p.low p.high) {y : Site}
    (hq : p.R < dist p.O y.1)
    (hneg : ⟪y.1 - switchArcPt p.O p.R θ, switchArcPt p.O p.R θ - p.O⟫ < 0) :
    Agrees p.built W (switchArcPt p.O p.R θ, switchArcLabel (p.v p.G) p.R p.G p.B θ) y :=
  agrees_of_no_support fun _ _ hs => turn_no_support_neg p hWa hθ hq hneg hs

/-- `turn` 内点完整充要刻画（`W ⊇ p.arc`，含 `s = 0`）。 -/
theorem turn_support_iff {W : Set P} (hWa : p.arc ⊆ W)
    {θ : ℝ} (hθ : θ ∈ Ioo p.low p.high) {q : P} (hq : p.R < dist p.O q) :
    (∃ s v, Support W (switchArcPt p.O p.R θ) q s v) ↔
      0 ≤ ⟪switchArcPt p.O p.R θ - p.O, q - switchArcPt p.O p.R θ⟫ ∧
      ∀ a ∈ W, (dist p.O q ^ 2 - p.R ^ 2) *
          ⟪switchArcPt p.O p.R θ - p.O, a - switchArcPt p.O p.R θ⟫ ≤
        ⟪switchArcPt p.O p.R θ - p.O, q - switchArcPt p.O p.R θ⟫ * (dist p.O a ^ 2 - p.R ^ 2) :=
  support_arc_iff p.rpos (turn_normalAt p ((turn_ground_subset_arc p).trans hWa) hθ)
    (switchArc_dist_R p θ) (hWa (T_mem_arc p)) (T_dist_R p) (T_ne_switchArc p hθ) hq

theorem turn_no_support_nonpos_of_witness {W : Set P} (hWa : p.arc ⊆ W)
    {θ : ℝ} (hθ : θ ∈ Ioo p.low p.high) {q a v : P} {s : ℝ}
    (hq : p.R < dist p.O q) (ha : a ∈ W)
    (haw : 0 < ⟪switchArcPt p.O p.R θ - p.O, a - switchArcPt p.O p.R θ⟫)
    (hnp : ⟪q - switchArcPt p.O p.R θ, switchArcPt p.O p.R θ - p.O⟫ ≤ 0) :
    ¬ Support W (switchArcPt p.O p.R θ) q s v := fun hs =>
  no_support_of_inner_nonpos_of_witness hs (turn_normalAt p ((turn_ground_subset_arc p).trans hWa) hθ)
    p.rpos (switchArc_dist_R p θ) (hWa (T_mem_arc p)) (T_dist_R p) (T_ne_switchArc p hθ) hq ha haw hnp

theorem turn_no_support_of_witness_ratio {W : Set P} (hWa : p.arc ⊆ W)
    {θ : ℝ} (hθ : θ ∈ Ioo p.low p.high) {q a v : P} {s : ℝ}
    (hq : p.R < dist p.O q) (ha : a ∈ W)
    (hlt : ⟪switchArcPt p.O p.R θ - p.O, q - switchArcPt p.O p.R θ⟫ * (dist p.O a ^ 2 - p.R ^ 2) <
      (dist p.O q ^ 2 - p.R ^ 2) * ⟪switchArcPt p.O p.R θ - p.O, a - switchArcPt p.O p.R θ⟫) :
    ¬ Support W (switchArcPt p.O p.R θ) q s v := fun hs =>
  no_support_of_witness_ratio hs (turn_normalAt p ((turn_ground_subset_arc p).trans hWa) hθ)
    (switchArc_dist_R p θ) (hWa (T_mem_arc p)) (T_dist_R p) (T_ne_switchArc p hθ) hq ha hlt

/-! ### 3.4 `rep j '' turn` 复制换向圆弧实际调用引理（任意 `j : ℕ`） -/

/-- 任意复制层 `j : ℕ` 的 `rep j '' turn` 内点满足以 `p.pt j p.O` 为圆心的 `NormalAt`。 -/
theorem rep_turn_normalAt (j : ℕ) {W : Set P} (hW : p.pt j '' ground p.turn ⊆ W)
    {θ : ℝ} (hθ : θ ∈ Ioo p.low p.high) :
    NormalAt W (p.pt j (switchArcPt p.O p.R θ))
      (p.pt j (switchArcPt p.O p.R θ) - p.pt j p.O) :=
  simIter_normalAt (by linarith [p.width.1] : 0 < p.k) j hW (turn_normalAt p subset_rfl hθ)

private lemma rep_turn_circle_facts (j : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo p.low p.high) :
    0 < p.k ^ j * p.R ∧
    dist (p.pt j p.O) (p.pt j (switchArcPt p.O p.R θ)) = p.k ^ j * p.R ∧
    dist (p.pt j p.O) (p.pt j p.T) = p.k ^ j * p.R ∧
    p.pt j p.T ≠ p.pt j (switchArcPt p.O p.R θ) := by
  have hkpos : 0 < p.k := by linarith [p.width.1]
  have hk0 : 0 ≤ p.k := hkpos.le
  refine ⟨mul_pos (pow_pos hkpos j) p.rpos, ?_, ?_, ?_⟩
  · rw [show p.pt j p.O = simIter p.E p.k j p.O from rfl,
      show p.pt j (switchArcPt p.O p.R θ) = simIter p.E p.k j (switchArcPt p.O p.R θ) from rfl,
      simIter_dist hk0 j, switchArc_dist_R p θ]
  · rw [show p.pt j p.O = simIter p.E p.k j p.O from rfl,
      show p.pt j p.T = simIter p.E p.k j p.T from rfl,
      simIter_dist hk0 j, T_dist_R p]
  · intro heq
    have hd : dist (p.pt j p.T) (p.pt j (switchArcPt p.O p.R θ)) = 0 := by rw [heq, dist_self]
    rw [show p.pt j p.T = simIter p.E p.k j p.T from rfl,
      show p.pt j (switchArcPt p.O p.R θ) = simIter p.E p.k j (switchArcPt p.O p.R θ) from rfl,
      simIter_dist hk0 j] at hd
    exact T_ne_switchArc p hθ
      (dist_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left (pow_pos hkpos j).ne'))

/-- `rep j '' turn` 内点排除任意严格圆外且 `⟪q - p_θ, p_θ - p.pt j p.O⟫ < 0` 的点
    （含 `s = 0`，不要求 `q ∈ W`，兼容奇偶复制层）。 -/
theorem rep_turn_no_support_neg (j : ℕ) {W : Set P} (hWa : p.pt j '' p.arc ⊆ W)
    {θ : ℝ} (hθ : θ ∈ Ioo p.low p.high) {q v : P} {s : ℝ}
    (hq : p.k ^ j * p.R < dist (p.pt j p.O) q)
    (hneg : ⟪q - p.pt j (switchArcPt p.O p.R θ),
      p.pt j (switchArcPt p.O p.R θ) - p.pt j p.O⟫ < 0) :
    ¬ Support W (p.pt j (switchArcPt p.O p.R θ)) q s v := by
  obtain ⟨_, hRp, hRT, hTne⟩ := rep_turn_circle_facts p j hθ
  exact fun hs => no_support_of_inner_neg hs
    (rep_turn_normalAt p j ((image_mono (turn_ground_subset_arc p)).trans hWa) hθ)
    hRp (hWa ⟨p.T, T_mem_arc p, rfl⟩) hRT hTne hq hneg

theorem rep_turn_no_support_neg_pool (j : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo p.low p.high)
    {q v : P} {s : ℝ} (hq : p.k ^ j * p.R < dist (p.pt j p.O) q)
    (hneg : ⟪q - p.pt j (switchArcPt p.O p.R θ),
      p.pt j (switchArcPt p.O p.R θ) - p.pt j p.O⟫ < 0) :
    ¬ Support p.pool (p.pt j (switchArcPt p.O p.R θ)) q s v :=
  rep_turn_no_support_neg p j (rep_arc_subset_pool p j) hθ hq hneg

theorem rep_turn_no_support_neg_K (j : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo p.low p.high)
    {q v : P} {s : ℝ} (hq : p.k ^ j * p.R < dist (p.pt j p.O) q)
    (hneg : ⟪q - p.pt j (switchArcPt p.O p.R θ),
      p.pt j (switchArcPt p.O p.R θ) - p.pt j p.O⟫ < 0) :
    ¬ Support p.built.K (p.pt j (switchArcPt p.O p.R θ)) q s v :=
  rep_turn_no_support_neg p j ((rep_arc_subset_pool p j).trans (pool_subset_builtK p)) hθ hq hneg

theorem rep_turn_agrees_neg (j : ℕ) {W : Set P} (hWa : p.pt j '' p.arc ⊆ W)
    {θ : ℝ} (hθ : θ ∈ Ioo p.low p.high) {y : Site}
    (hq : p.k ^ j * p.R < dist (p.pt j p.O) y.1)
    (hneg : ⟪y.1 - p.pt j (switchArcPt p.O p.R θ),
      p.pt j (switchArcPt p.O p.R θ) - p.pt j p.O⟫ < 0) :
    Agrees p.built W (p.rep j (switchArcPt p.O p.R θ, switchArcLabel (p.v p.G) p.R p.G p.B θ)) y :=
  agrees_of_no_support fun _ _ hs => rep_turn_no_support_neg p j hWa hθ hq hneg hs

/-- `rep j '' turn` 内点完整充要刻画（`W ⊇ p.pt j '' p.arc`，含 `s = 0`）。 -/
theorem rep_turn_support_iff (j : ℕ) {W : Set P} (hWa : p.pt j '' p.arc ⊆ W)
    {θ : ℝ} (hθ : θ ∈ Ioo p.low p.high) {q : P}
    (hq : p.k ^ j * p.R < dist (p.pt j p.O) q) :
    let pj := p.pt j (switchArcPt p.O p.R θ)
    let Oj := p.pt j p.O
    let Rj := p.k ^ j * p.R
    (∃ s v, Support W pj q s v) ↔
      0 ≤ ⟪pj - Oj, q - pj⟫ ∧
      ∀ a ∈ W, (dist Oj q ^ 2 - Rj ^ 2) * ⟪pj - Oj, a - pj⟫ ≤
        ⟪pj - Oj, q - pj⟫ * (dist Oj a ^ 2 - Rj ^ 2) := by
  obtain ⟨hRj, hRp, hRT, hTne⟩ := rep_turn_circle_facts p j hθ
  exact support_arc_iff hRj
    (rep_turn_normalAt p j ((image_mono (turn_ground_subset_arc p)).trans hWa) hθ)
    hRp (hWa ⟨p.T, T_mem_arc p, rfl⟩) hRT hTne hq

theorem rep_turn_no_support_nonpos_of_witness (j : ℕ) {W : Set P} (hWa : p.pt j '' p.arc ⊆ W)
    {θ : ℝ} (hθ : θ ∈ Ioo p.low p.high) {q a v : P} {s : ℝ}
    (hq : p.k ^ j * p.R < dist (p.pt j p.O) q) (ha : a ∈ W)
    (haw : 0 < ⟪p.pt j (switchArcPt p.O p.R θ) - p.pt j p.O,
      a - p.pt j (switchArcPt p.O p.R θ)⟫)
    (hnp : ⟪q - p.pt j (switchArcPt p.O p.R θ),
      p.pt j (switchArcPt p.O p.R θ) - p.pt j p.O⟫ ≤ 0) :
    ¬ Support W (p.pt j (switchArcPt p.O p.R θ)) q s v := by
  obtain ⟨hRj, hRp, hRT, hTne⟩ := rep_turn_circle_facts p j hθ
  exact fun hs => no_support_of_inner_nonpos_of_witness hs
    (rep_turn_normalAt p j ((image_mono (turn_ground_subset_arc p)).trans hWa) hθ)
    hRj hRp (hWa ⟨p.T, T_mem_arc p, rfl⟩) hRT hTne hq ha haw hnp

theorem rep_turn_no_support_of_witness_ratio (j : ℕ) {W : Set P} (hWa : p.pt j '' p.arc ⊆ W)
    {θ : ℝ} (hθ : θ ∈ Ioo p.low p.high) {q a v : P} {s : ℝ}
    (hq : p.k ^ j * p.R < dist (p.pt j p.O) q) (ha : a ∈ W)
    (hlt : ⟪p.pt j (switchArcPt p.O p.R θ) - p.pt j p.O, q - p.pt j (switchArcPt p.O p.R θ)⟫ *
        (dist (p.pt j p.O) a ^ 2 - (p.k ^ j * p.R) ^ 2) <
      (dist (p.pt j p.O) q ^ 2 - (p.k ^ j * p.R) ^ 2) *
        ⟪p.pt j (switchArcPt p.O p.R θ) - p.pt j p.O, a - p.pt j (switchArcPt p.O p.R θ)⟫) :
    ¬ Support W (p.pt j (switchArcPt p.O p.R θ)) q s v := by
  obtain ⟨_, hRp, hRT, hTne⟩ := rep_turn_circle_facts p j hθ
  exact fun hs => no_support_of_witness_ratio hs
    (rep_turn_normalAt p j ((image_mono (turn_ground_subset_arc p)).trans hWa) hθ)
    hRp (hWa ⟨p.T, T_mem_arc p, rfl⟩) hRT hTne hq ha hlt

end PlanApplications

#print axioms no_support_of_inner_neg
#print axioms no_support_of_inner_nonpos_of_s_pos
#print axioms support_eq_zero_iff_inner_eq_zero
#print axioms support_of_inner_eq_zero_iff
#print axioms no_support_of_inner_nonpos_of_witness
#print axioms support_arc_nec
#print axioms support_arc_iff
#print axioms no_support_of_witness_ratio
#print axioms support_arc_empty_circle
#print axioms counterexample_inner_eq_zero
#print axioms simIter_normalAt
#print axioms central_no_support_neg_K
#print axioms central_agrees_neg_K
#print axioms central_support_iff
#print axioms central_counterexample_inner_eq_zero
#print axioms turn_no_support_neg_pool
#print axioms turn_no_support_neg_K
#print axioms turn_support_iff
#print axioms rep_turn_no_support_neg_pool
#print axioms rep_turn_no_support_neg_K
#print axioms rep_turn_support_iff

end
end DT.Lean23Q
