import TurnBase

open Real Filter Topology DT.Ladder DT.Lean17E DT.Penalty

namespace DT.Turn

noncomputable section

/-!
# Round 18 · G 组：`Lean17E.rGeom` 的弧长单调性、连续性与小量减少

固定 `h > 0`、`k > 0`，考察实际定义 `Lean17E.rGeom h k m` 对应的弧长函数
`L(m) := 2 * m * rGeom h k m` 在开区间 `(0, π)` 上的性质：
1. 代数变形恒等式：`2 * m * rGeom h k m = 2 * √((h - k)² * (m / sin m)² + h * k * (m / cos (m / 2))²)`；
2. 辅助单调性：`m / sin m` 与 `m / cos (m / 2)` 均在 `(0, π)` 上严格递增且为正；
3. 主定理：`fun m => 2 * m * rGeom h k m` 在 `(0, π)` 上严格递增且连续；
4. 小量减少：`m ↦ m - t`（`t > 0` 充分小）时弧长减少量严格为正，并在 `t → 0` 时趋于 `0`
   （更强地，在 `t → 0⁺` 时沿 `𝓝[>] 0` 趋于 `0⁺`）。
-/

/-- 弧长函数 `2 * m * rGeom h k m` -/
def arcLen (h k m : ℝ) : ℝ := 2 * m * rGeom h k m

/-- 在 `(0, π)` 上有 `0 < sin m - m * cos m` -/
lemma sin_sub_mul_cos_pos {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) π) :
    0 < sin m - m * cos m := by
  let f : ℝ → ℝ := fun x => sin x - x * cos x
  have hderiv : ∀ x : ℝ, HasDerivAt f (x * sin x) x := by
    intro x
    have h1 : HasDerivAt sin (cos x) x := hasDerivAt_sin x
    have h2 : HasDerivAt (fun t : ℝ => t * cos t) (1 * cos x + x * (-sin x)) x :=
      (hasDerivAt_id x).mul (hasDerivAt_cos x)
    convert h1.sub h2 using 1
    ring
  have hcont : ContinuousOn f (Set.Icc 0 π) :=
    fun x _ => (hderiv x).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn f (Set.Icc 0 π) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 π) hcont
    intro x hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) π := by
      simpa only [interior_Icc] using hx
    rw [(hderiv x).deriv]
    exact mul_pos hx'.1 (sin_pos_of_pos_of_lt_pi hx'.1 hx'.2)
  have h0 : f 0 = 0 := by simp [f]
  rw [← h0]
  exact hmono ⟨le_rfl, pi_pos.le⟩ ⟨hm.1.le, hm.2.le⟩ hm.1

/-- `m ↦ m / sin m` 在 `(0, π)` 上严格递增 -/
lemma strictMonoOn_id_div_sin :
    StrictMonoOn (fun m : ℝ => m / sin m) (Set.Ioo (0 : ℝ) π) := by
  have hderiv : ∀ m ∈ Set.Ioo (0 : ℝ) π,
      HasDerivAt (fun x : ℝ => x / sin x) ((sin m - m * cos m) / sin m ^ 2) m := by
    intro m hm
    have hsm : sin m ≠ 0 := (sin_pos_of_pos_of_lt_pi hm.1 hm.2).ne'
    have h := (hasDerivAt_id' m).div (hasDerivAt_sin m) hsm
    convert h using 1
    ring
  have hcont : ContinuousOn (fun x : ℝ => x / sin x) (Set.Ioo (0 : ℝ) π) :=
    fun m hm => (hderiv m hm).continuousAt.continuousWithinAt
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 π) hcont
  intro m hm
  have hm' : m ∈ Set.Ioo (0 : ℝ) π := by
    simpa only [interior_Ioo] using hm
  rw [(hderiv m hm').deriv]
  exact div_pos (sin_sub_mul_cos_pos hm') (sq_pos_of_pos (sin_pos_of_pos_of_lt_pi hm'.1 hm'.2))

/-- `m ↦ m / cos (m / 2)` 在 `(0, π)` 上严格递增 -/
lemma strictMonoOn_id_div_cos_half :
    StrictMonoOn (fun m : ℝ => m / cos (m / 2)) (Set.Ioo (0 : ℝ) π) := by
  intro x hx y hy hxy
  have hcx : 0 < cos (x / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], by linarith [hx.2]⟩
  have hcy : 0 < cos (y / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [hy.1, pi_pos], by linarith [hy.2]⟩
  have hcos_lt : cos (y / 2) < cos (x / 2) :=
    Real.strictAntiOn_cos
      ⟨by linarith [hx.1], by linarith [hx.2, pi_pos]⟩
      ⟨by linarith [hy.1], by linarith [hy.2, pi_pos]⟩
      (by linarith)
  rw [div_lt_div_iff₀ hcx hcy]
  nlinarith [hx.1, hy.1]

/-- 纸面分解恒等式：在 `m ∈ (0, π)` 上（对任意实参数 `h, k`，特别地 `h, k > 0`）将 `2 * m * rGeom h k m` 写成平方根形式 -/
lemma two_mul_m_mul_rGeom_eq (h k : ℝ) {m : ℝ}
    (hm : m ∈ Set.Ioo (0 : ℝ) π) :
    2 * m * rGeom h k m =
      2 * Real.sqrt ((h - k) ^ 2 * (m / sin m) ^ 2 + h * k * (m / cos (m / 2)) ^ 2) := by
  have hsm : 0 < sin m := sin_pos_of_pos_of_lt_pi hm.1 hm.2
  have hs2 : 0 < sin (m / 2) := sin_pos_of_pos_of_lt_pi (by linarith [hm.1]) (by linarith [hm.2, pi_pos])
  have hc2 : 0 < cos (m / 2) := cos_pos_of_mem_Ioo ⟨by linarith [hm.1, pi_pos], by linarith [hm.2]⟩
  have hsin_eq : sin m = 2 * sin (m / 2) * cos (m / 2) := by
    have := Real.sin_two_mul (m / 2)
    have h2 : 2 * (m / 2) = m := by ring
    simpa only [h2] using this
  have hcos_eq : cos m = 1 - 2 * sin (m / 2) ^ 2 := by
    have := Real.cos_two_mul (m / 2)
    have hsc := Real.sin_sq_add_cos_sq (m / 2)
    have h2 : 2 * (m / 2) = m := by ring
    rw [h2] at this
    linarith
  have hrad_eq :
      (h - k) ^ 2 * (m / sin m) ^ 2 + h * k * (m / cos (m / 2)) ^ 2 =
        (m / sin m) ^ 2 * (h ^ 2 + k ^ 2 - 2 * h * k * cos m) := by
    rw [hcos_eq, hsin_eq]
    field_simp [hs2.ne', hc2.ne']
    ring
  rw [rGeom_eq_chordHalf_div_sin, chordHalf, hrad_eq,
    Real.sqrt_mul (sq_nonneg (m / sin m)),
    Real.sqrt_sq (div_nonneg hm.1.le hsm.le)]
  ring

/-- 主定理 1：固定 `h, k > 0`，`fun m => 2 * m * rGeom h k m` 在 `(0, π)` 上严格递增 -/
theorem strictMonoOn_arcLen {h k : ℝ} (hh : 0 < h) (hk : 0 < k) :
    StrictMonoOn (fun m => 2 * m * rGeom h k m) (Set.Ioo (0 : ℝ) π) := by
  intro x hx y hy hxy
  dsimp only
  rw [two_mul_m_mul_rGeom_eq h k hx, two_mul_m_mul_rGeom_eq h k hy]
  have hsx_pos : 0 < x / sin x := div_pos hx.1 (sin_pos_of_pos_of_lt_pi hx.1 hx.2)
  have hcx_pos : 0 < cos (x / 2) := cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], by linarith [hx.2]⟩
  have h1x_pos : 0 < x / cos (x / 2) := div_pos hx.1 hcx_pos
  have hs_lt : x / sin x < y / sin y := strictMonoOn_id_div_sin hx hy hxy
  have hc_lt : x / cos (x / 2) < y / cos (y / 2) := strictMonoOn_id_div_cos_half hx hy hxy
  have hterm1 : (h - k) ^ 2 * (x / sin x) ^ 2 ≤ (h - k) ^ 2 * (y / sin y) ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg (h - k))
    nlinarith
  have hterm2 : h * k * (x / cos (x / 2)) ^ 2 < h * k * (y / cos (y / 2)) ^ 2 := by
    apply mul_lt_mul_of_pos_left _ (mul_pos hh hk)
    nlinarith
  have hinner_lt :
      (h - k) ^ 2 * (x / sin x) ^ 2 + h * k * (x / cos (x / 2)) ^ 2 <
        (h - k) ^ 2 * (y / sin y) ^ 2 + h * k * (y / cos (y / 2)) ^ 2 :=
    by linarith
  have hinner_nn : 0 ≤ (h - k) ^ 2 * (x / sin x) ^ 2 + h * k * (x / cos (x / 2)) ^ 2 := by
    positivity
  have hsqrt_lt :
      Real.sqrt ((h - k) ^ 2 * (x / sin x) ^ 2 + h * k * (x / cos (x / 2)) ^ 2) <
        Real.sqrt ((h - k) ^ 2 * (y / sin y) ^ 2 + h * k * (y / cos (y / 2)) ^ 2) :=
    Real.sqrt_lt_sqrt hinner_nn hinner_lt
  linarith

/-- 同理，单倍 `m * rGeom h k m` 也在 `(0, π)` 上严格递增 -/
theorem strictMonoOn_m_mul_rGeom {h k : ℝ} (hh : 0 < h) (hk : 0 < k) :
    StrictMonoOn (fun m => m * rGeom h k m) (Set.Ioo (0 : ℝ) π) := by
  intro x hx y hy hxy
  have h := strictMonoOn_arcLen hh hk hx hy hxy
  linarith

/-- 弧长在 `(0, π)` 上严格为正 -/
lemma arcLen_pos {h k m : ℝ} (hh : 0 < h) (hk : 0 < k) (hm : m ∈ Set.Ioo (0 : ℝ) π) :
    0 < 2 * m * rGeom h k m := by
  have hr : 0 < rGeom h k m := rGeom_pos hh hk hm.1 hm.2
  have hm0 : 0 < m := hm.1
  positivity

/-- 对任意实参数 `h, k`（特别地 `h, k > 0`），`rGeom h k` 在 `(0, π)` 上连续 -/
theorem continuousOn_rGeom (h k : ℝ) :
    ContinuousOn (fun m => rGeom h k m) (Set.Ioo (0 : ℝ) π) := by
  intro m hm
  have hsm : sin m ≠ 0 := (sin_pos_of_pos_of_lt_pi hm.1 hm.2).ne'
  have hnum : ContinuousAt (fun x : ℝ => Real.sqrt (h ^ 2 + k ^ 2 - 2 * h * k * cos x)) m := by
    fun_prop
  have hden : ContinuousAt sin m := Real.continuous_sin.continuousAt
  have hEq : (fun x => rGeom h k x) =
      fun x => Real.sqrt (h ^ 2 + k ^ 2 - 2 * h * k * cos x) / sin x := by
    funext x
    simp [rGeom_eq_chordHalf_div_sin, chordHalf]
  rw [hEq]
  exact (hnum.div hden hsm).continuousWithinAt

/-- 主定理 2：对任意实参数 `h, k`（特别地 `h, k > 0`），`fun m => 2 * m * rGeom h k m` 在 `(0, π)` 上连续 -/
theorem continuousOn_arcLen (h k : ℝ) :
    ContinuousOn (fun m => 2 * m * rGeom h k m) (Set.Ioo (0 : ℝ) π) :=
  (continuousOn_const.mul continuousOn_id).mul (continuousOn_rGeom h k)

/-- 逐点连续性：在任意 `m ∈ (0, π)` 处连续 -/
theorem continuousAt_arcLen {h k m : ℝ}
    (hm : m ∈ Set.Ioo (0 : ℝ) π) :
    ContinuousAt (fun x => 2 * x * rGeom h k x) m :=
  (continuousOn_arcLen h k).continuousAt (isOpen_Ioo.mem_nhds hm)

/-- 小量减少严格为正：只要 `0 < t < m`，`m - t ∈ (0, π)` 且弧长严格减小 -/
theorem arcLen_drop_pos {h k m t : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hm : m ∈ Set.Ioo (0 : ℝ) π) (ht0 : 0 < t) (htm : t < m) :
    0 < 2 * m * rGeom h k m - 2 * (m - t) * rGeom h k (m - t) := by
  have hmt : m - t ∈ Set.Ioo (0 : ℝ) π := ⟨by linarith, by linarith [hm.2]⟩
  have hlt := strictMonoOn_arcLen hh hk hmt hm (by linarith)
  linarith

/-- 小量减少趋于 `0`（双侧邻域 `𝓝 0`） -/
theorem tendsto_arcLen_drop_zero {h k m : ℝ}
    (hm : m ∈ Set.Ioo (0 : ℝ) π) :
    Tendsto (fun t => 2 * m * rGeom h k m - 2 * (m - t) * rGeom h k (m - t))
      (𝓝 0) (𝓝 0) := by
  have hsub : ContinuousAt (fun t : ℝ => m - t) 0 := continuousAt_const.sub continuousAt_id
  have hm0 : m - (0 : ℝ) ∈ Set.Ioo (0 : ℝ) π := by simpa only [sub_zero] using hm
  have hcomp : ContinuousAt (fun t : ℝ => 2 * (m - t) * rGeom h k (m - t)) 0 :=
    (continuousAt_arcLen (h := h) (k := k) hm0).comp (f := fun t : ℝ => m - t) hsub
  have hdrop : ContinuousAt (fun t : ℝ => 2 * m * rGeom h k m - 2 * (m - t) * rGeom h k (m - t)) 0 :=
    continuousAt_const.sub hcomp
  simpa only [sub_zero, sub_self] using hdrop.tendsto

/-- 主定理 3：当 `t → 0⁺` 时，弧长减少量严格为正且沿 `𝓝[>] 0` 趋于 `0⁺` -/
theorem tendsto_arcLen_drop_nhdsGT_zero {h k m : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hm : m ∈ Set.Ioo (0 : ℝ) π) :
    Tendsto (fun t => 2 * m * rGeom h k m - 2 * (m - t) * rGeom h k (m - t))
      (𝓝[>] 0) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨(tendsto_arcLen_drop_zero (h := h) (k := k) hm).mono_left nhdsWithin_le_nhds, ?_⟩
  have hlt_m : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < m :=
    nhdsWithin_le_nhds (Iio_mem_nhds hm.1)
  filter_upwards [self_mem_nhdsWithin, hlt_m] with t ht0 htm
  exact arcLen_drop_pos hh hk hm ht0 htm

/-- 便捷推论：对任意正余量 `ρ > 0`，所有充分小的正转角 `t > 0` 均使弧长减少量落在 `(0, ρ)` 内 -/
theorem eventually_arcLen_drop_mem_Ioo {h k m ρ : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hm : m ∈ Set.Ioo (0 : ℝ) π) (hρ : 0 < ρ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      2 * m * rGeom h k m - 2 * (m - t) * rGeom h k (m - t) ∈ Set.Ioo 0 ρ := by
  have hgt := tendsto_arcLen_drop_nhdsGT_zero hh hk hm
  have hmem : Set.Ioo (0 : ℝ) ρ ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hρ) |> fun h =>
      Filter.inter_mem self_mem_nhdsWithin h
  exact hgt.eventually hmem

/-- 存在性形式：对任意正余量 `ρ > 0` 和任意 `ε > 0`，存在 `0 < t < min m ε` 使减少量落在 `(0, ρ)` 内 -/
theorem exists_arcLen_drop_lt {h k m ρ ε : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hm : m ∈ Set.Ioo (0 : ℝ) π) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ t, 0 < t ∧ t < min m ε ∧
      0 < 2 * m * rGeom h k m - 2 * (m - t) * rGeom h k (m - t) ∧
      2 * m * rGeom h k m - 2 * (m - t) * rGeom h k (m - t) < ρ := by
  have hev := eventually_arcLen_drop_mem_Ioo hh hk hm hρ
  have hmin : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < min m ε :=
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hm.1 hε))
  have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 < t ∧ t < min m ε ∧
      0 < 2 * m * rGeom h k m - 2 * (m - t) * rGeom h k (m - t) ∧
      2 * m * rGeom h k m - 2 * (m - t) * rGeom h k (m - t) < ρ := by
    filter_upwards [self_mem_nhdsWithin, hmin, hev] with t ht0 htm hdrop
    exact ⟨ht0, htm, hdrop.1, hdrop.2⟩
  exact hall.exists

#print axioms two_mul_m_mul_rGeom_eq
#print axioms strictMonoOn_id_div_sin
#print axioms strictMonoOn_id_div_cos_half
#print axioms strictMonoOn_arcLen
#print axioms strictMonoOn_m_mul_rGeom
#print axioms continuousOn_rGeom
#print axioms continuousOn_arcLen
#print axioms continuousAt_arcLen
#print axioms arcLen_drop_pos
#print axioms tendsto_arcLen_drop_zero
#print axioms tendsto_arcLen_drop_nhdsGT_zero
#print axioms eventually_arcLen_drop_mem_Ioo
#print axioms exists_arcLen_drop_lt

end

end DT.Turn
