import TurnBase

open Real Filter Topology DT.Ladder DT.Lean17E DT.Penalty

namespace DT.Turn

noncomputable section

/-- 绕中心 `b` 旋转角 `a` 后的端距平方等于 `Pivot.rotSq`。 -/
theorem span_sq (b : V) (a : ℝ) :
    (span b a) ^ 2 = rotSq b.1 b.2 (cos a) (sin a) := by
  unfold span endPt rotAround DT.Lean15K.rot2 rotSq
  rw [DT.Lean17E.dist2_sq]
  ring

/-- 绕中心 `b` 顺时针旋转角 `t` 后的端距平方。 -/
theorem span_sq_neg (b : V) (t : ℝ) :
    (span b (-t)) ^ 2 = rotSq b.1 b.2 (cos t) (-sin t) := by
  rw [span_sq, cos_neg, sin_neg]

/-- 普通盘双向小转角距离之和严格小于 `2`。 -/
theorem turn_pair (b : V) (hx : 0 < b.1) (hx1 : b.1 < 1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), span b t + span b (-t) < 2 := by
  have hmem : Set.Ioo (0 : ℝ) π ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT Real.pi_pos
  have hsmall_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), b.2 ^ 2 * (1 - cos t) < 2 * b.1 * (1 - b.1) :=
    (show Continuous (fun t : ℝ => b.2 ^ 2 * (1 - cos t)) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by
        simp [cos_zero]
        exact mul_pos (by positivity) (sub_pos.mpr hx1)))
  have hpos_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), |b.2 * sin t| < 1 :=
    (show Continuous (fun t : ℝ => |b.2 * sin t|) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simp [sin_zero]))
  filter_upwards [hmem, nhdsWithin_le_nhds hsmall_nhds, nhdsWithin_le_nhds hpos_nhds] with
    t ⟨ht0, htpi⟩ hsmall hpos
  have hsin : 0 < sin t := sin_pos_of_pos_of_lt_pi ht0 htpi
  have hcs : sin t ^ 2 + cos t ^ 2 = 1 := sin_sq_add_cos_sq t
  have hc : cos t < 1 := by nlinarith
  obtain ⟨hl, hr⟩ := abs_lt.mp hpos
  have h1 := rot_lt hcs hc hsmall (by linarith) (span_sq b t)
  have h2 := rot_lt (by rw [neg_sq]; exact hcs) hc hsmall (by linarith) (span_sq_neg b t)
  linarith

/-- 上接触盘顺时针小转角后端距严格小于 `1`。 -/
theorem turn_single (b : V) (hy : 0 < b.2) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), span b (-t) < 1 := by
  let a := b.2 ^ 2 - b.1 * (1 - b.1)
  have hmem : Set.Ioo (0 : ℝ) π ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT Real.pi_pos
  have hhalf_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), a * sin (t / 2) - b.2 * cos (t / 2) < 0 :=
    (show Continuous (fun t : ℝ => a * sin (t / 2) - b.2 * cos (t / 2)) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa [cos_zero, sin_zero] using neg_neg_of_pos hy))
  filter_upwards [hmem, nhdsWithin_le_nhds hhalf_nhds] with t ⟨ht0, htpi⟩ hhalf
  have hhalf' : a * sin (t / 2) < b.2 * cos (t / 2) := by linarith
  have hs2 : 0 < sin (t / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h1mc : 1 - cos t = 2 * sin (t / 2) ^ 2 := by
    have h := cos_two_mul (t / 2)
    have ht : 2 * (t / 2) = t := by ring
    rw [ht] at h
    linarith [sin_sq_add_cos_sq (t / 2)]
  have hsin : sin t = 2 * sin (t / 2) * cos (t / 2) := by
    have h := sin_two_mul (t / 2)
    have ht : 2 * (t / 2) = t := by ring
    rwa [ht] at h
  have hsmall : a * (1 - cos t) < b.2 * sin t := by
    rw [h1mc, hsin]
    nlinarith [mul_lt_mul_of_pos_left hhalf' (show 0 < 2 * sin (t / 2) by positivity)]
  by_contra! hge
  exact contact_impossible (sin_sq_add_cos_sq t) hsmall (span_sq_neg b t)
    (le_refl (0 : ℝ)) (p := 1) (a := 0) (by norm_num) le_rfl le_rfl (by simpa using hge)

#print axioms span_sq
#print axioms turn_pair
#print axioms turn_single

end

end DT.Turn
