import Lean23D
import Lean20E
import BarrierCert

open Real Set DT.Path19 DT.Lean23D DT.Lean20E DT.Lean16J

/-!
# Lean24D：最后一条带（`1.447 * L ≤ b ≤ L + X`）的参数区间划分

设 `L = π / 2`。在 `Touching b α g h y v`、`0 < X < 1`、`cos X = X`、
`(1447 / 1000) * L ≤ b ≤ L + X` 及 `b ≤ L ∨ ¬ inCentralWindow X b α g h y` 下，
严格证明：
1. `b ≤ (147052 / 100000) * L`；
2. `9405 / 10000 ≤ (b - α) / L ≤ 94105 / 100000`；
3. 以下三种情形至少一种成立：
   - (1) `g / L ∈ [-1, -483 / 1000]` 且 `h / L ∈ [-4581 / 10000, 1]`；
   - (2) `g / L ∈ [-458 / 1000, 1]` 且 `h / L ∈ [-1, -4825 / 10000]`；
   - (3) `g / L ∈ [-483 / 1000, -458 / 1000]` 且 `h / L ∈ [-4831 / 10000, -4575 / 10000]`，
         且 `-(49 / 100) ≤ y`、`v ≤ 49 / 100`。

方法：
- 利用 `DT.Lean20E.dottie_X_bounds_tight` 给出 `7390851 / 10000000 < X < 7390852 / 10000000`，
  配合 `Real.pi_gt_d20` / `Real.pi_lt_d20` 直接得到 `b` 上界、`windowD` 上界与 `(b - α) / L` 上界；
- 下界 `9405 / 10000 ≤ (b - α) / L` 通过 `add_sin_strictMonoOn` 归约为
  `sin b + sin (b - δ₀) ≥ δ₀`，再由和差化积 `2 * sin (b - t) * cos t`（`t = δ₀ / 2`）、
  `Real.one_sub_sq_div_two_le_cos` 与 `DT.Lean16J.cosLo6_le_cos` 纯有理数闭合，无需二阶导或高阶数值表；
- 情形 (3) 中的高度界 `-(49 / 100) ≤ y ∧ v ≤ 49 / 100` 直接调用
  `DT.Lean23D.inCentralWindow_iff_reduced` 与 `DT.Lean23D.height_truncation_of_lt_windowP`。

零 `sorry`、零 `admit`、零 `native_decide`、零自定义公理。
-/

namespace DT.Lean24D
noncomputable section

private lemma L_bounds :
    (15707963267948966 / 10000000000000000 : ℝ) < π / 2 ∧
      π / 2 < (15707963267948967 / 10000000000000000 : ℝ) := by
  constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]

private lemma L_pos : 0 < (π / 2 : ℝ) := by
  linarith [Real.pi_gt_three]

/-- 由 `b ≤ L + X` 及 `X` 的紧界得到 `b ≤ (147052 / 100000) * L`。 -/
theorem b_le_upper {X b : ℝ}
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hb_hi : b ≤ π / 2 + X) :
    b ≤ (147052 / 100000 : ℝ) * (π / 2) := by
  have hXhi : X < (7390852 / 10000000 : ℝ) := (dottie_X_bounds_tight hX0 hX1 hdot).2
  have hLlo := L_bounds.1
  linarith

/-- 由 `b ≥ (1447 / 1000) * L` 及 `X` 的紧界自动得到 `windowD X b ≤ 37 / 1000`。 -/
theorem windowD_le_of_ge_1447 {X b : ℝ}
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hb_lo : (1447 / 1000 : ℝ) * (π / 2) ≤ b) :
    windowD X b ≤ 37 / 1000 := by
  have hXhi : X < (7390852 / 10000000 : ℝ) := (dottie_X_bounds_tight hX0 hX1 hdot).2
  have hLlo := L_bounds.1
  unfold windowD
  linarith

/-- 由 `Lean23D.touching_d_mem` 与 `X` 的紧界得到 `(b - α) / L ≤ 94105 / 100000`。 -/
theorem delta_div_L_le {X b α g h y v : ℝ}
    (ht : Touching b α g h y v)
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hb_hi : b ≤ π / 2 + X) :
    (b - α) / (π / 2) ≤ 94105 / 100000 := by
  have hd_le : (b - α) / 2 ≤ X := (touching_d_mem ht hX0 hX1 hdot hb_hi).2
  have hXhi : X < (7390852 / 10000000 : ℝ) := (dottie_X_bounds_tight hX0 hX1 hdot).2
  have hLlo := L_bounds.1
  rw [div_le_iff₀ L_pos]
  linarith

private lemma cos_half_delta0_ge :
    (73934 / 100000 : ℝ) ≤ cos ((9405 / 20000 : ℝ) * (π / 2)) := by
  set t : ℝ := (9405 / 20000 : ℝ) * (π / 2)
  have hL := L_bounds
  have ht_nonneg : 0 ≤ t := by dsimp [t]; linarith
  have ht_le : t ≤ (7387 / 10000 : ℝ) := by dsimp [t]; linarith
  have hcos_mono : cos (7387 / 10000 : ℝ) ≤ cos t :=
    cos_le_cos_of_nonneg_of_le_pi ht_nonneg (by linarith [Real.pi_gt_three]) ht_le
  have hlo6 : cosLo6 (-(7387 / 10000 : ℝ)) ≤ cos (-(7387 / 10000 : ℝ)) :=
    cosLo6_le_cos (by norm_num)
  rw [cos_neg] at hlo6
  have hval : (73934 / 100000 : ℝ) ≤ cosLo6 (-(7387 / 10000 : ℝ)) := by
    unfold cosLo6
    norm_num
  exact hval.trans (hlo6.trans hcos_mono)

/-- 核心下界：在 `(1447 / 1000) * L ≤ b ≤ L + X` 下，
    严格证明 `9405 / 10000 ≤ (b - α) / L`。 -/
theorem delta_div_L_ge {X b α g h y v : ℝ}
    (ht : Touching b α g h y v)
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hb_hi : b ≤ π / 2 + X)
    (hb_lo : (1447 / 1000 : ℝ) * (π / 2) ≤ b) :
    (9405 / 10000 : ℝ) ≤ (b - α) / (π / 2) := by
  have hL := L_bounds
  have hXhi : X < (7390852 / 10000000 : ℝ) := (dottie_X_bounds_tight hX0 hX1 hdot).2
  set δ₀ : ℝ := (9405 / 10000 : ℝ) * (π / 2)
  set t : ℝ := (9405 / 20000 : ℝ) * (π / 2)
  have hδ₀_eq : δ₀ = 2 * t := by dsimp [δ₀, t]; ring
  have hα_le : α ≤ b - δ₀ := by
    by_contra hgt
    push Not at hgt
    have hlo_mem : b - δ₀ ∈ Icc (0 : ℝ) π := ⟨by dsimp [δ₀]; linarith, by dsimp [δ₀]; linarith⟩
    have hα_mem : α ∈ Icc (0 : ℝ) π := ⟨ht.right.1.le, ht.right.2.1.le⟩
    have hstrict := add_sin_strictMonoOn hlo_mem hα_mem hgt
    have hsum_sin : sin b + sin (b - δ₀) = 2 * sin (b - t) * cos t := by
      have hs := Real.sin_add_sin b (b - δ₀)
      have h1 : (b + (b - δ₀)) / 2 = b - t := by rw [hδ₀_eq]; ring
      have h2 : (b - (b - δ₀)) / 2 = t := by rw [hδ₀_eq]; ring
      rw [h1, h2] at hs
      exact hs
    set u : ℝ := b - t - π / 2
    have hu_abs : |u| ≤ (37 / 1000 : ℝ) := by
      rw [abs_le]
      constructor <;> dsimp [u, t] <;> linarith
    have hu_sq : u ^ 2 ≤ (37 / 1000 : ℝ) ^ 2 := by
      have h1 : |u| ^ 2 ≤ (37 / 1000 : ℝ) ^ 2 := by
        exact pow_le_pow_left₀ (abs_nonneg u) hu_abs 2
      rwa [sq_abs] at h1
    have hsin_eq_cos : sin (b - t) = cos u := by
      dsimp [u]
      exact (Real.cos_sub_pi_div_two (b - t)).symm
    have hcos_u_ge : (1 - (37 / 1000 : ℝ) ^ 2 / 2 : ℝ) ≤ cos u := by
      have hq : 1 - u ^ 2 / 2 ≤ cos u := Real.one_sub_sq_div_two_le_cos
      linarith
    have hcos_t_ge : (73934 / 100000 : ℝ) ≤ cos t := cos_half_delta0_ge
    have hprod_ge : δ₀ ≤ 2 * cos u * cos t := by
      have hc1 : (0 : ℝ) ≤ 1 - (37 / 1000 : ℝ) ^ 2 / 2 := by norm_num
      have hc2 : (0 : ℝ) ≤ (73934 / 100000 : ℝ) := by norm_num
      have hmul : (1 - (37 / 1000 : ℝ) ^ 2 / 2) * (73934 / 100000 : ℝ) ≤ cos u * cos t :=
        mul_le_mul hcos_u_ge hcos_t_ge hc2 (hc1.trans hcos_u_ge)
      have hnum : δ₀ ≤ 2 * ((1 - (37 / 1000 : ℝ) ^ 2 / 2) * (73934 / 100000 : ℝ)) := by
        dsimp [δ₀]
        linarith
      linarith
    have hsin_sum_ge : δ₀ ≤ sin b + sin (b - δ₀) := by
      rw [hsum_sin, hsin_eq_cos]
      exact hprod_ge
    linarith [ht.root]
  rw [le_div_iff₀ L_pos]
  dsimp [δ₀] at hα_le
  linarith

/-- `(b - α) / L` 的联合紧界：`[9405 / 10000, 94105 / 100000]`。 -/
theorem delta_div_L_bounds {X b α g h y v : ℝ}
    (ht : Touching b α g h y v)
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hb_hi : b ≤ π / 2 + X)
    (hb_lo : (1447 / 1000 : ℝ) * (π / 2) ≤ b) :
    (9405 / 10000 : ℝ) ≤ (b - α) / (π / 2) ∧
      (b - α) / (π / 2) ≤ 94105 / 100000 :=
  ⟨delta_div_L_ge ht hX0 hX1 hdot hb_hi hb_lo,
   delta_div_L_le ht hX0 hX1 hdot hb_hi⟩

/-- 主定理（第 24 轮 D 组）：最后一条带 `(1447 / 1000) * L ≤ b ≤ L + X` 的三分划分。 -/
theorem last_strip {X b α g h y v : ℝ}
    (ht : Touching b α g h y v)
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hb_hi : b ≤ π / 2 + X)
    (hb_lo : (1447 / 1000 : ℝ) * (π / 2) ≤ b)
    (hcond : b ≤ π / 2 ∨ ¬ inCentralWindow X b α g h y) :
    b ≤ (147052 / 100000 : ℝ) * (π / 2) ∧
      ((g / (π / 2) ∈ Icc (-1 : ℝ) (-(483 / 1000)) ∧
          h / (π / 2) ∈ Icc (-(4581 / 10000) : ℝ) 1) ∨
       (g / (π / 2) ∈ Icc (-(458 / 1000) : ℝ) 1 ∧
          h / (π / 2) ∈ Icc (-1 : ℝ) (-(4825 / 10000))) ∨
       (g / (π / 2) ∈ Icc (-(483 / 1000) : ℝ) (-(458 / 1000)) ∧
          h / (π / 2) ∈ Icc (-(4831 / 10000) : ℝ) (-(4575 / 10000)) ∧
          -(49 / 100 : ℝ) ≤ y ∧ v ≤ 49 / 100)) := by
  have hL : 0 < (π / 2 : ℝ) := L_pos
  have hb_up : b ≤ (147052 / 100000 : ℝ) * (π / 2) := b_le_upper hX0 hX1 hdot hb_hi
  refine ⟨hb_up, ?_⟩
  have ⟨hd_lo, hd_hi⟩ := delta_div_L_bounds ht hX0 hX1 hdot hb_hi hb_lo
  have hg_lo : (-1 : ℝ) < g / (π / 2) := by
    rw [lt_div_iff₀ hL]
    linarith [ht.left.2.2.1]
  have hg_hi : g / (π / 2) < 1 := by
    rw [div_lt_iff₀ hL]
    linarith [ht.left.2.2.2.1]
  have hh_lo : (-1 : ℝ) < h / (π / 2) := by
    rw [lt_div_iff₀ hL]
    linarith [ht.right.2.2.1]
  have hh_hi : h / (π / 2) < 1 := by
    rw [div_lt_iff₀ hL]
    linarith [ht.right.2.2.2.1]
  have hh_eq : h / (π / 2) = -(g / (π / 2)) - (b - α) / (π / 2) := by
    rw [ht.angle]
    ring
  by_cases h1 : g / (π / 2) ≤ -(483 / 1000 : ℝ)
  · left
    exact ⟨⟨hg_lo.le, h1⟩, ⟨by linarith, hh_hi.le⟩⟩
  · push Not at h1
    by_cases h2 : -(458 / 1000 : ℝ) ≤ g / (π / 2)
    · right; left
      exact ⟨⟨h2, hg_hi.le⟩, ⟨hh_lo.le, by linarith⟩⟩
    · push Not at h2
      right; right
      have hnot_win : ¬ inCentralWindow X b α g h y := by
        rcases hcond with hac | hnot
        · linarith
        · exact hnot
      set d : ℝ := (b - α) / 2
      set r : ℝ := sin α / sin b
      set C : ℝ := cos g
      set H : ℝ := cos h
      have hr_mul : r * sin b = sin α := div_mul_cancel₀ (sin α) ht.sin_left_pos.ne'
      have hnot_red : ¬ inCentralWindowReduced X b d r g y C H := by
        rwa [← inCentralWindow_iff_reduced ht hX0 hX1 hdot hb_hi rfl hr_mul rfl rfl]
      have hD : π / 2 + X - b ≤ 37 / 1000 := windowD_le_of_ge_1447 hX0 hX1 hdot hb_lo
      have hR : 80 * |g + d| ≤ π - 2 * d := by
        have hsum_lo : -(π - 2 * d) ≤ 80 * (g + d) := by
          have hg_raw : -(483 / 1000 : ℝ) * (π / 2) ≤ g := (le_div_iff₀ hL).mp h1.le
          have hd_raw : (9405 / 10000 : ℝ) * (π / 2) ≤ b - α := (le_div_iff₀ hL).mp hd_lo
          dsimp [d]
          linarith
        have hsum_hi : 80 * (g + d) ≤ π - 2 * d := by
          have hg_raw : g ≤ -(458 / 1000 : ℝ) * (π / 2) := (div_le_iff₀ hL).mp h2.le
          have hd_raw : b - α ≤ (94105 / 100000 : ℝ) * (π / 2) := (div_le_iff₀ hL).mp hd_hi
          dsimp [d]
          linarith
        have hgd : |g + d| ≤ (π - 2 * d) / 80 :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        linarith
      have hnotP : ¬ ((149 / 100 : ℝ) * min C (r * H) ≤ C * (1 - y)) := fun hp =>
        hnot_red ⟨hD, hR, hp⟩
      obtain ⟨hy, hv⟩ := height_truncation_of_lt_windowP ht hr_mul rfl rfl hnotP
      exact ⟨⟨h1.le, h2.le⟩, ⟨by linarith, by linarith⟩, hy.le, hv.le⟩

/-! ## 公理审计 -/

#print axioms b_le_upper
#print axioms windowD_le_of_ge_1447
#print axioms delta_div_L_le
#print axioms delta_div_L_ge
#print axioms delta_div_L_bounds
#print axioms last_strip

end
end DT.Lean24D
