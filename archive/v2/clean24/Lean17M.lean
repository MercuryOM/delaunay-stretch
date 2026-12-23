import Restore
import Coincident

open Real

namespace DT.Lean17M
noncomputable section

open DT.Ladder

/-! # Lean17M：单盘粗界（结构稿 §2）

对任意单盘 `d : DiskData p q`：
- 当圆心在轴上或轴上方（`0 ≤ d.ctr 1`）时，下轨（`i = false`）整弧长与实际轨道弧长均满足
  `≤ (π / 2) * (d.rightX - d.leftX)`；
- 当圆心在轴上或轴下方（`d.ctr 1 ≤ 0`）时，上轨（`i = true`）整弧长与实际轨道弧长均满足
  `≤ (π / 2) * (d.rightX - d.leftX)`；
- 当圆心在轴上（`d.ctr 1 = 0`）时，上下两轨同时满足上述不等式，且两侧整弧长均精确取等；
- 当半径退化为 `d.r = 0` 时，两侧整弧、轨道弧长与轴截长度均为 `0`，不等式与等式均平凡成立。

本模块仅涉及单盘几何，不包含换轨门弦（见 N 组）或多盘总和界（见 O 组）。
-/

/-- 基础不等式：对 `r ≥ 0` 与 `t ∈ [0, π / 2]`，圆弧长 `2rt` 不超过 `π / 2` 倍弦长 `2r sin t`。 -/
theorem arc_le_pi_div_two_mul_chord {r t : ℝ} (hr : 0 ≤ r) (ht0 : 0 ≤ t) (ht1 : t ≤ π / 2) :
    2 * r * t ≤ π / 2 * (2 * r * sin t) := by
  have hj : 2 / π * t ≤ sin t := Real.mul_le_sin ht0 ht1
  have haux : 2 * t ≤ sin t * π := by
    rw [div_mul_eq_mul_div] at hj
    exact (div_le_iff₀ pi_pos).mp hj
  have hmul : r * (2 * t) ≤ r * (sin t * π) := mul_le_mul_of_nonneg_left haux hr
  linarith

section SingleDisk
variable {p q : Sites} (d : DiskData p q)

/-- 轴截长度公式：`rightX - leftX = 2 * r * sin a`。 -/
theorem axis_intercept_length_eq :
    d.rightX - d.leftX = 2 * d.r * sin d.a := by
  unfold DiskData.rightX DiskData.leftX
  ring

/-- 轴截长度非负。 -/
theorem axis_intercept_nonneg :
    0 ≤ d.rightX - d.leftX := by
  rw [axis_intercept_length_eq]
  exact mul_nonneg (mul_nonneg (by norm_num) d.hr) (sin_nonneg_of_nonneg_of_le_pi d.ha d.bound)

/-- 轴截两点欧氏距离等于 `rightX - leftX`。 -/
theorem axis_intercept_dist_eq :
    dist (xy d.leftX 0) (xy d.rightX 0) = d.rightX - d.leftX := by
  have hnn : 0 ≤ d.rightX - d.leftX := axis_intercept_nonneg d
  have hsq : dist (xy d.leftX 0) (xy d.rightX 0) ^ 2 = (d.rightX - d.leftX) ^ 2 := by
    rw [dist_eq_norm, norm2]
    simp only [PiLp.sub_apply, xy0, xy1]
    ring
  exact (sq_eq_sq₀ dist_nonneg hnn).mp hsq

/-- 圆心纵坐标公式：`d.ctr 1 = -d.r * cos d.a`。 -/
theorem ctr_y_eq : d.ctr 1 = -d.r * cos d.a := rfl

/-- 在合法角区间内，极角余弦不小于端点余弦。 -/
private theorem cos_radian_le_cos {i : Bool} {t : ℝ}
    (hlo : -radian d.a i ≤ t) (hhi : t ≤ radian d.a i) :
    cos (radian d.a i) ≤ cos t := by
  have hw : radian d.a i ≤ π := d.width i
  have h0 : 0 ≤ radian d.a i := by linarith
  have habs_le : |t| ≤ radian d.a i := abs_le.mpr ⟨hlo, hhi⟩
  have h := strictAntiOn_cos.antitoneOn
    (show |t| ∈ Set.Icc 0 π from ⟨abs_nonneg t, habs_le.trans hw⟩)
    (show radian d.a i ∈ Set.Icc 0 π from ⟨h0, hw⟩)
    habs_le
  rwa [cos_abs] at h

/-- 方位核对：下轨（`i = false`）上任意点的纵坐标 `≤ 0`。 -/
theorem lower_rail_y_nonpos {t : ℝ}
    (hlo : -radian d.a false ≤ t) (hhi : t ≤ radian d.a false) :
    xyArc d.x d.r d.a false t 1 ≤ 0 := by
  simp only [xyArc, xy1, Bool.false_eq_true, ↓reduceIte]
  have hcos : 0 ≤ cos t - cos (radian d.a false) := sub_nonneg.mpr (cos_radian_le_cos d hlo hhi)
  have hnn : 0 ≤ d.r * (cos t - cos (radian d.a false)) := mul_nonneg d.hr hcos
  linarith

/-- 方位核对：上轨（`i = true`）上任意点的纵坐标 `≥ 0`。 -/
theorem upper_rail_y_nonneg {t : ℝ}
    (hlo : -radian d.a true ≤ t) (hhi : t ≤ radian d.a true) :
    0 ≤ xyArc d.x d.r d.a true t 1 := by
  simp only [xyArc, xy1, ↓reduceIte]
  have hcos : 0 ≤ cos t - cos (radian d.a true) := sub_nonneg.mpr (cos_radian_le_cos d hlo hhi)
  have hnn : 0 ≤ d.r * (cos t - cos (radian d.a true)) := mul_nonneg d.hr hcos
  linarith

include d in
/-- 下轨入、出门端点均在轴上或轴下方。 -/
theorem lower_endpoints_nonpos : p false 1 ≤ 0 ∧ q false 1 ≤ 0 := by
  refine ⟨?_, ?_⟩
  · rw [d.start false]
    exact lower_rail_y_nonpos d (d.lo false) ((d.order false).trans (d.hi false))
  · rw [d.stop false]
    exact lower_rail_y_nonpos d ((d.lo false).trans (d.order false)) (d.hi false)

include d in
/-- 上轨入、出门端点均在轴上或轴上方。 -/
theorem upper_endpoints_nonneg : 0 ≤ p true 1 ∧ 0 ≤ q true 1 := by
  refine ⟨?_, ?_⟩
  · rw [d.start true]
    exact upper_rail_y_nonneg d (d.lo true) ((d.order true).trans (d.hi true))
  · rw [d.stop true]
    exact upper_rail_y_nonneg d ((d.lo true).trans (d.order true)) (d.hi true)

/-- 轨道弧长非负。 -/
theorem rail_nonneg (i : Bool) : 0 ≤ d.cost.rail i := by
  change 0 ≤ d.r * (d.v i - d.u i)
  exact mul_nonneg d.hr (sub_nonneg.mpr (d.order i))

/-- 实际轨道弧长不超过该侧整弧长 `2 * d.r * radian d.a i`。 -/
theorem rail_le_fullArc (i : Bool) :
    d.cost.rail i ≤ 2 * d.r * radian d.a i := by
  change d.r * (d.v i - d.u i) ≤ 2 * d.r * radian d.a i
  have hspan : d.v i - d.u i ≤ 2 * radian d.a i := by
    linarith [d.lo i, d.hi i]
  have h := mul_le_mul_of_nonneg_left hspan d.hr
  linarith

/-- 由 `d.build` 构造的 `Cell` 上，任一侧三段弧长之和恰等于整弧长。 -/
theorem build_arc_sum_eq_fullArc {l m : Pair} (gl : Gate l (toll p)) (f : Across d.cost l m)
    (i : Bool) :
    (d.build gl f).a i + (d.build gl f).b i + (d.build gl f).c i = 2 * d.r * radian d.a i := by
  change d.r * (d.u i - -radian d.a i) + d.r * (d.v i - d.u i) + d.r * (radian d.a i - d.v i) =
    2 * d.r * radian d.a i
  ring

/-- 正半径且圆心在轴上或轴上方时，下轨半角 `π - a ≤ π / 2`。 -/
theorem lower_halfAngle_le_pi_div_two_of_ctr_nonneg
    (hpos : 0 < d.r) (hy : 0 ≤ d.ctr 1) :
    radian d.a false ≤ π / 2 := by
  rw [ctr_y_eq] at hy
  have hcos : cos d.a ≤ 0 := by nlinarith
  have hge : π / 2 ≤ d.a := by
    by_contra hlt
    push Not at hlt
    have hmem : d.a ∈ Set.Ioo (-(π / 2)) (π / 2) := ⟨by linarith [d.ha, pi_pos], hlt⟩
    linarith [Real.cos_pos_of_mem_Ioo hmem]
  change π - d.a ≤ π / 2
  linarith

/-- 正半径且圆心在轴上或轴下方时，上轨半角 `a ≤ π / 2`。 -/
theorem upper_halfAngle_le_pi_div_two_of_ctr_nonpos
    (hpos : 0 < d.r) (hy : d.ctr 1 ≤ 0) :
    radian d.a true ≤ π / 2 := by
  rw [ctr_y_eq] at hy
  have hcos : 0 ≤ cos d.a := by nlinarith
  change d.a ≤ π / 2
  by_contra hgt
  push Not at hgt
  have hmem : π - d.a ∈ Set.Ioo (-(π / 2)) (π / 2) :=
    ⟨by linarith [d.bound, pi_pos], by linarith⟩
  have hpos_cos : 0 < cos (π - d.a) := Real.cos_pos_of_mem_Ioo hmem
  rw [cos_pi_sub] at hpos_cos
  linarith

/-- 圆心在轴上或轴上方时，下轨整弧长 `≤ (π / 2) * (d.rightX - d.leftX)`（含 `r = 0` 与轴上情形）。 -/
theorem fullArc_lower_le_of_ctr_nonneg (hy : 0 ≤ d.ctr 1) :
    2 * d.r * radian d.a false ≤ π / 2 * (d.rightX - d.leftX) := by
  rw [axis_intercept_length_eq]
  rcases d.hr.eq_or_lt with hz | hpos
  · simp [← hz]
  · have ht0 : 0 ≤ radian d.a false := by
      change 0 ≤ π - d.a
      linarith [d.bound]
    have ht1 : radian d.a false ≤ π / 2 :=
      lower_halfAngle_le_pi_div_two_of_ctr_nonneg d hpos hy
    have hs : sin (radian d.a false) = sin d.a := sin_pi_sub d.a
    rw [← hs]
    exact arc_le_pi_div_two_mul_chord d.hr ht0 ht1

/-- 圆心在轴上或轴下方时，上轨整弧长 `≤ (π / 2) * (d.rightX - d.leftX)`（含 `r = 0` 与轴上情形）。 -/
theorem fullArc_upper_le_of_ctr_nonpos (hy : d.ctr 1 ≤ 0) :
    2 * d.r * radian d.a true ≤ π / 2 * (d.rightX - d.leftX) := by
  rw [axis_intercept_length_eq]
  rcases d.hr.eq_or_lt with hz | hpos
  · simp [← hz]
  · have ht0 : 0 ≤ radian d.a true := d.ha
    have ht1 : radian d.a true ≤ π / 2 :=
      upper_halfAngle_le_pi_div_two_of_ctr_nonpos d hpos hy
    exact arc_le_pi_div_two_mul_chord d.hr ht0 ht1

/-- 主定理（下轨）：圆心在轴上或轴上方时，下轨弧长 `≤ (π / 2) * (d.rightX - d.leftX)`。 -/
theorem lower_rail_le_of_ctr_nonneg (hy : 0 ≤ d.ctr 1) :
    d.cost.rail false ≤ π / 2 * (d.rightX - d.leftX) :=
  (rail_le_fullArc d false).trans (fullArc_lower_le_of_ctr_nonneg d hy)

/-- 主定理（上轨，对称）：圆心在轴上或轴下方时，上轨弧长 `≤ (π / 2) * (d.rightX - d.leftX)`。 -/
theorem upper_rail_le_of_ctr_nonpos (hy : d.ctr 1 ≤ 0) :
    d.cost.rail true ≤ π / 2 * (d.rightX - d.leftX) :=
  (rail_le_fullArc d true).trans (fullArc_upper_le_of_ctr_nonpos d hy)

/-- 严格情形推论：圆心严格在轴上方时，下轨弧长 `≤ (π / 2) * (d.rightX - d.leftX)`。 -/
theorem lower_rail_le_of_ctr_pos (hy : 0 < d.ctr 1) :
    d.cost.rail false ≤ π / 2 * (d.rightX - d.leftX) :=
  lower_rail_le_of_ctr_nonneg d hy.le

/-- 严格情形推论：圆心严格在轴下方时，上轨弧长 `≤ (π / 2) * (d.rightX - d.leftX)`。 -/
theorem upper_rail_le_of_ctr_neg (hy : d.ctr 1 < 0) :
    d.cost.rail true ≤ π / 2 * (d.rightX - d.leftX) :=
  upper_rail_le_of_ctr_nonpos d hy.le

/-- 轴上情形精确取等：圆心在轴上时，上下两侧整弧长均恰等于 `(π / 2) * (d.rightX - d.leftX)`。 -/
theorem on_axis_fullArc_eq (hy : d.ctr 1 = 0) (i : Bool) :
    2 * d.r * radian d.a i = π / 2 * (d.rightX - d.leftX) := by
  rw [axis_intercept_length_eq]
  rcases d.hr.eq_or_lt with hz | hpos
  · simp [← hz]
  · have hlo : π - d.a ≤ π / 2 := lower_halfAngle_le_pi_div_two_of_ctr_nonneg d hpos hy.ge
    have hhi : d.a ≤ π / 2 := upper_halfAngle_le_pi_div_two_of_ctr_nonpos d hpos hy.le
    have ha : d.a = π / 2 := by linarith
    rw [ha, sin_pi_div_two]
    cases i <;> simp [radian] <;> ring

/-- 轴上情形：圆心在轴上时，上下两轨弧长均满足 `≤ (π / 2) * (d.rightX - d.leftX)`。 -/
theorem on_axis_rails_le (hy : d.ctr 1 = 0) (i : Bool) :
    d.cost.rail i ≤ π / 2 * (d.rightX - d.leftX) :=
  (rail_le_fullArc d i).trans (on_axis_fullArc_eq d hy i).le

/-- 合并陈述：单盘对侧整弧与实际轨道弧长的粗界（含轴上与 `r = 0`）。 -/
theorem opposite_rail_fullArc_bound :
    (0 ≤ d.ctr 1 → 2 * d.r * radian d.a false ≤ π / 2 * (d.rightX - d.leftX)) ∧
    (d.ctr 1 ≤ 0 → 2 * d.r * radian d.a true ≤ π / 2 * (d.rightX - d.leftX)) :=
  ⟨fullArc_lower_le_of_ctr_nonneg d, fullArc_upper_le_of_ctr_nonpos d⟩

theorem opposite_rail_bound :
    (0 ≤ d.ctr 1 → d.cost.rail false ≤ π / 2 * (d.rightX - d.leftX)) ∧
    (d.ctr 1 ≤ 0 → d.cost.rail true ≤ π / 2 * (d.rightX - d.leftX)) :=
  ⟨lower_rail_le_of_ctr_nonneg d, upper_rail_le_of_ctr_nonpos d⟩

/-- 用轴截两点欧氏距离表述的对侧轨弧长粗界。 -/
theorem opposite_rail_dist_bound :
    (0 ≤ d.ctr 1 → d.cost.rail false ≤ π / 2 * dist (xy d.leftX 0) (xy d.rightX 0)) ∧
    (d.ctr 1 ≤ 0 → d.cost.rail true ≤ π / 2 * dist (xy d.leftX 0) (xy d.rightX 0)) := by
  rw [axis_intercept_dist_eq]
  exact opposite_rail_bound d

/-- 若轴截区间 `[leftX, rightX]` 落在 `[L, R]` 内，则对侧整弧与轨道弧长均 `≤ (π / 2) * (R - L)`。 -/
theorem opposite_rail_fullArc_le_of_interval {L R : ℝ}
    (hL : L ≤ d.leftX) (hR : d.rightX ≤ R) :
    (0 ≤ d.ctr 1 → 2 * d.r * radian d.a false ≤ π / 2 * (R - L)) ∧
    (d.ctr 1 ≤ 0 → 2 * d.r * radian d.a true ≤ π / 2 * (R - L)) := by
  have hlen : d.rightX - d.leftX ≤ R - L := by linarith
  have hmul : π / 2 * (d.rightX - d.leftX) ≤ π / 2 * (R - L) :=
    mul_le_mul_of_nonneg_left hlen (by linarith [pi_pos])
  exact ⟨fun hy => (fullArc_lower_le_of_ctr_nonneg d hy).trans hmul,
         fun hy => (fullArc_upper_le_of_ctr_nonpos d hy).trans hmul⟩

theorem opposite_rail_le_of_interval {L R : ℝ}
    (hL : L ≤ d.leftX) (hR : d.rightX ≤ R) :
    (0 ≤ d.ctr 1 → d.cost.rail false ≤ π / 2 * (R - L)) ∧
    (d.ctr 1 ≤ 0 → d.cost.rail true ≤ π / 2 * (R - L)) := by
  have h := opposite_rail_fullArc_le_of_interval d hL hR
  exact ⟨fun hy => (rail_le_fullArc d false).trans (h.1 hy),
         fun hy => (rail_le_fullArc d true).trans (h.2 hy)⟩

/-- 对任意单盘，总能按圆心所在半平面选出对侧轨（轴上任取），其整弧与轨道弧长均 `≤ (π / 2) * (rightX - leftX)`。 -/
theorem opposite_rail_exists :
    ∃ i : Bool,
      (0 < d.ctr 1 → i = false) ∧
      (d.ctr 1 < 0 → i = true) ∧
      2 * d.r * radian d.a i ≤ π / 2 * (d.rightX - d.leftX) ∧
      d.cost.rail i ≤ π / 2 * (d.rightX - d.leftX) := by
  rcases le_total 0 (d.ctr 1) with hy | hy
  · refine ⟨false, fun _ => rfl, fun hlt => (not_lt_of_ge hy hlt).elim,
      fullArc_lower_le_of_ctr_nonneg d hy, lower_rail_le_of_ctr_nonneg d hy⟩
  · refine ⟨true, fun hgt => (not_lt_of_ge hy hgt).elim, fun _ => rfl,
      fullArc_upper_le_of_ctr_nonpos d hy, upper_rail_le_of_ctr_nonpos d hy⟩

/-- 与 `d.build` 构造的 `Cell` 衔接：对侧三段弧长总和不超过 `(π / 2) * (d.rightX - d.leftX)`。 -/
theorem build_fullArc_opposite_le {l m : Pair} (gl : Gate l (toll p)) (f : Across d.cost l m) :
    (0 ≤ d.ctr 1 →
      (d.build gl f).a false + (d.build gl f).b false + (d.build gl f).c false ≤
        π / 2 * (d.rightX - d.leftX)) ∧
    (d.ctr 1 ≤ 0 →
      (d.build gl f).a true + (d.build gl f).b true + (d.build gl f).c true ≤
        π / 2 * (d.rightX - d.leftX)) := by
  rw [build_arc_sum_eq_fullArc d gl f false, build_arc_sum_eq_fullArc d gl f true]
  exact opposite_rail_fullArc_bound d

/-- 一站式单盘粗界汇总定理。 -/
theorem disk_opposite_rail_coarse_bound :
    (0 ≤ d.ctr 1 →
      2 * d.r * radian d.a false ≤ π / 2 * (d.rightX - d.leftX) ∧
      d.cost.rail false ≤ π / 2 * (d.rightX - d.leftX)) ∧
    (d.ctr 1 ≤ 0 →
      2 * d.r * radian d.a true ≤ π / 2 * (d.rightX - d.leftX) ∧
      d.cost.rail true ≤ π / 2 * (d.rightX - d.leftX)) ∧
    (d.ctr 1 = 0 →
      ∀ i : Bool,
        2 * d.r * radian d.a i = π / 2 * (d.rightX - d.leftX) ∧
        d.cost.rail i ≤ π / 2 * (d.rightX - d.leftX)) :=
  ⟨fun hy => ⟨fullArc_lower_le_of_ctr_nonneg d hy, lower_rail_le_of_ctr_nonneg d hy⟩,
   fun hy => ⟨fullArc_upper_le_of_ctr_nonpos d hy, upper_rail_le_of_ctr_nonpos d hy⟩,
   fun hy i => ⟨on_axis_fullArc_eq d hy i, on_axis_rails_le d hy i⟩⟩

end SingleDisk

#print axioms arc_le_pi_div_two_mul_chord
#print axioms lower_endpoints_nonpos
#print axioms upper_endpoints_nonneg
#print axioms fullArc_lower_le_of_ctr_nonneg
#print axioms fullArc_upper_le_of_ctr_nonpos
#print axioms lower_rail_le_of_ctr_nonneg
#print axioms upper_rail_le_of_ctr_nonpos
#print axioms lower_rail_le_of_ctr_pos
#print axioms upper_rail_le_of_ctr_neg
#print axioms on_axis_fullArc_eq
#print axioms on_axis_rails_le
#print axioms opposite_rail_bound
#print axioms opposite_rail_dist_bound
#print axioms opposite_rail_le_of_interval
#print axioms opposite_rail_exists
#print axioms build_fullArc_opposite_le
#print axioms disk_opposite_rail_coarse_bound

end
end DT.Lean17M
