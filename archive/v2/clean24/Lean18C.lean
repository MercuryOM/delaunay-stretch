import TurnBase

open Real Filter Topology DT.Ladder DT.Lean17E DT.Penalty

namespace DT.Turn

noncomputable section

/-- 在 `(-π, π)` 内，若点在对应闭半平面上（含 x 轴等号情形），则极角落在 `[-radian a i, radian a i]` 内，
其中 `a = diskHalfAngle o r`。严格不等式情形直接复用 `DT.Lean17E.rigidMove_angle_bounds`。 -/
private lemma angle_bounds_of_nonneg_sign {o : V} {r θ : ℝ} {i : Bool}
    (hr : 0 < r) (hcross : |o.2| < r) (hθ : θ ∈ Set.Ioo (-π) π)
    (hy : if i then 0 ≤ o.2 + r * cos θ else o.2 - r * cos θ ≤ 0) :
    -radian (diskHalfAngle o r) i ≤ θ ∧ θ ≤ radian (diskHalfAngle o r) i := by
  have hca := neg_r_mul_cos_diskHalfAngle hr hcross
  have hαp := diskHalfAngle_pos hr hcross
  have hαl := diskHalfAngle_lt_pi hr hcross
  cases i
  · simp only [Bool.false_eq_true, ite_false] at hy
    rcases hy.lt_or_eq with hlt | heq
    · exact rigidMove_angle_bounds hr hcross hθ (by simpa using hlt)
    · simp only [radian, Bool.false_eq_true, ite_false]
      have hce : cos θ = cos (π - diskHalfAngle o r) := by
        rw [Real.cos_pi_sub]
        have h1 : r * cos θ = -r * cos (diskHalfAngle o r) := by linarith
        exact mul_left_cancel₀ hr.ne' (by linarith)
      have habs : |θ| = π - diskHalfAngle o r :=
        strictAntiOn_cos.injOn
          ⟨abs_nonneg _, (abs_lt.mpr hθ).le⟩
          ⟨by linarith, by linarith⟩
          (by rwa [cos_abs])
      exact ⟨by linarith [(abs_le.mp habs.le).1], by linarith [(abs_le.mp habs.le).2]⟩
  · simp only [ite_true] at hy
    rcases hy.lt_or_eq with hlt | heq
    · exact rigidMove_angle_bounds hr hcross hθ (by simpa using hlt)
    · simp only [radian, ite_true]
      have hce : cos θ = cos (diskHalfAngle o r) :=
        mul_left_cancel₀ hr.ne' (by linarith)
      have habs : |θ| = diskHalfAngle o r :=
        strictAntiOn_cos.injOn
          ⟨abs_nonneg _, (abs_lt.mpr hθ).le⟩
          ⟨hαp.le, hαl.le⟩
          (by rwa [cos_abs])
      exact ⟨by linarith [(abs_le.mp habs.le).1], by linarith [(abs_le.mp habs.le).2]⟩

/-- `point o r i θ` 与 `xyArc o.1 r (diskHalfAngle o r) i θ` 在 `DT.P` 中重合。 -/
private lemma toP_point_eq_xyArc {o : V} {r θ : ℝ} {i : Bool}
    (hr : 0 < r) (hcross : |o.2| < r) :
    toP (point o r i θ) = xyArc o.1 r (diskHalfAngle o r) i θ := by
  have hca := neg_r_mul_cos_diskHalfAngle hr hcross
  apply PiLp.ext
  intro j
  fin_cases j
  · simp [point, xyArc]
  · cases i <;> simp [point, xyArc, radian, Real.cos_pi_sub] <;> linarith

/-- 将原始极角表示 `Raw` 转化为合法的 `DiskData`，保留圆心横坐标、半径及左右极角。 -/
theorem raw_disk {p q : Sites} {o : V} {r : ℝ} {u v : Pair}
    (h : Raw p q o r u v) (hp : Signed p) (hq : Signed q) :
    ∃ d : DiskData p q, d.x = o.1 ∧ d.r = r ∧ d.u = u ∧ d.v = v := by
  let a : ℝ := diskHalfAngle o r
  have hαp : 0 < a := diskHalfAngle_pos h.hr h.cut
  have hαl : a < π := diskHalfAngle_lt_pi h.hr h.cut
  have h_signed_coord : ∀ {s : Sites} {w : Pair},
      Signed s → (∀ i, ofP (s i) = point o r i (w i)) →
      ∀ i : Bool, if i then 0 ≤ o.2 + r * cos (w i) else o.2 - r * cos (w i) ≤ 0 := by
    intro s w hs hpt i
    have h1 := congrArg Prod.snd (hpt i)
    cases i
    · simp only [ofP, point, Bool.false_eq_true, ite_false] at h1 ⊢
      have := hs.2
      linarith
    · simp only [ofP, point, ite_true] at h1 ⊢
      have := hs.1
      linarith
  have hlo : ∀ i, -radian a i ≤ u i := fun i =>
    (angle_bounds_of_nonneg_sign h.hr h.cut (h.left i) (h_signed_coord hp h.src i)).1
  have hhi : ∀ i, v i ≤ radian a i := fun i =>
    (angle_bounds_of_nonneg_sign h.hr h.cut (h.right i) (h_signed_coord hq h.dst i)).2
  have hstart : ∀ i, p i = xyArc o.1 r a i (u i) := fun i => by
    rw [← toP_ofP (p i), h.src i, toP_point_eq_xyArc h.hr h.cut]
  have hstop : ∀ i, q i = xyArc o.1 r a i (v i) := fun i => by
    rw [← toP_ofP (q i), h.dst i, toP_point_eq_xyArc h.hr h.cut]
  exact ⟨{
    x := o.1
    r := r
    a := a
    hr := h.hr.le
    ha := hαp.le
    bound := hαl.le
    u := u
    v := v
    lo := hlo
    order := h.ord
    hi := hhi
    start := hstart
    stop := hstop
  }, rfl, rfl, rfl, rfl⟩

/-- 满足 `Good` 的 `DiskData` 对应合法的原始极角表示 `Raw`。 -/
theorem good_raw {p q : Sites} (d : DiskData p q) (g : Good d) :
    Raw p q (center d) d.r d.u d.v := by
  have hcos_abs : |cos d.a| < 1 := by
    rw [abs_lt]
    constructor
    · have := strictAntiOn_cos ⟨g.2.1.le, g.2.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ g.2.2
      simpa [Real.cos_pi] using this
    · have := strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨g.2.1.le, g.2.2.le⟩ g.2.1
      simpa [Real.cos_zero] using this
  have hcut : |(center d).2| < d.r := by
    simp only [center, abs_mul, abs_neg, abs_of_pos g.1]
    nlinarith [g.1]
  have hrad_pos : ∀ i, 0 < radian d.a i := fun i => by
    cases i <;> simp [radian] <;> linarith [g.2.1, g.2.2]
  have hrad_lt_pi : ∀ i, radian d.a i < π := fun i => by
    cases i <;> simp [radian] <;> linarith [g.2.1, g.2.2]
  have hleft : ∀ i, d.u i ∈ Set.Ioo (-π) π := fun i =>
    ⟨by linarith [d.lo i, hrad_lt_pi i], by linarith [d.order i, d.hi i, hrad_lt_pi i]⟩
  have hright : ∀ i, d.v i ∈ Set.Ioo (-π) π := fun i =>
    ⟨by linarith [d.lo i, d.order i, hrad_lt_pi i], by linarith [d.hi i, hrad_lt_pi i]⟩
  have hpt : ∀ (s : Sites) (w : Pair), (∀ i, s i = xyArc d.x d.r d.a i (w i)) →
      ∀ i, ofP (s i) = point (center d) d.r i (w i) := by
    intro s w hs i
    rw [hs i]
    apply Prod.ext
    · simp [ofP, xyArc, point, center]
    · cases i <;> simp [ofP, xyArc, point, center, radian, Real.cos_pi_sub] <;> ring
  exact {
    hr := g.1
    cut := hcut
    left := hleft
    right := hright
    ord := d.order
    src := hpt p d.u d.start
    dst := hpt q d.v d.stop
  }

#print axioms DT.Turn.raw_disk
#print axioms DT.Turn.good_raw

end

end DT.Turn
