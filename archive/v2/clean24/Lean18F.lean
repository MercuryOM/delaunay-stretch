import TurnBase

/-!
# Lean18F：上接触盘半角公式、原 `DiskData` 半径还原与转后 `m - t` 三角恒等式

严格依据 `outputs/Lean18/Round18.md` 的 F 组要求，在 `DT.Turn` 命名空间下独立完成：
1. 由真实 `DiskData p q`、`SplitGate p`、`SplitGate q`、`Good d`、`d.cost.rail true = 0`、
   `0 < d.cost.rail false` 直接推出：
   - `0 < h`, `0 < k`（其中 `h = toll p / 2`, `k = toll q / 2`）
   - `0 < m` 与 `m < π - d.a < π`（其中 `m = (d.v false - d.u false) / 2`）
   - `d.r = rGeom h k m`（不假设接触参数化；同时给出 `rGeom_symm` 与 `aGeom` 对应关系）
   - `d.cost.rail false = 2 * meanCostFn h k m`
2. 绕上接触点 `A = ofP (p true)` 顺时针旋转 `t`（`C' = rotAround A (-t) C`）后：
   - 精确向量极角、点积 `4 h k cos (m - t)` 与二维叉积 `4 h k sin (m - t)`
   - 弦长 `dist2 B C' / 2 = chordHalf h k (m - t)`
   - 任意过 `A, B, C'` 的圆半径恒等于 `rGeom h k (m - t)`（当 `0 < m - t < π`）
   - 半角恒等式（与 `PenalizedProof.md` 第 33 行一致）：
     `rGeom h k (m - t) * (m - t) = √(((h - k) * ((m - t) / sin (m - t)))² + h * k * ((m - t) / cos ((m - t) / 2))²)`
   - 对任意转后合法上接触盘 `d' : DiskData p (spin A (-t) q)` 直接导出新半角 `m' = m - t`、
     新半径 `d'.r = rGeom h k (m - t)` 及新下轨弧长 `2 * rGeom h k (m - t) * (m - t)`。

零 `sorry`/`axiom`/`native_decide`/额外假设。
-/

namespace DT.Turn

open Real Filter Topology DT.Ladder DT.Lean15K DT.Lean17E DT.Penalty

noncomputable section

/-! ## 第一部分：基本正性、接触点重合与角界 -/

/-- `SplitGate` 蕴含门长严格为正。 -/
lemma toll_pos_of_splitGate {p : Sites} (hp : SplitGate p) : 0 < toll p := by
  unfold toll
  apply dist_pos.mpr
  intro heq
  have h1 : p true 1 = p false 1 := congrArg (fun x => x 1) heq
  linarith [hp.1, hp.2]

/-- `SplitGate` 蕴含半门长严格为正。 -/
lemma half_toll_pos_of_splitGate {p : Sites} (hp : SplitGate p) : 0 < toll p / 2 :=
  half_pos (toll_pos_of_splitGate hp)

/-- 上轨弧长为 0 且 `Good d` 时，上轨首末角重合。 -/
lemma upper_angle_eq_of_rail_zero {p q : Sites} (d : DiskData p q)
    (g : Good d) (htop : d.cost.rail true = 0) : d.v true = d.u true := by
  have hmul : d.r * (d.v true - d.u true) = 0 := by simpa [DiskData.cost] using htop
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left g.1.ne')

/-- 上轨弧长为 0 且 `Good d` 时，上轨两端点重合。 -/
lemma upper_site_eq_of_rail_zero {p q : Sites} (d : DiskData p q)
    (g : Good d) (htop : d.cost.rail true = 0) : q true = p true := by
  rw [d.stop true, d.start true, upper_angle_eq_of_rail_zero d g htop]

/-- 上接触盘下轨弧长为正时，半角 `m = (d.v false - d.u false) / 2` 严格为正。 -/
lemma upper_contact_halfAngle_pos {p q : Sites} (d : DiskData p q)
    (g : Good d) (hbot : 0 < d.cost.rail false) :
    0 < (d.v false - d.u false) / 2 := by
  have hmul : 0 < d.r * (d.v false - d.u false) := by simpa [DiskData.cost] using hbot
  have hdiff : 0 < d.v false - d.u false := pos_of_mul_pos_right hmul g.1.le
  linarith

/-- 由 `DiskData` 的角界推出下轨半角 `m ≤ π - d.a`。 -/
lemma upper_contact_halfAngle_le_pi_sub {p q : Sites} (d : DiskData p q) :
    (d.v false - d.u false) / 2 ≤ π - d.a := by
  have hlo : -(π - d.a) ≤ d.u false := by simpa [radian] using d.lo false
  have hhi : d.v false ≤ π - d.a := by simpa [radian] using d.hi false
  linarith

/-- `Good d` 且下轨为正时，`0 < m < π`。 -/
theorem upper_contact_halfAngle_mem {p q : Sites} (d : DiskData p q)
    (g : Good d) (hbot : 0 < d.cost.rail false) :
    0 < (d.v false - d.u false) / 2 ∧ (d.v false - d.u false) / 2 < π :=
  ⟨upper_contact_halfAngle_pos d g hbot,
   lt_of_le_of_lt (upper_contact_halfAngle_le_pi_sub d) (by linarith [g.2.1])⟩

/-- 辅助：`cos t > cos b` 且 `|t| ≤ b` 蕴含 `|t| < b`。 -/
private lemma abs_lt_of_cos_lt_cos {t b : ℝ}
    (hle : |t| ≤ b) (hcos : cos b < cos t) : |t| < b := by
  refine lt_of_le_of_ne hle ?_
  intro heq
  have : cos t = cos b := by rw [← cos_abs t, heq]
  linarith

/-- `SplitGate` 下上轨端点的绝对角严格小于 `d.a`。 -/
lemma upper_angle_abs_lt_of_y_pos {x r a t : ℝ} (hr : 0 < r)
    (hlo : -a ≤ t) (hhi : t ≤ a) (hy : 0 < xyArc x r a true t 1) :
    |t| < a := by
  have hcos : cos a < cos t := by
    simp only [xyArc, xy1, radian, ↓reduceIte, one_mul] at hy
    have := pos_of_mul_pos_right hy hr.le
    linarith
  exact abs_lt_of_cos_lt_cos (abs_le.mpr ⟨hlo, hhi⟩) hcos

/-- `SplitGate` 下下轨端点的绝对角严格小于 `π - d.a`。 -/
lemma lower_angle_abs_lt_of_y_neg {x r a t : ℝ} (hr : 0 < r)
    (hlo : -(π - a) ≤ t) (hhi : t ≤ π - a) (hy : xyArc x r a false t 1 < 0) :
    |t| < π - a := by
  have hcos : cos (π - a) < cos t := by
    simp only [xyArc, xy1, radian, Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hy
    have hpos : 0 < r * (cos t - cos (π - a)) := by linarith
    have := pos_of_mul_pos_right hpos hr.le
    linarith
  exact abs_lt_of_cos_lt_cos (abs_le.mpr ⟨hlo, hhi⟩) hcos

lemma start_upper_abs_lt {p q : Sites} (d : DiskData p q) (g : Good d) (hp : SplitGate p) :
    |d.u true| < d.a :=
  upper_angle_abs_lt_of_y_pos g.1
    (by simpa [radian] using d.lo true)
    (by linarith [d.order true, (by simpa [radian] using d.hi true : d.v true ≤ d.a)])
    (by simpa [d.start true] using hp.1)

lemma start_lower_abs_lt {p q : Sites} (d : DiskData p q) (g : Good d) (hp : SplitGate p) :
    |d.u false| < π - d.a :=
  lower_angle_abs_lt_of_y_neg g.1
    (by simpa [radian] using d.lo false)
    (by linarith [d.order false, (by simpa [radian] using d.hi false : d.v false ≤ π - d.a)])
    (by simpa [d.start false] using hp.2)

lemma stop_lower_abs_lt {p q : Sites} (d : DiskData p q) (g : Good d) (hq : SplitGate q) :
    |d.v false| < π - d.a :=
  lower_angle_abs_lt_of_y_neg g.1
    (by linarith [d.order false, (by simpa [radian] using d.lo false : -(π - d.a) ≤ d.u false)])
    (by simpa [radian] using d.hi false)
    (by simpa [d.stop false] using hq.2)

/-! ## 第二部分：从真实 `DiskData` 推导弦长、`rGeom` 与向量极角 -/

/-- 圆上上点与下点之差（以和角与差角表示）。 -/
lemma xyArc_lower_sub_upper (x r a u₁ u₀ : ℝ) :
    (ofP (xyArc x r a false u₀)).1 - (ofP (xyArc x r a true u₁)).1 =
      2 * (r * cos ((u₁ + u₀) / 2)) * sin ((u₀ - u₁) / 2) ∧
    (ofP (xyArc x r a false u₀)).2 - (ofP (xyArc x r a true u₁)).2 =
      -2 * (r * cos ((u₁ + u₀) / 2)) * cos ((u₀ - u₁) / 2) := by
  have hs : sin u₀ - sin u₁ = 2 * cos ((u₁ + u₀) / 2) * sin ((u₀ - u₁) / 2) := by
    have := Real.sin_sub_sin u₀ u₁
    have h1 : (u₀ + u₁) / 2 = (u₁ + u₀) / 2 := by ring
    rw [this, h1]; ring
  have hc : cos u₀ + cos u₁ = 2 * cos ((u₁ + u₀) / 2) * cos ((u₀ - u₁) / 2) := by
    have := Real.cos_add_cos u₀ u₁
    have h1 : (u₀ + u₁) / 2 = (u₁ + u₀) / 2 := by ring
    rw [this, h1]
  constructor
  · simp only [ofP, xyArc, xy0]
    linear_combination r * hs
  · simp only [ofP, xyArc, xy1, radian, cos_pi_sub, ↓reduceIte, Bool.false_eq_true,
      one_mul, neg_one_mul]
    linear_combination -r * hc

/-- 弦长平方恒等式：`dist (upper u₁) (lower u₀) ^ 2 = (2 * r * cos ((u₁ + u₀) / 2)) ^ 2`。 -/
lemma xyArc_chord_sq (x r a u₁ u₀ : ℝ) :
    dist (xyArc x r a true u₁) (xyArc x r a false u₀) ^ 2 =
      (2 * r * cos ((u₁ + u₀) / 2)) ^ 2 := by
  obtain ⟨hdx, hdy⟩ := xyArc_lower_sub_upper x r a u₁ u₀
  rw [← toP_ofP (xyArc x r a true u₁), ← toP_ofP (xyArc x r a false u₀),
      dist_toP, dist2_sq, hdx, hdy]
  linear_combination (2 * r * cos ((u₁ + u₀) / 2)) ^ 2 * Real.sin_sq_add_cos_sq ((u₀ - u₁) / 2)

/-- 当 `|u₁| < a` 且 `|u₀| < π - a` 时，半弦长精确为 `r * cos ((u₁ + u₀) / 2)`。 -/
lemma xyArc_chord_half {x r a u₁ u₀ : ℝ} (hr : 0 < r)
    (hu₁ : |u₁| < a) (hu₀ : |u₀| < π - a) :
    dist (xyArc x r a true u₁) (xyArc x r a false u₀) / 2 = r * cos ((u₁ + u₀) / 2) := by
  have hlt1 : -(π / 2) < (u₁ + u₀) / 2 := by
    have := abs_lt.mp hu₁; have := abs_lt.mp hu₀; linarith
  have hlt2 : (u₁ + u₀) / 2 < π / 2 := by
    have := abs_lt.mp hu₁; have := abs_lt.mp hu₀; linarith
  have hcos_pos : 0 < cos ((u₁ + u₀) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨hlt1, hlt2⟩
  have hsq : dist (xyArc x r a true u₁) (xyArc x r a false u₀) ^ 2 =
      (2 * r * cos ((u₁ + u₀) / 2)) ^ 2 := xyArc_chord_sq x r a u₁ u₀
  have hdist : dist (xyArc x r a true u₁) (xyArc x r a false u₀) =
      2 * r * cos ((u₁ + u₀) / 2) :=
    (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq
  linarith

/-- 核心三角恒等式：
`(r cos β)² + (r cos γ)² - 2 (r cos β) (r cos γ) cos (γ - β) = (r sin (γ - β))²`。 -/
lemma chordHalf_sq_of_cos (r β γ : ℝ) :
    (r * cos β) ^ 2 + (r * cos γ) ^ 2 - 2 * (r * cos β) * (r * cos γ) * cos (γ - β) =
      (r * sin (γ - β)) ^ 2 := by
  rw [Real.cos_sub, Real.sin_sub]
  linear_combination
    r ^ 2 * cos β ^ 2 * (Real.sin_sq_add_cos_sq γ).symm +
    r ^ 2 * cos γ ^ 2 * (Real.sin_sq_add_cos_sq β).symm

/-- `Lean17E.rGeom` 对前两个参数 `(h, k)` 对称。 -/
lemma rGeom_symm (h k u : ℝ) : rGeom h k u = rGeom k h u := by
  unfold rGeom radFn
  congr 2
  ring

/-- 上接触盘的 `chordHalf (toll p / 2) (toll q / 2) m = d.r * sin m`。 -/
lemma upper_contact_chordHalf_eq {p q : Sites} (d : DiskData p q)
    (hp : SplitGate p) (hq : SplitGate q) (g : Good d)
    (htop : d.cost.rail true = 0) (hbot : 0 < d.cost.rail false) :
    chordHalf (toll p / 2) (toll q / 2) ((d.v false - d.u false) / 2) =
      d.r * sin ((d.v false - d.u false) / 2) := by
  have huv := upper_angle_eq_of_rail_zero d g htop
  have hm := upper_contact_halfAngle_mem d g hbot
  have hu₁ := start_upper_abs_lt d g hp
  have hu₀ := start_lower_abs_lt d g hp
  have hv₀ := stop_lower_abs_lt d g hq
  have hh : toll p / 2 = d.r * cos ((d.u true + d.u false) / 2) := by
    unfold toll
    rw [d.start true, d.start false]
    exact xyArc_chord_half g.1 hu₁ hu₀
  have hk : toll q / 2 = d.r * cos ((d.u true + d.v false) / 2) := by
    unfold toll
    rw [d.stop true, d.stop false, huv]
    exact xyArc_chord_half g.1 hu₁ hv₀
  unfold chordHalf
  rw [hh, hk]
  have hdiff : (d.v false - d.u false) / 2 =
      (d.u true + d.v false) / 2 - (d.u true + d.u false) / 2 := by ring
  rw [hdiff, chordHalf_sq_of_cos, ← hdiff]
  exact Real.sqrt_sq (mul_nonneg g.1.le (sin_pos_of_pos_of_lt_pi hm.1 hm.2).le)

/-- **F 组主定理 1**：由真实 `DiskData` 推出 `d.r = rGeom (toll p / 2) (toll q / 2) m`，
不依赖任何接触参数化假设。 -/
theorem upper_contact_r_eq_rGeom {p q : Sites} (d : DiskData p q)
    (hp : SplitGate p) (hq : SplitGate q) (g : Good d)
    (htop : d.cost.rail true = 0) (hbot : 0 < d.cost.rail false) :
    d.r = rGeom (toll p / 2) (toll q / 2) ((d.v false - d.u false) / 2) := by
  have hm := upper_contact_halfAngle_mem d g hbot
  have hsm : 0 < sin ((d.v false - d.u false) / 2) := sin_pos_of_pos_of_lt_pi hm.1 hm.2
  rw [rGeom_eq_chordHalf_div_sin, upper_contact_chordHalf_eq d hp hq g htop hbot]
  field_simp [hsm.ne']

/-- 上接触盘下轨弧长等于 `2 * meanCostFn (toll p / 2) (toll q / 2) m`。 -/
theorem upper_contact_cost_eq_two_mul_meanCostFn {p q : Sites} (d : DiskData p q)
    (hp : SplitGate p) (hq : SplitGate q) (g : Good d)
    (htop : d.cost.rail true = 0) (hbot : 0 < d.cost.rail false) :
    d.cost.rail false =
      2 * meanCostFn (toll p / 2) (toll q / 2) ((d.v false - d.u false) / 2) := by
  rw [← rGeom_mul_u_eq_meanCostFn, ← upper_contact_r_eq_rGeom d hp hq g htop hbot]
  simp only [DiskData.cost]
  ring

/-- 确认 `Lean17E.aGeom` 参数顺序：`aGeom (toll p / 2) (toll q / 2) m = π / 2 - (d.u true + d.v false) / 2`，
故 `rGeom * sin aGeom = k = toll q / 2`、`rGeom * sin (aGeom + m) = h = toll p / 2`。 -/
theorem upper_contact_aGeom_eq {p q : Sites} (d : DiskData p q)
    (hp : SplitGate p) (hq : SplitGate q) (g : Good d)
    (htop : d.cost.rail true = 0) (hbot : 0 < d.cost.rail false) :
    aGeom (toll p / 2) (toll q / 2) ((d.v false - d.u false) / 2) =
      π / 2 - (d.u true + d.v false) / 2 := by
  have huv := upper_angle_eq_of_rail_zero d g htop
  have hm := upper_contact_halfAngle_mem d g hbot
  have hu₁ := start_upper_abs_lt d g hp
  have hu₀ := start_lower_abs_lt d g hp
  have hv₀ := stop_lower_abs_lt d g hq
  have hh_pos := half_toll_pos_of_splitGate hp
  have hk_pos := half_toll_pos_of_splitGate hq
  have hh : toll p / 2 = d.r * cos ((d.u true + d.u false) / 2) := by
    unfold toll; rw [d.start true, d.start false]; exact xyArc_chord_half g.1 hu₁ hu₀
  have hk : toll q / 2 = d.r * cos ((d.u true + d.v false) / 2) := by
    unfold toll; rw [d.stop true, d.stop false, huv]; exact xyArc_chord_half g.1 hu₁ hv₀
  have hθ0 : 0 < π / 2 - (d.u true + d.v false) / 2 := by
    have := abs_lt.mp hu₁; have := abs_lt.mp hv₀; linarith
  have hθ1 : π / 2 - (d.u true + d.v false) / 2 < π := by
    have := abs_lt.mp hu₁; have := abs_lt.mp hv₀; linarith
  have hsm : 0 < sin ((d.v false - d.u false) / 2) := sin_pos_of_pos_of_lt_pi hm.1 hm.2
  have hcos_eq : cos (aGeom (toll p / 2) (toll q / 2) ((d.v false - d.u false) / 2)) =
      cos (π / 2 - (d.u true + d.v false) / 2) := by
    rw [cos_aGeom hh_pos hk_pos hm.1 hm.2,
        upper_contact_chordHalf_eq d hp hq g htop hbot,
        hh, hk, Real.cos_pi_div_two_sub]
    field_simp [g.1.ne', hsm.ne']
    set β := (d.u true + d.u false) / 2
    set m := (d.v false - d.u false) / 2
    have hγ : (d.u true + d.v false) / 2 = β + m := by ring
    rw [hγ, Real.cos_add, Real.sin_add]
    linear_combination -cos β * Real.sin_sq_add_cos_sq m
  exact strictAntiOn_cos.injOn
    ⟨(aGeom_pos hh_pos hk_pos hm.1 hm.2).le, (aGeom_lt_pi hh_pos hk_pos hm.1 hm.2).le⟩
    ⟨hθ0.le, hθ1.le⟩ hcos_eq

/-! ## 第三部分：转后 `m - t` 的三角恒等式与外接圆半径公式 -/

/-- 将以 `A` 为原点的向量 `(2 k sin θ, -2 k cos θ)` 绕 `A` 顺时针转 `t`，精确变为
`(2 k sin (θ - t), -2 k cos (θ - t))`。 -/
lemma rotAround_vec_sub (A : V) (len θ t : ℝ) :
    (rotAround A (-t) (A.1 + len * sin θ, A.2 - len * cos θ)).1 - A.1 = len * sin (θ - t) ∧
    (rotAround A (-t) (A.1 + len * sin θ, A.2 - len * cos θ)).2 - A.2 = -len * cos (θ - t) := by
  simp only [rotAround, rot2, Real.cos_neg, Real.sin_neg, Real.sin_sub, Real.cos_sub]
  constructor <;> ring

/-- 旋转保持距离：`dist2 A (rotAround A (-t) C) = dist2 A C`。 -/
lemma dist2_rotAround_center (A C : V) (t : ℝ) :
    dist2 A (rotAround A (-t) C) = dist2 A C := by
  have hfix : rotAround A (-t) A = A := by simp [rotAround, rot2]
  have := dist2_rotAround A (-t) A C
  rwa [hfix] at this

/-- 顺时针旋转 `t` 后，上接触盘两弦向量 `B - A`、`C' - A` 的精确极角表示。 -/
lemma upper_contact_vecs_after_turn {p q : Sites} (d : DiskData p q)
    (hp : SplitGate p) (hq : SplitGate q) (g : Good d)
    (htop : d.cost.rail true = 0) (t : ℝ) :
    let A := ofP (p true)
    let B := ofP (p false)
    let C' := rotAround A (-t) (ofP (q false))
    let h := toll p / 2
    let k := toll q / 2
    let θB := (d.u false - d.u true) / 2
    let θC := (d.v false - d.u true) / 2
    (B.1 - A.1 = 2 * h * sin θB ∧ B.2 - A.2 = -2 * h * cos θB) ∧
    (C'.1 - A.1 = 2 * k * sin (θC - t) ∧ C'.2 - A.2 = -2 * k * cos (θC - t)) := by
  intro A B C' h k θB θC
  have huv := upper_angle_eq_of_rail_zero d g htop
  have hu₁ := start_upper_abs_lt d g hp
  have hu₀ := start_lower_abs_lt d g hp
  have hv₀ := stop_lower_abs_lt d g hq
  have hh : h = d.r * cos ((d.u true + d.u false) / 2) := by
    change toll p / 2 = _; unfold toll; rw [d.start true, d.start false]
    exact xyArc_chord_half g.1 hu₁ hu₀
  have hk : k = d.r * cos ((d.u true + d.v false) / 2) := by
    change toll q / 2 = _; unfold toll; rw [d.stop true, d.stop false, huv]
    exact xyArc_chord_half g.1 hu₁ hv₀
  have hB : B.1 - A.1 = 2 * h * sin θB ∧ B.2 - A.2 = -2 * h * cos θB := by
    have := xyArc_lower_sub_upper d.x d.r d.a (d.u true) (d.u false)
    change (ofP (p false)).1 - (ofP (p true)).1 = _ ∧
      (ofP (p false)).2 - (ofP (p true)).2 = _
    rw [d.start false, d.start true, hh]
    constructor <;> linarith [this.1, this.2]
  have hC0 : (ofP (q false)).1 - A.1 = 2 * k * sin θC ∧
      (ofP (q false)).2 - A.2 = -2 * k * cos θC := by
    have := xyArc_lower_sub_upper d.x d.r d.a (d.u true) (d.v false)
    change (ofP (q false)).1 - (ofP (p true)).1 = _ ∧
      (ofP (q false)).2 - (ofP (p true)).2 = _
    rw [d.stop false, d.start true, hk]
    constructor <;> linarith [this.1, this.2]
  have hCeq : ofP (q false) = (A.1 + 2 * k * sin θC, A.2 - 2 * k * cos θC) := by
    ext <;> linarith [hC0.1, hC0.2]
  have hC' : C'.1 - A.1 = 2 * k * sin (θC - t) ∧ C'.2 - A.2 = -2 * k * cos (θC - t) := by
    change (rotAround A (-t) (ofP (q false))).1 - A.1 = _ ∧
      (rotAround A (-t) (ofP (q false))).2 - A.2 = _
    rw [hCeq]
    simpa [neg_mul] using rotAround_vec_sub A (2 * k) θC t
  exact ⟨hB, hC'⟩

/-- **F 组转后点积恒等式**：`⟨B - A, C' - A⟩ = 4 * h * k * cos (m - t)`。 -/
theorem upper_contact_dot_after_turn {p q : Sites} (d : DiskData p q)
    (hp : SplitGate p) (hq : SplitGate q) (g : Good d)
    (htop : d.cost.rail true = 0) (t : ℝ) :
    let A := ofP (p true)
    let B := ofP (p false)
    let C' := rotAround A (-t) (ofP (q false))
    let h := toll p / 2
    let k := toll q / 2
    let m := (d.v false - d.u false) / 2
    (B.1 - A.1) * (C'.1 - A.1) + (B.2 - A.2) * (C'.2 - A.2) =
      4 * h * k * cos (m - t) := by
  intro A B C' h k m
  obtain ⟨⟨hBx, hBy⟩, ⟨hCx, hCy⟩⟩ := upper_contact_vecs_after_turn d hp hq g htop t
  rw [hBx, hBy, hCx, hCy]
  have hdiff : m - t = ((d.v false - d.u true) / 2 - t) - (d.u false - d.u true) / 2 := by ring
  rw [hdiff, Real.cos_sub ((d.v false - d.u true) / 2 - t) ((d.u false - d.u true) / 2)]
  dsimp only [h, k]
  ring

/-- **F 组转后有向面积（叉积）恒等式**：`det (B - A, C' - A) = 4 * h * k * sin (m - t)`。 -/
theorem upper_contact_cross_after_turn {p q : Sites} (d : DiskData p q)
    (hp : SplitGate p) (hq : SplitGate q) (g : Good d)
    (htop : d.cost.rail true = 0) (t : ℝ) :
    let A := ofP (p true)
    let B := ofP (p false)
    let C' := rotAround A (-t) (ofP (q false))
    let h := toll p / 2
    let k := toll q / 2
    let m := (d.v false - d.u false) / 2
    (B.1 - A.1) * (C'.2 - A.2) - (B.2 - A.2) * (C'.1 - A.1) =
      4 * h * k * sin (m - t) := by
  intro A B C' h k m
  obtain ⟨⟨hBx, hBy⟩, ⟨hCx, hCy⟩⟩ := upper_contact_vecs_after_turn d hp hq g htop t
  rw [hBx, hBy, hCx, hCy]
  have hdiff : m - t = ((d.v false - d.u true) / 2 - t) - (d.u false - d.u true) / 2 := by ring
  rw [hdiff, Real.sin_sub ((d.v false - d.u true) / 2 - t) ((d.u false - d.u true) / 2)]
  dsimp only [h, k]
  ring

/-- **F 组转后余弦定理（平方形式）**：`dist2 B C' ^ 2 = 4 * (h^2 + k^2 - 2 h k cos (m - t))`。 -/
theorem upper_contact_dist2_BC_sq_after_turn {p q : Sites} (d : DiskData p q)
    (hp : SplitGate p) (hq : SplitGate q) (g : Good d)
    (htop : d.cost.rail true = 0) (t : ℝ) :
    let A := ofP (p true)
    let B := ofP (p false)
    let C' := rotAround A (-t) (ofP (q false))
    let h := toll p / 2
    let k := toll q / 2
    let m := (d.v false - d.u false) / 2
    dist2 B C' ^ 2 = 4 * (h ^ 2 + k ^ 2 - 2 * h * k * cos (m - t)) := by
  intro A B C' h k m
  have hAB : dist2 A B = 2 * h := by
    change dist2 (ofP (p true)) (ofP (p false)) = 2 * (toll p / 2)
    rw [← dist_toP, toP_ofP, toP_ofP]; unfold toll; ring
  have hAC : dist2 A C' = 2 * k := by
    rw [dist2_rotAround_center]
    change dist2 (ofP (p true)) (ofP (q false)) = 2 * (toll q / 2)
    rw [← upper_site_eq_of_rail_zero d g htop, ← dist_toP, toP_ofP, toP_ofP]; unfold toll; ring
  have hABsq : (B.1 - A.1) ^ 2 + (B.2 - A.2) ^ 2 = (2 * h) ^ 2 := by
    rw [← dist2_sq A B, hAB]
  have hACsq : (C'.1 - A.1) ^ 2 + (C'.2 - A.2) ^ 2 = (2 * k) ^ 2 := by
    rw [← dist2_sq A C', hAC]
  have hdot := upper_contact_dot_after_turn d hp hq g htop t
  rw [dist2_sq B C']
  linear_combination hABsq + hACsq - 2 * hdot

/-- **F 组转后半弦长恒等式**：`dist2 B C' / 2 = chordHalf h k (m - t)`。 -/
theorem upper_contact_dist2_BC_half_after_turn {p q : Sites} (d : DiskData p q)
    (hp : SplitGate p) (hq : SplitGate q) (g : Good d)
    (htop : d.cost.rail true = 0) (t : ℝ) :
    let A := ofP (p true)
    let B := ofP (p false)
    let C' := rotAround A (-t) (ofP (q false))
    let h := toll p / 2
    let k := toll q / 2
    let m := (d.v false - d.u false) / 2
    dist2 B C' / 2 = chordHalf h k (m - t) := by
  intro A B C' h k m
  have hsq := upper_contact_dist2_BC_sq_after_turn d hp hq g htop t
  dsimp only at hsq
  dsimp only [A, B, C', h, k, m]
  have heq : (dist2 (ofP (p false)) (rotAround (ofP (p true)) (-t) (ofP (q false))) / 2) ^ 2 =
      (toll p / 2) ^ 2 + (toll q / 2) ^ 2 -
        2 * (toll p / 2) * (toll q / 2) * cos ((d.v false - d.u false) / 2 - t) := by
    linarith [hsq]
  unfold chordHalf
  rw [← heq, Real.sqrt_sq (by unfold dist2; positivity)]

/-- 平面外接圆半径代数恒等式：`4 r² Δ² = ‖B-A‖² ‖C-A‖² ‖C-B‖²`。 -/
lemma circumradius_sq_mul_det_sq {O A B C : V} {r : ℝ}
    (hA : dist2 O A = r) (hB : dist2 O B = r) (hC : dist2 O C = r) :
    4 * r ^ 2 * ((B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)) ^ 2 =
      dist2 A B ^ 2 * dist2 A C ^ 2 * dist2 B C ^ 2 := by
  have hrA : (A.1 - O.1) ^ 2 + (A.2 - O.2) ^ 2 = r ^ 2 := by rw [← dist2_sq O A, hA]
  have hrB : (B.1 - O.1) ^ 2 + (B.2 - O.2) ^ 2 = r ^ 2 := by rw [← dist2_sq O B, hB]
  have hrC : (C.1 - O.1) ^ 2 + (C.2 - O.2) ^ 2 = r ^ 2 := by rw [← dist2_sq O C, hC]
  set w1 := O.1 - A.1
  set w2 := O.2 - A.2
  set b1 := B.1 - A.1
  set b2 := B.2 - A.2
  set c1 := C.1 - A.1
  set c2 := C.2 - A.2
  have hw : w1 ^ 2 + w2 ^ 2 = r ^ 2 := by
    have : w1 = -(A.1 - O.1) := by ring
    have : w2 = -(A.2 - O.2) := by ring
    linarith [hrA]
  have hwb : 2 * (w1 * b1 + w2 * b2) = b1 ^ 2 + b2 ^ 2 := by
    linear_combination hrA - hrB
  have hwc : 2 * (w1 * c1 + w2 * c2) = c1 ^ 2 + c2 ^ 2 := by
    linear_combination hrA - hrC
  have hcr1 : 2 * (b1 * c2 - b2 * c1) * w1 = c2 * (b1 ^ 2 + b2 ^ 2) - b2 * (c1 ^ 2 + c2 ^ 2) := by
    linear_combination c2 * hwb - b2 * hwc
  have hcr2 : 2 * (b1 * c2 - b2 * c1) * w2 = b1 * (c1 ^ 2 + c2 ^ 2) - c1 * (b1 ^ 2 + b2 ^ 2) := by
    linear_combination b1 * hwc - c1 * hwb
  have hmain : (2 * (b1 * c2 - b2 * c1) * w1) ^ 2 + (2 * (b1 * c2 - b2 * c1) * w2) ^ 2 =
      (b1 ^ 2 + b2 ^ 2) * (c1 ^ 2 + c2 ^ 2) * ((c1 - b1) ^ 2 + (c2 - b2) ^ 2) := by
    rw [hcr1, hcr2]; ring
  have hcb : (C.1 - B.1) ^ 2 + (C.2 - B.2) ^ 2 = (c1 - b1) ^ 2 + (c2 - b2) ^ 2 := by ring
  rw [dist2_sq A B, dist2_sq A C, dist2_sq B C, hcb]
  linear_combination hmain - 4 * (b1 * c2 - b2 * c1) ^ 2 * hw

/-- **F 组转后外接圆半径定理**：
对任意过 `A`、`B`、`C' = rotAround A (-t) C` 的圆 `(O', r')`（`r' > 0`），
只要 `0 < m - t < π`，即有 `r' = rGeom h k (m - t)`。直接对接 E 组输出 `(o t, r t)`！ -/
theorem upper_contact_circumradius_after_turn {p q : Sites} (d : DiskData p q)
    (hp : SplitGate p) (hq : SplitGate q) (g : Good d)
    (htop : d.cost.rail true = 0) {t : ℝ}
    (hm0 : 0 < (d.v false - d.u false) / 2 - t)
    (hm1 : (d.v false - d.u false) / 2 - t < π)
    {O' : V} {r' : ℝ} (hr' : 0 < r')
    (hA : dist2 O' (ofP (p true)) = r')
    (hB : dist2 O' (ofP (p false)) = r')
    (hC' : dist2 O' (rotAround (ofP (p true)) (-t) (ofP (q false))) = r') :
    r' = rGeom (toll p / 2) (toll q / 2) ((d.v false - d.u false) / 2 - t) := by
  set A := ofP (p true)
  set B := ofP (p false)
  set C' := rotAround A (-t) (ofP (q false))
  set h := toll p / 2
  set k := toll q / 2
  set m := (d.v false - d.u false) / 2
  have hh_pos : 0 < h := half_toll_pos_of_splitGate hp
  have hk_pos : 0 < k := half_toll_pos_of_splitGate hq
  have hsm : 0 < sin (m - t) := sin_pos_of_pos_of_lt_pi hm0 hm1
  have halg := circumradius_sq_mul_det_sq hA hB hC'
  have hdet := upper_contact_cross_after_turn d hp hq g htop t
  have hAB : dist2 A B = 2 * h := by
    change dist2 (ofP (p true)) (ofP (p false)) = 2 * (toll p / 2)
    rw [← dist_toP, toP_ofP, toP_ofP]; unfold toll; ring
  have hAC : dist2 A C' = 2 * k := by
    rw [dist2_rotAround_center]
    change dist2 (ofP (p true)) (ofP (q false)) = 2 * (toll q / 2)
    rw [← upper_site_eq_of_rail_zero d g htop, ← dist_toP, toP_ofP, toP_ofP]; unfold toll; ring
  have hBC := upper_contact_dist2_BC_sq_after_turn d hp hq g htop t
  dsimp only at hdet hBC
  have hsq_eq : (r' * sin (m - t)) ^ 2 = h ^ 2 + k ^ 2 - 2 * h * k * cos (m - t) := by
    have h1 : 4 * r' ^ 2 * (4 * h * k * sin (m - t)) ^ 2 =
        (2 * h) ^ 2 * (2 * k) ^ 2 * (4 * (h ^ 2 + k ^ 2 - 2 * h * k * cos (m - t))) := by
      have hA_eq := halg
      rw [hdet, hBC, hAB, hAC] at hA_eq
      exact hA_eq
    have hne : 64 * h ^ 2 * k ^ 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ hne
    linarith
  have hrad : chordHalf h k (m - t) = r' * sin (m - t) := by
    unfold chordHalf
    rw [← hsq_eq, Real.sqrt_sq (mul_nonneg hr'.le hsm.le)]
  rw [rGeom_eq_chordHalf_div_sin, hrad]
  field_simp [hsm.ne']

/-- **F 组转后新 `DiskData` 半角与弧长完全确定**：
对于转后任意合法上接触盘 `d' : DiskData p (spin (ofP (p true)) (-t) q)`，
只要 `0 < m - t < π`，其半角必精确等于 `m - t`，半径为 `rGeom h k (m - t)`，
下轨弧长为 `2 * rGeom h k (m - t) * (m - t)`。 -/
theorem upper_contact_after_turn_diskData {p q : Sites} (d : DiskData p q)
    (hp : SplitGate p) (hq : SplitGate q) (g : Good d)
    (htop : d.cost.rail true = 0) {t : ℝ}
    (hm0 : 0 < (d.v false - d.u false) / 2 - t)
    (hm1 : (d.v false - d.u false) / 2 - t < π)
    (d' : DiskData p (spin (ofP (p true)) (-t) q))
    (hq' : SplitGate (spin (ofP (p true)) (-t) q))
    (g' : Good d') (htop' : d'.cost.rail true = 0) (hbot' : 0 < d'.cost.rail false) :
    (d'.v false - d'.u false) / 2 = (d.v false - d.u false) / 2 - t ∧
    d'.r = rGeom (toll p / 2) (toll q / 2) ((d.v false - d.u false) / 2 - t) ∧
    d'.cost.rail false =
      2 * rGeom (toll p / 2) (toll q / 2) ((d.v false - d.u false) / 2 - t) *
        ((d.v false - d.u false) / 2 - t) := by
  have hq'_toll : toll (spin (ofP (p true)) (-t) q) = toll q := by
    unfold toll
    change dist (toP (rotAround (ofP (p true)) (-t) (ofP (q true))))
      (toP (rotAround (ofP (p true)) (-t) (ofP (q false)))) = dist (q true) (q false)
    rw [dist_toP, dist2_rotAround, ← dist_toP, toP_ofP, toP_ofP]
  have hdot_d := upper_contact_dot_after_turn d hp hq g htop t
  have hdot_d' := upper_contact_dot_after_turn d' hp hq' g' htop' 0
  have hrot_id : ∀ x : V, rotAround (ofP (p true)) (-0) x = x := by
    intro x; simp [rotAround, rot2]
  have hq'_false : ofP (spin (ofP (p true)) (-t) q false) =
      rotAround (ofP (p true)) (-t) (ofP (q false)) := rfl
  have hh_pos := half_toll_pos_of_splitGate hp
  have hk_pos := half_toll_pos_of_splitGate hq
  have hcos_eq : cos ((d'.v false - d'.u false) / 2) =
      cos ((d.v false - d.u false) / 2 - t) := by
    have h4pos : 4 * (toll p / 2) * (toll q / 2) ≠ 0 := by positivity
    apply mul_left_cancel₀ h4pos
    dsimp only at hdot_d hdot_d'
    rw [hq'_toll, hrot_id, sub_zero, hq'_false] at hdot_d'
    linarith [hdot_d, hdot_d']
  have hm' := upper_contact_halfAngle_mem d' g' hbot'
  have hm_eq : (d'.v false - d'.u false) / 2 = (d.v false - d.u false) / 2 - t :=
    strictAntiOn_cos.injOn ⟨hm'.1.le, hm'.2.le⟩ ⟨hm0.le, hm1.le⟩ hcos_eq
  have hr_eq : d'.r = rGeom (toll p / 2) (toll q / 2) ((d.v false - d.u false) / 2 - t) := by
    have := upper_contact_r_eq_rGeom d' hp hq' g' htop' hbot'
    rwa [hq'_toll, hm_eq] at this
  refine ⟨hm_eq, hr_eq, ?_⟩
  simp only [DiskData.cost]
  rw [hr_eq, show d'.v false - d'.u false = 2 * ((d'.v false - d'.u false) / 2) by ring, hm_eq]
  ring

/-! ## 第四部分：论文半角恒等式（供 G 组直接衔接单调性） -/

/-- `PenalizedProof.md` 第 33 行的平方形式半角恒等式（对任意 `h, k, u` 且 `sin u ≠ 0, cos (u/2) ≠ 0`）。 -/
theorem rGeom_mul_sq_eq_halfAngle (h k u : ℝ) (hsin : sin u ≠ 0) (hcos : cos (u / 2) ≠ 0) :
    (rGeom h k u * u) ^ 2 =
      ((h - k) * (u / sin u)) ^ 2 + h * k * (u / cos (u / 2)) ^ 2 := by
  have h1 : (rGeom h k u * u) ^ 2 =
      (u / sin u) ^ 2 * ((h - k) ^ 2 + 4 * h * k * sin (u / 2) ^ 2) := by
    have := meanCostFn_eq_paper h k u
    rw [rGeom_mul_u_eq_meanCostFn, this]
    have hnn : 0 ≤ (h - k) ^ 2 + 4 * h * k * sin (u / 2) ^ 2 := by
      have hcos2 : cos u = 1 - 2 * sin (u / 2) ^ 2 := by
        have := Real.cos_two_mul (u / 2)
        have hsc := Real.sin_sq_add_cos_sq (u / 2)
        rw [show 2 * (u / 2) = u by ring] at this
        linarith
      rw [show (h - k) ^ 2 + 4 * h * k * sin (u / 2) ^ 2 = h ^ 2 + k ^ 2 - 2 * h * k * cos u
        by rw [hcos2]; ring]
      nlinarith [sq_nonneg (h - k * cos u), Real.sin_sq_add_cos_sq u, sq_nonneg (k * sin u)]
    rw [mul_pow, Real.sq_sqrt hnn]
  have hsin2 : sin u = 2 * sin (u / 2) * cos (u / 2) := by
    have := Real.sin_two_mul (u / 2)
    rwa [show 2 * (u / 2) = u by ring] at this
  rw [h1]
  field_simp [hsin, hcos]
  rw [hsin2]
  ring

/-- `0 < u < π` 时转后/任意角度 `u` 的半弧长显式公式（对接 G 组单调性）。 -/
theorem rGeom_mul_eq_sqrt_halfAngle {h k u : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hu0 : 0 < u) (hu1 : u < π) :
    rGeom h k u * u =
      Real.sqrt (((h - k) * (u / sin u)) ^ 2 + h * k * (u / cos (u / 2)) ^ 2) := by
  have hsin : 0 < sin u := sin_pos_of_pos_of_lt_pi hu0 hu1
  have hcos : 0 < cos (u / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hpos : 0 ≤ rGeom h k u * u := mul_nonneg (rGeom_pos hh hk hu0 hu1).le hu0.le
  rw [← rGeom_mul_sq_eq_halfAngle h k u hsin.ne' hcos.ne', Real.sqrt_sq hpos]

/-- 特别地代入 `u = m - t`（`0 < m - t < π`）即得转后半弧长恒等式。 -/
theorem upper_contact_turned_halfArc_eq_sqrt {p q : Sites} (d : DiskData p q)
    (hp : SplitGate p) (hq : SplitGate q) {t : ℝ}
    (hm0 : 0 < (d.v false - d.u false) / 2 - t)
    (hm1 : (d.v false - d.u false) / 2 - t < π) :
    let h := toll p / 2
    let k := toll q / 2
    let u := (d.v false - d.u false) / 2 - t
    rGeom h k u * u =
      Real.sqrt (((h - k) * (u / sin u)) ^ 2 + h * k * (u / cos (u / 2)) ^ 2) :=
  rGeom_mul_eq_sqrt_halfAngle (half_toll_pos_of_splitGate hp) (half_toll_pos_of_splitGate hq)
    hm0 hm1

#print axioms upper_contact_halfAngle_mem
#print axioms upper_contact_r_eq_rGeom
#print axioms upper_contact_cost_eq_two_mul_meanCostFn
#print axioms upper_contact_aGeom_eq
#print axioms upper_contact_dot_after_turn
#print axioms upper_contact_cross_after_turn
#print axioms upper_contact_dist2_BC_sq_after_turn
#print axioms upper_contact_dist2_BC_half_after_turn
#print axioms upper_contact_circumradius_after_turn
#print axioms upper_contact_after_turn_diskData
#print axioms rGeom_mul_sq_eq_halfAngle
#print axioms rGeom_mul_eq_sqrt_halfAngle
#print axioms upper_contact_turned_halfArc_eq_sqrt

end

end DT.Turn
