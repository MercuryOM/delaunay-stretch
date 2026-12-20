import GlobalEmptyCircle
import MultiFan
import DiscreteWitness

open Filter Topology Metric Set
open scoped RealInnerProductSpace Classical

namespace DT
noncomputable section

/-!
# Lean12K：联合 `GlobalEmptyCircle`、`MultiFan` 与 `DiscreteWitness`

本模块仅只读依赖既有 `.olean`（`GlobalEmptyCircle`、`MultiFan`、`DiscreteWitness` 及其底层模块），
**严格不把全局空性或目标 Delaunay 网格 `T : ℕ → Mesh` 的存在性当已证**，完成以下六部分形式化合并与核验：
1. **变换与圆族对齐**：将 `GlobalEmptyCircle` 的 `simStep`/`simIter`/`mirrorX` 与 `MultiFan` 的
   `Similar`/`Similar.pow`/`Similar.mirrorX`/`realConfigCircle` 严格等价对齐，并从 `GlobalEmptyCircle`
   的显式参数不等式直接放电 `realConfigCircle_distinct`（无须单独假定 `∀ j, 0 < O_j.x`）。
2. **奇偶层共轭反射与左臂镜像下的角区间、`arcTarget` 与 `arcFinset` 精确变换**：
   证明在 `a, b ∈ {±1}` 全部四种相似符号（特别含奇数层 `a=1, b=-1` 与左臂镜像 `a=-1, b=1`）下，
   `l < r < apex < l + 2π`、`arcTarget` 以及二进网格 `arcFinset` 均精确保持并完美对齐 `GlobalEmptyCircle` 的边界集 `B`。
3. **`GlobalEmptyCircle` → `MultiFan.SwitchFace` 自动装配器**：
   从推导出的 `CircleEmptyWithBoundary` 与显式采样条件（含无表外圆周点条件），自动构造任意激活层的
   `SwitchFace` 及全族激活列表 `realActiveList`，自动推出 `Pairwise FaceCompat`（无需手写相容假设）。
4. **无穷多层自相似构型 `fullConfig` 的紧性与显式 `SiteApprox` 构造**（纯点集层，不假设 `Mesh` 存在）：
   从 `IsCompact Core`、`IsCompact T0`、`0 < k < 1` 与径向上界证出 `IsCompact (fullConfig Core T0 E k)`；
   并从 `A_core : SiteApprox Core`、`A_T0 : SiteApprox T0` 与递增层数/加密函数显式构造
   `fullConfigSiteApprox : SiteApprox (fullConfig Core T0 E k)`（同时恒含锚点 `{E, mirrorX E}`）。
5. **`DiscreteWitness`（`cxt0` 57 圆弧见证点与通用紧域 `Four`）与中央圆双臂二进网格的精确对接 + `d = 17` 反例**：
   证明当且仅当双臂中央圆二进深度 `d ≥ 18` 时，57 个 `cxt0` 圆弧点全部精确落入中央圆双臂 `arcFinset`
   （零表外圆周点，不破坏 `SwitchFace.on_circle`）；并形式化证明 **`d = 17` 时第 39 号点（`119213 / 2^17`）严格落于网格之外**的反例定理。
6. **联合总装主定理**：
   以任意初始合法实现 `R : DelaunayRealization (fullConfig Core T0 E k) A_full` 为显式未证输入
   （**不假设 `R.mesh` 含任何目标扇形边，也不假设 `R` 存在**），构造**同一个重剖分网格序列 `T'`**，
   在 Lean 内核一次性推出 `T'` 的站点守恒、全局 `Sample`、全族 `RealConfigIdx` 的 `Spokes` 与 `Barrier`、
   `Arms.Center`、以及 `DiscreteWitness` 紧域与 `cxt0` 57 点的有限层排边 `¬ (T' n).edge`。
-/

/-! ## 第一部分：`GlobalEmptyCircle` 与 `MultiFan` 的变换与几何圆族对齐 -/

/-- 将 `GlobalEmptyCircle.simStep E k` 实例化为 `MultiFan` / `Similar` 中的交替共轭收缩相似变换。 -/
def realSim (E : P) (k : ℝ) (hk : 0 < k) : Similar where
  c := E - k • conjY E
  k := k
  a := 1
  b := -1
  pos := hk
  ax := by norm_num
  byy := by norm_num

theorem realSim_f (E : P) {k : ℝ} (hk : 0 < k) (z : P) :
    (realSim E k hk).f z = simStep E k z := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change (E 0 - k * conjY E 0) + k * (1 * z 0) = E 0 + k * conjY (z - E) 0
    simp only [conjY_apply_zero, PiLp.sub_apply]
    ring
  · change (E 1 - k * conjY E 1) + k * ((-1) * z 1) = E 1 + k * conjY (z - E) 1
    simp only [conjY_apply_one, PiLp.sub_apply]
    ring

theorem realSim_pow_f (E : P) {k : ℝ} (hk : 0 < k) (j : ℕ) (z : P) :
    ((realSim E k hk).pow j).f z = simIter E k j z := by
  induction j with
  | zero =>
    rw [simIter_zero]
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [Similar.pow, Similar.fanId, Similar.f, flip]
  | succ n ih =>
    rw [Similar.pow_f_succ, ih, realSim_f, simIter_succ]

theorem similar_mirrorX_f (z : P) : Similar.mirrorX.f z = mirrorX z := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [Similar.mirrorX, Similar.f, flip, mirrorX]

theorem realSim_pow_k (E : P) {k : ℝ} (hk : 0 < k) (j : ℕ) :
    ((realSim E k hk).pow j).k = k ^ j :=
  (realSim E k hk).pow_k j

theorem realSim_pow_a (E : P) {k : ℝ} (hk : 0 < k) (j : ℕ) :
    ((realSim E k hk).pow j).a = 1 := by
  induction j with
  | zero => rfl
  | succ n ih =>
    change (1 : ℝ) * ((realSim E k hk).pow n).a = 1
    rw [ih, mul_one]

theorem realSim_pow_b (E : P) {k : ℝ} (hk : 0 < k) (j : ℕ) :
    ((realSim E k hk).pow j).b = (-1 : ℝ) ^ j := by
  induction j with
  | zero => rfl
  | succ n ih =>
    change (-1 : ℝ) * ((realSim E k hk).pow n).b = (-1 : ℝ) ^ (n + 1)
    rw [ih, pow_succ']

theorem realConfigCircle_center_right (F_c F₀ : CircleChart) (E : P) {k : ℝ} (hk : 0 < k) (j : ℕ) :
    (realConfigCircle F_c F₀ (realSim E k hk) (.right j)).center = simIter E k j F₀.center :=
  realSim_pow_f E hk j F₀.center

theorem realConfigCircle_r_right (F_c F₀ : CircleChart) (E : P) {k : ℝ} (hk : 0 < k) (j : ℕ) :
    (realConfigCircle F_c F₀ (realSim E k hk) (.right j)).r = k ^ j * F₀.r := by
  change ((realSim E k hk).pow j).k * F₀.r = k ^ j * F₀.r
  rw [realSim_pow_k]

theorem realConfigCircle_center_left (F_c F₀ : CircleChart) (E : P) {k : ℝ} (hk : 0 < k) (j : ℕ) :
    (realConfigCircle F_c F₀ (realSim E k hk) (.left j)).center = mirrorX (simIter E k j F₀.center) := by
  change Similar.mirrorX.f (((realSim E k hk).pow j).f F₀.center) = mirrorX (simIter E k j F₀.center)
  rw [similar_mirrorX_f, realSim_pow_f]

theorem realConfigCircle_r_left (F_c F₀ : CircleChart) (E : P) {k : ℝ} (hk : 0 < k) (j : ℕ) :
    (realConfigCircle F_c F₀ (realSim E k hk) (.left j)).r = k ^ j * F₀.r := by
  change (1 : ℝ) * (((realSim E k hk).pow j).k * F₀.r) = k ^ j * F₀.r
  rw [one_mul, realSim_pow_k]

/-- 从 `GlobalEmptyCircle` 的右半平面参数界直接推出右臂**所有**层换向圆圆心横坐标严格为正
    （无需将其作为未证前提假定）。 -/
theorem realConfigCircle_right_center_x_pos
    {E : P} {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (F₀ : CircleChart)
    (hO0_pos : 0 < F₀.center 0)
    (hgap_hp : k * (dist E F₀.center + F₀.r) < E 0) :
    ∀ j : ℕ, 0 < (((realSim E k hk0).pow j).mapCircle F₀).center 0 := by
  intro j
  change 0 < (((realSim E k hk0).pow j).f F₀.center) 0
  rw [realSim_pow_f]
  cases j with
  | zero =>
    simpa [simIter_zero] using hO0_pos
  | succ n =>
    have hgt := switch_circle_right_halfplane hk0 hk1 F₀.pos hgap_hp (Nat.succ_pos n)
    simp only [Nat.succ_eq_add_one] at hgt
    have hpos : 0 < k ^ (n + 1) * F₀.r := mul_pos (pow_pos hk0 _) F₀.pos
    linarith

/-- 从显式几何参数自动推出双臂 + 中央圆全族两两几何互异（直接放电 `MultiFan.realConfigCircle_distinct`）。 -/
theorem realConfigCircle_distinct_of_params
    (F_c F₀ : CircleChart) {E : P} {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hc0 : F_c.center 0 = 0)
    (hO0_pos : 0 < F₀.center 0)
    (hgap_hp : k * (dist E F₀.center + F₀.r) < E 0)
    {u v : RealConfigIdx} (huv : u ≠ v) :
    DistinctCircles (realConfigCircle F_c F₀ (realSim E k hk0) u)
      (realConfigCircle F_c F₀ (realSim E k hk0) v) :=
  realConfigCircle_distinct F_c F₀ (realSim E k hk0) hk1 hc0
    (realConfigCircle_right_center_x_pos hk0 hk1 F₀ hO0_pos hgap_hp) huv

/-- 串联 `GlobalEmptyCircle.concrete_param_tail_ineqs`：在实构型具体参数区间下自动导出全族几何互异。 -/
theorem realConfigCircle_distinct_of_concrete_params
    (F_c F₀ : CircleChart) {E : P} {k m : ℝ}
    (hk_lo : 0.036 < k) (hk_hi : k < 0.038)
    (hm_lo : 0.000758 < m) (hm_hi : m < 0.000759)
    (hEx : 1.06 < E 0) (hEnorm : 1.066 < ‖E‖)
    (hdiff : 1.80 * m < dist E F₀.center - F₀.r)
    (hsum : dist E F₀.center + F₀.r < 1562 * m)
    (hmirrorE : 0.99 < dist F₀.center (mirrorX E) - F₀.r)
    (hc0 : F_c.center 0 = 0) (hO0_pos : 0 < F₀.center 0)
    {u v : RealConfigIdx} (huv : u ≠ v) :
    DistinctCircles (realConfigCircle F_c F₀ (realSim E k (by linarith)) u)
      (realConfigCircle F_c F₀ (realSim E k (by linarith)) v) := by
  have hineqs := concrete_param_tail_ineqs hk_lo hk_hi hm_lo hm_hi hEx hEnorm hdiff hsum hmirrorE
  exact realConfigCircle_distinct_of_params F_c F₀ (by linarith) (by linarith) hc0 hO0_pos
    hineqs.2.2.2.2.1 huv

/-! ## 第二部分：相似与镜像变换下的圆弧角区间、`arcTarget` 与 `arcFinset` 精确保持 -/

namespace Similar

/-- 配合 `Similar.mapCircle` 的左端点角变换。 -/
def mapArcL (g : Similar) (l r : ℝ) : ℝ :=
  if g.a = 1 then (if g.b = 1 then l else -r)
  else (if g.b = 1 then Real.pi - r else l + Real.pi)

/-- 配合 `Similar.mapCircle` 的右端点角变换。 -/
def mapArcR (g : Similar) (l r : ℝ) : ℝ :=
  if g.a = 1 then (if g.b = 1 then r else -l)
  else (if g.b = 1 then Real.pi - l else r + Real.pi)

/-- 配合 `Similar.mapCircle` 的扇形顶点角变换（保持 `r' < apex' < l' + 2π`）。 -/
def mapArcApex (g : Similar) (apex : ℝ) : ℝ :=
  if g.a = 1 then (if g.b = 1 then apex else 2 * Real.pi - apex)
  else (if g.b = 1 then 3 * Real.pi - apex else apex + Real.pi)

private lemma atAngle_add_two_pi (F : CircleChart) (t : ℝ) :
    F.atAngle (t + 2 * Real.pi) = F.atAngle t := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change F.atAngle (t + 2 * Real.pi) 0 = F.atAngle t 0
    rw [F.x, F.x, Real.cos_add_two_pi]
  · change F.atAngle (t + 2 * Real.pi) 1 = F.atAngle t 1
    rw [F.y, F.y, Real.sin_add_two_pi]

private lemma atAngle_sub_two_pi (F : CircleChart) (t : ℝ) :
    F.atAngle (t - 2 * Real.pi) = F.atAngle t := by
  have h := atAngle_add_two_pi F (t - 2 * Real.pi)
  simpa [sub_add_cancel] using h.symm

/-- 在任意 `Similar`（含奇数层共轭反射 `a=1, b=-1` 与左臂纵轴镜像 `a=-1, b=1`）下，
    圆弧严格角序 `l < r < apex < l + 2π` 精确保持！ -/
theorem mapArc_order (g : Similar) {l r apex : ℝ}
    (hlr : l < r) (rd : r < apex) (dl : apex < l + 2 * Real.pi) :
    g.mapArcL l r < g.mapArcR l r ∧
    g.mapArcR l r < g.mapArcApex apex ∧
    g.mapArcApex apex < g.mapArcL l r + 2 * Real.pi := by
  have hneg1 : (-1 : ℝ) ≠ 1 := by norm_num
  rcases sq_eq_one_iff.mp g.ax with ha | ha <;> rcases sq_eq_one_iff.mp g.byy with hb | hb
  · simp [mapArcL, mapArcR, mapArcApex, ha, hb]; exact ⟨hlr, rd, dl⟩
  · simp [mapArcL, mapArcR, mapArcApex, ha, hb, hneg1]; exact ⟨by linarith, by linarith, by linarith⟩
  · simp [mapArcL, mapArcR, mapArcApex, ha, hb, hneg1]; exact ⟨by linarith, by linarith, by linarith⟩
  · simp [mapArcL, mapArcR, mapArcApex, ha, hb, hneg1]; exact ⟨by linarith, by linarith, by linarith⟩

/-- 变换后的扇形顶点精确等于 `g.f (F.atAngle apex)`。 -/
theorem mapCircle_atAngle_apex (g : Similar) (F : CircleChart) (apex : ℝ) :
    (g.mapCircle F).atAngle (g.mapArcApex apex) = g.f (F.atAngle apex) := by
  have hneg1 : (-1 : ℝ) ≠ 1 := by norm_num
  change g.f (F.atAngle (angleShift g.a g.b (g.mapArcApex apex))) = g.f (F.atAngle apex)
  congr 1
  rcases sq_eq_one_iff.mp g.ax with ha | ha <;> rcases sq_eq_one_iff.mp g.byy with hb | hb
  · simp [angleShift, mapArcApex, ha, hb]
  · simp only [angleShift, mapArcApex, ha, hb, hneg1, ↓reduceIte]
    have hrew : -(2 * Real.pi - apex) = apex - 2 * Real.pi := by ring
    rw [hrew, atAngle_sub_two_pi]
  · simp only [angleShift, mapArcApex, ha, hb, hneg1, ↓reduceIte]
    have hrew : Real.pi - (3 * Real.pi - apex) = apex - 2 * Real.pi := by ring
    rw [hrew, atAngle_sub_two_pi]
  · simp only [angleShift, mapArcApex, ha, hb, hneg1, ↓reduceIte]
    have hrew : apex + Real.pi + Real.pi = apex + 2 * Real.pi := by ring
    rw [hrew, atAngle_add_two_pi]

/-- 变换后的圆弧闭区间像精确等于 `g.f '' (F.atAngle '' Icc l r)`。 -/
theorem mapCircle_arc_image (g : Similar) (F : CircleChart) (l r : ℝ) :
    (g.mapCircle F).atAngle '' Icc (g.mapArcL l r) (g.mapArcR l r) =
      g.f '' (F.atAngle '' Icc l r) := by
  have hneg1 : (-1 : ℝ) ≠ 1 := by norm_num
  ext z
  simp only [mem_image, mapCircle]
  rcases sq_eq_one_iff.mp g.ax with ha | ha <;> rcases sq_eq_one_iff.mp g.byy with hb | hb
  · simp only [angleShift, mapArcL, mapArcR, ha, hb, ↓reduceIte]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨F.atAngle t, ⟨t, ht, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, rfl⟩
  · simp only [angleShift, mapArcL, mapArcR, ha, hb, hneg1, ↓reduceIte]
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      exact ⟨F.atAngle (-t), ⟨-t, ⟨by linarith, by linarith⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, ⟨ht1, ht2⟩, rfl⟩, rfl⟩
      exact ⟨-t, ⟨by linarith, by linarith⟩, by simp⟩
  · simp only [angleShift, mapArcL, mapArcR, ha, hb, hneg1, ↓reduceIte]
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      exact ⟨F.atAngle (Real.pi - t), ⟨Real.pi - t, ⟨by linarith, by linarith⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, ⟨ht1, ht2⟩, rfl⟩, rfl⟩
      refine ⟨Real.pi - t, ⟨by linarith, by linarith⟩, ?_⟩
      congr 2; ring
  · simp only [angleShift, mapArcL, mapArcR, ha, hb, hneg1, ↓reduceIte]
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      refine ⟨F.atAngle (t - Real.pi), ⟨t - Real.pi, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
      congr 1
      have hrew : t + Real.pi = (t - Real.pi) + 2 * Real.pi := by ring
      rw [hrew, atAngle_add_two_pi]
    · rintro ⟨_, ⟨t, ⟨ht1, ht2⟩, rfl⟩, rfl⟩
      refine ⟨t + Real.pi, ⟨by linarith, by linarith⟩, ?_⟩
      congr 1
      have hrew : t + Real.pi + Real.pi = t + 2 * Real.pi := by ring
      rw [hrew, atAngle_add_two_pi]

/-- 变换后的 `arcTarget` 精确等于 `g.f '' arcTarget F l r apex`（无缝对接 `GlobalEmptyCircle` 的边界集 `B`）。 -/
theorem mapCircle_arcTarget (g : Similar) (F : CircleChart) (l r apex : ℝ) :
    arcTarget (g.mapCircle F) (g.mapArcL l r) (g.mapArcR l r) (g.mapArcApex apex) =
      g.f '' arcTarget F l r apex := by
  unfold arcTarget
  rw [image_insert_eq, ← mapCircle_atAngle_apex, ← mapCircle_arc_image]

private lemma dyadicPt_rev (l r : ℝ) (n k : ℕ) (hk : k ≤ 2 ^ n) :
    dyadicPt l r n (2 ^ n - k) = l + r - dyadicPt l r n k := by
  unfold dyadicPt
  have h2 : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  have hcast : ((2 ^ n - k : ℕ) : ℝ) = (2 : ℝ) ^ n - (k : ℝ) := by
    rw [Nat.cast_sub hk, Nat.cast_pow, Nat.cast_ofNat]
  rw [hcast]
  field_simp [h2]
  ring

/-- 变换后的二进圆弧网格 `arcFinset` 精确等于 `(arcFinset F l r apex n).image g.f`
    （即便在反转定向的奇数层或左臂镜像下亦然！）。 -/
theorem mapCircle_arcFinset (g : Similar) (F : CircleChart) (l r apex : ℝ) (n : ℕ) :
    arcFinset (g.mapCircle F) (g.mapArcL l r) (g.mapArcR l r) (g.mapArcApex apex) n =
      (arcFinset F l r apex n).image g.f := by
  have hneg1 : (-1 : ℝ) ≠ 1 := by norm_num
  unfold arcFinset
  rw [Finset.image_insert, ← mapCircle_atAngle_apex]
  congr 1
  ext z
  simp only [Finset.mem_image, dyadicGrid, Finset.mem_range]
  rcases sq_eq_one_iff.mp g.ax with ha | ha <;> rcases sq_eq_one_iff.mp g.byy with hb | hb
  · simp only [mapCircle, angleShift, mapArcL, mapArcR, ha, hb, ↓reduceIte]
    constructor
    · rintro ⟨s, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨F.atAngle (dyadicPt l r n k), ⟨dyadicPt l r n k, ⟨k, hk, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨s, ⟨k, hk, rfl⟩, rfl⟩, rfl⟩
      exact ⟨dyadicPt l r n k, ⟨k, hk, rfl⟩, rfl⟩
  · simp only [mapCircle, angleShift, mapArcL, mapArcR, ha, hb, hneg1, ↓reduceIte]
    constructor
    · rintro ⟨s, ⟨k, hk, rfl⟩, rfl⟩
      have hkle : k ≤ 2 ^ n := Nat.lt_succ_iff.mp hk
      let k' := 2 ^ n - k
      have hk' : k' < 2 ^ n + 1 := Nat.lt_succ_of_le (Nat.sub_le _ _)
      refine ⟨F.atAngle (dyadicPt l r n k'), ⟨dyadicPt l r n k', ⟨k', hk', rfl⟩, rfl⟩, ?_⟩
      congr 2
      have hrev := dyadicPt_rev l r n k hkle
      change dyadicPt l r n (2 ^ n - k) = -dyadicPt (-r) (-l) n k
      rw [hrev]
      unfold dyadicPt
      ring
    · rintro ⟨_, ⟨s, ⟨k, hk, rfl⟩, rfl⟩, rfl⟩
      have hkle : k ≤ 2 ^ n := Nat.lt_succ_iff.mp hk
      let k' := 2 ^ n - k
      have hk' : k' < 2 ^ n + 1 := Nat.lt_succ_of_le (Nat.sub_le _ _)
      refine ⟨dyadicPt (-r) (-l) n k', ⟨k', hk', rfl⟩, ?_⟩
      congr 2
      have hrev := dyadicPt_rev (-r) (-l) n k hkle
      change -dyadicPt (-r) (-l) n (2 ^ n - k) = dyadicPt l r n k
      rw [hrev]
      unfold dyadicPt
      ring
  · simp only [mapCircle, angleShift, mapArcL, mapArcR, ha, hb, hneg1, ↓reduceIte]
    constructor
    · rintro ⟨s, ⟨k, hk, rfl⟩, rfl⟩
      have hkle : k ≤ 2 ^ n := Nat.lt_succ_iff.mp hk
      let k' := 2 ^ n - k
      have hk' : k' < 2 ^ n + 1 := Nat.lt_succ_of_le (Nat.sub_le _ _)
      refine ⟨F.atAngle (dyadicPt l r n k'), ⟨dyadicPt l r n k', ⟨k', hk', rfl⟩, rfl⟩, ?_⟩
      congr 2
      have hrev := dyadicPt_rev l r n k hkle
      change dyadicPt l r n (2 ^ n - k) = Real.pi - dyadicPt (Real.pi - r) (Real.pi - l) n k
      rw [hrev]
      unfold dyadicPt
      ring
    · rintro ⟨_, ⟨s, ⟨k, hk, rfl⟩, rfl⟩, rfl⟩
      have hkle : k ≤ 2 ^ n := Nat.lt_succ_iff.mp hk
      let k' := 2 ^ n - k
      have hk' : k' < 2 ^ n + 1 := Nat.lt_succ_of_le (Nat.sub_le _ _)
      refine ⟨dyadicPt (Real.pi - r) (Real.pi - l) n k', ⟨k', hk', rfl⟩, ?_⟩
      congr 2
      have hrev := dyadicPt_rev (Real.pi - r) (Real.pi - l) n k hkle
      change Real.pi - dyadicPt (Real.pi - r) (Real.pi - l) n (2 ^ n - k) = dyadicPt l r n k
      rw [hrev]
      unfold dyadicPt
      ring
  · simp only [mapCircle, angleShift, mapArcL, mapArcR, ha, hb, hneg1, ↓reduceIte]
    constructor
    · rintro ⟨s, ⟨k, hk, rfl⟩, rfl⟩
      refine ⟨F.atAngle (dyadicPt l r n k), ⟨dyadicPt l r n k, ⟨k, hk, rfl⟩, rfl⟩, ?_⟩
      congr 1
      have hrew : dyadicPt (l + Real.pi) (r + Real.pi) n k + Real.pi =
          dyadicPt l r n k + 2 * Real.pi := by
        unfold dyadicPt; ring
      rw [hrew, atAngle_add_two_pi]
    · rintro ⟨_, ⟨s, ⟨k, hk, rfl⟩, rfl⟩, rfl⟩
      refine ⟨dyadicPt (l + Real.pi) (r + Real.pi) n k, ⟨k, hk, rfl⟩, ?_⟩
      congr 1
      have hrew : dyadicPt (l + Real.pi) (r + Real.pi) n k + Real.pi =
          dyadicPt l r n k + 2 * Real.pi := by
        unfold dyadicPt; ring
      rw [hrew, atAngle_add_two_pi]

end Similar

/-- 实构型全族圆弧参数（中央圆 `[π/2 - 2X, π/2 + 2X], apex = 3π/2`；
    右臂第 `j` 层按 `realSim^j` 变换；左臂第 `j` 层再施加 `Similar.mirrorX`）。 -/
def realArcL (g : Similar) (X l₀ r₀ : ℝ) : RealConfigIdx → ℝ
  | .center => Real.pi / 2 - 2 * X
  | .right j => (g.pow j).mapArcL l₀ r₀
  | .left j => Similar.mirrorX.mapArcL ((g.pow j).mapArcL l₀ r₀) ((g.pow j).mapArcR l₀ r₀)

def realArcR (g : Similar) (X l₀ r₀ : ℝ) : RealConfigIdx → ℝ
  | .center => Real.pi / 2 + 2 * X
  | .right j => (g.pow j).mapArcR l₀ r₀
  | .left j => Similar.mirrorX.mapArcR ((g.pow j).mapArcL l₀ r₀) ((g.pow j).mapArcR l₀ r₀)

def realArcApex (g : Similar) (apex₀ : ℝ) : RealConfigIdx → ℝ
  | .center => 3 * Real.pi / 2
  | .right j => (g.pow j).mapArcApex apex₀
  | .left j => Similar.mirrorX.mapArcApex ((g.pow j).mapArcApex apex₀)

/-- 实构型全族任意索引 `idx : RealConfigIdx` 自动满足 `l < r < apex < l + 2π`。 -/
theorem realArc_order (g : Similar) {X l₀ r₀ apex₀ : ℝ}
    (hX0 : 0 < X) (hXpi : 2 * X < Real.pi)
    (hlr₀ : l₀ < r₀) (rd₀ : r₀ < apex₀) (dl₀ : apex₀ < l₀ + 2 * Real.pi)
    (idx : RealConfigIdx) :
    realArcL g X l₀ r₀ idx < realArcR g X l₀ r₀ idx ∧
    realArcR g X l₀ r₀ idx < realArcApex g apex₀ idx ∧
    realArcApex g apex₀ idx < realArcL g X l₀ r₀ idx + 2 * Real.pi := by
  cases idx with
  | center =>
    dsimp [realArcL, realArcR, realArcApex]
    exact ⟨by linarith, by linarith, by linarith⟩
  | right j =>
    exact (g.pow j).mapArc_order hlr₀ rd₀ dl₀
  | left j =>
    obtain ⟨h1, h2, h3⟩ := (g.pow j).mapArc_order hlr₀ rd₀ dl₀
    exact Similar.mirrorX.mapArc_order h1 h2 h3

/-- 原文真实参数 `l₀ = G - D, r₀ = G + D - 2α, apex₀ = G + D` 在 `0 < α < D < π/2` 下自动满足角序。 -/
theorem realSwitch0_angle_order {G D Al : ℝ}
    (hAl_pos : 0 < Al) (hAl_lt_D : Al < D) (hD_lt_half_pi : D < Real.pi / 2) :
    G - D < G + D - 2 * Al ∧
    G + D - 2 * Al < G + D ∧
    G + D < (G - D) + 2 * Real.pi :=
  ⟨by linarith, by linarith, by linarith⟩

/-- 中央圆标准 `CircleChart`（圆心 `0`、半径 `1`）与 `Cxt0Corner.cArc` / `zCorner` 的精确点态对齐。 -/
theorem centralCircle_atAngle_eq_cArc (F_c : CircleChart)
    (hc : F_c.center = 0) (hr : F_c.r = 1) (X u : ℝ) :
    F_c.atAngle (Real.pi / 2 - 2 * X * u) = cArc X u := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change F_c.atAngle (Real.pi / 2 - 2 * X * u) 0 = cArc X u 0
    rw [F_c.x, hc, hr]
    simp [cArc]
  · change F_c.atAngle (Real.pi / 2 - 2 * X * u) 1 = cArc X u 1
    rw [F_c.y, hc, hr]
    simp [cArc]

theorem centralCircle_atAngle_apex_eq_zCorner (F_c : CircleChart)
    (hc : F_c.center = 0) (hr : F_c.r = 1) :
    F_c.atAngle (3 * Real.pi / 2) = zCorner := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change F_c.atAngle (3 * Real.pi / 2) 0 = zCorner 0
    rw [F_c.x, hc, hr]
    have hcos : Real.cos (3 * Real.pi / 2) = 0 := by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_two]
      ring
    simp [zCorner, hcos]
  · change F_c.atAngle (3 * Real.pi / 2) 1 = zCorner 1
    rw [F_c.y, hc, hr]
    have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
    simp [zCorner, hsin]

/-- 中央圆双臂 `arcTarget` 精确等于右臂中央圆周点集及其 `mirrorX` 镜像之并。 -/
theorem centralCircle_arcTarget_eq_union (F_c : CircleChart)
    (hc : F_c.center = 0) (hr : F_c.r = 1) {X : ℝ} (hX0 : 0 < X) :
    let B_cent : Set P := insert zCorner (cArc X '' Icc 0 1)
    arcTarget F_c (Real.pi / 2 - 2 * X) (Real.pi / 2 + 2 * X) (3 * Real.pi / 2) =
      B_cent ∪ mirrorX '' B_cent := by
  intro B_cent
  have hmZ : mirrorX zCorner = zCorner := by
    apply PiLp.ext; intro i; fin_cases i <;> simp [mirrorX, zCorner]
  have hmc : ∀ u : ℝ, mirrorX (cArc X u) = F_c.atAngle (Real.pi / 2 + 2 * X * u) := by
    intro u
    apply PiLp.ext; intro i; fin_cases i
    · change -(cArc X u 0) = F_c.atAngle (Real.pi / 2 + 2 * X * u) 0
      rw [F_c.x, hc, hr]
      simp only [cArc, Matrix.cons_val_zero, PiLp.zero_apply, zero_add, one_mul,
        Real.cos_pi_div_two_sub, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
      ring
    · change cArc X u 1 = F_c.atAngle (Real.pi / 2 + 2 * X * u) 1
      rw [F_c.y, hc, hr]
      simp only [cArc, Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.zero_apply, zero_add, one_mul,
        Real.sin_pi_div_two_sub, Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]
      ring
  ext z
  simp only [arcTarget, B_cent, mem_insert_iff, mem_image, mem_union, mem_Icc]
  constructor
  · rintro (rfl | ⟨t, ⟨ht1, ht2⟩, rfl⟩)
    · left; left
      exact centralCircle_atAngle_apex_eq_zCorner F_c hc hr
    · by_cases hle : t ≤ Real.pi / 2
      · left; right
        refine ⟨(Real.pi / 2 - t) / (2 * X), ⟨?_, ?_⟩, ?_⟩
        · exact div_nonneg (by linarith) (by linarith)
        · exact (div_le_one (by linarith)).mpr (by linarith)
        · rw [← centralCircle_atAngle_eq_cArc F_c hc hr]
          congr 1
          have h2X : 2 * X ≠ 0 := by linarith
          field_simp [h2X]; ring
      · right
        refine ⟨cArc X ((t - Real.pi / 2) / (2 * X)), Or.inr ⟨(t - Real.pi / 2) / (2 * X),
          ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩, rfl⟩, ?_⟩
        rw [hmc]
        congr 1
        have h2X : 2 * X ≠ 0 := by linarith
        field_simp [h2X]; ring
  · rintro ((rfl | ⟨u, ⟨hu0, hu1⟩, rfl⟩) | ⟨w, (rfl | ⟨u, ⟨hu0, hu1⟩, rfl⟩), rfl⟩)
    · left; exact (centralCircle_atAngle_apex_eq_zCorner F_c hc hr).symm
    · right
      refine ⟨Real.pi / 2 - 2 * X * u, ⟨by nlinarith, by nlinarith⟩,
        centralCircle_atAngle_eq_cArc F_c hc hr X u⟩
    · left; rw [hmZ]; exact (centralCircle_atAngle_apex_eq_zCorner F_c hc hr).symm
    · right
      refine ⟨Real.pi / 2 + 2 * X * u, ⟨by nlinarith, by nlinarith⟩, (hmc u).symm⟩

/-- 实构型全族每个索引 `idx` 的 `arcTarget` 精确等于 `GlobalEmptyCircle` 主定理输出的边界点集。 -/
theorem realArcTarget_eq_global
    (F_c F₀ : CircleChart) (E : P) {k X l₀ r₀ apex₀ : ℝ} (hk0 : 0 < k)
    (hc : F_c.center = 0) (hr : F_c.r = 1) (hX0 : 0 < X)
    (idx : RealConfigIdx) :
    let g := realSim E k hk0
    let B_cent : Set P := insert zCorner (cArc X '' Icc 0 1)
    let B₀ : Set P := arcTarget F₀ l₀ r₀ apex₀
    arcTarget (realConfigCircle F_c F₀ g idx)
      (realArcL g X l₀ r₀ idx) (realArcR g X l₀ r₀ idx) (realArcApex g apex₀ idx) =
      match idx with
      | .center => B_cent ∪ mirrorX '' B_cent
      | .right j => simIter E k j '' B₀
      | .left j => mirrorX '' (simIter E k j '' B₀) := by
  intro g B_cent B₀
  cases idx with
  | center =>
    exact centralCircle_arcTarget_eq_union F_c hc hr hX0
  | right j =>
    dsimp [realConfigCircle, realArcL, realArcR, realArcApex, B₀]
    rw [(g.pow j).mapCircle_arcTarget F₀ l₀ r₀ apex₀]
    ext z; simp [g, realSim_pow_f]
  | left j =>
    dsimp [realConfigCircle, realArcL, realArcR, realArcApex, B₀]
    rw [Similar.mirrorX.mapCircle_arcTarget, (g.pow j).mapCircle_arcTarget]
    ext z
    simp only [mem_image, g, similar_mirrorX_f, realSim_pow_f]

/-! ## 第三部分：`GlobalEmptyCircle` → `MultiFan.SwitchFace` 自动装配与全族相容列表 -/

/-- 由全局空圆性 `CircleEmptyWithBoundary` 与单圆采样无表外点条件，自动装配 `MultiFan.SwitchFace V`。 -/
def mkDyadicSwitchFace {V : Finset P} {K : Set P}
    (F : CircleChart) {l r apex : ℝ}
    (hlr : l < r) (rd : r < apex) (dl : apex < l + 2 * Real.pi) (d : ℕ)
    (hVK : ∀ z ∈ V, z ∈ K)
    (hglobal : CircleEmptyWithBoundary F.center F.r (arcTarget F l r apex) K)
    (hsub : arcFinset F l r apex d ⊆ V)
    (honB : ∀ z ∈ V, z ∈ arcTarget F l r apex → z ∈ arcFinset F l r apex d) :
    SwitchFace V where
  chart := F
  sample := dyadicArcSample F hlr rd dl d
  empty := fun z hz => hglobal.1 z (hVK z hz)
  sub := fun i => hsub (by
    rw [← dyadicArcSample_sites_eq F hlr rd dl d]
    exact (dyadicArcSample F hlr rd dl d).pt_mem_sites i)
  on_circle := fun z hz hdist => by
    have hmem : z ∈ (dyadicArcSample F hlr rd dl d).sites := by
      rw [dyadicArcSample_sites_eq F hlr rd dl d]
      exact honB z hz (hglobal.2 z (hVK z hz) hdist)
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    exact ⟨i, hi.symm⟩

theorem mkDyadicSwitchFace_chart {V : Finset P} {K : Set P}
    (F : CircleChart) {l r apex : ℝ}
    (hlr : l < r) (rd : r < apex) (dl : apex < l + 2 * Real.pi) (d : ℕ)
    (hVK : ∀ z ∈ V, z ∈ K)
    (hglobal : CircleEmptyWithBoundary F.center F.r (arcTarget F l r apex) K)
    (hsub : arcFinset F l r apex d ⊆ V)
    (honB : ∀ z ∈ V, z ∈ arcTarget F l r apex → z ∈ arcFinset F l r apex d) :
    (mkDyadicSwitchFace F hlr rd dl d hVK hglobal hsub honB).chart = F := rfl

theorem mkDyadicSwitchFace_apex {V : Finset P} {K : Set P}
    (F : CircleChart) {l r apex : ℝ}
    (hlr : l < r) (rd : r < apex) (dl : apex < l + 2 * Real.pi) (d : ℕ)
    (hVK : ∀ z ∈ V, z ∈ K)
    (hglobal : CircleEmptyWithBoundary F.center F.r (arcTarget F l r apex) K)
    (hsub : arcFinset F l r apex d ⊆ V)
    (honB : ∀ z ∈ V, z ∈ arcTarget F l r apex → z ∈ arcFinset F l r apex d) :
    (mkDyadicSwitchFace F hlr rd dl d hVK hglobal hsub honB).sample.apex = F.atAngle apex :=
  dyadicArcSample_apex F hlr rd dl d

/-- `mkDyadicSwitchFace` 覆盖 `dyadicGrid l r d` 的全部内弧点（且均不等于 `apexIdx`）。 -/
theorem mkDyadicSwitchFace_covers_dyadicGrid {V : Finset P} {K : Set P}
    (F : CircleChart) {l r apex : ℝ}
    (hlr : l < r) (rd : r < apex) (dl : apex < l + 2 * Real.pi) (d : ℕ)
    (hVK : ∀ z ∈ V, z ∈ K)
    (hglobal : CircleEmptyWithBoundary F.center F.r (arcTarget F l r apex) K)
    (hsub : arcFinset F l r apex d ⊆ V)
    (honB : ∀ z ∈ V, z ∈ arcTarget F l r apex → z ∈ arcFinset F l r apex d) :
    let Φ := mkDyadicSwitchFace F hlr rd dl d hVK hglobal hsub honB
    ∀ s ∈ dyadicGrid l r d,
      ∃ k : Fin Φ.sample.m, k ≠ Φ.sample.apexIdx ∧ Φ.sample.pt k = F.atAngle s := by
  intro Φ s hs
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
  have hjle : j ≤ 2 ^ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  refine ⟨⟨j, by dsimp [Φ, mkDyadicSwitchFace, dyadicArcSample]; omega⟩, ?_, ?_⟩
  · intro heq
    have hval := congrArg Fin.val heq
    dsimp [Φ, mkDyadicSwitchFace, dyadicArcSample] at hval
    omega
  · change F.atAngle (if j ≤ 2 ^ d then dyadicPt l r d j else apex) = F.atAngle (dyadicPt l r d j)
    rw [ite_eq_left hjle]

/-- 实构型第 `n` 步激活的 `1 + 2 * N` 个索引列表（无重复：中央圆 + 右臂 `0..N-1` + 左臂 `0..N-1`）。 -/
def realActiveIdxs (N : ℕ) : List RealConfigIdx :=
  RealConfigIdx.center ::
    ((List.range N).map RealConfigIdx.right ++ (List.range N).map RealConfigIdx.left)

theorem realActiveIdxs_nodup (N : ℕ) : (realActiveIdxs N).Nodup := by
  unfold realActiveIdxs
  rw [List.nodup_cons]
  constructor
  · simp only [List.mem_append, List.mem_map, List.mem_range, not_or]
    constructor
    · rintro ⟨_, _, h⟩; cases h
    · rintro ⟨_, _, h⟩; cases h
  · rw [List.nodup_append]
    refine ⟨List.Nodup.map (fun _ _ h => by cases h; rfl) List.nodup_range,
            List.Nodup.map (fun _ _ h => by cases h; rfl) List.nodup_range, ?_⟩
    intro a ha b hb hab
    simp only [List.mem_map] at ha hb
    rcases ha with ⟨_, _, rfl⟩
    rcases hb with ⟨_, _, rfl⟩
    cases hab

theorem mem_realActiveIdxs_center (N : ℕ) : RealConfigIdx.center ∈ realActiveIdxs N :=
  List.mem_cons_self ..

theorem mem_realActiveIdxs_right {j N : ℕ} (hj : j < N) :
    RealConfigIdx.right j ∈ realActiveIdxs N :=
  List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))

theorem mem_realActiveIdxs_left {j N : ℕ} (hj : j < N) :
    RealConfigIdx.left j ∈ realActiveIdxs N :=
  List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))

/-- 通用引理：若索引列表 `idxs` 无重复且对应圆两两几何互异，则映射出的 `SwitchFace` 列表自动满足 `Pairwise FaceCompat`。 -/
theorem pairwise_faceCompat_of_distinct_map {V : Finset P} {ι : Type*}
    (idxs : List ι) (hnodup : idxs.Nodup) (face : ι → SwitchFace V)
    (hdist : ∀ u v : ι, u ≠ v → DistinctCircles (face u).chart (face v).chart) :
    (idxs.map face).Pairwise FaceCompat := by
  rw [List.pairwise_map]
  exact hnodup.imp (fun hne => FaceCompat.of_distinct (hdist _ _ hne))

/-! ## 第四部分：无穷多层自相似构型 `fullConfig` 的紧性与显式 `SiteApprox` 构造（不假设 `Mesh` 存在） -/

/-- 由 `IsCompact Core`、`IsCompact T0`、`0 < k < 1` 与径向上界，严格证明 `fullConfig Core T0 E k` 为紧集。 -/
theorem isCompact_fullConfig
    {Core T0 : Set P} {E : P} {k m Rmax : ℝ}
    (hCore : IsCompact Core) (hT0 : IsCompact T0)
    (hk0 : 0 < k) (hk1 : k < 1) (hm : 0 < m) (hR : 0 ≤ Rmax)
    (hT0_max : ∀ z ∈ T0, dist E z ≤ Rmax * m) :
    IsCompact (fullConfig Core T0 E k) := by
  have hcont_conjY : Continuous conjY := by
    have h0 : Continuous (fun z : P => conjY z 0) :=
      PiLp.continuous_apply 2 (fun _ => ℝ) 0
    have h1 : Continuous (fun z : P => conjY z 1) :=
      (PiLp.continuous_apply 2 (fun _ => ℝ) 1).neg
    have heq : conjY = fun z => WithLp.toLp 2 (fun i : Fin 2 => conjY z i) := by
      funext z; apply PiLp.ext; intro i; rfl
    rw [heq]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp ?_
    rw [continuous_pi_iff]
    intro i; fin_cases i
    · exact h0
    · exact h1
  have hcont_mirrorX : Continuous mirrorX := by
    have h0 : Continuous (fun z : P => mirrorX z 0) :=
      (PiLp.continuous_apply 2 (fun _ => ℝ) 0).neg
    have h1 : Continuous (fun z : P => mirrorX z 1) :=
      PiLp.continuous_apply 2 (fun _ => ℝ) 1
    have heq : mirrorX = fun z => WithLp.toLp 2 (fun i : Fin 2 => mirrorX z i) := by
      funext z; apply PiLp.ext; intro i; rfl
    rw [heq]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp ?_
    rw [continuous_pi_iff]
    intro i; fin_cases i
    · exact h0
    · exact h1
  have hcont_simStep : Continuous (simStep E k) := by
    unfold simStep
    exact continuous_const.add ((hcont_conjY.comp (continuous_id.sub continuous_const)).const_smul k)
  have hcont_simIter : ∀ j : ℕ, Continuous (simIter E k j) := fun j =>
    hcont_simStep.iterate j
  -- 先证 `U := (⋃ j : ℕ, simIter E k j '' T0) ∪ {E}` 为紧集（有限维空间中有界闭集即紧集）
  set U : Set P := (⋃ j : ℕ, simIter E k j '' T0) ∪ {E}
  have hU_bdd : Bornology.IsBounded U := by
    refine (Metric.isBounded_closedBall (x := E) (r := Rmax * m)).subset ?_
    intro z hz
    rw [Metric.mem_closedBall]
    rcases hz with hT | hE
    · obtain ⟨j, ⟨w, hw, rfl⟩⟩ := mem_iUnion.mp hT
      rw [dist_comm, simIter_dist_fix hk0.le]
      have hpow : k ^ j ≤ 1 := pow_le_one₀ hk0.le hk1.le
      calc
        k ^ j * dist E w ≤ 1 * (Rmax * m) := mul_le_mul hpow (hT0_max w hw) dist_nonneg zero_le_one
        _ = Rmax * m := one_mul _
    · rw [mem_singleton_iff] at hE; subst hE
      rw [dist_self]; positivity
  have hU_closed : IsClosed U := by
    rw [← isSeqClosed_iff_isClosed]
    intro u z hu hlim
    by_cases hfreqE : ∃ᶠ n in atTop, u n = E
    · have hzE : z = E := by
        apply eq_of_forall_dist_le
        intro ε hε
        have hev : ∀ᶠ n in atTop, dist (u n) z < ε :=
          (tendsto_iff_dist_tendsto_zero.mp hlim).eventually (gt_mem_nhds hε)
        obtain ⟨n, hn_eq, hn_lt⟩ := (hfreqE.and_eventually hev).exists
        rw [hn_eq, dist_comm] at hn_lt
        exact hn_lt.le
      rw [hzE]; exact Or.inr rfl
    · rw [Filter.not_frequently] at hfreqE
      obtain ⟨N₀, hN₀⟩ := hfreqE.exists_forall_of_atTop
      have hmemT : ∀ n ≥ N₀, ∃ j : ℕ, u n ∈ simIter E k j '' T0 := by
        intro n hn
        rcases hu n with hT | hE
        · exact mem_iUnion.mp hT
        · exact absurd (mem_singleton_iff.mp hE) (hN₀ n hn)
      by_cases hbdd_j : ∃ M : ℕ, ∀ n ≥ N₀, ∃ j < M, u n ∈ simIter E k j '' T0
      · obtain ⟨M, hM⟩ := hbdd_j
        let F : Set P := ⋃ j ∈ Finset.range M, simIter E k j '' T0
        have hF_compact : IsCompact F :=
          (Finset.range M).isCompact_biUnion fun j _ => hT0.image (hcont_simIter j)
        have hF_ev : ∀ᶠ n in atTop, u n ∈ F := by
          refine eventually_atTop.mpr ⟨N₀, fun n hn => ?_⟩
          obtain ⟨j, hj, hmem⟩ := hM n hn
          exact mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj, hmem⟩
        have hzF : z ∈ F := hF_compact.isClosed.mem_of_tendsto hlim hF_ev
        obtain ⟨j, _, hjz⟩ := mem_iUnion₂.mp hzF
        exact Or.inl (mem_iUnion.mpr ⟨j, hjz⟩)
      · -- 层号无界，故 `dist z E = 0`，从而 `z = E ∈ U`
        have hzE : z = E := by
          apply eq_of_forall_dist_le
          intro ε hε
          have hε2 : 0 < ε / 2 := half_pos hε
          have hpow_lim : Tendsto (fun j : ℕ => k ^ j * (Rmax * m)) atTop (𝓝 0) := by
            have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hk0.le hk1
            simpa using hp.mul_const (Rmax * m)
          obtain ⟨J, hJ⟩ := (hpow_lim.eventually (gt_mem_nhds hε2)).exists_forall_of_atTop
          obtain ⟨N₁, hN₁⟩ := (tendsto_iff_dist_tendsto_zero.mp hlim |>.eventually (gt_mem_nhds hε2)).exists_forall_of_atTop
          have hunbdd : ∃ n ≥ max N₀ N₁, ∀ j < J, u n ∉ simIter E k j '' T0 := by
            by_contra hall
            push Not at hall
            apply hbdd_j
            -- 对 n < max N₀ N₁ 的有限个点各取一个 j，整体取上界
            have hfin : ∀ n : ℕ, ∃ j : ℕ, n ≥ N₀ → u n ∈ simIter E k j '' T0 := by
              intro n
              by_cases hn : n ≥ N₀
              · obtain ⟨j, hj⟩ := hmemT n hn; exact ⟨j, fun _ => hj⟩
              · exact ⟨0, fun h => (hn h).elim⟩
            choose jfn hjfn using hfin
            let M := max J ((Finset.range (max N₀ N₁)).sup jfn + 1)
            refine ⟨M, fun n hn => ?_⟩
            by_cases hbig : n ≥ max N₀ N₁
            · obtain ⟨j, hjJ, hmem⟩ := hall n hbig
              exact ⟨j, lt_of_lt_of_le hjJ (le_max_left _ _), hmem⟩
            · have hlt : n < max N₀ N₁ := Nat.lt_of_not_ge hbig
              have hjle : jfn n ≤ (Finset.range (max N₀ N₁)).sup jfn :=
                Finset.le_sup (f := jfn) (Finset.mem_range.mpr hlt)
              exact ⟨jfn n, lt_of_lt_of_le (Nat.lt_succ_of_le hjle) (le_max_right _ _), hjfn n hn⟩
          obtain ⟨n, hn, hnot_small⟩ := hunbdd
          have hn0 : n ≥ N₀ := le_trans (le_max_left _ _) hn
          have hn1 : n ≥ N₁ := le_trans (le_max_right _ _) hn
          obtain ⟨j, hj_mem⟩ := hmemT n hn0
          have hj_ge : J ≤ j := by
            by_contra hlt
            exact hnot_small j (Nat.lt_of_not_ge hlt) hj_mem
          obtain ⟨w, hw, huw⟩ := hj_mem
          have hduE : dist (u n) E < ε / 2 := by
            rw [← huw, dist_comm, simIter_dist_fix hk0.le]
            have hle : k ^ j * dist E w ≤ k ^ j * (Rmax * m) :=
              mul_le_mul_of_nonneg_left (hT0_max w hw) (pow_nonneg hk0.le j)
            exact lt_of_le_of_lt hle (hJ j hj_ge)
          have hduz : dist z (u n) < ε / 2 := by
            rw [dist_comm]; exact hN₁ n hn1
          linarith [dist_triangle z (u n) E]
        rw [hzE]; exact Or.inr rfl
  have hU_compact : IsCompact U := Metric.isCompact_of_isClosed_isBounded hU_closed hU_bdd
  have hRight_compact : IsCompact (rightArm Core T0 E k) := by
    have heq : rightArm Core T0 E k = Core ∪ U := by
      unfold rightArm; simp [U]
    rw [heq]
    exact hCore.union hU_compact
  exact hRight_compact.union (hRight_compact.image hcont_mirrorX)

/-- 右臂第 `n` 步截断有限站点集（含 `A_core.sites n`、前 `depth n` 层模板相似拷贝、及极限端点 `E`）。 -/
def rightArmSites {Core T0 : Set P} (A_core : SiteApprox Core) (A_T0 : SiteApprox T0)
    (E : P) (k : ℝ) (depth : ℕ → ℕ) (subdiv : ℕ → ℕ → ℕ) (n : ℕ) : Finset P :=
  insert E (A_core.sites n ∪
    (Finset.range (depth n)).biUnion (fun j => (A_T0.sites (subdiv n j)).image (simIter E k j)))

/-- 双臂全构型第 `n` 步截断有限站点集（右臂站点集及其 `mirrorX` 镜像之并）。 -/
def fullConfigSites {Core T0 : Set P} (A_core : SiteApprox Core) (A_T0 : SiteApprox T0)
    (E : P) (k : ℝ) (depth : ℕ → ℕ) (subdiv : ℕ → ℕ → ℕ) (n : ℕ) : Finset P :=
  rightArmSites A_core A_T0 E k depth subdiv n ∪
    (rightArmSites A_core A_T0 E k depth subdiv n).image mirrorX

/-- 无穷多层自相似构型 `fullConfig Core T0 E k` 的显式纯点集逼近 `SiteApprox` 构造
    （完全独立于 `DT.Mesh`，不假设网格存在！）。
    允许任意单调趋于无穷的层数 `depth n` 和各层单调加密深度 `subdiv n j`
    （例如全层统一深度 `subdiv n j = n`，或对角化 `depth n = n / 2 + 1, subdiv n j = n - j`），
    只需存在 `minSub n → ∞` 使 `∀ n, ∀ j < depth n, minSub n ≤ subdiv n j` 且 `A_T0.err` 抗单调（或由 `sup` 控制）。 -/
def fullConfigSiteApprox
    {Core T0 : Set P} (A_core : SiteApprox Core) (A_T0 : SiteApprox T0)
    (E : P) {k m Rmax : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hT0_max : ∀ z ∈ T0, dist E z ≤ Rmax * m)
    (depth : ℕ → ℕ) (hdepth_mono : Monotone depth) (hdepth_lim : Tendsto depth atTop atTop)
    (subdiv : ℕ → ℕ → ℕ) (hsub_mono : ∀ j, Monotone (fun n => subdiv n j))
    (minSub : ℕ → ℕ) (hminSub_lim : Tendsto minSub atTop atTop)
    (hminSub_le : ∀ n, ∀ j < depth n, minSub n ≤ subdiv n j)
    (hT0_err_anti : Antitone A_T0.err) :
    SiteApprox (fullConfig Core T0 E k) where
  sites := fullConfigSites A_core A_T0 E k depth subdiv
  err := fun n => max (A_core.err n) (max (A_T0.err (minSub n)) (k ^ depth n * (Rmax * m)))
  err_nonneg := fun n => le_trans (A_core.err_nonneg n) (le_max_left _ _)
  subset := by
    have hright_sub : ∀ n, ∀ z ∈ rightArmSites A_core A_T0 E k depth subdiv n,
        z ∈ rightArm Core T0 E k := by
      intro n z hz
      unfold rightArmSites at hz
      rw [Finset.mem_insert, Finset.mem_union] at hz
      rcases hz with rfl | hcore | hT
      · exact Or.inr rfl
      · exact Or.inl (Or.inl (A_core.subset n hcore))
      · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hT
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hj
        exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, ⟨w, A_T0.subset (subdiv n j) hw, rfl⟩⟩))
    intro n z hz
    rw [Finset.mem_coe, fullConfigSites, Finset.mem_union] at hz
    rcases hz with hr | hl
    · exact Or.inl (hright_sub n z hr)
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hl
      exact Or.inr ⟨w, hright_sub n w hw, rfl⟩
  mono := by
    have hright_mono : Monotone (rightArmSites A_core A_T0 E k depth subdiv) := by
      intro a b hab z hz
      unfold rightArmSites at hz ⊢
      rw [Finset.mem_insert, Finset.mem_union] at hz ⊢
      rcases hz with rfl | hcore | hT
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (A_core.mono hab hcore))
      · obtain ⟨j, hj, hmem⟩ := Finset.mem_biUnion.mp hT
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hmem
        refine Or.inr (Or.inr (Finset.mem_biUnion.mpr ⟨j, ?_, Finset.mem_image.mpr ⟨w, ?_, rfl⟩⟩))
        · exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) (hdepth_mono hab))
        · exact A_T0.mono (hsub_mono j hab) hw
    intro a b hab
    exact Finset.union_subset_union (hright_mono hab) (Finset.image_subset_image (hright_mono hab))
  approx := by
    have hright_approx : ∀ n, ∀ z ∈ rightArm Core T0 E k,
        ∃ y ∈ rightArmSites A_core A_T0 E k depth subdiv n,
          dist z y ≤ max (A_core.err n) (max (A_T0.err (minSub n)) (k ^ depth n * (Rmax * m))) := by
      intro n z hz
      rcases hz with (hcore | hT) | hE
      · obtain ⟨y, hy, hd⟩ := A_core.approx n z hcore
        refine ⟨y, Finset.mem_insert_of_mem (Finset.mem_union_left _ hy), hd.trans (le_max_left _ _)⟩
      · obtain ⟨j, ⟨w, hw, rfl⟩⟩ := mem_iUnion.mp hT
        by_cases hj : j < depth n
        · obtain ⟨w', hw', hdw⟩ := A_T0.approx (subdiv n j) w hw
          refine ⟨simIter E k j w',
            Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨j, Finset.mem_range.mpr hj, Finset.mem_image.mpr ⟨w', hw', rfl⟩⟩)), ?_⟩
          rw [simIter_dist hk0.le]
          have hpow : k ^ j ≤ 1 := pow_le_one₀ hk0.le hk1.le
          have herr_le : A_T0.err (subdiv n j) ≤ A_T0.err (minSub n) :=
            hT0_err_anti (hminSub_le n j hj)
          have hbound : k ^ j * dist w w' ≤ A_T0.err (minSub n) := by
            calc
              k ^ j * dist w w' ≤ 1 * A_T0.err (subdiv n j) :=
                mul_le_mul hpow hdw dist_nonneg zero_le_one
              _ = A_T0.err (subdiv n j) := one_mul _
              _ ≤ A_T0.err (minSub n) := herr_le
          exact hbound.trans ((le_max_left _ _).trans (le_max_right _ _))
        · have hjge : depth n ≤ j := Nat.le_of_not_lt hj
          refine ⟨E, Finset.mem_insert_self _ _, ?_⟩
          rw [dist_comm, simIter_dist_fix hk0.le]
          have hpow : k ^ j ≤ k ^ depth n := pow_le_pow_of_le_one hk0.le hk1.le hjge
          have hbound : k ^ j * dist E w ≤ k ^ depth n * (Rmax * m) :=
            mul_le_mul hpow (hT0_max w hw) dist_nonneg (pow_nonneg hk0.le _)
          exact hbound.trans ((le_max_right _ _).trans (le_max_right _ _))
      · rw [mem_singleton_iff] at hE
        rw [hE]
        refine ⟨E, Finset.mem_insert_self _ _, ?_⟩
        rw [dist_self]
        exact le_trans (A_core.err_nonneg n) (le_max_left _ _)
    intro n z hz
    rcases hz with hr | ⟨w, hw, rfl⟩
    · obtain ⟨y, hy, hd⟩ := hright_approx n z hr
      exact ⟨y, Finset.mem_union_left _ hy, hd⟩
    · obtain ⟨y, hy, hd⟩ := hright_approx n w hw
      refine ⟨mirrorX y, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩), ?_⟩
      rwa [mirrorX_dist]
  tendsto_err := by
    have h1 : Tendsto (fun n => A_T0.err (minSub n)) atTop (𝓝 0) :=
      A_T0.tendsto_err.comp hminSub_lim
    have h2 : Tendsto (fun n => k ^ depth n * (Rmax * m)) atTop (𝓝 0) := by
      have hp : Tendsto (fun d : ℕ => k ^ d * (Rmax * m)) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hk0.le hk1).mul_const (Rmax * m)
      exact hp.comp hdepth_lim
    simpa using A_core.tendsto_err.max (h1.max h2)

theorem fullConfigSites_mem_ends {Core T0 : Set P} (A_core : SiteApprox Core) (A_T0 : SiteApprox T0)
    (E : P) (k : ℝ) (depth : ℕ → ℕ) (subdiv : ℕ → ℕ → ℕ) (n : ℕ) :
    mirrorX E ∈ fullConfigSites A_core A_T0 E k depth subdiv n ∧
    E ∈ fullConfigSites A_core A_T0 E k depth subdiv n := by
  have hE : E ∈ rightArmSites A_core A_T0 E k depth subdiv n := Finset.mem_insert_self _ _
  exact ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨E, hE, rfl⟩),
         Finset.mem_union_left _ hE⟩

/-! ## 第五部分：`DiscreteWitness`（`cxt0` 57 圆弧见证点与通用紧域 `Four`）与中央圆双臂二进网格精确对接 -/

/-- **正定理（`d ≥ 18` 精确零误差融合）**：
    `cxt0` 全部 57 个圆弧见证点在中央圆双臂二进网格 `dyadicGrid (π/2 - 2X) (π/2 + 2X) d` 上
    当 `d ≥ 18` 时 100% 精确命中（无需插入表外圆周点，自动兼容 `SwitchFace.on_circle`！）。 -/
theorem cxt0ArcPoint_mem_bilateral_dyadicArc (F_c : CircleChart)
    (hc : F_c.center = 0) (hr : F_c.r = 1) (X : ℝ) (i : Fin 57) {d : ℕ} (hd : 18 ≤ d) :
    cxt0ArcPoint X i ∈
      (dyadicGrid (Real.pi / 2 - 2 * X) (Real.pi / 2 + 2 * X) d).image F_c.atAngle := by
  have h18 : (Real.pi / 2 - 2 * X * cxt0ArcParam i) ∈
      dyadicGrid (Real.pi / 2 - 2 * X) (Real.pi / 2 + 2 * X) 18 := by
    obtain ⟨_, hhi⟩ := cxt0ArcNum17_bounds i
    have hk_lt : 2 ^ 17 - cxt0ArcNum17 i < 2 ^ 18 + 1 := by omega
    refine Finset.mem_image.mpr ⟨2 ^ 17 - cxt0ArcNum17 i, Finset.mem_range.mpr hk_lt, ?_⟩
    unfold dyadicPt cxt0ArcParam
    have hcast : ((2 ^ 17 - cxt0ArcNum17 i : ℕ) : ℝ) = (2 : ℝ) ^ 17 - (cxt0ArcNum17 i : ℝ) := by
      have hle : cxt0ArcNum17 i ≤ 2 ^ 17 := by omega
      rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat]
    rw [hcast]
    ring
  have hmem_d : (Real.pi / 2 - 2 * X * cxt0ArcParam i) ∈
      dyadicGrid (Real.pi / 2 - 2 * X) (Real.pi / 2 + 2 * X) d :=
    dyadicGrid_mono _ _ hd h18
  refine Finset.mem_image.mpr ⟨Real.pi / 2 - 2 * X * cxt0ArcParam i, hmem_d, ?_⟩
  exact centralCircle_atAngle_eq_cArc F_c hc hr X (cxt0ArcParam i)

theorem cxt0ArcFinset_subset_bilateral_arcFinset (F_c : CircleChart)
    (hc : F_c.center = 0) (hr : F_c.r = 1) (X : ℝ) {d : ℕ} (hd : 18 ≤ d) :
    cxt0ArcFinset X ⊆ arcFinset F_c (Real.pi / 2 - 2 * X) (Real.pi / 2 + 2 * X) (3 * Real.pi / 2) d := by
  intro p hp
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
  exact Finset.mem_insert_of_mem (cxt0ArcPoint_mem_bilateral_dyadicArc F_c hc hr X i hd)

/-- **必要性反例定理（`d = 17` 严格漏网）**：
    当 `0 < X ≤ 0.74` 时，`cxt0` 的第 39 号圆弧见证点（分子 `119213`，在双臂 `[π/2 - 2X, π/2 + 2X]` 上对应
    奇数分子 `11859 / 2^18`）**严格不属于**深度 `d = 17` 的双臂中央圆 `arcFinset`！
    因此若双臂网格深度仅取 `17` 且将 `cxt0ArcFinset` 加入站点集，将产生圆周表外点而破坏 `SwitchFace.on_circle`；
    深度阈值必须满足 `d ≥ 18`。 -/
theorem cxt0_idx39_not_in_bilateral_arcFinset_17 (F_c : CircleChart)
    (hc : F_c.center = 0) (hr : F_c.r = 1) {X : ℝ} (hX0 : 0 < X) (hXhi : X ≤ 0.74) :
    cxt0ArcPoint X ⟨39, by omega⟩ ∉
      arcFinset F_c (Real.pi / 2 - 2 * X) (Real.pi / 2 + 2 * X) (3 * Real.pi / 2) 17 := by
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hnum : cxt0ArcNum17 ⟨39, by omega⟩ = 119213 := by decide
  have hparam : cxt0ArcParam ⟨39, by omega⟩ = (119213 : ℝ) / (2 : ℝ) ^ 17 := by
    unfold cxt0ArcParam; rw [hnum]; norm_num
  have hpt : cxt0ArcPoint X ⟨39, by omega⟩ =
      F_c.atAngle (Real.pi / 2 - 2 * X * ((119213 : ℝ) / (2 : ℝ) ^ 17)) := by
    unfold cxt0ArcPoint
    rw [hparam, centralCircle_atAngle_eq_cArc F_c hc hr]
  intro hmem
  rw [arcFinset, Finset.mem_insert] at hmem
  rcases hmem with hapex | hgrid
  · rw [hpt] at hapex
    have hlt1 : Real.pi / 2 - 2 * X * ((119213 : ℝ) / (2 : ℝ) ^ 17) < 3 * Real.pi / 2 := by nlinarith
    have hlt2 : 3 * Real.pi / 2 < (Real.pi / 2 - 2 * X * ((119213 : ℝ) / (2 : ℝ) ^ 17)) + 2 * Real.pi := by
      nlinarith
    exact F_c.atAngle_ne_of_lt hlt1 hlt2 hapex
  · obtain ⟨s, hs, hseq⟩ := Finset.mem_image.mp hgrid
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs
    have hkle : k ≤ 2 ^ 17 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hpt] at hseq
    set θ₁ : ℝ := dyadicPt (Real.pi / 2 - 2 * X) (Real.pi / 2 + 2 * X) 17 k
    set θ₂ : ℝ := Real.pi / 2 - 2 * X * ((119213 : ℝ) / (2 : ℝ) ^ 17)
    have hθ₁_mem : θ₁ ∈ Icc (Real.pi / 2 - 2 * X) (Real.pi / 2 + 2 * X) :=
      dyadicGrid_subset_Icc (by linarith) 17 (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
    have hθ₂_mem : θ₂ ∈ Icc (Real.pi / 2 - 2 * X) (Real.pi / 2 + 2 * X) := by
      dsimp only [θ₂]
      constructor <;> nlinarith
    have hspan : (Real.pi / 2 + 2 * X) - (Real.pi / 2 - 2 * X) < 2 * Real.pi := by linarith
    have hθ_eq : θ₁ = θ₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact F_c.atAngle_ne_of_lt hlt (by linarith [hθ₁_mem.1, hθ₂_mem.2]) hseq
      · exact F_c.atAngle_ne_of_lt hgt (by linarith [hθ₂_mem.1, hθ₁_mem.2]) hseq.symm
    -- 解出 2 * k = 2^17 - 119213 = 11859，奇偶矛盾！
    have h4X : (4 * X) ≠ 0 := by linarith
    have heq_real : (2 * k : ℝ) = (11859 : ℝ) := by
      have h1 : θ₁ - (Real.pi / 2 - 2 * X) = θ₂ - (Real.pi / 2 - 2 * X) := by rw [hθ_eq]
      dsimp only [θ₁, θ₂, dyadicPt] at h1
      have h2 : ((k : ℝ) / (2 : ℝ) ^ 17) * (4 * X) = ((11859 : ℝ) / (2 : ℝ) ^ 18) * (4 * X) := by
        linarith
      have h3 : (k : ℝ) / (2 : ℝ) ^ 17 = (11859 : ℝ) / (2 : ℝ) ^ 18 :=
        mul_right_cancel₀ h4X h2
      linarith
    have heq_nat : 2 * k = 11859 := by exact_mod_cast heq_real
    omega

/-- 将 `DiscreteWitness` 的 `cxt0` 57 圆弧点精确二进排边桥接至任意含双臂中央圆网格 `d ≥ 18` 的合法 `Mesh` `T`！ -/
theorem cxt0_57_not_edge_of_bilateral_arcFinset
    (F_c : CircleChart) (hc : F_c.center = 0) (hr : F_c.r = 1)
    {T : Mesh} {V : P} {X u t : ℝ} (i : Fin 57) {d : ℕ} (hd : 18 ≤ d)
    (hsub : arcFinset F_c (Real.pi / 2 - 2 * X) (Real.pi / 2 + 2 * X) (3 * Real.pi / 2) d ⊆ T.sites)
    (ht : 0 < t) (hdot : 0 < ⟪cCorner X, V⟫)
    (hleft : 0 < turn (cArc X u) (cCorner X + t • V) (cxt0ArcPoint X i))
    (hright : turn (cArc X u) (cCorner X + t • V) zCorner < 0)
    (horient : turn (cArc X u) (cxt0ArcPoint X i) zCorner < 0) :
    ¬ T.edge (cArc X u) (cCorner X + t • V) := by
  have haK : cArc X (cxt0ArcParam i) ∈ (T.sites : Set P) := by
    have h57 := cxt0ArcFinset_subset_bilateral_arcFinset F_c hc hr X hd
    have hmem : cxt0ArcPoint X i ∈ cxt0ArcFinset X := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    exact Finset.mem_coe.mpr (hsub (h57 hmem))
  have hzK : zCorner ∈ (T.sites : Set P) := by
    rw [← centralCircle_atAngle_apex_eq_zCorner F_c hc hr]
    exact Finset.mem_coe.mpr (hsub (Finset.mem_insert_self _ _))
  exact not_edge_of_four_sites (cxt0_unit_circle_four haK hzK ht hdot hleft hright horient)

/-- 通用紧域 `DiscreteWitness` 排边定理桥接至 `MultiFan.retriangulateSeq`：
    在任意 `Sample T K` 下，经任意相容列表重剖分后的**同一网格序列 `T' := retriangulateSeq T L`**
    自动继承全部紧域统一离散 `Four` 排边 `¬ (T' n).edge p' q'`。 -/
theorem retriangulateSeq_compact_uniform_not_edge {Θ : Type*} [TopologicalSpace Θ]
    {D : Set Θ} (hD : IsCompact D)
    {P₁ P₂ : Θ → P} (hP₁ : ContinuousOn P₁ D) (hP₂ : ContinuousOn P₂ D)
    {T : ℕ → Mesh} {K : Set P} (hsamp : Sample T K)
    (L : ∀ n, List (SwitchFace (T n).sites))
    (hfour : ∀ θ ∈ D, Four K (P₁ θ) (P₂ θ)) :
    ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ θ ∈ D, ∀ p' q' : P,
      dist p' (P₁ θ) < δ → dist q' (P₂ θ) < δ →
      ¬ (retriangulateSeq T L n).edge p' q' := by
  have hsamp' : Sample (retriangulateSeq T L) K := retriangulateSeq_sample L hsamp
  obtain ⟨δ, hδ, N, hN⟩ := compact_uniform_four_of_sample hD hP₁ hP₂ hsamp' hfour
  exact ⟨δ, hδ, N, fun n hn θ hθ p' q' hdp hdq =>
    not_edge_of_four_sites (hN n hn θ hθ p' q' hdp hdq)⟩

/-- 将 `cxt0` 保圆紧域统一离散化（含触碰 `v = 0` 的 42 个底边盒）直接落到同一 `T'` 的排边。 -/
theorem retriangulateSeq_cxt0_57_on_circle_uniform_not_edge {ι : Type*} {I : Finset ι}
    {D : ι → Set (ℝ × ℝ)} (hD : ∀ k ∈ I, IsCompact (D k))
    {X : ℝ} {γ : ℝ → P}
    (hγ : ∀ k ∈ I, ContinuousOn (fun uv : ℝ × ℝ => γ uv.2) (D k))
    (idx : ι → Fin 57)
    (hturn : ∀ k ∈ I, ∀ uv ∈ D k,
      UnitCircleTurnWitness (cArc X uv.1) (γ uv.2) (cxt0ArcPoint X (idx k)) zCorner)
    {T : ℕ → Mesh} (L : ∀ n, List (SwitchFace (T n).sites))
    {arcSites : ℕ → Finset P} {ε : ℕ → ℝ}
    (hsub : ∀ n, insert zCorner (arcSites n) ⊆ (T n).sites)
    (hon_circ : ∀ n, ∀ a' ∈ arcSites n, ‖a'‖ ^ 2 = 1)
    (happrox : ∀ n, ∀ i : Fin 57, ∃ a' ∈ arcSites n, dist a' (cxt0ArcPoint X i) ≤ ε n)
    (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k ∈ I, ∀ uv ∈ D k, 1 < ‖γ uv.2‖ ^ 2 →
      ¬ (retriangulateSeq T L n).edge (cArc X uv.1) (γ uv.2) := by
  obtain ⟨N, hN⟩ := cxt0_57_on_circle_uniform_four hD hγ idx hturn hon_circ happrox hε
  refine ⟨N, fun n hn k hk uv huv hq_out => ?_⟩
  have hfour_sub := hN n hn k hk uv huv hq_out
  rcases hfour_sub with ⟨a, ha, b, hb, h1, h2, h3⟩
  have ha' : a ∈ ((retriangulateSeq T L n).sites : Set P) := by
    rw [retriangulateSeq_sites]; exact Finset.mem_coe.mpr (hsub n (Finset.mem_coe.mp ha))
  have hb' : b ∈ ((retriangulateSeq T L n).sites : Set P) := by
    rw [retriangulateSeq_sites]; exact Finset.mem_coe.mpr (hsub n (Finset.mem_coe.mp hb))
  exact not_edge_of_four_sites ⟨a, ha', b, hb', h1, h2, h3⟩

/-! ## 第六部分：联合总装主定理（同一 `T'` 的 `Spokes`、`Barrier`、`Center`、`Sample` 与离散 `Four` 排边） -/

/-- **核心接口打包（真实双臂换向圆族全套显式条件）**：
    精确汇集 `GlobalEmptyCircle`、`MultiFan` 与 `DiscreteWitness` 在真实构型上所需的全部显式条件
    （**绝不假设目标 `DT.Mesh` 存在，也绝不把全局空圆性或 `Spokes` 当作前提**）。 -/
structure RealConfigJointData where
  Core : Set P
  T0 : Set P
  E : P
  k : ℝ
  m : ℝ
  F_c : CircleChart
  F₀ : CircleChart
  X : ℝ
  l₀ : ℝ
  r₀ : ℝ
  apex₀ : ℝ
  -- 1. 参数区间与几何原点/右半平面条件（Arb 认证，Lean 纯代数推演 7 条尾界）
  hk_lo : 0.036 < k
  hk_hi : k < 0.038
  hm_lo : 0.000758 < m
  hm_hi : m < 0.000759
  hEx : 1.06 < E 0
  hEnorm : 1.066 < ‖E‖
  hdiff : 1.80 * m < dist E F₀.center - F₀.r
  hsum : dist E F₀.center + F₀.r < 1562 * m
  hmirrorE : 0.99 < dist F₀.center (mirrorX E) - F₀.r
  hc_center : F_c.center = 0
  hc_r : F_c.r = 1
  hO0_pos : 0 < F₀.center 0
  -- 2. 角度序条件（例如 `0 < X < π/2` 与 `0 < α < D < π/2`）
  hX_pos : 0 < X
  hX_width : 2 * X < Real.pi
  hlr₀ : l₀ < r₀
  hrd₀ : r₀ < apex₀
  hdl₀ : apex₀ < l₀ + 2 * Real.pi
  -- 3. `GlobalEmptyCircle` 环界与右半平面前提
  hT0_min : ∀ z ∈ T0, (1.35 : ℝ) * m ≤ dist E z
  hT0_max : ∀ z ∈ T0, dist E z ≤ (987 : ℝ) * m
  hCore_min : ∀ z ∈ Core, (33.4 : ℝ) * m ≤ dist E z
  hCore_x : ∀ z ∈ Core, 0 ≤ z 0
  hT0_x : ∀ z ∈ T0, 0 ≤ z 0
  -- 4. `GlobalEmptyCircle` 有限非尾窗口（中央圆 2 项 + 换向圆 7 项，不假设全局空性！）
  hcent_Core : CircleEmptyWithBoundary 0 1 (insert zCorner (cArc X '' Icc 0 1)) Core
  hcent_T0 : ∀ z ∈ T0, 1 < dist (0 : P) z
  h0_Core : CircleEmptyWithBoundary F₀.center F₀.r (arcTarget F₀ l₀ r₀ apex₀) Core
  h0_MCore : ∀ z ∈ mirrorX '' Core, F₀.r < dist F₀.center z
  h0_T0 : CircleEmptyWithBoundary F₀.center F₀.r (arcTarget F₀ l₀ r₀ apex₀) T0
  h0_T1 : ∀ z ∈ T0, F₀.r < dist F₀.center (simIter E k 1 z)
  h1_Core : CircleEmptyWithBoundary (simIter E k 1 F₀.center) (k ^ 1 * F₀.r)
    (simIter E k 1 '' arcTarget F₀ l₀ r₀ apex₀) Core
  h1_T0 : CircleEmptyWithBoundary (simIter E k 1 F₀.center) (k ^ 1 * F₀.r)
    (simIter E k 1 '' arcTarget F₀ l₀ r₀ apex₀) T0
  h2_T0 : CircleEmptyWithBoundary (simIter E k 2 F₀.center) (k ^ 2 * F₀.r)
    (simIter E k 2 '' arcTarget F₀ l₀ r₀ apex₀) T0

namespace RealConfigJointData

theorem hk0 (D : RealConfigJointData) : 0 < D.k := by linarith [D.hk_lo]
theorem hk1 (D : RealConfigJointData) : D.k < 1 := by linarith [D.hk_hi]
theorem hm0 (D : RealConfigJointData) : 0 < D.m := by linarith [D.hm_lo]
def g (D : RealConfigJointData) : Similar := realSim D.E D.k D.hk0
def K (D : RealConfigJointData) : Set P := fullConfig D.Core D.T0 D.E D.k
def F (D : RealConfigJointData) (idx : RealConfigIdx) : CircleChart :=
  realConfigCircle D.F_c D.F₀ D.g idx
def l (D : RealConfigJointData) (idx : RealConfigIdx) : ℝ :=
  realArcL D.g D.X D.l₀ D.r₀ idx
def r (D : RealConfigJointData) (idx : RealConfigIdx) : ℝ :=
  realArcR D.g D.X D.l₀ D.r₀ idx
def apex (D : RealConfigJointData) (idx : RealConfigIdx) : ℝ :=
  realArcApex D.g D.apex₀ idx

/-- 从 `RealConfigJointData` 自动导出全族每个换向圆的全局空圆与精确圆周边界刻画！ -/
theorem global_empty_all (D : RealConfigJointData) (idx : RealConfigIdx) :
    CircleEmptyWithBoundary (D.F idx).center (D.F idx).r
      (arcTarget (D.F idx) (D.l idx) (D.r idx) (D.apex idx)) D.K := by
  have hineqs := concrete_param_tail_ineqs D.hk_lo D.hk_hi D.hm_lo D.hm_hi
    D.hEx D.hEnorm D.hdiff D.hsum D.hmirrorE
  have hB := realArcTarget_eq_global D.F_c D.F₀ D.E (l₀ := D.l₀) (r₀ := D.r₀) (apex₀ := D.apex₀)
    D.hk0 D.hc_center D.hc_r D.hX_pos idx
  have hsw := global_empty_all_switches D.hk0 D.hk1 D.hm0 D.F₀.pos (by norm_num : (0 : ℝ) ≤ 987)
    D.hT0_min D.hT0_max D.hCore_min D.hCore_x D.hT0_x
    hineqs.1 hineqs.2.1 hineqs.2.2.1 hineqs.2.2.2.2.1 hineqs.2.2.2.2.2.1 hineqs.2.2.2.2.2.2
    D.h0_Core D.h0_MCore D.h0_T0 D.h0_T1 D.h1_Core D.h1_T0 D.h2_T0
  cases idx with
  | center =>
    have hBc := centralCircle_arcTarget_eq_union D.F_c D.hc_center D.hc_r D.hX_pos
    change CircleEmptyWithBoundary D.F_c.center D.F_c.r
      (arcTarget D.F_c (Real.pi / 2 - 2 * D.X) (Real.pi / 2 + 2 * D.X) (3 * Real.pi / 2)) D.K
    rw [D.hc_center, D.hc_r, hBc]
    exact global_empty_central D.hk0 D.hk1 D.hm0 (by norm_num : (0 : ℝ) ≤ 987)
      D.hT0_max hineqs.2.2.2.1 D.hcent_Core D.hcent_T0
  | right j =>
    dsimp only [F, l, r, apex, g]
    dsimp only at hB
    rw [hB]
    have hc : (realConfigCircle D.F_c D.F₀ (realSim D.E D.k D.hk0) (.right j)).center =
        simIter D.E D.k j D.F₀.center :=
      realConfigCircle_center_right D.F_c D.F₀ D.E D.hk0 j
    have hr : (realConfigCircle D.F_c D.F₀ (realSim D.E D.k D.hk0) (.right j)).r = D.k ^ j * D.F₀.r :=
      realConfigCircle_r_right D.F_c D.F₀ D.E D.hk0 j
    rw [hc, hr]
    exact hsw.1 j
  | left j =>
    dsimp only [F, l, r, apex, g]
    dsimp only at hB
    rw [hB]
    have hc : (realConfigCircle D.F_c D.F₀ (realSim D.E D.k D.hk0) (.left j)).center =
        mirrorX (simIter D.E D.k j D.F₀.center) :=
      realConfigCircle_center_left D.F_c D.F₀ D.E D.hk0 j
    have hr : (realConfigCircle D.F_c D.F₀ (realSim D.E D.k D.hk0) (.left j)).r = D.k ^ j * D.F₀.r :=
      realConfigCircle_r_left D.F_c D.F₀ D.E D.hk0 j
    rw [hc, hr]
    exact hsw.2 j

/-- 从 `RealConfigJointData` 自动导出全族两两几何互异。 -/
theorem distinct_all (D : RealConfigJointData) {u v : RealConfigIdx} (huv : u ≠ v) :
    DistinctCircles (D.F u) (D.F v) :=
  realConfigCircle_distinct_of_concrete_params D.F_c D.F₀
    D.hk_lo D.hk_hi D.hm_lo D.hm_hi D.hEx D.hEnorm D.hdiff D.hsum D.hmirrorE
    (by simp [D.hc_center]) D.hO0_pos huv

/-- 第 `n` 步按需构造单个激活换向圆的 `SwitchFace (V n)`。 -/
def mkFace (D : RealConfigJointData) {V : Finset P} (idx : RealConfigIdx) (d : ℕ)
    (hVK : ∀ z ∈ V, z ∈ D.K)
    (hsub : arcFinset (D.F idx) (D.l idx) (D.r idx) (D.apex idx) d ⊆ V)
    (honB : ∀ z ∈ V, z ∈ arcTarget (D.F idx) (D.l idx) (D.r idx) (D.apex idx) →
      z ∈ arcFinset (D.F idx) (D.l idx) (D.r idx) (D.apex idx) d) :
    SwitchFace V :=
  let hord := realArc_order D.g D.hX_pos D.hX_width D.hlr₀ D.hrd₀ D.hdl₀ idx
  mkDyadicSwitchFace (D.F idx) hord.1 hord.2.1 hord.2.2 d hVK (D.global_empty_all idx) hsub honB

/-- 第 `n` 步激活的 `1 + 2 * depth n` 个换向圆面列表 `L n`（只需提供各激活圆的采样包含与无表外圆周点条件）。 -/
def activeFaceList (D : RealConfigJointData) {V : Finset P}
    (N : ℕ) (gridDepth : RealConfigIdx → ℕ)
    (hVK : ∀ z ∈ V, z ∈ D.K)
    (hsub : ∀ idx ∈ realActiveIdxs N,
      arcFinset (D.F idx) (D.l idx) (D.r idx) (D.apex idx) (gridDepth idx) ⊆ V)
    (honB : ∀ idx ∈ realActiveIdxs N,
      ∀ z ∈ V, z ∈ arcTarget (D.F idx) (D.l idx) (D.r idx) (D.apex idx) →
        z ∈ arcFinset (D.F idx) (D.l idx) (D.r idx) (D.apex idx) (gridDepth idx)) :
    List (SwitchFace V) :=
  (realActiveIdxs N).attach.map fun ⟨idx, hmem⟩ =>
    D.mkFace idx (gridDepth idx) hVK (hsub idx hmem) (honB idx hmem)

/-- **自动多圆相容定理**：第 `n` 步激活列表 `activeFaceList` 无需额外手写相容假设，
    自动满足 `Pairwise FaceCompat`！ -/
theorem activeFaceList_pairwise_compat (D : RealConfigJointData) {V : Finset P}
    (N : ℕ) (gridDepth : RealConfigIdx → ℕ)
    (hVK : ∀ z ∈ V, z ∈ D.K)
    (hsub : ∀ idx ∈ realActiveIdxs N,
      arcFinset (D.F idx) (D.l idx) (D.r idx) (D.apex idx) (gridDepth idx) ⊆ V)
    (honB : ∀ idx ∈ realActiveIdxs N,
      ∀ z ∈ V, z ∈ arcTarget (D.F idx) (D.l idx) (D.r idx) (D.apex idx) →
        z ∈ arcFinset (D.F idx) (D.l idx) (D.r idx) (D.apex idx) (gridDepth idx)) :
    (D.activeFaceList N gridDepth hVK hsub honB).Pairwise FaceCompat := by
  unfold activeFaceList
  refine pairwise_faceCompat_of_distinct_map (realActiveIdxs N).attach
    (List.nodup_attach.mpr (realActiveIdxs_nodup N)) _ ?_
  intro u v huv
  have hne : u.val ≠ v.val := fun e => huv (Subtype.ext e)
  exact D.distinct_all hne

/-- **联合总装主定理（同一 `T'` 的 `Spokes`、`Barrier`、`Sample`、`ends` 与 `DiscreteWitness` 排边）**：
    给定：
    - `RealConfigJointData` 的显式参数与有限窗口条件；
    - 显式 `A_core : SiteApprox D.Core`、`A_T0 : SiteApprox D.T0` 构造出的 `A_full := fullConfigSiteApprox ...`；
    - 激活层数 `depth n → ∞` 与每圆二进加密深度 `gridDepth n idx → ∞`（且激活圆在 `A_full.sites n` 上无表外圆周点）；
    - **未证前提（显式作为输入，绝不声称存在！）**：任意一个初始合法实现 `R : DelaunayRealization D.K A_full`
      （完全不假设 `R.mesh` 含任何扇形目标边！）。
    则存在**同一个合法重剖分网格序列 `T' : ℕ → Mesh`**，同时严格满足：
    1. 站点守恒与归属：`∀ n, (T' n).sites = A_full.sites n` 且 `∀ n, ∀ z ∈ (T' n).sites, z ∈ D.K`；
    2. 端点锚定：`∀ n, mirrorX D.E ∈ (T' n).sites ∧ D.E ∈ (T' n).sites`；
    3. 全局稠密采样：`Sample T' D.K`；
    4. **全族 `RealConfigIdx`（中央圆 + 右臂无穷层 + 左臂无穷层）同时拥有 `DT.Spokes`**；
    5. **全族同弧 `Barrier` 与跨辐条 `Barrier`**；
    6. **中央圆 `cxt0` 57 点零误差有限层排边**：当 `gridDepth n .center ≥ 18` 后自动覆盖全部 57 点与 `zCorner`；
    7. **通用紧域 `DiscreteWitness` 排边**：对任意紧参数域上处处满足 `Four D.K` 的连续曲线对，
       在同一 `T'` 上存在统一 `δ > 0` 与 `N` 使 `¬ (T' n).edge p' q'`！ -/
theorem joint_real_config_spokes_sample_and_witness
    (D : RealConfigJointData)
    (A_core : SiteApprox D.Core) (A_T0 : SiteApprox D.T0)
    (depth : ℕ → ℕ) (hdepth_mono : Monotone depth) (hdepth_lim : Tendsto depth atTop atTop)
    (subdiv : ℕ → ℕ → ℕ) (hsub_mono : ∀ j, Monotone (fun n => subdiv n j))
    (minSub : ℕ → ℕ) (hminSub_lim : Tendsto minSub atTop atTop)
    (hminSub_le : ∀ n, ∀ j < depth n, minSub n ≤ subdiv n j)
    (hT0_err_anti : Antitone A_T0.err)
    (gridDepth : ℕ → RealConfigIdx → ℕ)
    (hgrid_lim : ∀ idx : RealConfigIdx, Tendsto (fun n => gridDepth n idx) atTop atTop)
    (R : DelaunayRealization D.K
      (fullConfigSiteApprox A_core A_T0 D.E D.hk0 D.hk1
        D.hT0_max depth hdepth_mono hdepth_lim subdiv hsub_mono minSub hminSub_lim hminSub_le hT0_err_anti))
    (harc_sub : ∀ n, ∀ idx ∈ realActiveIdxs (depth n),
      arcFinset (D.F idx) (D.l idx) (D.r idx) (D.apex idx) (gridDepth n idx) ⊆ (R.mesh n).sites)
    (harc_onB : ∀ n, ∀ idx ∈ realActiveIdxs (depth n),
      ∀ z ∈ (R.mesh n).sites, z ∈ arcTarget (D.F idx) (D.l idx) (D.r idx) (D.apex idx) →
        z ∈ arcFinset (D.F idx) (D.l idx) (D.r idx) (D.apex idx) (gridDepth n idx)) :
    let A_full := fullConfigSiteApprox A_core A_T0 D.E D.hk0 D.hk1
      D.hT0_max depth hdepth_mono hdepth_lim subdiv hsub_mono minSub hminSub_lim hminSub_le hT0_err_anti
    let L : ∀ n, List (SwitchFace (R.mesh n).sites) := fun n =>
      D.activeFaceList (depth n) (gridDepth n) (R.sub n) (harc_sub n) (harc_onB n)
    let T' : ℕ → Mesh := retriangulateSeq R.mesh L
    (∀ n, (T' n).sites = A_full.sites n) ∧
    (∀ n, ∀ z ∈ (T' n).sites, z ∈ D.K) ∧
    (∀ n, mirrorX D.E ∈ (T' n).sites ∧ D.E ∈ (T' n).sites) ∧
    Sample T' D.K ∧
    (∀ idx : RealConfigIdx, Spokes T' (D.F idx) (D.l idx) (D.r idx) (D.apex idx)) ∧
    (∀ idx : RealConfigIdx, ∀ a c : ℝ,
      a ∈ Icc (D.l idx) (D.r idx) → c ∈ Icc (D.l idx) (D.r idx) → a ≠ c →
      Barrier T' ((D.F idx).atAngle a) ((D.F idx).atAngle c)) ∧
    (∀ idx : RealConfigIdx, ∀ t ∈ Ioo (D.l idx) (D.r idx), ∀ p q : P,
      Crosses p q ((D.F idx).atAngle (D.apex idx)) ((D.F idx).atAngle t) → Barrier T' p q) ∧
    (∃ N_c : ℕ, ∀ n ≥ N_c,
      cxt0ArcFinset D.X ⊆ (T' n).sites ∧ zCorner ∈ (T' n).sites) ∧
    (∀ {Θ : Type} [TopologicalSpace Θ] {Dom : Set Θ}, IsCompact Dom →
      ∀ {P₁ P₂ : Θ → P}, ContinuousOn P₁ Dom → ContinuousOn P₂ Dom →
      (∀ θ ∈ Dom, Four D.K (P₁ θ) (P₂ θ)) →
      ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ θ ∈ Dom, ∀ p' q' : P,
        dist p' (P₁ θ) < δ → dist q' (P₂ θ) < δ → ¬ (T' n).edge p' q') := by
  intro A_full L T'
  have hpw : ∀ n, (L n).Pairwise FaceCompat := fun n =>
    D.activeFaceList_pairwise_compat (depth n) (gridDepth n) (R.sub n) (harc_sub n) (harc_onB n)
  have hsites : ∀ n, (T' n).sites = A_full.sites n := fun n => by
    rw [retriangulateSeq_sites, R.sites_eq n]
  have hsubK : ∀ n, ∀ z ∈ (T' n).sites, z ∈ D.K := fun n z hz => by
    rw [retriangulateSeq_sites] at hz; exact R.sub n z hz
  have hends : ∀ n, mirrorX D.E ∈ (T' n).sites ∧ D.E ∈ (T' n).sites := fun n => by
    rw [hsites n]
    exact fullConfigSites_mem_ends A_core A_T0 D.E D.k depth subdiv n
  have hsamp' : Sample T' D.K := retriangulateSeq_sample L R.sample
  have hspokes : ∀ idx : RealConfigIdx, Spokes T' (D.F idx) (D.l idx) (D.r idx) (D.apex idx) := by
    intro idx
    have hord := realArc_order D.g D.hX_pos D.hX_width D.hlr₀ D.hrd₀ D.hdl₀ idx
    refine spokes_of_eventually_dyadicGrid hord.1.le (hgrid_lim idx) ?_
    have hev_mem : ∀ᶠ n in atTop, idx ∈ realActiveIdxs (depth n) := by
      cases idx with
      | center => exact Eventually.of_forall fun n => mem_realActiveIdxs_center (depth n)
      | right j =>
        exact (hdepth_lim.eventually (eventually_gt_atTop j)).mono fun n hn =>
          mem_realActiveIdxs_right hn
      | left j =>
        exact (hdepth_lim.eventually (eventually_gt_atTop j)).mono fun n hn =>
          mem_realActiveIdxs_left hn
    filter_upwards [hev_mem] with n hmem
    intro s hs _
    let Φ : SwitchFace (R.mesh n).sites :=
      D.mkFace idx (gridDepth n idx) (R.sub n) (harc_sub n idx hmem) (harc_onB n idx hmem)
    have hΦ_mem : Φ ∈ L n :=
      List.mem_map.mpr ⟨⟨idx, hmem⟩, List.mem_attach _ _, rfl⟩
    obtain ⟨k, hk_ne, hk_pt⟩ :=
      mkDyadicSwitchFace_covers_dyadicGrid (D.F idx) hord.1 hord.2.1 hord.2.2 (gridDepth n idx)
        (R.sub n) (D.global_empty_all idx) (harc_sub n idx hmem) (harc_onB n idx hmem) s hs
    have hsp := retriangulateList_spoke (R.mesh n) rfl (L n) (hpw n) hΦ_mem hk_ne
    have hapex : Φ.sample.apex = (D.F idx).atAngle (D.apex idx) :=
      mkDyadicSwitchFace_apex (D.F idx) hord.1 hord.2.1 hord.2.2 (gridDepth n idx)
        (R.sub n) (D.global_empty_all idx) (harc_sub n idx hmem) (harc_onB n idx hmem)
    change (retriangulateList (R.mesh n) rfl (L n)).edge ((D.F idx).atAngle (D.apex idx)) ((D.F idx).atAngle s)
    rw [← hapex, ← hk_pt]
    exact hsp
  have hbar_arc : ∀ idx : RealConfigIdx, ∀ a c : ℝ,
      a ∈ Icc (D.l idx) (D.r idx) → c ∈ Icc (D.l idx) (D.r idx) → a ≠ c →
      Barrier T' ((D.F idx).atAngle a) ((D.F idx).atAngle c) := by
    intro idx a c ha hc hne
    have hord := realArc_order D.g D.hX_pos D.hX_width D.hlr₀ D.hrd₀ D.hdl₀ idx
    exact fan_pair (hspokes idx) hord.2.1 hord.2.2 ha hc hne
  have hbar_cross : ∀ idx : RealConfigIdx, ∀ t ∈ Ioo (D.l idx) (D.r idx), ∀ p q : P,
      Crosses p q ((D.F idx).atAngle (D.apex idx)) ((D.F idx).atAngle t) → Barrier T' p q := by
    intro idx t ht p q hcross
    let Rel : P → P → Prop := fun u v => u = (D.F idx).atAngle (D.apex idx) ∧ v = (D.F idx).atAngle t
    refine block_barrier (F := Rel) ?_ ⟨_, _, ⟨rfl, rfl⟩, hcross⟩
    rintro a b ⟨rfl, rfl⟩
    exact hspokes idx t ht
  have hcxt0_ev : ∃ N_c : ℕ, ∀ n ≥ N_c,
      cxt0ArcFinset D.X ⊆ (T' n).sites ∧ zCorner ∈ (T' n).sites := by
    obtain ⟨N_c, hNc⟩ := ((hgrid_lim .center).eventually (eventually_ge_atTop 18)).exists_forall_of_atTop
    refine ⟨N_c, fun n hn => ?_⟩
    have hsub_c := harc_sub n .center (mem_realActiveIdxs_center (depth n))
    rw [retriangulateSeq_sites]
    constructor
    · exact (cxt0ArcFinset_subset_bilateral_arcFinset D.F_c D.hc_center D.hc_r D.X (hNc n hn)).trans hsub_c
    · rw [← centralCircle_atAngle_apex_eq_zCorner D.F_c D.hc_center D.hc_r]
      exact hsub_c (Finset.mem_insert_self _ _)
  refine ⟨hsites, hsubK, hends, hsamp', hspokes, hbar_arc, hbar_cross, hcxt0_ev, ?_⟩
  intro Θ _ Dom hDom P₁ P₂ hP₁ hP₂ hfour
  exact retriangulateSeq_compact_uniform_not_edge hDom hP₁ hP₂ R.sample L hfour

/-- 在同一重剖分网格序列 `T'` 上直接构造 `Arms.Center T' D.K`（无需初始网格已有中央辐条）。 -/
def mkJointCenter
    (D : RealConfigJointData)
    (A_core : SiteApprox D.Core) (A_T0 : SiteApprox D.T0)
    (depth : ℕ → ℕ) (hdepth_mono : Monotone depth) (hdepth_lim : Tendsto depth atTop atTop)
    (subdiv : ℕ → ℕ → ℕ) (hsub_mono : ∀ j, Monotone (fun n => subdiv n j))
    (minSub : ℕ → ℕ) (hminSub_lim : Tendsto minSub atTop atTop)
    (hminSub_le : ∀ n, ∀ j < depth n, minSub n ≤ subdiv n j)
    (hT0_err_anti : Antitone A_T0.err)
    (gridDepth : ℕ → RealConfigIdx → ℕ)
    (hgrid_lim : ∀ idx : RealConfigIdx, Tendsto (fun n => gridDepth n idx) atTop atTop)
    (R : DelaunayRealization D.K
      (fullConfigSiteApprox A_core A_T0 D.E D.hk0 D.hk1
        D.hT0_max depth hdepth_mono hdepth_lim subdiv hsub_mono minSub hminSub_lim hminSub_le hT0_err_anti))
    (harc_sub : ∀ n, ∀ idx ∈ realActiveIdxs (depth n),
      arcFinset (D.F idx) (D.l idx) (D.r idx) (D.apex idx) (gridDepth n idx) ⊆ (R.mesh n).sites)
    (harc_onB : ∀ n, ∀ idx ∈ realActiveIdxs (depth n),
      ∀ z ∈ (R.mesh n).sites, z ∈ arcTarget (D.F idx) (D.l idx) (D.r idx) (D.apex idx) →
        z ∈ arcFinset (D.F idx) (D.l idx) (D.r idx) (D.apex idx) (gridDepth n idx))
    (top : Axial D.K 1) (base : Axial D.K (-1)) (guards : ∀ n, Axial D.K (Zheight n))
    (wings : ∀ p ∈ D.K, p 0 ≠ 0 → Wing p) :
    Center (retriangulateSeq R.mesh (fun n =>
      D.activeFaceList (depth n) (gridDepth n) (R.sub n) (harc_sub n) (harc_onB n))) D.K where
  top := top
  base := base
  guards := guards
  wings := wings
  F := D.F_c
  X := D.X
  width := D.hX_width
  arc := by
    intro p hp hp0 hnorm
    have hcent := D.global_empty_all .center
    have hdist : dist D.F_c.center p = D.F_c.r := by
      rw [D.hc_center, D.hc_r, dist_zero_left]
      nlinarith [norm_nonneg p]
    have hmem := hcent.2 p hp hdist
    rcases hmem with rfl | ⟨t, ht, htp⟩
    · exfalso
      have h0 : (D.F_c.atAngle (3 * Real.pi / 2)) 0 = 0 := by
        rw [centralCircle_atAngle_apex_eq_zCorner D.F_c D.hc_center D.hc_r]
        simp [zCorner]
      exact hp0 h0
    · exact ⟨t, ht, htp⟩
  spokes := by
    have hmain := D.joint_real_config_spokes_sample_and_witness A_core A_T0 depth hdepth_mono hdepth_lim
      subdiv hsub_mono minSub hminSub_lim hminSub_le hT0_err_anti gridDepth hgrid_lim R harc_sub harc_onB
    exact hmain.2.2.2.2.1 .center

end RealConfigJointData

/-! ## 第七部分：从单层模板 `A_core` / `A_T0` 自动放电全族无穷层采样包含与无表外圆周点条件 -/

/-- 圆弧三端点集合 `{F(l), F(r), F(apex)}`（实构型中对应 `{B, W, T}` 与 `{C, -conj(C), Z}`）。 -/
def arcCorners (F : CircleChart) (l r apex : ℝ) : Set P :=
  {F.atAngle l, F.atAngle r, F.atAngle apex}

/-- 对任意二进深度 `d : ℕ`，三端点恒属于 `arcFinset F l r apex d`。 -/
theorem arcCorners_subset_arcFinset (F : CircleChart) (l r apex : ℝ) (d : ℕ) :
    arcCorners F l r apex ⊆ (arcFinset F l r apex d : Set P) := by
  intro z hz
  simp only [arcCorners, mem_insert_iff, mem_singleton_iff] at hz
  rw [Finset.mem_coe, arcFinset, Finset.mem_insert]
  rcases hz with rfl | rfl | rfl
  · exact Or.inr (Finset.mem_image.mpr ⟨l, left_mem_dyadicGrid l r d, rfl⟩)
  · exact Or.inr (Finset.mem_image.mpr ⟨r, right_mem_dyadicGrid l r d, rfl⟩)
  · exact Or.inl rfl

theorem simIter_injective (E : P) {k : ℝ} (hk0 : 0 < k) (j : ℕ) :
    Function.Injective (simIter E k j) := by
  intro x y hxy
  have hd : dist (simIter E k j x) (simIter E k j y) = 0 := by rw [hxy, dist_self]
  rw [simIter_dist hk0.le] at hd
  have hdx : dist x y = 0 := (mul_eq_zero.mp hd).resolve_left (pow_pos hk0 j).ne'
  exact dist_eq_zero.mp hdx

/-- 在相似变换 `g` 下，三端点集合精确等变。 -/
theorem Similar.mapCircle_arcCorners (g : Similar) (F : CircleChart) (l r apex : ℝ) :
    arcCorners (g.mapCircle F) (g.mapArcL l r) (g.mapArcR l r) (g.mapArcApex apex) =
      g.f '' arcCorners F l r apex := by
  have hneg1 : (-1 : ℝ) ≠ 1 := by norm_num
  have hends : ({(g.mapCircle F).atAngle (g.mapArcL l r),
      (g.mapCircle F).atAngle (g.mapArcR l r)} : Set P) =
      g.f '' {F.atAngle l, F.atAngle r} := by
    ext z
    simp only [mem_insert_iff, mem_singleton_iff, mem_image, mapCircle]
    rcases sq_eq_one_iff.mp g.ax with ha | ha <;> rcases sq_eq_one_iff.mp g.byy with hb | hb
    · simp only [angleShift, mapArcL, mapArcR, ha, hb, ↓reduceIte]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨_, Or.inl rfl, rfl⟩
        · exact ⟨_, Or.inr rfl, rfl⟩
      · rintro ⟨_, rfl | rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
    · simp only [angleShift, mapArcL, mapArcR, ha, hb, hneg1, ↓reduceIte, neg_neg]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨_, Or.inr rfl, rfl⟩
        · exact ⟨_, Or.inl rfl, rfl⟩
      · rintro ⟨_, rfl | rfl, rfl⟩
        · exact Or.inr rfl
        · exact Or.inl rfl
    · simp only [angleShift, mapArcL, mapArcR, ha, hb, hneg1, ↓reduceIte]
      have h1 : Real.pi - (Real.pi - r) = r := by ring
      have h2 : Real.pi - (Real.pi - l) = l := by ring
      rw [h1, h2]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨_, Or.inr rfl, rfl⟩
        · exact ⟨_, Or.inl rfl, rfl⟩
      · rintro ⟨_, rfl | rfl, rfl⟩
        · exact Or.inr rfl
        · exact Or.inl rfl
    · simp only [angleShift, mapArcL, mapArcR, ha, hb, hneg1, ↓reduceIte]
      have h1 : (l + Real.pi) + Real.pi = l + 2 * Real.pi := by ring
      have h2 : (r + Real.pi) + Real.pi = r + 2 * Real.pi := by ring
      rw [h1, h2, atAngle_add_two_pi, atAngle_add_two_pi]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨_, Or.inl rfl, rfl⟩
        · exact ⟨_, Or.inr rfl, rfl⟩
      · rintro ⟨_, rfl | rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
  unfold arcCorners
  have h1 : ({(g.mapCircle F).atAngle (g.mapArcL l r), (g.mapCircle F).atAngle (g.mapArcR l r),
      (g.mapCircle F).atAngle (g.mapArcApex apex)} : Set P) =
      insert ((g.mapCircle F).atAngle (g.mapArcApex apex))
        {(g.mapCircle F).atAngle (g.mapArcL l r), (g.mapCircle F).atAngle (g.mapArcR l r)} := by
    ext z; simp [or_comm, or_left_comm]
  have h2 : ({F.atAngle l, F.atAngle r, F.atAngle apex} : Set P) =
      insert (F.atAngle apex) {F.atAngle l, F.atAngle r} := by
    ext z; simp [or_comm, or_left_comm]
  rw [h1, h2, image_insert_eq, ← hends, g.mapCircle_atAngle_apex]

/-- **单层模板 → 全族无穷层采样包含与无表外圆周点自动放电定理**：
    只需单层模板 `A_T0` 包含 `arcFinset F₀ l₀ r₀ apex₀ m` 且在 `arcTarget F₀ l₀ r₀ apex₀` 上无表外点，
    以及 `Core` / 邻层 `T0` 对换向圆的接触全部落在三端点 `arcCorners`（实构型中恰为 `{B, W, T}` 及其像！），
    则对**所有** `n : ℕ` 与**所有**激活层 `j < depth n`（含偶数层、奇数层、左臂镜像！），
    `fullConfigSites` 自动满足 `harc_sub` 与 `harc_onB`！ -/
theorem RealConfigJointData.switch_sampling_from_template
    (D : RealConfigJointData)
    (A_core : SiteApprox D.Core) (A_T0 : SiteApprox D.T0)
    (depth : ℕ → ℕ) (subdiv : ℕ → ℕ → ℕ)
    -- 单层模板 `A_T0` 的圆弧二进采样与无表外点条件
    (hT0_sub : ∀ m, arcFinset D.F₀ D.l₀ D.r₀ D.apex₀ m ⊆ A_T0.sites m)
    (hT0_onB : ∀ m, ∀ z ∈ A_T0.sites m, z ∈ arcTarget D.F₀ D.l₀ D.r₀ D.apex₀ →
      z ∈ arcFinset D.F₀ D.l₀ D.r₀ D.apex₀ m)
    -- 有限接触仅落在三端点 `arcCorners`（Arb 已对真实构型证出：`B, T, S(B), S(T), S^2(B)`）
    (h0_Core_corners : ∀ z ∈ D.Core, dist D.F₀.center z = D.F₀.r →
      z ∈ arcCorners D.F₀ D.l₀ D.r₀ D.apex₀)
    (h1_Core_corners : ∀ z ∈ D.Core, dist (simIter D.E D.k 1 D.F₀.center) z = D.k ^ 1 * D.F₀.r →
      z ∈ simIter D.E D.k 1 '' arcCorners D.F₀ D.l₀ D.r₀ D.apex₀)
    (h1_T0_corners : ∀ z ∈ D.T0, dist (simIter D.E D.k 1 D.F₀.center) z = D.k ^ 1 * D.F₀.r →
      z ∈ simIter D.E D.k 1 '' arcCorners D.F₀ D.l₀ D.r₀ D.apex₀)
    (h2_T0_corners : ∀ z ∈ D.T0, dist (simIter D.E D.k 2 D.F₀.center) z = D.k ^ 2 * D.F₀.r →
      z ∈ simIter D.E D.k 2 '' arcCorners D.F₀ D.l₀ D.r₀ D.apex₀) :
    let V := fullConfigSites A_core A_T0 D.E D.k depth subdiv
    (∀ n, ∀ j < depth n,
      arcFinset (D.F (.right j)) (D.l (.right j)) (D.r (.right j)) (D.apex (.right j)) (subdiv n j) ⊆ V n) ∧
    (∀ n, ∀ j < depth n,
      arcFinset (D.F (.left j)) (D.l (.left j)) (D.r (.left j)) (D.apex (.left j)) (subdiv n j) ⊆ V n) ∧
    (∀ n, ∀ j < depth n, ∀ z ∈ V n,
      z ∈ arcTarget (D.F (.right j)) (D.l (.right j)) (D.r (.right j)) (D.apex (.right j)) →
      z ∈ arcFinset (D.F (.right j)) (D.l (.right j)) (D.r (.right j)) (D.apex (.right j)) (subdiv n j)) ∧
    (∀ n, ∀ j < depth n, ∀ z ∈ V n,
      z ∈ arcTarget (D.F (.left j)) (D.l (.left j)) (D.r (.left j)) (D.apex (.left j)) →
      z ∈ arcFinset (D.F (.left j)) (D.l (.left j)) (D.r (.left j)) (D.apex (.left j)) (subdiv n j)) := by
  intro V
  have hineqs := concrete_param_tail_ineqs D.hk_lo D.hk_hi D.hm_lo D.hm_hi
    D.hEx D.hEnorm D.hdiff D.hsum D.hmirrorE
  have hinner := inner_tail_strict_outside D.hk0 D.hk1 D.hm0 (by norm_num : (0 : ℝ) ≤ 987) hineqs.1
  have hmE_tail := mirror_template_tail_strict_outside_C0 D.hk0 D.hk1 D.hm0 (by norm_num : (0 : ℝ) ≤ 987)
    hineqs.2.2.2.2.2.1
  have hrx_tail := right_arm_tail_x_nonneg D.hk0 D.hk1 D.hm0 (by norm_num : (0 : ℝ) ≤ 987)
    hineqs.2.2.2.2.2.2
  have hright_x : ∀ z ∈ rightArm D.Core D.T0 D.E D.k, 0 ≤ z 0 := by
    intro z hz
    rcases hz with (hcore | hT) | hE
    · exact D.hCore_x z hcore
    · obtain ⟨j', ⟨w, hw, rfl⟩⟩ := mem_iUnion.mp hT
      cases j' with
      | zero => simpa [simIter_zero] using D.hT0_x w hw
      | succ m => exact hrx_tail.2 (m + 1) (Nat.succ_pos m) w (D.hT0_max w hw)
    · rw [mem_singleton_iff] at hE; subst hE; exact hrx_tail.1
  -- 右臂站点集合归属
  have hright_mem_K : ∀ n, ∀ z ∈ rightArmSites A_core A_T0 D.E D.k depth subdiv n,
      z ∈ rightArm D.Core D.T0 D.E D.k := by
    intro n z hz
    unfold rightArmSites at hz
    rw [Finset.mem_insert, Finset.mem_union] at hz
    rcases hz with rfl | hcore | hT
    · exact Or.inr rfl
    · exact Or.inl (Or.inl (A_core.subset n hcore))
    · obtain ⟨j', _, hj'⟩ := Finset.mem_biUnion.mp hT
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hj'
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j', ⟨w, A_T0.subset (subdiv n j') hw, rfl⟩⟩))
  -- 换向圆 arcFinset 精确等于原二进网格的 simIter / mirrorX 像
  have hAF_right : ∀ j m,
      arcFinset (D.F (.right j)) (D.l (.right j)) (D.r (.right j)) (D.apex (.right j)) m =
        (arcFinset D.F₀ D.l₀ D.r₀ D.apex₀ m).image (simIter D.E D.k j) := by
    intro j m
    dsimp only [RealConfigJointData.F, RealConfigJointData.l, RealConfigJointData.r,
      RealConfigJointData.apex, realConfigCircle, realArcL, realArcR, realArcApex]
    rw [(D.g.pow j).mapCircle_arcFinset D.F₀ D.l₀ D.r₀ D.apex₀ m]
    ext z; simp only [Finset.mem_image, RealConfigJointData.g, realSim_pow_f]
  have hAF_left : ∀ j m,
      arcFinset (D.F (.left j)) (D.l (.left j)) (D.r (.left j)) (D.apex (.left j)) m =
        (arcFinset (D.F (.right j)) (D.l (.right j)) (D.r (.right j)) (D.apex (.right j)) m).image mirrorX := by
    intro j m
    dsimp only [RealConfigJointData.F, RealConfigJointData.l, RealConfigJointData.r,
      RealConfigJointData.apex, realConfigCircle, realArcL, realArcR, realArcApex]
    rw [Similar.mirrorX.mapCircle_arcFinset]
    ext z; simp only [Finset.mem_image, similar_mirrorX_f]
  have hsub_right : ∀ n, ∀ j < depth n,
      arcFinset (D.F (.right j)) (D.l (.right j)) (D.r (.right j)) (D.apex (.right j)) (subdiv n j) ⊆ V n := by
    intro n j hj z hz
    rw [hAF_right] at hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj,
        Finset.mem_image.mpr ⟨w, hT0_sub (subdiv n j) hw, rfl⟩⟩)))
  have hsub_left : ∀ n, ∀ j < depth n,
      arcFinset (D.F (.left j)) (D.l (.left j)) (D.r (.left j)) (D.apex (.left j)) (subdiv n j) ⊆ V n := by
    intro n j hj z hz
    rw [hAF_left] at hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    rw [hAF_right] at hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨simIter D.E D.k j u, ?_, rfl⟩)
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj,
        Finset.mem_image.mpr ⟨u, hT0_sub (subdiv n j) hu, rfl⟩⟩))
  -- 核心：对任意右臂换向圆 `j < depth n`，`V n` 中落在圆周上的点必在 `arcFinset` 中
  have hon_right : ∀ n, ∀ j < depth n, ∀ z ∈ V n,
      z ∈ arcTarget (D.F (.right j)) (D.l (.right j)) (D.r (.right j)) (D.apex (.right j)) →
      z ∈ arcFinset (D.F (.right j)) (D.l (.right j)) (D.r (.right j)) (D.apex (.right j)) (subdiv n j) := by
    intro n j hj z hzV hzB
    have hdist_eq : dist (simIter D.E D.k j D.F₀.center) z = D.k ^ j * D.F₀.r := by
      have hc := realConfigCircle_center_right D.F_c D.F₀ D.E D.hk0 j
      have hr := realConfigCircle_r_right D.F_c D.F₀ D.E D.hk0 j
      rw [← hc, ← hr]
      rcases hzB with rfl | ⟨t, _, rfl⟩
      · exact (D.F (.right j)).dist_center_atAngle _
      · exact (D.F (.right j)).dist_center_atAngle _
    -- 三端点在 `arcFinset` 中
    have hcorners_in : ∀ u ∈ simIter D.E D.k j '' arcCorners D.F₀ D.l₀ D.r₀ D.apex₀,
        u ∈ arcFinset (D.F (.right j)) (D.l (.right j)) (D.r (.right j)) (D.apex (.right j)) (subdiv n j) := by
      rintro _ ⟨c, hc, rfl⟩
      rw [hAF_right]
      exact Finset.mem_image.mpr ⟨c, Finset.mem_coe.mp (arcCorners_subset_arcFinset D.F₀ D.l₀ D.r₀ D.apex₀ (subdiv n j) hc), rfl⟩
    dsimp only [V, fullConfigSites] at hzV
    rw [Finset.mem_union] at hzV
    rcases hzV with hR_mem | hL_mem
    · unfold rightArmSites at hR_mem
      rw [Finset.mem_insert, Finset.mem_union] at hR_mem
      rcases hR_mem with rfl | hcore | hT
      · exact absurd hdist_eq (hinner.1 j).ne'
      · have hzCore : z ∈ D.Core := A_core.subset n hcore
        match j with
        | 0 =>
          rw [simIter_zero, pow_zero, one_mul] at hdist_eq
          exact hcorners_in z ⟨z, h0_Core_corners z hzCore hdist_eq, by simp [simIter_zero]⟩
        | 1 =>
          exact hcorners_in z (h1_Core_corners z hzCore hdist_eq)
        | m + 2 =>
          exact absurd hdist_eq
            (outer_core_tail_strict_outside D.hk0 D.hk1 D.F₀.pos hineqs.2.2.1 (by omega)
              (D.hCore_min z hzCore)).ne'
      · obtain ⟨j', _, hj'⟩ := Finset.mem_biUnion.mp hT
        obtain ⟨w, hwA, rfl⟩ := Finset.mem_image.mp hj'
        have hwT0 : w ∈ D.T0 := A_T0.subset (subdiv n j') hwA
        by_cases hbig : j + 2 ≤ j'
        · exact absurd hdist_eq (hinner.2 j j' hbig w (D.hT0_max w hwT0)).ne'
        · by_cases hsmall : j' + 3 ≤ j
          · exact absurd hdist_eq
              (outer_template_tail_strict_outside D.hk0 D.hk1 D.F₀.pos hineqs.2.1 hsmall
                (D.hT0_min w hwT0)).ne'
          · have hcases : j' = j + 1 ∨ j' = j ∨ j = j' + 1 ∨ j = j' + 2 := by omega
            rcases hcases with h1 | h0 | hm1 | hm2
            · subst h1
              have hlt : D.k ^ j * D.F₀.r < dist (simIter D.E D.k j D.F₀.center) (simIter D.E D.k (j + 1) w) := by
                rw [simIter_pair_reduce_le D.hk0 (Nat.le_succ j)]
                simpa [Nat.add_sub_cancel_left] using D.h0_T1 w hwT0
              exact absurd hdist_eq hlt.ne'
            · subst h0
              have hB0 : simIter D.E D.k j' w ∈ simIter D.E D.k j' '' arcTarget D.F₀ D.l₀ D.r₀ D.apex₀ := by
                have hB := realArcTarget_eq_global D.F_c D.F₀ D.E (l₀ := D.l₀) (r₀ := D.r₀) (apex₀ := D.apex₀)
                  D.hk0 D.hc_center D.hc_r D.hX_pos (.right j')
                dsimp only at hB
                rw [← hB]
                exact hzB
              obtain ⟨u, huB, hu_eq⟩ := hB0
              have hwu : w = u := simIter_injective D.E D.hk0 j' hu_eq.symm
              subst hwu
              rw [hAF_right]
              exact Finset.mem_image.mpr ⟨w, hT0_onB (subdiv n j') w hwA huB, rfl⟩
            · subst hm1
              rw [simIter_pair_eq_reduce_ge D.hk0 (Nat.le_succ j')] at hdist_eq
              have h1eq : dist (simIter D.E D.k 1 D.F₀.center) w = D.k ^ 1 * D.F₀.r := by
                simpa [Nat.add_sub_cancel_left] using hdist_eq
              obtain ⟨c, hc, hcw⟩ := h1_T0_corners w hwT0 h1eq
              refine hcorners_in _ ⟨c, hc, ?_⟩
              rw [simIter_add, hcw]
            · subst hm2
              rw [simIter_pair_eq_reduce_ge D.hk0 (by omega : j' ≤ j' + 2)] at hdist_eq
              have h2eq : dist (simIter D.E D.k 2 D.F₀.center) w = D.k ^ 2 * D.F₀.r := by
                simpa [Nat.add_sub_cancel_left] using hdist_eq
              obtain ⟨c, hc, hcw⟩ := h2_T0_corners w hwT0 h2eq
              refine hcorners_in _ ⟨c, hc, ?_⟩
              rw [simIter_add, hcw]
    · -- `z` 来自左臂镜像，必严格在右臂换向圆 `j` 外部！
      obtain ⟨w, hwR, rfl⟩ := Finset.mem_image.mp hL_mem
      have hwArm := hright_mem_K n w hwR
      cases j with
      | zero =>
        rw [simIter_zero, pow_zero, one_mul] at hdist_eq
        rcases hwArm with (hc | hT) | hE
        · exact absurd hdist_eq (D.h0_MCore (mirrorX w) ⟨w, hc, rfl⟩).ne'
        · obtain ⟨j', ⟨u, hu, rfl⟩⟩ := mem_iUnion.mp hT
          exact absurd hdist_eq (hmE_tail.2 j' u (D.hT0_max u hu)).ne'
        · rw [mem_singleton_iff] at hE; subst hE
          exact absurd hdist_eq hmE_tail.1.ne'
      | succ m =>
        have hOx : D.k ^ (m + 1) * D.F₀.r < (simIter D.E D.k (m + 1) D.F₀.center) 0 :=
          switch_circle_right_halfplane D.hk0 D.hk1 D.F₀.pos hineqs.2.2.2.2.1 (Nat.succ_pos m)
        have hwx : (mirrorX w) 0 ≤ 0 := by
          rw [mirrorX_apply_zero]; linarith [hright_x w hwArm]
        exact absurd hdist_eq (right_halfplane_strict_outside hOx hwx).ne'
  -- 左臂对称性：因为 `V n` 关于 `mirrorX` 严格对称，直接由 `hon_right` 推出 `hon_left`！
  have hV_symm : ∀ n z, z ∈ V n → mirrorX z ∈ V n := by
    intro n z hz
    dsimp only [V, fullConfigSites] at hz ⊢
    rw [Finset.mem_union] at hz ⊢
    rcases hz with hr | hl
    · exact Or.inr (Finset.mem_image.mpr ⟨z, hr, rfl⟩)
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hl
      rw [mirrorX_involutive]; exact Or.inl hw
  have hon_left : ∀ n, ∀ j < depth n, ∀ z ∈ V n,
      z ∈ arcTarget (D.F (.left j)) (D.l (.left j)) (D.r (.left j)) (D.apex (.left j)) →
      z ∈ arcFinset (D.F (.left j)) (D.l (.left j)) (D.r (.left j)) (D.apex (.left j)) (subdiv n j) := by
    intro n j hj z hzV hzB
    have hBL := realArcTarget_eq_global D.F_c D.F₀ D.E (l₀ := D.l₀) (r₀ := D.r₀) (apex₀ := D.apex₀)
      D.hk0 D.hc_center D.hc_r D.hX_pos (.left j)
    have hBR := realArcTarget_eq_global D.F_c D.F₀ D.E (l₀ := D.l₀) (r₀ := D.r₀) (apex₀ := D.apex₀)
      D.hk0 D.hc_center D.hc_r D.hX_pos (.right j)
    dsimp only at hBL hBR
    change z ∈ arcTarget (realConfigCircle D.F_c D.F₀ (realSim D.E D.k D.hk0) (.left j))
      (realArcL (realSim D.E D.k D.hk0) D.X D.l₀ D.r₀ (.left j))
      (realArcR (realSim D.E D.k D.hk0) D.X D.l₀ D.r₀ (.left j))
      (realArcApex (realSim D.E D.k D.hk0) D.apex₀ (.left j)) at hzB
    rw [hBL] at hzB
    obtain ⟨w, hwB, rfl⟩ := hzB
    have hwV : w ∈ V n := by
      have := hV_symm n (mirrorX w) hzV
      rwa [mirrorX_involutive] at this
    have hwBR : w ∈ arcTarget (D.F (.right j)) (D.l (.right j)) (D.r (.right j)) (D.apex (.right j)) := by
      change w ∈ arcTarget (realConfigCircle D.F_c D.F₀ (realSim D.E D.k D.hk0) (.right j))
        (realArcL (realSim D.E D.k D.hk0) D.X D.l₀ D.r₀ (.right j))
        (realArcR (realSim D.E D.k D.hk0) D.X D.l₀ D.r₀ (.right j))
        (realArcApex (realSim D.E D.k D.hk0) D.apex₀ (.right j))
      rw [hBR]; exact hwB
    have hwAF := hon_right n j hj w hwV hwBR
    rw [hAF_left]
    exact Finset.mem_image.mpr ⟨w, hwAF, rfl⟩
  exact ⟨hsub_right, hsub_left, hon_right, hon_left⟩

/-- 中央圆双臂 `arcFinset` 关于 `mirrorX` 精确对称不变。 -/
theorem bilateral_central_arcFinset_mirrorX (F_c : CircleChart)
    (hc : F_c.center = 0) (hr : F_c.r = 1) (X : ℝ) (d : ℕ) :
    ∀ z ∈ arcFinset F_c (Real.pi / 2 - 2 * X) (Real.pi / 2 + 2 * X) (3 * Real.pi / 2) d,
      mirrorX z ∈ arcFinset F_c (Real.pi / 2 - 2 * X) (Real.pi / 2 + 2 * X) (3 * Real.pi / 2) d := by
  have hmir_at : ∀ t : ℝ, mirrorX (F_c.atAngle t) = F_c.atAngle (Real.pi - t) := by
    intro t
    apply PiLp.ext; intro i; fin_cases i
    · change -(F_c.atAngle t 0) = F_c.atAngle (Real.pi - t) 0
      rw [F_c.x, F_c.x, hc, hr, Real.cos_pi_sub]; simp
    · change F_c.atAngle t 1 = F_c.atAngle (Real.pi - t) 1
      rw [F_c.y, F_c.y, hc, hr, Real.sin_pi_sub]
  intro z hz
  rw [arcFinset, Finset.mem_insert] at hz ⊢
  rcases hz with rfl | hgrid
  · left
    rw [centralCircle_atAngle_apex_eq_zCorner F_c hc hr]
    apply PiLp.ext; intro i; fin_cases i <;> simp [mirrorX, zCorner]
  · right
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hgrid
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs
    have hkle : k ≤ 2 ^ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    let k' := 2 ^ d - k
    have hk' : k' < 2 ^ d + 1 := Nat.lt_succ_of_le (Nat.sub_le _ _)
    refine Finset.mem_image.mpr ⟨dyadicPt (Real.pi / 2 - 2 * X) (Real.pi / 2 + 2 * X) d k',
      Finset.mem_image.mpr ⟨k', Finset.mem_range.mpr hk', rfl⟩, ?_⟩
    rw [hmir_at]
    congr 1
    have hcast : ((2 ^ d - k : ℕ) : ℝ) = (2 : ℝ) ^ d - (k : ℝ) := by
      rw [Nat.cast_sub hkle, Nat.cast_pow, Nat.cast_ofNat]
    have h2 : ((2 : ℝ) ^ d) ≠ 0 := by positivity
    dsimp only [k', dyadicPt]
    rw [hcast]
    field_simp [h2]
    ring

/-- **中央圆核心归约定理**：仅需 `A_core` 覆盖双臂中央圆二进网且在右臂 `B_cent` 上无表外点，
    即可自动推出 `fullConfigSites` 在中央圆上的 `harc_sub` 与 `harc_onB`！ -/
theorem RealConfigJointData.central_sampling_from_core
    (D : RealConfigJointData)
    (A_core : SiteApprox D.Core) (A_T0 : SiteApprox D.T0)
    (depth : ℕ → ℕ) (subdiv : ℕ → ℕ → ℕ) (d_c : ℕ → ℕ)
    (hCore_sub : ∀ n,
      arcFinset D.F_c (Real.pi / 2 - 2 * D.X) (Real.pi / 2 + 2 * D.X) (3 * Real.pi / 2) (d_c n) ⊆
        A_core.sites n ∪ (A_core.sites n).image mirrorX)
    (hCore_onB : ∀ n, ∀ z ∈ A_core.sites n,
      z ∈ insert zCorner (cArc D.X '' Icc 0 1) →
      z ∈ arcFinset D.F_c (Real.pi / 2 - 2 * D.X) (Real.pi / 2 + 2 * D.X) (3 * Real.pi / 2) (d_c n)) :
    let V := fullConfigSites A_core A_T0 D.E D.k depth subdiv
    (∀ n, arcFinset (D.F .center) (D.l .center) (D.r .center) (D.apex .center) (d_c n) ⊆ V n) ∧
    (∀ n, ∀ z ∈ V n,
      z ∈ arcTarget (D.F .center) (D.l .center) (D.r .center) (D.apex .center) →
      z ∈ arcFinset (D.F .center) (D.l .center) (D.r .center) (D.apex .center) (d_c n)) := by
  intro V
  have hineqs := concrete_param_tail_ineqs D.hk_lo D.hk_hi D.hm_lo D.hm_hi
    D.hEx D.hEnorm D.hdiff D.hsum D.hmirrorE
  have htail := central_tail_strict_outside D.hk0 D.hk1 D.hm0 (by norm_num : (0 : ℝ) ≤ 987) hineqs.2.2.2.1
  have hsub_c : ∀ n, arcFinset (D.F .center) (D.l .center) (D.r .center) (D.apex .center) (d_c n) ⊆ V n := by
    intro n z hz
    have hmem := hCore_sub n hz
    dsimp only [V, fullConfigSites]
    rw [Finset.mem_union] at hmem ⊢
    rcases hmem with hc | hmc
    · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_left _ hc))
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hmc
      exact Or.inr (Finset.mem_image.mpr ⟨w, Finset.mem_insert_of_mem (Finset.mem_union_left _ hw), rfl⟩)
  have hon_right_side : ∀ n, ∀ z ∈ rightArmSites A_core A_T0 D.E D.k depth subdiv n,
      dist (0 : P) z = 1 →
      z ∈ arcFinset D.F_c (Real.pi / 2 - 2 * D.X) (Real.pi / 2 + 2 * D.X) (3 * Real.pi / 2) (d_c n) := by
    intro n z hz hdist
    unfold rightArmSites at hz
    rw [Finset.mem_insert, Finset.mem_union] at hz
    rcases hz with rfl | hcore | hT
    · exact absurd hdist htail.1.ne'
    · exact hCore_onB n z hcore (D.hcent_Core.2 z (A_core.subset n hcore) hdist)
    · obtain ⟨j', _, hj'⟩ := Finset.mem_biUnion.mp hT
      obtain ⟨w, hwA, rfl⟩ := Finset.mem_image.mp hj'
      have hwT0 := A_T0.subset (subdiv n j') hwA
      cases j' with
      | zero =>
        rw [simIter_zero] at hdist
        exact absurd hdist (D.hcent_T0 w hwT0).ne'
      | succ m =>
        exact absurd hdist (htail.2 (m + 1) (Nat.succ_pos m) w (D.hT0_max w hwT0)).ne'
  refine ⟨hsub_c, fun n z hzV hzB => ?_⟩
  have hdist : dist (0 : P) z = 1 := by
    have h0 : dist D.F_c.center z = D.F_c.r := by
      rcases hzB with rfl | ⟨t, _, rfl⟩
      · exact D.F_c.dist_center_atAngle _
      · exact D.F_c.dist_center_atAngle _
    rwa [D.hc_center, D.hc_r] at h0
  dsimp only [V, fullConfigSites] at hzV
  rw [Finset.mem_union] at hzV
  rcases hzV with hr | hl
  · exact hon_right_side n z hr hdist
  · obtain ⟨w, hwR, rfl⟩ := Finset.mem_image.mp hl
    have hdw : dist (0 : P) w = 1 := by
      have hm := mirrorX_dist (0 : P) w
      rw [mirrorX_zero] at hm
      linarith
    exact bilateral_central_arcFinset_mirrorX D.F_c D.hc_center D.hc_r D.X (d_c n) w
      (hon_right_side n w hwR hdw)

/-- **端到端单层模板总装主定理（消除全部全族 `harc_sub` / `harc_onB` 前提）**：
    仅从 `RealConfigJointData` 的有限窗口条件、单层 `A_core` / `A_T0` 的圆周采样条件、
    有限接触角点条件，以及显式未证前提 `R : DelaunayRealization D.K A_full`（绝不假设 `R` 存在！），
    一次性在 Lean 4 内核构造同一重剖分网格 `T'` 并证出全部 `Spokes`、`Barrier`、`Sample`、`ends`、
    `cxt0` 57 点零误差排边与通用紧域 `DiscreteWitness` 排边！ -/
theorem RealConfigJointData.joint_real_config_from_template
    (D : RealConfigJointData)
    (A_core : SiteApprox D.Core) (A_T0 : SiteApprox D.T0)
    (depth : ℕ → ℕ) (hdepth_mono : Monotone depth) (hdepth_lim : Tendsto depth atTop atTop)
    (subdiv : ℕ → ℕ → ℕ) (hsub_mono : ∀ j, Monotone (fun n => subdiv n j))
    (minSub : ℕ → ℕ) (hminSub_lim : Tendsto minSub atTop atTop)
    (hminSub_le : ∀ n, ∀ j < depth n, minSub n ≤ subdiv n j)
    (hT0_err_anti : Antitone A_T0.err)
    (d_c : ℕ → ℕ) (hdc_lim : Tendsto d_c atTop atTop)
    (hsub_lim : ∀ j, Tendsto (fun n => subdiv n j) atTop atTop)
    -- 单层 `A_core` / `A_T0` 采样与有限接触角点条件
    (hCore_sub : ∀ n,
      arcFinset D.F_c (Real.pi / 2 - 2 * D.X) (Real.pi / 2 + 2 * D.X) (3 * Real.pi / 2) (d_c n) ⊆
        A_core.sites n ∪ (A_core.sites n).image mirrorX)
    (hCore_onB : ∀ n, ∀ z ∈ A_core.sites n,
      z ∈ insert zCorner (cArc D.X '' Icc 0 1) →
      z ∈ arcFinset D.F_c (Real.pi / 2 - 2 * D.X) (Real.pi / 2 + 2 * D.X) (3 * Real.pi / 2) (d_c n))
    (hT0_sub : ∀ m, arcFinset D.F₀ D.l₀ D.r₀ D.apex₀ m ⊆ A_T0.sites m)
    (hT0_onB : ∀ m, ∀ z ∈ A_T0.sites m, z ∈ arcTarget D.F₀ D.l₀ D.r₀ D.apex₀ →
      z ∈ arcFinset D.F₀ D.l₀ D.r₀ D.apex₀ m)
    (h0_Core_corners : ∀ z ∈ D.Core, dist D.F₀.center z = D.F₀.r →
      z ∈ arcCorners D.F₀ D.l₀ D.r₀ D.apex₀)
    (h1_Core_corners : ∀ z ∈ D.Core, dist (simIter D.E D.k 1 D.F₀.center) z = D.k ^ 1 * D.F₀.r →
      z ∈ simIter D.E D.k 1 '' arcCorners D.F₀ D.l₀ D.r₀ D.apex₀)
    (h1_T0_corners : ∀ z ∈ D.T0, dist (simIter D.E D.k 1 D.F₀.center) z = D.k ^ 1 * D.F₀.r →
      z ∈ simIter D.E D.k 1 '' arcCorners D.F₀ D.l₀ D.r₀ D.apex₀)
    (h2_T0_corners : ∀ z ∈ D.T0, dist (simIter D.E D.k 2 D.F₀.center) z = D.k ^ 2 * D.F₀.r →
      z ∈ simIter D.E D.k 2 '' arcCorners D.F₀ D.l₀ D.r₀ D.apex₀)
    -- 显式未证输入：任意初始合法实现 `R`（不假设其已有目标扇形边，亦不假设其存在）
    (R : DelaunayRealization D.K
      (fullConfigSiteApprox A_core A_T0 D.E D.hk0 D.hk1
        D.hT0_max depth hdepth_mono hdepth_lim subdiv hsub_mono minSub hminSub_lim hminSub_le hT0_err_anti)) :
    let A_full := fullConfigSiteApprox A_core A_T0 D.E D.hk0 D.hk1
      D.hT0_max depth hdepth_mono hdepth_lim subdiv hsub_mono minSub hminSub_lim hminSub_le hT0_err_anti
    ∃ T' : ℕ → Mesh,
      (∀ n, (T' n).sites = A_full.sites n) ∧
      (∀ n, ∀ z ∈ (T' n).sites, z ∈ D.K) ∧
      (∀ n, mirrorX D.E ∈ (T' n).sites ∧ D.E ∈ (T' n).sites) ∧
      Sample T' D.K ∧
      (∀ idx : RealConfigIdx, Spokes T' (D.F idx) (D.l idx) (D.r idx) (D.apex idx)) ∧
      (∀ idx : RealConfigIdx, ∀ a c : ℝ,
        a ∈ Icc (D.l idx) (D.r idx) → c ∈ Icc (D.l idx) (D.r idx) → a ≠ c →
        Barrier T' ((D.F idx).atAngle a) ((D.F idx).atAngle c)) ∧
      (∀ idx : RealConfigIdx, ∀ t ∈ Ioo (D.l idx) (D.r idx), ∀ p q : P,
        Crosses p q ((D.F idx).atAngle (D.apex idx)) ((D.F idx).atAngle t) → Barrier T' p q) ∧
      (∃ N_c : ℕ, ∀ n ≥ N_c,
        cxt0ArcFinset D.X ⊆ (T' n).sites ∧ zCorner ∈ (T' n).sites) ∧
      (∀ {Θ : Type} [TopologicalSpace Θ] {Dom : Set Θ}, IsCompact Dom →
        ∀ {P₁ P₂ : Θ → P}, ContinuousOn P₁ Dom → ContinuousOn P₂ Dom →
        (∀ θ ∈ Dom, Four D.K (P₁ θ) (P₂ θ)) →
        ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ θ ∈ Dom, ∀ p' q' : P,
          dist p' (P₁ θ) < δ → dist q' (P₂ θ) < δ → ¬ (T' n).edge p' q') := by
  intro A_full
  let gridDepth : ℕ → RealConfigIdx → ℕ := fun n idx =>
    match idx with
    | .center => d_c n
    | .right j => subdiv n j
    | .left j => subdiv n j
  have hgrid_lim : ∀ idx : RealConfigIdx, Tendsto (fun n => gridDepth n idx) atTop atTop := by
    intro idx; cases idx with
    | center => exact hdc_lim
    | right j => exact hsub_lim j
    | left j => exact hsub_lim j
  have hcent := D.central_sampling_from_core A_core A_T0 depth subdiv d_c hCore_sub hCore_onB
  have hsw := D.switch_sampling_from_template A_core A_T0 depth subdiv
    hT0_sub hT0_onB h0_Core_corners h1_Core_corners h1_T0_corners h2_T0_corners
  have harc_sub : ∀ n, ∀ idx ∈ realActiveIdxs (depth n),
      arcFinset (D.F idx) (D.l idx) (D.r idx) (D.apex idx) (gridDepth n idx) ⊆ (R.mesh n).sites := by
    intro n idx hmem
    rw [R.sites_eq n]
    cases idx with
    | center => exact hcent.1 n
    | right j =>
      have hj : j < depth n := by
        simp only [realActiveIdxs, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hmem
        rcases hmem with h | ⟨k, hk, hEq⟩ | ⟨k, _, hEq⟩
        · cases h
        · cases hEq; exact hk
        · cases hEq
      exact hsw.1 n j hj
    | left j =>
      have hj : j < depth n := by
        simp only [realActiveIdxs, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hmem
        rcases hmem with h | ⟨k, _, hEq⟩ | ⟨k, hk, hEq⟩
        · cases h
        · cases hEq
        · cases hEq; exact hk
      exact hsw.2.1 n j hj
  have harc_onB : ∀ n, ∀ idx ∈ realActiveIdxs (depth n),
      ∀ z ∈ (R.mesh n).sites, z ∈ arcTarget (D.F idx) (D.l idx) (D.r idx) (D.apex idx) →
        z ∈ arcFinset (D.F idx) (D.l idx) (D.r idx) (D.apex idx) (gridDepth n idx) := by
    intro n idx hmem z hzV hzB
    rw [R.sites_eq n] at hzV
    cases idx with
    | center => exact hcent.2 n z hzV hzB
    | right j =>
      have hj : j < depth n := by
        simp only [realActiveIdxs, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hmem
        rcases hmem with h | ⟨k, hk, hEq⟩ | ⟨k, _, hEq⟩
        · cases h
        · cases hEq; exact hk
        · cases hEq
      exact hsw.2.2.1 n j hj z hzV hzB
    | left j =>
      have hj : j < depth n := by
        simp only [realActiveIdxs, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hmem
        rcases hmem with h | ⟨k, _, hEq⟩ | ⟨k, hk, hEq⟩
        · cases h
        · cases hEq
        · cases hEq; exact hk
      exact hsw.2.2.2 n j hj z hzV hzB
  exact ⟨_, D.joint_real_config_spokes_sample_and_witness A_core A_T0 depth hdepth_mono hdepth_lim
    subdiv hsub_mono minSub hminSub_lim hminSub_le hT0_err_anti gridDepth hgrid_lim R harc_sub harc_onB⟩

/-! ## 公理全量审计 (`#print axioms`) -/

#print axioms realSim_f
#print axioms realSim_pow_f
#print axioms similar_mirrorX_f
#print axioms realSim_pow_k
#print axioms realSim_pow_a
#print axioms realSim_pow_b
#print axioms realConfigCircle_center_right
#print axioms realConfigCircle_r_right
#print axioms realConfigCircle_center_left
#print axioms realConfigCircle_r_left
#print axioms realConfigCircle_right_center_x_pos
#print axioms realConfigCircle_distinct_of_params
#print axioms realConfigCircle_distinct_of_concrete_params
#print axioms Similar.mapArc_order
#print axioms Similar.mapCircle_atAngle_apex
#print axioms Similar.mapCircle_arc_image
#print axioms Similar.mapCircle_arcTarget
#print axioms Similar.mapCircle_arcFinset
#print axioms realArc_order
#print axioms realSwitch0_angle_order
#print axioms centralCircle_atAngle_eq_cArc
#print axioms centralCircle_atAngle_apex_eq_zCorner
#print axioms centralCircle_arcTarget_eq_union
#print axioms realArcTarget_eq_global
#print axioms mkDyadicSwitchFace
#print axioms mkDyadicSwitchFace_covers_dyadicGrid
#print axioms realActiveIdxs_nodup
#print axioms pairwise_faceCompat_of_distinct_map
#print axioms isCompact_fullConfig
#print axioms fullConfigSiteApprox
#print axioms fullConfigSites_mem_ends
#print axioms cxt0ArcPoint_mem_bilateral_dyadicArc
#print axioms cxt0ArcFinset_subset_bilateral_arcFinset
#print axioms cxt0_idx39_not_in_bilateral_arcFinset_17
#print axioms cxt0_57_not_edge_of_bilateral_arcFinset
#print axioms retriangulateSeq_compact_uniform_not_edge
#print axioms retriangulateSeq_cxt0_57_on_circle_uniform_not_edge
#print axioms RealConfigJointData.global_empty_all
#print axioms RealConfigJointData.distinct_all
#print axioms RealConfigJointData.activeFaceList_pairwise_compat
#print axioms RealConfigJointData.joint_real_config_spokes_sample_and_witness
#print axioms RealConfigJointData.mkJointCenter
#print axioms arcCorners_subset_arcFinset
#print axioms simIter_injective
#print axioms Similar.mapCircle_arcCorners
#print axioms RealConfigJointData.switch_sampling_from_template
#print axioms bilateral_central_arcFinset_mirrorX
#print axioms RealConfigJointData.central_sampling_from_core
#print axioms RealConfigJointData.joint_real_config_from_template

end
end DT
