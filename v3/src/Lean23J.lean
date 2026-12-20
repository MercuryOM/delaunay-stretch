import Mixed22

/-!
# Lean23J：几何间隔相似性与 `Tiles` 复制传递

本模块在命名空间 `DT.Lean23J` 中为任意 `p : Plan` 提供：
1. 通用 `Tiles` 相似传递工具 `tiles_rep_transfer`（以及单点版本 `agrees_rep_transfer`）：
   若 `Tiles p.built W A B`、`ground A ⊆ p.pool`、`ground B ⊆ p.pool`、`p.pt n '' W ⊆ W'`，
   则 `Tiles p.built W' (p.rep n '' A) (p.rep n '' B)`。
   证明仅使用支撑相似回拉（`support_pull_preimage_iter`）与 `rightTag_keep` 的迭代，
   不要求预先存在标签函数 `h : P → ℝ`。
2. 对比 `W = p.pool` 与 `W = p.built.K` 的同集传递不变性：
   - 对任意 `n : ℕ`，`p.pt n '' p.pool ⊆ p.pool` 恒成立，从而 `W = W' = p.pool` 全部有效
     （且因 `p.pool ⊆ p.built.K`，`W = p.pool, W' = p.built.K` 亦对任意 `n : ℕ` 有效）；
   - 对 `W = W' = p.built.K`，仅 `n = 0` 成立；对任意 `n ≥ 1`，
     `p.pt n (mirrorX p.E)` 严格落入第 `n - 1` 个换向空圆内部（`n = 1` 时亦严格落入中央单位圆内部），
     故 `p.pt n '' p.built.K ⊆ p.built.K` 严格不成立。
   因此仅 `p.pool` 支持任意层数的同集 `W → W` 相似传递。
3. 针对 `p.group i = p.rep i '' p.unit` 的直接移位推论 `tiles_group_shift`。
-/

open Real Set Filter Topology DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open scoped RealInnerProductSpace Classical

namespace DT.Lean23J
noncomputable section

/-! ## 第一部分：支撑单调性、相似迭代与 `rightTag` 保持 -/

/-- `Support` 对障碍点集反单调：缩小障碍点集仍保持支撑关系。 -/
theorem support_mono {W W' : Set P} {x y v : P} {s : ℝ}
    (hsub : W ⊆ W') (h : Support W' x y s v) : Support W x y s v :=
  ⟨h.1, h.2.1, h.2.2.1, fun z hz => h.2.2.2 z (hsub hz)⟩

/-- `p.built.g.f^[n]` 与 `p.pt n` 逐点恒等。 -/
theorem built_g_iter_eq_pt (p : Plan) (n : ℕ) (z : P) :
    p.built.g.f^[n] z = p.pt n z := by
  induction n with
  | zero => simp [Plan.pt, simIter_zero]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    have hk0 : 0 < p.k := p.built.hk0
    change (realSim p.E p.k hk0).f (p.pt m z) = simIter p.E p.k (m + 1) z
    rw [realSim_f p.E hk0, simIter_succ]
    rfl

/-- 由 `p.pt n '' W ⊆ W'` 将 `Support W'` 回拉至 `Support W`。 -/
theorem support_pull_pt (p : Plan) (n : ℕ) {W W' : Set P} {x y v : P} {s : ℝ}
    (hW : p.pt n '' W ⊆ W')
    (hsupp : Support W' (p.pt n x) (p.pt n y) s v) :
    ∃ b w, Support W x y b w := by
  rw [← built_g_iter_eq_pt p n x, ← built_g_iter_eq_pt p n y] at hsupp
  obtain ⟨b, w, hpull⟩ := support_pull_preimage_iter p.built.g n hsupp
  refine ⟨b, w, support_mono ?_ hpull⟩
  intro z hz
  change p.built.g.f^[n] z ∈ W'
  rw [built_g_iter_eq_pt p n z]
  exact hW ⟨z, hz, rfl⟩

/-- `p.pool` 与 `rightPool p.built` 定义上完全一致。 -/
theorem pool_eq_rightPool (p : Plan) : p.pool = rightPool p.built := rfl

/-- `p.pool` 对任意迭代次数 `p.pt n` 封闭。 -/
theorem pt_mem_pool (p : Plan) (n : ℕ) {x : P} (hx : x ∈ p.pool) :
    p.pt n x ∈ p.pool := by
  induction n with
  | zero => simpa [Plan.pt, simIter_zero] using hx
  | succ m ih =>
    rw [show p.pt (m + 1) x = p.built.g.f (p.pt m x) by
      rw [← built_g_iter_eq_pt p (m + 1) x, ← built_g_iter_eq_pt p m x,
        Function.iterate_succ_apply']]
    exact rightPool_copies p.built (p.pt m x) ih

/-- 对任意 `n : ℕ`，`p.pt n '' p.pool ⊆ p.pool`。 -/
theorem pt_image_pool_subset (p : Plan) (n : ℕ) : p.pt n '' p.pool ⊆ p.pool := by
  rintro _ ⟨x, hx, rfl⟩
  exact pt_mem_pool p n hx

/-- `p.pool ⊆ p.built.K`。 -/
theorem pool_subset_K (p : Plan) : p.pool ⊆ p.built.K :=
  rightPool_sub_K p.built

/-- 对任意 `n : ℕ`，`p.pt n '' p.pool ⊆ p.built.K`。 -/
theorem pt_image_pool_subset_K (p : Plan) (n : ℕ) : p.pt n '' p.pool ⊆ p.built.K :=
  (pt_image_pool_subset p n).trans (pool_subset_K p)

/-- 迭代 `rightTag_keep`：在 `p.pool` 内，`rightTag p.built` 对任意 `p.pt n` 保持不变。 -/
theorem rightTag_keep_iter (p : Plan) (n : ℕ) {a b : P}
    (ha : a ∈ p.pool) (hb : b ∈ p.pool) (htag : rightTag p.built a b) :
    rightTag p.built (p.pt n a) (p.pt n b) := by
  induction n with
  | zero => simpa [Plan.pt, simIter_zero] using htag
  | succ m ih =>
    have ha_m : p.pt m a ∈ rightPool p.built := pt_mem_pool p m ha
    have hb_m : p.pt m b ∈ rightPool p.built := pt_mem_pool p m hb
    have hstep := rightTag_keep p.built (p.pt m a) ha_m (p.pt m b) hb_m ih
    rw [← built_g_iter_eq_pt p m a, ← built_g_iter_eq_pt p m b] at hstep
    rw [← Function.iterate_succ_apply' p.built.g.f m a,
      ← Function.iterate_succ_apply' p.built.g.f m b,
      built_g_iter_eq_pt p (m + 1) a, built_g_iter_eq_pt p (m + 1) b] at hstep
    exact hstep

/-- `p.rep n` 的坐标距离按 `p.k ^ n` 缩放。 -/
theorem rep_dist (p : Plan) (n : ℕ) (x y : Site) :
    dist (p.rep n x).1 (p.rep n y).1 = p.k ^ n * dist x.1 y.1 :=
  simIter_dist p.built.hk0.le n x.1 y.1

/-- `p.rep n` 的标签差绝对值按 `p.k ^ n` 缩放。 -/
theorem rep_label_diff (p : Plan) (n : ℕ) (x y : Site) :
    |(p.rep n y).2 - (p.rep n x).2| = p.k ^ n * |y.2 - x.2| := by
  have hk_pos : 0 < p.k ^ n := pow_pos p.built.hk0 n
  change |labelIter p.L p.k n y.2 - labelIter p.L p.k n x.2| = p.k ^ n * |y.2 - x.2|
  unfold labelIter
  have heq : p.L + p.k ^ n * (y.2 - p.L) - (p.L + p.k ^ n * (x.2 - p.L)) =
      p.k ^ n * (y.2 - x.2) := by ring
  rw [heq, abs_mul, abs_of_pos hk_pos]

/-! ## 第二部分：通用 `Tiles` 相似传递工具（无需预存标签函数） -/

/-- `Tiles` 对障碍点集单调：扩大障碍点集保持 `Tiles`。 -/
theorem tiles_mono_W (p : Plan) {W W' : Set P} {A B : Part}
    (hsub : W ⊆ W') (h : Tiles p.built W A B) : Tiles p.built W' A B :=
  fun x hx y hy s v hsupp hgap => h x hx y hy s v (support_mono hsub hsupp) hgap

/-- 单点版本 `Agrees` 相似传递。 -/
theorem agrees_rep_transfer (p : Plan) (n : ℕ) {W W' : Set P} {x y : Site}
    (h : Agrees p.built W x y)
    (hx : x.1 ∈ p.pool) (hy : y.1 ∈ p.pool)
    (hW : p.pt n '' W ⊆ W') :
    Agrees p.built W' (p.rep n x) (p.rep n y) := by
  intro s v hsupp hgap
  have hk_pos : 0 < p.k ^ n := pow_pos p.built.hk0 n
  obtain ⟨b, w, hsuppW⟩ := support_pull_pt p n hW hsupp
  have hgap0 : dist x.1 y.1 < |y.2 - x.2| := by
    rw [rep_dist p n x y, rep_label_diff p n x y] at hgap
    exact lt_of_mul_lt_mul_left hgap hk_pos.le
  obtain ⟨hne, htag⟩ := h b w hsuppW hgap0
  refine ⟨?_, rightTag_keep_iter p n hx hy htag⟩
  intro heq
  apply hne
  have hd0 : dist (p.rep n x).1 (p.rep n y).1 = 0 := by rw [heq, dist_self]
  rw [rep_dist p n x y] at hd0
  have hxyd0 : dist x.1 y.1 = 0 := (mul_eq_zero.mp hd0).resolve_left hk_pos.ne'
  exact dist_eq_zero.mp hxyd0

/-- **通用 `Tiles` 相似传递定理**（无需标签函数 `h : P → ℝ`）。 -/
theorem tiles_rep_transfer (p : Plan) (n : ℕ) {W W' : Set P} {A B : Part}
    (h : Tiles p.built W A B)
    (hA : ground A ⊆ p.pool) (hB : ground B ⊆ p.pool)
    (hW : p.pt n '' W ⊆ W') :
    Tiles p.built W' (p.rep n '' A) (p.rep n '' B) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact agrees_rep_transfer p n (h x hx y hy) (hA ⟨x, hx, rfl⟩) (hB ⟨y, hy, rfl⟩) hW

/-! ## 第三部分：`W = p.pool` 与 `W = p.built.K` 同集传递有效性判定 -/

/-- `W = W' = p.pool` 对任意复制层 `n : ℕ` 有效。 -/
theorem tiles_rep_transfer_pool (p : Plan) (n : ℕ) {A B : Part}
    (h : Tiles p.built p.pool A B)
    (hA : ground A ⊆ p.pool) (hB : ground B ⊆ p.pool) :
    Tiles p.built p.pool (p.rep n '' A) (p.rep n '' B) :=
  tiles_rep_transfer p n h hA hB (pt_image_pool_subset p n)

/-- `W = p.pool, W' = p.built.K` 对任意复制层 `n : ℕ` 亦有效。 -/
theorem tiles_rep_transfer_pool_to_K (p : Plan) (n : ℕ) {A B : Part}
    (h : Tiles p.built p.pool A B)
    (hA : ground A ⊆ p.pool) (hB : ground B ⊆ p.pool) :
    Tiles p.built p.built.K (p.rep n '' A) (p.rep n '' B) :=
  tiles_rep_transfer p n h hA hB (pt_image_pool_subset_K p n)

/-- `W = W' = p.built.K` 在 `n = 0` 时平凡成立（因 `p.pt 0 = id`）。 -/
theorem pt_image_K_subset_K_zero (p : Plan) : p.pt 0 '' p.built.K ⊆ p.built.K := by
  rintro _ ⟨z, hz, rfl⟩
  simpa [Plan.pt, simIter_zero] using hz

/-- `mirrorX p.E ∈ p.built.K`。 -/
theorem mirrorX_E_mem_K (p : Plan) : mirrorX p.E ∈ p.built.K := by
  have hE : p.E ∈ p.built.K := pool_subset_K p (Or.inr (mem_singleton p.E))
  exact mirrorX_mem_K p.built hE

/-- 显式计算 `p.pt 1 (mirrorX p.E) = vec2 ((1 - 2 * p.k) * p.E 0) (p.E 1)`。 -/
theorem pt_one_mirrorX_E_eq (p : Plan) :
    p.pt 1 (mirrorX p.E) = vec2 ((1 - 2 * p.k) * p.E 0) (p.E 1) := by
  change simStep p.E p.k (mirrorX p.E) = vec2 ((1 - 2 * p.k) * p.E 0) (p.E 1)
  apply PiLp.ext
  intro i
  fin_cases i
  · simp [simStep, conjY, mirrorX, vec2]; ring
  · simp [simStep, conjY, mirrorX, vec2]

/-- `p.pt 1 (mirrorX p.E)` 严格落入中央单位圆 `B(0, 1)` 内部。 -/
theorem pt_one_mirrorX_E_dist_zero_lt_one (p : Plan) :
    dist (0 : P) (p.pt 1 (mirrorX p.E)) < 1 := by
  have hn := (layout p).numbers
  have hex := hn.ex
  have hey := hn.ey
  have hk := p.width
  norm_num [DT.Lean20D.QBox.mem, DT.Lean20D.E0Box, DT.Lean20D.E1Box] at hex hey
  have hx_lo : (0 : ℝ) ≤ (1 - 2 * p.k) * p.E 0 := by nlinarith [hk.2, hex.1]
  have hx_hi : (1 - 2 * p.k) * p.E 0 ≤ 0.985 := by nlinarith [hk.1, hex.2]
  have hsq : dist (0 : P) (p.pt 1 (mirrorX p.E)) ^ 2 < 1 := by
    rw [pt_one_mirrorX_E_eq, dist_zero_left, norm2]
    norm_num [vec2]
    nlinarith [hx_lo, hx_hi, hey.1, hey.2]
  nlinarith [dist_nonneg (x := (0 : P)) (y := p.pt 1 (mirrorX p.E))]

/-- `p.pt 1 (mirrorX p.E)` 严格落入首层换向圆 `B(p.O, p.R)` 内部。 -/
theorem pt_one_mirrorX_E_dist_O_lt_R (p : Plan) :
    dist p.O (p.pt 1 (mirrorX p.E)) < p.R := by
  have hn := (layout p).numbers
  have hex := hn.ex
  have hey := hn.ey
  have hox := hn.ox
  have hoy := hn.oy
  have hrr := hn.rr
  have hk := p.width
  norm_num [DT.Lean20D.QBox.mem, DT.Lean20D.E0Box, DT.Lean20D.E1Box,
    DT.Lean20D.OStar0Box, DT.Lean20D.OStar1Box, DT.Lean20D.rStarBox] at hex hey hox hoy hrr
  have hx_lo : (0.980 : ℝ) ≤ (1 - 2 * p.k) * p.E 0 := by nlinarith [hk.2, hex.1]
  have hx_hi : (1 - 2 * p.k) * p.E 0 ≤ 0.985 := by nlinarith [hk.1, hex.2]
  have hsq : dist p.O (p.pt 1 (mirrorX p.E)) ^ 2 < p.R ^ 2 := by
    rw [pt_one_mirrorX_E_eq, dist_eq_norm, norm2]
    simp only [PiLp.sub_apply]
    norm_num [vec2]
    nlinarith [hx_lo, hx_hi, hey.1, hey.2, hox.1, hox.2, hoy.1, hoy.2, hrr.1]
  nlinarith [dist_nonneg (x := p.O) (y := p.pt 1 (mirrorX p.E)), p.rpos]

/-- `n = 1` 时，`p.pt 1 (mirrorX p.E) ∉ p.built.K`（违反中央单位圆全局空圆）。 -/
theorem not_pt_one_mirrorX_E_mem_K (p : Plan) :
    p.pt 1 (mirrorX p.E) ∉ p.built.K := by
  intro hmem
  have hemp := (RealConfigJointData.global_empty_all p.built .center).1 _ hmem
  change p.built.F_c.r ≤ dist p.built.F_c.center (p.pt 1 (mirrorX p.E)) at hemp
  rw [p.built.hc_center, p.built.hc_r] at hemp
  linarith [pt_one_mirrorX_E_dist_zero_lt_one p]

/-- 对任意 `n ≥ 1`，`p.pt n (mirrorX p.E) ∉ p.built.K`（违反第 `n - 1` 层换向圆全局空圆）。 -/
theorem not_pt_mirrorX_E_mem_K (p : Plan) {n : ℕ} (hn : 1 ≤ n) :
    p.pt n (mirrorX p.E) ∉ p.built.K := by
  intro hmem
  let j := n - 1
  have hsplit : n = j + 1 := (Nat.sub_add_cancel hn).symm
  have hemp := (RealConfigJointData.global_empty_all p.built (.right j)).1 _ hmem
  have hc : (p.built.F (.right j)).center = p.pt j p.O := by
    change (realConfigCircle p.built.F_c p.built.F₀ (realSim p.built.E p.built.k p.built.hk0)
      (.right j)).center = simIter p.E p.k j p.O
    exact realConfigCircle_center_right p.built.F_c p.built.F₀ p.built.E p.built.hk0 j
  have hr : (p.built.F (.right j)).r = p.k ^ j * p.R := by
    change (realConfigCircle p.built.F_c p.built.F₀ (realSim p.built.E p.built.k p.built.hk0)
      (.right j)).r = p.k ^ j * p.R
    exact realConfigCircle_r_right p.built.F_c p.built.F₀ p.built.E p.built.hk0 j
  rw [hc, hr] at hemp
  have hk0 : 0 < p.k := p.built.hk0
  have hdist_lt : dist (p.pt j p.O) (p.pt n (mirrorX p.E)) < p.k ^ j * p.R := by
    change dist (simIter p.E p.k j p.O) (simIter p.E p.k n (mirrorX p.E)) < p.k ^ j * p.R
    rw [hsplit, simIter_add, simIter_dist hk0.le j]
    exact mul_lt_mul_of_pos_left (pt_one_mirrorX_E_dist_O_lt_R p) (pow_pos hk0 j)
  linarith

/-- 对任意 `n ≥ 1`，`p.pt n '' p.built.K ⊆ p.built.K` 严格不成立。 -/
theorem not_pt_image_K_subset_K (p : Plan) {n : ℕ} (hn : 1 ≤ n) :
    ¬ (p.pt n '' p.built.K ⊆ p.built.K) := by
  intro hsub
  exact not_pt_mirrorX_E_mem_K p hn (hsub ⟨mirrorX p.E, mirrorX_E_mem_K p, rfl⟩)

/-- `p.pt n '' p.built.K ⊆ p.built.K` 的精确充要刻画：`↔ n = 0`。 -/
theorem pt_image_K_subset_K_iff (p : Plan) (n : ℕ) :
    p.pt n '' p.built.K ⊆ p.built.K ↔ n = 0 := by
  constructor
  · intro hsub
    by_contra hne
    exact not_pt_image_K_subset_K p (Nat.pos_of_ne_zero hne) hsub
  · rintro rfl
    exact pt_image_K_subset_K_zero p

/-- 汇总定理：对比 `p.pool` 与 `p.built.K` 两种障碍集的同集复制不变性。 -/
theorem pool_valid_and_K_invalid (p : Plan) :
    (∀ n : ℕ, p.pt n '' p.pool ⊆ p.pool) ∧
    (∀ n : ℕ, p.pt n '' p.pool ⊆ p.built.K) ∧
    (∀ n : ℕ, p.pt n '' p.built.K ⊆ p.built.K ↔ n = 0) :=
  ⟨pt_image_pool_subset p, pt_image_pool_subset_K p, pt_image_K_subset_K_iff p⟩

/-! ## 第四部分：`p.group` 移位推论 -/

/-- `p.rep` 满足加法半群律。 -/
theorem rep_add (p : Plan) (a b : ℕ) (x : Site) :
    p.rep (a + b) x = p.rep a (p.rep b x) := by
  unfold Plan.rep
  rw [simIter_add, labelIter_add]

/-- `p.rep n '' p.group i = p.group (n + i)`。 -/
theorem rep_image_group (p : Plan) (n i : ℕ) :
    p.rep n '' p.group i = p.group (n + i) := by
  unfold Plan.group
  rw [image_image]
  ext z
  simp only [mem_image, rep_add]

/-- 对任意 `i : ℕ`，`ground (p.group i) ⊆ p.pool`。 -/
theorem ground_group_subset_pool (p : Plan) (i : ℕ) :
    ground (p.group i) ⊆ p.pool := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact Or.inl (mem_iUnion.mpr ⟨i, ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩⟩)

/-- `p.group` 在 `p.pool` 上的任意层数 `Tiles` 移位。 -/
theorem tiles_group_shift (p : Plan) (n i j : ℕ)
    (h : Tiles p.built p.pool (p.group i) (p.group j)) :
    Tiles p.built p.pool (p.group (n + i)) (p.group (n + j)) := by
  rw [← rep_image_group p n i, ← rep_image_group p n j]
  exact tiles_rep_transfer_pool p n h
    (ground_group_subset_pool p i) (ground_group_subset_pool p j)

/-- `p.group` 从 `p.pool` 移位并加强至 `p.built.K`。 -/
theorem tiles_group_shift_to_K (p : Plan) (n i j : ℕ)
    (h : Tiles p.built p.pool (p.group i) (p.group j)) :
    Tiles p.built p.built.K (p.group (n + i)) (p.group (n + j)) := by
  rw [← rep_image_group p n i, ← rep_image_group p n j]
  exact tiles_rep_transfer_pool_to_K p n h
    (ground_group_subset_pool p i) (ground_group_subset_pool p j)

#print axioms agrees_rep_transfer
#print axioms tiles_rep_transfer
#print axioms tiles_rep_transfer_pool
#print axioms tiles_rep_transfer_pool_to_K
#print axioms pt_image_pool_subset
#print axioms not_pt_one_mirrorX_E_mem_K
#print axioms not_pt_mirrorX_E_mem_K
#print axioms not_pt_image_K_subset_K
#print axioms pt_image_K_subset_K_iff
#print axioms pool_valid_and_K_invalid
#print axioms tiles_group_shift
#print axioms tiles_group_shift_to_K

end
end DT.Lean23J
