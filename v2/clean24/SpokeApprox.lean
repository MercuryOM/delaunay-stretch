import Fans
import Spoke
open Filter Topology Set
open scoped RealInnerProductSpace Classical
namespace DT
noncomputable section

/-- Continuity of the circular arc parameterization `F.atAngle : ℝ → P`. -/
theorem CircleChart.continuous_atAngle (F : CircleChart) : Continuous F.atAngle := by
  have h0 : Continuous fun t => F.atAngle t 0 := by
    have heq : (fun t => F.atAngle t 0) = fun t => F.center 0 + F.r * Real.cos t :=
      funext F.x
    rw [heq]
    fun_prop
  have h1 : Continuous fun t => F.atAngle t 1 := by
    have heq : (fun t => F.atAngle t 1) = fun t => F.center 1 + F.r * Real.sin t :=
      funext F.y
    rw [heq]
    fun_prop
  have heq : F.atAngle = fun t => WithLp.toLp 2 (fun i : Fin 2 => F.atAngle t i) := by
    funext t
    apply PiLp.ext
    intro i
    rfl
  rw [heq]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact h0
  · exact h1

/-- Derives `DT.Spokes T F l r apex` from:
    1. Continuity of the circular arc parameterization `F.atAngle`,
    2. For every mesh level n and every interior grid sample s ∈ grid n ∩ Ioo l r,
       the fixed apex `F.atAngle apex` has a mesh edge in `T n` to `F.atAngle s`,
    3. The parameter mesh spacing `ε n → 0` covers every interior point t ∈ Ioo l r
       within distance `ε n` for all sufficiently large n.
    Does NOT take `Spokes` as a hypothesis.
    Still missing (not proved here): existence of the actual finite Delaunay meshes `T n`
    whose cocircular switching-face triangulation realizes `h_edges` and `h_grid`. -/
theorem spokes_of_grid_approx
    {T : ℕ → Mesh} {F : CircleChart} {l r apex : ℝ}
    {grid : ℕ → Set ℝ} {ε : ℕ → ℝ}
    (hε_lim : Tendsto ε atTop (𝓝 0))
    (h_edges : ∀ n, ∀ s ∈ grid n, s ∈ Ioo l r → (T n).edge (F.atAngle apex) (F.atAngle s))
    (h_grid : ∀ t ∈ Ioo l r, ∀ᶠ n in atTop, ∃ s ∈ grid n, |s - t| ≤ ε n) :
    Spokes T F l r apex := by
  classical
  intro t ht
  have hδ : 0 < min (t - l) (r - t) := lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
  have hε_small : ∀ᶠ n in atTop, ε n < min (t - l) (r - t) :=
    hε_lim.eventually (gt_mem_nhds hδ)
  have hcomb : ∀ᶠ n in atTop, ∃ s ∈ grid n, |s - t| ≤ ε n ∧ s ∈ Ioo l r := by
    filter_upwards [h_grid t ht, hε_small] with n ⟨s, hs, hdist⟩ hlt
    have h1 : ε n < t - l := lt_of_lt_of_le hlt (min_le_left _ _)
    have h2 : ε n < r - t := lt_of_lt_of_le hlt (min_le_right _ _)
    obtain ⟨hlo, hhi⟩ := abs_le.mp hdist
    exact ⟨s, hs, hdist, ⟨by linarith, by linarith⟩⟩
  let s_seq : ℕ → ℝ := fun n =>
    if h : ∃ s ∈ grid n, |s - t| ≤ ε n ∧ s ∈ Ioo l r then Classical.choose h else t
  refine ⟨fun n => F.atAngle (s_seq n), ?_, ?_⟩
  · have hs_lim : Tendsto s_seq atTop (𝓝 t) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      have hε_η : ∀ᶠ n in atTop, ε n < η := hε_lim.eventually (gt_mem_nhds hη)
      obtain ⟨N, hN⟩ := (hcomb.and hε_η).exists_forall_of_atTop
      refine ⟨N, fun n hn => ?_⟩
      obtain ⟨hex, hlt⟩ := hN n hn
      have hspec := Classical.choose_spec hex
      rw [Real.dist_eq]
      dsimp [s_seq]
      rw [dite_eq_left hex]
      exact lt_of_le_of_lt hspec.2.1 hlt
    exact (F.continuous_atAngle.tendsto t).comp hs_lim
  · filter_upwards [hcomb] with n hex
    have hspec := Classical.choose_spec hex
    dsimp [s_seq]
    rw [dite_eq_left hex]
    exact h_edges n _ hspec.1 hspec.2.2

/-! ## Lean10F：同一空圆面上的有限扇形网格、互不真交叉、共享空圆证书与全局面重剖分 -/

/-! ### 1. 空圆弦几何与基础定向引理 -/

/-- 圆周参数化上的每一点到圆心距离恒等于半径 `F.r`。 -/
theorem CircleChart.dist_center_atAngle (F : CircleChart) (t : ℝ) :
    dist F.center (F.atAngle t) = F.r := by
  have hsq : dist F.center (F.atAngle t) ^ 2 = F.r ^ 2 := by
    rw [dist_eq_norm, norm2]
    simp only [PiLp.sub_apply, F.x, F.y]
    have hcs := Real.cos_sq_add_sin_sq t
    nlinarith
  nlinarith [dist_nonneg (x := F.center) (y := F.atAngle t), F.pos]

/-- 跨度小于 `2π` 的两个不同角度在圆周 `F` 上对应不同点。 -/
theorem CircleChart.atAngle_ne_of_lt {F : CircleChart} {a b : ℝ}
    (hab : a < b) (hba : b < a + 2 * Real.pi) :
    F.atAngle a ≠ F.atAngle b := by
  intro heq
  have hsq : dist (F.atAngle a) (F.atAngle b) ^ 2 =
      4 * F.r ^ 2 * Real.sin ((b - a) / 2) ^ 2 := by
    rw [dist_eq_norm, norm2]
    simp only [PiLp.sub_apply, F.x, F.y, add_sub_add_left_eq_sub, ← mul_sub,
      Real.cos_sub_cos, Real.sin_sub_sin]
    have hcs := Real.sin_sq_add_cos_sq ((a + b) / 2)
    have hsin_neg : Real.sin ((a - b) / 2) = -Real.sin ((b - a) / 2) := by
      rw [← Real.sin_neg]; congr 1; ring
    rw [hsin_neg]
    nlinarith
  have h0 : dist (F.atAngle a) (F.atAngle b) ^ 2 = 0 := by rw [heq, dist_self]; norm_num
  have hsin : 0 < Real.sin ((b - a) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hpos : 0 < 4 * F.r ^ 2 * Real.sin ((b - a) / 2) ^ 2 :=
    mul_pos (mul_pos (by norm_num) (pow_pos F.pos 2)) (pow_pos hsin 2)
  linarith

/-- 圆周上两点之间的开弦严格落于开圆盘内部。 -/
theorem CircleChart.dist_center_lt_of_inside {F : CircleChart} {x y z : P}
    (hx : dist F.center x = F.r) (hy : dist F.center y = F.r)
    (hne : x ≠ y) (hz : Inside x z y) :
    dist F.center z < F.r := by
  obtain ⟨t, ht0, ht1, rfl⟩ := param hz
  have hvar := variance x y F.center t
  rw [hx, hy] at hvar
  have hpos : 0 < t * (1 - t) * dist x y ^ 2 :=
    mul_pos (mul_pos ht0 (sub_pos.mpr ht1)) (pow_pos (dist_pos.mpr hne) 2)
  have hsq_lt : dist F.center (along x y t) ^ 2 < F.r ^ 2 := by linarith
  nlinarith [dist_nonneg (x := F.center) (y := along x y t), F.pos]

/-- 只要有限点集 `S` 在开圆盘 `B(F.center, F.r)` 内为空，圆周上任意非退化弦自动满足 `Clear S`。 -/
theorem CircleChart.clear_of_empty {F : CircleChart} {S : Finset P}
    (hempty : ∀ z ∈ S, F.r ≤ dist F.center z)
    {x y : P} (hx : dist F.center x = F.r) (hy : dist F.center y = F.r) (hne : x ≠ y) :
    Clear S x y := by
  intro z hz hinside
  have hlt := F.dist_center_lt_of_inside hx hy hne hinside
  linarith [hempty z hz]

/-- 只要有限点集 `S` 在开圆盘内为空，圆周上任意弦均共享同一空圆证书 `c = F.center`。 -/
theorem CircleChart.emptyDisk_of_empty {F : CircleChart} {S : Finset P}
    (hempty : ∀ z ∈ S, F.r ≤ dist F.center z)
    {x y : P} (hx : dist F.center x = F.r) (hy : dist F.center y = F.r) :
    EmptyDisk S x y :=
  ⟨F.center, by rw [hx, hy], fun z hz => by rw [hx]; exact hempty z hz⟩

theorem inside_symm {x z y : P} (h : Inside x z y) : Inside y z x := by
  obtain ⟨hzx, hzy, hbet⟩ := h
  refine ⟨hzy, hzx, ?_⟩
  unfold Between at *
  rw [dist_comm y x, hbet, dist_comm x z, dist_comm z y, add_comm]

theorem inside_ne_ends {x z y : P} (h : Inside x z y) : x ≠ y := by
  intro hxy
  subst hxy
  obtain ⟨hzx, _, hbet⟩ := h
  unfold Between at hbet
  rw [dist_self, dist_comm z x] at hbet
  have hpos : 0 < dist x z := dist_pos.mpr hzx.symm
  linarith

theorem turn_along_right (a b x y : P) (t : ℝ) :
    turn a b (along x y t) = (1 - t) * turn a b x + t * turn a b y := by
  simp only [turn, along, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem turn_eq_zero_of_inside {x z y : P} (h : Inside x z y) : turn x y z = 0 := by
  obtain ⟨t, _, _, rfl⟩ := param h
  rw [turn_along_right]
  simp only [turn]
  ring

theorem not_inside_both_of_turn_ne_zero {u v w z : P}
    (ht : turn u v w ≠ 0) (h1 : Inside u z v) (h2 : Inside u z w) : False := by
  obtain ⟨t, ht0, _, rfl⟩ := param h1
  have h0 : turn u w (along u v t) = 0 := turn_eq_zero_of_inside h2
  rw [turn_along_right] at h0
  have hu : turn u w u = 0 := by simp [turn]
  have hswap : turn u w v = -turn u v w := by simp [turn]; ring
  rw [hu, hswap] at h0
  have hmul : t * turn u v w = 0 := by linarith
  exact ht ((mul_eq_zero.mp hmul).resolve_left ht0.ne')

theorem not_inside_both_of_same_side_pos {x y a b z : P}
    (ha : 0 < turn x y a) (hb : 0 < turn x y b)
    (h1 : Inside x z y) (h2 : Inside a z b) : False := by
  obtain ⟨t, ht0, ht1, rfl⟩ := param h2
  have h0 : turn x y (along a b t) = 0 := turn_eq_zero_of_inside h1
  rw [turn_along_right] at h0
  have hpos : 0 < (1 - t) * turn x y a + t * turn x y b :=
    add_pos (mul_pos (sub_pos.mpr ht1) ha) (mul_pos ht0 hb)
  linarith

theorem inside_of_inside_along {x z y : P} {t : ℝ}
    (h : Inside x z y) (ht0 : 0 < t) (ht1 : t < 1) :
    Inside x (along z x t) y := by
  have hne : x ≠ y := inside_ne_ends h
  obtain ⟨u, hu0, hu1, rfl⟩ := param h
  have heq : along (along x y u) x t = along x y ((1 - t) * u) := by
    unfold along; module
  rw [heq]
  refine inside_at hne (mul_pos (sub_pos.mpr ht1) hu0) ?_
  nlinarith

theorem barycentric_eq (A B C p : P) :
    (turn A B C) • p = (turn B C p) • A + (turn C A p) • B + (turn A B p) • C := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [turn] <;> ring

theorem barycentric_sum (A B C p : P) :
    turn B C p + turn C A p + turn A B p = turn A B C := by
  simp only [turn]
  ring

theorem exists_along_of_turn_eq_zero {a b w : P} (hne : a ≠ b) (ht : turn a b w = 0) :
    ∃ s : ℝ, w = along a b s := by
  let d : P := b - a
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne.symm
  have hnd2_pos : 0 < ‖d‖ ^ 2 := pow_pos (norm_pos_iff.mpr hd_ne) 2
  let s : ℝ := ⟪w - a, d⟫ / ‖d‖ ^ 2
  refine ⟨s, ?_⟩
  apply PiLp.ext
  intro i
  simp only [along, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, s]
  apply mul_left_cancel₀ hnd2_pos.ne'
  have hmul : ‖d‖ ^ 2 * (⟪w - a, d⟫ / ‖d‖ ^ 2) = ⟪w - a, d⟫ :=
    mul_div_cancel₀ _ hnd2_pos.ne'
  have hcoord : ‖d‖ ^ 2 * w i =
      ‖d‖ ^ 2 * ((1 - ⟪w - a, d⟫ / ‖d‖ ^ 2) * a i + (⟪w - a, d⟫ / ‖d‖ ^ 2) * b i) := by
    have hlin : ‖d‖ ^ 2 * ((1 - ⟪w - a, d⟫ / ‖d‖ ^ 2) * a i + (⟪w - a, d⟫ / ‖d‖ ^ 2) * b i) =
        ‖d‖ ^ 2 * a i + ⟪w - a, d⟫ * (b i - a i) := by
      calc
        ‖d‖ ^ 2 * ((1 - ⟪w - a, d⟫ / ‖d‖ ^ 2) * a i + (⟪w - a, d⟫ / ‖d‖ ^ 2) * b i)
            = ‖d‖ ^ 2 * a i + (‖d‖ ^ 2 * (⟪w - a, d⟫ / ‖d‖ ^ 2)) * (b i - a i) := by ring
        _ = ‖d‖ ^ 2 * a i + ⟪w - a, d⟫ * (b i - a i) := by rw [hmul]
    rw [hlin]
    have hnorm2 : ‖d‖ ^ 2 = (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := by
      rw [norm2]; simp [d]; ring
    have hdot2 : ⟪w - a, d⟫ = (w 0 - a 0) * (b 0 - a 0) + (w 1 - a 1) * (b 1 - a 1) := by
      rw [dot2]; simp [d]
    rw [hnorm2, hdot2]
    unfold turn at ht
    fin_cases i
    · change ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) * w 0 =
        ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) * a 0 +
          ((w 0 - a 0) * (b 0 - a 0) + (w 1 - a 1) * (b 1 - a 1)) * (b 0 - a 0)
      have h0 := congrArg (fun v : ℝ => (b 1 - a 1) * v) ht
      dsimp at h0
      linarith
    · change ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) * w 1 =
        ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) * a 1 +
          ((w 0 - a 0) * (b 0 - a 0) + (w 1 - a 1) * (b 1 - a 1)) * (b 1 - a 1)
      have h1 := congrArg (fun v : ℝ => (b 0 - a 0) * v) ht
      dsimp at h1
      linarith
  exact hcoord

private lemma exists_sign_change :
    ∀ {n : ℕ}, 1 ≤ n → ∀ f : ℕ → ℝ, 0 ≤ f 0 → f n ≤ 0 →
      ∃ j < n, 0 ≤ f j ∧ f (j + 1) ≤ 0
  | 0, hn, _, _, _ => by omega
  | 1, _, f, h0, h1 => ⟨0, by omega, h0, h1⟩
  | k + 2, _, f, h0, hlast => by
    by_cases hmid : f (k + 1) ≤ 0
    · obtain ⟨j, hj, hfj, hfj1⟩ := exists_sign_change (n := k + 1) (by omega) f h0 hmid
      exact ⟨j, by omega, hfj, hfj1⟩
    · exact ⟨k + 1, by omega, le_of_not_ge hmid, hlast⟩

/-! ### 2. 同一空圆面上按角严格有序的有限采样 `CircleSample` 与扇形三角剖分 -/

/-- 同一空圆面 `F` 上按角严格递增的有限采样（至少 2 点，跨度 `< 2π`），并指定扇形顶点索引 `apexIdx`。 -/
structure CircleSample (F : CircleChart) where
  m : ℕ
  hm : 2 ≤ m
  ang : Fin m → ℝ
  strictMono : StrictMono ang
  span_lt : ang ⟨m - 1, by omega⟩ < ang ⟨0, by omega⟩ + 2 * Real.pi
  apexIdx : Fin m

namespace CircleSample

variable {F : CircleChart} (C : CircleSample F)

/-- 第 `i` 个采样点的平面坐标。 -/
def pt (i : Fin C.m) : P := F.atAngle (C.ang i)

/-- 指定的扇形顶点。 -/
def apex : P := C.pt C.apexIdx

/-- 有限采样点集。 -/
def sites : Finset P := Finset.univ.image C.pt

/-- 逆时针循环后继索引。 -/
def next (i : Fin C.m) : Fin C.m :=
  ⟨(i.val + 1) % C.m, Nat.mod_lt _ (by have := C.hm; omega)⟩

/-- 逆时针循环前驱索引。 -/
def prev (i : Fin C.m) : Fin C.m :=
  ⟨(i.val + C.m - 1) % C.m, Nat.mod_lt _ (by have := C.hm; omega)⟩

/-- 从指定顶点 `apexIdx` 出发的扇形辐条（spoke）索引关系。 -/
def IsSpokeIdx (i j : Fin C.m) : Prop :=
  i ≠ j ∧ (i = C.apexIdx ∨ j = C.apexIdx)

/-- 圆周多边形相邻边界弦（rim）索引关系。 -/
def IsRimIdx (i j : Fin C.m) : Prop :=
  j = C.next i ∨ i = C.next j

/-- 完整扇形三角剖分边索引关系（辐条 ∪ 循环边界弦）。 -/
def IsFanIdx (i j : Fin C.m) : Prop :=
  C.IsSpokeIdx i j ∨ C.IsRimIdx i j

/-- 扇形辐条边（点对形式）。 -/
def SpokeEdge (x y : P) : Prop :=
  ∃ i j : Fin C.m, C.IsSpokeIdx i j ∧ x = C.pt i ∧ y = C.pt j

/-- 循环边界边（点对形式）。 -/
def RimEdge (x y : P) : Prop :=
  ∃ i j : Fin C.m, C.IsRimIdx i j ∧ x = C.pt i ∧ y = C.pt j

/-- 完整扇形三角剖分边（点对形式）。 -/
def FanEdge (x y : P) : Prop :=
  ∃ i j : Fin C.m, C.IsFanIdx i j ∧ x = C.pt i ∧ y = C.pt j

theorem dist_center_pt (i : Fin C.m) : dist F.center (C.pt i) = F.r :=
  F.dist_center_atAngle (C.ang i)

theorem ang_span_lt (i j : Fin C.m) : C.ang j < C.ang i + 2 * Real.pi := by
  have h0 : C.ang ⟨0, by have := C.hm; omega⟩ ≤ C.ang i :=
    C.strictMono.monotone (show (⟨0, by have := C.hm; omega⟩ : Fin C.m) ≤ i from Nat.zero_le i.val)
  have hlast : C.ang j ≤ C.ang ⟨C.m - 1, by have := C.hm; omega⟩ :=
    C.strictMono.monotone (show j ≤ ⟨C.m - 1, by have := C.hm; omega⟩ from by
      change j.val ≤ C.m - 1; omega)
  linarith [C.span_lt]

theorem pt_injective : Function.Injective C.pt := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact F.atAngle_ne_of_lt (C.strictMono hlt) (C.ang_span_lt i j) hij
  · exact F.atAngle_ne_of_lt (C.strictMono hgt) (C.ang_span_lt j i) hij.symm

theorem pt_mem_sites (i : Fin C.m) : C.pt i ∈ C.sites :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

theorem apex_mem_sites : C.apex ∈ C.sites := C.pt_mem_sites C.apexIdx

theorem empty_sites : ∀ z ∈ C.sites, F.r ≤ dist F.center z := by
  intro z hz
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
  rw [C.dist_center_pt i]

theorem next_ne (i : Fin C.m) : C.next i ≠ i := by
  intro h
  have hval : (i.val + 1) % C.m = i.val := congrArg Fin.val h
  have hm := C.hm
  by_cases hlast : i.val + 1 < C.m
  · rw [Nat.mod_eq_of_lt hlast] at hval; omega
  · have : i.val + 1 = C.m := by omega
    rw [this, Nat.mod_self] at hval; omega

theorem next_prev (i : Fin C.m) : C.next (C.prev i) = i := by
  apply Fin.ext
  change (((i.val + C.m - 1) % C.m) + 1) % C.m = i.val
  have hm := C.hm
  by_cases hi : i.val = 0
  · rw [hi]; simp only [zero_add]
    rw [Nat.mod_eq_of_lt (show C.m - 1 < C.m by omega)]
    have : C.m - 1 + 1 = C.m := by omega
    rw [this, Nat.mod_self]
  · have h1 : i.val + C.m - 1 = (i.val - 1) + C.m := by omega
    have hlt : i.val - 1 < C.m := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    have h2 : i.val - 1 + 1 = i.val := by omega
    rw [h2, Nat.mod_eq_of_lt i.isLt]

theorem prev_ne (i : Fin C.m) : C.prev i ≠ i := by
  intro h
  have := congrArg C.next h
  rw [C.next_prev] at this
  exact C.next_ne i this.symm

theorem turn_pos_of_lt {i j k : Fin C.m} (hij : i < j) (hjk : j < k) :
    0 < turn (C.pt i) (C.pt j) (C.pt k) :=
  order_turn F (C.strictMono hij) (C.strictMono hjk) (C.ang_span_lt i k)

theorem turn_ne_zero_of_distinct {i j k : Fin C.m} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    turn (C.pt i) (C.pt j) (C.pt k) ≠ 0 := by
  have rev (a b c : P) : turn a c b = -turn a b c := by simp [turn]; ring
  have swap12 (a b c : P) : turn b a c = -turn a b c := by simp [turn]; ring
  have cyc (a b c : P) : turn c a b = turn a b c := by simp [turn]; ring
  rcases lt_or_gt_of_ne hij with h1 | h1 <;>
  rcases lt_or_gt_of_ne hjk with h2 | h2 <;>
  rcases lt_or_gt_of_ne hik with h3 | h3
  · exact (C.turn_pos_of_lt h1 h2).ne'
  · exact absurd (h1.trans h2) h3.asymm
  · rw [rev]; exact neg_ne_zero.mpr (C.turn_pos_of_lt h3 h2).ne'
  · rw [← cyc]; exact (C.turn_pos_of_lt h3 h1).ne'
  · rw [swap12]; exact neg_ne_zero.mpr (C.turn_pos_of_lt h1 h3).ne'
  · rw [cyc]; exact (C.turn_pos_of_lt h2 h3).ne'
  · exact absurd (h2.trans h1) h3.asymm
  · rw [← cyc, rev]; exact neg_ne_zero.mpr (C.turn_pos_of_lt h2 h1).ne'

/-- 关键凸性引理：对任意循环相邻边界弦 `(k, next k)`，其余所有采样点严格位于其正向（左侧）半平面。 -/
theorem turn_rim_pos {k j : Fin C.m} (hjk : j ≠ k) (hjn : j ≠ C.next k) :
    0 < turn (C.pt k) (C.pt (C.next k)) (C.pt j) := by
  have cyc (a b c : P) : turn c a b = turn a b c := by simp [turn]; ring
  have hm := C.hm
  by_cases hlast : k.val + 1 < C.m
  · have hnext_val : (C.next k).val = k.val + 1 := Nat.mod_eq_of_lt hlast
    have hk_lt : k < C.next k := by
      change k.val < (C.next k).val; omega
    rcases lt_or_gt_of_ne hjk with hj_lt | hj_gt
    · rw [← cyc]
      exact C.turn_pos_of_lt hj_lt hk_lt
    · have hnj : C.next k < j := by
        change (C.next k).val < j.val
        have h1 : k.val < j.val := hj_gt
        have h2 : j.val ≠ (C.next k).val := fun e => hjn (Fin.ext e)
        omega
      exact C.turn_pos_of_lt hk_lt hnj
  · have hk_eq : k.val = C.m - 1 := by omega
    have hnext_val : (C.next k).val = 0 := by
      change (k.val + 1) % C.m = 0
      have : k.val + 1 = C.m := by omega
      rw [this, Nat.mod_self]
    have hnj : C.next k < j := by
      change (C.next k).val < j.val
      have : j.val ≠ 0 := fun e => hjn (Fin.ext (by omega))
      omega
    have hjk' : j < k := by
      change j.val < k.val
      have : j.val ≠ C.m - 1 := fun e => hjk (Fin.ext (by omega))
      omega
    rw [cyc]
    exact C.turn_pos_of_lt hnj hjk'

theorem turn_rim_nonneg (k j : Fin C.m) :
    0 ≤ turn (C.pt k) (C.pt (C.next k)) (C.pt j) := by
  by_cases h1 : j = k
  · subst h1; simp [turn]
  · by_cases h2 : j = C.next k
    · subst h2
      have hz : turn (C.pt k) (C.pt (C.next k)) (C.pt (C.next k)) = 0 := by simp [turn]; ring
      rw [hz]
    · exact (C.turn_rim_pos h1 h2).le

theorem isFanIdx_ne {i j : Fin C.m} (h : C.IsFanIdx i j) : i ≠ j := by
  rcases h with ⟨hne, _⟩ | (rfl | rfl)
  · exact hne
  · exact (C.next_ne i).symm
  · exact C.next_ne j

theorem isFanIdx_symm {i j : Fin C.m} (h : C.IsFanIdx i j) : C.IsFanIdx j i := by
  rcases h with ⟨hne, h1 | h2⟩ | (h1 | h2)
  · exact Or.inl ⟨hne.symm, Or.inr h1⟩
  · exact Or.inl ⟨hne.symm, Or.inl h2⟩
  · exact Or.inr (Or.inr h1)
  · exact Or.inr (Or.inl h2)

theorem fanEdge_symm {x y : P} (h : C.FanEdge x y) : C.FanEdge y x := by
  obtain ⟨i, j, hij, rfl, rfl⟩ := h
  exact ⟨j, i, C.isFanIdx_symm hij, rfl, rfl⟩

theorem fanEdge_ends {x y : P} (h : C.FanEdge x y) :
    x ∈ C.sites ∧ y ∈ C.sites ∧ x ≠ y := by
  obtain ⟨i, j, hij, rfl, rfl⟩ := h
  exact ⟨C.pt_mem_sites i, C.pt_mem_sites j, fun e => C.isFanIdx_ne hij (C.pt_injective e)⟩

theorem spokeEdge_imp_fanEdge {x y : P} (h : C.SpokeEdge x y) : C.FanEdge x y := by
  obtain ⟨i, j, hij, hx, hy⟩ := h
  exact ⟨i, j, Or.inl hij, hx, hy⟩

theorem rimEdge_imp_fanEdge {x y : P} (h : C.RimEdge x y) : C.FanEdge x y := by
  obtain ⟨i, j, hij, hx, hy⟩ := h
  exact ⟨i, j, Or.inr hij, hx, hy⟩

/-- 同一空圆面上完整扇形连边（辐条 + 循环边界弦）满足 `Mesh.plane`：任意两边不在内点处相交除非是同一无向边。 -/
theorem fanEdge_plane {x y a b z : P}
    (e1 : C.FanEdge x y) (e2 : C.FanEdge a b)
    (h1 : Inside x z y) (h2 : Inside a z b) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  obtain ⟨i, j, hij, rfl, rfl⟩ := e1
  obtain ⟨u, v, huv, rfl, rfl⟩ := e2
  have hne_ij : i ≠ j := C.isFanIdx_ne hij
  have hne_uv : u ≠ v := C.isFanIdx_ne huv
  by_cases hiu : i = u
  · subst hiu
    by_cases hjv : j = v
    · subst hjv; exact Or.inl ⟨rfl, rfl⟩
    · exact (not_inside_both_of_turn_ne_zero
        (C.turn_ne_zero_of_distinct hne_ij hne_uv hjv) h1 h2).elim
  · by_cases hiv : i = v
    · subst hiv
      by_cases hju : j = u
      · subst hju; exact Or.inr ⟨rfl, rfl⟩
      · exact (not_inside_both_of_turn_ne_zero
          (C.turn_ne_zero_of_distinct hne_ij hne_uv.symm hju) h1 (inside_symm h2)).elim
    · by_cases hju : j = u
      · subst hju
        exact (not_inside_both_of_turn_ne_zero
          (C.turn_ne_zero_of_distinct hne_ij.symm hne_uv hiv) (inside_symm h1) h2).elim
      · by_cases hjv : j = v
        · subst hjv
          exact (not_inside_both_of_turn_ne_zero
            (C.turn_ne_zero_of_distinct hne_ij.symm hne_uv.symm hiu)
            (inside_symm h1) (inside_symm h2)).elim
        · -- 四顶点两两不同：两扇形边不能同时是辐条（否则共享 apexIdx），因此必至少有一条是循环边界边
          have hrim : C.IsRimIdx i j ∨ C.IsRimIdx u v := by
            rcases hij with ⟨_, hia | hja⟩ | hrim1
            · rcases huv with ⟨_, hua | hva⟩ | hrim2
              · exact absurd (hia.trans hua.symm) hiu
              · exact absurd (hia.trans hva.symm) hiv
              · exact Or.inr hrim2
            · rcases huv with ⟨_, hua | hva⟩ | hrim2
              · exact absurd (hja.trans hua.symm) hju
              · exact absurd (hja.trans hva.symm) hjv
              · exact Or.inr hrim2
            · exact Or.inl hrim1
          rcases hrim with (rfl | rfl) | (rfl | rfl)
          · exact (not_inside_both_of_same_side_pos
              (C.turn_rim_pos (Ne.symm hiu) (Ne.symm hju))
              (C.turn_rim_pos (Ne.symm hiv) (Ne.symm hjv)) h1 h2).elim
          · exact (not_inside_both_of_same_side_pos
              (C.turn_rim_pos (Ne.symm hju) (Ne.symm hiu))
              (C.turn_rim_pos (Ne.symm hjv) (Ne.symm hiv)) (inside_symm h1) h2).elim
          · exact (not_inside_both_of_same_side_pos
              (C.turn_rim_pos hiu hiv)
              (C.turn_rim_pos hju hjv) h2 h1).elim
          · exact (not_inside_both_of_same_side_pos
              (C.turn_rim_pos hiv hiu)
              (C.turn_rim_pos hjv hju) (inside_symm h2) h1).elim

/-- 推论 1：完整扇形连边（特别是从指定顶点出发的任意两条扇形辐条）互不 `Cuts` 真交叉。 -/
theorem fanEdge_not_cuts {x y a b : P} (e1 : C.FanEdge x y) (e2 : C.FanEdge a b) :
    ¬ Cuts x y a b := by
  intro hcuts
  obtain ⟨z, h1, h2⟩ := cuts_intersect hcuts
  have hpos := hcuts.1
  rcases C.fanEdge_plane e1 e2 h1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [turn] at hpos
  · simp [turn, mul_comm] at hpos

/-- 推论 2：完整扇形连边互不 `Crosses` 真交叉。 -/
theorem fanEdge_not_crosses {x y a b : P} (e1 : C.FanEdge x y) (e2 : C.FanEdge a b) :
    ¬ Crosses x y a b := by
  intro hcr
  rcases proper_cut hcr.1 hcr.2 with h | h
  · exact C.fanEdge_not_cuts e1 e2 h
  · exact C.fanEdge_not_cuts e1 (C.fanEdge_symm e2) h

/-- 推论 3：从指定顶点 `C.apex` 出发的任意两条扇形辐条互不真交叉（同时涵盖 `plane`、`¬ Cuts`、`¬ Crosses`）。 -/
theorem spokeEdge_noncrossing {x y a b : P} (e1 : C.SpokeEdge x y) (e2 : C.SpokeEdge a b) :
    (∀ z, Inside x z y → Inside a z b → (x = a ∧ y = b) ∨ (x = b ∧ y = a)) ∧
    ¬ Cuts x y a b ∧ ¬ Crosses x y a b :=
  ⟨fun _ h1 h2 => C.fanEdge_plane (C.spokeEdge_imp_fanEdge e1) (C.spokeEdge_imp_fanEdge e2) h1 h2,
   C.fanEdge_not_cuts (C.spokeEdge_imp_fanEdge e1) (C.spokeEdge_imp_fanEdge e2),
   C.fanEdge_not_crosses (C.spokeEdge_imp_fanEdge e1) (C.spokeEdge_imp_fanEdge e2)⟩

/-- 共享空圆证书定理：对任意满足开圆盘空性 `∀ z ∈ S, F.r ≤ dist F.center z` 的有限点集 `S`
    （不仅限于单面点集，也包含任意外部点集），所有扇形连边共享同一空圆心 `c = F.center`。 -/
theorem fanEdge_shared_emptyDisk {S : Finset P}
    (hempty : ∀ z ∈ S, F.r ≤ dist F.center z) :
    ∃ c : P, ∀ x y, C.FanEdge x y →
      dist c x = dist c y ∧ ∀ z ∈ S, dist c x ≤ dist c z := by
  refine ⟨F.center, fun x y hxy => ?_⟩
  obtain ⟨i, j, _, rfl, rfl⟩ := hxy
  rw [C.dist_center_pt i, C.dist_center_pt j]
  exact ⟨rfl, hempty⟩

/-- 单边形式的空圆性 `EmptyDisk S` 与无内点性 `Clear S`。 -/
theorem fanEdge_emptyDisk {S : Finset P}
    (hempty : ∀ z ∈ S, F.r ≤ dist F.center z) {x y : P} (hxy : C.FanEdge x y) :
    EmptyDisk S x y := by
  obtain ⟨i, j, _, rfl, rfl⟩ := hxy
  exact F.emptyDisk_of_empty hempty (C.dist_center_pt i) (C.dist_center_pt j)

theorem fanEdge_clear {S : Finset P}
    (hempty : ∀ z ∈ S, F.r ≤ dist F.center z) {x y : P} (hxy : C.FanEdge x y) :
    Clear S x y := by
  obtain ⟨i, j, hij, rfl, rfl⟩ := hxy
  exact F.clear_of_empty hempty (C.dist_center_pt i) (C.dist_center_pt j)
    (fun e => C.isFanIdx_ne hij (C.pt_injective e))

/-- 极大性引理：圆周上任何非扇形弦 `(C.pt i, C.pt j)` 必定被某条从 `C.apex` 出发的扇形辐条严格穿透。 -/
theorem exists_crossing_spoke_of_not_fan {i j : Fin C.m}
    (hne : i ≠ j) (hnot : ¬ C.IsFanIdx i j) :
    ∃ k : Fin C.m, C.IsSpokeIdx C.apexIdx k ∧
      ∃ z : P, Inside (C.pt i) z (C.pt j) ∧ Inside C.apex z (C.pt k) := by
  have hm := C.hm
  have h_ordered : ∀ {a b : Fin C.m}, a < b → ¬ C.IsFanIdx a b →
      ∃ k : Fin C.m, C.IsSpokeIdx C.apexIdx k ∧
        ∃ z : P, Inside (C.pt a) z (C.pt b) ∧ Inside C.apex z (C.pt k) := by
    intro a b hab hnab
    have ha_ne : a ≠ C.apexIdx := fun h => hnab (Or.inl ⟨hab.ne, Or.inl h⟩)
    have hb_ne : b ≠ C.apexIdx := fun h => hnab (Or.inl ⟨hab.ne, Or.inr h⟩)
    have hnot_next : b ≠ C.next a := fun h => hnab (Or.inr (Or.inl h))
    have hnot_prev : a ≠ C.next b := fun h => hnab (Or.inr (Or.inr h))
    have hgap : a.val + 1 < b.val := by
      have h1 : a.val < b.val := hab
      have h2 : a.val + 1 < C.m := by omega
      have h3 : (C.next a).val = a.val + 1 := Nat.mod_eq_of_lt h2
      have h4 : b.val ≠ a.val + 1 := fun e => hnot_next (Fin.ext (by omega))
      omega
    rcases lt_or_gt_of_ne ha_ne with ha_lt | ha_gt
    · -- a < apexIdx
      rcases lt_or_gt_of_ne hb_ne with hb_lt | hb_gt
      · -- a < b < apexIdx：取 k = a + 1
        let k : Fin C.m := ⟨a.val + 1, by omega⟩
        have hak : a < k := by change a.val < a.val + 1; omega
        have hkb : k < b := by change a.val + 1 < b.val; exact hgap
        have hba : b < C.apexIdx := hb_lt
        have hka : k ≠ C.apexIdx := (hkb.trans hba).ne
        have hcuts : Cuts (C.pt a) (C.pt b) C.apex (C.pt k) :=
          fan_cross F (C.strictMono hak) (C.strictMono hkb) (C.strictMono hba)
            (C.ang_span_lt a C.apexIdx)
        obtain ⟨z, hz1, hz2⟩ := cuts_intersect hcuts
        exact ⟨k, ⟨hka.symm, Or.inl rfl⟩, z, hz1, hz2⟩
      · -- a < apexIdx < b：必有 0 < a 或 b < m - 1（否则 a = next b）
        by_cases ha0 : 0 < a.val
        · let k : Fin C.m := ⟨0, by omega⟩
          have hka : k < a := ha0
          have hcuts : Cuts (C.pt k) C.apex (C.pt b) (C.pt a) :=
            fan_cross F (C.strictMono hka) (C.strictMono ha_lt) (C.strictMono hb_gt)
              (C.ang_span_lt k b)
          obtain ⟨z, hz1, hz2⟩ := cuts_intersect hcuts
          exact ⟨k, ⟨(hka.trans ha_lt).ne', Or.inl rfl⟩, z, inside_symm hz2, inside_symm hz1⟩
        · have hb_lt_last : b.val < C.m - 1 := by
            by_contra hge
            have ha_eq : a.val = 0 := by omega
            have hb_eq : b.val = C.m - 1 := by omega
            apply hnot_prev
            apply Fin.ext
            change a.val = (b.val + 1) % C.m
            have : b.val + 1 = C.m := by omega
            rw [this, Nat.mod_self, ha_eq]
          let k : Fin C.m := ⟨C.m - 1, by omega⟩
          have hbk : b < k := hb_lt_last
          have hcuts : Cuts (C.pt a) (C.pt b) (C.pt k) C.apex :=
            fan_cross F (C.strictMono ha_lt) (C.strictMono hb_gt) (C.strictMono hbk)
              (C.ang_span_lt a k)
          obtain ⟨z, hz1, hz2⟩ := cuts_intersect hcuts
          exact ⟨k, ⟨(hb_gt.trans hbk).ne, Or.inl rfl⟩, z, hz1, inside_symm hz2⟩
    · -- apexIdx < a < b：取 k = a + 1
      let k : Fin C.m := ⟨a.val + 1, by omega⟩
      have hak : a < k := by change a.val < a.val + 1; omega
      have hkb : k < b := by change a.val + 1 < b.val; exact hgap
      have hcuts : Cuts C.apex (C.pt k) (C.pt b) (C.pt a) :=
        fan_cross F (C.strictMono ha_gt) (C.strictMono hak) (C.strictMono hkb)
          (C.ang_span_lt C.apexIdx b)
      obtain ⟨z, hz1, hz2⟩ := cuts_intersect hcuts
      exact ⟨k, ⟨(ha_gt.trans hak).ne, Or.inl rfl⟩, z, inside_symm hz2, hz1⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h_ordered hlt hnot
  · obtain ⟨k, hk, z, hz1, hz2⟩ := h_ordered hgt (fun h => hnot (C.isFanIdx_symm h))
    exact ⟨k, hk, z, inside_symm hz1, hz2⟩

theorem fanEdge_maximal {x y : P}
    (hx : x ∈ C.sites) (hy : y ∈ C.sites) (hne : x ≠ y)
    (hcompat : Compatible C.FanEdge x y) :
    C.FanEdge x y := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
  by_contra hnot
  have hnot_idx : ¬ C.IsFanIdx i j := fun hij => hnot ⟨i, j, hij, rfl, rfl⟩
  have hne_idx : i ≠ j := fun e => hne (congrArg C.pt e)
  obtain ⟨k, hk, z, hz1, hz2⟩ := C.exists_crossing_spoke_of_not_fan hne_idx hnot_idx
  exact hcompat C.apex (C.pt k) ⟨C.apexIdx, k, Or.inl hk, rfl, rfl⟩ z hz1 hz2

/-- 单空圆面显式有限 Delaunay 网格 `DT.Mesh`：不假设任何目标边，直接满足 `Mesh` 全部 6 条公理。 -/
def toMesh : Mesh where
  sites := C.sites
  edge := C.FanEdge
  ends := fun h => C.fanEdge_ends h
  symm := fun h => C.fanEdge_symm h
  clear := fun h => C.fanEdge_clear C.empty_sites h
  plane := fun e1 e2 _ h1 h2 => C.fanEdge_plane e1 e2 h1 h2
  maximal := fun hx hy hne _ hcompat => C.fanEdge_maximal hx hy hne hcompat
  empty := fun h => C.fanEdge_emptyDisk C.empty_sites h

theorem toMesh_sites : C.toMesh.sites = C.sites := rfl

theorem toMesh_edge : C.toMesh.edge = C.FanEdge := rfl

theorem toMesh_spoke {i : Fin C.m} (hi : i ≠ C.apexIdx) :
    C.toMesh.edge C.apex (C.pt i) :=
  ⟨C.apexIdx, i, Or.inl ⟨hi.symm, Or.inl rfl⟩, rfl, rfl⟩

theorem toMesh_rim (i : Fin C.m) :
    C.toMesh.edge (C.pt i) (C.pt (C.next i)) :=
  ⟨i, C.next i, Or.inr (Or.inl rfl), rfl, rfl⟩

/-! ### 3. 全局环境网格中的单空圆面隔离、边界边强制与面内重剖分 -/

/-- 根轴面隔离引理：在任意合法全局 `T : Mesh` 中，若开圆盘 `B(F.center, F.r)` 不含 `T.sites` 中的点，
    则任何至少有一个端点严格在圆周之外的边 `T.edge a b`，都不可能与圆周 `F` 的任何弦 `(x, y)` 在内点处相交。 -/
theorem no_exterior_cross_circle_chord {T : Mesh} {F : CircleChart}
    (hempty : ∀ z ∈ T.sites, F.r ≤ dist F.center z)
    {x y a b z : P}
    (hx_mem : x ∈ T.sites) (hy_mem : y ∈ T.sites)
    (hx : dist F.center x = F.r) (hy : dist F.center y = F.r)
    (hab : T.edge a b)
    (h1 : Inside x z y) (h2 : Inside a z b) :
    dist F.center a = F.r ∧ dist F.center b = F.r := by
  let CF : Disk T := ⟨F.center, F.r ^ 2, fun w hw =>
    pow_le_pow_left₀ F.pos.le (hempty w hw) 2⟩
  obtain ⟨CD, hCD⟩ := exists_disk hab
  obtain ⟨t, ht0, ht1, hzt⟩ := param h1
  obtain ⟨s, hs0, hs1, hzs⟩ := param h2
  have hCF_x : CF.powr x = 0 := by
    change dist F.center x ^ 2 - F.r ^ 2 = 0; rw [hx, sub_self]
  have hCF_y : CF.powr y = 0 := by
    change dist F.center y ^ 2 - F.r ^ 2 = 0; rw [hy, sub_self]
  have hCD_x : 0 ≤ CD.powr x := sub_nonneg.mpr (CD.empty x hx_mem)
  have hCD_y : 0 ≤ CD.powr y := sub_nonneg.mpr (CD.empty y hy_mem)
  have hCF_a : 0 ≤ CF.powr a := sub_nonneg.mpr (CF.empty a (T.ends hab).1)
  have hCF_b : 0 ≤ CF.powr b := sub_nonneg.mpr (CF.empty b (T.ends hab).2.1)
  have hxy_aff := power_affine CF CD x y t
  rw [← hzt, hCF_x, hCF_y] at hxy_aff
  have hab_aff := power_affine CF CD a b s
  rw [← hzs, hCD.1, hCD.2] at hab_aff
  have hle : CF.powr z - CD.powr z ≤ 0 := by
    rw [hxy_aff]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1.le) hCD_x, mul_nonneg ht0.le hCD_y]
  have hge : 0 ≤ CF.powr z - CD.powr z := by
    rw [hab_aff]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs1.le) hCF_a, mul_nonneg hs0.le hCF_b]
  have hzero : (1 - s) * CF.powr a + s * CF.powr b = 0 := by linarith
  have hCF_a0 : CF.powr a = 0 := by
    by_contra hne
    have hpos : 0 < (1 - s) * CF.powr a :=
      mul_pos (sub_pos.mpr hs1) (lt_of_le_of_ne hCF_a (Ne.symm hne))
    have hnn : 0 ≤ s * CF.powr b := mul_nonneg hs0.le hCF_b
    linarith
  have hCF_b0 : CF.powr b = 0 := by
    by_contra hne
    have hpos : 0 < s * CF.powr b :=
      mul_pos hs0 (lt_of_le_of_ne hCF_b (Ne.symm hne))
    have hnn : 0 ≤ (1 - s) * CF.powr a := mul_nonneg (sub_nonneg.mpr hs1.le) hCF_a
    linarith
  have ha_sq : dist F.center a ^ 2 = F.r ^ 2 := by
    change dist F.center a ^ 2 - F.r ^ 2 = 0 at hCF_a0; linarith
  have hb_sq : dist F.center b ^ 2 = F.r ^ 2 := by
    change dist F.center b ^ 2 - F.r ^ 2 = 0 at hCF_b0; linarith
  exact ⟨by nlinarith [dist_nonneg (x := F.center) (y := a), F.pos],
         by nlinarith [dist_nonneg (x := F.center) (y := b), F.pos]⟩

/-- 边界弦强制引理：在任意合法全局 `T : Mesh` 中，空圆面 `F` 的每条循环边界弦 `(C.pt k, C.pt (C.next k))`
    都必然是 `T` 的边（无法被任何其他边穿透）。 -/
theorem rim_edge_of_mesh {T : Mesh}
    (hempty : ∀ z ∈ T.sites, F.r ≤ dist F.center z)
    (hsub : ∀ i : Fin C.m, C.pt i ∈ T.sites)
    (hon : ∀ z ∈ T.sites, dist F.center z = F.r → ∃ i : Fin C.m, z = C.pt i)
    (k : Fin C.m) :
    T.edge (C.pt k) (C.pt (C.next k)) := by
  by_contra hno
  have hne : C.pt k ≠ C.pt (C.next k) :=
    fun e => (C.next_ne k).symm (C.pt_injective e)
  have hclear : Clear T.sites (C.pt k) (C.pt (C.next k)) :=
    F.clear_of_empty hempty (C.dist_center_pt k) (C.dist_center_pt (C.next k)) hne
  have hcompat : Compatible T.edge (C.pt k) (C.pt (C.next k)) := by
    intro a b hab z h1 h2
    obtain ⟨ha_on, hb_on⟩ := no_exterior_cross_circle_chord hempty
      (hsub k) (hsub (C.next k)) (C.dist_center_pt k) (C.dist_center_pt (C.next k)) hab h1 h2
    obtain ⟨i, rfl⟩ := hon a (T.ends hab).1 ha_on
    obtain ⟨j, rfl⟩ := hon b (T.ends hab).2.1 hb_on
    have hij_ne : i ≠ j := fun e => (T.ends hab).2.2 (congrArg C.pt e)
    by_cases hik : i = k
    · subst hik
      by_cases hjn : j = C.next i
      · subst hjn; exact hno hab
      · exact not_inside_both_of_turn_ne_zero
          (C.turn_ne_zero_of_distinct (C.next_ne i).symm hij_ne (Ne.symm hjn)) h1 h2
    · by_cases hin : i = C.next k
      · subst hin
        by_cases hjk : j = k
        · subst hjk; exact hno (T.symm hab)
        · exact not_inside_both_of_turn_ne_zero
            (C.turn_ne_zero_of_distinct (C.next_ne k) hij_ne (Ne.symm hjk)) (inside_symm h1) h2
      · by_cases hjk : j = k
        · subst hjk
          exact not_inside_both_of_turn_ne_zero
            (C.turn_ne_zero_of_distinct (C.next_ne j).symm hij_ne.symm (Ne.symm hin))
            h1 (inside_symm h2)
        · by_cases hjn : j = C.next k
          · subst hjn
            exact not_inside_both_of_turn_ne_zero
              (C.turn_ne_zero_of_distinct (C.next_ne k) hij_ne.symm (Ne.symm hik))
              (inside_symm h1) (inside_symm h2)
          · exact not_inside_both_of_same_side_pos
              (C.turn_rim_pos hik hin) (C.turn_rim_pos hjk hjn) h1 h2
  exact hno (T.maximal (hsub k) (hsub (C.next k)) hne hclear hcompat)

/-- 凸多边形内部界：若 `m ≥ 3` 且点 `p` 对每条循环边界边均有非负定向，则 `dist F.center p ≤ F.r`。 -/
theorem dist_le_of_nonneg_rim_turns (hm3 : 3 ≤ C.m) {p : P}
    (h : ∀ k : Fin C.m, 0 ≤ turn (C.pt k) (C.pt (C.next k)) p) :
    dist F.center p ≤ F.r := by
  let i0 : Fin C.m := ⟨0, by omega⟩
  let f : ℕ → ℝ := fun j =>
    if hj : j + 1 < C.m then turn (C.pt i0) (C.pt ⟨j + 1, hj⟩) p else 0
  have hf0 : 0 ≤ f 0 := by
    have h1 : 0 + 1 < C.m := by omega
    have hnext0 : C.next i0 = ⟨1, h1⟩ := by
      apply Fin.ext; change (0 + 1) % C.m = 1; exact Nat.mod_eq_of_lt h1
    simpa [f, h1, ← hnext0] using h i0
  have hflast : f (C.m - 2) ≤ 0 := by
    have hlt : (C.m - 2) + 1 < C.m := by omega
    let ilast : Fin C.m := ⟨C.m - 1, by omega⟩
    have hnext_last : C.next ilast = i0 := by
      apply Fin.ext
      change (C.m - 1 + 1) % C.m = 0
      have : C.m - 1 + 1 = C.m := by omega
      rw [this, Nat.mod_self]
    have hlast_pos := h ilast
    rw [hnext_last] at hlast_pos
    have hswap : turn (C.pt i0) (C.pt ilast) p = -turn (C.pt ilast) (C.pt i0) p := by
      simp [turn]; ring
    have heq_idx : (⟨(C.m - 2) + 1, hlt⟩ : Fin C.m) = ilast := by
      apply Fin.ext; change (C.m - 2) + 1 = C.m - 1; omega
    simp only [f, dite_eq_left hlt, heq_idx, hswap]
    linarith
  obtain ⟨j, hj_lt, hfj, hfj1⟩ := exists_sign_change (n := C.m - 2) (by omega) f hf0 hflast
  have hj1_lt : j + 1 < C.m := by omega
  have hj2_lt : j + 2 < C.m := by omega
  let i1 : Fin C.m := ⟨j + 1, hj1_lt⟩
  let i2 : Fin C.m := ⟨j + 2, hj2_lt⟩
  have hnext_i1 : C.next i1 = i2 := by
    apply Fin.ext
    change (j + 1 + 1) % C.m = j + 2
    exact Nat.mod_eq_of_lt hj2_lt
  have hAB : 0 ≤ turn (C.pt i0) (C.pt i1) p := by
    simpa [f, hj1_lt, i1] using hfj
  have hAC_le : turn (C.pt i0) (C.pt i2) p ≤ 0 := by
    have : f (j + 1) = turn (C.pt i0) (C.pt i2) p := by
      simp [f, hj2_lt, i2]
    linarith
  have hCA : 0 ≤ turn (C.pt i2) (C.pt i0) p := by
    have hswap : turn (C.pt i2) (C.pt i0) p = -turn (C.pt i0) (C.pt i2) p := by
      simp [turn]; ring
    linarith
  have hBC : 0 ≤ turn (C.pt i1) (C.pt i2) p := by
    simpa [hnext_i1] using h i1
  have hD_pos : 0 < turn (C.pt i0) (C.pt i1) (C.pt i2) :=
    C.turn_pos_of_lt (show i0 < i1 from by change 0 < j + 1; omega)
      (show i1 < i2 from by change j + 1 < j + 2; omega)
  let D := turn (C.pt i0) (C.pt i1) (C.pt i2)
  let α := turn (C.pt i1) (C.pt i2) p / D
  let β := turn (C.pt i2) (C.pt i0) p / D
  let γ := turn (C.pt i0) (C.pt i1) p / D
  have hα : 0 ≤ α := div_nonneg hBC hD_pos.le
  have hβ : 0 ≤ β := div_nonneg hCA hD_pos.le
  have hγ : 0 ≤ γ := div_nonneg hAB hD_pos.le
  have hsum : α + β + γ = 1 := by
    dsimp [α, β, γ]
    rw [← add_div, ← add_div, barycentric_sum]
    exact div_self hD_pos.ne'
  have hp_eq : p = α • C.pt i0 + β • C.pt i1 + γ • C.pt i2 := by
    have hb := barycentric_eq (C.pt i0) (C.pt i1) (C.pt i2) p
    have hinv := congrArg (fun v : P => D⁻¹ • v) hb
    simp only [smul_add, smul_smul] at hinv
    have hD1 : D⁻¹ * turn (C.pt i0) (C.pt i1) (C.pt i2) = 1 := inv_mul_cancel₀ hD_pos.ne'
    rw [hD1, one_smul] at hinv
    simpa [α, β, γ, div_eq_inv_mul] using hinv
  have hdiff : p - F.center =
      α • (C.pt i0 - F.center) + β • (C.pt i1 - F.center) + γ • (C.pt i2 - F.center) := by
    calc
      p - F.center = (α • C.pt i0 + β • C.pt i1 + γ • C.pt i2) - (α + β + γ) • F.center := by
        rw [hp_eq, hsum, one_smul]
      _ = α • (C.pt i0 - F.center) + β • (C.pt i1 - F.center) + γ • (C.pt i2 - F.center) := by
        module
  have hn0 : ‖C.pt i0 - F.center‖ = F.r := by
    rw [← dist_eq_norm, dist_comm]; exact C.dist_center_pt i0
  have hn1 : ‖C.pt i1 - F.center‖ = F.r := by
    rw [← dist_eq_norm, dist_comm]; exact C.dist_center_pt i1
  have hn2 : ‖C.pt i2 - F.center‖ = F.r := by
    rw [← dist_eq_norm, dist_comm]; exact C.dist_center_pt i2
  rw [dist_comm, dist_eq_norm, hdiff]
  calc
    ‖α • (C.pt i0 - F.center) + β • (C.pt i1 - F.center) + γ • (C.pt i2 - F.center)‖
        ≤ ‖α • (C.pt i0 - F.center) + β • (C.pt i1 - F.center)‖ + ‖γ • (C.pt i2 - F.center)‖ :=
          norm_add_le _ _
    _ ≤ ‖α • (C.pt i0 - F.center)‖ + ‖β • (C.pt i1 - F.center)‖ + ‖γ • (C.pt i2 - F.center)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
    _ = α * F.r + β * F.r + γ * F.r := by
          rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg hα, abs_of_nonneg hβ, abs_of_nonneg hγ, hn0, hn1, hn2]
    _ = F.r := by rw [← add_mul, ← add_mul, hsum, one_mul]

/-- 若非圆周弦 `(x, y)` 穿过某条圆周内部弦 `(a, b)` 且对圆周边界边均相容、对 `V` 满足 `Clear`，则导出矛盾。 -/
private theorem not_cross_face_chord_of_clear_compat
    {V : Finset P} {E' : P → P → Prop}
    (hsub : ∀ i : Fin C.m, C.pt i ∈ V)
    (hrim : ∀ k : Fin C.m, E' (C.pt k) (C.pt (C.next k)))
    {x y z : P} {i j : Fin C.m}
    (hij : i ≠ j)
    (hnot_rim : ¬ C.IsRimIdx i j)
    (hx_out : F.r < dist F.center x)
    (hclear : Clear V x y)
    (hcompat : Compatible E' x y)
    (hxz : Inside x z y)
    (hab : Inside (C.pt i) z (C.pt j)) : False := by
  have hm3 : 3 ≤ C.m := by
    by_contra hlt
    have hm2 : C.m = 2 := by have := C.hm; omega
    apply hnot_rim
    left
    apply Fin.ext
    change j.val = (i.val + 1) % C.m
    have hi_lt : i.val < 2 := hm2 ▸ i.isLt
    have hj_lt : j.val < 2 := hm2 ▸ j.isLt
    have hne_val : i.val ≠ j.val := fun e => hij (Fin.ext e)
    have hmod : (i.val + 1) % C.m = (i.val + 1) % 2 := congrArg (fun n => (i.val + 1) % n) hm2
    rw [hmod]
    omega
  -- 内点 z 严格位于每条边界边 (k, next k) 的正向半平面
  have hz_pos : ∀ k : Fin C.m, 0 < turn (C.pt k) (C.pt (C.next k)) z := by
    intro k
    obtain ⟨s, hs0, hs1, rfl⟩ := param hab
    rw [turn_along_right]
    have hi_nn : 0 ≤ turn (C.pt k) (C.pt (C.next k)) (C.pt i) := C.turn_rim_nonneg k i
    have hj_nn : 0 ≤ turn (C.pt k) (C.pt (C.next k)) (C.pt j) := C.turn_rim_nonneg k j
    have hnot_both : ¬ ((i = k ∨ i = C.next k) ∧ (j = k ∨ j = C.next k)) := by
      rintro ⟨rfl | rfl, rfl | rfl⟩
      · exact hij rfl
      · exact hnot_rim (Or.inl rfl)
      · exact hnot_rim (Or.inr rfl)
      · exact hij rfl
    by_cases hi_end : i = k ∨ i = C.next k
    · have hj_not : j ≠ k ∧ j ≠ C.next k := by
        constructor <;> intro h <;> exact hnot_both ⟨hi_end, by tauto⟩
      have hj_pos := C.turn_rim_pos hj_not.1 hj_not.2
      nlinarith [mul_nonneg (sub_nonneg.mpr hs1.le) hi_nn, mul_pos hs0 hj_pos]
    · have hi_not : i ≠ k ∧ i ≠ C.next k := not_or.mp hi_end
      have hi_pos := C.turn_rim_pos hi_not.1 hi_not.2
      nlinarith [mul_pos (sub_pos.mpr hs1) hi_pos, mul_nonneg hs0.le hj_nn]
  -- 外部点 x 必对至少一条边界边有严格负定向
  have hx_neg : ∃ k : Fin C.m, turn (C.pt k) (C.pt (C.next k)) x < 0 := by
    by_contra hall
    push Not at hall
    linarith [C.dist_le_of_nonneg_rim_turns hm3 hall]
  let Kneg : Finset (Fin C.m) :=
    Finset.univ.filter (fun k => turn (C.pt k) (C.pt (C.next k)) x < 0)
  have hKneg : Kneg.Nonempty := by
    obtain ⟨k, hk⟩ := hx_neg
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let root : Fin C.m → ℝ := fun k =>
    turn (C.pt k) (C.pt (C.next k)) z /
      (turn (C.pt k) (C.pt (C.next k)) z - turn (C.pt k) (C.pt (C.next k)) x)
  obtain ⟨k0, hk0_mem, hk0_min⟩ := Finset.exists_min_image Kneg root hKneg
  have hk0_neg : turn (C.pt k0) (C.pt (C.next k0)) x < 0 := (Finset.mem_filter.mp hk0_mem).2
  have hk0_pos : 0 < turn (C.pt k0) (C.pt (C.next k0)) z := hz_pos k0
  have hden0 : 0 < turn (C.pt k0) (C.pt (C.next k0)) z - turn (C.pt k0) (C.pt (C.next k0)) x := by
    linarith
  let t0 : ℝ := root k0
  have ht0_pos : 0 < t0 := div_pos hk0_pos hden0
  have ht0_lt1 : t0 < 1 := (div_lt_one hden0).mpr (by linarith)
  let w : P := along z x t0
  have hw_inside_xy : Inside x w y := inside_of_inside_along hxz ht0_pos ht0_lt1
  have hw_turn0 : turn (C.pt k0) (C.pt (C.next k0)) w = 0 := by
    dsimp [w, t0, root]
    rw [turn_along_right]
    field_simp [hden0.ne']
    ring
  have hw_turn_nn : ∀ k : Fin C.m, 0 ≤ turn (C.pt k) (C.pt (C.next k)) w := by
    intro k
    dsimp [w]
    rw [turn_along_right]
    by_cases hkn : turn (C.pt k) (C.pt (C.next k)) x < 0
    · have hk_mem : k ∈ Kneg := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkn⟩
      have hle : t0 ≤ root k := hk0_min k hk_mem
      have hden : 0 < turn (C.pt k) (C.pt (C.next k)) z - turn (C.pt k) (C.pt (C.next k)) x := by
        linarith [hz_pos k]
      have hmul := (le_div_iff₀ hden).mp hle
      linarith
    · have hnn : 0 ≤ turn (C.pt k) (C.pt (C.next k)) x := le_of_not_gt hkn
      have h1 : 0 < (1 - t0) * turn (C.pt k) (C.pt (C.next k)) z :=
        mul_pos (sub_pos.mpr ht0_lt1) (hz_pos k)
      have h2 : 0 ≤ t0 * turn (C.pt k) (C.pt (C.next k)) x := mul_nonneg ht0_pos.le hnn
      linarith
  have hne_k0 : C.pt k0 ≠ C.pt (C.next k0) :=
    fun e => (C.next_ne k0).symm (C.pt_injective e)
  obtain ⟨lam, hw_eq⟩ := exists_along_of_turn_eq_zero hne_k0 hw_turn0
  -- 利用相邻两条边 prev k0 → k0 与 next k0 → next (next k0) 推出 0 ≤ lam ≤ 1
  have hlam_ge0 : 0 ≤ lam := by
    have hnn := hw_turn_nn (C.prev k0)
    rw [C.next_prev k0, hw_eq, turn_along_right] at hnn
    have hzero : turn (C.pt (C.prev k0)) (C.pt k0) (C.pt k0) = 0 := by simp [turn]; ring
    rw [hzero, mul_zero, zero_add] at hnn
    have hnext_ne_prev : C.next k0 ≠ C.prev k0 := by
      intro h
      have h1 : (k0.val + 1) % C.m = (k0.val + C.m - 1) % C.m := congrArg Fin.val h
      have h2 : ((k0.val + 1) % C.m + 1) % C.m = ((k0.val + C.m - 1) % C.m + 1) % C.m := by
        rw [h1]
      have hprev_next : ((k0.val + C.m - 1) % C.m + 1) % C.m = k0.val :=
        congrArg Fin.val (C.next_prev k0)
      rw [hprev_next] at h2
      have h3 : ((k0.val + 1) % C.m + 1) % C.m = (k0.val + 2) % C.m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h3] at h2
      by_cases hlt : k0.val + 2 < C.m
      · rw [Nat.mod_eq_of_lt hlt] at h2; omega
      · have hsub : k0.val + 2 - C.m < C.m := by omega
        have heq : (k0.val + 2) % C.m = k0.val + 2 - C.m := by
          have hsplit : k0.val + 2 = (k0.val + 2 - C.m) + C.m := by omega
          conv_lhs => rw [hsplit]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
        rw [heq] at h2; omega
    have hpos : 0 < turn (C.pt (C.prev k0)) (C.pt k0) (C.pt (C.next k0)) := by
      have h := C.turn_rim_pos (k := C.prev k0) (j := C.next k0)
        hnext_ne_prev (by rw [C.next_prev k0]; exact C.next_ne k0)
      rwa [C.next_prev k0] at h
    exact nonneg_of_mul_nonneg_left hnn hpos
  have hlam_le1 : lam ≤ 1 := by
    have hnn := hw_turn_nn (C.next k0)
    rw [hw_eq, turn_along_right] at hnn
    have hzero : turn (C.pt (C.next k0)) (C.pt (C.next (C.next k0))) (C.pt (C.next k0)) = 0 := by
      simp [turn]
    rw [hzero, mul_zero, add_zero] at hnn
    have hk0_ne_nn : k0 ≠ C.next (C.next k0) := by
      intro h
      have h1 : k0.val = ((k0.val + 1) % C.m + 1) % C.m := congrArg Fin.val h
      have h2 : ((k0.val + 1) % C.m + 1) % C.m = (k0.val + 2) % C.m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h2] at h1
      by_cases hlt : k0.val + 2 < C.m
      · rw [Nat.mod_eq_of_lt hlt] at h1; omega
      · have hsub : k0.val + 2 - C.m < C.m := by omega
        have heq : (k0.val + 2) % C.m = k0.val + 2 - C.m := by
          have hsplit : k0.val + 2 = (k0.val + 2 - C.m) + C.m := by omega
          conv_lhs => rw [hsplit]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
        rw [heq] at h1; omega
    have hpos : 0 < turn (C.pt (C.next k0)) (C.pt (C.next (C.next k0))) (C.pt k0) :=
      C.turn_rim_pos (C.next_ne k0).symm hk0_ne_nn
    have h1m : 0 ≤ 1 - lam := nonneg_of_mul_nonneg_left hnn hpos
    linarith
  rcases hlam_ge0.eq_or_lt with rfl | hlam_pos
  · have hw0 : w = C.pt k0 := by rw [hw_eq]; simp [along]
    rw [hw0] at hw_inside_xy
    exact hclear (C.pt k0) (hsub k0) hw_inside_xy
  · rcases hlam_le1.eq_or_lt with rfl | hlam_lt1
    · have hw1 : w = C.pt (C.next k0) := by rw [hw_eq]; simp [along]
      rw [hw1] at hw_inside_xy
      exact hclear (C.pt (C.next k0)) (hsub (C.next k0)) hw_inside_xy
    · have hw_inside_rim : Inside (C.pt k0) w (C.pt (C.next k0)) := by
        rw [hw_eq]
        exact inside_at hne_k0 hlam_pos hlam_lt1
      exact hcompat (C.pt k0) (C.pt (C.next k0)) (hrim k0) w hw_inside_xy hw_inside_rim

/-- 全局空圆面重剖分定理（手术定理）：
    给定任意合法全局 Delaunay 网格 `T : Mesh`（**不假设 `T` 已含任何扇形目标边**），
    只要 `F` 是 `T.sites` 的空圆面且 `C` 按角有序枚举了 `T.sites` 中落在圆周 `∂B(F.center, F.r)` 上的全部点，
    将圆周面内的边替换为从 `C.apex` 出发的扇形三角剖分、保持所有外部边不变，所得仍是同一 `T.sites` 上的合法全局 `DT.Mesh`。 -/
def retriangulateMesh (T : Mesh)
    (hempty : ∀ z ∈ T.sites, F.r ≤ dist F.center z)
    (hsub : ∀ i : Fin C.m, C.pt i ∈ T.sites)
    (hon : ∀ z ∈ T.sites, dist F.center z = F.r → ∃ i : Fin C.m, z = C.pt i) : Mesh where
  sites := T.sites
  edge := fun x y =>
    if dist F.center x = F.r ∧ dist F.center y = F.r then C.FanEdge x y else T.edge x y
  ends := by
    intro x y hxy
    split_ifs at hxy with h
    · obtain ⟨i, j, hij, rfl, rfl⟩ := hxy
      exact ⟨hsub i, hsub j, fun e => C.isFanIdx_ne hij (C.pt_injective e)⟩
    · exact T.ends hxy
  symm := by
    intro x y hxy
    split_ifs at hxy ⊢ with h1 h2 h2
    · exact C.fanEdge_symm hxy
    · exact (h2 ⟨h1.2, h1.1⟩).elim
    · exact (h1 ⟨h2.2, h2.1⟩).elim
    · exact T.symm hxy
  clear := by
    intro x y hxy
    split_ifs at hxy with h
    · exact C.fanEdge_clear hempty hxy
    · exact T.clear hxy
  plane := by
    intro x y a b hxy hab z h1 h2
    split_ifs at hxy hab with h_xy h_ab h_ab
    · exact C.fanEdge_plane hxy hab h1 h2
    · obtain ⟨i, j, _, rfl, rfl⟩ := hxy
      obtain ⟨ha_on, hb_on⟩ := no_exterior_cross_circle_chord hempty
        (hsub i) (hsub j) (C.dist_center_pt i) (C.dist_center_pt j) hab h1 h2
      exact (h_ab ⟨ha_on, hb_on⟩).elim
    · obtain ⟨i, j, _, rfl, rfl⟩ := hab
      obtain ⟨hx_on, hy_on⟩ := no_exterior_cross_circle_chord hempty
        (hsub i) (hsub j) (C.dist_center_pt i) (C.dist_center_pt j) hxy h2 h1
      exact (h_xy ⟨hx_on, hy_on⟩).elim
    · exact T.plane hxy hab z h1 h2
  maximal := by
    intro x y hx hy hne hclear hcompat
    by_cases h_on : dist F.center x = F.r ∧ dist F.center y = F.r
    · rw [ite_eq_left h_on]
      obtain ⟨i, rfl⟩ := hon x hx h_on.1
      obtain ⟨j, rfl⟩ := hon y hy h_on.2
      refine C.fanEdge_maximal (C.pt_mem_sites i) (C.pt_mem_sites j) hne ?_
      intro a b hab z h1 h2
      obtain ⟨u, v, huv, rfl, rfl⟩ := hab
      have huv_on : dist F.center (C.pt u) = F.r ∧ dist F.center (C.pt v) = F.r :=
        ⟨C.dist_center_pt u, C.dist_center_pt v⟩
      exact hcompat (C.pt u) (C.pt v) (by dsimp only; rw [ite_eq_left huv_on]; exact ⟨u, v, huv, rfl, rfl⟩) z h1 h2
    · rw [ite_eq_right h_on]
      refine T.maximal hx hy hne hclear ?_
      intro a b hab z h1 h2
      by_cases hab_on : dist F.center a = F.r ∧ dist F.center b = F.r
      · obtain ⟨i, rfl⟩ := hon a (T.ends hab).1 hab_on.1
        obtain ⟨j, rfl⟩ := hon b (T.ends hab).2.1 hab_on.2
        have hij : i ≠ j := fun e => (T.ends hab).2.2 (congrArg C.pt e)
        by_cases hrim : C.IsRimIdx i j
        · exact hcompat (C.pt i) (C.pt j)
            (by dsimp only; rw [ite_eq_left hab_on]; exact ⟨i, j, Or.inr hrim, rfl, rfl⟩) z h1 h2
        · have hrim_E : ∀ k : Fin C.m,
              (if dist F.center (C.pt k) = F.r ∧ dist F.center (C.pt (C.next k)) = F.r
                then C.FanEdge (C.pt k) (C.pt (C.next k))
                else T.edge (C.pt k) (C.pt (C.next k))) := fun k => by
            rw [ite_eq_left ⟨C.dist_center_pt k, C.dist_center_pt (C.next k)⟩]
            exact ⟨k, C.next k, Or.inr (Or.inl rfl), rfl, rfl⟩
          have hout : F.r < dist F.center x ∨ F.r < dist F.center y := by
            by_contra hall
            push Not at hall
            exact h_on ⟨le_antisymm hall.1 (hempty x hx), le_antisymm hall.2 (hempty y hy)⟩
          rcases hout with hx_out | hy_out
          · exact C.not_cross_face_chord_of_clear_compat hsub hrim_E hij hrim hx_out
              hclear hcompat h1 h2
          · have hclear_yx : Clear T.sites y x := fun w hw hi => hclear w hw (inside_symm hi)
            have hcompat_yx : Compatible
                (fun u v => if dist F.center u = F.r ∧ dist F.center v = F.r
                  then C.FanEdge u v else T.edge u v) y x :=
              fun u v huv w hhi => hcompat u v huv w (inside_symm hhi)
            exact C.not_cross_face_chord_of_clear_compat hsub hrim_E hij hrim hy_out
              hclear_yx hcompat_yx (inside_symm h1) h2
      · exact hcompat a b (by dsimp only; rw [ite_eq_right hab_on]; exact hab) z h1 h2
  empty := by
    intro x y hxy
    split_ifs at hxy with h
    · exact C.fanEdge_emptyDisk hempty hxy
    · exact T.empty hxy

theorem retriangulateMesh_sites (T : Mesh)
    (hempty : ∀ z ∈ T.sites, F.r ≤ dist F.center z)
    (hsub : ∀ i : Fin C.m, C.pt i ∈ T.sites)
    (hon : ∀ z ∈ T.sites, dist F.center z = F.r → ∃ i : Fin C.m, z = C.pt i) :
    (C.retriangulateMesh T hempty hsub hon).sites = T.sites := rfl

theorem retriangulateMesh_spoke (T : Mesh)
    (hempty : ∀ z ∈ T.sites, F.r ≤ dist F.center z)
    (hsub : ∀ i : Fin C.m, C.pt i ∈ T.sites)
    (hon : ∀ z ∈ T.sites, dist F.center z = F.r → ∃ i : Fin C.m, z = C.pt i)
    {i : Fin C.m} (hi : i ≠ C.apexIdx) :
    (C.retriangulateMesh T hempty hsub hon).edge C.apex (C.pt i) := by
  change (if dist F.center C.apex = F.r ∧ dist F.center (C.pt i) = F.r
    then C.FanEdge C.apex (C.pt i) else T.edge C.apex (C.pt i))
  rw [ite_eq_left ⟨C.dist_center_pt C.apexIdx, C.dist_center_pt i⟩]
  exact ⟨C.apexIdx, i, Or.inl ⟨hi.symm, Or.inl rfl⟩, rfl, rfl⟩

theorem retriangulateMesh_exterior_iff (T : Mesh)
    (hempty : ∀ z ∈ T.sites, F.r ≤ dist F.center z)
    (hsub : ∀ i : Fin C.m, C.pt i ∈ T.sites)
    (hon : ∀ z ∈ T.sites, dist F.center z = F.r → ∃ i : Fin C.m, z = C.pt i)
    {x y : P} (h : ¬ (dist F.center x = F.r ∧ dist F.center y = F.r)) :
    (C.retriangulateMesh T hempty hsub hon).edge x y ↔ T.edge x y := by
  change (if dist F.center x = F.r ∧ dist F.center y = F.r then C.FanEdge x y else T.edge x y) ↔ _
  rw [ite_eq_right h]

end CircleSample

/-- 接入 `spokes_of_grid_approx`：给定任意全局网格序列 `T : ℕ → Mesh`（**不假设 `T n` 已含任何扇形目标边**），
    只要每层空圆面 `F` 的全部圆周点由 `C n` 枚举且覆盖 `grid n ∩ Ioo l r`、并以 `F.atAngle apex` 为扇形顶点，
    则逐层重剖分所得全局网格序列 `T'` 自动满足 `h_edges` 与 `DT.Spokes T' F l r apex`。 -/
theorem spokes_of_retriangulated_grid
    {T : ℕ → Mesh} {F : CircleChart} {l r apex : ℝ}
    {grid : ℕ → Set ℝ} {ε : ℕ → ℝ}
    (C : ℕ → CircleSample F)
    (hempty : ∀ n, ∀ z ∈ (T n).sites, F.r ≤ dist F.center z)
    (hsub : ∀ n, ∀ i : Fin (C n).m, (C n).pt i ∈ (T n).sites)
    (hon : ∀ n, ∀ z ∈ (T n).sites, dist F.center z = F.r → ∃ i : Fin (C n).m, z = (C n).pt i)
    (hapex : ∀ n, (C n).apex = F.atAngle apex)
    (hcov : ∀ n, ∀ s ∈ grid n, s ∈ Ioo l r →
      ∃ i : Fin (C n).m, i ≠ (C n).apexIdx ∧ (C n).pt i = F.atAngle s)
    (hε_lim : Tendsto ε atTop (𝓝 0))
    (h_grid : ∀ t ∈ Ioo l r, ∀ᶠ n in atTop, ∃ s ∈ grid n, |s - t| ≤ ε n) :
    let T' : ℕ → Mesh := fun n => (C n).retriangulateMesh (T n) (hempty n) (hsub n) (hon n)
    (∀ n, (T' n).sites = (T n).sites) ∧
    (∀ n, ∀ s ∈ grid n, s ∈ Ioo l r → (T' n).edge (F.atAngle apex) (F.atAngle s)) ∧
    Spokes T' F l r apex := by
  intro T'
  have hedges : ∀ n, ∀ s ∈ grid n, s ∈ Ioo l r → (T' n).edge (F.atAngle apex) (F.atAngle s) := by
    intro n s hs hioo
    obtain ⟨i, hi, hpt⟩ := hcov n s hs hioo
    rw [← hapex n, ← hpt]
    exact (C n).retriangulateMesh_spoke (T n) (hempty n) (hsub n) (hon n) hi
  exact ⟨fun _ => rfl, hedges, spokes_of_grid_approx hε_lim hedges h_grid⟩

/-! ### 4. 不可推出全局扩展的形式化反例与边界定理 -/

/-- 四个共圆点 `0, π/2, π, 3π/2` 的显式有序采样（扇形顶点索引 `a` 可任选）。 -/
def quadCircleSample (F : CircleChart) (a : Fin 4) : CircleSample F where
  m := 4
  hm := by omega
  ang := ![0, Real.pi / 2, Real.pi, 3 * Real.pi / 2]
  strictMono := by
    intro i j hij
    have hpi : 0 < Real.pi := Real.pi_pos
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  span_lt := by
    have hpi : 0 < Real.pi := Real.pi_pos
    simp; linarith
  apexIdx := a

/-- 形式化边界 1（共圆三角剖分非唯一性）：
    在**完全相同**的 4 点共圆点集上，存在两个合法 `DT.Mesh`（`T_fan` 与 `T_alt`），
    其中 `T_fan` 包含目标扇形边 `(3π/2, π/2)`，而 `T_alt` 不包含该边（改为对角线 `(0, π)`）。
    因此，仅知有限点集存在某个 `DT.Mesh` **不能**推出 `h_edges` 必然成立。 -/
theorem exists_two_meshes_same_cocircular_sites (F : CircleChart) :
    ∃ T_fan T_alt : Mesh,
      T_fan.sites = T_alt.sites ∧
      T_fan.edge (F.atAngle (3 * Real.pi / 2)) (F.atAngle (Real.pi / 2)) ∧
      ¬ T_alt.edge (F.atAngle (3 * Real.pi / 2)) (F.atAngle (Real.pi / 2)) := by
  refine ⟨(quadCircleSample F ⟨3, by omega⟩).toMesh, (quadCircleSample F ⟨0, by omega⟩).toMesh, rfl, ?_, ?_⟩
  · have hspoke := (quadCircleSample F ⟨3, by omega⟩).toMesh_spoke
      (i := (⟨1, by omega⟩ : Fin 4)) (by simp [quadCircleSample])
    simpa [CircleSample.apex, CircleSample.pt, quadCircleSample] using hspoke
  · rintro ⟨i, j, hij, hx, hy⟩
    have hi : i = (⟨3, by omega⟩ : Fin 4) :=
      (quadCircleSample F ⟨0, by omega⟩).pt_injective (by simpa [CircleSample.pt, quadCircleSample] using hx.symm)
    have hj : j = (⟨1, by omega⟩ : Fin 4) :=
      (quadCircleSample F ⟨0, by omega⟩).pt_injective (by simpa [CircleSample.pt, quadCircleSample] using hy.symm)
    subst hi; subst hj
    rcases hij with ⟨_, h1 | h2⟩ | (h1 | h2)
    · simp [quadCircleSample] at h1
    · simp [quadCircleSample] at h2
    · have h := congrArg Fin.val h1; simp [CircleSample.next, quadCircleSample] at h
    · have h := congrArg Fin.val h2; simp [CircleSample.next, quadCircleSample] at h

/-- 形式化边界 2（开圆盘空性不可省略）：
    若更大全局点集 `S` 中哪怕只有一个点（例如圆心 `F.center`）落入开圆盘内部，
    则直径弦 `(F.atAngle 0, F.atAngle π)` 同时破坏 `Clear S` 与 `EmptyDisk S`，
    单空圆面的扇形证书无法自动延拓到全局点集 `S`。 -/
theorem interior_site_breaks_emptyDisk_and_clear (F : CircleChart) {S : Finset P}
    (hc : F.center ∈ S) :
    ¬ Clear S (F.atAngle 0) (F.atAngle Real.pi) ∧
    ¬ EmptyDisk S (F.atAngle 0) (F.atAngle Real.pi) := by
  have hmid : F.center = along (F.atAngle 0) (F.atAngle Real.pi) (1 / 2) := by
    apply PiLp.ext
    intro i
    fin_cases i
    · change F.center 0 = (along (F.atAngle 0) (F.atAngle Real.pi) (1 / 2)) 0
      simp only [along, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, F.x,
        Real.cos_zero, Real.cos_pi]; ring
    · change F.center 1 = (along (F.atAngle 0) (F.atAngle Real.pi) (1 / 2)) 1
      simp only [along, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, F.y,
        Real.sin_zero, Real.sin_pi]; ring
  have hne : F.atAngle 0 ≠ F.atAngle Real.pi :=
    F.atAngle_ne_of_lt Real.pi_pos (by linarith [Real.pi_pos])
  have hinside : Inside (F.atAngle 0) F.center (F.atAngle Real.pi) := by
    rw [hmid]
    exact inside_at hne (by norm_num) (by norm_num)
  constructor
  · intro hclear
    exact hclear F.center hc hinside
  · rintro ⟨c, heq, hle⟩
    have hvar := variance (F.atAngle 0) (F.atAngle Real.pi) c (1 / 2)
    rw [← hmid, ← heq] at hvar
    have hpos : 0 < (1 / 2 : ℝ) * (1 - 1 / 2) * dist (F.atAngle 0) (F.atAngle Real.pi) ^ 2 :=
      mul_pos (by norm_num) (pow_pos (dist_pos.mpr hne) 2)
    have hsq_le : dist c (F.atAngle 0) ^ 2 ≤ dist c F.center ^ 2 :=
      pow_le_pow_left₀ dist_nonneg (hle F.center hc) 2
    linarith

#print axioms CircleChart.continuous_atAngle
#print axioms spokes_of_grid_approx
#print axioms CircleChart.dist_center_atAngle
#print axioms CircleChart.atAngle_ne_of_lt
#print axioms CircleChart.dist_center_lt_of_inside
#print axioms CircleChart.clear_of_empty
#print axioms CircleChart.emptyDisk_of_empty
#print axioms CircleSample.fanEdge_plane
#print axioms CircleSample.fanEdge_not_cuts
#print axioms CircleSample.fanEdge_not_crosses
#print axioms CircleSample.spokeEdge_noncrossing
#print axioms CircleSample.fanEdge_shared_emptyDisk
#print axioms CircleSample.fanEdge_emptyDisk
#print axioms CircleSample.fanEdge_clear
#print axioms CircleSample.exists_crossing_spoke_of_not_fan
#print axioms CircleSample.fanEdge_maximal
#print axioms CircleSample.toMesh
#print axioms CircleSample.toMesh_spoke
#print axioms CircleSample.toMesh_rim
#print axioms CircleSample.no_exterior_cross_circle_chord
#print axioms CircleSample.rim_edge_of_mesh
#print axioms CircleSample.retriangulateMesh
#print axioms CircleSample.retriangulateMesh_spoke
#print axioms CircleSample.retriangulateMesh_exterior_iff
#print axioms spokes_of_retriangulated_grid
#print axioms exists_two_meshes_same_cocircular_sites
#print axioms interior_site_breaks_emptyDisk_and_clear
end
end DT
