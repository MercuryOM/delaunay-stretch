import SpokeApprox
import FiniteRayApprox
import Arms
import Spoke

open Filter Topology Set
open scoped RealInnerProductSpace Classical

namespace DT
noncomputable section

/-!
# Lean11C：有限多换向圆重剖分归纳、共享顶点相容性与渐近多层 `Spokes`

本模块仅只读依赖 `Lean10F`（`SpokeApprox`, `FiniteRayApprox`）与 `R6-review`（`Fans`, `Spoke`, `Arms`, `Pull`），
完成以下核心形式化内容：
1. **两圆根轴恒等式与共享顶点几何定理**：
   - 两几何互异圆至多交于 2 点；
   - 若两几何互异圆均对全体站点 `V` 开圆盘空，则它们的任意共享弦必同时为双方的循环边界弦 `RimEdge`；
   - 因此，任意两几何互异空圆（即使共享 1 个顶点、共享 2 个顶点或共享扇形顶点 `apex`）在公共圆周点对上的 `FanEdge` 自动完全一致。
2. **有限多换向圆的重剖分归纳（`retriangulateList` / `retriangulateFin`）**：
   - 给定任意初始合法全局 `T : Mesh`（**不假设 `T` 已含任何扇形目标边**）及两两相容的有限换向面列表 `L : List (SwitchFace V)`（`T.sites = V`），
     顺序重剖分严格保持 `sites` 不变、保留全部外部边、保留所有已处理圆的完整 `FanEdge`（含全部 `SpokeEdge` 与 `RimEdge`），且重剖分顺序可交换。
3. **层数随 `n` 增长时，固定层最终拥有 `Spokes`、`Barrier`、`Center` 与 `Sample`**：
   - 将 `spokes_of_grid_approx` 推广到 `∀ᶠ n in atTop`（最终成立），允许固定层在前有限步尚未进入截断网格；
   - 当激活层数 `depth n → ∞`（或每固定层最终落入激活列表 `active n`）且每层网格加密精度趋于 `0` 时，
     重剖分网格序列 `T*` 在**每一个固定层**上同时推出 `DT.Spokes`、`DT.Barrier`（`fan_pair` 及 `block_barrier`），
     并保持 `Sample` 及可直接构造 `Arms.Center`。
4. **自相似换向圆族与双臂镜像+中央圆的自动几何互异定理**：
   - 构造 `Similar.comp`、`Similar.pow` 与 `Similar.mapCircle`；
   - 证明当收缩比 `0 < g.k < 1` 且右臂圆心横坐标严格为正时，中央圆 + 右臂任意有限层 + 左臂镜像任意有限层自动满足两两几何互异与 `Pairwise FaceCompat`。
5. **共享 2 顶点正例与四类必要性形式化反例**：
   - 显式正例：两个相交空圆共享 2 个顶点并共享同一扇形顶点 `apex`，重剖分同时保留双方全部辐条与公共边界弦；
   - 四类形式化反例：分别说明去掉“几何互异/相容”、“全局开圆盘空性”、“圆周站点完备枚举 `hon`”、“层数趋于无穷”任一条件时结论必然失效。
-/

/-! ## 第一部分：两圆根轴恒等式、交点上限与共享弦必为双边边界弦 -/

/-- 两个圆在几何上互异（圆心不同或半径不同）。 -/
def DistinctCircles (F₁ F₂ : CircleChart) : Prop :=
  F₁.center ≠ F₂.center ∨ F₁.r ≠ F₂.r

theorem DistinctCircles.symm {F₁ F₂ : CircleChart} (h : DistinctCircles F₁ F₂) :
    DistinctCircles F₂ F₁ :=
  h.elim (fun hc => Or.inl hc.symm) (fun hr => Or.inr hr.symm)

/-- 几何互异的两个圆若共享至少一个圆周点，则其圆心必然不相等。 -/
theorem distinct_centers_of_shared_pt {F₁ F₂ : CircleChart} {u : P}
    (hdist : DistinctCircles F₁ F₂)
    (hu1 : dist F₁.center u = F₁.r) (hu2 : dist F₂.center u = F₂.r) :
    F₁.center ≠ F₂.center := by
  intro hc
  rcases hdist with hne | hr
  · exact hne hc
  · exact hr (by rw [← hu1, ← hu2, hc])

/-- 圆周上两两不同的三点必不共线（纯代数 `Power.variance` 证明）。 -/
theorem CircleChart.turn_ne_zero_of_on_circle {F : CircleChart} {u v w : P}
    (hu : dist F.center u = F.r) (hv : dist F.center v = F.r) (hw : dist F.center w = F.r)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    turn u v w ≠ 0 := by
  intro ht
  obtain ⟨t, rfl⟩ := exists_along_of_turn_eq_zero huv ht
  have hvar := variance u v F.center t
  rw [hu, hv, hw] at hvar
  have hmul : t * (1 - t) * dist u v ^ 2 = 0 := by linarith
  have hdist_pos : 0 < dist u v ^ 2 := pow_pos (dist_pos.mpr huv) 2
  have ht01 : t * (1 - t) = 0 := (mul_eq_zero.mp hmul).resolve_right hdist_pos.ne'
  rcases mul_eq_zero.mp ht01 with rfl | h1
  · exact huw (by simp [along])
  · have ht1 : t = 1 := by linarith
    subst ht1
    exact hvw (by simp [along])

/-- 核心根轴代数恒等式：
    若两个圆心不同的圆 `F₁, F₂` 交于两个不同点 `u ≠ v`，则存在非零实数 `lam ≠ 0`，
    使得对平面上任意点 `z`，两圆的幂差恰为 `lam * turn u v z`。 -/
theorem radical_eq_mul_turn {F₁ F₂ : CircleChart} {u v : P}
    (hc : F₁.center ≠ F₂.center) (huv : u ≠ v)
    (hu1 : dist F₁.center u = F₁.r) (hu2 : dist F₂.center u = F₂.r)
    (hv1 : dist F₁.center v = F₁.r) (hv2 : dist F₂.center v = F₂.r) :
    ∃ lam : ℝ, lam ≠ 0 ∧ ∀ z : P,
      (dist F₂.center z ^ 2 - F₂.r ^ 2) - (dist F₁.center z ^ 2 - F₁.r ^ 2) = lam * turn u v z := by
  let dx : ℝ := v 0 - u 0
  let dy : ℝ := v 1 - u 1
  let wx : ℝ := F₁.center 0 - F₂.center 0
  let wy : ℝ := F₁.center 1 - F₂.center 1
  have hdn_pos : 0 < dx ^ 2 + dy ^ 2 := by
    have h := pow_pos (dist_pos.mpr huv) 2
    rw [dist_eq_norm, norm2] at h
    simp only [PiLp.sub_apply] at h
    dsimp only [dx, dy]
    nlinarith
  have hwn_pos : 0 < wx ^ 2 + wy ^ 2 := by
    have h := pow_pos (dist_pos.mpr hc) 2
    rw [dist_eq_norm, norm2] at h
    simp only [PiLp.sub_apply] at h
    dsimp only [wx, wy]
    nlinarith
  have hdiff_eq : ∀ z : P,
      (dist F₂.center z ^ 2 - F₂.r ^ 2) - (dist F₁.center z ^ 2 - F₁.r ^ 2) =
        2 * (wx * (z 0 - u 0) + wy * (z 1 - u 1)) := by
    intro z
    have h1 : dist F₁.center u ^ 2 = F₁.r ^ 2 := by rw [hu1]
    have h2 : dist F₂.center u ^ 2 = F₂.r ^ 2 := by rw [hu2]
    rw [← h1, ← h2]
    simp only [dist_eq_norm, norm2, PiLp.sub_apply, wx, wy]
    ring
  have horth : wx * dx + wy * dy = 0 := by
    have hv0 := hdiff_eq v
    rw [hv1, hv2] at hv0
    dsimp only [dx, dy]
    linarith
  let num : ℝ := dx * wy - dy * wx
  have hnum_ne : num ≠ 0 := by
    intro h0
    have hlag : num ^ 2 + (wx * dx + wy * dy) ^ 2 = (dx ^ 2 + dy ^ 2) * (wx ^ 2 + wy ^ 2) := by
      dsimp only [num]; ring
    rw [h0, horth] at hlag
    have hpos : 0 < (dx ^ 2 + dy ^ 2) * (wx ^ 2 + wy ^ 2) := mul_pos hdn_pos hwn_pos
    linarith
  let lam : ℝ := 2 * num / (dx ^ 2 + dy ^ 2)
  refine ⟨lam, div_ne_zero (mul_ne_zero two_ne_zero hnum_ne) hdn_pos.ne', ?_⟩
  intro z
  rw [hdiff_eq z]
  dsimp only [lam, num]
  rw [div_mul_eq_mul_div, eq_div_iff hdn_pos.ne']
  unfold turn
  dsimp only [dx, dy] at horth ⊢
  have haux := congrArg (fun t => 2 * ((v 0 - u 0) * (z 0 - u 0) + (v 1 - u 1) * (z 1 - u 1)) * t) horth
  dsimp only at haux
  linarith

/-- 两个几何互异的圆至多交于两个不同点。 -/
theorem shared_points_le_two {F₁ F₂ : CircleChart} {u v w : P}
    (hdist : DistinctCircles F₁ F₂) (huv : u ≠ v)
    (hu1 : dist F₁.center u = F₁.r) (hu2 : dist F₂.center u = F₂.r)
    (hv1 : dist F₁.center v = F₁.r) (hv2 : dist F₂.center v = F₂.r)
    (hw1 : dist F₁.center w = F₁.r) (hw2 : dist F₂.center w = F₂.r) :
    w = u ∨ w = v := by
  by_contra hne
  push Not at hne
  have hc := distinct_centers_of_shared_pt hdist hu1 hu2
  obtain ⟨lam, hlam, hrad⟩ := radical_eq_mul_turn hc huv hu1 hu2 hv1 hv2
  have h0 := hrad w
  rw [hw1, hw2] at h0
  have ht0 : turn u v w = 0 := (mul_eq_zero.mp (by linarith : lam * turn u v w = 0)).resolve_left hlam
  exact F₁.turn_ne_zero_of_on_circle hu1 hv1 hw1 huv hne.1.symm hne.2.symm ht0

namespace CircleSample

variable {F : CircleChart} (C : CircleSample F)

/-- 若 `(i, j)` 不是 `C` 的循环相邻边界弦，则必存在严格位于 `(C.pt i, C.pt j)` 两侧的两个采样点。 -/
theorem exists_both_sides_of_not_rim {i j : Fin C.m}
    (hij : i ≠ j) (hnrim : ¬ C.IsRimIdx i j) :
    (∃ k₁ : Fin C.m, 0 < turn (C.pt i) (C.pt j) (C.pt k₁)) ∧
    (∃ k₂ : Fin C.m, turn (C.pt i) (C.pt j) (C.pt k₂) < 0) := by
  have hj_ne_next : j ≠ C.next i := fun h => hnrim (Or.inl h)
  have hj_ne_prev : j ≠ C.prev i := by
    intro h
    apply hnrim
    right
    rw [h, C.next_prev]
  constructor
  · refine ⟨C.prev i, ?_⟩
    have hpos : 0 < turn (C.pt (C.prev i)) (C.pt (C.next (C.prev i))) (C.pt j) :=
      C.turn_rim_pos hj_ne_prev (by rw [C.next_prev]; exact hij.symm)
    rw [C.next_prev] at hpos
    have hcyc : turn (C.pt i) (C.pt j) (C.pt (C.prev i)) =
        turn (C.pt (C.prev i)) (C.pt i) (C.pt j) := by
      simp [turn]; ring
    linarith
  · refine ⟨C.next i, ?_⟩
    have hpos : 0 < turn (C.pt i) (C.pt (C.next i)) (C.pt j) :=
      C.turn_rim_pos hij.symm hj_ne_next
    have hrev : turn (C.pt i) (C.pt j) (C.pt (C.next i)) =
        -turn (C.pt i) (C.pt (C.next i)) (C.pt j) := by
      simp [turn]; ring
    linarith

/-- 纯几何半平面刻画 `IsRimIdx`：圆周两点 `(i, j)`（`i ≠ j`）为循环相邻边界弦，
    当且仅当其余采样点全部落于其同一闭半平面。 -/
theorem isRimIdx_iff_same_halfplane {i j : Fin C.m} (hij : i ≠ j) :
    C.IsRimIdx i j ↔
      (∀ k : Fin C.m, 0 ≤ turn (C.pt i) (C.pt j) (C.pt k)) ∨
      (∀ k : Fin C.m, turn (C.pt i) (C.pt j) (C.pt k) ≤ 0) := by
  constructor
  · rintro (rfl | rfl)
    · left
      exact C.turn_rim_nonneg i
    · right
      intro k
      have hnn := C.turn_rim_nonneg j k
      have hswap : turn (C.pt (C.next j)) (C.pt j) (C.pt k) =
          -turn (C.pt j) (C.pt (C.next j)) (C.pt k) := by
        simp [turn]; ring
      linarith
  · intro hside
    by_contra hnrim
    obtain ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ := C.exists_both_sides_of_not_rim hij hnrim
    rcases hside with hpos | hneg
    · linarith [hpos k₂]
    · linarith [hneg k₁]

/-- 核心共享顶点几何定理：
    若 `F₁, F₂` 几何互异，且 `F₂` 对 `C₁` 的全部采样点满足开圆盘空性，
    则任何同时落在 `∂F₂` 上的两个不同采样点 `C₁.pt i, C₁.pt j` 必构成 `C₁` 的循环边界弦 `IsRimIdx`。 -/
theorem shared_chord_is_rim {F₁ F₂ : CircleChart} (C₁ : CircleSample F₁)
    (hdist : DistinctCircles F₁ F₂)
    (hempty₂ : ∀ k : Fin C₁.m, F₂.r ≤ dist F₂.center (C₁.pt k))
    {i j : Fin C₁.m} (hij : i ≠ j)
    (hi2 : dist F₂.center (C₁.pt i) = F₂.r) (hj2 : dist F₂.center (C₁.pt j) = F₂.r) :
    C₁.IsRimIdx i j := by
  have hi1 : dist F₁.center (C₁.pt i) = F₁.r := C₁.dist_center_pt i
  have hj1 : dist F₁.center (C₁.pt j) = F₁.r := C₁.dist_center_pt j
  have hne : C₁.pt i ≠ C₁.pt j := fun h => hij (C₁.pt_injective h)
  have hc := distinct_centers_of_shared_pt hdist hi1 hi2
  obtain ⟨lam, hlam, hrad⟩ := radical_eq_mul_turn hc hne hi1 hi2 hj1 hj2
  have hnonneg : ∀ k : Fin C₁.m, 0 ≤ lam * turn (C₁.pt i) (C₁.pt j) (C₁.pt k) := by
    intro k
    have hk := hrad (C₁.pt k)
    rw [C₁.dist_center_pt k, sub_self, sub_zero] at hk
    have hge : F₂.r ^ 2 ≤ dist F₂.center (C₁.pt k) ^ 2 :=
      pow_le_pow_left₀ F₂.pos.le (hempty₂ k) 2
    linarith
  rw [C₁.isRimIdx_iff_same_halfplane hij]
  rcases lt_or_gt_of_ne hlam with hneg | hpos
  · right
    intro k
    nlinarith [hnonneg k]
  · left
    intro k
    nlinarith [hnonneg k]

theorem fanEdge_irrefl (x : P) : ¬ C.FanEdge x x := by
  rintro ⟨i, j, hij, hx, hy⟩
  exact C.isFanIdx_ne hij (C.pt_injective (hx.symm.trans hy))

end CircleSample

/-! ## 第二部分：有限多换向圆 `SwitchFace`、`FaceCompat` 与重剖分归纳 -/

/-- 有限站点集 `V` 上的单个空换向圆面规格：
    打包了圆参数 `chart`、按角严格有序的采样 `sample`、全局开圆盘空性 `empty`、
    采样点属于 `V`（`sub`）及圆周站点完备枚举（`on_circle`）。 -/
structure SwitchFace (V : Finset P) where
  chart : CircleChart
  sample : CircleSample chart
  empty : ∀ z ∈ V, chart.r ≤ dist chart.center z
  sub : ∀ i : Fin sample.m, sample.pt i ∈ V
  on_circle : ∀ z ∈ V, dist chart.center z = chart.r → ∃ i : Fin sample.m, z = sample.pt i

namespace SwitchFace

variable {V : Finset P}

/-- 点 `z` 位于换向圆 `Φ` 的圆周上。 -/
def on (Φ : SwitchFace V) (z : P) : Prop :=
  dist Φ.chart.center z = Φ.chart.r

theorem on_pt (Φ : SwitchFace V) (i : Fin Φ.sample.m) : Φ.on (Φ.sample.pt i) :=
  Φ.sample.dist_center_pt i

theorem on_apex (Φ : SwitchFace V) : Φ.on Φ.sample.apex :=
  Φ.on_pt Φ.sample.apexIdx

theorem fanEdge_ends_mem (Φ : SwitchFace V) {x y : P} (h : Φ.sample.FanEdge x y) :
    x ∈ V ∧ y ∈ V ∧ x ≠ y := by
  obtain ⟨i, j, hij, rfl, rfl⟩ := h
  exact ⟨Φ.sub i, Φ.sub j, fun e => Φ.sample.isFanIdx_ne hij (Φ.sample.pt_injective e)⟩

theorem fanEdge_ends_on (Φ : SwitchFace V) {x y : P} (h : Φ.sample.FanEdge x y) :
    Φ.on x ∧ Φ.on y := by
  obtain ⟨i, j, _, rfl, rfl⟩ := h
  exact ⟨Φ.on_pt i, Φ.on_pt j⟩

/-- 两个几何互异的空圆面在任意共同圆周点对上，`FanEdge` 自动完全等价！
    覆盖共享 0 顶点、共享 1 顶点、共享 2 顶点（此时公共弦必为双边 `RimEdge`）全部情形。 -/
theorem fanEdge_iff_of_distinct {Φ₁ Φ₂ : SwitchFace V}
    (hdist : DistinctCircles Φ₁.chart Φ₂.chart)
    {x y : P} (hx1 : Φ₁.on x) (hy1 : Φ₁.on y) (hx2 : Φ₂.on x) (hy2 : Φ₂.on y) :
    Φ₁.sample.FanEdge x y ↔ Φ₂.sample.FanEdge x y := by
  constructor
  · intro h1
    obtain ⟨hxV, hyV, hne⟩ := Φ₁.fanEdge_ends_mem h1
    obtain ⟨i₂, rfl⟩ := Φ₂.on_circle x hxV hx2
    obtain ⟨j₂, rfl⟩ := Φ₂.on_circle y hyV hy2
    have hij₂ : i₂ ≠ j₂ := fun e => hne (congrArg Φ₂.sample.pt e)
    have hrim₂ : Φ₂.sample.IsRimIdx i₂ j₂ :=
      Φ₂.sample.shared_chord_is_rim hdist.symm (fun k => Φ₁.empty _ (Φ₂.sub k)) hij₂ hx1 hy1
    exact ⟨i₂, j₂, Or.inr hrim₂, rfl, rfl⟩
  · intro h2
    obtain ⟨hxV, hyV, hne⟩ := Φ₂.fanEdge_ends_mem h2
    obtain ⟨i₁, rfl⟩ := Φ₁.on_circle x hxV hx1
    obtain ⟨j₁, rfl⟩ := Φ₁.on_circle y hyV hy1
    have hij₁ : i₁ ≠ j₁ := fun e => hne (congrArg Φ₁.sample.pt e)
    have hrim₁ : Φ₁.sample.IsRimIdx i₁ j₁ :=
      Φ₁.sample.shared_chord_is_rim hdist (fun k => Φ₂.empty _ (Φ₁.sub k)) hij₁ hx2 hy2
    exact ⟨i₁, j₁, Or.inr hrim₁, rfl, rfl⟩

/-- 同一几何圆上的两个完备枚举若指定相同的扇形顶点 `apex`，则两者的 `FanEdge` 完全等价。 -/
theorem fanEdge_iff_of_same_circle_apex {Φ₁ Φ₂ : SwitchFace V}
    (hc : Φ₁.chart.center = Φ₂.chart.center) (hr : Φ₁.chart.r = Φ₂.chart.r)
    (hapex : Φ₁.sample.apex = Φ₂.sample.apex) {x y : P} :
    Φ₁.sample.FanEdge x y ↔ Φ₂.sample.FanEdge x y := by
  have hon_iff : ∀ z, Φ₁.on z ↔ Φ₂.on z := fun z => by
    unfold SwitchFace.on; rw [hc, hr]
  have aux : ∀ (A B : SwitchFace V),
      (∀ z, A.on z ↔ B.on z) → A.sample.apex = B.sample.apex →
      A.sample.FanEdge x y → B.sample.FanEdge x y := by
    intro A B hon hax hA
    obtain ⟨i, j, hij, rfl, rfl⟩ := hA
    obtain ⟨i', hi'⟩ := B.on_circle (A.sample.pt i) (A.sub i) ((hon _).mp (A.on_pt i))
    obtain ⟨j', hj'⟩ := B.on_circle (A.sample.pt j) (A.sub j) ((hon _).mp (A.on_pt j))
    have hne_pt : A.sample.pt i ≠ A.sample.pt j :=
      fun e => A.sample.isFanIdx_ne hij (A.sample.pt_injective e)
    have hij' : i' ≠ j' := fun e => hne_pt (hi'.trans ((congrArg B.sample.pt e).trans hj'.symm))
    rcases hij with ⟨_, hia | hja⟩ | hrim
    · refine ⟨i', j', Or.inl ⟨hij', Or.inl ?_⟩, hi', hj'⟩
      apply B.sample.pt_injective
      rw [← hi', hia]; exact hax
    · refine ⟨i', j', Or.inl ⟨hij', Or.inr ?_⟩, hi', hj'⟩
      apply B.sample.pt_injective
      rw [← hj', hja]; exact hax
    · have hside := (A.sample.isRimIdx_iff_same_halfplane (A.sample.isFanIdx_ne (Or.inr hrim))).mp hrim
      have hrim' : B.sample.IsRimIdx i' j' := by
        rw [B.sample.isRimIdx_iff_same_halfplane hij']
        rcases hside with hpos | hneg
        · left
          intro k'
          obtain ⟨k, hk⟩ := A.on_circle (B.sample.pt k') (B.sub k') ((hon _).mpr (B.on_pt k'))
          rw [← hi', ← hj', hk]
          exact hpos k
        · right
          intro k'
          obtain ⟨k, hk⟩ := A.on_circle (B.sample.pt k') (B.sub k') ((hon _).mpr (B.on_pt k'))
          rw [← hi', ← hj', hk]
          exact hneg k
      exact ⟨i', j', Or.inr hrim', hi', hj'⟩
  exact ⟨aux Φ₁ Φ₂ hon_iff hapex, aux Φ₂ Φ₁ (fun z => (hon_iff z).symm) hapex.symm⟩

end SwitchFace

/-- 两个空换向面的明确相容条件：
    在任意公共圆周点对上，两者的 `FanEdge` 一致。
    - 只要两圆几何互异（`DistinctCircles`），该条件**自动成立**（含共享 0/1/2 顶点与共享 `apex`）；
    - 若两圆几何重合，则等价于同一扇形顶点（`apex₁ = apex₂`）。 -/
def FaceCompat {V : Finset P} (Φ₁ Φ₂ : SwitchFace V) : Prop :=
  ∀ x y : P, Φ₁.on x → Φ₁.on y → Φ₂.on x → Φ₂.on y →
    (Φ₁.sample.FanEdge x y ↔ Φ₂.sample.FanEdge x y)

theorem FaceCompat.refl {V : Finset P} (Φ : SwitchFace V) : FaceCompat Φ Φ :=
  fun _ _ _ _ _ _ => Iff.rfl

theorem FaceCompat.symm {V : Finset P} {Φ₁ Φ₂ : SwitchFace V} (h : FaceCompat Φ₁ Φ₂) :
    FaceCompat Φ₂ Φ₁ :=
  fun x y hx2 hy2 hx1 hy1 => (h x y hx1 hy1 hx2 hy2).symm

/-- 充分条件 1：几何互异的两个空圆面**自动满足** `FaceCompat`（无视共享顶点个数）。 -/
theorem FaceCompat.of_distinct {V : Finset P} {Φ₁ Φ₂ : SwitchFace V}
    (hdist : DistinctCircles Φ₁.chart Φ₂.chart) : FaceCompat Φ₁ Φ₂ :=
  fun _ _ hx1 hy1 hx2 hy2 => SwitchFace.fanEdge_iff_of_distinct hdist hx1 hy1 hx2 hy2

/-- 充分条件 2：同几何圆但具有相同扇形顶点的两个空圆面自动满足 `FaceCompat`。 -/
theorem FaceCompat.of_same_circle_apex {V : Finset P} {Φ₁ Φ₂ : SwitchFace V}
    (hc : Φ₁.chart.center = Φ₂.chart.center) (hr : Φ₁.chart.r = Φ₂.chart.r)
    (hapex : Φ₁.sample.apex = Φ₂.sample.apex) : FaceCompat Φ₁ Φ₂ :=
  fun _ _ _ _ _ _ => SwitchFace.fanEdge_iff_of_same_circle_apex hc hr hapex

/-- 单步空圆面重剖分（参数化于固定站点集 `V` 与等式 `hV : T.sites = V`，便于多步归纳与组合）。 -/
def retriangulateOne {V : Finset P} (T : Mesh) (hV : T.sites = V) (Φ : SwitchFace V) : Mesh :=
  Φ.sample.retriangulateMesh T
    (fun z hz => Φ.empty z (hV ▸ hz))
    (fun i => hV.symm ▸ Φ.sub i)
    (fun z hz => Φ.on_circle z (hV ▸ hz))

theorem retriangulateOne_sites {V : Finset P} (T : Mesh) (hV : T.sites = V) (Φ : SwitchFace V) :
    (retriangulateOne T hV Φ).sites = T.sites := rfl

theorem retriangulateOne_sites_eq {V : Finset P} (T : Mesh) (hV : T.sites = V) (Φ : SwitchFace V) :
    (retriangulateOne T hV Φ).sites = V := hV

theorem retriangulateOne_edge_iff {V : Finset P} (T : Mesh) (hV : T.sites = V)
    (Φ : SwitchFace V) (x y : P) :
    (retriangulateOne T hV Φ).edge x y ↔
      if Φ.on x ∧ Φ.on y then Φ.sample.FanEdge x y else T.edge x y := Iff.rfl

theorem retriangulateOne_face_iff {V : Finset P} (T : Mesh) (hV : T.sites = V)
    (Φ : SwitchFace V) {x y : P} (hx : Φ.on x) (hy : Φ.on y) :
    (retriangulateOne T hV Φ).edge x y ↔ Φ.sample.FanEdge x y := by
  rw [retriangulateOne_edge_iff, ite_eq_left ⟨hx, hy⟩]

theorem retriangulateOne_exterior_iff {V : Finset P} (T : Mesh) (hV : T.sites = V)
    (Φ : SwitchFace V) {x y : P} (h : ¬ (Φ.on x ∧ Φ.on y)) :
    (retriangulateOne T hV Φ).edge x y ↔ T.edge x y := by
  rw [retriangulateOne_edge_iff, ite_eq_right h]

/-- 单步保持引理：对 `Φ₂` 执行重剖分，精确保持任意与之 `FaceCompat` 的已处理圆面 `Φ₁` 的全部 `FanEdge`。 -/
theorem retriangulateOne_preserves_face {V : Finset P} (T : Mesh) (hV : T.sites = V)
    {Φ₁ Φ₂ : SwitchFace V} (hcompat : FaceCompat Φ₁ Φ₂)
    (hdone : ∀ x y, Φ₁.on x → Φ₁.on y → (T.edge x y ↔ Φ₁.sample.FanEdge x y)) :
    ∀ x y, Φ₁.on x → Φ₁.on y →
      ((retriangulateOne T hV Φ₂).edge x y ↔ Φ₁.sample.FanEdge x y) := by
  intro x y hx1 hy1
  rw [retriangulateOne_edge_iff]
  by_cases h2 : Φ₂.on x ∧ Φ₂.on y
  · rw [ite_eq_left h2]
    exact (hcompat x y hx1 hy1 h2.1 h2.2).symm
  · rw [ite_eq_right h2]
    exact hdone x y hx1 hy1

/-- 交换律：任意两个相容空圆面 `Φ₁, Φ₂` 的重剖分顺序完全可交换（边关系逐点等价）。 -/
theorem retriangulateOne_comm_edge {V : Finset P} (T : Mesh) (hV : T.sites = V)
    {Φ₁ Φ₂ : SwitchFace V} (hcompat : FaceCompat Φ₁ Φ₂) (x y : P) :
    (retriangulateOne (retriangulateOne T hV Φ₁) (retriangulateOne_sites_eq T hV Φ₁) Φ₂).edge x y ↔
      (retriangulateOne (retriangulateOne T hV Φ₂) (retriangulateOne_sites_eq T hV Φ₂) Φ₁).edge x y := by
  rw [retriangulateOne_edge_iff, retriangulateOne_edge_iff,
    retriangulateOne_edge_iff, retriangulateOne_edge_iff]
  by_cases h1 : Φ₁.on x ∧ Φ₁.on y
  · by_cases h2 : Φ₂.on x ∧ Φ₂.on y
    · rw [ite_eq_left h2, ite_eq_left h1]
      exact (hcompat x y h1.1 h1.2 h2.1 h2.2).symm
    · rw [ite_eq_right h2, ite_eq_left h1, ite_eq_left h1]
  · by_cases h2 : Φ₂.on x ∧ Φ₂.on y
    · rw [ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h1, ite_eq_right h2]

/-- 有限多个换向圆的顺序重剖分（对列表 `L : List (SwitchFace V)` 结构递归折叠）。
    每一步严格保持 `sites = V` 不变。 -/
def retriangulateList {V : Finset P} (T : Mesh) (hV : T.sites = V) : List (SwitchFace V) → Mesh
  | [] => T
  | Φ :: rest => retriangulateList (retriangulateOne T hV Φ) (retriangulateOne_sites_eq T hV Φ) rest

/-- 有限多圆重剖分严格保持站点集合 `sites` 不变。 -/
theorem retriangulateList_sites {V : Finset P} (T : Mesh) (hV : T.sites = V)
    (L : List (SwitchFace V)) :
    (retriangulateList T hV L).sites = T.sites := by
  induction L generalizing T with
  | nil => rfl
  | cons Φ rest ih =>
    exact ih (retriangulateOne T hV Φ) (retriangulateOne_sites_eq T hV Φ)

/-- 有限多圆重剖分严格保持所有位于全部处理圆外部的边不变。 -/
theorem retriangulateList_exterior_iff {V : Finset P} (T : Mesh) (hV : T.sites = V)
    (L : List (SwitchFace V))
    {x y : P} (hext : ∀ Φ ∈ L, ¬ (Φ.on x ∧ Φ.on y)) :
    (retriangulateList T hV L).edge x y ↔ T.edge x y := by
  induction L generalizing T with
  | nil => rfl
  | cons Φ rest ih =>
    have hΦ : ¬ (Φ.on x ∧ Φ.on y) := hext Φ (List.mem_cons_self ..)
    have hrest : ∀ Ψ ∈ rest, ¬ (Ψ.on x ∧ Ψ.on y) :=
      fun Ψ hΨ => hext Ψ (List.mem_cons_of_mem _ hΨ)
    rw [retriangulateList, ih (retriangulateOne T hV Φ) (retriangulateOne_sites_eq T hV Φ) hrest,
      retriangulateOne_exterior_iff T hV Φ hΦ]

/-- 辅助保持引理：若 `T` 已完成某面 `Φ₀`，且后续列表 `L` 中所有面均与 `Φ₀` 相容，
    则对 `L` 执行多圆重剖分后，`Φ₀` 的全部 `FanEdge` 精确保持不变。 -/
theorem retriangulateList_preserves_face {V : Finset P} (T : Mesh) (hV : T.sites = V)
    (L : List (SwitchFace V)) {Φ₀ : SwitchFace V}
    (hcompat : ∀ Ψ ∈ L, FaceCompat Φ₀ Ψ)
    (hdone : ∀ x y, Φ₀.on x → Φ₀.on y → (T.edge x y ↔ Φ₀.sample.FanEdge x y)) :
    ∀ x y, Φ₀.on x → Φ₀.on y →
      ((retriangulateList T hV L).edge x y ↔ Φ₀.sample.FanEdge x y) := by
  induction L generalizing T with
  | nil => exact hdone
  | cons Ψ rest ih =>
    have h1 : FaceCompat Φ₀ Ψ := hcompat Ψ (List.mem_cons_self ..)
    have hrest : ∀ Ω ∈ rest, FaceCompat Φ₀ Ω :=
      fun Ω hΩ => hcompat Ω (List.mem_cons_of_mem _ hΩ)
    exact ih (retriangulateOne T hV Ψ) (retriangulateOne_sites_eq T hV Ψ) hrest
      (retriangulateOne_preserves_face T hV h1 hdone)

/-- 有限多换向圆重剖分主归纳定理（`FanEdge` 精确刻画）：
    给定任意初始全局合法 `T : Mesh`（不假设已含任何目标扇形边）和两两满足 `FaceCompat` 的有限换向圆列表 `L`，
    重剖分结果 `retriangulateList T hV L` 是同一 `T.sites` 上的合法全局 `Mesh`，
    且对列表中**每一个**圆面 `Φ ∈ L`，其圆周内边集恰好等于 `Φ.sample.FanEdge`。 -/
theorem retriangulateList_face_iff {V : Finset P} (T : Mesh) (hV : T.sites = V)
    (L : List (SwitchFace V)) (hpw : L.Pairwise FaceCompat) :
    ∀ Φ ∈ L, ∀ x y, Φ.on x → Φ.on y →
      ((retriangulateList T hV L).edge x y ↔ Φ.sample.FanEdge x y) := by
  induction L generalizing T with
  | nil =>
    intro Φ hΦ
    cases hΦ
  | cons Ψ rest ih =>
    rw [List.pairwise_cons] at hpw
    obtain ⟨hΨ_compat, hrest_pw⟩ := hpw
    intro Φ hΦ
    rcases List.mem_cons.mp hΦ with rfl | hΦ_rest
    · exact retriangulateList_preserves_face (retriangulateOne T hV Φ)
        (retriangulateOne_sites_eq T hV Φ) rest hΨ_compat
        (fun x y hx hy => retriangulateOne_face_iff T hV Φ hx hy)
    · exact ih (retriangulateOne T hV Ψ) (retriangulateOne_sites_eq T hV Ψ) hrest_pw Φ hΦ_rest

/-- 推论 1（全部扇形辐条保留）：对列表中每一个换向圆 `Φ ∈ L`，所有从 `Φ.sample.apex` 出发的辐条均为合法边。 -/
theorem retriangulateList_spoke {V : Finset P} (T : Mesh) (hV : T.sites = V)
    (L : List (SwitchFace V)) (hpw : L.Pairwise FaceCompat)
    {Φ : SwitchFace V} (hΦ : Φ ∈ L) {i : Fin Φ.sample.m} (hi : i ≠ Φ.sample.apexIdx) :
    (retriangulateList T hV L).edge Φ.sample.apex (Φ.sample.pt i) := by
  rw [retriangulateList_face_iff T hV L hpw Φ hΦ _ _ Φ.on_apex (Φ.on_pt i)]
  exact ⟨Φ.sample.apexIdx, i, Or.inl ⟨hi.symm, Or.inl rfl⟩, rfl, rfl⟩

/-- 推论 2（全部循环边界弦保留）：对列表中每一个换向圆 `Φ ∈ L`，所有边界弦均为合法边。 -/
theorem retriangulateList_rim {V : Finset P} (T : Mesh) (hV : T.sites = V)
    (L : List (SwitchFace V)) (hpw : L.Pairwise FaceCompat)
    {Φ : SwitchFace V} (hΦ : Φ ∈ L) (k : Fin Φ.sample.m) :
    (retriangulateList T hV L).edge (Φ.sample.pt k) (Φ.sample.pt (Φ.sample.next k)) := by
  rw [retriangulateList_face_iff T hV L hpw Φ hΦ _ _ (Φ.on_pt k) (Φ.on_pt (Φ.sample.next k))]
  exact ⟨k, Φ.sample.next k, Or.inr (Or.inl rfl), rfl, rfl⟩

/-- 推论 3（几何互异列表直接推出全部相容与全部辐条保留）。 -/
theorem retriangulateList_spoke_of_distinct {V : Finset P} (T : Mesh) (hV : T.sites = V)
    (L : List (SwitchFace V))
    (hdist : L.Pairwise (fun Φ₁ Φ₂ => DistinctCircles Φ₁.chart Φ₂.chart))
    {Φ : SwitchFace V} (hΦ : Φ ∈ L) {i : Fin Φ.sample.m} (hi : i ≠ Φ.sample.apexIdx) :
    (retriangulateList T hV L).edge Φ.sample.apex (Φ.sample.pt i) :=
  retriangulateList_spoke T hV L (hdist.imp (fun h => FaceCompat.of_distinct h)) hΦ hi

/-- 有限索引族 `Fin N` 版本的重剖分封装。 -/
def retriangulateFin {V : Finset P} (T : Mesh) (hV : T.sites = V)
    {N : ℕ} (faces : Fin N → SwitchFace V) : Mesh :=
  retriangulateList T hV (List.ofFn faces)

theorem retriangulateFin_sites {V : Finset P} (T : Mesh) (hV : T.sites = V)
    {N : ℕ} (faces : Fin N → SwitchFace V) :
    (retriangulateFin T hV faces).sites = T.sites :=
  retriangulateList_sites T hV (List.ofFn faces)

theorem pairwise_ofFn_of_ne {α : Type*} {R : α → α → Prop} {N : ℕ} {f : Fin N → α}
    (h : ∀ i j : Fin N, i ≠ j → R (f i) (f j)) :
    (List.ofFn f).Pairwise R := by
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab
  simp only [List.length_ofFn] at ha hb
  simp only [List.getElem_ofFn]
  exact h ⟨a, ha⟩ ⟨b, hb⟩ (fun e => Nat.ne_of_lt hab (congrArg Fin.val e))

theorem retriangulateFin_spoke {V : Finset P} (T : Mesh) (hV : T.sites = V)
    {N : ℕ} (faces : Fin N → SwitchFace V)
    (hcompat : ∀ a b : Fin N, a ≠ b → FaceCompat (faces a) (faces b))
    (a : Fin N) {i : Fin (faces a).sample.m} (hi : i ≠ (faces a).sample.apexIdx) :
    (retriangulateFin T hV faces).edge (faces a).sample.apex ((faces a).sample.pt i) :=
  retriangulateList_spoke T hV (List.ofFn faces) (pairwise_ofFn_of_ne hcompat)
    (List.mem_ofFn.mpr ⟨a, rfl⟩) hi

theorem retriangulateFin_face_iff {V : Finset P} (T : Mesh) (hV : T.sites = V)
    {N : ℕ} (faces : Fin N → SwitchFace V)
    (hcompat : ∀ a b : Fin N, a ≠ b → FaceCompat (faces a) (faces b))
    (a : Fin N) {x y : P} (hx : (faces a).on x) (hy : (faces a).on y) :
    (retriangulateFin T hV faces).edge x y ↔ (faces a).sample.FanEdge x y :=
  retriangulateList_face_iff T hV (List.ofFn faces) (pairwise_ofFn_of_ne hcompat)
    (faces a) (List.mem_ofFn.mpr ⟨a, rfl⟩) x y hx hy

theorem retriangulateFin_exterior_iff {V : Finset P} (T : Mesh) (hV : T.sites = V)
    {N : ℕ} (faces : Fin N → SwitchFace V)
    {x y : P} (hext : ∀ a : Fin N, ¬ ((faces a).on x ∧ (faces a).on y)) :
    (retriangulateFin T hV faces).edge x y ↔ T.edge x y :=
  retriangulateList_exterior_iff T hV (List.ofFn faces) (fun Φ hΦ => by
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hΦ
    exact hext a)

/-- 共享顶点专项定理：两个几何互异空圆即使共享同一扇形顶点 `apex`（甚至再共享另一弧端点），
    同时重剖分后两者从共享 `apex` 出发的全部辐条全部同时合法存在且顺序无关。 -/
theorem retriangulateTwo_shared_apex_spokes {V : Finset P} (T : Mesh) (hV : T.sites = V)
    (Φ₁ Φ₂ : SwitchFace V)
    (hdist : DistinctCircles Φ₁.chart Φ₂.chart)
    (hshared : Φ₁.sample.apex = Φ₂.sample.apex) :
    let T' := retriangulateList T hV [Φ₁, Φ₂]
    T'.sites = T.sites ∧
    (∀ i : Fin Φ₁.sample.m, i ≠ Φ₁.sample.apexIdx → T'.edge Φ₁.sample.apex (Φ₁.sample.pt i)) ∧
    (∀ j : Fin Φ₂.sample.m, j ≠ Φ₂.sample.apexIdx → T'.edge Φ₁.sample.apex (Φ₂.sample.pt j)) ∧
    (∀ x y, T'.edge x y ↔ (retriangulateList T hV [Φ₂, Φ₁]).edge x y) := by
  have hcompat : FaceCompat Φ₁ Φ₂ := FaceCompat.of_distinct hdist
  have hpw : ([Φ₁, Φ₂] : List (SwitchFace V)).Pairwise FaceCompat := by
    simp [hcompat]
  refine ⟨retriangulateList_sites T hV [Φ₁, Φ₂], ?_, ?_, ?_⟩
  · intro i hi
    exact retriangulateList_spoke T hV [Φ₁, Φ₂] hpw (by simp) hi
  · intro j hj
    rw [hshared]
    exact retriangulateList_spoke T hV [Φ₁, Φ₂] hpw (by simp) hj
  · intro x y
    exact retriangulateOne_comm_edge T hV hcompat x y

/-! ## 第三部分：层数随 `n` 增长时，固定层最终拥有 `Spokes`、`Barrier`、`Center` 与 `Sample` -/

/-- 将 `Lean10F` 的 `spokes_of_grid_approx` 推广到“最终成立”（`∀ᶠ n in atTop`）：
    对于动态截断层数随 `n` 增长的网格序列，固定层在前有限步可能尚未进入网格，
    只要在 `n` 足够大后该层网格边全部出现，依然严格导出 `DT.Spokes`。 -/
theorem spokes_of_eventually_grid_approx
    {T : ℕ → Mesh} {F : CircleChart} {l r apex : ℝ}
    {grid : ℕ → Set ℝ} {ε : ℕ → ℝ}
    (hε_lim : Tendsto ε atTop (𝓝 0))
    (h_edges : ∀ᶠ n in atTop, ∀ s ∈ grid n, s ∈ Ioo l r →
      (T n).edge (F.atAngle apex) (F.atAngle s))
    (h_grid : ∀ t ∈ Ioo l r, ∀ᶠ n in atTop, ∃ s ∈ grid n, |s - t| ≤ ε n) :
    Spokes T F l r apex := by
  classical
  intro t ht
  have hδ : 0 < min (t - l) (r - t) := lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
  have hε_small : ∀ᶠ n in atTop, ε n < min (t - l) (r - t) :=
    hε_lim.eventually (gt_mem_nhds hδ)
  have hcomb : ∀ᶠ n in atTop,
      (∃ s ∈ grid n, |s - t| ≤ ε n ∧ s ∈ Ioo l r) ∧
      (∀ s ∈ grid n, s ∈ Ioo l r → (T n).edge (F.atAngle apex) (F.atAngle s)) := by
    filter_upwards [h_grid t ht, hε_small, h_edges] with n ⟨s, hs, hdist⟩ hlt hedge
    have h1 : ε n < t - l := lt_of_lt_of_le hlt (min_le_left _ _)
    have h2 : ε n < r - t := lt_of_lt_of_le hlt (min_le_right _ _)
    obtain ⟨hlo, hhi⟩ := abs_le.mp hdist
    exact ⟨⟨s, hs, hdist, ⟨by linarith, by linarith⟩⟩, hedge⟩
  let s_seq : ℕ → ℝ := fun n =>
    if h : ∃ s ∈ grid n, |s - t| ≤ ε n ∧ s ∈ Ioo l r then Classical.choose h else t
  refine ⟨fun n => F.atAngle (s_seq n), ?_, ?_⟩
  · have hs_lim : Tendsto s_seq atTop (𝓝 t) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      have hε_η : ∀ᶠ n in atTop, ε n < η := hε_lim.eventually (gt_mem_nhds hη)
      obtain ⟨N, hN⟩ := (hcomb.and hε_η).exists_forall_of_atTop
      refine ⟨N, fun n hn => ?_⟩
      obtain ⟨⟨hex, _⟩, hlt⟩ := hN n hn
      have hspec := Classical.choose_spec hex
      rw [Real.dist_eq]
      dsimp [s_seq]
      rw [dite_eq_left hex]
      exact lt_of_le_of_lt hspec.2.1 hlt
    exact (F.continuous_atAngle.tendsto t).comp hs_lim
  · filter_upwards [hcomb] with n ⟨hex, hedge⟩
    have hspec := Classical.choose_spec hex
    dsimp [s_seq]
    rw [dite_eq_left hex]
    exact hedge _ hspec.1 hspec.2.2

/-- 动态加密深度版的二进圆弧 `Spokes`：
    允许第 `n` 步在固定圆上的二进加密深度为 `d n`（只要 `d n → ∞`，例如对角化 `d n = n - j`），
    且扇形边只需最终出现，即推出 `DT.Spokes`。 -/
theorem spokes_of_eventually_dyadicGrid
    {T : ℕ → Mesh} {F : CircleChart} {l r apex : ℝ}
    {d : ℕ → ℕ} (hlr : l ≤ r) (hd : Tendsto d atTop atTop)
    (h_edges : ∀ᶠ n in atTop, ∀ s ∈ dyadicGrid l r (d n), s ∈ Ioo l r →
      (T n).edge (F.atAngle apex) (F.atAngle s)) :
    Spokes T F l r apex := by
  let ε : ℕ → ℝ := fun n => (r - l) / (2 : ℝ) ^ (d n)
  have hpow : Tendsto (fun m : ℕ => ((1 / 2 : ℝ) ^ m)) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (r - l) * (1 / 2 : ℝ) ^ m) atTop (𝓝 ((r - l) * 0)) :=
      hpow.const_mul (r - l)
    rw [mul_zero] at h1
    have heq : (fun n => (r - l) * (1 / 2 : ℝ) ^ (d n)) = ε := by
      funext n
      dsimp only [ε]
      rw [one_div, inv_pow, div_eq_mul_inv]
    rw [← heq]
    exact h1.comp hd
  refine spokes_of_eventually_grid_approx (grid := fun n => (dyadicGrid l r (d n) : Set ℝ))
    (ε := ε) hε_lim h_edges ?_
  intro t ht
  refine Eventually.of_forall fun n => ?_
  obtain ⟨s, hs, hdist⟩ := dyadicGrid_approx hlr (d n) t ⟨ht.1.le, ht.2.le⟩
  exact ⟨s, hs, hdist⟩

/-- 动态多圆重剖分网格序列：在第 `n` 步对给定初始网格 `T n` 执行有限列表 `L n` 的多圆重剖分。 -/
def retriangulateSeq (T : ℕ → Mesh) (L : ∀ n, List (SwitchFace (T n).sites)) (n : ℕ) : Mesh :=
  retriangulateList (T n) rfl (L n)

theorem retriangulateSeq_sites (T : ℕ → Mesh) (L : ∀ n, List (SwitchFace (T n).sites)) (n : ℕ) :
    (retriangulateSeq T L n).sites = (T n).sites :=
  retriangulateList_sites (T n) rfl (L n)

theorem retriangulateSeq_sample {T : ℕ → Mesh} {K : Set P}
    (L : ∀ n, List (SwitchFace (T n).sites)) (hsamp : Sample T K) :
    Sample (retriangulateSeq T L) K := by
  intro z hz
  obtain ⟨a, ha, hlim⟩ := hsamp z hz
  exact ⟨a, fun n => by rw [retriangulateSeq_sites]; exact ha n, hlim⟩

/-- 渐近多层多扇形主定理（一般指标集 `I`）：
    每步对有限个两两相容换向圆 `L n` 执行重剖分。
    若对固定圆索引 `idx : I`，当 `n` 足够大时该圆最终被纳入 `L n` 且其采样覆盖网距 `ε n idx → 0` 的内弧网格，
    则**每一个固定层 `idx : I` 最终同时拥有 `DT.Spokes`**（且站点集与 `Sample` 严格守恒）。 -/
theorem retriangulateSeq_spokes_of_eventually_active
    {I : Type*} {T : ℕ → Mesh} (L : ∀ n, List (SwitchFace (T n).sites))
    (hpw : ∀ n, (L n).Pairwise FaceCompat)
    (F : I → CircleChart) (l r apex : I → ℝ)
    (grid : ℕ → I → Set ℝ) (ε : ℕ → I → ℝ)
    (hε_lim : ∀ idx : I, Tendsto (fun n => ε n idx) atTop (𝓝 0))
    (h_grid : ∀ idx : I, ∀ t ∈ Ioo (l idx) (r idx),
      ∀ᶠ n in atTop, ∃ s ∈ grid n idx, |s - t| ≤ ε n idx)
    (h_active : ∀ idx : I, ∀ᶠ n in atTop,
      ∃ Φ ∈ L n,
        Φ.sample.apex = (F idx).atAngle (apex idx) ∧
        ∀ s ∈ grid n idx, s ∈ Ioo (l idx) (r idx) →
          ∃ k : Fin Φ.sample.m, k ≠ Φ.sample.apexIdx ∧ Φ.sample.pt k = (F idx).atAngle s) :
    ∀ idx : I, Spokes (retriangulateSeq T L) (F idx) (l idx) (r idx) (apex idx) := by
  intro idx
  refine spokes_of_eventually_grid_approx (grid := fun n => grid n idx) (ε := fun n => ε n idx)
    (hε_lim idx) ?_ (h_grid idx)
  filter_upwards [h_active idx] with n ⟨Φ, hΦ_mem, hapex, hcov⟩
  intro s hs hioo
  obtain ⟨k, hk_ne, hk_pt⟩ := hcov s hs hioo
  have hsp := retriangulateList_spoke (T n) rfl (L n) (hpw n) hΦ_mem hk_ne
  rwa [hapex, hk_pt] at hsp

/-- 层数 `depth : ℕ → ℕ` 随 `n` 趋于无穷时的固定层最终 `Spokes` 与 `Barrier` 定理：
    在第 `n` 步仅截断并重剖分前 `depth n` 层换向圆（`Tendsto depth atTop atTop`），
    每步各激活层两两满足 `FaceCompat`（例如两两几何互异），
    且每个固定层 `j : ℕ` 在被激活后的二进加密深度 `subdiv n j → ∞`（例如 `n - j` 或 `n`）。
    则对**每一个固定层 `j : ℕ`**：
    1. 最终 `j < depth n` 且获得该层全部二进辐条；
    2. 严格满足 `Spokes T* (F j) (l j) (r j) (apex j)`；
    3. 对弧上任意 `a ≠ c ∈ Icc (l j) (r j)` 满足 `Barrier T* ((F j).atAngle a) ((F j).atAngle c)`；
    4. 对任意严格穿透该层某内辐条的弦 `(p, q)`，满足 `Barrier T* p q`。 -/
theorem retriangulateGrowingLayers_spokes_and_barriers
    {T : ℕ → Mesh}
    (depth : ℕ → ℕ) (hdepth : Tendsto depth atTop atTop)
    (F : ℕ → CircleChart) (l r apex : ℕ → ℝ)
    (hlr : ∀ j, l j ≤ r j)
    (hrd : ∀ j, r j < apex j) (hdl : ∀ j, apex j < l j + 2 * Real.pi)
    (subdiv : ℕ → ℕ → ℕ) (hsubdiv : ∀ j, Tendsto (fun n => subdiv n j) atTop atTop)
    (faces : ∀ n, Fin (depth n) → SwitchFace (T n).sites)
    (hcompat : ∀ n, ∀ a b : Fin (depth n), a ≠ b → FaceCompat (faces n a) (faces n b))
    (hapex : ∀ n (a : Fin (depth n)), (faces n a).sample.apex = (F a.val).atAngle (apex a.val))
    (hcov : ∀ n (a : Fin (depth n)),
      ∀ s ∈ dyadicGrid (l a.val) (r a.val) (subdiv n a.val), s ∈ Ioo (l a.val) (r a.val) →
        ∃ k : Fin (faces n a).sample.m,
          k ≠ (faces n a).sample.apexIdx ∧ (faces n a).sample.pt k = (F a.val).atAngle s) :
    let T' : ℕ → Mesh := fun n => retriangulateFin (T n) rfl (faces n)
    (∀ n, (T' n).sites = (T n).sites) ∧
    (∀ j : ℕ, Spokes T' (F j) (l j) (r j) (apex j)) ∧
    (∀ j : ℕ, ∀ a c : ℝ, a ∈ Icc (l j) (r j) → c ∈ Icc (l j) (r j) → a ≠ c →
      Barrier T' ((F j).atAngle a) ((F j).atAngle c)) ∧
    (∀ j : ℕ, ∀ t ∈ Ioo (l j) (r j), ∀ p q : P,
      Crosses p q ((F j).atAngle (apex j)) ((F j).atAngle t) → Barrier T' p q) := by
  intro T'
  have hspokes : ∀ j : ℕ, Spokes T' (F j) (l j) (r j) (apex j) := by
    intro j
    refine spokes_of_eventually_dyadicGrid (hlr j) (hsubdiv j) ?_
    have hlt : ∀ᶠ n in atTop, j < depth n := hdepth.eventually (eventually_gt_atTop j)
    filter_upwards [hlt] with n hn
    intro s hs hioo
    let a : Fin (depth n) := ⟨j, hn⟩
    obtain ⟨k, hk_ne, hk_pt⟩ := hcov n a s hs hioo
    have hsp := retriangulateFin_spoke (T n) rfl (faces n) (hcompat n) a hk_ne
    simpa only [T', a, hapex n a, hk_pt] using hsp
  refine ⟨fun n => retriangulateFin_sites (T n) rfl (faces n), hspokes, ?_, ?_⟩
  · intro j a c ha hc hne
    exact fan_pair (hspokes j) (hrd j) (hdl j) ha hc hne
  · intro j t ht p q hcross
    let R : P → P → Prop := fun u v => u = (F j).atAngle (apex j) ∧ v = (F j).atAngle t
    have hblk : Blocked R p q := ⟨_, _, ⟨rfl, rfl⟩, hcross⟩
    refine block_barrier (F := R) ?_ hblk
    rintro a b ⟨rfl, rfl⟩
    exact hspokes j t ht

/-- 直接接入 `Arms.Center`：若多圆重剖分序列最终激活中央圆 `F_c`（弧 `[π/2 - 2X, π/2 + 2X]`，顶点 `3π/2`）
    且该圆二进加密深度 `d_c n → ∞`，则无需假设初始 `T` 已有中央辐条，直接构造 `Center (retriangulateSeq T L) K`。 -/
def retriangulateSeq_center {T : ℕ → Mesh} {K : Set P}
    (L : ∀ n, List (SwitchFace (T n).sites))
    (hpw : ∀ n, (L n).Pairwise FaceCompat)
    (top : Axial K 1) (base : Axial K (-1)) (guards : ∀ n, Axial K (Zheight n))
    (wings : ∀ p ∈ K, p 0 ≠ 0 → Wing p)
    (F_c : CircleChart) (X : ℝ) (hX_nonneg : 0 ≤ X) (hwidth : 2 * X < Real.pi)
    (arc : ∀ p ∈ K, p 0 ≠ 0 → ‖p‖ ^ 2 = 1 →
      ∃ t ∈ Set.Icc (Real.pi / 2 - 2 * X) (Real.pi / 2 + 2 * X), F_c.atAngle t = p)
    (d_c : ℕ → ℕ) (hd_c : Tendsto d_c atTop atTop)
    (h_center_active : ∀ᶠ n in atTop,
      ∃ Φ ∈ L n,
        Φ.sample.apex = F_c.atAngle (3 * Real.pi / 2) ∧
        ∀ s ∈ dyadicGrid (Real.pi / 2 - 2 * X) (Real.pi / 2 + 2 * X) (d_c n),
          s ∈ Ioo (Real.pi / 2 - 2 * X) (Real.pi / 2 + 2 * X) →
          ∃ k : Fin Φ.sample.m, k ≠ Φ.sample.apexIdx ∧ Φ.sample.pt k = F_c.atAngle s) :
    Center (retriangulateSeq T L) K where
  top := top
  base := base
  guards := guards
  wings := wings
  F := F_c
  X := X
  width := hwidth
  arc := arc
  spokes := by
    refine spokes_of_eventually_dyadicGrid (d := d_c) (by linarith) hd_c ?_
    filter_upwards [h_center_active] with n ⟨Φ, hΦ_mem, hapex, hcov⟩
    intro s hs hioo
    obtain ⟨k, hk_ne, hk_pt⟩ := hcov s hs hioo
    have hsp := retriangulateList_spoke (T n) rfl (L n) (hpw n) hΦ_mem hk_ne
    rwa [hapex, hk_pt] at hsp

/-! ## 第四部分：自相似换向圆族（`Similar` 迭代 + 纵轴镜像 + 中央圆）的自动几何互异定理 -/

namespace Similar

/-- 恒等相似变换。 -/
def fanId : Similar where
  c := 0
  k := 1
  a := 1
  b := 1
  pos := one_pos
  ax := by norm_num
  byy := by norm_num

theorem fanId_f (x : P) : Similar.fanId.f x = x := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [Similar.f, Similar.fanId, flip]

/-- 两个 `Similar` 变换的复合。 -/
def fanComp (g₁ g₂ : Similar) : Similar where
  c := g₁.c + g₁.k • flip g₁.a g₁.b g₂.c
  k := g₁.k * g₂.k
  a := g₁.a * g₂.a
  b := g₁.b * g₂.b
  pos := mul_pos g₁.pos g₂.pos
  ax := by rw [mul_pow, g₁.ax, g₂.ax, one_mul]
  byy := by rw [mul_pow, g₁.byy, g₂.byy, one_mul]

theorem fanComp_f (g₁ g₂ : Similar) (x : P) : (g₁.fanComp g₂).f x = g₁.f (g₂.f x) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [Similar.fanComp, Similar.f, flip] <;> ring

/-- `Similar` 变换的 `n` 次迭代。 -/
def pow (g : Similar) : ℕ → Similar
  | 0 => Similar.fanId
  | n + 1 => g.fanComp (g.pow n)

theorem pow_k (g : Similar) (n : ℕ) : (g.pow n).k = g.k ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change g.k * (g.pow n).k = g.k ^ (n + 1)
    rw [ih, pow_succ']

theorem pow_f_succ (g : Similar) (n : ℕ) (x : P) :
    (g.pow (n + 1)).f x = g.f ((g.pow n).f x) :=
  fanComp_f g (g.pow n) x

/-- 配合 `flip a b` 的圆周角变换，使 `g.f (F.atAngle (angleShift g.a g.b t))` 成为标准 `CircleChart`。 -/
def angleShift (a b t : ℝ) : ℝ :=
  if a = 1 then (if b = 1 then t else -t)
  else (if b = 1 then Real.pi - t else t + Real.pi)

private lemma mul_cos_angleShift {a b : ℝ} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (t : ℝ) :
    a * Real.cos (angleShift a b t) = Real.cos t := by
  have hneg1 : (-1 : ℝ) ≠ 1 := by norm_num
  rcases sq_eq_one_iff.mp ha with rfl | rfl <;> rcases sq_eq_one_iff.mp hb with rfl | rfl
  · simp [angleShift]
  · simp [angleShift, hneg1, Real.cos_neg]
  · simp [angleShift, hneg1, Real.cos_pi_sub]
  · simp [angleShift, hneg1, Real.cos_add_pi]

private lemma mul_sin_angleShift {a b : ℝ} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (t : ℝ) :
    b * Real.sin (angleShift a b t) = Real.sin t := by
  have hneg1 : (-1 : ℝ) ≠ 1 := by norm_num
  rcases sq_eq_one_iff.mp ha with rfl | rfl <;> rcases sq_eq_one_iff.mp hb with rfl | rfl
  · simp [angleShift]
  · simp [angleShift, hneg1, Real.sin_neg]
  · simp [angleShift, hneg1, Real.sin_pi_sub]
  · simp [angleShift, hneg1, Real.sin_add_pi]

/-- 将圆 `F : CircleChart` 通过 `g : Similar` 精确映为新圆 `g.mapCircle F`。 -/
def mapCircle (g : Similar) (F : CircleChart) : CircleChart where
  atAngle := fun t => g.f (F.atAngle (angleShift g.a g.b t))
  center := g.f F.center
  r := g.k * F.r
  pos := mul_pos g.pos F.pos
  x := fun t => by
    simp only [Similar.f, flip, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ↓reduceIte, F.x]
    have hcos := mul_cos_angleShift g.ax g.byy t
    calc
      g.c 0 + g.k * (g.a * (F.center 0 + F.r * Real.cos (angleShift g.a g.b t)))
          = g.c 0 + g.k * (g.a * F.center 0) + g.k * F.r * (g.a * Real.cos (angleShift g.a g.b t)) := by ring
      _ = g.c 0 + g.k * (g.a * F.center 0) + g.k * F.r * Real.cos t := by rw [hcos]
  y := fun t => by
    simp only [Similar.f, flip, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_ne_zero, ↓reduceIte, F.y]
    have hsin := mul_sin_angleShift g.ax g.byy t
    calc
      g.c 1 + g.k * (g.b * (F.center 1 + F.r * Real.sin (angleShift g.a g.b t)))
          = g.c 1 + g.k * (g.b * F.center 1) + g.k * F.r * (g.b * Real.sin (angleShift g.a g.b t)) := by ring
      _ = g.c 1 + g.k * (g.b * F.center 1) + g.k * F.r * Real.sin t := by rw [hsin]

/-- 纵轴水平镜像 `x ↦ (-x₀, x₁)`（连接右臂与左臂）。 -/
def mirrorX : Similar where
  c := 0
  k := 1
  a := -1
  b := 1
  pos := one_pos
  ax := by norm_num
  byy := by norm_num

theorem mirrorX_center_x (F : CircleChart) :
    (mirrorX.mapCircle F).center 0 = -F.center 0 := by
  simp [mirrorX, mapCircle, Similar.f, flip]

end Similar

/-- 自相似单臂换向圆族自动满足两两几何互异：
    只要收缩比 `g.k < 1`（原构型 `0.036 < k < 0.038`），任意两不同层 `i ≠ j` 的圆半径严格不等。 -/
theorem similarFamily_distinct (g : Similar) (hk : g.k < 1) (F₀ : CircleChart)
    {i j : ℕ} (hij : i ≠ j) :
    DistinctCircles ((g.pow i).mapCircle F₀) ((g.pow j).mapCircle F₀) := by
  right
  change (g.pow i).k * F₀.r ≠ (g.pow j).k * F₀.r
  rw [g.pow_k i, g.pow_k j]
  intro heq
  have hpow_eq : g.k ^ i = g.k ^ j := mul_right_cancel₀ F₀.pos.ne' heq
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hlt_pow : g.k ^ j < g.k ^ i := pow_lt_pow_right_of_lt_one₀ g.pos hk hlt
    linarith
  · have hlt_pow : g.k ^ i < g.k ^ j := pow_lt_pow_right_of_lt_one₀ g.pos hk hgt
    linarith

/-- 双臂 + 中央圆实构型族的索引类型：中央圆、右臂第 `j` 层、左臂第 `j` 层。 -/
inductive RealConfigIdx where
  | center : RealConfigIdx
  | right (j : ℕ) : RealConfigIdx
  | left (j : ℕ) : RealConfigIdx
  deriving DecidableEq

/-- 实构型换向圆映射：中央圆 `F_c`、右臂收缩相似族 `g^j(F₀)`、左臂纵轴镜像族 `mirrorX(g^j(F₀))`。 -/
def realConfigCircle (F_c F₀ : CircleChart) (g : Similar) : RealConfigIdx → CircleChart
  | .center => F_c
  | .right j => (g.pow j).mapCircle F₀
  | .left j => Similar.mirrorX.mapCircle ((g.pow j).mapCircle F₀)

/-- 实构型全族自动几何互异定理：
    只要满足 3 条极简几何条件：
    1. 收缩比 `g.k < 1`；
    2. 中央圆圆心在纵轴上 `F_c.center 0 = 0`；
    3. 右臂各层换向圆圆心横坐标严格为正 `∀ j, 0 < ((g.pow j).mapCircle F₀).center 0`，
    则中央圆 + 右臂无穷层 + 左臂无穷层中的任意两个不同索引均满足 `DistinctCircles`，
    进而任意有限截断子列表自动满足 `Pairwise FaceCompat`！ -/
theorem realConfigCircle_distinct (F_c F₀ : CircleChart) (g : Similar)
    (hk : g.k < 1)
    (hc0 : F_c.center 0 = 0)
    (hright_pos : ∀ j : ℕ, 0 < ((g.pow j).mapCircle F₀).center 0)
    {u v : RealConfigIdx} (huv : u ≠ v) :
    DistinctCircles (realConfigCircle F_c F₀ g u) (realConfigCircle F_c F₀ g v) := by
  cases u with
  | center =>
    cases v with
    | center => exact (huv rfl).elim
    | right j =>
      left; intro h
      have h0 := congrArg (fun p : P => p 0) h
      dsimp [realConfigCircle] at h0
      linarith [hright_pos j]
    | left j =>
      left; intro h
      have h0 := congrArg (fun p : P => p 0) h
      dsimp [realConfigCircle] at h0
      rw [Similar.mirrorX_center_x] at h0
      linarith [hright_pos j]
  | right i =>
    cases v with
    | center =>
      left; intro h
      have h0 := congrArg (fun p : P => p 0) h
      dsimp [realConfigCircle] at h0
      linarith [hright_pos i]
    | right j =>
      have hij : i ≠ j := fun e => huv (by rw [e])
      exact similarFamily_distinct g hk F₀ hij
    | left j =>
      left; intro h
      have h0 := congrArg (fun p : P => p 0) h
      dsimp [realConfigCircle] at h0
      rw [Similar.mirrorX_center_x] at h0
      linarith [hright_pos i, hright_pos j]
  | left i =>
    cases v with
    | center =>
      left; intro h
      have h0 := congrArg (fun p : P => p 0) h
      dsimp [realConfigCircle] at h0
      rw [Similar.mirrorX_center_x] at h0
      linarith [hright_pos i]
    | right j =>
      left; intro h
      have h0 := congrArg (fun p : P => p 0) h
      dsimp [realConfigCircle] at h0
      rw [Similar.mirrorX_center_x] at h0
      linarith [hright_pos i, hright_pos j]
    | left j =>
      have hij : i ≠ j := fun e => huv (by rw [e])
      right
      change (1 : ℝ) * ((g.pow i).k * F₀.r) ≠ (1 : ℝ) * ((g.pow j).k * F₀.r)
      rw [one_mul, one_mul, g.pow_k i, g.pow_k j]
      intro heq
      have hpow_eq : g.k ^ i = g.k ^ j := mul_right_cancel₀ F₀.pos.ne' heq
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · linarith [pow_lt_pow_right_of_lt_one₀ g.pos hk hlt]
      · linarith [pow_lt_pow_right_of_lt_one₀ g.pos hk hgt]

/-! ## 第五部分：共享 2 顶点显式正例与四类必要性形式化反例 -/

/-- 标准圆 `CircleChart` 辅助构造器：给定圆心 `c` 与半径 `r > 0`。 -/
def mkCircleChart (c : P) (r : ℝ) (hr : 0 < r) : CircleChart where
  atAngle := fun t => pt2 (c 0 + r * Real.cos t) (c 1 + r * Real.sin t)
  center := c
  r := r
  pos := hr
  x := fun t => by simp [pt2]
  y := fun t => by simp [pt2]

/-- 显式相交双圆正例的两个几何互异圆：
    `F₁` 以 `(0, 0)` 为圆心、半径 `1`；`F₂` 以 `(1, 0)` 为圆心、半径 `1`。
    它们相交于两点 `u = (1/2, √3/2)` 与 `v = (1/2, -√3/2)`。 -/
def unitCircle0 : CircleChart := mkCircleChart (pt2 0 0) 1 one_pos
def unitCircle1 : CircleChart := mkCircleChart (pt2 1 0) 1 one_pos

theorem unitCircle0_ne_unitCircle1 : DistinctCircles unitCircle0 unitCircle1 := by
  left
  intro h
  have h0 := congrArg (fun p : P => p 0) h
  simp [unitCircle0, unitCircle1, mkCircleChart, pt2] at h0

/-- 圆 `F₁` 上的 4 点采样：`π/3`（共享顶 `u`，设为 `apex`）、`π`、`5π/4`、`5π/3`（共享底 `v`）。 -/
def sharedSample1 : CircleSample unitCircle0 where
  m := 4
  hm := by omega
  ang := ![Real.pi / 3, Real.pi, 5 * Real.pi / 4, 5 * Real.pi / 3]
  strictMono := by
    intro i j hij
    have hpi := Real.pi_pos
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  span_lt := by
    have hpi := Real.pi_pos
    simp; linarith
  apexIdx := ⟨0, by omega⟩

/-- 圆 `F₂` 上的 4 点采样：`-2π/3`（共享底 `v`）、`0`、`π/4`、`2π/3`（共享顶 `u`，同设为 `apex`）。 -/
def sharedSample2 : CircleSample unitCircle1 where
  m := 4
  hm := by omega
  ang := ![-2 * Real.pi / 3, 0, Real.pi / 4, 2 * Real.pi / 3]
  strictMono := by
    intro i j hij
    have hpi := Real.pi_pos
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  span_lt := by
    have hpi := Real.pi_pos
    simp; linarith
  apexIdx := ⟨3, by omega⟩

/-- 两个相交圆的 6 点并集。 -/
def sharedTwoCircleSites : Finset P := sharedSample1.sites ∪ sharedSample2.sites

private abbrev s1Idx (k : Fin 4) : Fin sharedSample1.m := k
private abbrev s2Idx (k : Fin 4) : Fin sharedSample2.m := k

private lemma shared_u_eq :
    sharedSample1.pt (s1Idx 0) = sharedSample2.pt (s2Idx 3) := by
  apply PiLp.ext
  intro i
  have h2pi3_cos : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have h2pi3_sin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  fin_cases i
  · change (0 : ℝ) + 1 * Real.cos (Real.pi / 3) = 1 + 1 * Real.cos (2 * Real.pi / 3)
    rw [Real.cos_pi_div_three, h2pi3_cos]; ring
  · change (0 : ℝ) + 1 * Real.sin (Real.pi / 3) = 0 + 1 * Real.sin (2 * Real.pi / 3)
    rw [Real.sin_pi_div_three, h2pi3_sin]

private lemma shared_v_eq :
    sharedSample1.pt (s1Idx 3) = sharedSample2.pt (s2Idx 0) := by
  apply PiLp.ext
  intro i
  have h5pi3_cos : Real.cos (5 * Real.pi / 3) = 1 / 2 := by
    rw [show 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring,
      Real.cos_two_pi_sub, Real.cos_pi_div_three]
  have h5pi3_sin : Real.sin (5 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    rw [show 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring,
      Real.sin_two_pi_sub, Real.sin_pi_div_three]
  have hm2pi3_cos : Real.cos (-2 * Real.pi / 3) = -(1 / 2) := by
    rw [show -2 * Real.pi / 3 = -(Real.pi - Real.pi / 3) by ring,
      Real.cos_neg, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hm2pi3_sin : Real.sin (-2 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    rw [show -2 * Real.pi / 3 = -(Real.pi - Real.pi / 3) by ring,
      Real.sin_neg, Real.sin_pi_sub, Real.sin_pi_div_three]
  fin_cases i
  · change (0 : ℝ) + 1 * Real.cos (5 * Real.pi / 3) = 1 + 1 * Real.cos (-2 * Real.pi / 3)
    rw [h5pi3_cos, hm2pi3_cos]; ring
  · change (0 : ℝ) + 1 * Real.sin (5 * Real.pi / 3) = 0 + 1 * Real.sin (-2 * Real.pi / 3)
    rw [h5pi3_sin, hm2pi3_sin]

private lemma dist_unitCircle0_shared2 (k : Fin 4) :
    (k = 0 ∨ k = 3 → dist unitCircle0.center (sharedSample2.pt (s2Idx k)) = 1) ∧
    (k ≠ 0 → k ≠ 3 → 1 < dist unitCircle0.center (sharedSample2.pt (s2Idx k))) := by
  have hsq : ∀ t : ℝ, dist unitCircle0.center (unitCircle1.atAngle t) ^ 2 = 2 + 2 * Real.cos t := by
    intro t
    rw [dist_eq_norm, norm2]
    simp only [PiLp.sub_apply, unitCircle0, unitCircle1, mkCircleChart, pt2, ↓reduceIte, one_ne_zero]
    have hcs := Real.cos_sq_add_sin_sq t
    nlinarith
  fin_cases k <;> dsimp only
  · constructor
    · intro _
      change dist unitCircle0.center (sharedSample2.pt (s2Idx 0)) = 1
      rw [← shared_v_eq]; exact sharedSample1.dist_center_pt (s1Idx 3)
    · intro h _; exact (h rfl).elim
  · constructor
    · intro h; rcases h with h | h <;> simp at h
    · intro _ _
      change 1 < dist unitCircle0.center (sharedSample2.pt (s2Idx 1))
      have h := hsq 0
      rw [Real.cos_zero] at h
      have hlt : (1 : ℝ) ^ 2 < dist unitCircle0.center (sharedSample2.pt (s2Idx 1)) ^ 2 := by
        change 1 ^ 2 < dist unitCircle0.center (unitCircle1.atAngle 0) ^ 2
        linarith
      nlinarith [dist_nonneg (x := unitCircle0.center) (y := sharedSample2.pt (s2Idx 1))]
  · constructor
    · intro h; rcases h with h | h <;> simp at h
    · intro _ _
      change 1 < dist unitCircle0.center (sharedSample2.pt (s2Idx 2))
      have h := hsq (Real.pi / 4)
      have hcos_pos : 0 < Real.cos (Real.pi / 4) := by
        rw [Real.cos_pi_div_four]; positivity
      have hlt : (1 : ℝ) ^ 2 < dist unitCircle0.center (sharedSample2.pt (s2Idx 2)) ^ 2 := by
        change 1 ^ 2 < dist unitCircle0.center (unitCircle1.atAngle (Real.pi / 4)) ^ 2
        linarith
      nlinarith [dist_nonneg (x := unitCircle0.center) (y := sharedSample2.pt (s2Idx 2))]
  · constructor
    · intro _
      change dist unitCircle0.center (sharedSample2.pt (s2Idx 3)) = 1
      rw [← shared_u_eq]; exact sharedSample1.dist_center_pt (s1Idx 0)
    · intro _ h; exact (h rfl).elim

private lemma dist_unitCircle1_shared1 (k : Fin 4) :
    (k = 0 ∨ k = 3 → dist unitCircle1.center (sharedSample1.pt (s1Idx k)) = 1) ∧
    (k ≠ 0 → k ≠ 3 → 1 < dist unitCircle1.center (sharedSample1.pt (s1Idx k))) := by
  have hsq : ∀ t : ℝ, dist unitCircle1.center (unitCircle0.atAngle t) ^ 2 = 2 - 2 * Real.cos t := by
    intro t
    rw [dist_eq_norm, norm2]
    simp only [PiLp.sub_apply, unitCircle0, unitCircle1, mkCircleChart, pt2, ↓reduceIte, one_ne_zero]
    have hcs := Real.cos_sq_add_sin_sq t
    nlinarith
  fin_cases k <;> dsimp only
  · constructor
    · intro _
      change dist unitCircle1.center (sharedSample1.pt (s1Idx 0)) = 1
      rw [shared_u_eq]; exact sharedSample2.dist_center_pt (s2Idx 3)
    · intro h _; exact (h rfl).elim
  · constructor
    · intro h; rcases h with h | h <;> simp at h
    · intro _ _
      change 1 < dist unitCircle1.center (sharedSample1.pt (s1Idx 1))
      have h := hsq Real.pi
      rw [Real.cos_pi] at h
      have hlt : (1 : ℝ) ^ 2 < dist unitCircle1.center (sharedSample1.pt (s1Idx 1)) ^ 2 := by
        change 1 ^ 2 < dist unitCircle1.center (unitCircle0.atAngle Real.pi) ^ 2
        linarith
      nlinarith [dist_nonneg (x := unitCircle1.center) (y := sharedSample1.pt (s1Idx 1))]
  · constructor
    · intro h; rcases h with h | h <;> simp at h
    · intro _ _
      change 1 < dist unitCircle1.center (sharedSample1.pt (s1Idx 2))
      have h := hsq (5 * Real.pi / 4)
      have hcos_neg : Real.cos (5 * Real.pi / 4) < 0 := by
        rw [show 5 * Real.pi / 4 = Real.pi / 4 + Real.pi by ring,
          Real.cos_add_pi, Real.cos_pi_div_four]
        have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        linarith
      have hlt : (1 : ℝ) ^ 2 < dist unitCircle1.center (sharedSample1.pt (s1Idx 2)) ^ 2 := by
        change 1 ^ 2 < dist unitCircle1.center (unitCircle0.atAngle (5 * Real.pi / 4)) ^ 2
        linarith
      nlinarith [dist_nonneg (x := unitCircle1.center) (y := sharedSample1.pt (s1Idx 2))]
  · constructor
    · intro _
      change dist unitCircle1.center (sharedSample1.pt (s1Idx 3)) = 1
      rw [shared_v_eq]; exact sharedSample2.dist_center_pt (s2Idx 0)
    · intro _ h; exact (h rfl).elim

/-- 显式相交双圆的第一个 `SwitchFace`。 -/
def sharedFace1 : SwitchFace sharedTwoCircleSites where
  chart := unitCircle0
  sample := sharedSample1
  empty := by
    intro z hz
    rcases Finset.mem_union.mp hz with h1 | h2
    · exact sharedSample1.empty_sites z h1
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h2
      let k' : Fin 4 := k
      by_cases h0 : k' = 0
      · exact ((dist_unitCircle0_shared2 k').1 (Or.inl h0)).ge
      · by_cases h3 : k' = 3
        · exact ((dist_unitCircle0_shared2 k').1 (Or.inr h3)).ge
        · exact ((dist_unitCircle0_shared2 k').2 h0 h3).le
  sub := fun i => Finset.mem_union_left _ (sharedSample1.pt_mem_sites i)
  on_circle := by
    intro z hz hdist
    rcases Finset.mem_union.mp hz with h1 | h2
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
      exact ⟨i, rfl⟩
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h2
      let k' : Fin 4 := k
      by_cases h0 : k' = 0
      · have hk : k = s2Idx 0 := h0
        rw [hk]; exact ⟨s1Idx 3, shared_v_eq.symm⟩
      · by_cases h3 : k' = 3
        · have hk : k = s2Idx 3 := h3
          rw [hk]; exact ⟨s1Idx 0, shared_u_eq.symm⟩
        · exact absurd hdist ((dist_unitCircle0_shared2 k').2 h0 h3).ne'

/-- 显式相交双圆的第二个 `SwitchFace`。 -/
def sharedFace2 : SwitchFace sharedTwoCircleSites where
  chart := unitCircle1
  sample := sharedSample2
  empty := by
    intro z hz
    rcases Finset.mem_union.mp hz with h1 | h2
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h1
      let k' : Fin 4 := k
      by_cases h0 : k' = 0
      · exact ((dist_unitCircle1_shared1 k').1 (Or.inl h0)).ge
      · by_cases h3 : k' = 3
        · exact ((dist_unitCircle1_shared1 k').1 (Or.inr h3)).ge
        · exact ((dist_unitCircle1_shared1 k').2 h0 h3).le
    · exact sharedSample2.empty_sites z h2
  sub := fun i => Finset.mem_union_right _ (sharedSample2.pt_mem_sites i)
  on_circle := by
    intro z hz hdist
    rcases Finset.mem_union.mp hz with h1 | h2
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h1
      let k' : Fin 4 := k
      by_cases h0 : k' = 0
      · have hk : k = s1Idx 0 := h0
        rw [hk]; exact ⟨s2Idx 3, shared_u_eq⟩
      · by_cases h3 : k' = 3
        · have hk : k = s1Idx 3 := h3
          rw [hk]; exact ⟨s2Idx 0, shared_v_eq⟩
        · exact absurd hdist ((dist_unitCircle1_shared1 k').2 h0 h3).ne'
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h2
      exact ⟨i, rfl⟩

/-- 显式正例定理：两个相交空圆 `sharedFace1, sharedFace2` 共享 2 个不同顶点 `u ≠ v` 且共享同一扇形顶点 `u`，
    对任意以 `sharedTwoCircleSites` 为站点集的合法全局 `T : Mesh`，顺序重剖分 `[sharedFace1, sharedFace2]`
    保持点集不变、同时保留两圆全部辐条与公共边界弦 `(u, v)`，且与重剖分顺序完全无关。 -/
theorem shared_two_circles_positive_example (T : Mesh) (hT : T.sites = sharedTwoCircleSites) :
    let T' := retriangulateList T hT [sharedFace1, sharedFace2]
    (sharedSample1.apex = sharedSample2.apex) ∧
    (sharedSample1.pt (s1Idx 3) = sharedSample2.pt (s2Idx 0)) ∧
    (sharedSample1.apex ≠ sharedSample1.pt (s1Idx 3)) ∧
    T'.sites = T.sites ∧
    (∀ i : Fin 4, s1Idx i ≠ sharedSample1.apexIdx → T'.edge sharedSample1.apex (sharedSample1.pt (s1Idx i))) ∧
    (∀ j : Fin 4, s2Idx j ≠ sharedSample2.apexIdx → T'.edge sharedSample1.apex (sharedSample2.pt (s2Idx j))) ∧
    (∀ x y, T'.edge x y ↔ (retriangulateList T hT [sharedFace2, sharedFace1]).edge x y) := by
  have hmain := retriangulateTwo_shared_apex_spokes T hT sharedFace1 sharedFace2
    unitCircle0_ne_unitCircle1 shared_u_eq
  refine ⟨shared_u_eq, shared_v_eq, ?_, hmain.1, fun i hi => hmain.2.1 (s1Idx i) hi,
    fun j hj => hmain.2.2.1 (s2Idx j) hj, hmain.2.2.2⟩
  intro heq
  have hidx := sharedSample1.pt_injective heq
  have hval := congrArg Fin.val hidx
  simp [sharedSample1, s1Idx] at hval

/-! ### 四类必要性形式化反例 -/

/-- 反例 1（缺少 `FaceCompat` / 重合圆不同 `apex` 冲突）：
    对同一圆周 `F` 上的 4 点采样，若两圆几何重合但选不同扇形顶点 `apex₁ = 3π/2` 与 `apex₂ = 0`，
    则先重剖分 `Φ₁` 再重剖分 `Φ₂` 会严格破坏 `Φ₁` 的辐条 `(3π/2, π/2)`，且两序不等价。 -/
theorem counterexample_same_circle_different_apex (F : CircleChart) :
    let T₀ : Mesh := (quadCircleSample F ⟨3, by omega⟩).toMesh
    let Φ₁ : SwitchFace T₀.sites :=
      ⟨F, quadCircleSample F ⟨3, by omega⟩, (quadCircleSample F ⟨3, by omega⟩).empty_sites,
        fun i => (quadCircleSample F ⟨3, by omega⟩).pt_mem_sites i,
        fun z hz _ => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
          exact ⟨i, rfl⟩⟩
    let Φ₂ : SwitchFace T₀.sites :=
      ⟨F, quadCircleSample F ⟨0, by omega⟩, (quadCircleSample F ⟨3, by omega⟩).empty_sites,
        fun i => (quadCircleSample F ⟨0, by omega⟩).pt_mem_sites i,
        fun z hz _ => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
          exact ⟨i, rfl⟩⟩
    ¬ FaceCompat Φ₁ Φ₂ ∧
    (retriangulateList T₀ rfl [Φ₁]).edge (F.atAngle (3 * Real.pi / 2)) (F.atAngle (Real.pi / 2)) ∧
    ¬ (retriangulateList T₀ rfl [Φ₁, Φ₂]).edge (F.atAngle (3 * Real.pi / 2)) (F.atAngle (Real.pi / 2)) := by
  intro T₀ Φ₁ Φ₂
  have h1 : (quadCircleSample F ⟨3, by omega⟩).FanEdge (F.atAngle (3 * Real.pi / 2)) (F.atAngle (Real.pi / 2)) :=
    ⟨(3 : Fin 4), (1 : Fin 4), Or.inl ⟨by simp [quadCircleSample], Or.inl rfl⟩, rfl, rfl⟩
  have h2 : ¬ (quadCircleSample F ⟨0, by omega⟩).FanEdge (F.atAngle (3 * Real.pi / 2)) (F.atAngle (Real.pi / 2)) := by
    rintro ⟨i, j, hij, hx, hy⟩
    have hi : i = (3 : Fin 4) :=
      (quadCircleSample F ⟨0, by omega⟩).pt_injective
        (by simpa [CircleSample.pt, quadCircleSample] using hx.symm)
    have hj : j = (1 : Fin 4) :=
      (quadCircleSample F ⟨0, by omega⟩).pt_injective
        (by simpa [CircleSample.pt, quadCircleSample] using hy.symm)
    subst hi; subst hj
    rcases hij with ⟨_, h1' | h2'⟩ | (h1' | h2')
    · simp [quadCircleSample] at h1'
    · simp [quadCircleSample] at h2'
    · have h := congrArg Fin.val h1'; simp [CircleSample.next, quadCircleSample] at h
    · have h := congrArg Fin.val h2'; simp [CircleSample.next, quadCircleSample] at h
  have hon3 : Φ₁.on (F.atAngle (3 * Real.pi / 2)) := F.dist_center_atAngle _
  have hon1 : Φ₁.on (F.atAngle (Real.pi / 2)) := F.dist_center_atAngle _
  refine ⟨?_, ?_, ?_⟩
  · intro hc
    exact h2 ((hc _ _ hon3 hon1 hon3 hon1).mp h1)
  · simp only [retriangulateList]
    rw [retriangulateOne_face_iff T₀ rfl Φ₁ hon3 hon1]
    exact h1
  · simp only [retriangulateList]
    rw [retriangulateOne_face_iff (retriangulateOne T₀ rfl Φ₁)
      (retriangulateOne_sites_eq T₀ rfl Φ₁) Φ₂ hon3 hon1]
    exact h2

/-- 反例 2（缺少全局空圆条件 `empty` 时，共享 2 顶点不再必为边界弦）：
    在圆 `unitCircle0`（圆心 `(0,0)`, 半径 `1`）上取 4 点 `0, π/3, π, 5π/3`，
    则交点 `u = π/3` 与 `v = 5π/3` 同样位于圆 `unitCircle1`（圆心 `(1,0)`, 半径 `1`）上，
    但由于 `unitCircle0.atAngle 0 = (1, 0)`（即 `unitCircle1.center`！）严格落于 `unitCircle1` 开圆盘内部，
    弦 `(u, v)` 在 `unitCircle0` 上不再是 `RimEdge`（而是内部对角线），且 `unitCircle1` 违反全局空圆性。 -/
def nonEmptySharedSample : CircleSample unitCircle0 where
  m := 4
  hm := by omega
  ang := ![0, Real.pi / 3, Real.pi, 5 * Real.pi / 3]
  strictMono := by
    intro i j hij
    have hpi := Real.pi_pos
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  span_lt := by
    have hpi := Real.pi_pos
    simp; linarith
  apexIdx := ⟨1, by omega⟩

private abbrev neIdx (k : Fin 4) : Fin nonEmptySharedSample.m := k

theorem counterexample_nonempty_breaks_shared_rim :
    DistinctCircles unitCircle0 unitCircle1 ∧
    dist unitCircle1.center (nonEmptySharedSample.pt (neIdx 1)) = unitCircle1.r ∧
    dist unitCircle1.center (nonEmptySharedSample.pt (neIdx 3)) = unitCircle1.r ∧
    dist unitCircle1.center (nonEmptySharedSample.pt (neIdx 0)) < unitCircle1.r ∧
    ¬ nonEmptySharedSample.IsRimIdx (neIdx 1) (neIdx 3) := by
  refine ⟨unitCircle0_ne_unitCircle1, ?_, ?_, ?_, ?_⟩
  · have h : nonEmptySharedSample.pt (neIdx 1) = sharedSample1.pt (s1Idx 0) := rfl
    rw [h]
    exact (dist_unitCircle1_shared1 0).1 (Or.inl rfl)
  · have h : nonEmptySharedSample.pt (neIdx 3) = sharedSample1.pt (s1Idx 3) := rfl
    rw [h]
    exact (dist_unitCircle1_shared1 3).1 (Or.inr rfl)
  · have h0 : nonEmptySharedSample.pt (neIdx 0) = unitCircle1.center := by
      apply PiLp.ext
      intro i
      fin_cases i
      · change (0 : ℝ) + 1 * Real.cos 0 = 1
        rw [Real.cos_zero]; ring
      · change (0 : ℝ) + 1 * Real.sin 0 = 0
        rw [Real.sin_zero]; ring
    rw [h0, dist_self]
    exact unitCircle1.pos
  · rintro (h | h)
    · have hv := congrArg Fin.val h; simp [CircleSample.next, nonEmptySharedSample, neIdx] at hv
    · have hv := congrArg Fin.val h; simp [CircleSample.next, nonEmptySharedSample, neIdx] at hv

/-- 反例 3（缺少圆周站点完备枚举 `hon` 时，`FanEdge` 破坏全局 `Mesh.maximal`）：
    若圆周上实际存在 4 个站点 `{0, π/2, π, 3π/2}`，但采样 `C_sub` 遗漏了 `π/2`（仅含 3 点），
    则以 `C_sub.FanEdge` 为边集的图在 4 点集上**不能**满足 `Mesh.maximal`（`π/2` 成为孤立点，存在可加入的合法弦）。 -/
def triCircleSample (F : CircleChart) : CircleSample F where
  m := 3
  hm := by omega
  ang := ![0, Real.pi, 3 * Real.pi / 2]
  strictMono := by
    intro i j hij
    have hpi := Real.pi_pos
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  span_lt := by
    have hpi := Real.pi_pos
    simp; linarith
  apexIdx := ⟨2, by omega⟩

theorem counterexample_incomplete_hon_not_maximal (F : CircleChart) :
    let V : Finset P := (quadCircleSample F ⟨3, by omega⟩).sites
    let Csub := triCircleSample F
    (∀ i : Fin 3, Csub.pt i ∈ V) ∧
    (¬ ∃ i : Fin 3, Csub.pt i = F.atAngle (Real.pi / 2)) ∧
    ¬ ∃ T : Mesh, T.sites = V ∧ ∀ x y, T.edge x y ↔ Csub.FanEdge x y := by
  intro V Csub
  have hpi := Real.pi_pos
  have hmem_q : ∀ k : Fin 4, (quadCircleSample F ⟨3, by omega⟩).pt k ∈ V :=
    fun k => (quadCircleSample F ⟨3, by omega⟩).pt_mem_sites k
  have hsub : ∀ i : Fin 3, Csub.pt i ∈ V := by
    intro i
    fin_cases i
    · exact hmem_q 0
    · exact hmem_q 2
    · exact hmem_q 3
  have hmiss : ¬ ∃ i : Fin 3, Csub.pt i = F.atAngle (Real.pi / 2) := by
    rintro ⟨i, hi⟩
    fin_cases i
    · exact F.atAngle_ne_of_lt (by linarith : (0 : ℝ) < Real.pi / 2) (by linarith) hi
    · exact F.atAngle_ne_of_lt (by linarith : Real.pi / 2 < Real.pi) (by linarith) hi.symm
    · exact F.atAngle_ne_of_lt (by linarith : Real.pi / 2 < 3 * Real.pi / 2) (by linarith) hi.symm
  refine ⟨hsub, hmiss, ?_⟩
  rintro ⟨T, hVs, hE⟩
  have hxV : F.atAngle 0 ∈ T.sites := hVs.symm ▸ hmem_q 0
  have hyV : F.atAngle (Real.pi / 2) ∈ T.sites := hVs.symm ▸ hmem_q 1
  have hne : F.atAngle 0 ≠ F.atAngle (Real.pi / 2) :=
    F.atAngle_ne_of_lt (by linarith) (by linarith)
  have hclear : Clear T.sites (F.atAngle 0) (F.atAngle (Real.pi / 2)) :=
    F.clear_of_empty (hVs.symm ▸ (quadCircleSample F ⟨3, by omega⟩).empty_sites)
      (F.dist_center_atAngle 0) (F.dist_center_atAngle (Real.pi / 2)) hne
  have hcompat : Compatible T.edge (F.atAngle 0) (F.atAngle (Real.pi / 2)) := by
    intro a b hab z h1 h2
    obtain ⟨u, v, huv, rfl, rfl⟩ := (hE a b).mp hab
    have hpos_of_ne : ∀ k : Fin 3, Csub.pt k ≠ F.atAngle 0 →
        0 < turn (F.atAngle 0) (F.atAngle (Real.pi / 2)) (Csub.pt k) := by
      intro k hk
      fin_cases k
      · exact (hk rfl).elim
      · change 0 < turn (F.atAngle 0) (F.atAngle (Real.pi / 2)) (F.atAngle Real.pi)
        exact order_turn F (by linarith) (by linarith) (by linarith)
      · change 0 < turn (F.atAngle 0) (F.atAngle (Real.pi / 2)) (F.atAngle (3 * Real.pi / 2))
        exact order_turn F (by linarith) (by linarith) (by linarith)
    by_cases hu0 : Csub.pt u = F.atAngle 0
    · have hv0 : Csub.pt v ≠ F.atAngle 0 := fun e =>
        Csub.isFanIdx_ne huv (Csub.pt_injective (hu0.trans e.symm))
      rw [hu0] at h2
      exact not_inside_both_of_turn_ne_zero (hpos_of_ne v hv0).ne' h1 h2
    · by_cases hv0 : Csub.pt v = F.atAngle 0
      · rw [hv0] at h2
        exact not_inside_both_of_turn_ne_zero (hpos_of_ne u hu0).ne' h1 (inside_symm h2)
      · exact not_inside_both_of_same_side_pos (hpos_of_ne u hu0) (hpos_of_ne v hv0) h1 h2
  have hedge := T.maximal hxV hyV hne hclear hcompat
  obtain ⟨u, v, _, _, hv⟩ := (hE _ _).mp hedge
  exact hmiss ⟨v, hv.symm⟩

/-- 反例 4（层数不趋于无穷时，未被重剖分的固定层无法获得 `Spokes`）：
    若第 `n` 步始终只处理前 `M` 层（`depth n ≤ M`），对于任意固定未处理层 `j > M`（圆 `F`，弧 `0..π`，顶点 `3π/2`），
    若初始网格 `T n` 在圆 `F` 上选取了与目标扇形相对的另一三角剖分（以 `0` 为扇形顶点而非 `3π/2`），
    则 `Spokes T F 0 π (3π/2)` 严格不成立！ -/
theorem counterexample_bounded_layers_no_spokes (F : CircleChart) :
    let T_bad : ℕ → Mesh := fun _ => (quadCircleSample F ⟨0, by omega⟩).toMesh
    ¬ Spokes T_bad F 0 Real.pi (3 * Real.pi / 2) := by
  intro T_bad hsp
  have hpi := Real.pi_pos
  obtain ⟨w, hlim, hed⟩ := hsp (Real.pi / 2) ⟨by linarith, by linarith⟩
  have h_open : ∀ᶠ n in atTop, w n = F.atAngle (Real.pi / 2) := by
    have hne0 : F.atAngle (Real.pi / 2) ≠ F.atAngle 0 :=
      (F.atAngle_ne_of_lt (by linarith) (by linarith)).symm
    have hne2 : F.atAngle (Real.pi / 2) ≠ F.atAngle Real.pi :=
      F.atAngle_ne_of_lt (by linarith) (by linarith)
    have hne3 : F.atAngle (Real.pi / 2) ≠ F.atAngle (3 * Real.pi / 2) :=
      F.atAngle_ne_of_lt (by linarith) (by linarith)
    let δ := min (dist (F.atAngle (Real.pi / 2)) (F.atAngle 0))
      (min (dist (F.atAngle (Real.pi / 2)) (F.atAngle Real.pi))
           (dist (F.atAngle (Real.pi / 2)) (F.atAngle (3 * Real.pi / 2))))
    have hδ : 0 < δ := lt_min (dist_pos.mpr hne0)
      (lt_min (dist_pos.mpr hne2) (dist_pos.mpr hne3))
    have hnear : ∀ᶠ n in atTop, dist (w n) (F.atAngle (Real.pi / 2)) < δ :=
      hlim.eventually (Metric.ball_mem_nhds _ hδ)
    filter_upwards [hed, hnear] with n hne hball
    have hw_mem : w n ∈ (T_bad n).sites := ((T_bad n).ends hne).2.1
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hw_mem
    have hdist_lt : dist (F.atAngle (Real.pi / 2)) (w n) < δ := by
      rw [dist_comm]; exact hball
    rw [← hi] at hdist_lt ⊢
    fin_cases i
    · change dist (F.atAngle (Real.pi / 2)) (F.atAngle 0) < δ at hdist_lt
      have : δ ≤ dist (F.atAngle (Real.pi / 2)) (F.atAngle 0) := min_le_left _ _
      linarith
    · rfl
    · change dist (F.atAngle (Real.pi / 2)) (F.atAngle Real.pi) < δ at hdist_lt
      have : δ ≤ dist (F.atAngle (Real.pi / 2)) (F.atAngle Real.pi) :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      linarith
    · change dist (F.atAngle (Real.pi / 2)) (F.atAngle (3 * Real.pi / 2)) < δ at hdist_lt
      have : δ ≤ dist (F.atAngle (Real.pi / 2)) (F.atAngle (3 * Real.pi / 2)) :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      linarith
  obtain ⟨n, hn_eq, hn_edge⟩ := (h_open.and hed).exists
  rw [hn_eq] at hn_edge
  obtain ⟨i, j, hij, hx, hy⟩ := hn_edge
  have hi : i = (3 : Fin 4) :=
    (quadCircleSample F ⟨0, by omega⟩).pt_injective
      (by simpa [CircleSample.pt, quadCircleSample] using hx.symm)
  have hj : j = (1 : Fin 4) :=
    (quadCircleSample F ⟨0, by omega⟩).pt_injective
      (by simpa [CircleSample.pt, quadCircleSample] using hy.symm)
  subst hi; subst hj
  rcases hij with ⟨_, h1 | h2⟩ | (h1 | h2)
  · simp [quadCircleSample] at h1
  · simp [quadCircleSample] at h2
  · have h := congrArg Fin.val h1; simp [CircleSample.next, quadCircleSample] at h
  · have h := congrArg Fin.val h2; simp [CircleSample.next, quadCircleSample] at h

/-! ## 第六部分：`#print axioms` 审计清单 -/

#print axioms DistinctCircles.symm
#print axioms distinct_centers_of_shared_pt
#print axioms CircleChart.turn_ne_zero_of_on_circle
#print axioms radical_eq_mul_turn
#print axioms shared_points_le_two
#print axioms CircleSample.exists_both_sides_of_not_rim
#print axioms CircleSample.isRimIdx_iff_same_halfplane
#print axioms CircleSample.shared_chord_is_rim
#print axioms SwitchFace.fanEdge_iff_of_distinct
#print axioms SwitchFace.fanEdge_iff_of_same_circle_apex
#print axioms FaceCompat.of_distinct
#print axioms FaceCompat.of_same_circle_apex
#print axioms retriangulateOne_preserves_face
#print axioms retriangulateOne_comm_edge
#print axioms retriangulateList_sites
#print axioms retriangulateList_exterior_iff
#print axioms retriangulateList_preserves_face
#print axioms retriangulateList_face_iff
#print axioms retriangulateList_spoke
#print axioms retriangulateList_rim
#print axioms retriangulateList_spoke_of_distinct
#print axioms retriangulateFin_sites
#print axioms retriangulateFin_spoke
#print axioms retriangulateFin_face_iff
#print axioms retriangulateFin_exterior_iff
#print axioms retriangulateTwo_shared_apex_spokes
#print axioms spokes_of_eventually_grid_approx
#print axioms spokes_of_eventually_dyadicGrid
#print axioms retriangulateSeq_sites
#print axioms retriangulateSeq_sample
#print axioms retriangulateSeq_spokes_of_eventually_active
#print axioms retriangulateGrowingLayers_spokes_and_barriers
#print axioms retriangulateSeq_center
#print axioms Similar.fanComp_f
#print axioms Similar.pow_k
#print axioms Similar.mapCircle
#print axioms similarFamily_distinct
#print axioms realConfigCircle_distinct
#print axioms shared_two_circles_positive_example
#print axioms counterexample_same_circle_different_apex
#print axioms counterexample_nonempty_breaks_shared_rim
#print axioms counterexample_incomplete_hon_not_maximal
#print axioms counterexample_bounded_layers_no_spokes

end
end DT

