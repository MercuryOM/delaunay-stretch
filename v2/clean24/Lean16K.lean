import Lean15J
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Lean16K: 网格到圆链 — 最先穿越边、起点邻接三角形与有限有序推进

独立命名空间 `DT.Lean16K`，接 `DT.Lean15J`，给定任意 `T : DT.Mesh`、
`hx : x ∈ T.sites`、`hy : y ∈ T.sites`、`Clear T.sites x y`、`¬ T.edge x y` 与 `Crossed T x y`：
1. 定义交叉参数 `crossParam x y a b` 与有向被穿越边集 `crossedCutsPairs T x y`，
   证明存在**最先**被查询线 `xy` 穿越的边 `T.edge a₀ b₀`（`t₀` 极小）。
2. 反向调用 `Lean15J.adjacent_step_of_crossed_edge` 并利用 `t₀` 极小性，
   证明从起点 `x` 到第一条被穿越边的三角形 `△ x a₀ b₀` **与起点 `x` 相邻**
   （`T.edge x a₀ ∧ T.edge x b₀` 且三点共前侧极大空圆）。
3. 通过对有限集 `remainingEdges` 基数做强归纳，重复调用 `Lean15J.adjacent_step_of_crossed_edge`，
   证明存在从 `(a₀, b₀)` 出发的**有限有序三角推进链** `IsCrossChain T x y ts a₀ b₀`，
   绝不假设终点 `y` 已在圆链中，而是证明链必在有限步到达 `τ.w = y`。
4. 证明链上空圆心投影单调推进、相邻圆心要么严格推进要么重合（共圆块），
   对接 `Power.centers_ordered` 与 `Power.proj_pos`。
5. 证明链的**无遗漏完备性**：`T` 中每一条穿越 `xy` 的边都恰好出现在 `ts` 中一次。
6. 与 `DT.counterexample` 衔接，并在 `SpokeApprox.quadCircleSample` 共圆四边形上做实例化检验。

注：全部证明无一般位置假设（允许 `≥ 4` 点共圆、共线点、触边界与 `μ* = 0`），
零 `sorry` / `admit` / `native_decide` / 自定义公理。
-/

open scoped RealInnerProductSpace Classical
open DT

namespace DT
namespace Lean16K
noncomputable section

/-! ## Section 1: 交叉参数与有向被穿越边集 -/

/-- 查询线 `x → y` 与线段 `a → b` 的参数交点（当 `Cuts x y a b` 时落在 `(0, 1)`）。 -/
def crossParam (x y a b : P) : ℝ :=
  -turn a b x / (turn x y a - turn x y b)

theorem crossParam_symm (x y a b : P) :
    crossParam x y b a = crossParam x y a b := by
  unfold crossParam
  have h1 : turn b a x = -turn a b x := Lean13B.turn_swap a b x
  have h2 : turn x y b - turn x y a = -(turn x y a - turn x y b) := by ring
  rw [h1, h2, neg_neg, div_neg, neg_div]

theorem cuts_symm_query {x y a b : P} (h : Cuts x y a b) : Cuts y x b a := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Lean13B.turn_swap]; linarith [h.2.1]
  · rw [Lean13B.turn_swap]; linarith [h.1]
  · rw [Lean13B.turn_swap]; linarith [h.2.2.2]
  · rw [Lean13B.turn_swap]; linarith [h.2.2.1]

theorem along_symm (x y : P) (t : ℝ) : along y x (1 - t) = along x y t := by
  unfold along; module

theorem inside_symm_ends {x z y : P} (h : Inside x z y) : Inside y z x := by
  obtain ⟨h1, h2, hb⟩ := h
  refine ⟨h2, h1, ?_⟩
  unfold Between at hb ⊢
  rw [dist_comm y x, hb, dist_comm x z, dist_comm z y, add_comm]

theorem clear_symm {S : Finset P} {x y : P} (h : Clear S x y) : Clear S y x :=
  fun z hz hi => h z hz (inside_symm_ends hi)

theorem cuts_inter_at_crossParam {x y a b : P} (h : Cuts x y a b) :
    0 < crossParam x y a b ∧
    crossParam x y a b < 1 ∧
    Inside a (along x y (crossParam x y a b)) b := by
  obtain ⟨ha, hb, hx, hy⟩ := h
  let D : ℝ := turn x y a - turn x y b
  have hE : D = turn a b y - turn a b x := by dsimp [D]; unfold turn; ring
  have hD_pos : 0 < D := by dsimp [D]; linarith
  let t : ℝ := -turn a b x / D
  let u : ℝ := turn x y a / D
  have ht_lo : 0 < t := div_pos (neg_pos.mpr hx) hD_pos
  have ht_hi : t < 1 := (div_lt_one hD_pos).mpr (by linarith)
  have hu_lo : 0 < u := div_pos ha hD_pos
  have hu_hi : u < 1 := (div_lt_one hD_pos).mpr (by dsimp [D]; linarith)
  have hab_ne : a ≠ b := fun he => by subst he; unfold turn at ha; linarith
  have heq : along x y t = along a b u := by
    apply PiLp.ext; intro i
    simp only [along, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t, u]
    apply mul_left_cancel₀ hD_pos.ne'
    have ht : D * (-turn a b x / D) = -turn a b x := mul_div_cancel₀ _ hD_pos.ne'
    have hu : D * (turn x y a / D) = turn x y a := mul_div_cancel₀ _ hD_pos.ne'
    have geom : D * x i + (-turn a b x) * (y i - x i) =
        D * a i + turn x y a * (b i - a i) := by
      dsimp [D]; fin_cases i <;> simp [turn] <;> ring
    linarith [congrArg (fun v : ℝ => v * (y i - x i)) ht,
              congrArg (fun v : ℝ => v * (b i - a i)) hu]
  exact ⟨ht_lo, ht_hi, heq ▸ inside_at hab_ne hu_lo hu_hi⟩

theorem crossParam_unique {x y a b : P} {t : ℝ}
    (h : Cuts x y a b) (hz : Inside a (along x y t) b) :
    t = crossParam x y a b := by
  have h0 : turn a b (along x y t) = 0 := turn_eq_zero_of_inside hz
  rw [Lean13B.turn_along] at h0
  have hE : turn a b y - turn a b x = turn x y a - turn x y b := by unfold turn; ring
  have hD_pos : 0 < turn x y a - turn x y b := by linarith [h.1, h.2.1]
  unfold crossParam
  field_simp [hD_pos.ne']
  linear_combination h0 - t * hE

theorem crossParam_symm_query {x y a b : P} (h : Cuts x y a b) :
    crossParam y x b a = 1 - crossParam x y a b := by
  obtain ⟨_, _, hz⟩ := cuts_inter_at_crossParam h
  have hz' : Inside b (along y x (1 - crossParam x y a b)) a := by
    rw [along_symm]; exact inside_symm_ends hz
  exact (crossParam_unique (cuts_symm_query h) hz').symm

/-- `T` 中所有被 `x → y` 严格横截且定向为 `Cuts x y a b` 的有向边有限集合。 -/
def crossedCutsPairs (T : Mesh) (x y : P) : Finset (P × P) :=
  (T.sites ×ˢ T.sites).filter (fun p => T.edge p.1 p.2 ∧ Cuts x y p.1 p.2)

theorem mem_crossedCutsPairs_of_inside {T : Mesh} {x y a b : P} {t : ℝ}
    (hx : x ∈ T.sites) (hy : y ∈ T.sites) (hxy_ne : x ≠ y)
    (hclear : Clear T.sites x y) (hno : ¬ T.edge x y)
    (e : T.edge a b) (ht0 : 0 < t) (ht1 : t < 1) (hz : Inside a (along x y t) b) :
    ((a, b) ∈ crossedCutsPairs T x y ∨ (b, a) ∈ crossedCutsPairs T x y) ∧
    t = crossParam x y a b := by
  obtain ⟨ha, hb, _⟩ := T.ends e
  have hxy : Inside x (along x y t) y := inside_at hxy_ne ht0 ht1
  rcases Lean15J.crossed_clear_cuts hx hy e hclear hno hxy hz with hc | hc
  · exact ⟨Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, e, hc⟩),
      crossParam_unique hc hz⟩
  · have hz' : Inside b (along x y t) a := inside_symm_ends hz
    have ht : t = crossParam x y b a := crossParam_unique hc hz'
    exact ⟨Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, T.symm e, hc⟩),
      ht.trans (crossParam_symm x y a b)⟩

theorem crossedCutsPairs_nonempty_of_crossed {T : Mesh} {x y : P}
    (hx : x ∈ T.sites) (hy : y ∈ T.sites) (hclear : Clear T.sites x y) (hno : ¬ T.edge x y)
    (hcross : Crossed T x y) :
    (crossedCutsPairs T x y).Nonempty := by
  obtain ⟨a, b, e, z, hxy, hab⟩ := hcross
  have hxy_ne : x ≠ y := inside_ne_ends hxy
  obtain ⟨t, ht0, ht1, rfl⟩ := param hxy
  rcases (mem_crossedCutsPairs_of_inside hx hy hxy_ne hclear hno e ht0 ht1 hab).1 with h1 | h2
  · exact ⟨(a, b), h1⟩
  · exact ⟨(b, a), h2⟩

/-! ## Section 2: 最先被查询线穿越的边与起点邻接三角形 -/

/-- **核心定理 1（最先被查询线穿越的边存在性）**：
给定 `Clear`、`¬ T.edge x y` 与 `Crossed T x y`，必存在被 `xy` 严格横截且交点参数 `t₀`
最小的网格边 `T.edge a₀ b₀`（`Cuts x y a₀ b₀`）。 -/
theorem exists_first_crossed_edge {T : Mesh} {x y : P}
    (hx : x ∈ T.sites) (hy : y ∈ T.sites) (hclear : Clear T.sites x y) (hno : ¬ T.edge x y)
    (hcross : Crossed T x y) :
    ∃ a₀ b₀ : P,
      T.edge a₀ b₀ ∧
      Cuts x y a₀ b₀ ∧
      0 < crossParam x y a₀ b₀ ∧
      crossParam x y a₀ b₀ < 1 ∧
      Inside a₀ (along x y (crossParam x y a₀ b₀)) b₀ ∧
      (∀ p q : P, T.edge p q → ∀ s : ℝ, 0 < s → s < 1 →
        Inside p (along x y s) q → crossParam x y a₀ b₀ ≤ s) := by
  have hxy_ne : x ≠ y := by
    obtain ⟨_, _, _, _, hxy, _⟩ := hcross
    exact inside_ne_ends hxy
  have hne := crossedCutsPairs_nonempty_of_crossed hx hy hclear hno hcross
  obtain ⟨⟨a₀, b₀⟩, hmem, hmin⟩ :=
    Finset.exists_min_image (crossedCutsPairs T x y) (fun p => crossParam x y p.1 p.2) hne
  obtain ⟨_, e₀, hcuts₀⟩ := Finset.mem_filter.mp hmem
  obtain ⟨ht0, ht1, hz0⟩ := cuts_inter_at_crossParam hcuts₀
  refine ⟨a₀, b₀, e₀, hcuts₀, ht0, ht1, hz0, ?_⟩
  intro p q epq s hs0 hs1 hzs
  obtain ⟨hmem_or, hs_eq⟩ := mem_crossedCutsPairs_of_inside hx hy hxy_ne hclear hno epq hs0 hs1 hzs
  rw [hs_eq]
  rcases hmem_or with hpq | hqp
  · exact hmin (p, q) hpq
  · have hle : crossParam x y a₀ b₀ ≤ crossParam x y q p := hmin (q, p) hqp
    rwa [crossParam_symm x y p q] at hle

/-- **核心定理 2（起点到第一条被穿越边的三角形必与起点相邻）**：
从最先被查询线 `xy` 穿越的边 `T.edge a₀ b₀` 出发，反向（沿 `y → x`）调用
`Lean15J.adjacent_step_of_crossed_edge`：由于 `t₀` 极小排除了在 `(0, t₀)` 处再被穿越，
前侧（`x` 侧）邻接三角形的第三顶点**必然等于起点 `x`**，从而得到
`T.edge x a₀ ∧ T.edge x b₀` 且 `x, a₀, b₀` 共前侧极大空圆。 -/
theorem start_triangle_adjacent_to_source {T : Mesh} {x y a₀ b₀ : P}
    (hx : x ∈ T.sites) (hclear : Clear T.sites x y)
    (e₀ : T.edge a₀ b₀) (hcuts₀ : Cuts x y a₀ b₀)
    (hfirst : ∀ p q : P, T.edge p q → ∀ s : ℝ, 0 < s → s < 1 →
      Inside p (along x y s) q → crossParam x y a₀ b₀ ≤ s) :
    ∃ c₀ : P,
      T.edge x a₀ ∧ T.edge x b₀ ∧
      dist c₀ x = dist c₀ a₀ ∧ dist c₀ a₀ = dist c₀ b₀ ∧
      (∀ z ∈ T.sites, dist c₀ x ≤ dist c₀ z) ∧
      (∀ D : Disk T, D.On a₀ b₀ → ⟪D.center - c₀, Lean13B.perp (a₀ - b₀)⟫ ≤ 0) := by
  let t₀ : ℝ := crossParam x y a₀ b₀
  obtain ⟨ht0, ht1, hz0⟩ := cuts_inter_at_crossParam hcuts₀
  have hcuts_rev : Cuts y x b₀ a₀ := cuts_symm_query hcuts₀
  have hz_rev : Inside b₀ (along y x (1 - t₀)) a₀ := by
    rw [along_symm]; exact inside_symm_ends hz0
  obtain ⟨c₀, w, _, _, hc_ba, hc_w, hc_emp, hbw, haw, hmax, htri⟩ :=
    Lean15J.adjacent_step_of_crossed_edge hx (T.symm e₀) (clear_symm hclear) hcuts_rev
      (sub_pos.mpr ht1) (by linarith) hz_rev
  rcases htri with rfl | ⟨s₁, hs₁_gt, hs₁_lt, hzs₁, _⟩ | ⟨s₁, hs₁_gt, hs₁_lt, hzs₁, _⟩
  · refine ⟨c₀, T.symm haw, T.symm hbw, hc_w.trans hc_ba, hc_ba.symm, ?_,
      fun D hD => hmax D ⟨hD.2, hD.1⟩⟩
    intro z hz
    rw [hc_w]
    exact hc_emp z hz
  · exfalso
    have hle : t₀ ≤ 1 - s₁ := hfirst b₀ w hbw (1 - s₁) (by linarith) (by linarith) (by
      rw [← along_symm x y (1 - s₁), show 1 - (1 - s₁) = s₁ by ring]
      exact hzs₁)
    linarith
  · exfalso
    have hle : t₀ ≤ 1 - s₁ := hfirst a₀ w haw (1 - s₁) (by linarith) (by linarith) (by
      rw [← along_symm x y (1 - s₁), show 1 - (1 - s₁) = s₁ by ring]
      exact hzs₁)
    linarith

/-- 综合定理：给定 `Clear`、`¬ T.edge x y` 与 `Crossed T x y`，存在最先穿越边 `a₀ b₀`
以及与起点 `x` 相邻的空圆三角形 `△ x a₀ b₀`。 -/
theorem exists_start_triangle {T : Mesh} {x y : P}
    (hx : x ∈ T.sites) (hy : y ∈ T.sites) (hclear : Clear T.sites x y) (hno : ¬ T.edge x y)
    (hcross : Crossed T x y) :
    ∃ c₀ a₀ b₀ : P,
      T.edge a₀ b₀ ∧ Cuts x y a₀ b₀ ∧
      0 < crossParam x y a₀ b₀ ∧ crossParam x y a₀ b₀ < 1 ∧
      Inside a₀ (along x y (crossParam x y a₀ b₀)) b₀ ∧
      (∀ p q : P, T.edge p q → ∀ s : ℝ, 0 < s → s < 1 →
        Inside p (along x y s) q → crossParam x y a₀ b₀ ≤ s) ∧
      T.edge x a₀ ∧ T.edge x b₀ ∧
      dist c₀ x = dist c₀ a₀ ∧ dist c₀ a₀ = dist c₀ b₀ ∧
      (∀ z ∈ T.sites, dist c₀ x ≤ dist c₀ z) := by
  obtain ⟨a₀, b₀, e₀, hcuts₀, ht0, ht1, hz0, hfirst⟩ :=
    exists_first_crossed_edge hx hy hclear hno hcross
  obtain ⟨c₀, hxa, hxb, hcx, hcab, hc_emp, _⟩ :=
    start_triangle_adjacent_to_source hx hclear e₀ hcuts₀ hfirst
  exact ⟨c₀, a₀, b₀, e₀, hcuts₀, ht0, ht1, hz0, hfirst, hxa, hxb, hcx, hcab, hc_emp⟩

/-! ## Section 3: 有限有序三角推进链（不假设终点已在圆链中） -/

/-- 单步推进空圆三角形记录：被 `xy` 穿越的边 `ab`、前侧唯一极大空圆心 `c` 与第三顶点 `w`。 -/
structure CrossTri (T : Mesh) (x y : P) where
  a : P
  b : P
  c : P
  w : P
  edge_ab : T.edge a b
  edge_aw : T.edge a w
  edge_bw : T.edge b w
  cuts_ab : Cuts x y a b
  w_mem : w ∈ T.sites
  turn_pos : 0 < turn a b w
  dist_ab : dist c a = dist c b
  dist_aw : dist c w = dist c a
  empty : ∀ z ∈ T.sites, dist c a ≤ dist c z
  forward_max : ∀ D : Disk T, D.On a b → ⟪D.center - c, Lean13B.perp (b - a)⟫ ≤ 0

/-- 三角形入边 `a b` 与查询线 `x → y` 的交点参数。 -/
def CrossTri.param {T : Mesh} {x y : P} (τ : CrossTri T x y) : ℝ :=
  crossParam x y τ.a τ.b

/-- 三角形对应的空圆 `Disk T`。 -/
def CrossTri.disk {T : Mesh} {x y : P} (τ : CrossTri T x y) : Disk T where
  center := τ.c
  r2 := dist τ.c τ.a ^ 2
  empty := fun z hz => pow_le_pow_left₀ dist_nonneg (τ.empty z hz) 2

theorem CrossTri.disk_on_ab {T : Mesh} {x y : P} (τ : CrossTri T x y) :
    τ.disk.On τ.a τ.b := by
  refine ⟨sub_self _, ?_⟩
  change dist τ.c τ.b ^ 2 - dist τ.c τ.a ^ 2 = 0
  rw [τ.dist_ab, sub_self]

theorem CrossTri.disk_powr_w {T : Mesh} {x y : P} (τ : CrossTri T x y) :
    τ.disk.powr τ.w = 0 := by
  change dist τ.c τ.w ^ 2 - dist τ.c τ.a ^ 2 = 0
  rw [τ.dist_aw, sub_self]

theorem CrossTri.disk_on_aw {T : Mesh} {x y : P} (τ : CrossTri T x y) :
    τ.disk.On τ.a τ.w :=
  ⟨sub_self _, τ.disk_powr_w⟩

theorem CrossTri.disk_on_wb {T : Mesh} {x y : P} (τ : CrossTri T x y) :
    τ.disk.On τ.w τ.b :=
  ⟨τ.disk_powr_w, τ.disk_on_ab.2⟩

theorem CrossTri.param_spec {T : Mesh} {x y : P} (τ : CrossTri T x y) :
    0 < τ.param ∧ τ.param < 1 ∧ Inside τ.a (along x y τ.param) τ.b :=
  cuts_inter_at_crossParam τ.cuts_ab

/-- 从边 `(a, b)` 出发、逐步经真实网格空圆三角形推进至终点 `y` 的有限有序链谓词。
每一步的入边必为上一步的某条前侧边（`a w` 或 `w b`），交点参数严格递增，末项顶点为 `y`。 -/
inductive IsCrossChain (T : Mesh) (x y : P) : List (CrossTri T x y) → P → P → Prop
  | single (τ : CrossTri T x y) (hy : τ.w = y) :
      IsCrossChain T x y [τ] τ.a τ.b
  | cons (τ : CrossTri T x y) {a' b' : P} {rest : List (CrossTri T x y)}
      (hnext : (a' = τ.a ∧ b' = τ.w) ∨ (a' = τ.w ∧ b' = τ.b))
      (hcuts' : Cuts x y a' b')
      (hinc : τ.param < crossParam x y a' b')
      (hrest : IsCrossChain T x y rest a' b') :
      IsCrossChain T x y (τ :: rest) τ.a τ.b

/-- 辅助有限集：参数严格大于 `t` 的有向被穿越边。 -/
private def remCrossed (T : Mesh) (x y : P) (t : ℝ) : Finset (P × P) :=
  (crossedCutsPairs T x y).filter (fun p => t < crossParam x y p.1 p.2)

private theorem remCrossed_card_lt {T : Mesh} {x y a b : P} {t₀ t₁ : ℝ}
    (ha : a ∈ T.sites) (hb : b ∈ T.sites) (e : T.edge a b) (hcuts : Cuts x y a b)
    (hlt : t₀ < t₁) (heq : t₁ = crossParam x y a b) :
    (remCrossed T x y t₁).card < (remCrossed T x y t₀).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hp1, lt_trans hlt hp2⟩
  · intro hsame
    have hin : (a, b) ∈ remCrossed T x y t₀ := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, e, hcuts⟩, by linarith⟩
    have hnot : (a, b) ∉ remCrossed T x y t₁ := fun hc => by
      have := (Finset.mem_filter.mp hc).2; linarith
    exact hnot (hsame ▸ hin)

/-- **核心定理 3（有限有序推进链存在性）**：
仅需 `hy ∈ T.sites`、`Clear T.sites x y` 及任意被穿越边 `T.edge a b`（`Cuts x y a b`），
不预设终点 `y` 已在任何圆链中，通过对剩余前侧穿越边数 `remCrossed.card` 强归纳，
必在有限步内推进至 `τ.w = y`。 -/
theorem exists_crossChain_from_edge {T : Mesh} {x y a b : P}
    (hy : y ∈ T.sites) (hclear : Clear T.sites x y)
    (e : T.edge a b) (hcuts : Cuts x y a b) :
    ∃ ts : List (CrossTri T x y), IsCrossChain T x y ts a b := by
  have haux : ∀ n : ℕ, ∀ a b : P,
      T.edge a b → Cuts x y a b → (remCrossed T x y (crossParam x y a b)).card = n →
      ∃ ts : List (CrossTri T x y), IsCrossChain T x y ts a b := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b e hcuts hcard
      let t₀ : ℝ := crossParam x y a b
      obtain ⟨ht0, ht1, hz0⟩ := cuts_inter_at_crossParam hcuts
      obtain ⟨c, w, hwS, hw_pos, hcab, hw_on, hc_emp, haw, hbw, hmax, htri⟩ :=
        Lean15J.adjacent_step_of_crossed_edge hy e hclear hcuts ht0 ht1 hz0
      let τ : CrossTri T x y :=
        ⟨a, b, c, w, e, haw, hbw, hcuts, hwS, hw_pos, hcab, hw_on, hc_emp, hmax⟩
      rcases htri with hwy | ⟨t₁, ht₀_lt, _, hz₁, hcuts₁⟩ | ⟨t₁, ht₀_lt, _, hz₁, hcuts₁⟩
      · exact ⟨[τ], IsCrossChain.single τ hwy⟩
      · have ht₁_eq : t₁ = crossParam x y a w := crossParam_unique hcuts₁ hz₁
        have hlt_card : (remCrossed T x y (crossParam x y a w)).card < n := by
          rw [← hcard]
          exact remCrossed_card_lt (T.ends haw).1 hwS haw hcuts₁ (by rw [← ht₁_eq]; exact ht₀_lt) rfl
        obtain ⟨rest, hrest⟩ := ih _ hlt_card a w haw hcuts₁ rfl
        exact ⟨τ :: rest, IsCrossChain.cons τ (Or.inl ⟨rfl, rfl⟩) hcuts₁ (by
          change t₀ < crossParam x y a w; linarith) hrest⟩
      · have hz₁' : Inside w (along x y t₁) b := inside_symm_ends hz₁
        have ht₁_eq : t₁ = crossParam x y w b := crossParam_unique hcuts₁ hz₁'
        have hlt_card : (remCrossed T x y (crossParam x y w b)).card < n := by
          rw [← hcard]
          exact remCrossed_card_lt hwS (T.ends hbw).1 (T.symm hbw) hcuts₁
            (by rw [← ht₁_eq]; exact ht₀_lt) rfl
        obtain ⟨rest, hrest⟩ := ih _ hlt_card w b (T.symm hbw) hcuts₁ rfl
        exact ⟨τ :: rest, IsCrossChain.cons τ (Or.inr ⟨rfl, rfl⟩) hcuts₁ (by
          change t₀ < crossParam x y w b; linarith) hrest⟩
  exact haux _ a b e hcuts rfl

/-! ## Section 4: 有序推进链的结构性质、空圆单调推进与共圆块归并 -/

theorem IsCrossChain.nonempty {T : Mesh} {x y a b : P} {ts : List (CrossTri T x y)}
    (h : IsCrossChain T x y ts a b) : ts ≠ [] := by
  cases h <;> simp

theorem IsCrossChain.head_eq {T : Mesh} {x y a b : P} {ts : List (CrossTri T x y)}
    (h : IsCrossChain T x y ts a b) :
    ∃ τ : CrossTri T x y, ts.head? = some τ ∧ τ.a = a ∧ τ.b = b := by
  cases h with
  | single τ _ => exact ⟨τ, rfl, rfl, rfl⟩
  | cons τ _ _ _ _ => exact ⟨τ, rfl, rfl, rfl⟩

theorem IsCrossChain.last_hits_target {T : Mesh} {x y a b : P} {ts : List (CrossTri T x y)}
    (h : IsCrossChain T x y ts a b) :
    ∃ τ : CrossTri T x y, ts.getLast? = some τ ∧ τ.w = y ∧ T.edge τ.a y ∧ T.edge τ.b y := by
  induction h with
  | single τ hy =>
    have haw' : T.edge τ.a y := cast (congrArg (T.edge τ.a) hy) τ.edge_aw
    have hbw' : T.edge τ.b y := cast (congrArg (T.edge τ.b) hy) τ.edge_bw
    exact ⟨τ, rfl, hy, haw', hbw'⟩
  | cons τ _ _ _ hrest ih =>
    obtain ⟨last, hlast, hw, ha, hb⟩ := ih
    refine ⟨last, ?_, hw, ha, hb⟩
    cases hrest with
    | single σ _ => simpa using hlast
    | cons σ _ _ _ _ => simpa using hlast

theorem IsCrossChain.all_param_ge {T : Mesh} {x y a b : P} {ts : List (CrossTri T x y)}
    (h : IsCrossChain T x y ts a b) :
    ∀ τ ∈ ts, crossParam x y a b ≤ τ.param := by
  induction h with
  | single τ _ =>
    intro σ hσ
    simp only [List.mem_singleton] at hσ
    subst hσ; exact le_rfl
  | cons τ _ _ hinc _ ih =>
    intro σ hσ
    rcases List.mem_cons.mp hσ with rfl | hmem
    · exact le_rfl
    · exact le_of_lt (lt_of_lt_of_le hinc (ih σ hmem))

theorem IsCrossChain.pairwise_param_lt {T : Mesh} {x y a b : P} {ts : List (CrossTri T x y)}
    (h : IsCrossChain T x y ts a b) :
    ts.Pairwise (fun τ₁ τ₂ => τ₁.param < τ₂.param) := by
  induction h with
  | single τ _ => exact List.pairwise_singleton _ _
  | cons τ _ _ hinc hrest ih =>
    refine List.pairwise_cons.mpr ⟨?_, ih⟩
    intro σ hσ
    exact lt_of_lt_of_le hinc (hrest.all_param_ge σ hσ)

theorem IsCrossChain.nodup_edges {T : Mesh} {x y a b : P} {ts : List (CrossTri T x y)}
    (h : IsCrossChain T x y ts a b) :
    ts.Pairwise (fun τ₁ τ₂ => (τ₁.a, τ₁.b) ≠ (τ₂.a, τ₂.b)) := by
  apply List.Pairwise.imp _ h.pairwise_param_lt
  intro τ₁ τ₂ hlt heq
  have ha : τ₁.a = τ₂.a := congrArg Prod.fst heq
  have hb : τ₁.b = τ₂.b := congrArg Prod.snd heq
  unfold CrossTri.param at hlt
  rw [ha, hb] at hlt
  exact lt_irrefl _ hlt

theorem IsCrossChain.all_disk_proj_between {T : Mesh} {x y a b : P} {ts : List (CrossTri T x y)}
    (hx : x ∈ T.sites) (hy : y ∈ T.sites) (_h : IsCrossChain T x y ts a b) :
    ∀ τ ∈ ts, 0 < ⟪τ.c - x, y - x⟫ ∧ 0 < ⟪τ.c - y, x - y⟫ := by
  intro τ _
  obtain ⟨ht0, ht1, hz⟩ := τ.param_spec
  have hneg : τ.disk.powr (along x y τ.param) < 0 := chord_interior τ.edge_ab τ.disk_on_ab hz
  have hneg' : τ.disk.powr (along y x (1 - τ.param)) < 0 := by rwa [along_symm]
  have hpx : 0 < ⟪τ.disk.center - x, y - x⟫ := proj_pos (C := τ.disk) hx ht0 hneg
  have hpy : 0 < ⟪τ.disk.center - y, x - y⟫ := proj_pos (C := τ.disk) hy (sub_pos.mpr ht1) hneg'
  exact ⟨hpx, hpy⟩

/-- 外心唯一性：若两个圆心到不共线三点 `a, b, w`（`0 < turn a b w`）等距，则圆心必重合。 -/
private theorem center_eq_of_noncollinear {c₁ c₂ a b w : P}
    (ht : 0 < turn a b w)
    (h1ab : dist c₁ a = dist c₁ b) (h1aw : dist c₁ w = dist c₁ a)
    (h2ab : dist c₂ a = dist c₂ b) (h2aw : dist c₂ w = dist c₂ a) :
    c₁ = c₂ := by
  have hab : a ≠ b := fun he => by subst he; unfold turn at ht; linarith
  obtain ⟨mu, hmu⟩ := Lean15J.center_diff_eq_smul_perp hab h1ab h2ab
  have hsq : dist c₂ w ^ 2 - dist c₂ a ^ 2 = 0 := by rw [h2aw, sub_self]
  rw [hmu, Lean15J.pow_shift_from_center w mu, h1aw, sub_self] at hsq
  have hmu0 : mu = 0 := by nlinarith
  rw [hmu, hmu0, zero_smul, add_zero]

/-- **相邻推进空圆心定理（对接 `Lean15J.adjacent_step_disk_advance`）**：
相邻两三角形 `τ₁, τ₂` 的空圆心要么沿查询方向严格推进，要么**完全重合**（共圆块）。 -/
theorem step_disk_strict_or_eq {T : Mesh} {x y : P}
    (τ₁ τ₂ : CrossTri T x y)
    (hnext : (τ₂.a = τ₁.a ∧ τ₂.b = τ₁.w) ∨ (τ₂.a = τ₁.w ∧ τ₂.b = τ₁.b))
    (hinc : τ₁.param < τ₂.param) :
    0 < ⟪τ₂.c - τ₁.c, y - x⟫ ∨ τ₁.c = τ₂.c := by
  rcases Lean15J.adjacent_step_disk_advance τ₁.edge_ab τ₂.edge_ab
      τ₁.disk_on_ab τ₂.disk_on_ab τ₁.param_spec.2.2 τ₂.param_spec.2.2 hinc with hpos | ⟨hD_ab, hC_2⟩
  · exact Or.inl hpos
  · right
    have h2a : dist τ₂.c τ₁.a ^ 2 = τ₂.disk.r2 := by
      have : dist τ₂.c τ₁.a ^ 2 - τ₂.disk.r2 = 0 := hD_ab.1; linarith
    have h2b : dist τ₂.c τ₁.b ^ 2 = τ₂.disk.r2 := by
      have : dist τ₂.c τ₁.b ^ 2 - τ₂.disk.r2 = 0 := hD_ab.2; linarith
    have h2w : dist τ₂.c τ₁.w ^ 2 = τ₂.disk.r2 := by
      rcases hnext with ⟨_, hb⟩ | ⟨ha, _⟩
      · have : dist τ₂.c τ₂.b ^ 2 - τ₂.disk.r2 = 0 := τ₂.disk_on_ab.2
        rw [← hb]; linarith
      · have : dist τ₂.c τ₂.a ^ 2 - τ₂.disk.r2 = 0 := τ₂.disk_on_ab.1
        rw [← ha]; linarith
    have h2ab : dist τ₂.c τ₁.a = dist τ₂.c τ₁.b := by
      nlinarith [dist_nonneg (x := τ₂.c) (y := τ₁.a), dist_nonneg (x := τ₂.c) (y := τ₁.b)]
    have h2aw : dist τ₂.c τ₁.w = dist τ₂.c τ₁.a := by
      nlinarith [dist_nonneg (x := τ₂.c) (y := τ₁.w), dist_nonneg (x := τ₂.c) (y := τ₁.a)]
    exact center_eq_of_noncollinear τ₁.turn_pos τ₁.dist_ab τ₁.dist_aw h2ab h2aw

theorem IsCrossChain.isChain_disk_step {T : Mesh} {x y a b : P} {ts : List (CrossTri T x y)}
    (h : IsCrossChain T x y ts a b) :
    ts.IsChain (fun τ₁ τ₂ => 0 < ⟪τ₂.c - τ₁.c, y - x⟫ ∨ τ₁.c = τ₂.c) := by
  induction h with
  | single _ _ => exact List.isChain_singleton _
  | cons τ hnext _ hinc hrest ih =>
    obtain ⟨τ₂, hhead, ha2, hb2⟩ := hrest.head_eq
    cases hrest with
    | single r _ =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      refine List.isChain_cons_cons.mpr ⟨?_, ih⟩
      exact step_disk_strict_or_eq τ r (by rw [ha2, hb2]; exact hnext)
        (by unfold CrossTri.param; rw [ha2, hb2]; exact hinc)
    | cons r _ _ _ _ =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      refine List.isChain_cons_cons.mpr ⟨?_, ih⟩
      exact step_disk_strict_or_eq τ r (by rw [ha2, hb2]; exact hnext)
        (by unfold CrossTri.param; rw [ha2, hb2]; exact hinc)

theorem IsCrossChain.pairwise_disk_mono {T : Mesh} {x y a b : P} {ts : List (CrossTri T x y)}
    (h : IsCrossChain T x y ts a b) :
    ts.Pairwise (fun τ₁ τ₂ => 0 ≤ ⟪τ₂.c - τ₁.c, y - x⟫) := by
  induction h with
  | single _ _ => exact List.pairwise_singleton _ _
  | cons τ _ _ hinc hrest ih =>
    refine List.pairwise_cons.mpr ⟨?_, ih⟩
    intro σ hσ
    have hlt : τ.param < σ.param := lt_of_lt_of_le hinc (hrest.all_param_ge σ hσ)
    have hord := centers_ordered (C := τ.disk) (D := σ.disk) τ.edge_ab σ.edge_ab
      τ.disk_on_ab σ.disk_on_ab τ.param_spec.2.2 σ.param_spec.2.2 hlt
    exact hord

/-- **共圆块归并（由 `pairwise_disk_mono` 与 `isChain_disk_step` 导出）**：
若有序链中第 `i` 与第 `k` 个空圆心相同（`i < j < k`），则中间第 `j` 个空圆心也必相同。 -/
theorem IsCrossChain.cocircular_block {T : Mesh} {x y a b : P} {ts : List (CrossTri T x y)}
    (h : IsCrossChain T x y ts a b)
    {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : k < ts.length)
    (heq : ts[i].c = ts[k].c) :
    ts[j].c = ts[i].c := by
  have hi : i < ts.length := lt_trans (lt_trans hij hjk) hk
  have hj : j < ts.length := lt_trans hjk hk
  have hchain_step := h.isChain_disk_step
  have hget_chain : ∀ t : ℕ, (ht : t + 1 < ts.length) →
      0 < ⟪ts[t + 1].c - ts[t].c, y - x⟫ ∨ ts[t].c = ts[t + 1].c := by
    intro t ht
    exact List.isChain_iff_getElem.mp hchain_step t ht
  have hzero_j : ⟪ts[j].c - ts[i].c, y - x⟫ = 0 := by
    have hord1 : 0 ≤ ⟪ts[j].c - ts[i].c, y - x⟫ :=
      List.pairwise_iff_getElem.mp h.pairwise_disk_mono i j hi hj hij
    have hord2 : 0 ≤ ⟪ts[k].c - ts[j].c, y - x⟫ :=
      List.pairwise_iff_getElem.mp h.pairwise_disk_mono j k hj hk hjk
    have h0 : ⟪ts[k].c - ts[i].c, y - x⟫ = 0 := by rw [heq, sub_self, inner_zero_left]
    have hsplit : ts[k].c - ts[i].c = (ts[k].c - ts[j].c) + (ts[j].c - ts[i].c) := by abel
    rw [hsplit, inner_add_left] at h0
    linarith
  have hblock_step : ∀ m : ℕ, (hm : i + m < ts.length) →
      ⟪ts[i + m].c - ts[i].c, y - x⟫ = 0 → ts[i + m].c = ts[i].c := by
    intro m
    induction m with
    | zero => intro _ _; simp
    | succ m ihm =>
      intro hm hzero
      have hprev : i + m < ts.length := by omega
      have hle1 : 0 ≤ ⟪ts[i + m].c - ts[i].c, y - x⟫ := by
        rcases eq_or_lt_of_le (Nat.le_add_right i m) with heq_im | hlt_im
        · simp [← heq_im]
        · exact List.pairwise_iff_getElem.mp h.pairwise_disk_mono i (i + m) hi hprev hlt_im
      have hle2 : 0 ≤ ⟪ts[i + m + 1].c - ts[i + m].c, y - x⟫ :=
        List.pairwise_iff_getElem.mp h.pairwise_disk_mono (i + m) (i + m + 1) hprev hm (by omega)
      have hsplit : ts[i + m + 1].c - ts[i].c =
          (ts[i + m + 1].c - ts[i + m].c) + (ts[i + m].c - ts[i].c) := by abel
      have hzero' : ⟪ts[i + m + 1].c - ts[i].c, y - x⟫ = 0 := hzero
      rw [hsplit, inner_add_left] at hzero'
      have hz1 : ⟪ts[i + m].c - ts[i].c, y - x⟫ = 0 := by linarith
      have hz2 : ⟪ts[i + m + 1].c - ts[i + m].c, y - x⟫ = 0 := by linarith
      have hc1 : ts[i + m].c = ts[i].c := ihm hprev hz1
      rcases hget_chain (i + m) hm with hpos | heq_adj
      · linarith
      · exact heq_adj.symm.trans hc1
  have hcast : ∀ p q : ℕ, (hp : p < ts.length) → (hq : q < ts.length) → p = q →
      ts[p]'hp = ts[q]'hq := fun _ _ _ _ hpq => by subst hpq; rfl
  have heq_idx : i + (j - i) = j := by omega
  have hjm : i + (j - i) < ts.length := by omega
  have heq_el : ts[i + (j - i)]'hjm = ts[j]'hj := hcast _ _ hjm hj heq_idx
  have hz_m : ⟪(ts[i + (j - i)]'hjm).c - ts[i].c, y - x⟫ = 0 := by rwa [heq_el]
  have hres := hblock_step (j - i) hjm hz_m
  rwa [heq_el] at hres

/-! ## Section 5: 完备无遗漏定理（严格空隙内无其他穿越边） -/

/-- 若 `z` 严格落在空圆三角形 `△(a, b, w)` 内部，则 `T` 中不存在穿越 `z` 的边。 -/
private theorem no_edge_through_empty_triangle_interior {T : Mesh} {c a b w z : P}
    (eab : T.edge a b) (eaw : T.edge a w) (ebw : T.edge b w)
    (ht : 0 < turn a b w)
    (hcab : dist c a = dist c b) (hcaw : dist c w = dist c a)
    (hemp : ∀ r ∈ T.sites, dist c a ≤ dist c r)
    (hz_ab : 0 < turn a b z) (hz_bw : 0 < turn b w z) (hz_wa : 0 < turn w a z)
    {p q : P} (epq : T.edge p q) (hpzq : Inside p z q) : False := by
  have haS : a ∈ T.sites := (T.ends eab).1
  have hbS : b ∈ T.sites := (T.ends eab).2.1
  have hwS : w ∈ T.sites := (T.ends eaw).2.1
  -- 辅助：证明 p 不能在闭三角形外部，也不能在除顶点外的闭三角形内
  have hmem_vert : ∀ u v : P, T.edge u v → Inside u z v → u = a ∨ u = b ∨ u = w := by
    intro u v euv huzv
    have huS : u ∈ T.sites := (T.ends euv).1
    by_contra hnot
    push Not at hnot
    -- 若 u 落在闭三角形内（三个 turn ≥ 0）且不等于三个顶点，则严格在空圆内部，矛盾 hemp
    by_cases hin : 0 ≤ turn a b u ∧ 0 ≤ turn b w u ∧ 0 ≤ turn w a u
    · obtain ⟨h1, h2, h3⟩ := hin
      have hpos_any : 0 < turn b w u ∨ 0 < turn w a u := by
        by_contra h0; push Not at h0
        have hb0 : turn b w u = 0 := le_antisymm h0.1 h2
        have ha0 : turn w a u = 0 := le_antisymm h0.2 h3
        have hsum : turn a b u + turn b w u + turn w a u = turn a b w := by unfold turn; ring
        have hpos_ab : 0 < turn a b u := by linarith
        -- 由重心坐标得 u = w
        have hden : turn a b w ≠ 0 := ht.ne'
        have hu_eq : u = w := by
          apply PiLp.ext; intro i
          have hg : turn a b w * u i = turn b w u * a i + turn w a u * b i + turn a b u * w i := by
            fin_cases i <;> simp [turn] <;> ring
          rw [hb0, ha0] at hg
          have : turn a b u = turn a b w := by linarith
          rw [this] at hg
          nlinarith
        exact hnot.2.2 hu_eq
      have hpow_neg : dist c u ^ 2 - dist c a ^ 2 < 0 := by
        rcases eq_or_lt_of_le h1 with hab0 | hab_pos
        · -- u 在边 a b 的内部（因为 h1 = 0 且 h2, h3 ≥ 0）
          have hbw_pos : 0 < turn b w u := by
            by_contra h0; push Not at h0
            have hb0 : turn b w u = 0 := le_antisymm h0 h2
            have hsum : turn a b u + turn b w u + turn w a u = turn a b w := by unfold turn; ring
            have hu_eq : u = b := by
              apply PiLp.ext; intro i
              have hg : turn a b w * u i = turn b w u * a i + turn w a u * b i + turn a b u * w i := by
                fin_cases i <;> simp [turn] <;> ring
              rw [← hab0, hb0] at hg
              have : turn w a u = turn a b w := by linarith
              rw [this] at hg; nlinarith
            exact hnot.2.1 hu_eq
          have hwa_pos : 0 < turn w a u := by
            by_contra h0; push Not at h0
            have ha0 : turn w a u = 0 := le_antisymm h0 h3
            have hsum : turn a b u + turn b w u + turn w a u = turn a b w := by unfold turn; ring
            have hu_eq : u = a := by
              apply PiLp.ext; intro i
              have hg : turn a b w * u i = turn b w u * a i + turn w a u * b i + turn a b u * w i := by
                fin_cases i <;> simp [turn] <;> ring
              rw [← hab0, ha0] at hg
              have : turn b w u = turn a b w := by linarith
              rw [this] at hg; nlinarith
            exact hnot.1 hu_eq
          let α : ℝ := turn w a u / turn a b w
          have hα0 : 0 < α := div_pos hwa_pos ht
          have hα1 : α < 1 := (div_lt_one ht).mpr (by
            have hsum : turn a b u + turn b w u + turn w a u = turn a b w := by unfold turn; ring
            linarith)
          have hu_eq : u = along a b α := by
            apply PiLp.ext; intro i
            simp only [along, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, α]
            apply mul_left_cancel₀ ht.ne'
            have hmul := mul_div_cancel₀ (turn w a u) ht.ne'
            have hsum : turn a b u + turn b w u + turn w a u = turn a b w := by unfold turn; ring
            have hg : turn a b w * u i = turn b w u * a i + turn w a u * b i + turn a b u * w i := by
              fin_cases i <;> simp [turn] <;> ring
            rw [← hab0] at hg
            have h1sub : turn a b w * (1 - turn w a u / turn a b w) = turn b w u := by linarith
            calc turn a b w * u i = turn b w u * a i + turn w a u * b i := by linarith
              _ = turn a b w * ((1 - turn w a u / turn a b w) * a i +
                    turn w a u / turn a b w * b i) := by
                    linear_combination -a i * h1sub - b i * hmul
          have hv := variance a b c α
          rw [← hu_eq, ← hcab] at hv
          have hab_ne : a ≠ b := (T.ends eab).2.2
          have hp : 0 < α * (1 - α) * dist a b ^ 2 :=
            mul_pos (mul_pos hα0 (sub_pos.mpr hα1)) (pow_pos (dist_pos.mpr hab_ne) 2)
          linarith
        · -- 一般情况：la, lb, lw ≥ 0 且 lw > 0 且至少 la > 0 或 lb > 0
          let Δ : ℝ := turn a b w
          let la : ℝ := turn b w u / Δ
          let lb : ℝ := turn w a u / Δ
          let lw : ℝ := turn a b u / Δ
          have hsum_l : la + lb + lw = 1 := by
            dsimp [la, lb, lw, Δ]; field_simp [ht.ne']; unfold turn; ring
          have hu_bary : u = la • a + lb • b + lw • w := by
            apply PiLp.ext; intro i
            have h1m := mul_div_cancel₀ (turn b w u) ht.ne'
            have h2m := mul_div_cancel₀ (turn w a u) ht.ne'
            have h3m := mul_div_cancel₀ (turn a b u) ht.ne'
            have hcomb : Δ * (la * a i + lb * b i + lw * w i) = Δ * u i := by
              calc Δ * (la * a i + lb * b i + lw * w i)
                  = (Δ * la) * a i + (Δ * lb) * b i + (Δ * lw) * w i := by ring
                _ = turn b w u * a i + turn w a u * b i + turn a b u * w i := by
                      rw [show Δ * la = turn b w u from h1m,
                          show Δ * lb = turn w a u from h2m,
                          show Δ * lw = turn a b u from h3m]
                _ = Δ * u i := by
                      dsimp [Δ]; fin_cases i <;> simp [turn] <;> ring
            simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
              (mul_left_cancel₀ ht.ne' hcomb).symm
          have hid : -(dist c u ^ 2 - dist c a ^ 2) =
              la * lb * dist a b ^ 2 + lb * lw * dist b w ^ 2 + lw * la * dist w a ^ 2 := by
            have hca2 : dist c b ^ 2 = dist c a ^ 2 := congrArg (· ^ 2) hcab.symm
            have hcw2 : dist c w ^ 2 = dist c a ^ 2 := congrArg (· ^ 2) hcaw
            have hpow : (la * (dist c a ^ 2 - dist c a ^ 2) +
                lb * (dist c b ^ 2 - dist c a ^ 2) +
                lw * (dist c w ^ 2 - dist c a ^ 2)) -
                (dist c u ^ 2 - dist c a ^ 2) =
                la * lb * dist a b ^ 2 + lb * lw * dist b w ^ 2 + lw * la * dist w a ^ 2 := by
              rw [hu_bary]
              simp only [Lean13B.dist_sq_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              have : la = 1 - lb - lw := by linarith
              rw [this]; ring
            rw [hca2, hcw2] at hpow
            simpa only [sub_self, mul_zero, zero_add, zero_sub] using hpow
          have hla_nn : 0 ≤ la := div_nonneg h2 ht.le
          have hlb_nn : 0 ≤ lb := div_nonneg h3 ht.le
          have hlw_pos : 0 < lw := div_pos hab_pos ht
          have ht1 : 0 ≤ la * lb * dist a b ^ 2 := mul_nonneg (mul_nonneg hla_nn hlb_nn) (sq_nonneg _)
          have ht2 : 0 ≤ lb * lw * dist b w ^ 2 := mul_nonneg (mul_nonneg hlb_nn hlw_pos.le) (sq_nonneg _)
          have ht3 : 0 ≤ lw * la * dist w a ^ 2 := mul_nonneg (mul_nonneg hlw_pos.le hla_nn) (sq_nonneg _)
          rcases hpos_any with hbw_p | hwa_p
          · have h3p : 0 < lw * la * dist w a ^ 2 :=
              mul_pos (mul_pos hlw_pos (div_pos hbw_p ht)) (pow_pos (dist_pos.mpr (T.ends eaw).2.2.symm) 2)
            linarith
          · have h2p : 0 < lb * lw * dist b w ^ 2 :=
              mul_pos (mul_pos (div_pos hwa_p ht) hlw_pos) (pow_pos (dist_pos.mpr (T.ends ebw).2.2) 2)
            linarith
      have hge : 0 ≤ dist c u ^ 2 - dist c a ^ 2 :=
        sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg (hemp u huS) 2)
      linarith
    · -- u 在闭三角形外部：至少有一个 turn < 0；沿 z → u 首次触及边界必矛盾 T.plane 或 T.clear！
      let rfn : P → P → ℝ := fun s₁ s₂ =>
        if turn s₁ s₂ u < 0 then turn s₁ s₂ z / (turn s₁ s₂ z - turn s₁ s₂ u) else 1
      let α : ℝ := min (rfn a b) (min (rfn b w) (rfn w a))
      have hr_pos : ∀ s₁ s₂, 0 < turn s₁ s₂ z → 0 < rfn s₁ s₂ := by
        intro s₁ s₂ hzs
        dsimp [rfn]; split_ifs with hlt
        · exact div_pos hzs (by linarith)
        · exact one_pos
      have hr_lt1 : ∀ s₁ s₂, 0 < turn s₁ s₂ z → turn s₁ s₂ u < 0 → rfn s₁ s₂ < 1 := by
        intro s₁ s₂ hzs hlt
        dsimp [rfn]; rw [ite_eq_left hlt]
        exact (div_lt_one (by linarith)).mpr (by linarith)
      have hα_pos : 0 < α := lt_min (hr_pos a b hz_ab) (lt_min (hr_pos b w hz_bw) (hr_pos w a hz_wa))
      have hα_lt1 : α < 1 := by
        by_contra hge; push Not at hge
        apply hin
        refine ⟨?_, ?_, ?_⟩
        · by_contra hlt; push Not at hlt
          have : α < 1 := lt_of_le_of_lt (min_le_left _ _) (hr_lt1 a b hz_ab hlt)
          linarith
        · by_contra hlt; push Not at hlt
          have : α < 1 := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (hr_lt1 b w hz_bw hlt)
          linarith
        · by_contra hlt; push Not at hlt
          have : α < 1 := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (hr_lt1 w a hz_wa hlt)
          linarith
      let r : P := along z u α
      have hr_in_uv : Inside u r v := by
        obtain ⟨sz, hsz0, hsz1, hzs⟩ := param huzv
        have hzu_ne : z ≠ u := huzv.1
        have hz_in_uv : Inside z r u := inside_at hzu_ne hα_pos hα_lt1
        obtain ⟨t1, ht10, ht11, ht1eq⟩ := param hz_in_uv
        have hlin : r = along u v ((1 - t1) * sz) := by
          rw [ht1eq, hzs]; unfold along; module
        exact hlin ▸ inside_at (T.ends euv).2.2 (mul_pos (sub_pos.mpr ht11) hsz0) (by nlinarith)
      have hturn_nn : ∀ s₁ s₂, 0 < turn s₁ s₂ z → α ≤ rfn s₁ s₂ → 0 ≤ turn s₁ s₂ r := by
        intro s₁ s₂ hzs hle
        rw [show r = along z u α from rfl, Lean13B.turn_along]
        by_cases hlt : turn s₁ s₂ u < 0
        · dsimp [rfn] at hle; rw [ite_eq_left hlt] at hle
          have hmul : α * (turn s₁ s₂ z - turn s₁ s₂ u) ≤ turn s₁ s₂ z :=
            (le_div_iff₀ (by linarith)).mp hle
          linarith
        · push Not at hlt; nlinarith
      have hr_ab_nn : 0 ≤ turn a b r := hturn_nn a b hz_ab (min_le_left _ _)
      have hr_bw_nn : 0 ≤ turn b w r := hturn_nn b w hz_bw (le_trans (min_le_right _ _) (min_le_left _ _))
      have hr_wa_nn : 0 ≤ turn w a r := hturn_nn w a hz_wa (le_trans (min_le_right _ _) (min_le_right _ _))
      have hturn_eq0 : ∀ s₁ s₂, 0 < turn s₁ s₂ z → α = rfn s₁ s₂ → turn s₁ s₂ r = 0 := by
        intro s₁ s₂ hzs heq
        have hlt : turn s₁ s₂ u < 0 := by
          by_contra hnn; push Not at hnn
          dsimp [rfn] at heq; rw [ite_eq_right (not_lt.mpr hnn)] at heq; linarith
        rw [show r = along z u α from rfl, Lean13B.turn_along, heq]
        dsimp [rfn]; rw [ite_eq_left hlt]
        have hd : turn s₁ s₂ z - turn s₁ s₂ u ≠ 0 := by linarith
        field_simp [hd]; ring
      -- 辅助：若某条边 turn = 0 且另外两条 ≥ 0，则 r 必等于该边某端点或严格在其内部
      have hbad_on_side : ∀ s₁ s₂ s₃ : P,
          T.edge s₁ s₂ → 0 < turn s₁ s₂ s₃ → 0 < turn s₁ s₂ z →
          turn s₁ s₂ r = 0 → 0 ≤ turn s₂ s₃ r → 0 ≤ turn s₃ s₁ r → False := by
        intro s₁ s₂ s₃ es htri hzs_pos h0 h1 h2
        have hs1S : s₁ ∈ T.sites := (T.ends es).1
        have hs2S : s₂ ∈ T.sites := (T.ends es).2.1
        have hsum : turn s₁ s₂ r + turn s₂ s₃ r + turn s₃ s₁ r = turn s₁ s₂ s₃ := by unfold turn; ring
        by_cases h10 : turn s₂ s₃ r = 0
        · have hr_eq : r = s₂ := by
            apply PiLp.ext; intro i
            have hg : turn s₁ s₂ s₃ * r i = turn s₂ s₃ r * s₁ i + turn s₃ s₁ r * s₂ i + turn s₁ s₂ r * s₃ i := by
              fin_cases i <;> simp [turn] <;> ring
            rw [h0, h10] at hg
            have : turn s₃ s₁ r = turn s₁ s₂ s₃ := by linarith
            rw [this] at hg; nlinarith
          exact T.clear euv s₂ hs2S (hr_eq ▸ hr_in_uv)
        · by_cases h20 : turn s₃ s₁ r = 0
          · have hr_eq : r = s₁ := by
              apply PiLp.ext; intro i
              have hg : turn s₁ s₂ s₃ * r i = turn s₂ s₃ r * s₁ i + turn s₃ s₁ r * s₂ i + turn s₁ s₂ r * s₃ i := by
                fin_cases i <;> simp [turn] <;> ring
              rw [h0, h20] at hg
              have : turn s₂ s₃ r = turn s₁ s₂ s₃ := by linarith
              rw [this] at hg; nlinarith
            exact T.clear euv s₁ hs1S (hr_eq ▸ hr_in_uv)
          · have h1p : 0 < turn s₂ s₃ r := lt_of_le_of_ne h1 (Ne.symm h10)
            have h2p : 0 < turn s₃ s₁ r := lt_of_le_of_ne h2 (Ne.symm h20)
            let β : ℝ := turn s₃ s₁ r / turn s₁ s₂ s₃
            have hβ0 : 0 < β := div_pos h2p htri
            have hβ1 : β < 1 := (div_lt_one htri).mpr (by linarith)
            have hr_eq : r = along s₁ s₂ β := by
              apply PiLp.ext; intro i
              simp only [along, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, β]
              apply mul_left_cancel₀ htri.ne'
              have hmul := mul_div_cancel₀ (turn s₃ s₁ r) htri.ne'
              have hg : turn s₁ s₂ s₃ * r i = turn s₂ s₃ r * s₁ i + turn s₃ s₁ r * s₂ i + turn s₁ s₂ r * s₃ i := by
                fin_cases i <;> simp [turn] <;> ring
              rw [h0] at hg
              have h1sub : turn s₁ s₂ s₃ * (1 - turn s₃ s₁ r / turn s₁ s₂ s₃) = turn s₂ s₃ r := by linarith
              calc turn s₁ s₂ s₃ * r i = turn s₂ s₃ r * s₁ i + turn s₃ s₁ r * s₂ i := by linarith
                _ = turn s₁ s₂ s₃ * ((1 - turn s₃ s₁ r / turn s₁ s₂ s₃) * s₁ i +
                      turn s₃ s₁ r / turn s₁ s₂ s₃ * s₂ i) := by
                    linear_combination -s₁ i * h1sub - s₂ i * hmul
            have hr_side : Inside s₁ r s₂ := hr_eq ▸ inside_at (T.ends es).2.2 hβ0 hβ1
            have hzu_0 : turn s₁ s₂ z = 0 := by
              rcases T.plane euv es r hr_in_uv hr_side with ⟨h_1, h_2⟩ | ⟨h_1, h_2⟩
              · rw [← h_1, ← h_2]; exact turn_eq_zero_of_inside huzv
              · rw [← h_2, ← h_1, Lean13B.turn_swap]; linarith [turn_eq_zero_of_inside huzv]
            linarith
      rcases min_choice (rfn a b) (min (rfn b w) (rfn w a)) with hα1 | hα2
      · exact hbad_on_side a b w eab ht hz_ab (hturn_eq0 a b hz_ab hα1) hr_bw_nn hr_wa_nn
      · rcases min_choice (rfn b w) (rfn w a) with hβ1 | hβ2
        · have ht_bw : 0 < turn b w a := by rw [Lean13B.turn_cyclic b w a]; exact ht
          exact hbad_on_side b w a ebw ht_bw hz_bw (hturn_eq0 b w hz_bw (hα2.trans hβ1)) hr_wa_nn hr_ab_nn
        · have ht_wa : 0 < turn w a b := by rw [← Lean13B.turn_cyclic a b w]; exact ht
          exact hbad_on_side w a b (T.symm eaw) ht_wa hz_wa (hturn_eq0 w a hz_wa (hα2.trans hβ2)) hr_ab_nn hr_bw_nn
  have hp_v := hmem_vert p q epq hpzq
  have hq_v := hmem_vert q p (T.symm epq) (inside_symm_ends hpzq)
  have h0 : turn p q z = 0 := turn_eq_zero_of_inside hpzq
  rcases hp_v with rfl | rfl | rfl <;> rcases hq_v with rfl | rfl | rfl
  · exact (T.ends epq).2.2 rfl
  · linarith
  · rw [Lean13B.turn_swap] at h0; linarith
  · rw [Lean13B.turn_swap] at h0; linarith
  · exact (T.ends epq).2.2 rfl
  · linarith
  · linarith
  · rw [Lean13B.turn_swap] at h0; linarith
  · exact (T.ends epq).2.2 rfl

/-- 在严格间隙 `(t₀, t₁)` 内，线段 `x → y` 上的点严格落在 `τ` 对应的空圆三角形内部，
从而不存在任何网格边在 `(t₀, t₁)` 内穿越 `x → y`。 -/
private theorem no_edge_in_step_gap {T : Mesh} {x y : P}
    (τ : CrossTri T x y) {a' b' : P}
    (hnext : (a' = τ.a ∧ b' = τ.w) ∨ (a' = τ.w ∧ b' = τ.b))
    (hcuts' : Cuts x y a' b')
    (_hinc : τ.param < crossParam x y a' b')
    {p q : P} (epq : T.edge p q) {s : ℝ}
    (hs_lo : τ.param < s) (hs_hi : s < crossParam x y a' b')
    (hz : Inside p (along x y s) q) : False := by
  let t₀ := τ.param
  let t₁ := crossParam x y a' b'
  let α : ℝ := (s - t₀) / (t₁ - t₀)
  have hα0 : 0 < α := div_pos (by linarith) (by linarith)
  have hα1 : α < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hzeq : along x y s = along (along x y t₀) (along x y t₁) α := by
    unfold along; apply PiLp.ext; intro i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, α]
    have hd : t₁ - t₀ ≠ 0 := by linarith
    field_simp [hd]; ring
  obtain ⟨u₀, hu₀0, hu₀1, hz₀⟩ := param τ.param_spec.2.2
  obtain ⟨u₁, hu₁0, hu₁1, hz₁⟩ := param (cuts_inter_at_crossParam hcuts').2.2
  have hself : ∀ u v : P, turn u v u = 0 ∧ turn u v v = 0 := fun u v =>
    ⟨by unfold turn; ring, by unfold turn; ring⟩
  have hz_ab : 0 < turn τ.a τ.b (along x y s) := by
    rw [hzeq, Lean13B.turn_along]
    have h0 : turn τ.a τ.b (along x y t₀) = 0 := by rw [hz₀]; exact Lean13B.turn_self_along _ _ _
    have h1 : 0 < turn τ.a τ.b (along x y t₁) := by
      rw [hz₁, Lean13B.turn_along]
      rcases hnext with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb, (hself τ.a τ.b).1]; nlinarith [τ.turn_pos]
      · rw [ha, hb, (hself τ.a τ.b).2]; nlinarith [τ.turn_pos]
    rw [h0]; nlinarith
  have hz_bw : 0 < turn τ.b τ.w (along x y s) := by
    rw [hzeq, Lean13B.turn_along]
    have h0 : 0 < turn τ.b τ.w (along x y t₀) := by
      rw [hz₀, Lean13B.turn_along, (hself τ.b τ.w).1]
      have : turn τ.b τ.w τ.a = turn τ.a τ.b τ.w := Lean13B.turn_cyclic τ.b τ.w τ.a
      rw [this]; nlinarith [τ.turn_pos]
    have h1 : 0 ≤ turn τ.b τ.w (along x y t₁) := by
      rw [hz₁, Lean13B.turn_along]
      rcases hnext with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb, (hself τ.b τ.w).2]
        have : turn τ.b τ.w τ.a = turn τ.a τ.b τ.w := Lean13B.turn_cyclic τ.b τ.w τ.a
        rw [this]; nlinarith [τ.turn_pos]
      · rw [ha, hb, (hself τ.b τ.w).2, (hself τ.b τ.w).1]; linarith
    nlinarith
  have hz_wa : 0 < turn τ.w τ.a (along x y s) := by
    rw [hzeq, Lean13B.turn_along]
    have h0 : 0 < turn τ.w τ.a (along x y t₀) := by
      rw [hz₀, Lean13B.turn_along, (hself τ.w τ.a).2]
      have : turn τ.w τ.a τ.b = turn τ.a τ.b τ.w := (Lean13B.turn_cyclic τ.a τ.b τ.w).symm
      rw [this]; nlinarith [τ.turn_pos]
    have h1 : 0 ≤ turn τ.w τ.a (along x y t₁) := by
      rw [hz₁, Lean13B.turn_along]
      rcases hnext with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb, (hself τ.w τ.a).2, (hself τ.w τ.a).1]; linarith
      · rw [ha, hb, (hself τ.w τ.a).1]
        have : turn τ.w τ.a τ.b = turn τ.a τ.b τ.w := (Lean13B.turn_cyclic τ.a τ.b τ.w).symm
        rw [this]; nlinarith [τ.turn_pos]
    nlinarith
  exact no_edge_through_empty_triangle_interior τ.edge_ab τ.edge_aw τ.edge_bw
    τ.turn_pos τ.dist_ab τ.dist_aw τ.empty hz_ab hz_bw hz_wa epq hz

private theorem no_edge_in_last_gap {T : Mesh} {x y : P}
    (τ : CrossTri T x y) (hy : τ.w = y)
    {p q : P} (epq : T.edge p q) {s : ℝ}
    (hs_lo : τ.param < s) (hs_hi : s < 1)
    (hz : Inside p (along x y s) q) : False := by
  let t₀ := τ.param
  let α : ℝ := (s - t₀) / (1 - t₀)
  have hα0 : 0 < α := div_pos (by linarith) (by linarith)
  have hα1 : α < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hzeq : along x y s = along (along x y t₀) τ.w α := by
    rw [hy]; unfold along; apply PiLp.ext; intro i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, α]
    have hd : 1 - t₀ ≠ 0 := by linarith
    field_simp [hd]; ring
  obtain ⟨u₀, hu₀0, hu₀1, hz₀⟩ := param τ.param_spec.2.2
  have hself : ∀ u v : P, turn u v u = 0 ∧ turn u v v = 0 := fun u v =>
    ⟨by unfold turn; ring, by unfold turn; ring⟩
  have hz_ab : 0 < turn τ.a τ.b (along x y s) := by
    rw [hzeq, Lean13B.turn_along]
    have h0 : turn τ.a τ.b (along x y t₀) = 0 := by rw [hz₀]; exact Lean13B.turn_self_along _ _ _
    rw [h0]; nlinarith [τ.turn_pos]
  have hz_bw : 0 < turn τ.b τ.w (along x y s) := by
    rw [hzeq, Lean13B.turn_along, (hself τ.b τ.w).2]
    have h0 : 0 < turn τ.b τ.w (along x y t₀) := by
      rw [hz₀, Lean13B.turn_along, (hself τ.b τ.w).1]
      have : turn τ.b τ.w τ.a = turn τ.a τ.b τ.w := Lean13B.turn_cyclic τ.b τ.w τ.a
      rw [this]; nlinarith [τ.turn_pos]
    nlinarith
  have hz_wa : 0 < turn τ.w τ.a (along x y s) := by
    rw [hzeq, Lean13B.turn_along, (hself τ.w τ.a).1]
    have h0 : 0 < turn τ.w τ.a (along x y t₀) := by
      rw [hz₀, Lean13B.turn_along, (hself τ.w τ.a).2]
      have : turn τ.w τ.a τ.b = turn τ.a τ.b τ.w := (Lean13B.turn_cyclic τ.a τ.b τ.w).symm
      rw [this]; nlinarith [τ.turn_pos]
    nlinarith
  exact no_edge_through_empty_triangle_interior τ.edge_ab τ.edge_aw τ.edge_bw
    τ.turn_pos τ.dist_ab τ.dist_aw τ.empty hz_ab hz_bw hz_wa epq hz

/-- **核心定理 4（链的完备无遗漏性）**：
对任意 `IsCrossChain T x y ts a b`，凡是参数 `s ∈ [crossParam x y a b, 1)` 且穿越 `xy` 的边
`T.edge p q`，必然恰好出现在 `ts` 中（同向或反向）且 `s = τ.param`。 -/
theorem IsCrossChain.complete_from {T : Mesh} {x y a b : P} {ts : List (CrossTri T x y)}
    (h : IsCrossChain T x y ts a b)
    {p q : P} (epq : T.edge p q) {s : ℝ}
    (hs_ge : crossParam x y a b ≤ s) (hs_lt : s < 1)
    (hz : Inside p (along x y s) q) :
    ∃ τ ∈ ts, ((p = τ.a ∧ q = τ.b) ∨ (p = τ.b ∧ q = τ.a)) ∧ s = τ.param := by
  induction h with
  | single τ hy =>
    rcases eq_or_lt_of_le hs_ge with heq | hgt
    · have hz0 : Inside τ.a (along x y s) τ.b := heq ▸ τ.param_spec.2.2
      rcases T.plane epq τ.edge_ab (along x y s) hz hz0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨τ, by simp, Or.inl ⟨h1, h2⟩, heq.symm⟩
      · exact ⟨τ, by simp, Or.inr ⟨h1, h2⟩, heq.symm⟩
    · exfalso; exact no_edge_in_last_gap τ hy epq hgt hs_lt hz
  | @cons τ a' b' rest hnext hcuts' hinc hrest ih =>
    rcases eq_or_lt_of_le hs_ge with heq | hgt
    · have hz0 : Inside τ.a (along x y s) τ.b := heq ▸ τ.param_spec.2.2
      rcases T.plane epq τ.edge_ab (along x y s) hz hz0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨τ, by simp, Or.inl ⟨h1, h2⟩, heq.symm⟩
      · exact ⟨τ, by simp, Or.inr ⟨h1, h2⟩, heq.symm⟩
    · by_cases hlt_next : s < crossParam x y a' b'
      · exfalso; exact no_edge_in_step_gap τ hnext hcuts' hinc epq hgt hlt_next hz
      · obtain ⟨σ, hσ_mem, hpair, hs_eq⟩ := ih (not_lt.mp hlt_next)
        exact ⟨σ, List.mem_cons_of_mem τ hσ_mem, hpair, hs_eq⟩

/-! ## Section 6: 总装配定理与 `DT.counterexample` 衔接 -/

/-- **Lean16K 总装配定理**：
给定任意 `T : Mesh`、`hx, hy ∈ T.sites`、`Clear T.sites x y`、`¬ T.edge x y` 与 `Crossed T x y`：
1. 存在最先穿越边 `T.edge a₀ b₀`（`Cuts x y a₀ b₀`，交点参数 `t₀ ∈ (0,1)` 极小）；
2. 从起点 `x` 到 `(a₀, b₀)` 的三角形 `△ x a₀ b₀` 与起点相邻（`T.edge x a₀ ∧ T.edge x b₀`）且共前侧极大空圆 `c₀`；
3. 存在从 `(a₀, b₀)` 出发、逐步经真实空圆三角形推进至终点 `y` 的有限有序链 `ts`（不假设 `y` 已在圆链中）；
4. 链上穿越边互不重复且交点参数严格递增；
5. 空圆心投影沿查询方向弱单调推进，且相邻圆心要么严格推进要么重合；
6. 链包含 `T` 中穿越 `xy` 的**全部**边（完备无遗漏）。 -/
theorem full_ordered_chain_of_crossed {T : Mesh} {x y : P}
    (hx : x ∈ T.sites) (hy : y ∈ T.sites) (hclear : Clear T.sites x y) (hno : ¬ T.edge x y)
    (hcross : Crossed T x y) :
    ∃ (c₀ a₀ b₀ : P) (ts : List (CrossTri T x y)),
      T.edge a₀ b₀ ∧ Cuts x y a₀ b₀ ∧
      0 < crossParam x y a₀ b₀ ∧ crossParam x y a₀ b₀ < 1 ∧
      Inside a₀ (along x y (crossParam x y a₀ b₀)) b₀ ∧
      (∀ p q : P, T.edge p q → ∀ s : ℝ, 0 < s → s < 1 →
        Inside p (along x y s) q → crossParam x y a₀ b₀ ≤ s) ∧
      T.edge x a₀ ∧ T.edge x b₀ ∧
      dist c₀ x = dist c₀ a₀ ∧ dist c₀ a₀ = dist c₀ b₀ ∧
      (∀ z ∈ T.sites, dist c₀ x ≤ dist c₀ z) ∧
      IsCrossChain T x y ts a₀ b₀ ∧
      (∃ τ : CrossTri T x y, ts.getLast? = some τ ∧ τ.w = y ∧ T.edge τ.a y ∧ T.edge τ.b y) ∧
      ts.Pairwise (fun τ₁ τ₂ => τ₁.param < τ₂.param) ∧
      ts.Pairwise (fun τ₁ τ₂ => 0 ≤ ⟪τ₂.c - τ₁.c, y - x⟫) ∧
      ts.IsChain (fun τ₁ τ₂ => 0 < ⟪τ₂.c - τ₁.c, y - x⟫ ∨ τ₁.c = τ₂.c) ∧
      (∀ p q : P, T.edge p q → ∀ s : ℝ, 0 < s → s < 1 →
        Inside p (along x y s) q →
        ∃ τ ∈ ts, ((p = τ.a ∧ q = τ.b) ∨ (p = τ.b ∧ q = τ.a)) ∧ s = τ.param) := by
  obtain ⟨c₀, a₀, b₀, e₀, hcuts₀, ht0, ht1, hz0, hfirst, hxa, hxb, hcx, hcab, hc_emp⟩ :=
    exists_start_triangle hx hy hclear hno hcross
  obtain ⟨ts, hchain⟩ := exists_crossChain_from_edge hy hclear e₀ hcuts₀
  refine ⟨c₀, a₀, b₀, ts, e₀, hcuts₀, ht0, ht1, hz0, hfirst,
    hxa, hxb, hcx, hcab, hc_emp, hchain,
    hchain.last_hits_target, hchain.pairwise_param_lt,
    hchain.pairwise_disk_mono, hchain.isChain_disk_step, ?_⟩
  intro p q epq s hs0 hs1 hz
  exact hchain.complete_from epq (hfirst p q epq s hs0 hs1 hz) hs1 hz

/-- **与 `DT.counterexample` 衔接**：对任意 `1 ≤ U` 与 `¬ Universal U`，
极小反例 `(T, x, y)` 直接拥有最先穿越边、起点邻接空圆三角形以及完备的有限有序三角推进链。 -/
theorem ordered_chain_of_not_universal {U : ℝ} (hu : 1 ≤ U) (bad : ¬ Universal U) :
    ∃ (T : Mesh) (x y c₀ a₀ b₀ : P) (ts : List (CrossTri T x y)),
      x ∈ T.sites ∧ y ∈ T.sites ∧ x ≠ y ∧ ¬ Short T U x y ∧
      T.edge x a₀ ∧ T.edge x b₀ ∧
      dist c₀ x = dist c₀ a₀ ∧ dist c₀ a₀ = dist c₀ b₀ ∧
      (∀ z ∈ T.sites, dist c₀ x ≤ dist c₀ z) ∧
      IsCrossChain T x y ts a₀ b₀ ∧
      (∃ τ : CrossTri T x y, ts.getLast? = some τ ∧ τ.w = y ∧ T.edge τ.a y ∧ T.edge τ.b y) ∧
      ts.Pairwise (fun τ₁ τ₂ => τ₁.param < τ₂.param) ∧
      ts.Pairwise (fun τ₁ τ₂ => 0 ≤ ⟪τ₂.c - τ₁.c, y - x⟫) := by
  obtain ⟨T, x, hx, y, hy, hne, hclear, hno, hcross, hbad⟩ := counterexample hu bad
  obtain ⟨c₀, a₀, b₀, ts, _, _, _, _, _, _, hxa, hxb, hcx, hcab, hc_emp,
    hchain, hlast, hpw_t, hpw_c, _, _⟩ :=
    full_ordered_chain_of_crossed hx hy hclear hno hcross
  exact ⟨T, x, y, c₀, a₀, b₀, ts, hx, hy, hne, hbad,
    hxa, hxb, hcx, hcab, hc_emp, hchain, hlast, hpw_t, hpw_c⟩

/-! ## Section 7: 共圆四点退化验证（对接 `SpokeApprox.quadCircleSample`） -/

/-- 在任意 4 点共圆四边形 `quadCircleSample F a` 中，无论采用哪条对角线（不指定对角线），
若对角线 `p0 p2` 被 `p1 p3` 穿越，则 `full_ordered_chain_of_crossed` 给出的起点邻接三角形
与终点三角形全部共圆于 `F.center`（长度 1 的共圆块推进实例）。 -/
theorem cocircular_quad_chain_example (F : CircleChart) (a : Fin 4) :
    let C := quadCircleSample F a
    let T := C.toMesh
    let i0 : Fin C.m := ⟨0, by change 0 < 4; decide⟩
    let i2 : Fin C.m := ⟨2, by change 2 < 4; decide⟩
    let p0 := C.pt i0; let p2 := C.pt i2
    Clear T.sites p0 p2 → ¬ T.edge p0 p2 → Crossed T p0 p2 →
    ∃ (c₀ a₀ b₀ : P) (ts : List (CrossTri T p0 p2)),
      T.edge p0 a₀ ∧ T.edge p0 b₀ ∧
      IsCrossChain T p0 p2 ts a₀ b₀ ∧
      (∀ τ ∈ ts, τ.c = F.center) ∧
      c₀ = F.center := by
  intro C T i0 i2 p0 p2 hclear hno hcross
  obtain ⟨c₀, a₀, b₀, ts, e₀, hcuts₀, _, _, _, _, hxa, hxb, hcx, hcab, _,
    hchain, _, _, _, _, _⟩ :=
    full_ordered_chain_of_crossed (C.pt_mem_sites i0) (C.pt_mem_sites i2) hclear hno hcross
  -- 任何三条顶点不共线且都在 F 圆上的三角形外心必为 F.center
  have huniq_F : ∀ u v w : P,
      0 < turn u v w →
      dist F.center u = F.r → dist F.center v = F.r → dist F.center w = F.r →
      ∀ c : P, dist c u = dist c v → dist c w = dist c u → c = F.center := by
    intro u v w htw hu hv hw c hc1 hc2
    exact center_eq_of_noncollinear htw hc1 hc2 (hu.trans hv.symm) (hw.trans hu.symm)
  have hmem_F : ∀ p ∈ T.sites, dist F.center p = F.r := by
    intro p hp
    rcases (Finset.mem_image.mp hp) with ⟨i, _, rfl⟩
    exact C.dist_center_pt i
  have hc0_eq : c₀ = F.center := by
    have ht0 : 0 < turn b₀ a₀ p0 := by
      rw [Lean13B.turn_swap]; linarith [hcuts₀.2.2.1]
    exact huniq_F b₀ a₀ p0 ht0
      (hmem_F b₀ (T.ends e₀).2.1) (hmem_F a₀ (T.ends e₀).1) (C.dist_center_pt i0)
      c₀ hcab.symm (hcx.trans hcab)
  refine ⟨c₀, a₀, b₀, ts, hxa, hxb, hchain, ?_, hc0_eq⟩
  intro τ _
  exact huniq_F τ.a τ.b τ.w τ.turn_pos
    (hmem_F τ.a (T.ends τ.edge_ab).1) (hmem_F τ.b (T.ends τ.edge_ab).2.1)
    (hmem_F τ.w τ.w_mem) τ.c τ.dist_ab τ.dist_aw

/-! ## Section 8: `#print axioms` 审计 -/

#print axioms crossParam_symm
#print axioms cuts_inter_at_crossParam
#print axioms crossParam_unique
#print axioms exists_first_crossed_edge
#print axioms start_triangle_adjacent_to_source
#print axioms exists_start_triangle
#print axioms exists_crossChain_from_edge
#print axioms IsCrossChain.last_hits_target
#print axioms IsCrossChain.pairwise_param_lt
#print axioms IsCrossChain.nodup_edges
#print axioms IsCrossChain.all_disk_proj_between
#print axioms step_disk_strict_or_eq
#print axioms IsCrossChain.isChain_disk_step
#print axioms IsCrossChain.pairwise_disk_mono
#print axioms IsCrossChain.cocircular_block
#print axioms IsCrossChain.complete_from
#print axioms full_ordered_chain_of_crossed
#print axioms ordered_chain_of_not_universal
#print axioms cocircular_quad_chain_example

end
end Lean16K
end DT
