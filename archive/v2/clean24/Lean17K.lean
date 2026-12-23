import Lean16K
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Lean17K: 沿穿越边的有限有序三角形序列、精确终止步数、末端邻接与共线处理范围

独立命名空间 `DT.Lean17K`，基于 `DT.Lean16K`（上游只读，搜索路径按 `assemble.ps1` 使用 Lean14 优先）。
相对 `Lean16K` 的增量完成与形式化审计：
1. **起点空圆到首项空圆的推进关系**：证明 `0 < ⟪τ₀.c - c₀, y - x⟫ ∨ c₀ = τ₀.c`，并证得
   起点空圆心投影严格落在查询端点之间（补齐 `K.md` 第 4 节第 2 条）。
2. **统一有限有序三角形序列 `OrderedTri` / `fullTriSeq`**：将起点邻接三角形 `△ b₀ a₀ x` 与
   推进链 `ts` 显式拼接为完整正定向空圆三角形序列，证明：
   - 相邻三角形共享一条被 `x → y` 严格横截的网格边；
   - 相邻空圆心沿查询方向严格推进或重合，全局弱单调；
   - 序列中全部空圆心投影严格落在 `x` 与 `y` 之间；
   - 序列无重复入边（含无向边去重）；
   - 首端与 `x` 邻接、末端与 `y` 邻接且具有唯一前侧极大空圆。
3. **精确终止步数与穿越边集等式**：证明
   `(ts.map (fun τ => (τ.a, τ.b))).toFinset = insert (a, b) (remCrossed T x y (crossParam x y a b))`
   与 `ts.length = 1 + (remCrossed T x y (crossParam x y a b)).card`；
   从最先穿越边出发时 `ts.length = (crossedCutsPairs T x y).card` 且
   `(fullTriSeq s ts).length = 1 + (crossedCutsPairs T x y).card ≤ 1 + T.sites.card ^ 2`。
4. **共圆块 `Power.whole_block` 关联谓词补全**：由 `ts[i].disk.On ts[k].a ts[k].b` 或
   `ts[i].c = ts[k].c` 导出 `ts[i].disk.On ts[j].a ts[j].b`、半径平方相等与 `powr ts[j].w = 0`，
   并证明起点空圆与链中共圆块的归并（补齐 `K.md` 第 4 节第 3 条）。
5. **共线情况处理范围的形式化定理**：
   - 自动排除（C2）：在 `Clear` 与 `¬ T.edge x y` 下不存在与查询线共线重叠的穿越边；
   - 完整处理（C4/C6/C8）：链上入边端点与非末项第三顶点均严格不与查询线共线；
     若 `turn x y τ.w = 0` 则必为末项且 `τ.w = y`；所有三角形严格非退化（`0 < turn`）；
   - 必要前提边界（C1）：三点共线 `Inside x z y` 时 `¬ Clear` 且任意两点间均不满足 `Cuts x y`。
6. **总装配定理**：`full_ordered_tri_chain_of_crossed` 与 `ordered_tri_chain_of_not_universal`。

注：全部证明无一般位置假设（允许 `≥ 4` 点共圆、延长线及非查询线共线点、触边界与 `μ* = 0`），
零 `sorry` / `admit` / `native_decide` / 自定义公理。
-/

open scoped RealInnerProductSpace Classical
open DT DT.Lean16K

namespace DT
namespace Lean17K
noncomputable section

/-! ## Section 1: 辅助引理、起点推进关系与完整末端邻接 -/

/-- 外心唯一性（公开版）：若两个圆心到正定向不共线三点 `a, b, w` 等距，则圆心重合。 -/
theorem center_eq_of_noncollinear {c₁ c₂ a b w : P}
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

/-- 若两个空圆 `C, D : Disk T` 圆心重合且均至少过 `T.sites` 中一点，则半径平方相等。 -/
theorem disk_r2_eq_of_center_eq {T : Mesh} {C D : Disk T} {p q : P}
    (hp : p ∈ T.sites) (hq : q ∈ T.sites)
    (hCp : C.powr p = 0) (hDq : D.powr q = 0)
    (hce : C.center = D.center) :
    C.r2 = D.r2 := by
  have h1 : dist C.center p ^ 2 = C.r2 := sub_eq_zero.mp hCp
  have h2 : dist D.center q ^ 2 = D.r2 := sub_eq_zero.mp hDq
  have hle1 : D.r2 ≤ dist D.center p ^ 2 := D.empty p hp
  have hle2 : C.r2 ≤ dist C.center q ^ 2 := C.empty q hq
  rw [← hce] at h2 hle1
  linarith

/-- 若 `C, D : Disk T` 共享圆心且均在某点取零幂，则 `D.powr z = 0 ↔ C.powr z = 0`。 -/
theorem disk_powr_eq_of_center_eq {T : Mesh} {C D : Disk T} {p q : P}
    (hp : p ∈ T.sites) (hq : q ∈ T.sites)
    (hCp : C.powr p = 0) (hDq : D.powr q = 0)
    (hce : C.center = D.center) (z : P) :
    D.powr z = C.powr z := by
  unfold Disk.powr
  rw [hce, disk_r2_eq_of_center_eq hp hq hCp hDq hce]

/-- 辅助：由 `perp (a - b) = -perp (b - a)`。 -/
private theorem perp_neg_sub (a b : P) :
    Lean13B.perp (a - b) = -Lean13B.perp (b - a) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [Lean13B.perp, PiLp.sub_apply, PiLp.neg_apply]

/-- 辅助：沿 `perp (b - a)` 与查询方向 `y - x` 的内积等于 `turn a b y - turn a b x`。 -/
theorem inner_perp_query_eq {a b x y : P} :
    ⟪Lean13B.perp (b - a), y - x⟫ = turn a b y - turn a b x := by
  have hsplit : y - x = (y - a) - (x - a) := by abel
  rw [hsplit, inner_sub_right, Lean15J.inner_perp_sub_eq_turn, Lean15J.inner_perp_sub_eq_turn]

/-- **起点空圆到首项空圆推进定理（补齐 `K.md` §4 未证清单第 2 条）**：
若 `c₀` 为起点邻接空圆（过 `x, a₀, b₀`，且在 `a₀ b₀` 方向对所有空圆前侧极大），
而 `τ₀` 为从 `a₀ b₀` 出发的首个前侧空圆三角形，则必有
`0 < ⟪τ₀.c - c₀, y - x⟫ ∨ c₀ = τ₀.c`。 -/
theorem start_to_first_disk_step {T : Mesh} {x y a₀ b₀ c₀ : P}
    (e₀ : T.edge a₀ b₀) (hcuts₀ : Cuts x y a₀ b₀)
    (hcab : dist c₀ a₀ = dist c₀ b₀)
    (hmax : ∀ D : Disk T, D.On a₀ b₀ → ⟪D.center - c₀, Lean13B.perp (a₀ - b₀)⟫ ≤ 0)
    (τ₀ : CrossTri T x y) (ha₀ : τ₀.a = a₀) (hb₀ : τ₀.b = b₀) :
    0 < ⟪τ₀.c - c₀, y - x⟫ ∨ c₀ = τ₀.c := by
  have hab : a₀ ≠ b₀ := (T.ends e₀).2.2
  have hτ_eq : dist τ₀.c a₀ = dist τ₀.c b₀ := by
    have := τ₀.dist_ab; rwa [ha₀, hb₀] at this
  have hτ_on : τ₀.disk.On a₀ b₀ := by
    have := τ₀.disk_on_ab; rwa [ha₀, hb₀] at this
  obtain ⟨mu, hmu⟩ := Lean15J.center_diff_eq_smul_perp hab hcab hτ_eq
  have hle : ⟪τ₀.c - c₀, Lean13B.perp (a₀ - b₀)⟫ ≤ 0 := hmax τ₀.disk hτ_on
  have hperp_neg : Lean13B.perp (b₀ - a₀) = -Lean13B.perp (a₀ - b₀) := by
    simpa using (perp_neg_sub b₀ a₀)
  rw [hmu, add_sub_cancel_left, hperp_neg, real_inner_smul_left, inner_neg_left,
      real_inner_self_eq_norm_sq] at hle
  have hperp_pos : 0 < ‖Lean13B.perp (a₀ - b₀)‖ ^ 2 := by
    have : ‖Lean13B.perp (a₀ - b₀)‖ ^ 2 = ‖a₀ - b₀‖ ^ 2 := by
      simp [Lean13B.norm_sq_eq, Lean13B.perp, Lean13B.mkP, PiLp.sub_apply]
      ring
    rw [this]
    exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab)) 2
  have hmu_nn : 0 ≤ mu := by nlinarith
  rcases eq_or_lt_of_le hmu_nn with h0 | hpos
  · right
    rw [hmu, ← h0, zero_smul, add_zero]
  · left
    rw [hmu, add_sub_cancel_left, real_inner_smul_left, inner_perp_query_eq]
    have hq_pos : 0 < turn a₀ b₀ y - turn a₀ b₀ x := by
      linarith [hcuts₀.2.2.1, hcuts₀.2.2.2]
    exact mul_pos hpos hq_pos

/-- **起点空圆心投影严格落在查询端点之间**。 -/
theorem start_disk_proj_between {T : Mesh} {x y a₀ b₀ c₀ : P}
    (hx : x ∈ T.sites) (hy : y ∈ T.sites)
    (e₀ : T.edge a₀ b₀) (hcuts₀ : Cuts x y a₀ b₀)
    (hcab : dist c₀ a₀ = dist c₀ b₀)
    (hc_emp : ∀ z ∈ T.sites, dist c₀ a₀ ≤ dist c₀ z) :
    0 < ⟪c₀ - x, y - x⟫ ∧ 0 < ⟪c₀ - y, x - y⟫ := by
  let D₀ : Disk T :=
    { center := c₀
      r2 := dist c₀ a₀ ^ 2
      empty := fun z hz => pow_le_pow_left₀ dist_nonneg (hc_emp z hz) 2 }
  have hD₀_on : D₀.On a₀ b₀ := ⟨sub_self _, by
    change dist c₀ b₀ ^ 2 - dist c₀ a₀ ^ 2 = 0
    rw [hcab, sub_self]⟩
  obtain ⟨ht0, ht1, hz⟩ := cuts_inter_at_crossParam hcuts₀
  have hneg : D₀.powr (along x y (crossParam x y a₀ b₀)) < 0 := chord_interior e₀ hD₀_on hz
  have hneg' : D₀.powr (along y x (1 - crossParam x y a₀ b₀)) < 0 := by rwa [along_symm]
  exact ⟨proj_pos (C := D₀) hx ht0 hneg, proj_pos (C := D₀) hy (sub_pos.mpr ht1) hneg'⟩

/-- **完整末端邻接定理**：推进链的末项 `τ` 必满足 `τ.w = y`，与 `y` 通过两条真实网格边相连，
三点 `(τ.a, τ.b, y)` 严格正定向且共唯一极大空圆 `τ.c`。 -/
theorem last_triangle_adjacent_to_target {T : Mesh} {x y a b : P} {ts : List (CrossTri T x y)}
    (h : IsCrossChain T x y ts a b) :
    ∃ τ : CrossTri T x y,
      ts.getLast? = some τ ∧
      τ.w = y ∧
      T.edge τ.a y ∧ T.edge τ.b y ∧
      0 < turn τ.a τ.b y ∧
      dist τ.c y = dist τ.c τ.a ∧
      dist τ.c τ.a = dist τ.c τ.b ∧
      (∀ z ∈ T.sites, dist τ.c y ≤ dist τ.c z) ∧
      τ.disk.On τ.a y ∧ τ.disk.On τ.b y ∧
      (∀ D : Disk T, D.On τ.a τ.b → D.powr y = 0 →
        D.center = τ.c ∧ D.r2 = τ.disk.r2) := by
  obtain ⟨τ, hlast, hw, ha, hb⟩ := h.last_hits_target
  have ht_pos : 0 < turn τ.a τ.b y := by
    have := τ.turn_pos; rwa [hw] at this
  have hcy : dist τ.c y = dist τ.c τ.a := by
    have := τ.dist_aw; rwa [hw] at this
  have hpy : τ.disk.powr y = 0 := by
    have := τ.disk_powr_w; rwa [hw] at this
  refine ⟨τ, hlast, hw, ha, hb, ht_pos, hcy, τ.dist_ab,
    fun z hz => by rw [hcy]; exact τ.empty z hz,
    ⟨τ.disk_on_ab.1, hpy⟩, ⟨τ.disk_on_ab.2, hpy⟩, ?_⟩
  intro D hDab hDy
  have h2a : dist D.center τ.a ^ 2 = D.r2 := sub_eq_zero.mp hDab.1
  have h2b : dist D.center τ.b ^ 2 = D.r2 := sub_eq_zero.mp hDab.2
  have h2y : dist D.center y ^ 2 = D.r2 := sub_eq_zero.mp hDy
  have hD_ab : dist D.center τ.a = dist D.center τ.b := by
    nlinarith [dist_nonneg (x := D.center) (y := τ.a), dist_nonneg (x := D.center) (y := τ.b)]
  have hD_ya : dist D.center y = dist D.center τ.a := by
    nlinarith [dist_nonneg (x := D.center) (y := y), dist_nonneg (x := D.center) (y := τ.a)]
  have hce : D.center = τ.c :=
    center_eq_of_noncollinear ht_pos hD_ab hD_ya τ.dist_ab hcy
  refine ⟨hce, ?_⟩
  exact disk_r2_eq_of_center_eq (T.ends ha).1 (T.ends ha).1 hDab.1 τ.disk_on_ab.1 hce

/-! ## Section 2: 统一有限有序三角形序列 `OrderedTri` 与 `fullTriSeq` -/

/-- 网格中正定向非退化空圆三角形记录（统一表示起点三角形与全部推进三角形）。 -/
structure OrderedTri (T : Mesh) where
  v0 : P
  v1 : P
  v2 : P
  c : P
  edge_01 : T.edge v0 v1
  edge_12 : T.edge v1 v2
  edge_20 : T.edge v2 v0
  turn_pos : 0 < turn v0 v1 v2
  dist_01 : dist c v0 = dist c v1
  dist_12 : dist c v1 = dist c v2
  empty : ∀ z ∈ T.sites, dist c v0 ≤ dist c z

/-- 空圆三角形对应的空圆 `Disk T`。 -/
def OrderedTri.disk {T : Mesh} (τ : OrderedTri T) : Disk T where
  center := τ.c
  r2 := dist τ.c τ.v0 ^ 2
  empty := fun z hz => pow_le_pow_left₀ dist_nonneg (τ.empty z hz) 2

/-- 判断无向边 `{u, v}` 是否为三角形 `τ` 的一条边（带方向匹配）。 -/
def OrderedTri.HasEdge {T : Mesh} (τ : OrderedTri T) (u v : P) : Prop :=
  (u = τ.v0 ∧ v = τ.v1) ∨ (u = τ.v1 ∧ v = τ.v0) ∨
  (u = τ.v1 ∧ v = τ.v2) ∨ (u = τ.v2 ∧ v = τ.v1) ∨
  (u = τ.v2 ∧ v = τ.v0) ∨ (u = τ.v0 ∧ v = τ.v2)

/-- 判断顶点 `p` 是否属于三角形 `τ`。 -/
def OrderedTri.HasVertex {T : Mesh} (τ : OrderedTri T) (p : P) : Prop :=
  p = τ.v0 ∨ p = τ.v1 ∨ p = τ.v2

theorem OrderedTri.disk_on_01 {T : Mesh} (τ : OrderedTri T) : τ.disk.On τ.v0 τ.v1 :=
  ⟨sub_self _, by
    change dist τ.c τ.v1 ^ 2 - dist τ.c τ.v0 ^ 2 = 0
    rw [τ.dist_01, sub_self]⟩

theorem OrderedTri.disk_on_12 {T : Mesh} (τ : OrderedTri T) : τ.disk.On τ.v1 τ.v2 :=
  ⟨τ.disk_on_01.2, by
    change dist τ.c τ.v2 ^ 2 - dist τ.c τ.v0 ^ 2 = 0
    rw [← τ.dist_12, τ.dist_01, sub_self]⟩

theorem OrderedTri.disk_on_20 {T : Mesh} (τ : OrderedTri T) : τ.disk.On τ.v2 τ.v0 :=
  ⟨τ.disk_on_12.2, sub_self _⟩

/-- 从 `CrossTri` 转换为统一 `OrderedTri`。 -/
def triOfCross {T : Mesh} {x y : P} (τ : CrossTri T x y) : OrderedTri T where
  v0 := τ.a
  v1 := τ.b
  v2 := τ.w
  c := τ.c
  edge_01 := τ.edge_ab
  edge_12 := τ.edge_bw
  edge_20 := T.symm τ.edge_aw
  turn_pos := τ.turn_pos
  dist_01 := τ.dist_ab
  dist_12 := τ.dist_ab.symm.trans τ.dist_aw.symm
  empty := τ.empty

/-- 从起点邻接空圆构建正定向起点三角形 `△(b₀, a₀, x)`。 -/
def makeStartTri {T : Mesh} {x y a₀ b₀ c₀ : P}
    (e₀ : T.edge a₀ b₀) (hcuts₀ : Cuts x y a₀ b₀)
    (hxa : T.edge x a₀) (hxb : T.edge x b₀)
    (hcx : dist c₀ x = dist c₀ a₀) (hcab : dist c₀ a₀ = dist c₀ b₀)
    (hc_emp : ∀ z ∈ T.sites, dist c₀ x ≤ dist c₀ z) : OrderedTri T where
  v0 := b₀
  v1 := a₀
  v2 := x
  c := c₀
  edge_01 := T.symm e₀
  edge_12 := T.symm hxa
  edge_20 := hxb
  turn_pos := by rw [Lean13B.turn_swap]; linarith [hcuts₀.2.2.1]
  dist_01 := hcab.symm
  dist_12 := hcx.symm
  empty := fun z hz => by rw [← hcab, ← hcx]; exact hc_emp z hz

/-- 完整有限有序三角形序列：起点三角形拼接推进链映射。 -/
def fullTriSeq {T : Mesh} {x y : P} (s : OrderedTri T) (ts : List (CrossTri T x y)) :
    List (OrderedTri T) :=
  s :: ts.map triOfCross

theorem fullTriSeq_length {T : Mesh} {x y : P} (s : OrderedTri T) (ts : List (CrossTri T x y)) :
    (fullTriSeq s ts).length = 1 + ts.length := by
  simp [fullTriSeq, Nat.add_comm]

/-- 辅助：`IsCrossChain` 中相邻两项的边转移关系。 -/
theorem isChain_next {T : Mesh} {x y a b : P} {ts : List (CrossTri T x y)}
    (h : IsCrossChain T x y ts a b) :
    ts.IsChain (fun τ₁ τ₂ =>
      (τ₂.a = τ₁.a ∧ τ₂.b = τ₁.w) ∨ (τ₂.a = τ₁.w ∧ τ₂.b = τ₁.b)) := by
  induction h with
  | single _ _ => exact List.isChain_singleton _
  | cons τ hnext _ _ hrest ih =>
    obtain ⟨τ₂, hhead, ha2, hb2⟩ := hrest.head_eq
    cases hrest with
    | single r _ =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      exact List.isChain_cons_cons.mpr ⟨by rw [ha2, hb2]; exact hnext, ih⟩
    | cons r _ _ _ _ =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      exact List.isChain_cons_cons.mpr ⟨by rw [ha2, hb2]; exact hnext, ih⟩

/-- **相邻三角形共享穿越边定理**：在完整有序序列 `fullTriSeq s ts` 中，
每一对相邻三角形均共享一条被 `x → y` 严格横截的网格边。 -/
theorem fullTriSeq_adj_shared_crossed_edge {T : Mesh} {x y a₀ b₀ : P}
    (s : OrderedTri T) (hs0 : s.v0 = b₀) (hs1 : s.v1 = a₀)
    {ts : List (CrossTri T x y)} (hchain : IsCrossChain T x y ts a₀ b₀) :
    (fullTriSeq s ts).IsChain (fun t₁ t₂ =>
      ∃ u v : P, T.edge u v ∧ Cuts x y u v ∧ t₁.HasEdge u v ∧ t₂.HasEdge u v) := by
  have hmap_chain : ∀ {a b : P} {L : List (CrossTri T x y)},
      IsCrossChain T x y L a b →
      (L.map triOfCross).IsChain (fun t₁ t₂ =>
        ∃ u v : P, T.edge u v ∧ Cuts x y u v ∧ t₁.HasEdge u v ∧ t₂.HasEdge u v) := by
    intro a b L hL
    induction hL with
    | single _ _ => exact List.isChain_singleton _
    | cons τ hnext _ _ hrest ih =>
      obtain ⟨τ₂, hhead, ha2, hb2⟩ := hrest.head_eq
      cases hrest with
      | single r _ =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        simp only [List.map_cons, List.map_nil] at ih ⊢
        refine List.isChain_cons_cons.mpr ⟨⟨r.a, r.b, r.edge_ab, r.cuts_ab, ?_, Or.inl ⟨rfl, rfl⟩⟩, ih⟩
        rw [ha2, hb2]
        rcases hnext with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
      | cons r _ _ _ _ =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        simp only [List.map_cons] at ih ⊢
        refine List.isChain_cons_cons.mpr ⟨⟨r.a, r.b, r.edge_ab, r.cuts_ab, ?_, Or.inl ⟨rfl, rfl⟩⟩, ih⟩
        rw [ha2, hb2]
        rcases hnext with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
  have hmc := hmap_chain hchain
  obtain ⟨τ₀, hhead₀, ha₀, hb₀⟩ := hchain.head_eq
  cases hts : ts with
  | nil => exact absurd hts hchain.nonempty
  | cons r rest =>
    rw [hts, List.head?_cons, Option.some.injEq] at hhead₀
    subst hhead₀
    rw [hts] at hmc
    rw [fullTriSeq, List.map_cons]
    refine List.isChain_cons_cons.mpr ⟨⟨a₀, b₀, ?_, ?_, ?_, ?_⟩, hmc⟩
    · rw [← ha₀, ← hb₀]; exact r.edge_ab
    · rw [← ha₀, ← hb₀]; exact r.cuts_ab
    · exact Or.inr (Or.inl ⟨hs1.symm, hs0.symm⟩)
    · exact Or.inl ⟨ha₀.symm, hb₀.symm⟩

/-- **完整序列空圆心单调推进（相邻严格推进或重合，含起点→首项）**。 -/
theorem fullTriSeq_isChain_disk_step {T : Mesh} {x y a₀ b₀ : P}
    (e₀ : T.edge a₀ b₀) (hcuts₀ : Cuts x y a₀ b₀)
    (s : OrderedTri T) (hs0 : s.v0 = b₀) (hs1 : s.v1 = a₀)
    (hmax : ∀ D : Disk T, D.On a₀ b₀ → ⟪D.center - s.c, Lean13B.perp (a₀ - b₀)⟫ ≤ 0)
    {ts : List (CrossTri T x y)} (hchain : IsCrossChain T x y ts a₀ b₀) :
    (fullTriSeq s ts).IsChain (fun t₁ t₂ => 0 < ⟪t₂.c - t₁.c, y - x⟫ ∨ t₁.c = t₂.c) := by
  have hcab : dist s.c a₀ = dist s.c b₀ := by
    have := s.dist_01; rw [hs0, hs1] at this; exact this.symm
  have hmap : (ts.map triOfCross).IsChain
      (fun t₁ t₂ => 0 < ⟪t₂.c - t₁.c, y - x⟫ ∨ t₁.c = t₂.c) := by
    rw [List.isChain_map]
    exact hchain.isChain_disk_step
  obtain ⟨τ₀, hhead₀, ha₀, hb₀⟩ := hchain.head_eq
  cases hts : ts with
  | nil => exact absurd hts hchain.nonempty
  | cons r rest =>
    rw [hts, List.head?_cons, Option.some.injEq] at hhead₀
    subst hhead₀
    rw [hts, List.map_cons] at hmap
    rw [fullTriSeq, List.map_cons]
    exact List.isChain_cons_cons.mpr ⟨start_to_first_disk_step e₀ hcuts₀ hcab hmax r ha₀ hb₀, hmap⟩

/-- **完整序列空圆心全局弱单调推进（含起点→任意后续项）**。 -/
theorem fullTriSeq_pairwise_disk_mono {T : Mesh} {x y a₀ b₀ : P}
    (e₀ : T.edge a₀ b₀) (hcuts₀ : Cuts x y a₀ b₀)
    (s : OrderedTri T) (hs0 : s.v0 = b₀) (hs1 : s.v1 = a₀)
    (hmax : ∀ D : Disk T, D.On a₀ b₀ → ⟪D.center - s.c, Lean13B.perp (a₀ - b₀)⟫ ≤ 0)
    {ts : List (CrossTri T x y)} (hchain : IsCrossChain T x y ts a₀ b₀) :
    (fullTriSeq s ts).Pairwise (fun t₁ t₂ => 0 ≤ ⟪t₂.c - t₁.c, y - x⟫) := by
  have hstep := fullTriSeq_isChain_disk_step e₀ hcuts₀ s hs0 hs1 hmax hchain
  have hpair_step : ∀ {L : List (OrderedTri T)},
      L.IsChain (fun t₁ t₂ => 0 < ⟪t₂.c - t₁.c, y - x⟫ ∨ t₁.c = t₂.c) →
      L.Pairwise (fun t₁ t₂ => 0 ≤ ⟪t₂.c - t₁.c, y - x⟫) := by
    intro L
    induction L with
    | nil => intro _; exact List.Pairwise.nil
    | cons a rest ih =>
      intro hc
      cases rest with
      | nil => exact List.pairwise_singleton _ _
      | cons b rest' =>
        rw [List.isChain_cons_cons] at hc
        have hab : 0 ≤ ⟪b.c - a.c, y - x⟫ := by
          rcases hc.1 with hp | heq
          · exact hp.le
          · rw [heq, sub_self, inner_zero_left]
        have hpw := ih hc.2
        rw [List.pairwise_cons] at hpw ⊢
        refine ⟨?_, List.pairwise_cons.mpr hpw⟩
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hd'
        · exact hab
        · have hbd := hpw.1 d hd'
          have hsp : d.c - a.c = (d.c - b.c) + (b.c - a.c) := by abel
          rw [hsp, inner_add_left]
          linarith
  exact hpair_step hstep

/-- **完整序列全部空圆心投影严格落在查询端点之间**。 -/
theorem fullTriSeq_all_disk_proj_between {T : Mesh} {x y a₀ b₀ : P}
    (hx : x ∈ T.sites) (hy : y ∈ T.sites)
    (e₀ : T.edge a₀ b₀) (hcuts₀ : Cuts x y a₀ b₀)
    (s : OrderedTri T) (hs0 : s.v0 = b₀) (hs1 : s.v1 = a₀)
    {ts : List (CrossTri T x y)} (hchain : IsCrossChain T x y ts a₀ b₀) :
    ∀ t ∈ fullTriSeq s ts, 0 < ⟪t.c - x, y - x⟫ ∧ 0 < ⟪t.c - y, x - y⟫ := by
  intro t ht
  rw [fullTriSeq] at ht
  rcases List.mem_cons.mp ht with heq | hmem
  · rw [heq]
    have hcab : dist s.c a₀ = dist s.c b₀ := by
      have := s.dist_01; rw [hs0, hs1] at this; exact this.symm
    have hemp : ∀ z ∈ T.sites, dist s.c a₀ ≤ dist s.c z := by
      intro z hz; rw [hcab, ← hs0]; exact s.empty z hz
    exact start_disk_proj_between hx hy e₀ hcuts₀ hcab hemp
  · obtain ⟨τ, hτ_mem, rfl⟩ := List.mem_map.mp hmem
    exact hchain.all_disk_proj_between hx hy τ hτ_mem

/-- **无向边互异定理**：推进链上任意两项的入边不仅是作为有序对互不相同，
而且作为无向边也互不相同（因 `Cuts x y a b` 强制 `turn x y a > 0 > turn x y b`）。 -/
theorem pairwise_undirected_edge_ne {T : Mesh} {x y a b : P}
    {ts : List (CrossTri T x y)} (h : IsCrossChain T x y ts a b) :
    ts.Pairwise (fun τ₁ τ₂ =>
      (τ₁.a, τ₁.b) ≠ (τ₂.a, τ₂.b) ∧ (τ₁.a, τ₁.b) ≠ (τ₂.b, τ₂.a)) := by
  apply List.Pairwise.imp _ h.pairwise_param_lt
  intro τ₁ τ₂ hlt
  refine ⟨?_, ?_⟩
  · intro heq
    have ha : τ₁.a = τ₂.a := congrArg Prod.fst heq
    have hb : τ₁.b = τ₂.b := congrArg Prod.snd heq
    unfold CrossTri.param at hlt
    rw [ha, hb] at hlt
    exact lt_irrefl _ hlt
  · intro heq
    have ha : τ₁.a = τ₂.b := congrArg Prod.fst heq
    have h1 : 0 < turn x y τ₁.a := τ₁.cuts_ab.1
    have h2 : turn x y τ₂.b < 0 := τ₂.cuts_ab.2.1
    rw [ha] at h1
    linarith

/-! ## Section 3: 精确终止步数与穿越边集等式 -/

/-- 参数严格大于 `t` 的有向被穿越边有限集合（与 `Lean16K` 内部定义一致的公开版）。 -/
def remCrossed (T : Mesh) (x y : P) (t : ℝ) : Finset (P × P) :=
  (crossedCutsPairs T x y).filter (fun p => t < crossParam x y p.1 p.2)

/-- 推进链上全部入边（有序对）组成的列表互不重复。 -/
theorem nodup_edge_list {T : Mesh} {x y a b : P}
    {ts : List (CrossTri T x y)} (h : IsCrossChain T x y ts a b) :
    (ts.map (fun τ => (τ.a, τ.b))).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact h.nodup_edges

/-- **精确穿越边集等式（一般起点边）**：
从任意被穿越边 `(a, b)` 出发的推进链 `ts`，其入边集合**恰好等于**
`insert (a, b) (remCrossed T x y (crossParam x y a b))`。 -/
theorem edge_finset_eq {T : Mesh} {x y a b : P}
    {ts : List (CrossTri T x y)} (h : IsCrossChain T x y ts a b) :
    (ts.map (fun τ => (τ.a, τ.b))).toFinset =
      insert (a, b) (remCrossed T x y (crossParam x y a b)) := by
  ext ⟨p, q⟩
  constructor
  · intro hmem
    rw [List.mem_toFinset, List.mem_map] at hmem
    obtain ⟨τ, hτ_mem, hpair⟩ := hmem
    have hp : τ.a = p := congrArg Prod.fst hpair
    have hq : τ.b = q := congrArg Prod.snd hpair
    subst hp hq
    have hle : crossParam x y a b ≤ τ.param := h.all_param_ge τ hτ_mem
    rcases eq_or_lt_of_le hle with heq | hlt
    · obtain ⟨τ₀, hhead₀, ha₀, hb₀⟩ := h.head_eq
      cases hts : ts with
      | nil => exact absurd hts h.nonempty
      | cons r rest =>
        rw [hts, List.head?_cons, Option.some.injEq] at hhead₀
        subst hhead₀
        rw [hts] at hτ_mem
        rcases List.mem_cons.mp hτ_mem with rfl | hrest_mem
        · exact Finset.mem_insert.mpr (Or.inl (Prod.ext ha₀ hb₀))
        · have hgt : r.param < τ.param := by
            have hpw := h.pairwise_param_lt
            rw [hts, List.pairwise_cons] at hpw
            exact hpw.1 τ hrest_mem
          have hr_eq : r.param = crossParam x y a b := by
            unfold CrossTri.param; rw [ha₀, hb₀]
          linarith
    · refine Finset.mem_insert.mpr (Or.inr ?_)
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(T.ends τ.edge_ab).1, (T.ends τ.edge_ab).2.1⟩, τ.edge_ab, τ.cuts_ab⟩, hlt⟩
  · intro hmem
    rw [List.mem_toFinset, List.mem_map]
    rcases Finset.mem_insert.mp hmem with heq | hrem
    · have hp : p = a := congrArg Prod.fst heq
      have hq : q = b := congrArg Prod.snd heq
      subst hp hq
      obtain ⟨τ₀, hhead₀, ha₀, hb₀⟩ := h.head_eq
      exact ⟨τ₀, List.mem_of_head? hhead₀, Prod.ext ha₀ hb₀⟩
    · obtain ⟨hp_mem, hlt⟩ := Finset.mem_filter.mp hrem
      obtain ⟨_, epq, hcuts_pq⟩ := Finset.mem_filter.mp hp_mem
      obtain ⟨_, hs1, hzp⟩ := cuts_inter_at_crossParam hcuts_pq
      obtain ⟨τ, hτ_mem, hor, _⟩ := h.complete_from epq hlt.le hs1 hzp
      rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨τ, hτ_mem, Prod.ext h1.symm h2.symm⟩
      · exfalso
        dsimp only at h1 h2
        have hpos : 0 < turn x y p := hcuts_pq.1
        have hneg : turn x y τ.b < 0 := τ.cuts_ab.2.1
        rw [h1] at hpos; linarith

/-- **精确步数等式（一般起点边）**：
`ts.length = 1 + (remCrossed T x y (crossParam x y a b)).card`。 -/
theorem length_eq_one_add_rem {T : Mesh} {x y a b : P}
    {ts : List (CrossTri T x y)} (h : IsCrossChain T x y ts a b) :
    ts.length = 1 + (remCrossed T x y (crossParam x y a b)).card := by
  have hnodup := nodup_edge_list h
  have hcard_eq : (ts.map (fun τ => (τ.a, τ.b))).toFinset.card = ts.length := by
    rw [List.toFinset_card_of_nodup hnodup, List.length_map]
  have hnot_in : (a, b) ∉ remCrossed T x y (crossParam x y a b) := by
    intro hm
    exact lt_irrefl _ (Finset.mem_filter.mp hm).2
  rw [← hcard_eq, edge_finset_eq h, Finset.card_insert_of_notMem hnot_in, Nat.add_comm]

/-- **从最先穿越边出发时，推进链边集恰好等于 `crossedCutsPairs T x y`**。 -/
theorem edge_finset_eq_all {T : Mesh} {x y a₀ b₀ : P}
    {ts : List (CrossTri T x y)} (h : IsCrossChain T x y ts a₀ b₀)
    (hfirst : ∀ p q : P, T.edge p q → ∀ s : ℝ, 0 < s → s < 1 →
      Inside p (along x y s) q → crossParam x y a₀ b₀ ≤ s) :
    (ts.map (fun τ => (τ.a, τ.b))).toFinset = crossedCutsPairs T x y := by
  rw [edge_finset_eq h]
  ext ⟨p, q⟩
  constructor
  · intro hm
    rcases Finset.mem_insert.mp hm with heq | hrem
    · have hp : p = a₀ := congrArg Prod.fst heq
      have hq : q = b₀ := congrArg Prod.snd heq
      subst hp hq
      obtain ⟨τ₀, hhead₀, ha₀, hb₀⟩ := h.head_eq
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨ha₀ ▸ (T.ends τ₀.edge_ab).1, hb₀ ▸ (T.ends τ₀.edge_ab).2.1⟩,
        ha₀ ▸ hb₀ ▸ τ₀.edge_ab, ha₀ ▸ hb₀ ▸ τ₀.cuts_ab⟩
    · exact (Finset.mem_filter.mp hrem).1
  · intro hm
    obtain ⟨_, epq, hcuts_pq⟩ := Finset.mem_filter.mp hm
    obtain ⟨hs0, hs1, hzp⟩ := cuts_inter_at_crossParam hcuts_pq
    have hle : crossParam x y a₀ b₀ ≤ crossParam x y p q := hfirst p q epq _ hs0 hs1 hzp
    rcases eq_or_lt_of_le hle with heq | hlt
    · obtain ⟨τ₀, hhead₀, ha₀, hb₀⟩ := h.head_eq
      have hzp₀ : Inside a₀ (along x y (crossParam x y p q)) b₀ := by
        rw [← heq, ← ha₀, ← hb₀]; exact τ₀.param_spec.2.2
      have e₀ : T.edge a₀ b₀ := ha₀ ▸ hb₀ ▸ τ₀.edge_ab
      rcases T.plane epq e₀ (along x y (crossParam x y p q)) hzp hzp₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Finset.mem_insert.mpr (Or.inl (Prod.ext h1 h2))
      · exfalso
        dsimp only at h1 h2
        have hpos : 0 < turn x y p := hcuts_pq.1
        have hneg : turn x y b₀ < 0 := hb₀ ▸ τ₀.cuts_ab.2.1
        rw [h1] at hpos; linarith
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hm, hlt⟩))

/-- **精确终止步数（最先穿越边出发）**：`ts.length = (crossedCutsPairs T x y).card`。 -/
theorem length_eq_crossed_card {T : Mesh} {x y a₀ b₀ : P}
    {ts : List (CrossTri T x y)} (h : IsCrossChain T x y ts a₀ b₀)
    (hfirst : ∀ p q : P, T.edge p q → ∀ s : ℝ, 0 < s → s < 1 →
      Inside p (along x y s) q → crossParam x y a₀ b₀ ≤ s) :
    ts.length = (crossedCutsPairs T x y).card := by
  have hcard_eq : (ts.map (fun τ => (τ.a, τ.b))).toFinset.card = ts.length := by
    rw [List.toFinset_card_of_nodup (nodup_edge_list h), List.length_map]
  rw [← hcard_eq, edge_finset_eq_all h hfirst]

/-- **显式多项式终止上界**：`ts.length ≤ T.sites.card * T.sites.card`
（含起点三角形的完整序列长度 `≤ 1 + T.sites.card * T.sites.card`）。 -/
theorem fullTriSeq_length_le_sites_sq {T : Mesh} {x y a₀ b₀ : P}
    (s : OrderedTri T) {ts : List (CrossTri T x y)} (h : IsCrossChain T x y ts a₀ b₀)
    (hfirst : ∀ p q : P, T.edge p q → ∀ s : ℝ, 0 < s → s < 1 →
      Inside p (along x y s) q → crossParam x y a₀ b₀ ≤ s) :
    (fullTriSeq s ts).length ≤ 1 + T.sites.card * T.sites.card := by
  rw [fullTriSeq_length, length_eq_crossed_card h hfirst]
  have hsub : crossedCutsPairs T x y ⊆ T.sites ×ˢ T.sites := Finset.filter_subset _ _
  have hle : (crossedCutsPairs T x y).card ≤ (T.sites ×ˢ T.sites).card :=
    Finset.card_le_card hsub
  rw [Finset.card_product] at hle
  omega

/-! ## Section 4: 共圆块 `Power.whole_block` 关联谓词补全 -/

/-- **共圆块直接对接 `DT.whole_block`**：只要第 `i` 个空圆支持第 `k` 条穿越边，
它就自动支持所有中间穿越边 `j`（`i < j < k`）。 -/
theorem cocircular_block_on_of_disk_on {T : Mesh} {x y a b : P}
    {ts : List (CrossTri T x y)} (h : IsCrossChain T x y ts a b)
    {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : k < ts.length)
    (hon : ts[i].disk.On ts[k].a ts[k].b) :
    ts[i].disk.On ts[j].a ts[j].b := by
  have hi : i < ts.length := lt_trans (lt_trans hij hjk) hk
  have hj : j < ts.length := lt_trans hjk hk
  have hlt1 : ts[i].param < ts[j].param :=
    List.pairwise_iff_getElem.mp h.pairwise_param_lt i j hi hj hij
  have hlt2 : ts[j].param < ts[k].param :=
    List.pairwise_iff_getElem.mp h.pairwise_param_lt j k hj hk hjk
  exact whole_block (C := ts[i].disk)
    ts[i].edge_ab ts[j].edge_ab ts[k].edge_ab
    ts[i].disk_on_ab hon
    ts[i].param_spec.2.2 ts[j].param_spec.2.2 ts[k].param_spec.2.2
    hlt1 hlt2

/-- **共圆块完整刻画（补齐 `K.md` §4 未证清单第 3 条）**：
若有序链中 `ts[i].c = ts[k].c`（`i < j < k < ts.length`），则不仅 `ts[j].c = ts[i].c`，
而且半径平方一致、第 `i` 个空圆支持第 `j` 条穿越边及其第三顶点 `ts[j].w`，反向亦然。 -/
theorem cocircular_block_full {T : Mesh} {x y a b : P}
    {ts : List (CrossTri T x y)} (h : IsCrossChain T x y ts a b)
    {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : k < ts.length)
    (heq : ts[i].c = ts[k].c) :
    ts[j].c = ts[i].c ∧
    ts[j].disk.r2 = ts[i].disk.r2 ∧
    ts[i].disk.On ts[j].a ts[j].b ∧
    ts[j].disk.On ts[i].a ts[i].b ∧
    ts[i].disk.powr ts[j].w = 0 := by
  have hi : i < ts.length := lt_trans (lt_trans hij hjk) hk
  have hj : j < ts.length := lt_trans hjk hk
  have hcj : ts[j].c = ts[i].c := h.cocircular_block hij hjk hk heq
  have hon_k : ts[i].disk.On ts[k].a ts[k].b := by
    have hp := disk_powr_eq_of_center_eq (T.ends ts[k].edge_ab).1 (T.ends ts[i].edge_ab).1
      ts[k].disk_on_ab.1 ts[i].disk_on_ab.1 heq.symm
    exact ⟨by rw [hp ts[k].a]; exact ts[k].disk_on_ab.1,
           by rw [hp ts[k].b]; exact ts[k].disk_on_ab.2⟩
  have hon_j : ts[i].disk.On ts[j].a ts[j].b :=
    cocircular_block_on_of_disk_on h hij hjk hk hon_k
  have hrj : ts[j].disk.r2 = ts[i].disk.r2 :=
    disk_r2_eq_of_center_eq (T.ends ts[j].edge_ab).1 (T.ends ts[i].edge_ab).1
      ts[j].disk_on_ab.1 ts[i].disk_on_ab.1 hcj
  have hp_ji := disk_powr_eq_of_center_eq (T.ends ts[i].edge_ab).1 (T.ends ts[j].edge_ab).1
    ts[i].disk_on_ab.1 ts[j].disk_on_ab.1 hcj.symm
  have hp_ij := disk_powr_eq_of_center_eq (T.ends ts[j].edge_ab).1 (T.ends ts[i].edge_ab).1
    ts[j].disk_on_ab.1 ts[i].disk_on_ab.1 hcj
  refine ⟨hcj, hrj, hon_j,
    ⟨by rw [hp_ji ts[i].a]; exact ts[i].disk_on_ab.1,
     by rw [hp_ji ts[i].b]; exact ts[i].disk_on_ab.2⟩,
    by rw [hp_ij ts[j].w]; exact ts[j].disk_powr_w⟩

/-- **起点空圆与推进链共圆块归并**：
若起点三角形空圆心 `s.c` 与链中第 `k` 项空圆心重合，则所有 `j ≤ k` 的项均与 `s` 共圆。 -/
theorem start_cocircular_with_chain {T : Mesh} {x y a₀ b₀ : P}
    (e₀ : T.edge a₀ b₀) (hcuts₀ : Cuts x y a₀ b₀)
    (s : OrderedTri T) (hs0 : s.v0 = b₀) (hs1 : s.v1 = a₀)
    (hmax : ∀ D : Disk T, D.On a₀ b₀ → ⟪D.center - s.c, Lean13B.perp (a₀ - b₀)⟫ ≤ 0)
    {ts : List (CrossTri T x y)} (hchain : IsCrossChain T x y ts a₀ b₀)
    {j k : ℕ} (hjk : j ≤ k) (hk : k < ts.length)
    (heq : s.c = ts[k].c) :
    ts[j].c = s.c ∧ s.disk.On ts[j].a ts[j].b ∧ ts[j].disk.r2 = s.disk.r2 := by
  have hj : j < ts.length := lt_of_le_of_lt hjk hk
  have hstep := fullTriSeq_isChain_disk_step e₀ hcuts₀ s hs0 hs1 hmax hchain
  have hmono := fullTriSeq_pairwise_disk_mono e₀ hcuts₀ s hs0 hs1 hmax hchain
  have hlen : (fullTriSeq s ts).length = 1 + ts.length := fullTriSeq_length s ts
  have hblock : ∀ m : ℕ, (hm : m < ts.length) →
      ⟪(ts[m]'hm).c - s.c, y - x⟫ = 0 → (ts[m]'hm).c = s.c := by
    intro m
    induction m with
    | zero =>
      intro hm hz
      have h0 : 0 < ⟪(ts[0]'hm).c - s.c, y - x⟫ ∨ s.c = (ts[0]'hm).c := by
        have := List.isChain_iff_getElem.mp hstep 0 (by rw [hlen]; omega)
        simpa [fullTriSeq, triOfCross] using this
      rcases h0 with hp | he
      · linarith
      · exact he.symm
    | succ m ihm =>
      intro hm hz
      have hpm : m < ts.length := by omega
      have hle1 : 0 ≤ ⟪(ts[m]'hpm).c - s.c, y - x⟫ := by
        have := List.pairwise_iff_getElem.mp hmono 0 (m + 1)
          (by rw [hlen]; omega) (by rw [hlen]; omega) (by omega)
        simpa [fullTriSeq, triOfCross] using this
      have hle2 : 0 ≤ ⟪(ts[m + 1]'hm).c - (ts[m]'hpm).c, y - x⟫ := by
        have := List.pairwise_iff_getElem.mp hmono (m + 1) (m + 2)
          (by rw [hlen]; omega) (by rw [hlen]; omega) (by omega)
        simpa [fullTriSeq, triOfCross] using this
      have hsp : (ts[m + 1]'hm).c - s.c =
          ((ts[m + 1]'hm).c - (ts[m]'hpm).c) + ((ts[m]'hpm).c - s.c) := by abel
      rw [hsp, inner_add_left] at hz
      have hcm : (ts[m]'hpm).c = s.c := ihm hpm (by linarith)
      have hadj : 0 < ⟪(ts[m + 1]'hm).c - (ts[m]'hpm).c, y - x⟫ ∨
          (ts[m]'hpm).c = (ts[m + 1]'hm).c := by
        have := List.isChain_iff_getElem.mp hstep (m + 1) (by rw [hlen]; omega)
        simpa [fullTriSeq, triOfCross] using this
      rcases hadj with hp | he
      · linarith
      · exact he.symm.trans hcm
  have hzj : ⟪(ts[j]'hj).c - s.c, y - x⟫ = 0 := by
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · rw [heq, sub_self, inner_zero_left]
    · have h1 : 0 ≤ ⟪(ts[j]'hj).c - s.c, y - x⟫ := by
        have := List.pairwise_iff_getElem.mp hmono 0 (j + 1)
          (by rw [hlen]; omega) (by rw [hlen]; omega) (by omega)
        simpa [fullTriSeq, triOfCross] using this
      have h2 : 0 ≤ ⟪(ts[k]'hk).c - (ts[j]'hj).c, y - x⟫ := by
        have := List.pairwise_iff_getElem.mp hmono (j + 1) (k + 1)
          (by rw [hlen]; omega) (by rw [hlen]; omega) (by omega)
        simpa [fullTriSeq, triOfCross] using this
      have h0 : ⟪(ts[k]'hk).c - s.c, y - x⟫ = 0 := by rw [← heq, sub_self, inner_zero_left]
      have hsp : (ts[k]'hk).c - s.c =
          ((ts[k]'hk).c - (ts[j]'hj).c) + ((ts[j]'hj).c - s.c) := by abel
      rw [hsp, inner_add_left] at h0
      linarith
  have hcj : (ts[j]'hj).c = s.c := hblock j hj hzj
  have hrj : ts[j].disk.r2 = s.disk.r2 :=
    disk_r2_eq_of_center_eq (T.ends ts[j].edge_ab).1 (T.ends s.edge_01).1
      ts[j].disk_on_ab.1 s.disk_on_01.1 hcj
  have hp := disk_powr_eq_of_center_eq (T.ends ts[j].edge_ab).1 (T.ends s.edge_01).1
    ts[j].disk_on_ab.1 s.disk_on_01.1 hcj
  exact ⟨hcj,
    ⟨by rw [hp ts[j].a]; exact ts[j].disk_on_ab.1,
     by rw [hp ts[j].b]; exact ts[j].disk_on_ab.2⟩,
    hrj⟩

/-! ## Section 5: 共线情况处理范围的形式化定理 -/

/-- **共线处理范围（C2 — 已排除共线重叠穿越边）**：
给定 `hx, hy ∈ T.sites`、`Clear T.sites x y` 与 `¬ T.edge x y`，
任何与线段 `x–y` 在内点相交的网格边 `T.edge a b` 均严格横截，
四个方向判定量 `turn a b x, turn a b y, turn x y a, turn x y b` 全部非零。 -/
theorem no_collinear_overlapping_crossed_edge {T : Mesh} {x y a b z : P}
    (hx : x ∈ T.sites) (hy : y ∈ T.sites) (e : T.edge a b)
    (hclear : Clear T.sites x y) (hno : ¬ T.edge x y)
    (hxy : Inside x z y) (hab : Inside a z b) :
    turn a b x ≠ 0 ∧ turn a b y ≠ 0 ∧ turn x y a ≠ 0 ∧ turn x y b ≠ 0 := by
  rcases Lean15J.crossed_clear_cuts hx hy e hclear hno hxy hab with hc | hc
  · exact ⟨ne_of_lt hc.2.2.1, ne_of_gt hc.2.2.2, ne_of_gt hc.1, ne_of_lt hc.2.1⟩
  · refine ⟨?_, ?_, ne_of_lt hc.2.1, ne_of_gt hc.1⟩
    · intro h0; have := hc.2.2.1; rw [Lean13B.turn_swap, h0] at this; linarith
    · intro h0; have := hc.2.2.2; rw [Lean13B.turn_swap, h0] at this; linarith

/-- **共线处理范围（C4/C6/C8 — 推进链上的共线顶点刻画与非退化性）**：
在任意 `IsCrossChain T x y ts a b` 中：
1. 所有入边端点均严格不与查询线 `x–y` 共线；
2. 任意非末项三角形的第三顶点 `τ.w` 严格不与查询线 `x–y` 共线；
3. 若某项 `τ` 满足 `turn x y τ.w = 0`，则它必为末项且 `τ.w = y`；
4. 链中每个三角形均严格正定向非退化（`0 < turn τ.a τ.b τ.w`）。 -/
theorem chain_collinear_vertex_scope {T : Mesh} {x y a b : P}
    {ts : List (CrossTri T x y)} (h : IsCrossChain T x y ts a b) :
    (∀ τ ∈ ts, turn x y τ.a ≠ 0 ∧ turn x y τ.b ≠ 0 ∧ 0 < turn τ.a τ.b τ.w) ∧
    (∀ k : ℕ, (hk : k + 1 < ts.length) → turn x y (ts[k]'(by omega)).w ≠ 0) ∧
    (∀ k : ℕ, (hk : k < ts.length) → turn x y (ts[k]'hk).w = 0 →
      k + 1 = ts.length ∧ (ts[k]'hk).w = y) := by
  have hall : ∀ τ ∈ ts, turn x y τ.a ≠ 0 ∧ turn x y τ.b ≠ 0 ∧ 0 < turn τ.a τ.b τ.w :=
    fun τ _ => ⟨ne_of_gt τ.cuts_ab.1, ne_of_lt τ.cuts_ab.2.1, τ.turn_pos⟩
  have hnonlast : ∀ k : ℕ, (hk : k + 1 < ts.length) → turn x y (ts[k]'(by omega)).w ≠ 0 := by
    intro k hk
    have hstep := List.isChain_iff_getElem.mp (isChain_next h) k hk
    rcases hstep with ⟨_, hb⟩ | ⟨ha, _⟩
    · rw [← hb]; exact ne_of_lt (ts[k + 1]'hk).cuts_ab.2.1
    · rw [← ha]; exact ne_of_gt (ts[k + 1]'hk).cuts_ab.1
  have hcol_last : ∀ k : ℕ, (hk : k < ts.length) → turn x y (ts[k]'hk).w = 0 →
      k + 1 = ts.length ∧ (ts[k]'hk).w = y := by
    intro k hk hz
    have hlast_idx : k + 1 = ts.length := by
      by_contra hne
      have hlt : k + 1 < ts.length := by omega
      exact hnonlast k hlt hz
    refine ⟨hlast_idx, ?_⟩
    obtain ⟨last, hgetlast, hw_y, _, _⟩ := h.last_hits_target
    have hlen_pos : 0 < ts.length := by omega
    have hlast_eq : ts.getLast? = some (ts[ts.length - 1]'(by omega)) := by
      rw [List.getLast?_eq_getElem?]
      simp [List.getElem?_eq_getElem (by omega : ts.length - 1 < ts.length)]
    rw [hlast_eq, Option.some.injEq] at hgetlast
    have hk_eq : k = ts.length - 1 := by omega
    have htk : ts[k]'hk = ts[ts.length - 1]'(by omega) := by
      congr 1
    rw [htk, hgetlast, hw_y]
  exact ⟨hall, hnonlast, hcol_last⟩

/-- **共线处理范围（C1 — `Clear` 为必要前提的最小共线障碍）**：
若站点集 `S` 中存在共线中间点 `z`（`Inside x z y`），则 `¬ Clear S x y`；
且任意从 `{x, z, y}` 中选取的两点 `a, b` 均不满足 `Cuts x y a b`。 -/
theorem not_clear_collinear_midpoint_obstacle {x z y : P} (hz : Inside x z y) :
    ¬ Clear ({x, z, y} : Finset P) x y ∧
    (∀ a ∈ ({x, z, y} : Finset P), ∀ b ∈ ({x, z, y} : Finset P), ¬ Cuts x y a b) := by
  refine ⟨?_, ?_⟩
  · intro hclear
    exact hclear z (by simp) hz
  · intro a ha b _ hcuts
    have htz : turn x y z = 0 := turn_eq_zero_of_inside hz
    have htx : turn x y x = 0 := by unfold turn; ring
    have hty : turn x y y = 0 := by unfold turn; ring
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> linarith [hcuts.1]

/-- **共线处理范围（C6 — 延长线共线点仍兼容 `Clear`）**：
若 `u = along x y s` 位于线段 `x–y` 延长线上（`s ≤ 0 ∨ 1 ≤ s`），
则加入 `u` 不会破坏 `Clear S x y`。 -/
theorem clear_insert_collinear_extension {S : Finset P} {x y : P} {s : ℝ}
    (hclear : Clear S x y) (hext : s ≤ 0 ∨ 1 ≤ s) :
    Clear (insert (along x y s) S) x y := by
  intro w hw hi
  rcases Finset.mem_insert.mp hw with rfl | hwS
  · have hxy_ne : x ≠ y := inside_ne_ends hi
    obtain ⟨t, ht0, ht1, hteq⟩ := param hi
    have hsub : (s - t) • (y - x) = 0 := by
      have h0 : along x y s - along x y t = 0 := sub_eq_zero.mpr hteq
      have hlin : along x y s - along x y t = (s - t) • (y - x) := by unfold along; module
      rwa [hlin] at h0
    have hst : s = t := sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hxy_ne.symm))
    rcases hext with hle | hge <;> linarith
  · exact hclear w hwS hi

/-! ## Section 6: Lean17K 总装配定理与 `DT.counterexample` 衔接 -/

/-- **Lean17K 总装配定理**：
给定任意 `T : Mesh`、`hx, hy ∈ T.sites`、`Clear T.sites x y`、`¬ T.edge x y` 与 `Crossed T x y`：
构造包含起点三角形 `△ b₀ a₀ x` 和全部推进三角形的**完整有限有序空圆三角形序列** `fullTriSeq s ts`，
同时证明：
1. 相邻三角形共享一条被 `x → y` 严格横截的网格边；
2. 起点邻接 `x`、末端邻接 `y` 且具唯一前侧极大空圆；
3. 空圆心投影沿查询方向严格推进或重合（含起点→首项）、全局弱单调、全部投影落在 `x, y` 之间；
4. 精确终止步数 `ts.length = (crossedCutsPairs T x y).card` 及多项式上界 `≤ 1 + T.sites.card^2`；
5. 链上无向边互异、完备无遗漏覆盖所有穿越边；
6. 共线范围刻画（严格非退化、非末项第三顶点不与查询线共线、`turn x y τ.w = 0 →` 末项且 `τ.w = y`）。 -/
theorem full_ordered_tri_chain_of_crossed {T : Mesh} {x y : P}
    (hx : x ∈ T.sites) (hy : y ∈ T.sites) (hclear : Clear T.sites x y) (hno : ¬ T.edge x y)
    (hcross : Crossed T x y) :
    ∃ (a₀ b₀ : P) (s : OrderedTri T) (ts : List (CrossTri T x y)),
      let seq := fullTriSeq s ts
      T.edge a₀ b₀ ∧ Cuts x y a₀ b₀ ∧
      s.v0 = b₀ ∧ s.v1 = a₀ ∧ s.v2 = x ∧
      T.edge x a₀ ∧ T.edge x b₀ ∧
      IsCrossChain T x y ts a₀ b₀ ∧
      seq.IsChain (fun t₁ t₂ =>
        ∃ u v : P, T.edge u v ∧ Cuts x y u v ∧ t₁.HasEdge u v ∧ t₂.HasEdge u v) ∧
      seq.IsChain (fun t₁ t₂ => 0 < ⟪t₂.c - t₁.c, y - x⟫ ∨ t₁.c = t₂.c) ∧
      seq.Pairwise (fun t₁ t₂ => 0 ≤ ⟪t₂.c - t₁.c, y - x⟫) ∧
      (∀ t ∈ seq, 0 < ⟪t.c - x, y - x⟫ ∧ 0 < ⟪t.c - y, x - y⟫) ∧
      (∃ τ : CrossTri T x y, ts.getLast? = some τ ∧ τ.w = y ∧
        T.edge τ.a y ∧ T.edge τ.b y ∧ 0 < turn τ.a τ.b y ∧
        dist τ.c y = dist τ.c τ.a ∧
        (∀ z ∈ T.sites, dist τ.c y ≤ dist τ.c z) ∧
        (∀ D : Disk T, D.On τ.a τ.b → D.powr y = 0 →
          D.center = τ.c ∧ D.r2 = τ.disk.r2)) ∧
      ts.length = (crossedCutsPairs T x y).card ∧
      seq.length = 1 + (crossedCutsPairs T x y).card ∧
      seq.length ≤ 1 + T.sites.card * T.sites.card ∧
      (ts.map (fun τ => (τ.a, τ.b))).toFinset = crossedCutsPairs T x y ∧
      ts.Pairwise (fun τ₁ τ₂ =>
        (τ₁.a, τ₁.b) ≠ (τ₂.a, τ₂.b) ∧ (τ₁.a, τ₁.b) ≠ (τ₂.b, τ₂.a)) ∧
      (∀ k : ℕ, (hk : k < ts.length) → turn x y (ts[k]'hk).w = 0 →
        k + 1 = ts.length ∧ (ts[k]'hk).w = y) := by
  obtain ⟨a₀, b₀, e₀, hcuts₀, _, _, _, hfirst⟩ :=
    exists_first_crossed_edge hx hy hclear hno hcross
  obtain ⟨c₀, hxa, hxb, hcx, hcab, hc_emp, hmax⟩ :=
    start_triangle_adjacent_to_source hx hclear e₀ hcuts₀ hfirst
  let s : OrderedTri T := makeStartTri e₀ hcuts₀ hxa hxb hcx hcab hc_emp
  obtain ⟨ts, hchain⟩ := exists_crossChain_from_edge hy hclear e₀ hcuts₀
  obtain ⟨τ_last, hlast, hw_y, hay, hby, ht_y, hcy, _, hemp_y, _, _, huniq_y⟩ :=
    last_triangle_adjacent_to_target hchain
  have hlen_ts : ts.length = (crossedCutsPairs T x y).card :=
    length_eq_crossed_card hchain hfirst
  refine ⟨a₀, b₀, s, ts, e₀, hcuts₀, rfl, rfl, rfl, hxa, hxb, hchain,
    fullTriSeq_adj_shared_crossed_edge s rfl rfl hchain,
    fullTriSeq_isChain_disk_step e₀ hcuts₀ s rfl rfl hmax hchain,
    fullTriSeq_pairwise_disk_mono e₀ hcuts₀ s rfl rfl hmax hchain,
    fullTriSeq_all_disk_proj_between hx hy e₀ hcuts₀ s rfl rfl hchain,
    ⟨τ_last, hlast, hw_y, hay, hby, ht_y, hcy, hemp_y, huniq_y⟩,
    hlen_ts,
    by rw [fullTriSeq_length, hlen_ts],
    fullTriSeq_length_le_sites_sq s hchain hfirst,
    edge_finset_eq_all hchain hfirst,
    pairwise_undirected_edge_ne hchain,
    (chain_collinear_vertex_scope hchain).2.2⟩

/-- **与 `DT.counterexample` 衔接**：对任意 `1 ≤ U` 与 `¬ Universal U`，
极小反例 `(T, x, y)` 直接拥有完整有限有序空圆三角形序列、精确终止步数与末端唯一空圆邻接。 -/
theorem ordered_tri_chain_of_not_universal {U : ℝ} (hu : 1 ≤ U) (bad : ¬ Universal U) :
    ∃ (T : Mesh) (x y a₀ b₀ : P) (s : OrderedTri T) (ts : List (CrossTri T x y)),
      let seq := fullTriSeq s ts
      x ∈ T.sites ∧ y ∈ T.sites ∧ x ≠ y ∧ ¬ Short T U x y ∧
      s.v0 = b₀ ∧ s.v1 = a₀ ∧ s.v2 = x ∧
      T.edge x a₀ ∧ T.edge x b₀ ∧
      IsCrossChain T x y ts a₀ b₀ ∧
      seq.IsChain (fun t₁ t₂ =>
        ∃ u v : P, T.edge u v ∧ Cuts x y u v ∧ t₁.HasEdge u v ∧ t₂.HasEdge u v) ∧
      seq.IsChain (fun t₁ t₂ => 0 < ⟪t₂.c - t₁.c, y - x⟫ ∨ t₁.c = t₂.c) ∧
      (∃ τ : CrossTri T x y, ts.getLast? = some τ ∧ τ.w = y ∧
        T.edge τ.a y ∧ T.edge τ.b y ∧
        (∀ D : Disk T, D.On τ.a τ.b → D.powr y = 0 →
          D.center = τ.c ∧ D.r2 = τ.disk.r2)) ∧
      seq.length = 1 + (crossedCutsPairs T x y).card ∧
      seq.length ≤ 1 + T.sites.card * T.sites.card := by
  obtain ⟨T, x, hx, y, hy, hne, hclear, hno, hcross, hbad⟩ := counterexample hu bad
  obtain ⟨a₀, b₀, s, ts, _, _, hs0, hs1, hs2, hxa, hxb, hchain,
    hadj, hdisk_step, _, _, ⟨τ, hlast, hw, hay, hby, _, _, _, huniq⟩,
    _, hlen_eq, hlen_le, _, _, _⟩ :=
    full_ordered_tri_chain_of_crossed hx hy hclear hno hcross
  exact ⟨T, x, y, a₀, b₀, s, ts, hx, hy, hne, hbad,
    hs0, hs1, hs2, hxa, hxb, hchain, hadj, hdisk_step,
    ⟨τ, hlast, hw, hay, hby, huniq⟩, hlen_eq, hlen_le⟩

/-! ## Section 7: `#print axioms` 审计 -/

#print axioms center_eq_of_noncollinear
#print axioms disk_r2_eq_of_center_eq
#print axioms disk_powr_eq_of_center_eq
#print axioms inner_perp_query_eq
#print axioms start_to_first_disk_step
#print axioms start_disk_proj_between
#print axioms last_triangle_adjacent_to_target
#print axioms fullTriSeq_adj_shared_crossed_edge
#print axioms fullTriSeq_isChain_disk_step
#print axioms fullTriSeq_pairwise_disk_mono
#print axioms fullTriSeq_all_disk_proj_between
#print axioms pairwise_undirected_edge_ne
#print axioms edge_finset_eq
#print axioms length_eq_one_add_rem
#print axioms edge_finset_eq_all
#print axioms length_eq_crossed_card
#print axioms fullTriSeq_length_le_sites_sq
#print axioms cocircular_block_on_of_disk_on
#print axioms cocircular_block_full
#print axioms start_cocircular_with_chain
#print axioms no_collinear_overlapping_crossed_edge
#print axioms chain_collinear_vertex_scope
#print axioms not_clear_collinear_midpoint_obstacle
#print axioms clear_insert_collinear_extension
#print axioms full_ordered_tri_chain_of_crossed
#print axioms ordered_tri_chain_of_not_universal

end
end Lean17K
end DT
