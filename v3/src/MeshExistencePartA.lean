import Spoke
import Mathlib.Data.Finset.Powerset

/-!
# Lean13A: 初始 Mesh 存在性之一（极大无交空圆边子族、Mesh.maximal 归约、空圆共圆性与边界边必入选）

本模块位于独立命名空间 `DT.Lean13A`，对任意有限平面点集 `S : Finset P` 形式化并完整证明：

1. **基础性质**：
   - `inside_symm`、`inside_ne`、`emptyDisk_symm`
   - `circle_interior_lt`：圆周上两不同点的开线段内点严格落在圆内部
   - `emptyDisk_clear`：任意非退化 `EmptyDisk S x y` 边自动满足 `Clear S x y`

2. **空圆无交边子族与相对极大**：
   - `ValidEmptyPlane S E`：形式化 `ends`、`symm`、`clear`（导出）、`plane`、`empty`
   - `addEdge E x y` 与 `validEmptyPlane_addEdge`：向合法空圆无交子族加入一条兼容空圆边仍合法
   - `card_addEdge_of_not_mem`：加入未出现过的空圆边使边数严格加 2
   - `InclusionMaximal S E ↔ RelMaximal S E`：包含意义下的极大与兼容空圆边意义下的相对极大等价
   - `exists_relMaximal_extending` 与 `exists_relMaximal`：对任意有限点集 `S`（及任意合法初族 `E₀`），存在相对极大无交空圆边子族（并封装为 `PreMesh S`）

3. **归约 `Mesh.maximal` 到非空圆 `Clear` 弦被交叉的几何命题**：
   - `NonEmptyClearCrossed S E`：任意非空圆 `Clear` 弦被 `E` 中某条边交叉
   - `mesh_maximal_iff_nonEmptyClearCrossed`：对任意相对极大子族，`Mesh.maximal` 与 `NonEmptyClearCrossed` 等价
   - `PreMesh.toMesh` / `exists_mesh_of_nonEmptyClearCrossed`：由该几何命题直接构造完整的 `DT.Mesh`

4. **两条空圆边相交（真交）必共圆**：
   - `collinear_param`、`inside_along_iff`、`clear_collinear_inside_eq_edge`：共线 `Clear` 边若有公共内点则必为同一无向边
   - `clear_inside_iff_crosses`：两条不同无向 `Clear` 边有公共内点当且仅当横截真交 `Crosses`（亦等价于 `Cuts x y a b ∨ Cuts x y b a`）
   - `emptyDisk_intersect_cocircular_centers`：两条空圆边有公共内点则各自空圆均同时过四点
   - `unique_circle_of_noncollinear` & `emptyDisk_crosses_cocircular_unique`：两条空圆边真交（或不同无向边有公共内点）则四点共圆且两空圆必然重合（圆心与半径唯一相同）

5. **空圆面边界边必入选及三重等价刻画**：
   - `IsFaceBoundaryOn`、`IsFaceBoundaryEdge`、`IsStrictEmptyEdge`
   - `isFaceBoundaryEdge_not_crossed_by_emptyDisk`：空圆面边界边不与任何其他空圆边有公共内点
   - `isFaceBoundaryEdge_mem_relMaximal`：空圆面边界边必入选任意相对极大无交空圆边子族
   - `isFaceBoundaryEdge_mem_mesh`：空圆面边界边必属于任意以 `S` 为顶点集的 `DT.Mesh`
   - `cocircular_opposite_sides_cuts`：圆周上位于弦 `xy` 异侧的两点 `a, b` 所连弦必真交 `xy`
   - `isFaceBoundaryEdge_iff_unobstructed` & `isFaceBoundaryEdge_iff_mem_all_relMaximal`：
     对任意空圆边，`空圆面边界边 ↔ 不被任何空圆边真交 ↔ 属于每一个相对极大无交空圆边子族`
   - `exists_mesh_of_faceBoundary_crossing` & `exists_mesh_of_unobstructed_crossing`：
     向 B 组提供的无 `Mesh` 预设桥接接口（若每条非空圆 `Clear` 弦均被某条空圆面边界边或不可交叉空圆边交叉，则 `∃ T : DT.Mesh, T.sites = S`）

6. **退化情形与具体见证/反例**：
   - `exists_mesh_of_collinear`：任意共线有限点集自动无非空圆 `Clear` 弦，直接存在 `DT.Mesh`
   - `square_diagonal_not_faceBoundary`：单位正方形共圆四点中对角线是空圆边但非边界边，且存在不含该对角线的极大子族
   - `rhombus_nonEmptyClear_crossed`：扁菱形中长对角线是非空圆 `Clear` 弦，被短对角线（严格空圆边/空圆面边界边）横截
-/

open scoped RealInnerProductSpace

namespace DT
namespace Lean13A
noncomputable section

/-! ## 1. 基础几何与 `EmptyDisk` 蕴含 `Clear` -/

theorem inside_symm {x z y : P} (h : Inside x z y) : Inside y z x := by
  obtain ⟨hzx, hzy, hbet⟩ := h
  refine ⟨hzy, hzx, ?_⟩
  unfold Between at *
  rw [dist_comm y x, hbet, dist_comm x z, dist_comm z y, add_comm]

theorem inside_ne {x z y : P} (h : Inside x z y) : x ≠ y := by
  intro hxy
  subst hxy
  obtain ⟨hzx, _, hbet⟩ := h
  unfold Between at hbet
  have hpos : 0 < dist x z := dist_pos.mpr hzx.symm
  have hnn : 0 ≤ dist z x := dist_nonneg
  rw [dist_self] at hbet
  linarith

theorem emptyDisk_symm {S : Finset P} {x y : P} (h : EmptyDisk S x y) : EmptyDisk S y x := by
  obtain ⟨c, heq, hS⟩ := h
  exact ⟨c, heq.symm, fun z hz => heq ▸ hS z hz⟩

/-- 圆周上两不同点所连开线段的任意内点严格落在圆内部。 -/
theorem circle_interior_lt {c x y z : P} (hxy : x ≠ y) (heq : dist c x = dist c y)
    (hz : Inside x z y) : dist c z < dist c x := by
  obtain ⟨t, ht0, ht1, rfl⟩ := param hz
  have hv := variance x y c t
  have hprod : 0 < t * (1 - t) * dist x y ^ 2 :=
    mul_pos (mul_pos ht0 (sub_pos.mpr ht1)) (pow_pos (dist_pos.mpr hxy) 2)
  have hsq : dist c (along x y t) ^ 2 < dist c x ^ 2 := by
    rw [hv, ← heq]
    nlinarith
  have hnn1 : 0 ≤ dist c (along x y t) := dist_nonneg
  have hnn2 : 0 ≤ dist c x := dist_nonneg
  nlinarith

/-- 任意非退化 `EmptyDisk` 边自动满足 `Clear`。 -/
theorem emptyDisk_clear {S : Finset P} {x y : P} (hxy : x ≠ y) (h : EmptyDisk S x y) :
    Clear S x y := by
  obtain ⟨c, heq, hS⟩ := h
  intro z hz hin
  have hlt := circle_interior_lt hxy heq hin
  have hge := hS z hz
  linarith

/-! ## 2. 空圆无交边子族（`ValidEmptyPlane`）与加入兼容空圆边 -/

/-- 由有向对有限集诱导的边关系。 -/
def edgeRel (E : Finset (P × P)) (x y : P) : Prop := (x, y) ∈ E

/-- `S` 上的候选空圆边（两不同顶点且满足 `EmptyDisk`）。 -/
def IsEmptyEdge (S : Finset P) (x y : P) : Prop :=
  x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ EmptyDisk S x y

theorem isEmptyEdge_symm {S : Finset P} {x y : P} (h : IsEmptyEdge S x y) :
    IsEmptyEdge S y x :=
  ⟨h.2.1, h.1, h.2.2.1.symm, emptyDisk_symm h.2.2.2⟩

/-- 合法空圆无交边子族：满足 `ends`、`symm`、`empty`、`plane`（`clear` 由 `empty` 导出）。 -/
structure ValidEmptyPlane (S : Finset P) (E : Finset (P × P)) : Prop where
  ends : ∀ {x y}, (x, y) ∈ E → x ∈ S ∧ y ∈ S ∧ x ≠ y
  symm : ∀ {x y}, (x, y) ∈ E → (y, x) ∈ E
  empty : ∀ {x y}, (x, y) ∈ E → EmptyDisk S x y
  plane : ∀ {x y a b}, (x, y) ∈ E → (a, b) ∈ E → ∀ z, Inside x z y → Inside a z b →
    (x = a ∧ y = b) ∨ (x = b ∧ y = a)

theorem ValidEmptyPlane.clear {S : Finset P} {E : Finset (P × P)}
    (hE : ValidEmptyPlane S E) {x y : P} (h : (x, y) ∈ E) : Clear S x y :=
  emptyDisk_clear (hE.ends h).2.2 (hE.empty h)

theorem validEmptyPlane_empty (S : Finset P) : ValidEmptyPlane S ∅ where
  ends := by intro x y h; simp at h
  symm := by intro x y h; simp at h
  empty := by intro x y h; simp at h
  plane := by intro x y a b h; simp at h

/-- 对称地向边集加入一条无向边 `{(x, y), (y, x)}`。 -/
def addEdge (E : Finset (P × P)) (x y : P) : Finset (P × P) :=
  insert (x, y) (insert (y, x) E)

theorem mem_addEdge {E : Finset (P × P)} {x y u v : P} :
    (u, v) ∈ addEdge E x y ↔ (u = x ∧ v = y) ∨ (u = y ∧ v = x) ∨ (u, v) ∈ E := by
  simp [addEdge, Prod.mk.injEq]

theorem subset_addEdge (E : Finset (P × P)) (x y : P) : E ⊆ addEdge E x y := by
  intro p hp
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp)

/-- 向合法空圆无交子族加入一条兼容空圆边，结果仍为合法空圆无交子族。 -/
theorem validEmptyPlane_addEdge {S : Finset P} {E : Finset (P × P)} {x y : P}
    (hE : ValidEmptyPlane S E)
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y)
    (hed : EmptyDisk S x y)
    (hcomp : Compatible (edgeRel E) x y) :
    ValidEmptyPlane S (addEdge E x y) where
  ends := by
    intro u v huv
    rcases mem_addEdge.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hmem
    · exact ⟨hx, hy, hne⟩
    · exact ⟨hy, hx, hne.symm⟩
    · exact hE.ends hmem
  symm := by
    intro u v huv
    rw [mem_addEdge] at huv ⊢
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hmem
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (hE.symm hmem))
  empty := by
    intro u v huv
    rcases mem_addEdge.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hmem
    · exact hed
    · exact emptyDisk_symm hed
    · exact hE.empty hmem
  plane := by
    intro u v a b huv hab z hz1 hz2
    rcases mem_addEdge.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | huvE
    · rcases mem_addEdge.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | habE
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact (hcomp a b habE z hz1 hz2).elim
    · rcases mem_addEdge.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | habE
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact (hcomp a b habE z (inside_symm hz1) hz2).elim
    · rcases mem_addEdge.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | habE
      · exact (hcomp u v huvE z hz2 hz1).elim
      · exact (hcomp u v huvE z (inside_symm hz2) hz1).elim
      · exact hE.plane huvE habE z hz1 hz2

/-- 加入一条新边使有向边基数严格增加 2。 -/
theorem card_addEdge_of_not_mem {S : Finset P} {E : Finset (P × P)} {x y : P}
    (hE : ValidEmptyPlane S E) (hne : x ≠ y) (hnot : (x, y) ∉ E) :
    (addEdge E x y).card = E.card + 2 := by
  have hnot_rev : (y, x) ∉ E := fun h => hnot (hE.symm h)
  have hpair_ne : (x, y) ≠ (y, x) := fun h => hne (Prod.mk.inj h).1
  have hnot_ins : (x, y) ∉ insert (y, x) E := by
    simp [hpair_ne, hnot]
  unfold addEdge
  rw [Finset.card_insert_of_notMem hnot_ins, Finset.card_insert_of_notMem hnot_rev]

/-- 单边子族 `{(a, b), (b, a)}` 对任意空圆边均合法。 -/
theorem validEmptyPlane_single {S : Finset P} {a b : P} (h : IsEmptyEdge S a b) :
    ValidEmptyPlane S (addEdge ∅ a b) :=
  validEmptyPlane_addEdge (validEmptyPlane_empty S) h.1 h.2.1 h.2.2.1 h.2.2.2
    (fun _ _ hab => by simp [edgeRel] at hab)

/-! ## 3. 相对极大与存在性 -/

/-- 包含意义下的极大无交空圆边子族。 -/
def InclusionMaximal (S : Finset P) (E : Finset (P × P)) : Prop :=
  ValidEmptyPlane S E ∧ ∀ E', ValidEmptyPlane S E' → E ⊆ E' → E' = E

/-- 相对极大：对全部空圆边而言，凡与 `E` 兼容者均已入选 `E`。 -/
def RelMaximal (S : Finset P) (E : Finset (P × P)) : Prop :=
  ValidEmptyPlane S E ∧
    ∀ {x y}, x ∈ S → y ∈ S → x ≠ y → EmptyDisk S x y → Compatible (edgeRel E) x y → (x, y) ∈ E

/-- 包含极大与相对极大完全等价。 -/
theorem inclusionMaximal_iff_relMaximal {S : Finset P} {E : Finset (P × P)} :
    InclusionMaximal S E ↔ RelMaximal S E := by
  constructor
  · rintro ⟨hE, hmax⟩
    refine ⟨hE, fun {x y} hx hy hne hed hcomp => ?_⟩
    by_contra hnot
    have hE' := validEmptyPlane_addEdge hE hx hy hne hed hcomp
    have heq := hmax (addEdge E x y) hE' (subset_addEdge E x y)
    have hcard := card_addEdge_of_not_mem hE hne hnot
    rw [heq] at hcard
    omega
  · rintro ⟨hE, hrel⟩
    refine ⟨hE, fun E' hE' hsub => ?_⟩
    apply Finset.Subset.antisymm _ hsub
    intro p hp
    rcases p with ⟨x, y⟩
    by_contra hnot
    have ⟨hx, hy, hne⟩ := hE'.ends hp
    have hed := hE'.empty hp
    have hcomp : Compatible (edgeRel E) x y := by
      intro a b hab z hz1 hz2
      rcases hE'.plane hp (hsub hab) z hz1 hz2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnot hab
      · exact hnot (hE.symm hab)
    exact hnot (hrel hx hy hne hed hcomp)

/-- `S` 上的全部空圆有向边有限集。 -/
def allEmptyEdges (S : Finset P) : Finset (P × P) :=
  open Classical in
  (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ EmptyDisk S p.1 p.2)

theorem subset_allEmptyEdges_of_valid {S : Finset P} {E : Finset (P × P)}
    (hE : ValidEmptyPlane S E) : E ⊆ allEmptyEdges S := by
  intro p hp
  rcases p with ⟨x, y⟩
  have ⟨hx, hy, hne⟩ := hE.ends hp
  have hed := hE.empty hp
  unfold allEmptyEdges
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hne, hed⟩

/-- 任意合法空圆无交边子族 `E₀` 都可扩充为相对极大的空圆无交边子族。 -/
theorem exists_relMaximal_extending {S : Finset P} {E0 : Finset (P × P)}
    (hE0 : ValidEmptyPlane S E0) :
    ∃ E : Finset (P × P), E0 ⊆ E ∧ RelMaximal S E := by
  classical
  let F : Finset (Finset (P × P)) :=
    (allEmptyEdges S).powerset.filter (fun E => E0 ⊆ E ∧ ValidEmptyPlane S E)
  have hE0F : E0 ∈ F :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (subset_allEmptyEdges_of_valid hE0), Finset.Subset.rfl, hE0⟩
  obtain ⟨E, hEF, hmax⟩ := Finset.exists_max_image F Finset.card ⟨E0, hE0F⟩
  obtain ⟨_, hsub0, hE⟩ := Finset.mem_filter.mp hEF
  have hinc : InclusionMaximal S E := by
    refine ⟨hE, fun E' hE' hsub => ?_⟩
    have hE'F : E' ∈ F :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (subset_allEmptyEdges_of_valid hE'), hsub0.trans hsub, hE'⟩
    have hle : E'.card ≤ E.card := hmax E' hE'F
    exact (Finset.eq_of_subset_of_card_le hsub hle).symm
  exact ⟨E, hsub0, inclusionMaximal_iff_relMaximal.mp hinc⟩

/-- 任意有限平面点集 `S` 都存在相对极大无交空圆边子族。 -/
theorem exists_relMaximal (S : Finset P) :
    ∃ E : Finset (P × P), RelMaximal S E := by
  obtain ⟨E, _, hrel⟩ := exists_relMaximal_extending (validEmptyPlane_empty S)
  exact ⟨E, hrel⟩

/-- 预三角剖分结构：具备 `DT.Mesh` 除 `Mesh.maximal` 外全部字段，以及空圆边上的相对极大性。 -/
structure PreMesh (S : Finset P) where
  edge : P → P → Prop
  ends : ∀ {x y}, edge x y → x ∈ S ∧ y ∈ S ∧ x ≠ y
  symm : ∀ {x y}, edge x y → edge y x
  clear : ∀ {x y}, edge x y → Clear S x y
  plane : ∀ {x y a b}, edge x y → edge a b → ∀ z, Inside x z y → Inside a z b →
    (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  empty : ∀ {x y}, edge x y → EmptyDisk S x y
  relMaximal : ∀ {x y}, x ∈ S → y ∈ S → x ≠ y → EmptyDisk S x y →
    Compatible edge x y → edge x y

def PreMesh.ofRelMaximal {S : Finset P} {E : Finset (P × P)} (h : RelMaximal S E) :
    PreMesh S where
  edge := edgeRel E
  ends := h.1.ends
  symm := h.1.symm
  clear := h.1.clear
  plane := h.1.plane
  empty := h.1.empty
  relMaximal := h.2

theorem exists_preMesh (S : Finset P) : Nonempty (PreMesh S) := by
  obtain ⟨E, hrel⟩ := exists_relMaximal S
  exact ⟨PreMesh.ofRelMaximal hrel⟩

/-! ## 4. 归约 `Mesh.maximal` 到非空圆 `Clear` 弦被交叉 -/

/-- 几何命题：任意非空圆 `Clear` 弦都被边集 `E` 中某条边在内部交叉。 -/
def NonEmptyClearCrossed (S : Finset P) (E : P → P → Prop) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Clear S x y → ¬ EmptyDisk S x y →
    ∃ a b, E a b ∧ ∃ z, Inside x z y ∧ Inside a z b

/-- 归约等价定理：对任意 `PreMesh S`，`Mesh.maximal` 成立当且仅当 `NonEmptyClearCrossed S M.edge`。 -/
theorem preMesh_maximal_iff_nonEmptyClearCrossed {S : Finset P} (M : PreMesh S) :
    (∀ {x y}, x ∈ S → y ∈ S → x ≠ y → Clear S x y → Compatible M.edge x y → M.edge x y) ↔
      NonEmptyClearCrossed S M.edge := by
  constructor
  · intro hmax x hx y hy hne hcl hnot
    by_contra hno
    have hcomp : Compatible M.edge x y := by
      intro a b hab z hz1 hz2
      exact hno ⟨a, b, hab, z, hz1, hz2⟩
    exact hnot (M.empty (hmax hx hy hne hcl hcomp))
  · intro hcross x y hx hy hne hcl hcomp
    by_cases hed : EmptyDisk S x y
    · exact M.relMaximal hx hy hne hed hcomp
    · obtain ⟨a, b, hab, z, hz1, hz2⟩ := hcross x hx y hy hne hcl hed
      exact (hcomp a b hab z hz1 hz2).elim

/-- 对 `RelMaximal S E` 的等价表述。 -/
theorem relMaximal_maximal_iff_nonEmptyClearCrossed {S : Finset P} {E : Finset (P × P)}
    (h : RelMaximal S E) :
    (∀ {x y}, x ∈ S → y ∈ S → x ≠ y → Clear S x y → Compatible (edgeRel E) x y → edgeRel E x y) ↔
      NonEmptyClearCrossed S (edgeRel E) :=
  preMesh_maximal_iff_nonEmptyClearCrossed (PreMesh.ofRelMaximal h)

/-- 由 `PreMesh S` 与 `NonEmptyClearCrossed` 直接构造完整 `DT.Mesh`。 -/
def PreMesh.toMesh {S : Finset P} (M : PreMesh S) (hcross : NonEmptyClearCrossed S M.edge) :
    Mesh where
  sites := S
  edge := M.edge
  ends := M.ends
  symm := M.symm
  clear := M.clear
  plane := M.plane
  maximal := (preMesh_maximal_iff_nonEmptyClearCrossed M).mpr hcross
  empty := M.empty

theorem PreMesh.toMesh_sites {S : Finset P} (M : PreMesh S)
    (hcross : NonEmptyClearCrossed S M.edge) : (M.toMesh hcross).sites = S := rfl

theorem PreMesh.toMesh_edge {S : Finset P} (M : PreMesh S)
    (hcross : NonEmptyClearCrossed S M.edge) : (M.toMesh hcross).edge = M.edge := rfl

/-- 存在性归约：若对某个相对极大子族成立 `NonEmptyClearCrossed`，则存在以 `S` 为顶点集的 `DT.Mesh`。 -/
theorem exists_mesh_of_relMaximal_crossed {S : Finset P} {E : Finset (P × P)}
    (hrel : RelMaximal S E) (hcross : NonEmptyClearCrossed S (edgeRel E)) :
    ∃ T : Mesh, T.sites = S ∧ T.edge = edgeRel E :=
  ⟨(PreMesh.ofRelMaximal hrel).toMesh hcross, rfl, rfl⟩

/-! ## 5. 共线退化消除、开线段相交与真交等价、两条空圆边相交必共圆 -/

theorem turn_self_left (x y : P) : turn x y x = 0 := by
  unfold turn; ring

theorem turn_self_right (x y : P) : turn x y y = 0 := by
  unfold turn; ring

theorem turn_swap_first (x y z : P) : turn y x z = -turn x y z := by
  unfold turn; ring

theorem turn_along (x y a b : P) (u : ℝ) :
    turn x y (along a b u) = (1 - u) * turn x y a + u * turn x y b := by
  simp only [turn, along, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem inside_turn_zero {x z y : P} (h : Inside x z y) : turn x y z = 0 := by
  obtain ⟨t, _, _, rfl⟩ := param h
  rw [turn_along, turn_self_left, turn_self_right]
  ring

/-- 直线 `xy` 上的点（`turn x y p = 0` 且 `x ≠ y`）可写成 `along x y t`。 -/
theorem collinear_param {x y p : P} (hne : x ≠ y) (ht : turn x y p = 0) :
    ∃ t : ℝ, p = along x y t := by
  let d2 : ℝ := (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2
  have hd2_pos : 0 < d2 := by
    by_contra hle
    push Not at hle
    have h0 : y 0 - x 0 = 0 := by nlinarith [sq_nonneg (y 0 - x 0), sq_nonneg (y 1 - x 1)]
    have h1 : y 1 - x 1 = 0 := by nlinarith [sq_nonneg (y 0 - x 0), sq_nonneg (y 1 - x 1)]
    apply hne
    apply PiLp.ext
    intro i
    fin_cases i <;> dsimp <;> linarith
  let t : ℝ := ((p 0 - x 0) * (y 0 - x 0) + (p 1 - x 1) * (y 1 - x 1)) / d2
  refine ⟨t, ?_⟩
  apply PiLp.ext
  intro i
  simp only [along, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have ht_mul : d2 * t = (p 0 - x 0) * (y 0 - x 0) + (p 1 - x 1) * (y 1 - x 1) :=
    mul_div_cancel₀ _ hd2_pos.ne'
  apply mul_left_cancel₀ hd2_pos.ne'
  unfold turn at ht
  fin_cases i
  · dsimp
    have hkey : d2 * p 0 - d2 * ((1 - t) * x 0 + t * y 0) =
        -(y 1 - x 1) * ((y 0 - x 0) * (p 1 - x 1) - (y 1 - x 1) * (p 0 - x 0)) := by
      have : d2 * ((1 - t) * x 0 + t * y 0) = d2 * x 0 + (d2 * t) * (y 0 - x 0) := by ring
      rw [this, ht_mul]
      dsimp only [d2]
      ring
    rw [ht, mul_zero] at hkey
    linarith
  · dsimp
    have hkey : d2 * p 1 - d2 * ((1 - t) * x 1 + t * y 1) =
        (y 0 - x 0) * ((y 0 - x 0) * (p 1 - x 1) - (y 1 - x 1) * (p 0 - x 0)) := by
      have : d2 * ((1 - t) * x 1 + t * y 1) = d2 * x 1 + (d2 * t) * (y 1 - x 1) := by ring
      rw [this, ht_mul]
      dsimp only [d2]
      ring
    rw [ht, mul_zero] at hkey
    linarith

theorem along_zero (x y : P) : along x y 0 = x := by
  unfold along; module

theorem along_one (x y : P) : along x y 1 = y := by
  unfold along; module

theorem along_dist (x y : P) (α β : ℝ) :
    dist (along x y α) (along x y β) = |α - β| * dist x y := by
  rw [dist_eq_norm, dist_eq_norm,
    show along x y α - along x y β = (α - β) • (y - x) by unfold along; module,
    norm_smul, Real.norm_eq_abs, norm_sub_rev]

theorem along_inj {x y : P} (hne : x ≠ y) {α β : ℝ} (h : along x y α = along x y β) :
    α = β := by
  have hd : dist (along x y α) (along x y β) = 0 := by rw [h, dist_self]
  rw [along_dist] at hd
  have hpos : 0 < dist x y := dist_pos.mpr hne
  have habs : |α - β| = 0 := (mul_eq_zero.mp hd).resolve_right hpos.ne'
  linarith [abs_eq_zero.mp habs]

/-- 同一直线上三点按参数刻画 `Inside`。 -/
theorem inside_along_iff {x y : P} (hne : x ≠ y) (α γ β : ℝ) :
    Inside (along x y α) (along x y γ) (along x y β) ↔ (α < γ ∧ γ < β) ∨ (β < γ ∧ γ < α) := by
  have hpos : 0 < dist x y := dist_pos.mpr hne
  constructor
  · rintro ⟨h1, h2, hbet⟩
    unfold Between at hbet
    rw [along_dist, along_dist, along_dist] at hbet
    have hga : γ ≠ α := fun e => h1 (by rw [e])
    have hgb : γ ≠ β := fun e => h2 (by rw [e])
    have heq : |α - β| = |α - γ| + |γ - β| := by
      have : |α - β| * dist x y = (|α - γ| + |γ - β|) * dist x y := by linarith
      exact mul_right_cancel₀ hpos.ne' this
    rcases lt_or_gt_of_ne hga with hlt | hgt
    · -- γ < α
      rcases lt_or_gt_of_ne hgb with hlt2 | hgt2
      · -- γ < α 且 γ < β，则 |α - β| < |α - γ| + |γ - β|
        rw [abs_of_pos (sub_pos.mpr hlt), abs_of_neg (sub_neg.mpr hlt2)] at heq
        rcases le_or_gt α β with hab | hab
        · rw [abs_of_nonpos (sub_nonpos.mpr hab)] at heq; linarith
        · rw [abs_of_pos (sub_pos.mpr hab)] at heq; linarith
      · exact Or.inr ⟨hgt2, hlt⟩
    · -- α < γ
      rcases lt_or_gt_of_ne hgb with hlt2 | hgt2
      · exact Or.inl ⟨hgt, hlt2⟩
      · -- α < γ 且 β < γ
        rw [abs_of_neg (sub_neg.mpr hgt), abs_of_pos (sub_pos.mpr hgt2)] at heq
        rcases le_or_gt α β with hab | hab
        · rw [abs_of_nonpos (sub_nonpos.mpr hab)] at heq; linarith
        · rw [abs_of_pos (sub_pos.mpr hab)] at heq; linarith
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨fun e => by linarith [along_inj hne e], fun e => by linarith [along_inj hne e], ?_⟩
      unfold Between
      rw [along_dist, along_dist, along_dist,
        abs_of_neg (by linarith : α - β < 0),
        abs_of_neg (by linarith : α - γ < 0),
        abs_of_neg (by linarith : γ - β < 0)]
      ring
    · refine ⟨fun e => by linarith [along_inj hne e], fun e => by linarith [along_inj hne e], ?_⟩
      unfold Between
      rw [along_dist, along_dist, along_dist,
        abs_of_pos (by linarith : 0 < α - β),
        abs_of_pos (by linarith : 0 < α - γ),
        abs_of_pos (by linarith : 0 < γ - β)]
      ring

/-- 共线退化消除：若两条 `Clear` 边有公共内点且一端点落在另一边直线上，则必为同一无向边。 -/
theorem clear_collinear_inside_eq_edge {S : Finset P} {x y a b z : P}
    (hx : x ∈ S) (hy : y ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (hcl1 : Clear S x y) (hcl2 : Clear S a b)
    (hz1 : Inside x z y) (hz2 : Inside a z b)
    (hcol : turn x y a = 0) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  have hne : x ≠ y := inside_ne hz1
  obtain ⟨t, ht0, ht1, hzt⟩ := param hz1
  obtain ⟨u, hu0, hu1, hzu⟩ := param hz2
  have htz : turn x y z = 0 := inside_turn_zero hz1
  have hcol_b : turn x y b = 0 := by
    have h1 := turn_along x y a b u
    rw [← hzu, htz, hcol] at h1
    have : u * turn x y b = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hu0.ne'
  obtain ⟨α, rfl⟩ := collinear_param hne hcol
  obtain ⟨β, rfl⟩ := collinear_param hne hcol_b
  have hza : Inside (along x y α) (along x y t) (along x y β) := hzt ▸ hz2
  have hord := (inside_along_iff hne α t β).mp hza
  rcases hord with ⟨hαt, htβ⟩ | ⟨hβt, htα⟩
  · have hα0 : α = 0 := by
      rcases lt_trichotomy α 0 with hlt | heq | hgt
      · exfalso
        have hinx : Inside (along x y α) x (along x y β) := by
          simpa [along_zero] using (inside_along_iff hne α 0 β).mpr (Or.inl ⟨hlt, by linarith⟩)
        exact hcl2 x hx hinx
      · exact heq
      · exfalso
        have hina : Inside x (along x y α) y := by
          simpa [along_zero, along_one] using
            (inside_along_iff hne 0 α 1).mpr (Or.inl ⟨hgt, by linarith⟩)
        exact hcl1 (along x y α) ha hina
    have hβ1 : β = 1 := by
      rcases lt_trichotomy β 1 with hlt | heq | hgt
      · exfalso
        have hinb : Inside x (along x y β) y := by
          simpa [along_zero, along_one] using
            (inside_along_iff hne 0 β 1).mpr (Or.inl ⟨by linarith, hlt⟩)
        exact hcl1 (along x y β) hb hinb
      · exact heq
      · exfalso
        have hiny : Inside (along x y α) y (along x y β) := by
          simpa [along_one] using (inside_along_iff hne α 1 β).mpr (Or.inl ⟨by linarith, hgt⟩)
        exact hcl2 y hy hiny
    left
    rw [hα0, hβ1, along_zero, along_one]
    exact ⟨rfl, rfl⟩
  · have hβ0 : β = 0 := by
      rcases lt_trichotomy β 0 with hlt | heq | hgt
      · exfalso
        have hinx : Inside (along x y α) x (along x y β) := by
          simpa [along_zero] using (inside_along_iff hne α 0 β).mpr (Or.inr ⟨hlt, by linarith⟩)
        exact hcl2 x hx hinx
      · exact heq
      · exfalso
        have hinb : Inside x (along x y β) y := by
          simpa [along_zero, along_one] using
            (inside_along_iff hne 0 β 1).mpr (Or.inl ⟨hgt, by linarith⟩)
        exact hcl1 (along x y β) hb hinb
    have hα1 : α = 1 := by
      rcases lt_trichotomy α 1 with hlt | heq | hgt
      · exfalso
        have hina : Inside x (along x y α) y := by
          simpa [along_zero, along_one] using
            (inside_along_iff hne 0 α 1).mpr (Or.inl ⟨by linarith, hlt⟩)
        exact hcl1 (along x y α) ha hina
      · exact heq
      · exfalso
        have hiny : Inside (along x y α) y (along x y β) := by
          simpa [along_one] using (inside_along_iff hne α 1 β).mpr (Or.inr ⟨by linarith, hgt⟩)
        exact hcl2 y hy hiny
    right
    rw [hβ0, hα1, along_zero, along_one]
    exact ⟨rfl, rfl⟩

/-- 两条不同无向 `Clear` 边若有公共内点，则必横截真交（`Crosses`）。 -/
theorem clear_inside_implies_crosses {S : Finset P} {x y a b z : P}
    (hx : x ∈ S) (hy : y ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (hcl1 : Clear S x y) (hcl2 : Clear S a b)
    (hz1 : Inside x z y) (hz2 : Inside a z b)
    (hdiff : ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a))) :
    Crosses x y a b := by
  have hta_ne : turn x y a ≠ 0 := fun h0 =>
    hdiff (clear_collinear_inside_eq_edge hx hy ha hb hcl1 hcl2 hz1 hz2 h0)
  have htx_ne : turn a b x ≠ 0 := by
    intro h0
    rcases clear_collinear_inside_eq_edge ha hb hx hy hcl2 hcl1 hz2 hz1 h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hdiff (Or.inl ⟨rfl, rfl⟩)
    · exact hdiff (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨u, hu0, hu1, hzu⟩ := param hz2
  obtain ⟨t, ht0, ht1, hzt⟩ := param hz1
  have hprod1 : turn x y a * turn x y b < 0 := by
    have h1 := turn_along x y a b u
    rw [← hzu, inside_turn_zero hz1] at h1
    have hsq : 0 < turn x y a ^ 2 := sq_pos_of_ne_zero hta_ne
    have hmul : u * (turn x y a * turn x y b) = -(1 - u) * turn x y a ^ 2 := by
      have : u * turn x y b = -(1 - u) * turn x y a := by linarith
      calc u * (turn x y a * turn x y b) = turn x y a * (u * turn x y b) := by ring
        _ = turn x y a * (-(1 - u) * turn x y a) := by rw [this]
        _ = -(1 - u) * turn x y a ^ 2 := by ring
    have hneg : u * (turn x y a * turn x y b) < 0 := by
      rw [hmul]
      nlinarith
    nlinarith
  have hprod2 : turn a b x * turn a b y < 0 := by
    have h1 := turn_along a b x y t
    rw [← hzt, inside_turn_zero hz2] at h1
    have hsq : 0 < turn a b x ^ 2 := sq_pos_of_ne_zero htx_ne
    have hmul : t * (turn a b x * turn a b y) = -(1 - t) * turn a b x ^ 2 := by
      have : t * turn a b y = -(1 - t) * turn a b x := by linarith
      calc t * (turn a b x * turn a b y) = turn a b x * (t * turn a b y) := by ring
        _ = turn a b x * (-(1 - t) * turn a b x) := by rw [this]
        _ = -(1 - t) * turn a b x ^ 2 := by ring
    have hneg : t * (turn a b x * turn a b y) < 0 := by
      rw [hmul]
      nlinarith
    nlinarith
  exact ⟨hprod1, hprod2⟩

/-- 横截真交 `Crosses` 必推出存在公共内点（且两无向边不同）。 -/
theorem crosses_implies_inside {x y a b : P} (h : Crosses x y a b) :
    ∃ z, Inside x z y ∧ Inside a z b := by
  rcases proper_cut h.1 h.2 with hcut | hcut
  · exact cuts_intersect hcut
  · obtain ⟨z, hz1, hz2⟩ := cuts_intersect hcut
    exact ⟨z, hz1, inside_symm hz2⟩

theorem crosses_ne_edge {x y a b : P} (h : Crosses x y a b) :
    ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · have := h.1; rw [turn_self_left, zero_mul] at this; exact lt_irrefl 0 this
  · have := h.1; rw [turn_self_right, zero_mul] at this; exact lt_irrefl 0 this

/-- 两条不同无向 `Clear` 边有公共内点当且仅当横截真交 `Crosses`。 -/
theorem clear_inside_iff_crosses {S : Finset P} {x y a b : P}
    (hx : x ∈ S) (hy : y ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (hcl1 : Clear S x y) (hcl2 : Clear S a b)
    (hdiff : ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a))) :
    (∃ z, Inside x z y ∧ Inside a z b) ↔ Crosses x y a b :=
  ⟨fun ⟨_, hz1, hz2⟩ => clear_inside_implies_crosses hx hy ha hb hcl1 hcl2 hz1 hz2 hdiff,
   crosses_implies_inside⟩

/-- 点相对于圆 `(c, r2)` 的幂（不依赖 `DT.Mesh`）。 -/
def circPow (c : P) (r2 : ℝ) (p : P) : ℝ := dist c p ^ 2 - r2

theorem circPow_affine (c1 c2 : P) (r12 r22 : ℝ) (a b : P) (t : ℝ) :
    circPow c1 r12 (along a b t) - circPow c2 r22 (along a b t) =
      (1 - t) * (circPow c1 r12 a - circPow c2 r22 a) +
      t * (circPow c1 r12 b - circPow c2 r22 b) := by
  unfold circPow
  rw [variance, variance]
  ring

/-- 两条空圆边若有公共内点，则两者的任意空圆都同时经过四个端点。 -/
theorem emptyDisk_intersect_cocircular_centers {S : Finset P} {x y a b z c1 c2 : P}
    (hx : x ∈ S) (hy : y ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (hc1_eq : dist c1 x = dist c1 y) (hc1_empty : ∀ p ∈ S, dist c1 x ≤ dist c1 p)
    (hc2_eq : dist c2 a = dist c2 b) (hc2_empty : ∀ p ∈ S, dist c2 a ≤ dist c2 p)
    (hz1 : Inside x z y) (hz2 : Inside a z b) :
    dist c1 a = dist c1 x ∧ dist c1 b = dist c1 x ∧
      dist c2 x = dist c2 a ∧ dist c2 y = dist c2 a := by
  let r12 : ℝ := dist c1 x ^ 2
  let r22 : ℝ := dist c2 a ^ 2
  have hp1_x : circPow c1 r12 x = 0 := sub_self _
  have hp1_y : circPow c1 r12 y = 0 := by unfold circPow; rw [← hc1_eq]; exact sub_self _
  have hp2_a : circPow c2 r22 a = 0 := sub_self _
  have hp2_b : circPow c2 r22 b = 0 := by unfold circPow; rw [← hc2_eq]; exact sub_self _
  have hp1_a : 0 ≤ circPow c1 r12 a :=
    sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg (hc1_empty a ha) 2)
  have hp1_b : 0 ≤ circPow c1 r12 b :=
    sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg (hc1_empty b hb) 2)
  have hp2_x : 0 ≤ circPow c2 r22 x :=
    sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg (hc2_empty x hx) 2)
  have hp2_y : 0 ≤ circPow c2 r22 y :=
    sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg (hc2_empty y hy) 2)
  obtain ⟨t, ht0, ht1, rfl⟩ := param hz1
  obtain ⟨u, hu0, hu1, hzu⟩ := param hz2
  have hdiff1 : circPow c1 r12 (along x y t) - circPow c2 r22 (along x y t) =
      -(1 - t) * circPow c2 r22 x - t * circPow c2 r22 y := by
    rw [circPow_affine, hp1_x, hp1_y]
    ring
  have hdiff2 : circPow c2 r22 (along x y t) - circPow c1 r12 (along x y t) =
      -(1 - u) * circPow c1 r12 a - u * circPow c1 r12 b := by
    rw [hzu, circPow_affine, hp2_a, hp2_b]
    ring
  have hle1 : circPow c1 r12 (along x y t) ≤ circPow c2 r22 (along x y t) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1.le) hp2_x, mul_nonneg ht0.le hp2_y]
  have hle2 : circPow c2 r22 (along x y t) ≤ circPow c1 r12 (along x y t) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu1.le) hp1_a, mul_nonneg hu0.le hp1_b]
  have heq : circPow c1 r12 (along x y t) = circPow c2 r22 (along x y t) := le_antisymm hle1 hle2
  have hz_a : circPow c1 r12 a = 0 := by
    by_contra hne
    have hpos := mul_pos (sub_pos.mpr hu1) (lt_of_le_of_ne hp1_a (Ne.symm hne))
    nlinarith [mul_nonneg hu0.le hp1_b]
  have hz_b : circPow c1 r12 b = 0 := by
    by_contra hne
    have hpos := mul_pos hu0 (lt_of_le_of_ne hp1_b (Ne.symm hne))
    nlinarith [mul_nonneg (sub_nonneg.mpr hu1.le) hp1_a]
  have hz_x : circPow c2 r22 x = 0 := by
    by_contra hne
    have hpos := mul_pos (sub_pos.mpr ht1) (lt_of_le_of_ne hp2_x (Ne.symm hne))
    nlinarith [mul_nonneg ht0.le hp2_y]
  have hz_y : circPow c2 r22 y = 0 := by
    by_contra hne
    have hpos := mul_pos ht0 (lt_of_le_of_ne hp2_y (Ne.symm hne))
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1.le) hp2_x]
  have sq_eq_imp : ∀ {p q : ℝ}, 0 ≤ p → 0 ≤ q → p ^ 2 - q ^ 2 = 0 → p = q := by
    intro p q hp hq h
    nlinarith
  exact ⟨sq_eq_imp dist_nonneg dist_nonneg hz_a,
         sq_eq_imp dist_nonneg dist_nonneg hz_b,
         sq_eq_imp dist_nonneg dist_nonneg hz_x,
         sq_eq_imp dist_nonneg dist_nonneg hz_y⟩

/-- 不共线三点唯一确定外接圆心。 -/
theorem unique_circle_of_noncollinear {x y a c1 c2 : P} (hnc : turn x y a ≠ 0)
    (h1y : dist c1 x = dist c1 y) (h1a : dist c1 x = dist c1 a)
    (h2y : dist c2 x = dist c2 y) (h2a : dist c2 x = dist c2 a) :
    c1 = c2 := by
  have hinner : ∀ p : P, dist c1 x = dist c1 p → dist c2 x = dist c2 p →
      ⟪c2 - c1, p⟫ = ⟪c2 - c1, x⟫ := by
    intro p hp1 hp2
    have h1 : dist c1 x ^ 2 = dist c1 p ^ 2 := by rw [hp1]
    have h2 : dist c2 x ^ 2 = dist c2 p ^ 2 := by rw [hp2]
    simp only [dist_eq_norm, norm_sub_sq_real] at h1 h2
    rw [inner_sub_left, inner_sub_left]
    linarith
  have ey : ⟪c2 - c1, y⟫ = ⟪c2 - c1, x⟫ := hinner y h1y h2y
  have ea : ⟪c2 - c1, a⟫ = ⟪c2 - c1, x⟫ := hinner a h1a h2a
  have hzero : c2 - c1 = 0 := by
    rcases lt_or_gt_of_ne hnc with hneg | hpos
    · have hpos' : 0 < turn y x a := by rw [turn_swap_first]; linarith
      exact unique_normal hpos' ey.symm (ea.trans ey.symm)
    · exact unique_normal hpos ey ea
  exact (sub_eq_zero.mp hzero).symm

/-- 两条空圆边真交必四点共圆，且两者的空圆完全重合（圆心与半径唯一相同）。 -/
theorem emptyDisk_crosses_cocircular_unique {S : Finset P} {x y a b c1 c2 : P}
    (hx : x ∈ S) (hy : y ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (hc1_eq : dist c1 x = dist c1 y) (hc1_empty : ∀ p ∈ S, dist c1 x ≤ dist c1 p)
    (hc2_eq : dist c2 a = dist c2 b) (hc2_empty : ∀ p ∈ S, dist c2 a ≤ dist c2 p)
    (hcross : Crosses x y a b) :
    c1 = c2 ∧
      dist c1 x = dist c1 y ∧ dist c1 x = dist c1 a ∧ dist c1 x = dist c1 b ∧
      ∀ p ∈ S, dist c1 x ≤ dist c1 p := by
  obtain ⟨z, hz1, hz2⟩ := crosses_implies_inside hcross
  obtain ⟨h1a, h1b, h2x, h2y⟩ :=
    emptyDisk_intersect_cocircular_centers hx hy ha hb hc1_eq hc1_empty hc2_eq hc2_empty hz1 hz2
  have hnc : turn x y a ≠ 0 := fun h0 => by
    have := hcross.1
    rw [h0, zero_mul] at this
    exact lt_irrefl 0 this
  have hceq : c1 = c2 :=
    unique_circle_of_noncollinear hnc hc1_eq h1a.symm (h2x.trans h2y.symm) h2x
  exact ⟨hceq, hc1_eq, h1a.symm, h1b.symm, hc1_empty⟩

/-- 两条空圆边真交必共圆（存在唯一公共空圆过四点）。 -/
theorem emptyDisk_crosses_cocircular {S : Finset P} {x y a b : P}
    (hx : x ∈ S) (hy : y ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (hed1 : EmptyDisk S x y) (hed2 : EmptyDisk S a b)
    (hcross : Crosses x y a b) :
    ∃! c : P, dist c x = dist c y ∧ dist c x = dist c a ∧ dist c x = dist c b ∧
      ∀ p ∈ S, dist c x ≤ dist c p := by
  obtain ⟨c1, hc1_eq, hc1_empty⟩ := hed1
  obtain ⟨c2, hc2_eq, hc2_empty⟩ := hed2
  obtain ⟨_, h1y, h1a, h1b, h1e⟩ :=
    emptyDisk_crosses_cocircular_unique hx hy ha hb hc1_eq hc1_empty hc2_eq hc2_empty hcross
  refine ⟨c1, ⟨h1y, h1a, h1b, h1e⟩, ?_⟩
  rintro c' ⟨h'y, h'a, _, _⟩
  have hnc : turn x y a ≠ 0 := fun h0 => by
    have := hcross.1
    rw [h0, zero_mul] at this
    exact lt_irrefl 0 this
  exact (unique_circle_of_noncollinear hnc h1y h1a h'y h'a).symm

/-- 不同无向的两条空圆边只要有公共内点，必真交且唯一共圆。 -/
theorem emptyDisk_inside_cocircular {S : Finset P} {x y a b z : P}
    (hx : x ∈ S) (hy : y ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (hed1 : EmptyDisk S x y) (hed2 : EmptyDisk S a b)
    (hz1 : Inside x z y) (hz2 : Inside a z b)
    (hdiff : ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a))) :
    Crosses x y a b ∧
      ∃! c : P, dist c x = dist c y ∧ dist c x = dist c a ∧ dist c x = dist c b ∧
        ∀ p ∈ S, dist c x ≤ dist c p := by
  have hcl1 := emptyDisk_clear (inside_ne hz1) hed1
  have hcl2 := emptyDisk_clear (inside_ne hz2) hed2
  have hcross := clear_inside_implies_crosses hx hy ha hb hcl1 hcl2 hz1 hz2 hdiff
  exact ⟨hcross, emptyDisk_crosses_cocircular hx hy ha hb hed1 hed2 hcross⟩

/-! ## 6. 空圆面边界边必入选与三重等价刻画 -/

/-- `(x, y)` 是关于空圆心 `c` 的空圆面边界边：`x, y` 在空圆周上且圆周上全部 `S` 点位于直线 `xy` 同侧闭半平面。 -/
def IsFaceBoundaryOn (S : Finset P) (c : P) (x y : P) : Prop :=
  x ∈ S ∧ y ∈ S ∧ x ≠ y ∧
  dist c x = dist c y ∧ (∀ z ∈ S, dist c x ≤ dist c z) ∧
  ((∀ p ∈ S, dist c p = dist c x → 0 ≤ turn x y p) ∨
   (∀ p ∈ S, dist c p = dist c x → turn x y p ≤ 0))

/-- 空圆面边界边：存在某个空圆使 `(x, y)` 为其空圆面的边界边。 -/
def IsFaceBoundaryEdge (S : Finset P) (x y : P) : Prop :=
  ∃ c : P, IsFaceBoundaryOn S c x y

/-- 严格空圆边：存在只经过 `x, y` 两点的空圆。 -/
def IsStrictEmptyEdge (S : Finset P) (x y : P) : Prop :=
  x ∈ S ∧ y ∈ S ∧ x ≠ y ∧
  ∃ c : P, dist c x = dist c y ∧ ∀ z ∈ S, z ≠ x → z ≠ y → dist c x < dist c z

theorem isFaceBoundaryEdge_isEmptyEdge {S : Finset P} {x y : P}
    (h : IsFaceBoundaryEdge S x y) : IsEmptyEdge S x y := by
  obtain ⟨c, hx, hy, hne, heq, hemp, _⟩ := h
  exact ⟨hx, hy, hne, c, heq, hemp⟩

theorem isFaceBoundaryEdge_symm {S : Finset P} {x y : P}
    (h : IsFaceBoundaryEdge S x y) : IsFaceBoundaryEdge S y x := by
  obtain ⟨c, hx, hy, hne, heq, hemp, hside⟩ := h
  refine ⟨c, hy, hx, hne.symm, heq.symm, fun z hz => heq ▸ hemp z hz, ?_⟩
  rcases hside with hpos | hneg
  · right
    intro p hp hdp
    rw [turn_swap_first]
    linarith [hpos p hp (hdp.trans heq.symm)]
  · left
    intro p hp hdp
    rw [turn_swap_first]
    linarith [hneg p hp (hdp.trans heq.symm)]

/-- 严格空圆边是空圆面边界边的特例。 -/
theorem isFaceBoundaryEdge_of_strictEmptyEdge {S : Finset P} {x y : P}
    (h : IsStrictEmptyEdge S x y) : IsFaceBoundaryEdge S x y := by
  obtain ⟨hx, hy, hne, c, heq, hstrict⟩ := h
  refine ⟨c, hx, hy, hne, heq, ?_, Or.inl ?_⟩
  · intro z hz
    by_cases hzx : z = x
    · rw [hzx]
    · by_cases hzy : z = y
      · rw [hzy, heq]
      · exact (hstrict z hz hzx hzy).le
  · intro p hp hdp
    by_cases hpx : p = x
    · rw [hpx, turn_self_left]
    · by_cases hpy : p = y
      · rw [hpy, turn_self_right]
      · exfalso
        linarith [hstrict p hp hpx hpy]

/-- 空圆面边界边不能与任何其他空圆边有公共内点。 -/
theorem isFaceBoundaryEdge_not_crossed_by_emptyDisk {S : Finset P} {x y a b : P}
    (hfb : IsFaceBoundaryEdge S x y)
    (ha : a ∈ S) (hb : b ∈ S) (hed : EmptyDisk S a b)
    (hdiff : ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a))) :
    ∀ z, Inside x z y → ¬ Inside a z b := by
  intro z hz1 hz2
  obtain ⟨c1, hx, hy, hne, hc1_eq, hc1_empty, hside⟩ := hfb
  obtain ⟨c2, hc2_eq, hc2_empty⟩ := hed
  have hcl1 := emptyDisk_clear hne ⟨c1, hc1_eq, hc1_empty⟩
  have hcl2 := emptyDisk_clear (inside_ne hz2) ⟨c2, hc2_eq, hc2_empty⟩
  have hcross := clear_inside_implies_crosses hx hy ha hb hcl1 hcl2 hz1 hz2 hdiff
  obtain ⟨h1a, h1b, _, _⟩ :=
    emptyDisk_intersect_cocircular_centers hx hy ha hb hc1_eq hc1_empty hc2_eq hc2_empty hz1 hz2
  rcases hside with hpos | hneg
  · have hta := hpos a ha h1a
    have htb := hpos b hb h1b
    have := mul_nonneg hta htb
    linarith [hcross.1]
  · have hta := hneg a ha h1a
    have htb := hneg b hb h1b
    have := mul_nonneg_of_nonpos_of_nonpos hta htb
    linarith [hcross.1]

/-- 空圆面边界边与任何不含它的合法空圆无交边子族兼容。 -/
theorem isFaceBoundaryEdge_compatible {S : Finset P} {E : Finset (P × P)} {x y : P}
    (hE : ValidEmptyPlane S E) (hfb : IsFaceBoundaryEdge S x y) (hnot : (x, y) ∉ E) :
    Compatible (edgeRel E) x y := by
  intro a b hab z hz1 hz2
  have hdiff : ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hnot hab
    · exact hnot (hE.symm hab)
  have ⟨ha, hb, _⟩ := hE.ends hab
  exact isFaceBoundaryEdge_not_crossed_by_emptyDisk hfb ha hb (hE.empty hab) hdiff z hz1 hz2

/-- 核心定理：空圆面边界边必入选任意相对极大无交空圆边子族。 -/
theorem isFaceBoundaryEdge_mem_relMaximal {S : Finset P} {E : Finset (P × P)} {x y : P}
    (hrel : RelMaximal S E) (hfb : IsFaceBoundaryEdge S x y) :
    (x, y) ∈ E := by
  by_contra hnot
  have hcomp := isFaceBoundaryEdge_compatible hrel.1 hfb hnot
  have he := isFaceBoundaryEdge_isEmptyEdge hfb
  exact hnot (hrel.2 he.1 he.2.1 he.2.2.1 he.2.2.2 hcomp)

/-- 推论：空圆面边界边必属于任意 `PreMesh S`。 -/
theorem isFaceBoundaryEdge_mem_preMesh {S : Finset P} (M : PreMesh S) {x y : P}
    (hfb : IsFaceBoundaryEdge S x y) : M.edge x y := by
  by_contra hnot
  have he := isFaceBoundaryEdge_isEmptyEdge hfb
  have hcomp : Compatible M.edge x y := by
    intro a b hab z hz1 hz2
    have hdiff : ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hnot hab
      · exact hnot (M.symm hab)
    have ⟨ha, hb, _⟩ := M.ends hab
    exact isFaceBoundaryEdge_not_crossed_by_emptyDisk hfb ha hb (M.empty hab) hdiff z hz1 hz2
  exact hnot (M.relMaximal he.1 he.2.1 he.2.2.1 he.2.2.2 hcomp)

/-- 推论：空圆面边界边必属于任意以 `S` 为顶点集的 `DT.Mesh`。 -/
theorem isFaceBoundaryEdge_mem_mesh {T : Mesh} {x y : P}
    (hfb : IsFaceBoundaryEdge T.sites x y) : T.edge x y := by
  by_contra hnot
  have he := isFaceBoundaryEdge_isEmptyEdge hfb
  have hcl := emptyDisk_clear he.2.2.1 he.2.2.2
  have hcomp : Compatible T.edge x y := by
    intro a b hab z hz1 hz2
    have hdiff : ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hnot hab
      · exact hnot (T.symm hab)
    have ⟨ha, hb, _⟩ := T.ends hab
    exact isFaceBoundaryEdge_not_crossed_by_emptyDisk hfb ha hb (T.empty hab) hdiff z hz1 hz2
  exact hnot (T.maximal he.1 he.2.1 he.2.2.1 hcl hcomp)

/-- 直线与圆至多交于两点：若 `x, y, p` 共圆且 `x ≠ y` 且 `turn x y p = 0`，则 `p = x ∨ p = y`。 -/
theorem circle_line_at_most_two {c x y p : P} (hne : x ≠ y)
    (hxy : dist c x = dist c y) (hxp : dist c x = dist c p) (hcol : turn x y p = 0) :
    p = x ∨ p = y := by
  obtain ⟨t, rfl⟩ := collinear_param hne hcol
  have hv := variance x y c t
  rw [← hxy, ← hxp] at hv
  have hzero : t * (1 - t) * dist x y ^ 2 = 0 := by linarith
  have hd2 : dist x y ^ 2 ≠ 0 := (pow_pos (dist_pos.mpr hne) 2).ne'
  have ht : t * (1 - t) = 0 := (mul_eq_zero.mp hzero).resolve_right hd2
  rcases mul_eq_zero.mp ht with h0 | h1
  · left; rw [h0, along_zero]
  · right
    have ht1 : t = 1 := by linarith
    rw [ht1, along_one]

/-- 圆周上位于弦 `xy` 异侧的两点 `a, b` 所连弦必与 `xy` 真交（`Cuts` 与 `Crosses`）。 -/
theorem cocircular_opposite_sides_cuts {c x y a b : P}
    (hxy : dist c x = dist c y) (hxa : dist c x = dist c a) (hxb : dist c x = dist c b)
    (hta : 0 < turn x y a) (htb : turn x y b < 0) :
    Cuts x y a b := by
  have hne_xy : x ≠ y := by
    intro h; subst h; simp [turn] at hta
  have hne_ab : a ≠ b := by
    intro h; subst h; linarith
  let D : ℝ := turn x y a - turn x y b
  have hD : 0 < D := by dsimp only [D]; linarith
  let u : ℝ := turn x y a / D
  have hu0 : 0 < u := div_pos hta hD
  have hu1 : u < 1 := (div_lt_one hD).mpr (by dsimp only [D]; linarith)
  let z : P := along a b u
  have hzab : Inside a z b := inside_at hne_ab hu0 hu1
  have hlt : dist c z < dist c a := circle_interior_lt hne_ab (hxa.symm.trans hxb) hzab
  have htz : turn x y z = 0 := by
    dsimp only [z]
    rw [turn_along]
    have huD : u * D = turn x y a := div_mul_cancel₀ _ hD.ne'
    have : (1 - u) * turn x y a + u * turn x y b = turn x y a - u * D := by
      dsimp only [D]; ring
    rw [this, huD, sub_self]
  obtain ⟨t, hzt⟩ := collinear_param hne_xy htz
  have ht_bounds : 0 < t ∧ t < 1 := by
    have hv := variance x y c t
    rw [← hzt, ← hxy] at hv
    have hlt' : dist c z ^ 2 < dist c x ^ 2 := by
      rw [hxa]
      exact pow_lt_pow_left₀ hlt dist_nonneg (by norm_num)
    have hprod : 0 < t * (1 - t) * dist x y ^ 2 := by nlinarith
    have hd2 : 0 < dist x y ^ 2 := pow_pos (dist_pos.mpr hne_xy) 2
    have ht1t : 0 < t * (1 - t) := by nlinarith
    constructor <;> nlinarith
  have htx_ne : turn a b x ≠ 0 := by
    intro h0
    rcases circle_line_at_most_two hne_ab (hxa.symm.trans hxb) hxa.symm h0 with rfl | rfl
    · rw [turn_self_left] at hta; exact lt_irrefl 0 hta
    · rw [turn_self_left] at htb; exact lt_irrefl 0 htb
  have htab_z : turn a b z = 0 := inside_turn_zero hzab
  rw [hzt, turn_along] at htab_z
  have hE : turn x y a - turn x y b = turn a b y - turn a b x := by
    unfold turn; ring
  have hord : turn a b x < turn a b y := by linarith
  have htx_neg : turn a b x < 0 := by
    by_contra hge
    push Not at hge
    have hpos : 0 < turn a b x := lt_of_le_of_ne hge htx_ne.symm
    have hposy : 0 < turn a b y := lt_trans hpos hord
    nlinarith [ht_bounds.1, ht_bounds.2]
  have hty_pos : 0 < turn a b y := by
    by_contra hle
    push Not at hle
    nlinarith [ht_bounds.1, ht_bounds.2]
  exact ⟨hta, htb, htx_neg, hty_pos⟩

/-- 不可被任何空圆边真交的空圆边。 -/
def UnobstructedEmptyEdge (S : Finset P) (x y : P) : Prop :=
  IsEmptyEdge S x y ∧ ∀ a b, IsEmptyEdge S a b → ¬ Crosses x y a b

/-- 精确刻画 1：一条空圆边是空圆面边界边，当且仅当它不被任何空圆边真交。 -/
theorem isFaceBoundaryEdge_iff_unobstructed {S : Finset P} {x y : P} :
    IsFaceBoundaryEdge S x y ↔ UnobstructedEmptyEdge S x y := by
  constructor
  · intro hfb
    refine ⟨isFaceBoundaryEdge_isEmptyEdge hfb, fun a b hab hcross => ?_⟩
    obtain ⟨z, hz1, hz2⟩ := crosses_implies_inside hcross
    exact isFaceBoundaryEdge_not_crossed_by_emptyDisk hfb hab.1 hab.2.1 hab.2.2.2
      (crosses_ne_edge hcross) z hz1 hz2
  · rintro ⟨⟨hx, hy, hne, c, heq, hemp⟩, hunob⟩
    refine ⟨c, hx, hy, hne, heq, hemp, ?_⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨b, hb, hdb, htb⟩, ⟨a, ha, hda, hta⟩⟩ := hnot
    have hcut := cocircular_opposite_sides_cuts heq hda.symm hdb.symm hta htb
    have hab_ne : a ≠ b := by intro h; subst h; linarith
    have hab_ed : EmptyDisk S a b :=
      ⟨c, hda.trans hdb.symm, fun p hp => by rw [hda]; exact hemp p hp⟩
    have hcross : Crosses x y a b :=
      ⟨mul_neg_of_pos_of_neg hcut.1 hcut.2.1, mul_neg_of_neg_of_pos hcut.2.2.1 hcut.2.2.2⟩
    exact hunob a b ⟨ha, hb, hab_ne, hab_ed⟩ hcross

/-- 精确刻画 2（三重等价）：一条空圆边是空圆面边界边，当且仅当它入选**每一个**相对极大无交空圆边子族。 -/
theorem isFaceBoundaryEdge_iff_mem_all_relMaximal {S : Finset P} {x y : P}
    (he : IsEmptyEdge S x y) :
    IsFaceBoundaryEdge S x y ↔ ∀ E, RelMaximal S E → (x, y) ∈ E := by
  constructor
  · intro hfb E hrel
    exact isFaceBoundaryEdge_mem_relMaximal hrel hfb
  · intro hall
    rw [isFaceBoundaryEdge_iff_unobstructed]
    refine ⟨he, fun a b hab hcross => ?_⟩
    obtain ⟨E, hsub, hrel⟩ := exists_relMaximal_extending (validEmptyPlane_single hab)
    have hxyE : (x, y) ∈ E := hall E hrel
    have habE : (a, b) ∈ E := hsub (mem_addEdge.mpr (Or.inl ⟨rfl, rfl⟩))
    obtain ⟨z, hz1, hz2⟩ := crosses_implies_inside hcross
    exact crosses_ne_edge hcross (hrel.1.plane hxyE habE z hz1 hz2)

/-! ## 7. 与 B 组无缝对接的 `DT.Mesh` 存在性桥接接口 -/

/-- B 组目标接口（空圆面边界边版本，不依赖任何 `E` 或 `Mesh`）：
    每条非空圆 `Clear` 弦都被某条空圆面边界边在内部交叉。 -/
def NonEmptyClearCrossedByFaceBoundary (S : Finset P) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Clear S x y → ¬ EmptyDisk S x y →
    ∃ a b, IsFaceBoundaryEdge S a b ∧ ∃ z, Inside x z y ∧ Inside a z b

/-- 更一般的不可交叉空圆边版本（与上式等价）。 -/
def NonEmptyClearCrossedByUnobstructed (S : Finset P) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Clear S x y → ¬ EmptyDisk S x y →
    ∃ a b, UnobstructedEmptyEdge S a b ∧ ∃ z, Inside x z y ∧ Inside a z b

theorem nonEmptyClearCrossedByFaceBoundary_iff_unobstructed (S : Finset P) :
    NonEmptyClearCrossedByFaceBoundary S ↔ NonEmptyClearCrossedByUnobstructed S := by
  simp only [NonEmptyClearCrossedByFaceBoundary, NonEmptyClearCrossedByUnobstructed,
    isFaceBoundaryEdge_iff_unobstructed]

/-- 若 `NonEmptyClearCrossedByFaceBoundary S` 成立，则**任意**相对极大空圆无交边子族都满足 `NonEmptyClearCrossed`，从而给出 `DT.Mesh`。 -/
theorem nonEmptyClearCrossed_of_faceBoundary {S : Finset P} {E : Finset (P × P)}
    (hrel : RelMaximal S E) (hfb : NonEmptyClearCrossedByFaceBoundary S) :
    NonEmptyClearCrossed S (edgeRel E) := by
  intro x hx y hy hne hcl hnot
  obtain ⟨a, b, hab, z, hz1, hz2⟩ := hfb x hx y hy hne hcl hnot
  exact ⟨a, b, isFaceBoundaryEdge_mem_relMaximal hrel hab, z, hz1, hz2⟩

/-- 桥接主定理：只要 B 组命题 `NonEmptyClearCrossedByFaceBoundary S` 成立，即存在以 `S` 为顶点集的 `DT.Mesh`。 -/
theorem exists_mesh_of_faceBoundary_crossing {S : Finset P}
    (hfb : NonEmptyClearCrossedByFaceBoundary S) :
    ∃ T : Mesh, T.sites = S := by
  obtain ⟨E, hrel⟩ := exists_relMaximal S
  exact ⟨(PreMesh.ofRelMaximal hrel).toMesh (nonEmptyClearCrossed_of_faceBoundary hrel hfb), rfl⟩

/-- 不可交叉空圆边版本的桥接定理。 -/
theorem exists_mesh_of_unobstructed_crossing {S : Finset P}
    (hunob : NonEmptyClearCrossedByUnobstructed S) :
    ∃ T : Mesh, T.sites = S :=
  exists_mesh_of_faceBoundary_crossing
    ((nonEmptyClearCrossedByFaceBoundary_iff_unobstructed S).mpr hunob)

/-- 真交四点两两互异。 -/
theorem crosses_pairwise_distinct {x y a b : P} (h : Crosses x y a b) :
    x ≠ y ∧ x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧ a ≠ b := by
  have h1 := h.1
  have h2 := h.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e; subst e; simp [turn] at h1
  · intro e; subst e; rw [turn_self_left, zero_mul] at h1; exact lt_irrefl 0 h1
  · intro e; subst e; rw [turn_self_left, mul_zero] at h1; exact lt_irrefl 0 h1
  · intro e; subst e; rw [turn_self_right, zero_mul] at h1; exact lt_irrefl 0 h1
  · intro e; subst e; rw [turn_self_right, mul_zero] at h1; exact lt_irrefl 0 h1
  · intro e; subst e; simp [turn] at h2

/-- 一般位置条件：任意互异四点不共圆。 -/
def NoFourCocircular (S : Finset P) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ a ∈ S, ∀ b ∈ S,
    x ≠ y → x ≠ a → x ≠ b → y ≠ a → y ≠ b → a ≠ b →
    ∀ c : P, ¬ (dist c x = dist c y ∧ dist c x = dist c a ∧ dist c x = dist c b)

/-- 在无四点共圆的一般位置下，每条空圆边皆为空圆面边界边。 -/
theorem noFourCocircular_every_emptyEdge_faceBoundary {S : Finset P}
    (hgen : NoFourCocircular S) {x y : P} (he : IsEmptyEdge S x y) :
    IsFaceBoundaryEdge S x y := by
  rw [isFaceBoundaryEdge_iff_unobstructed]
  refine ⟨he, fun a b hab hcross => ?_⟩
  obtain ⟨hxy, hxa, hxb, hya, hyb, hab_ne⟩ := crosses_pairwise_distinct hcross
  obtain ⟨c, ⟨h1, h2, h3, _⟩, _⟩ :=
    emptyDisk_crosses_cocircular he.1 he.2.1 hab.1 hab.2.1 he.2.2.2 hab.2.2.2 hcross
  exact hgen x he.1 y he.2.1 a hab.1 b hab.2.1 hxy hxa hxb hya hyb hab_ne c ⟨h1, h2, h3⟩

/-- 在无四点共圆的一般位置下，`allEmptyEdges S` 本身合法且是唯一的相对极大无交空圆边子族。 -/
theorem noFourCocircular_unique_relMaximal {S : Finset P} (hgen : NoFourCocircular S) :
    RelMaximal S (allEmptyEdges S) ∧ ∀ E, RelMaximal S E → E = allEmptyEdges S := by
  have hall_valid : ValidEmptyPlane S (allEmptyEdges S) := by
    have hmem_iff : ∀ {u v : P}, (u, v) ∈ allEmptyEdges S ↔ IsEmptyEdge S u v := by
      intro u v
      unfold allEmptyEdges IsEmptyEdge
      classical
      simp [Finset.mem_filter, Finset.mem_product, and_assoc]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u v h; have he := hmem_iff.mp h; exact ⟨he.1, he.2.1, he.2.2.1⟩
    · intro u v h; exact hmem_iff.mpr (isEmptyEdge_symm (hmem_iff.mp h))
    · intro u v h; exact (hmem_iff.mp h).2.2.2
    · intro x y a b hxy hab z hz1 hz2
      by_contra hdiff
      have he1 := hmem_iff.mp hxy
      have he2 := hmem_iff.mp hab
      have hfb := noFourCocircular_every_emptyEdge_faceBoundary hgen he1
      exact isFaceBoundaryEdge_not_crossed_by_emptyDisk hfb he2.1 he2.2.1 he2.2.2.2 hdiff z hz1 hz2
  have hall_rel : RelMaximal S (allEmptyEdges S) := by
    refine ⟨hall_valid, fun hx hy hne hed _ => ?_⟩
    unfold allEmptyEdges
    classical
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hne, hed⟩
  refine ⟨hall_rel, fun E hrel => ?_⟩
  apply Finset.Subset.antisymm (subset_allEmptyEdges_of_valid hrel.1)
  intro p hp
  rcases p with ⟨x, y⟩
  have he : IsEmptyEdge S x y := by
    unfold allEmptyEdges at hp
    classical
    obtain ⟨hprod, hne, hed⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hprod
    exact ⟨hx, hy, hne, hed⟩
  exact isFaceBoundaryEdge_mem_relMaximal hrel
    (noFourCocircular_every_emptyEdge_faceBoundary hgen he)

/-- 在无四点共圆的一般位置下，任意以 `S` 为顶点集的 `DT.Mesh` 边集唯一确定，恰好为 `IsEmptyEdge S`。 -/
theorem noFourCocircular_mesh_edge_iff {T : Mesh} (hgen : NoFourCocircular T.sites) (x y : P) :
    T.edge x y ↔ IsEmptyEdge T.sites x y := by
  constructor
  · intro h
    have ⟨hx, hy, hne⟩ := T.ends h
    exact ⟨hx, hy, hne, T.empty h⟩
  · intro he
    exact isFaceBoundaryEdge_mem_mesh (noFourCocircular_every_emptyEdge_faceBoundary hgen he)

/-! ## 8. 退化情形（共线有限点集）与具体见证/反例验证 -/

/-- 若有限点集 `S` 共线，则每条 `Clear` 弦都满足 `EmptyDisk`（直径圆即为空圆）。 -/
theorem collinear_clear_emptyDisk {S : Finset P} {x y : P}
    (hcol : ∀ z ∈ S, turn x y z = 0) (hne : x ≠ y) (hcl : Clear S x y) :
    EmptyDisk S x y := by
  let c : P := along x y (1 / 2)
  refine ⟨c, ?_, ?_⟩
  · have h1 : dist c x = |(1 / 2 : ℝ) - 0| * dist x y := by
      simpa [c, along_zero] using along_dist x y (1 / 2) 0
    have h2 : dist c y = |(1 / 2 : ℝ) - 1| * dist x y := by
      simpa [c, along_one] using along_dist x y (1 / 2) 1
    rw [h1, h2]
    norm_num
  · intro z hz
    obtain ⟨t, rfl⟩ := collinear_param hne (hcol z hz)
    have hnot_in : ¬ (0 < t ∧ t < 1) := by
      intro ht
      have hin : Inside x (along x y t) y := by
        simpa [along_zero, along_one] using (inside_along_iff hne 0 t 1).mpr (Or.inl ht)
      exact hcl (along x y t) hz hin
    have h1 : dist c x = |(1 / 2 : ℝ) - 0| * dist x y := by
      simpa [c, along_zero] using along_dist x y (1 / 2) 0
    have h2 : dist c (along x y t) = |(1 / 2 : ℝ) - t| * dist x y := by
      simpa [c] using along_dist x y (1 / 2) t
    rw [h1, h2]
    have hdist_nn : 0 ≤ dist x y := dist_nonneg
    have habs : |(1 / 2 : ℝ) - 0| ≤ |(1 / 2 : ℝ) - t| := by
      have hle_or : t ≤ 0 ∨ 1 ≤ t := by
        by_contra h
        push Not at h
        exact hnot_in h
      rcases hle_or with ht0 | ht1
      · rw [abs_of_nonneg (by norm_num), abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonneg (by norm_num), abs_of_nonpos (by linarith)]; linarith
    exact mul_le_mul_of_nonneg_right habs hdist_nn

/-- 共线退化情形（包含 `|S| ≤ 2`）：直接存在 `DT.Mesh`（真空满足 `NonEmptyClearCrossed`）。 -/
theorem exists_mesh_of_collinear {S : Finset P}
    (hcol : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, turn x y z = 0) :
    ∃ T : Mesh, T.sites = S := by
  apply exists_mesh_of_faceBoundary_crossing
  intro x hx y hy hne hcl hnot
  exact (hnot (collinear_clear_emptyDisk (hcol x hx y hy) hne hcl)).elim

/-- 辅助构造平面点 `(a, b) : P`。 -/
def pt (a b : ℝ) : P := WithLp.toLp 2 ![a, b]

theorem pt_dist_sq (a1 b1 a2 b2 : ℝ) :
    dist (pt a1 b1) (pt a2 b2) ^ 2 = (a1 - a2) ^ 2 + (b1 - b2) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [pt, Fin.sum_univ_two, Real.dist_eq, sq_abs]

theorem pt_turn (a1 b1 a2 b2 a3 b3 : ℝ) :
    turn (pt a1 b1) (pt a2 b2) (pt a3 b3) =
      (a2 - a1) * (b3 - b1) - (b2 - b1) * (a3 - a1) := by
  simp [turn, pt]

/-- 反例见证 1（共圆四点：单位正方形）：
    对角线 `((0,0),(1,1))` 是空圆边，但不是空圆面边界边，且存在不含该对角线的相对极大无交空圆边子族。 -/
theorem square_diagonal_not_faceBoundary :
    let p00 := pt 0 0
    let p10 := pt 1 0
    let p11 := pt 1 1
    let p01 := pt 0 1
    let S : Finset P := {p00, p10, p11, p01}
    IsEmptyEdge S p00 p11 ∧
      ¬ IsFaceBoundaryEdge S p00 p11 ∧
      ∃ E, RelMaximal S E ∧ (p00, p11) ∉ E := by
  intro p00 p10 p11 p01 S
  let c := pt (1 / 2) (1 / 2)
  have hsq : ∀ p ∈ S, dist c p ^ 2 = 1 / 2 := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> (rw [pt_dist_sq]; norm_num)
  have hdist : ∀ p ∈ S, dist c p = Real.sqrt (1 / 2) := by
    intro p hp
    have := hsq p hp
    rw [← Real.sqrt_sq (dist_nonneg (x := c) (y := p)), this]
  have hp00 : p00 ∈ S := by simp [S]
  have hp10 : p10 ∈ S := by simp [S]
  have hp11 : p11 ∈ S := by simp [S]
  have hp01 : p01 ∈ S := by simp [S]
  have hne1 : p00 ≠ p11 := by
    intro h
    have := congrArg (fun v : P => v 0) h
    simp [p00, p11, pt] at this
  have hne2 : p10 ≠ p01 := by
    intro h
    have := congrArg (fun v : P => v 0) h
    simp [p10, p01, pt] at this
  have hed1 : IsEmptyEdge S p00 p11 :=
    ⟨hp00, hp11, hne1, c, by rw [hdist p00 hp00, hdist p11 hp11],
      fun z hz => by rw [hdist p00 hp00, hdist z hz]⟩
  have hed2 : IsEmptyEdge S p10 p01 :=
    ⟨hp10, hp01, hne2, c, by rw [hdist p10 hp10, hdist p01 hp01],
      fun z hz => by rw [hdist p10 hp10, hdist z hz]⟩
  have hcross : Crosses p00 p11 p10 p01 := by
    constructor
    · simp only [p00, p11, p10, p01, pt_turn]; norm_num
    · simp only [p00, p11, p10, p01, pt_turn]; norm_num
  have hnot_fb : ¬ IsFaceBoundaryEdge S p00 p11 := by
    intro hfb
    exact ((isFaceBoundaryEdge_iff_unobstructed.mp hfb).2 p10 p01 hed2) hcross
  have hex_not : ∃ E, RelMaximal S E ∧ (p00, p11) ∉ E := by
    by_contra hall
    push Not at hall
    exact hnot_fb ((isFaceBoundaryEdge_iff_mem_all_relMaximal hed1).mpr hall)
  exact ⟨hed1, hnot_fb, hex_not⟩

/-- 见证 2（扁菱形非空圆 `Clear` 弦）：
    长对角线 `((0,0),(4,0))` 满足 `Clear` 但不满足 `EmptyDisk`，且被短对角线（严格空圆边/空圆面边界边）横截。 -/
theorem rhombus_nonEmptyClear_crossed :
    let x := pt 0 0
    let y := pt 4 0
    let a := pt 2 1
    let b := pt 2 (-1)
    let S : Finset P := {x, y, a, b}
    Clear S x y ∧ ¬ EmptyDisk S x y ∧
      IsStrictEmptyEdge S a b ∧ IsFaceBoundaryEdge S a b ∧
      Crosses x y a b := by
  intro x y a b S
  have haS : a ∈ S := by simp [S]
  have hbS : b ∈ S := by simp [S]
  have hcl : Clear S x y := by
    intro z hz hin
    have htz := inside_turn_zero hin
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact hin.1 rfl
    · exact hin.2.1 rfl
    · simp only [x, y, a, pt_turn] at htz; norm_num at htz
    · simp only [x, y, b, pt_turn] at htz; norm_num at htz
  have hnot_ed : ¬ EmptyDisk S x y := by
    rintro ⟨c, heq, hemp⟩
    have hsq_xy : dist c x ^ 2 = dist c y ^ 2 := by rw [heq]
    have hsq_a : dist c x ^ 2 ≤ dist c a ^ 2 := pow_le_pow_left₀ dist_nonneg (hemp a haS) 2
    have hsq_b : dist c x ^ 2 ≤ dist c b ^ 2 := pow_le_pow_left₀ dist_nonneg (hemp b hbS) 2
    have hcx : dist c x ^ 2 = (c 0 - 0) ^ 2 + (c 1 - 0) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq]; simp [x, pt, Fin.sum_univ_two, Real.dist_eq, sq_abs]
    have hcy : dist c y ^ 2 = (c 0 - 4) ^ 2 + (c 1 - 0) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq]; simp [y, pt, Fin.sum_univ_two, Real.dist_eq, sq_abs]
    have hca : dist c a ^ 2 = (c 0 - 2) ^ 2 + (c 1 - 1) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq]; simp [a, pt, Fin.sum_univ_two, Real.dist_eq, sq_abs]
    have hcb : dist c b ^ 2 = (c 0 - 2) ^ 2 + (c 1 - (-1)) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq]; simp [b, pt, Fin.sum_univ_two, Real.dist_eq, sq_abs]
    nlinarith
  have hne_ab : a ≠ b := by
    intro h
    have := congrArg (fun v : P => v 1) h
    simp [a, b, pt] at this
    norm_num at this
  have hstrict : IsStrictEmptyEdge S a b := by
    refine ⟨haS, hbS, hne_ab, pt 2 0, ?_, ?_⟩
    · have h1 : dist (pt 2 0) a ^ 2 = 1 := by rw [pt_dist_sq]; norm_num
      have h2 : dist (pt 2 0) b ^ 2 = 1 := by rw [pt_dist_sq]; norm_num
      nlinarith [dist_nonneg (x := pt 2 0) (y := a), dist_nonneg (x := pt 2 0) (y := b)]
    · intro z hz hza hzb
      have h1 : dist (pt 2 0) a ^ 2 = 1 := by rw [pt_dist_sq]; norm_num
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · have hzx : dist (pt 2 0) x ^ 2 = 4 := by rw [pt_dist_sq]; norm_num
        nlinarith [dist_nonneg (x := pt 2 0) (y := a), dist_nonneg (x := pt 2 0) (y := x)]
      · have hzy : dist (pt 2 0) y ^ 2 = 4 := by rw [pt_dist_sq]; norm_num
        nlinarith [dist_nonneg (x := pt 2 0) (y := a), dist_nonneg (x := pt 2 0) (y := y)]
      · exact (hza rfl).elim
      · exact (hzb rfl).elim
  have hcross : Crosses x y a b := by
    constructor
    · simp only [x, y, a, b, pt_turn]; norm_num
    · simp only [x, y, a, b, pt_turn]; norm_num
  exact ⟨hcl, hnot_ed, hstrict, isFaceBoundaryEdge_of_strictEmptyEdge hstrict, hcross⟩

/-! ## 9. 公理审计 -/

#print axioms emptyDisk_clear
#print axioms validEmptyPlane_addEdge
#print axioms inclusionMaximal_iff_relMaximal
#print axioms exists_relMaximal_extending
#print axioms exists_relMaximal
#print axioms preMesh_maximal_iff_nonEmptyClearCrossed
#print axioms PreMesh.toMesh
#print axioms clear_collinear_inside_eq_edge
#print axioms clear_inside_iff_crosses
#print axioms emptyDisk_crosses_cocircular_unique
#print axioms emptyDisk_crosses_cocircular
#print axioms emptyDisk_inside_cocircular
#print axioms isFaceBoundaryEdge_mem_relMaximal
#print axioms isFaceBoundaryEdge_mem_mesh
#print axioms isFaceBoundaryEdge_iff_unobstructed
#print axioms isFaceBoundaryEdge_iff_mem_all_relMaximal
#print axioms exists_mesh_of_faceBoundary_crossing
#print axioms exists_mesh_of_unobstructed_crossing
#print axioms noFourCocircular_every_emptyEdge_faceBoundary
#print axioms noFourCocircular_unique_relMaximal
#print axioms noFourCocircular_mesh_edge_iff
#print axioms exists_mesh_of_collinear
#print axioms square_diagonal_not_faceBoundary
#print axioms rhombus_nonEmptyClear_crossed

end
end Lean13A
end DT
